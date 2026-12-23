import Canon.CobordismProgram.FreeBoundary
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.ShiftPath
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.CobordismProgram.Fold.Frame
import Canon.Lemmas.CobordismProgram.Fold.Graph

/-!
# Cells with free boundary given by global charts

A chart is a smooth family, over a time `τ`, of maps from `ℝ^(n+1)` to `ℝ^(r+1) × ℝ^(n+1)` with
smooth left inverses and with a field of bases of `ℝ^(n+1)`.  Over intervals moving with the time
from `J` to `J'` its image is a bordism when it is bounded and cut transversally.  When moreover it
meets the
hyperplane `x₀ = 0` transversally with the last vector of the frame pointing inward, the part of
the image in the half-space is a cell of the framed bordisms with free boundary, and the times `0`
and `1` are joined by an edge.

## Main definitions

* `HigherFusion.BdryChart`: charts.
* `HigherFusion.BdryChart.IsBordism`, `HigherFusion.BdryChart.IsCell`: the conditions over moving
  intervals.
* `HigherFusion.BdryChart.cell`: the simplex of the framed bordisms with free boundary.

## Main results

* `HigherFusion.BdryChart.cell_spatial`, `HigherFusion.BdryChart.cell_reindex`: cells under the
  structure maps.
* `HigherFusion.BdryChart.cell_eq_cell`: cells of two charts agree when the charts do in the
  half-space.
* `HigherFusion.BdryChart.π₀_mk_cell_eq`: the two ends of a chart are joined by an edge.
-/

open CategoryTheory Bundle Filter Topology Simplicial Opposite
open scoped ContDiff

noncomputable section

namespace HigherFusion

open HigherCat HigherBord CobordismProgram CobordismProgram.Fold

/-- A smooth family of maps from `ℝ^(n+1)` to `ℝ^(r+1) × ℝ^(n+1)` with a smooth family of left
inverses and a continuous field of bases of `ℝ^(n+1)`. -/
structure BdryChart (n r : ℕ) where
  /-- The maps. -/
  pos : ℝ × (Fin (n + 1) → ℝ) → (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ)
  /-- Their left inverses. -/
  coord : ℝ × ((Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ)) → Fin (n + 1) → ℝ
  /-- The bases. -/
  basis : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ
  contDiff_pos : ContDiff ℝ ∞ pos
  contDiff_coord : ContDiff ℝ ∞ coord
  coord_pos : ∀ q, coord (q.1, pos q) = q.2
  continuous_basis : Continuous basis
  linearIndependent_basis : ∀ q, LinearIndependent ℝ (basis q)

namespace BdryChart

variable {n r l l' : ℕ} {k k' : Fin (n + 1) → ℕ} (χ : BdryChart n r)

/-- The derivative of the map at time `τ`. -/
def deriv (q : ℝ × (Fin (n + 1) → ℝ)) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  (fderiv ℝ χ.pos q).comp (ContinuousLinearMap.inr ℝ ℝ (Fin (n + 1) → ℝ))

/-- The derivative at a fixed time is injective. -/
theorem deriv_injective (q : ℝ × (Fin (n + 1) → ℝ)) : Function.Injective (χ.deriv q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd : HasFDerivAt (fun q' : ℝ × (Fin (n + 1) → ℝ) => χ.coord (q'.1, χ.pos q'))
      ((fderiv ℝ χ.coord (q.1, χ.pos q)).comp
        ((ContinuousLinearMap.fst ℝ ℝ _).prod (fderiv ℝ χ.pos q))) q :=
    (χ.contDiff_coord.differentiable (by simp) _).hasFDerivAt.comp q
      (hasFDerivAt_fst.prodMk (χ.contDiff_pos.differentiable (by simp) q).hasFDerivAt)
  have he := hd.unique (hasFDerivAt_snd.congr_of_eventuallyEq
    (Eventually.of_forall χ.coord_pos))
  have h := DFunLike.congr_fun he ((0 : ℝ), v)
  change fderiv ℝ χ.coord (q.1, χ.pos q) ((0 : ℝ), χ.deriv q v) = v at h
  rw [hv, Prod.mk_zero_zero, map_zero] at h
  exact h.symm

/-- The frame at a point: the images of the basis. -/
def frame (q : ℝ × (Fin (n + 1) → ℝ)) (i : Fin (n + 1)) :
    (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  χ.deriv q (χ.basis q i)

/-- The frame is independent. -/
theorem linearIndependent_frame (q : ℝ × (Fin (n + 1) → ℝ)) : LinearIndependent ℝ (χ.frame q) :=
  (χ.linearIndependent_basis q).map' (χ.deriv q).toLinearMap
    (LinearMap.ker_eq_bot.2 (χ.deriv_injective q))

/-- The frame is continuous. -/
theorem continuous_frame : Continuous χ.frame :=
  continuous_pi fun i => (((χ.contDiff_pos.continuous_fderiv (by simp)).clm_comp
    continuous_const).clm_apply ((continuous_apply i).comp χ.continuous_basis))

/-- The chart stopped at the time `τ₀`. -/
def at_ (τ₀ : ℝ) : BdryChart n r where
  pos q := χ.pos (τ₀, q.2)
  coord q := χ.coord (τ₀, q.2)
  basis q := χ.basis (τ₀, q.2)
  contDiff_pos := χ.contDiff_pos.comp (contDiff_const.prodMk contDiff_snd)
  contDiff_coord := χ.contDiff_coord.comp (contDiff_const.prodMk contDiff_snd)
  coord_pos q := χ.coord_pos (τ₀, q.2)
  continuous_basis := χ.continuous_basis.comp (continuous_const.prodMk continuous_snd)
  linearIndependent_basis q := χ.linearIndependent_basis (τ₀, q.2)

/-- The derivative at a fixed time from the derivatives along lines. -/
theorem deriv_apply_eq {q : ℝ × (Fin (n + 1) → ℝ)} {v : Fin (n + 1) → ℝ}
    {d : (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ)}
    (h : HasDerivAt (fun ε : ℝ => χ.pos (q.1, q.2 + ε • v)) d 0) : χ.deriv q v = d := by
  have hl : HasDerivAt (fun ε : ℝ => ((q.1, q.2 + ε • v) : ℝ × (Fin (n + 1) → ℝ))) (0, v) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) q.1).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q.2)
  exact ((χ.contDiff_pos.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
    (by simp)).unique h

/-- The derivative of the stopped chart. -/
theorem deriv_at (τ₀ : ℝ) (q : ℝ × (Fin (n + 1) → ℝ)) :
    (χ.at_ τ₀).deriv q = χ.deriv (τ₀, q.2) := by
  refine ContinuousLinearMap.ext fun v => (χ.at_ τ₀).deriv_apply_eq ?_
  exact ((χ.contDiff_pos.differentiable (by simp) (τ₀, q.2)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0 : ℝ) τ₀).prodMk (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q.2))
    (by simp)).congr_deriv (by simp [deriv])

/-- The intervals moving from `J` to `J'` with the time `w`. -/
def moving (J J' : ∀ i, IntSimplex (k i) 0) (w : Fin (l + 1) → ℝ) : ∀ i, IntSimplex (k i) l :=
  fun i => IntSimplex.conv w ((J i).spatial fun _ => 0) ((J' i).spatial fun _ => 0)

/-- The left end points at the time `τ`. -/
def intA (J J' : ∀ i, IntSimplex (k i) 0) (τ : ℝ) (i : Fin (n + 1)) (j : Fin (k i + 1)) : ℝ :=
  (1 - τ) * (J i).a j (ExtSimplex.vertex 0) + τ * (J' i).a j (ExtSimplex.vertex 0)

/-- The right end points at the time `τ`. -/
def intB (J J' : ∀ i, IntSimplex (k i) 0) (τ : ℝ) (i : Fin (n + 1)) (j : Fin (k i + 1)) : ℝ :=
  (1 - τ) * (J i).b j (ExtSimplex.vertex 0) + τ * (J' i).b j (ExtSimplex.vertex 0)

/-- The box at the time `τ`. -/
def box (J J' : ∀ i, IntSimplex (k i) 0) (τ : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {t | ∀ i, intA J J' τ i 0 < t i ∧ t i < intB J J' τ i (Fin.last (k i))}

/-- The left end points of the moving intervals. -/
theorem moving_a (J J' : ∀ i, IntSimplex (k i) 0) (w : Fin (l + 1) → ℝ) (i : Fin (n + 1))
    (j : Fin (k i + 1)) (s : ExtSimplex l) :
    (moving J J' w i).a j s = intA J J' (ExtSimplex.stepTime w s) i j := by
  have h : ExtSimplex.map (fun _ : Fin (l + 1) => (0 : Fin 1)) s = ExtSimplex.vertex 0 :=
    Subsingleton.elim _ _
  simp only [moving, IntSimplex.conv, IntSimplex.spatial, intA, h, ExtSimplex.stepTime]

/-- The right end points of the moving intervals. -/
theorem moving_b (J J' : ∀ i, IntSimplex (k i) 0) (w : Fin (l + 1) → ℝ) (i : Fin (n + 1))
    (j : Fin (k i + 1)) (s : ExtSimplex l) :
    (moving J J' w i).b j s = intB J J' (ExtSimplex.stepTime w s) i j := by
  have h : ExtSimplex.map (fun _ : Fin (l + 1) => (0 : Fin 1)) s = ExtSimplex.vertex 0 :=
    Subsingleton.elim _ _
  simp only [moving, IntSimplex.conv, IntSimplex.spatial, intB, h, ExtSimplex.stepTime]

/-- The left end points of intervals that do not move. -/
theorem intA_self (J : ∀ i, IntSimplex (k i) 0) (τ : ℝ) (i : Fin (n + 1)) (j : Fin (k i + 1)) :
    intA J J τ i j = (J i).a j (ExtSimplex.vertex 0) := by
  simp only [intA]
  ring

/-- The right end points of intervals that do not move. -/
theorem intB_self (J : ∀ i, IntSimplex (k i) 0) (τ : ℝ) (i : Fin (n + 1)) (j : Fin (k i + 1)) :
    intB J J τ i j = (J i).b j (ExtSimplex.vertex 0) := by
  simp only [intB]
  ring

/-- The boxes of the moving intervals. -/
theorem mem_boxFamily_moving {J J' : ∀ i, IntSimplex (k i) 0} {w : Fin (l + 1) → ℝ}
    {q : (Fin (n + 1) → ℝ) × ExtSimplex l} :
    q ∈ boxFamily (moving J J' w) ↔ q.1 ∈ box J J' (ExtSimplex.stepTime w q.2) := by
  simp only [box, boxFamily, moving_a, moving_b, Set.mem_ofPred_eq]

/-- The moving intervals at the time `0`. -/
theorem moving_zero (J J' : ∀ i, IntSimplex (k i) 0) :
    moving J J' (fun _ : Fin 1 => (0 : ℝ)) = J := by
  funext i
  refine (IntSimplex.conv_eq_left (fun _ => rfl) _ _).trans ?_
  exact IntSimplex.ext
    (funext fun j => funext fun s => congrArg ((J i).a j) (Subsingleton.elim _ _))
    (funext fun j => funext fun s => congrArg ((J i).b j) (Subsingleton.elim _ _))

/-- The moving intervals at the time `1`. -/
theorem moving_one (J J' : ∀ i, IntSimplex (k i) 0) :
    moving J J' (fun _ : Fin 1 => (1 : ℝ)) = J' := by
  funext i
  refine (IntSimplex.conv_eq_right (fun _ => rfl) _ _).trans ?_
  exact IntSimplex.ext
    (funext fun j => funext fun s => congrArg ((J' i).a j) (Subsingleton.elim _ _))
    (funext fun j => funext fun s => congrArg ((J' i).b j) (Subsingleton.elim _ _))

/-- The conditions under which a chart gives bordisms over intervals moving from `J` to `J'`, at
all times of `[0, 1]`: the image in the box is bounded and it is cut transversally. -/
structure IsBordism (J J' : ∀ i, IntSimplex (k i) 0) : Prop where
  isBounded : ∃ R, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p, (χ.pos (τ, p)).2 ∈ box J J' τ →
    ‖(χ.pos (τ, p)).1‖ ≤ R
  cut : ∀ i j, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p, (χ.pos (τ, p)).2 ∈ box J J' τ →
    intA J J' τ i j ≤ (χ.pos (τ, p)).2 i → (χ.pos (τ, p)).2 i ≤ intB J J' τ i j →
      ∀ t : Fin (n + 1) → ℝ, ∃ v, ∀ m, i ≤ m → (χ.deriv (τ, p) v).2 m = t m

/-- The conditions under which a chart gives cells over moving intervals: those for a bordism,
the image meets the hyperplane transversally, also inside the cuts, and the last vector of the
frame points inward there. -/
structure IsCell (J J' : ∀ i, IntSimplex (k i) 0) : Prop extends χ.IsBordism J J' where
  wall : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p, (χ.pos (τ, p)).2 ∈ box J J' τ →
    (χ.pos (τ, p)).1 0 = 0 → ∃ v, (χ.deriv (τ, p) v).1 0 ≠ 0
  cut_wall : ∀ i j, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p, (χ.pos (τ, p)).2 ∈ box J J' τ →
    (χ.pos (τ, p)).1 0 = 0 → intA J J' τ i j ≤ (χ.pos (τ, p)).2 i →
      (χ.pos (τ, p)).2 i ≤ intB J J' τ i j →
        ∃ v, (χ.deriv (τ, p) v).1 0 ≠ 0 ∧ ∀ m, i ≤ m → (χ.deriv (τ, p) v).2 m = 0
  inward : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p, (χ.pos (τ, p)).2 ∈ box J J' τ →
    (χ.pos (τ, p)).1 0 = 0 → ∀ a : Fin (n + 1) → ℝ,
      SignType.sign (a (Fin.last n)) = SignType.sign ((∑ i, a i • χ.frame (τ, p) i).1 0)

/-- The box of selected intervals lies in the box. -/
theorem mem_box_of_reindex {J J' : ∀ i, IntSimplex (k i) 0}
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {t : Fin (n + 1) → ℝ}
    (h : t ∈ box (fun i => (J i).reindex (g i)) (fun i => (J' i).reindex (g i)) τ) :
    t ∈ box J J' τ := fun i => by
  have h₁ := mul_le_mul_of_nonneg_left ((J i).a_mono 0 _ (Fin.zero_le (g i 0))
    (ExtSimplex.vertex 0)) (sub_nonneg.2 hτ.2)
  have h₂ := mul_le_mul_of_nonneg_left ((J' i).a_mono 0 _ (Fin.zero_le (g i 0))
    (ExtSimplex.vertex 0)) hτ.1
  have h₃ := mul_le_mul_of_nonneg_left ((J i).b_mono _ _ (Fin.le_last (g i (Fin.last _)))
    (ExtSimplex.vertex 0)) (sub_nonneg.2 hτ.2)
  have h₄ := mul_le_mul_of_nonneg_left ((J' i).b_mono _ _ (Fin.le_last (g i (Fin.last _)))
    (ExtSimplex.vertex 0)) hτ.1
  obtain ⟨ha, hb⟩ := h i
  simp only [intA, intB, IntSimplex.reindex_a, IntSimplex.reindex_b] at ha hb ⊢
  constructor <;> linarith

variable {χ} in
/-- A chart is a cell over selected intervals. -/
theorem IsCell.reindex {J J' : ∀ i, IntSimplex (k i) 0} (h : χ.IsCell J J')
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    χ.IsCell (fun i => (J i).reindex (g i)) (fun i => (J' i).reindex (g i)) where
  isBounded := h.isBounded.imp fun _ hR τ hτ p hp => hR τ hτ p (mem_box_of_reindex g hτ hp)
  cut i j τ hτ p hp := h.cut i (g i j) τ hτ p (mem_box_of_reindex g hτ hp)
  wall τ hτ p hp := h.wall τ hτ p (mem_box_of_reindex g hτ hp)
  cut_wall i j τ hτ p hp := h.cut_wall i (g i j) τ hτ p (mem_box_of_reindex g hτ hp)
  inward τ hτ p hp := h.inward τ hτ p (mem_box_of_reindex g hτ hp)

variable (w : Fin (l + 1) → ℝ)

/-- The time over the ambient vector space. -/
def ambientTime (v : Fin (l + 1) → ℝ) : ℝ := Real.smoothTransition (∑ i, v i * w i)

/-- The time over the ambient space restricts to the time over the extended simplex. -/
theorem ambientTime_val (s : ExtSimplex l) : ambientTime w s.1 = ExtSimplex.stepTime w s := by
  simp [ambientTime, ExtSimplex.stepTime, ExtSimplex.affine]

/-- The time over the ambient space is smooth. -/
theorem contDiff_ambientTime : ContDiff ℝ ∞ (ambientTime w) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The manifold of a chart over moving intervals. -/
def manifold (J J' : ∀ i, IntSimplex (k i) 0) : Set (Total (r + 1) (n + 1) l) :=
  {x | x.2.1 ∈ box J J' (ExtSimplex.stepTime w x.2.2) ∧
    χ.pos (ExtSimplex.stepTime w x.2.2, χ.coord (ExtSimplex.stepTime w x.2.2, x.1, x.2.1)) =
      (x.1, x.2.1)}

/-- The chart as a map into the ambient vector space. -/
def embedding (e : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) : Ambient (r + 1) (n + 1) l :=
  ((χ.pos (ambientTime w e.2, e.1)).1, (χ.pos (ambientTime w e.2, e.1)).2, e.2)

/-- The embedding is smooth. -/
theorem contDiff_embedding : ContDiff ℝ ∞ (χ.embedding w) := by
  have h : ContDiff ℝ ∞ fun e : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) =>
      χ.pos (ambientTime w e.2, e.1) :=
    χ.contDiff_pos.comp (((contDiff_ambientTime w).comp contDiff_snd).prodMk contDiff_fst)
  exact h.fst.prodMk (h.snd.prodMk contDiff_snd)

/-- The derivative of the embedding. -/
theorem fderiv_embedding (e u : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    fderiv ℝ (χ.embedding w) e u =
      ((fderiv ℝ χ.pos (ambientTime w e.2, e.1) (fderiv ℝ (ambientTime w) e.2 u.2, u.1)).1,
        (fderiv ℝ χ.pos (ambientTime w e.2, e.1) (fderiv ℝ (ambientTime w) e.2 u.2, u.1)).2,
          u.2) := by
  have h : HasFDerivAt (fun e : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) =>
      χ.pos (ambientTime w e.2, e.1))
      ((fderiv ℝ χ.pos (ambientTime w e.2, e.1)).comp
        (((fderiv ℝ (ambientTime w) e.2).comp (ContinuousLinearMap.snd ℝ _ _)).prod
          (ContinuousLinearMap.fst ℝ _ _))) e :=
    (χ.contDiff_pos.differentiable (by simp) _).hasFDerivAt.comp e
      ((((contDiff_ambientTime w).differentiable (by simp) _).hasFDerivAt.comp e
        hasFDerivAt_snd).prodMk hasFDerivAt_fst)
  have he : HasFDerivAt (χ.embedding w) _ e := h.fst.prodMk (h.snd.prodMk hasFDerivAt_snd)
  rw [he.fderiv]
  rfl

/-- The derivative of the embedding on a vector without simplex component. -/
theorem fderiv_embedding_vertical (e : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))
    (v : Fin (n + 1) → ℝ) : fderiv ℝ (χ.embedding w) e (v, 0) =
      ((χ.deriv (ambientTime w e.2, e.1) v).1, (χ.deriv (ambientTime w e.2, e.1) v).2, 0) := by
  simp [fderiv_embedding, deriv]

/-- The derivative of the embedding is injective. -/
theorem fderiv_embedding_injective (e : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    Function.Injective (fderiv ℝ (χ.embedding w) e) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨v, u⟩ h
  have hu : u = 0 := by
    rw [fderiv_embedding] at h
    exact congrArg (fun a : Ambient (r + 1) (n + 1) l => a.2.2) h
  subst hu
  rw [fderiv_embedding_vertical] at h
  have hv : χ.deriv (ambientTime w e.2, e.1) v = 0 :=
    Prod.ext (congrArg (fun a : Ambient (r + 1) (n + 1) l => a.1) h)
      (congrArg (fun a : Ambient (r + 1) (n + 1) l => a.2.1) h)
  rw [(injective_iff_map_eq_zero _).1 (χ.deriv_injective _) v hv]
  rfl

/-- The equation of the extended simplex in the parameter space. -/
def simplexEquation (e : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) : Fin 1 → ℝ :=
  fun _ => (∑ i, e.2 i) - 1

/-- It is a local equation of the parameter space, with derivative the sum of the simplex
coordinates. -/
theorem isLocalEquation_simplexEquation (e : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    IsLocalEquation {e : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) | ∑ i, e.2 i = 1} e
        simplexEquation ∧
      ∀ u, fderiv ℝ simplexEquation e u = fun _ => ∑ i, u.2 i := by
  have hF : ∀ u, fderiv ℝ simplexEquation e u = fun _ => ∑ i, u.2 i := by
    intro u
    let L : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) →L[ℝ] Fin 1 → ℝ :=
      ContinuousLinearMap.pi fun _ => ∑ i, (ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ _ _)
    have hL : simplexEquation = fun z => L z - fun _ => 1 := by
      funext z i
      simp [simplexEquation, L]
    rw [hL, fderiv_clm_sub_const]
    funext i
    simp [L]
  refine ⟨⟨by unfold simplexEquation; fun_prop, fun y => ⟨(0, Pi.single 0 (y 0)), ?_⟩,
    Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩, hF⟩
  · rw [hF]
    funext i
    simp [Fin.fin_one_eq_zero i]
  · ext z
    simp [simplexEquation, funext_iff, sub_eq_zero]

variable {χ w} {J J' : ∀ i, IntSimplex (k i) 0}

/-- The coordinates of a point of the manifold in the parameter space. -/
def param (χ : BdryChart n r) (w : Fin (l + 1) → ℝ) (x : Total (r + 1) (n + 1) l) :
    (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) :=
  (χ.coord (ExtSimplex.stepTime w x.2.2, x.1, x.2.1), x.2.2.1)

/-- A point of the manifold is the image of its coordinates. -/
theorem embedding_param {x : Total (r + 1) (n + 1) l} (hx : x ∈ χ.manifold w J J') :
    χ.embedding w (χ.param w x) = x.toAmbient := by
  simp only [embedding, param, ambientTime_val, hx.2]
  rfl

/-- Near the coordinates of a point of the manifold the embedding maps the parameters into the
manifold, and near the point it maps onto it. -/
theorem eventually_image {x : Total (r + 1) (n + 1) l} (hx : x ∈ χ.manifold w J J') :
    (∀ᶠ z in 𝓝 (χ.param w x), (∑ i, z.2 i) = 1 →
      χ.embedding w z ∈ Total.toAmbient '' χ.manifold w J J') ∧
    ∀ W ∈ 𝓝 (χ.param w x), ∀ᶠ y in 𝓝 (χ.embedding w (χ.param w x)),
      y ∈ Total.toAmbient '' χ.manifold w J J' →
        y ∈ χ.embedding w '' ({e | ∑ i, e.2 i = 1} ∩ W) := by
  obtain ⟨U, hUo, hU⟩ := exists_isOpen_ambient_box (r + 1) (moving J J' w)
  refine ⟨?_, fun W hW => ?_⟩
  · have hxU : χ.embedding w (χ.param w x) ∈ U := by
      rw [embedding_param hx]
      exact (hU x).2 (mem_boxFamily_moving.2 hx.1)
    filter_upwards [(χ.contDiff_embedding w).continuous.continuousAt.preimage_mem_nhds
      (hUo.mem_nhds hxU)] with z hz hsum
    let y : Total (r + 1) (n + 1) l :=
      ((χ.pos (ambientTime w z.2, z.1)).1, (χ.pos (ambientTime w z.2, z.1)).2, ⟨z.2, hsum⟩)
    refine ⟨y, ⟨mem_boxFamily_moving.1 ((hU y).1 hz), ?_⟩, rfl⟩
    have hτ : ExtSimplex.stepTime w y.2.2 = ambientTime w z.2 := (ambientTime_val w y.2.2).symm
    rw [hτ]
    exact congrArg (fun p => χ.pos (ambientTime w z.2, p))
      (χ.coord_pos (ambientTime w z.2, z.1))
  · let ρ : Ambient (r + 1) (n + 1) l → (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) :=
      fun a => (χ.coord (ambientTime w a.2.2, a.1, a.2.1), a.2.2)
    have hρ : Continuous ρ :=
      (χ.contDiff_coord.continuous.comp (((contDiff_ambientTime w).continuous.comp
        (continuous_snd.comp continuous_snd)).prodMk (continuous_fst.prodMk
          (continuous_fst.comp continuous_snd)))).prodMk (continuous_snd.comp continuous_snd)
    have hρy : ∀ y : Total (r + 1) (n + 1) l, ρ y.toAmbient = χ.param w y := fun y => by
      simp only [ρ, param, Total.toAmbient, ambientTime_val]
    have hρx : ρ (χ.embedding w (χ.param w x)) = χ.param w x := by
      rw [embedding_param hx, hρy]
    filter_upwards [hρ.continuousAt.preimage_mem_nhds (hρx.symm ▸ hW)] with y hyW
    rintro ⟨z, hz, rfl⟩
    exact ⟨χ.param w z, ⟨z.2.2.2, hρy z ▸ hyW⟩, embedding_param hz⟩

/-- The vertical space at a point of the manifold is the image of the derivative. -/
theorem mem_verticalSpace_manifold {x : Total (r + 1) (n + 1) l} (hx : x ∈ χ.manifold w J J')
    (u : (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
    u ∈ verticalSpace (χ.manifold w J J') x ↔
      ∃ v, χ.deriv (ExtSimplex.stepTime w x.2.2,
        χ.coord (ExtSimplex.stepTime w x.2.2, x.1, x.2.1)) v = u := by
  obtain ⟨hF, hd⟩ := isLocalEquation_simplexEquation (χ.param w x)
  obtain ⟨h1, h2⟩ := eventually_image hx
  have hmem : χ.param w x ∈ {e : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) | ∑ i, e.2 i = 1} :=
    x.2.2.2
  change (u.1, u.2, (0 : Fin (l + 1) → ℝ)) ∈
    tangentSpace (Total.toAmbient '' χ.manifold w J J') x.toAmbient ↔ _
  rw [← embedding_param hx, tangentSpace_image hF hmem (χ.contDiff_embedding w)
    (χ.fderiv_embedding_injective w _) h1 h2, tangentSpace_eq_ker hF hmem, Submodule.mem_map]
  have hτ : ambientTime w (χ.param w x).2 = ExtSimplex.stepTime w x.2.2 := ambientTime_val w _
  constructor
  · rintro ⟨⟨v, h⟩, -, he⟩
    have hh : h = 0 := by
      rw [ContinuousLinearMap.coe_coe, fderiv_embedding] at he
      exact congrArg (fun a : Ambient (r + 1) (n + 1) l => a.2.2) he
    subst hh
    rw [ContinuousLinearMap.coe_coe, fderiv_embedding_vertical, hτ] at he
    exact ⟨v, Prod.ext (congrArg (fun a : Ambient (r + 1) (n + 1) l => a.1) he)
      (congrArg (fun a : Ambient (r + 1) (n + 1) l => a.2.1) he)⟩
  · rintro ⟨v, rfl⟩
    refine ⟨(v, 0), LinearMap.mem_ker.2 ?_, ?_⟩
    · rw [ContinuousLinearMap.coe_coe, hd]
      funext i
      simp
    · rw [ContinuousLinearMap.coe_coe, fderiv_embedding_vertical, hτ]
      rfl

/-- The time over the extended simplex lies in `[0, 1]`. -/
theorem stepTime_mem_Icc (s : ExtSimplex l) : ExtSimplex.stepTime w s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The manifold is bounded in `ℝ^(r+1)`. -/
theorem isBounded_fst_manifold (h : χ.IsBordism J J') :
    Bornology.IsBounded (Prod.fst '' χ.manifold w J J') := by
  obtain ⟨R, hR⟩ := h.isBounded
  refine isBounded_iff_forall_norm_le.2 ⟨R, ?_⟩
  rintro _ ⟨x, ⟨hbox, heq⟩, rfl⟩
  have h₂ : (χ.pos (ExtSimplex.stepTime w x.2.2,
      χ.coord (ExtSimplex.stepTime w x.2.2, x.1, x.2.1))).2 = x.2.1 := congrArg Prod.snd heq
  have h' := hR _ (stepTime_mem_Icc x.2.2) _ (h₂.symm ▸ hbox)
  rwa [heq] at h'

/-- The manifold is closed over the box. -/
theorem mem_manifold_of_mem_closure {x : Total (r + 1) (n + 1) l}
    (hx : x ∈ closure (χ.manifold w J J')) (hbox : x.2 ∈ boxFamily (moving J J' w)) :
    x ∈ χ.manifold w J J' := by
  refine ⟨mem_boxFamily_moving.1 hbox, ?_⟩
  have hτ : Continuous fun y : Total (r + 1) (n + 1) l => ExtSimplex.stepTime w y.2.2 := by
    simp only [← ambientTime_val]
    exact (contDiff_ambientTime w).continuous.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hy : Continuous fun y : Total (r + 1) (n + 1) l => (y.1, y.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  exact (isClosed_eq (χ.contDiff_pos.continuous.comp (hτ.prodMk
    (χ.contDiff_coord.continuous.comp (hτ.prodMk hy)))) hy).closure_subset_iff.2
      (fun _ h => h.2) hx

/-- Submersivity of a projection on the manifold, from the parameters. -/
theorem isSubmersiveOnAt_manifold {x : Total (r + 1) (n + 1) l} (hx : x ∈ χ.manifold w J J')
    {G : Type*} [AddCommGroup G] [Module ℝ G] (p : Ambient (r + 1) (n + 1) l →ₗ[ℝ] G)
    (T : Submodule ℝ G)
    (hmaps : ∀ u, ∑ i, u.2 i = 0 → p (fderiv ℝ (χ.embedding w) (χ.param w x) u) ∈ T)
    (hsurj : ∀ t ∈ T, ∃ u, ∑ i, u.2 i = 0 ∧
      p (fderiv ℝ (χ.embedding w) (χ.param w x) u) = t) :
    IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' χ.manifold w J J') p T x.toAmbient := by
  obtain ⟨hF, hd⟩ := isLocalEquation_simplexEquation (χ.param w x)
  obtain ⟨h1, h2⟩ := eventually_image hx
  rw [← embedding_param hx]
  refine IsSubmersiveOnAt.image
    (p := p ∘ₗ (fderiv ℝ (χ.embedding w) (χ.param w x)).toLinearMap)
    ⟨x.2.2.2, 1, simplexEquation, ?_, hF, fun u hu => hmaps u ?_, fun t ht => ?_⟩
    (χ.contDiff_embedding w) (χ.fderiv_embedding_injective w _) h1 h2 fun _ => rfl
  · simp [Module.finrank_prod]
    omega
  · rw [hd] at hu
    exact congrFun hu 0
  · obtain ⟨u, hu, hpu⟩ := hsurj t ht
    exact ⟨u, by rw [hd, hu]; rfl, hpu⟩

/-- The manifold of a chart as a simplex of embedded bordisms. -/
def manifoldSimplex (h : χ.IsBordism J J') (w : Fin (l + 1) → ℝ) :
    PBordSimplex (r + 1) (n + 1) (n + 1) k l where
  I := moving J J' w
  M := χ.manifold w J J'
  subset_box _ hx := mem_boxFamily_moving.2 hx.1
  isBounded := isBounded_fst_manifold h
  isClosed _ hx hbox := mem_manifold_of_mem_closure hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (isBounded_fst_manifold h)
      (fun _ hx hbox => mem_manifold_of_mem_closure hx hbox) hK hKc
  submersion x hx := isSubmersiveOnAt_manifold hx _ _
    (fun u hu => by
      rw [mem_simplexDirection, fderiv_embedding]
      exact hu)
    fun t ht => ⟨(0, t), (mem_simplexDirection _).1 ht, by
      rw [fderiv_embedding]
      rfl⟩
  cut_submersive i j x hx h₁ h₂ := isSubmersiveOnAt_manifold hx _ _
    (fun u hu => ⟨trivial, (mem_simplexDirection _).2 (by
      rw [fderiv_embedding]
      exact hu)⟩)
    fun t ht => by
      have heq : (χ.pos (ExtSimplex.stepTime w x.2.2,
          χ.coord (ExtSimplex.stepTime w x.2.2, x.1, x.2.1))).2 = x.2.1 := congrArg Prod.snd hx.2
      rw [moving_a, ← heq] at h₁
      rw [moving_b, ← heq] at h₂
      let u : Fin (n + 1) → ℝ := (fderiv ℝ (χ.embedding w) (χ.param w x) (0, t.2)).2.1
      obtain ⟨v, hv⟩ := h.cut i j _ (stepTime_mem_Icc x.2.2) _ (heq.symm ▸ hx.1) h₁ h₂
        fun m => (if hm : i ≤ m then t.1 ⟨m, hm⟩ else 0) - u m
      refine ⟨(v, 0) + (0, t.2), by simpa using (mem_simplexDirection _).1 ht.2, ?_⟩
      rw [map_add, map_add, fderiv_embedding_vertical]
      refine Prod.ext (funext fun m => ?_) ?_
      · have hτ : ambientTime w (χ.param w x).2 = ExtSimplex.stepTime w x.2.2 :=
          ambientTime_val w _
        show (χ.deriv (ambientTime w (χ.param w x).2, (χ.param w x).1) v).2 m.1 + u m.1 = t.1 m
        rw [hτ]
        simp only [param]
        rw [hv m.1 m.2, dif_pos m.2, sub_add_cancel]
      · show (0 : Fin (l + 1) → ℝ) + (fderiv ℝ (χ.embedding w) (χ.param w x) (0, t.2)).2.2 = t.2
        rw [fderiv_embedding, zero_add]

variable (χ) in
/-- The graph of a chart over moving intervals: over a point of the manifold the combinations of
its frame. -/
def graph (w : Fin (l + 1) → ℝ) (J J' : ∀ i, IntSimplex (k i) 0) : Set (FrGraph n (n + 1) l) :=
  {z | z.1.1.2.1 ∈ box J J' (ExtSimplex.stepTime w z.1.1.2.2) ∧ ∃ p,
    (z.1.1.1, z.1.1.2.1) =
        extendZeroProd (r + 1) (n + 1) (χ.pos (ExtSimplex.stepTime w z.1.1.2.2, p)) ∧
      z.1.2 = extendZeroProd (r + 1) (n + 1)
        (∑ i, frameCoord z i • χ.frame (ExtSimplex.stepTime w z.1.1.2.2, p) i)}

/-- The manifold of a chart has a framing whose graph is that of the chart. -/
theorem exists_strSimplex (h : χ.IsBordism J J') (w : Fin (l + 1) → ℝ) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) (n + 1) k l,
      σ.I = moving J J' w ∧ σ.graphInf = χ.graph w J J' := by
  let L : (manifoldSimplex h w).M → Fin (n + 1) →
      (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ) := fun x =>
    χ.frame (ExtSimplex.stepTime w x.1.2.2,
      χ.coord (ExtSimplex.stepTime w x.1.2.2, x.1.1, x.1.2.1))
  have hτ : Continuous fun s : ExtSimplex l => ExtSimplex.stepTime w s := by
    simp only [← ambientTime_val]
    exact (contDiff_ambientTime w).continuous.comp continuous_subtype_val
  have hτ' : Continuous fun x : (manifoldSimplex h w).M => ExtSimplex.stepTime w x.1.2.2 :=
    hτ.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hL : Continuous L := χ.continuous_frame.comp (hτ'.prodMk (χ.contDiff_coord.continuous.comp
    (hτ'.prodMk ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))))
  obtain ⟨σ, hσ, hG⟩ := exists_strSimplex_frame (manifoldSimplex h w) L hL
    (fun x _ => (mem_verticalSpace_manifold x.2 _).2 ⟨_, rfl⟩)
    fun x => χ.linearIndependent_frame _
  refine ⟨σ, by rw [hσ]; rfl, hG.trans ?_⟩
  ext z
  constructor
  · rintro ⟨x, h₁, h₂⟩
    have h₃ : z.1.1.2 = x.1.2 := congrArg Prod.snd h₁
    refine ⟨h₃ ▸ x.2.1, χ.coord (ExtSimplex.stepTime w x.1.2.2, x.1.1, x.1.2.1), ?_, ?_⟩
    · rw [h₁]
      change _ = extendZeroProd (r + 1) (n + 1) (χ.pos (ExtSimplex.stepTime w x.1.2.2, _))
      rw [x.2.2]
      rfl
    · rw [h₃]
      exact h₂
  · rintro ⟨hbox, p, h₁, h₂⟩
    let τ := ExtSimplex.stepTime w z.1.1.2.2
    have ht : (χ.pos (τ, p)).2 = z.1.1.2.1 := (congrArg Prod.snd h₁).symm
    let x : Total (r + 1) (n + 1) l := ((χ.pos (τ, p)).1, z.1.1.2)
    have hx : x ∈ χ.manifold w J J' := by
      refine ⟨hbox, ?_⟩
      change χ.pos (τ, χ.coord (τ, (χ.pos (τ, p)).1, z.1.1.2.1)) = _
      rw [← ht]
      exact congrArg (fun u => χ.pos (τ, u)) (χ.coord_pos (τ, p))
    refine ⟨⟨x, hx⟩, Prod.ext (congrArg Prod.fst h₁ :) rfl, ?_⟩
    change z.1.2 = extendZeroProd (r + 1) (n + 1)
      (∑ i, frameCoord z i • χ.frame (τ, χ.coord (τ, (χ.pos (τ, p)).1, z.1.1.2.1)) i)
    rw [← ht]
    exact (congrArg (fun u => extendZeroProd (r + 1) (n + 1)
      (∑ i, frameCoord z i • χ.frame (τ, u) i)) (χ.coord_pos (τ, p))).symm ▸ h₂

/-- A chart meets the hyperplane transversally, also inside the cuts, and is inward framed. -/
theorem isTransverse_graph (h : χ.IsCell J J') (w : Fin (l + 1) → ℝ) :
    GraphInf.IsTransverse (moving J J' w) (χ.graph w J J') ∧
      GraphInf.IsInwardFramed (χ.graph w J J') := by
  have key : ∀ z ∈ χ.graph w J J', ∀ p,
      (z.1.1.1, z.1.1.2.1) =
        extendZeroProd (r + 1) (n + 1) (χ.pos (ExtSimplex.stepTime w z.1.1.2.2, p)) →
      ∀ v, ∃ z' ∈ χ.graph w J J', z'.1.1 = z.1.1 ∧ z'.1.2 = extendZeroProd (r + 1) (n + 1)
        (χ.deriv (ExtSimplex.stepTime w z.1.1.2.2, p) v) := by
    rintro z ⟨hbox, -⟩ p hp v
    let q := (ExtSimplex.stepTime w z.1.1.2.2, p)
    let b := basisOfLinearIndependentOfCardEqFinrank (χ.linearIndependent_basis q)
      (by simp)
    refine ⟨((z.1.1, extendZeroProd (r + 1) (n + 1) (χ.deriv q v)),
        TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 fun i => b.repr v i)),
      ⟨hbox, p, hp, ?_⟩, rfl, rfl⟩
    have hv : ∑ i, b.repr v i • χ.basis q i = v := by
      conv_rhs => rw [← b.sum_repr v]
      simp [b]
    show extendZeroProd (r + 1) (n + 1) (χ.deriv q v) = extendZeroProd (r + 1) (n + 1)
      (∑ i, b.repr v i • χ.deriv q (χ.basis q i))
    conv_lhs => rw [← hv, map_sum]
    simp
  have hzero : ∀ z ∈ χ.graph w J J', ∀ p,
      (z.1.1.1, z.1.1.2.1) =
        extendZeroProd (r + 1) (n + 1) (χ.pos (ExtSimplex.stepTime w z.1.1.2.2, p)) →
      (χ.pos (ExtSimplex.stepTime w z.1.1.2.2, p)).2 ∈
          box J J' (ExtSimplex.stepTime w z.1.1.2.2) ∧
        (χ.pos (ExtSimplex.stepTime w z.1.1.2.2, p)).2 = z.1.1.2.1 ∧
          z.1.1.1 0 = (χ.pos (ExtSimplex.stepTime w z.1.1.2.2, p)).1 0 := by
    rintro z ⟨hbox, -⟩ p hp
    have h2 := congrArg Prod.snd hp
    refine ⟨h2 ▸ hbox, h2.symm, ?_⟩
    rw [congrArg Prod.fst hp]
    simp [extendZeroProd, extendZero]
  refine ⟨⟨fun z hz h0 => ?_, fun i j z hz h0 h₁ h₂ => ?_⟩, fun z hz h0 => ?_⟩
  · obtain ⟨-, p, hp, -⟩ := id hz
    obtain ⟨hb, -, hx⟩ := hzero z hz p hp
    obtain ⟨v, hv⟩ := h.wall _ (stepTime_mem_Icc _) p hb (hx.symm.trans h0)
    obtain ⟨z', hz', hpt, hvec⟩ := key z hz p hp v
    refine ⟨z', hz', hpt, ?_⟩
    rw [hvec]
    simpa [extendZeroProd, extendZero] using hv
  · obtain ⟨-, p, hp, -⟩ := id hz
    obtain ⟨hb, ht, hx⟩ := hzero z hz p hp
    rw [moving_a, ← ht] at h₁
    rw [moving_b, ← ht] at h₂
    obtain ⟨v, hv, hv'⟩ := h.cut_wall i j _ (stepTime_mem_Icc _) p hb (hx.symm.trans h0) h₁ h₂
    obtain ⟨z', hz', hpt, hvec⟩ := key z hz p hp v
    refine ⟨z', hz', hpt, ?_, fun m hm => ?_⟩
    · rw [hvec]
      simpa [extendZeroProd, extendZero] using hv
    · rw [hvec]
      exact hv' m hm
  · obtain ⟨-, p, hp, hvec⟩ := id hz
    obtain ⟨hb, -, hx⟩ := hzero z hz p hp
    have h' := h.inward _ (stepTime_mem_Icc _) p hb (hx.symm.trans h0) fun i => frameCoord z i
    refine h'.trans (congrArg (fun a => SignType.sign a) ?_)
    rw [hvec]
    exact (fun u : (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      (by simp [extendZeroProd, extendZero] :
        u.1 0 = (extendZeroProd (r + 1) (n + 1) u).1 0)) _

/-- The cell of a chart over moving intervals: the part of its graph in the half-space. -/
def cell (h : χ.IsCell J J') (w : Fin (l + 1) → ℝ) : StableFrBdryTuple n (n + 1) 1 k l :=
  ⟨⟨(moving J J' w, fun _ => χ.graph w J J' ∩ GraphInf.halfSpace _ _ (n + 1) l),
    ⟨⟨(moving J J' w, fun _ => χ.graph w J J'),
      ⟨r + 1, fun _ => exists_strSimplex h.toIsBordism w⟩, Subsingleton.pairwise⟩, rfl,
      fun _ => (isTransverse_graph h w).1, fun _ => rfl⟩⟩,
    fun _ z hz h0 => (isTransverse_graph h w).2 z hz.1 h0⟩

/-- Cells pull back to cells along maps of vertex sets. -/
theorem cell_spatial (h : χ.IsCell J J') (w : Fin (l + 1) → ℝ)
    (f : Fin (l' + 1) → Fin (l + 1)) : (cell h w).spatial f = cell h (w ∘ f) := by
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun _ => ?_)))
  · refine (IntSimplex.conv_spatial f w _ _).trans ?_
    exact congrArg₂ (IntSimplex.conv (w ∘ f)) (IntSimplex.spatial_comp f _ (J i)).symm
      (IntSimplex.spatial_comp f _ (J' i)).symm
  · ext z
    simp only [cell, StableFrBdryTuple.spatial, StableBdryTuple.spatial, graph, Set.mem_preimage,
      Set.mem_inter_iff, Set.mem_ofPred_eq, GraphInf.map, TotalInf.map, GraphInf.halfSpace,
      ExtSimplex.stepTime_map, frameCoord]

/-- A cell cut down to selected intervals is a cell. -/
theorem cell_reindex (h : χ.IsCell J J') (w : Fin (l + 1) → ℝ)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    (cell h w).reindex g = cell (h.reindex g) w := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun _ => ?_)))
  ext z
  have hb : z.1.1.2 ∈ boxFamily (fun i => (moving J J' w i).reindex (g i)) ↔
      z.1.1.2.1 ∈ box (fun i => (J i).reindex (g i)) (fun i => (J' i).reindex (g i))
        (ExtSimplex.stepTime w z.1.1.2.2) :=
    mem_boxFamily_moving (J := fun i => (J i).reindex (g i)) (J' := fun i => (J' i).reindex (g i))
  constructor
  · rintro ⟨⟨⟨_, hp⟩, hhalf⟩, hbox⟩
    exact ⟨⟨hb.1 hbox, hp⟩, hhalf⟩
  · rintro ⟨⟨hbox, hp⟩, hhalf⟩
    exact ⟨⟨⟨mem_box_of_reindex g (stepTime_mem_Icc _) hbox, hp⟩, hhalf⟩, hb.2 hbox⟩

/-- Cells of two charts agree when their intervals do and, at the points of either in the box and
the half-space, the charts and their frames do in `ℝ^∞`. -/
theorem cell_eq_cell {r' : ℕ} {χ' : BdryChart n r'} {I I' : ∀ i, IntSimplex (k i) 0}
    (h : χ.IsCell J J') (h' : χ'.IsCell I I') (w w' : Fin (l + 1) → ℝ)
    (hI : moving J J' w = moving I I' w')
    (hχ : ∀ (s : ExtSimplex l) (p : Fin (n + 1) → ℝ),
      ((χ.pos (ExtSimplex.stepTime w s, p)).2 ∈ box J J' (ExtSimplex.stepTime w s) ∧
          0 ≤ (χ.pos (ExtSimplex.stepTime w s, p)).1 0 ∨
        (χ'.pos (ExtSimplex.stepTime w' s, p)).2 ∈ box I I' (ExtSimplex.stepTime w' s) ∧
          0 ≤ (χ'.pos (ExtSimplex.stepTime w' s, p)).1 0) →
      extendZeroProd (r + 1) (n + 1) (χ.pos (ExtSimplex.stepTime w s, p)) =
          extendZeroProd (r' + 1) (n + 1) (χ'.pos (ExtSimplex.stepTime w' s, p)) ∧
        ∀ i, extendZeroProd (r + 1) (n + 1) (χ.frame (ExtSimplex.stepTime w s, p) i) =
          extendZeroProd (r' + 1) (n + 1) (χ'.frame (ExtSimplex.stepTime w' s, p) i)) :
    cell h w = cell h' w' := by
  refine Subtype.ext (Subtype.ext (Prod.ext hI (funext fun _ => Set.ext fun z => ?_)))
  have hb : z.1.1.2.1 ∈ box J J' (ExtSimplex.stepTime w z.1.1.2.2) ↔
      z.1.1.2.1 ∈ box I I' (ExtSimplex.stepTime w' z.1.1.2.2) := by
    rw [← mem_boxFamily_moving (q := z.1.1.2), hI, mem_boxFamily_moving]
  constructor
  · rintro ⟨⟨hbox, p, hp, hv⟩, hhalf⟩
    have h0 : 0 ≤ (χ.pos (ExtSimplex.stepTime w z.1.1.2.2, p)).1 0 := by
      have hh : 0 ≤ z.1.1.1 0 := hhalf
      rw [(congrArg (fun u : (ℕ → ℝ) × (Fin (n + 1) → ℝ) => u.1) hp :)] at hh
      simpa [extendZeroProd, extendZero] using hh
    obtain ⟨h₁, h₂⟩ := hχ z.1.1.2.2 p (Or.inl ⟨(congrArg Prod.snd hp :) ▸ hbox, h0⟩)
    refine ⟨⟨hb.1 hbox, p, hp.trans h₁, ?_⟩, hhalf⟩
    rw [hv, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h₂]
  · rintro ⟨⟨hbox, p, hp, hv⟩, hhalf⟩
    have h0 : 0 ≤ (χ'.pos (ExtSimplex.stepTime w' z.1.1.2.2, p)).1 0 := by
      have hh : 0 ≤ z.1.1.1 0 := hhalf
      rw [(congrArg (fun u : (ℕ → ℝ) × (Fin (n + 1) → ℝ) => u.1) hp :)] at hh
      simpa [extendZeroProd, extendZero] using hh
    obtain ⟨h₁, h₂⟩ := hχ z.1.1.2.2 p (Or.inr ⟨(congrArg Prod.snd hp :) ▸ hbox, h0⟩)
    refine ⟨⟨hb.2 hbox, p, hp.trans h₁.symm, ?_⟩, hhalf⟩
    rw [hv, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h₂]

/-- The cells at the two ends of a chart are joined by an edge. -/
theorem π₀_mk_cell_eq {K : Fin (n + 1) → SimplexCategory}
    {I I' : ∀ i, IntSimplex (K i).len 0} (h : χ.IsCell I I') :
    SSet.π₀.mk (X := ((freeBoundaryBord n).obj (1 : ℕ)).obj (op K)) (cell h fun _ : Fin 1 => 0) =
      SSet.π₀.mk (cell h fun _ : Fin 1 => (1 : ℝ)) := by
  refine SSet.π₀.sound (SSet.Edge.mk
    (X := ((freeBoundaryBord n).obj (1 : ℕ)).obj (op K)) (cell h ![(0 : ℝ), 1]) ?_ ?_)
  · exact (cell_spatial h _ _).trans (congrArg (cell h) (funext fun j => by fin_cases j; rfl))
  · exact (cell_spatial h _ _).trans (congrArg (cell h) (funext fun j => by fin_cases j; rfl))

end BdryChart

end HigherFusion
