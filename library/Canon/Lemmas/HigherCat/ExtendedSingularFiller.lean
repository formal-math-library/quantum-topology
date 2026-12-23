/-
The extended singular complex of a weakly contractible space has fillers for all boundaries.
-/
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.HomotopyGroup.Sphere
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Boundary fillers in the extended singular complex of a weakly contractible space

Let `X` be a non-empty space all of whose homotopy groups and whose set of path components are
trivial. A map of the boundary of the extended simplex, given face by face, then extends over
the extended simplex: on the standard simplex, a ball, because maps of spheres to `X` are
null-homotopic, and outside it by a retraction of each region of constant signs of the
coordinates onto its walls.

* `HigherBord.ExtSimplex.exists_boundary_filler`: the extension.
* `HigherCat.extSing.exists_boundary_filler`: every map from `∂Δ[n]` to the extended singular
  complex of `X` extends over `Δ[n]`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherBord

namespace ExtSimplex

open Metric

variable {l : ℕ}

/-- The coordinates of a point of the extended simplex other than the first, as a point of
Euclidean space. -/
noncomputable def tailCoord (x : ExtSimplex (l + 1)) : EuclideanSpace ℝ (Fin (l + 1)) :=
  WithLp.toLp 2 fun i => x.1 i.succ

/-- The point of the extended simplex with given coordinates other than the first. -/
noncomputable def ofTailCoord (v : EuclideanSpace ℝ (Fin (l + 1))) : ExtSimplex (l + 1) :=
  ⟨Fin.cons (1 - ∑ i, v i) (fun i => v i), by simp [Fin.sum_univ_succ]⟩

/-- The tail coordinates determine the point of the extended simplex. -/
theorem ofTailCoord_tailCoord (x : ExtSimplex (l + 1)) : ofTailCoord (tailCoord x) = x := by
  apply ext
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · have h := x.2
    rw [Fin.sum_univ_succ] at h
    simp only [ofTailCoord, tailCoord, Fin.cons_zero]
    linarith
  · simp [ofTailCoord, tailCoord]

/-- The tail coordinates depend continuously on the point. -/
theorem continuous_tailCoord : Continuous (tailCoord (l := l)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)

/-- The point with given tail coordinates depends continuously on them. -/
theorem continuous_ofTailCoord : Continuous (ofTailCoord (l := l)) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero]
    fun_prop
  · simp only [Fin.cons_succ]
    fun_prop

/-- The standard simplex in the tail coordinates. -/
def tailSimplex (l : ℕ) : Set (EuclideanSpace ℝ (Fin (l + 1))) :=
  {v | ∀ j, 0 ≤ (ofTailCoord v).1 j}

/-- Each barycentric coordinate is affine in the tail coordinates. -/
theorem ofTailCoord_combo (v w : EuclideanSpace ℝ (Fin (l + 1))) {a b : ℝ} (hab : a + b = 1)
    (j : Fin (l + 2)) :
    (ofTailCoord (a • v + b • w)).1 j = a * (ofTailCoord v).1 j + b * (ofTailCoord w).1 j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [ofTailCoord, Fin.cons_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination (-1 : ℝ) * hab
  · simp [ofTailCoord]

/-- The standard simplex in the tail coordinates is convex. -/
theorem convex_tailSimplex : Convex ℝ (tailSimplex l) := by
  intro v hv w hw a b ha hb hab j
  rw [ofTailCoord_combo v w hab j]
  exact add_nonneg (mul_nonneg ha (hv j)) (mul_nonneg hb (hw j))

/-- The standard simplex in the tail coordinates is closed. -/
theorem isClosed_tailSimplex : IsClosed (tailSimplex l) := by
  have h : tailSimplex l = ⋂ j, {v | 0 ≤ (ofTailCoord v).1 j} := by
    ext v
    simp [tailSimplex]
  rw [h]
  exact isClosed_iInter fun j => isClosed_le continuous_const
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_ofTailCoord))

/-- The standard simplex in the tail coordinates is bounded. -/
theorem isBounded_tailSimplex : Bornology.IsBounded (tailSimplex l) := by
  refine (isBounded_iff_forall_norm_le).2 ⟨Real.sqrt (l + 1), fun v hv => ?_⟩
  have hle : ∀ i, v i ≤ 1 := fun i => by
    have h0 := hv 0
    have h1 : v i ≤ ∑ k, v k :=
      Finset.single_le_sum (fun k _ => by simpa [ofTailCoord] using hv k.succ) (Finset.mem_univ i)
    simp only [ofTailCoord, Fin.cons_zero] at h0
    linarith
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin (l + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have : 0 ≤ v i := by simpa [ofTailCoord] using hv i.succ
        rw [Real.norm_eq_abs, abs_of_nonneg this]
        nlinarith [hle i]
    _ = (l : ℝ) + 1 := by simp

/-- Where all barycentric coordinates are positive is the interior of the standard simplex. -/
theorem interior_tailSimplex :
    interior (tailSimplex l) = {v | ∀ j, 0 < (ofTailCoord v).1 j} := by
  refine subset_antisymm (fun v hv j => ?_) ?_
  · refine lt_of_le_of_ne (interior_subset hv j) fun h0 => ?_
    obtain ⟨w, hw⟩ : ∃ w, 0 < (ofTailCoord w).1 j := by
      refine Fin.cases ⟨0, by simp [ofTailCoord]⟩ (fun i => ?_) j
      exact ⟨EuclideanSpace.single i 1, by simp [ofTailCoord]⟩
    have hc : Continuous fun t : ℝ => (1 + t) • v + (-t) • w := by fun_prop
    have hmem : ∀ᶠ t in nhds (0 : ℝ), (1 + t) • v + (-t) • w ∈ tailSimplex l := by
      apply hc.continuousAt.eventually_mem
      simpa using mem_interior_iff_mem_nhds.1 hv
    obtain ⟨t, ht, htpos⟩ := ((hmem.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have h := ht j
    rw [ofTailCoord_combo v w (by ring) j, ← h0] at h
    nlinarith [show (0 : ℝ) < t from htpos]
  · refine interior_maximal (fun v hv j => (hv j).le) ?_
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_ofTailCoord))

/-- A homeomorphism of the tail coordinates takes the standard simplex to the unit ball, the
points with a vanishing coordinate to the unit sphere. -/
theorem exists_homeomorph_ball :
    ∃ h : EuclideanSpace ℝ (Fin (l + 1)) ≃ₜ EuclideanSpace ℝ (Fin (l + 1)),
      (∀ v ∈ tailSimplex l, (∃ j, (ofTailCoord v).1 j = 0) → ‖h v‖ = 1) ∧
        ∀ y, ‖y‖ = 1 →
          h.symm y ∈ tailSimplex l ∧ ∃ j, (ofTailCoord (h.symm y)).1 j = 0 := by
  have hne : (interior (tailSimplex l)).Nonempty := by
    refine ⟨WithLp.toLp 2 fun _ => (1 : ℝ) / (l + 2), ?_⟩
    rw [interior_tailSimplex]
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [ofTailCoord, Fin.cons_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [sub_pos]
      push_cast
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    · simp only [ofTailCoord, Fin.cons_succ]
      positivity
  obtain ⟨h, -, -, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_tailSimplex (l := l)) hne isBounded_tailSimplex
  have hfr : frontier (tailSimplex l) =
      {v | v ∈ tailSimplex l ∧ ∃ j, (ofTailCoord v).1 j = 0} := by
    rw [isClosed_tailSimplex.frontier_eq, interior_tailSimplex]
    ext v
    refine ⟨fun ⟨hv, hn⟩ => ⟨hv, ?_⟩, fun ⟨hv, j, hj⟩ => ⟨hv, fun hn => (hn j).ne' hj⟩⟩
    by_contra hj
    exact hn fun j => (hv j).lt_of_ne' fun h0 => hj ⟨j, h0⟩
  refine ⟨h, fun v hv hj => ?_, fun y hy => ?_⟩
  · have : h v ∈ h '' frontier (tailSimplex l) := Set.mem_image_of_mem _ (hfr ▸ ⟨hv, hj⟩)
    rw [hf] at this
    exact mem_sphere_zero_iff_norm.1 this
  · have : y ∈ h '' frontier (tailSimplex l) := hf ▸ mem_sphere_zero_iff_norm.2 hy
    obtain ⟨v, hv, rfl⟩ := this
    rw [h.symm_apply_apply]
    rwa [hfr] at hv

/-- A null-homotopic map of the unit sphere extends over Euclidean space. -/
theorem exists_extension_of_nullhomotopic {k : ℕ} {X : Type*} [TopologicalSpace X]
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin k)) 1, X)) (hg : g.Nullhomotopic) :
    ∃ G : C(EuclideanSpace ℝ (Fin k), X), ∀ y, G y.1 = g y := by
  obtain ⟨x₀, ⟨H⟩⟩ := hg
  classical
  let dir : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun y => ‖y‖⁻¹ • y
  have hdir : ∀ y : EuclideanSpace ℝ (Fin k), 1 / 2 ≤ ‖y‖ → dir y ∈ sphere 0 1 := fun y hy => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
  let τ : EuclideanSpace ℝ (Fin k) → unitInterval := fun y =>
    Set.projIcc 0 1 zero_le_one (2 - 2 * ‖y‖)
  let G : EuclideanSpace ℝ (Fin k) → X := fun y =>
    if hy : 1 / 2 ≤ ‖y‖ then H (τ y, ⟨dir y, hdir y hy⟩) else x₀
  have hG : Continuous G := by
    have hτ : Continuous τ := continuous_projIcc.comp (by fun_prop)
    let S : Bool → Set (EuclideanSpace ℝ (Fin k)) := fun b =>
      if b then {y | 1 / 2 ≤ ‖y‖} else {y | ‖y‖ ≤ 1 / 2}
    refine LocallyFinite.continuous (f := S) (locallyFinite_of_finite _) ?_ ?_ ?_
    · refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ?_
      rcases le_total (1 / 2) ‖y‖ with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    · rintro (_ | _)
      · exact isClosed_le continuous_norm continuous_const
      · exact isClosed_le continuous_const continuous_norm
    · rintro (_ | _)
      · refine (continuousOn_const (c := x₀)).congr fun y hy => ?_
        by_cases h : 1 / 2 ≤ ‖y‖
        · have hy' : ‖y‖ = 1 / 2 := le_antisymm hy h
          simp only [G, dif_pos h]
          have : τ y = 1 := by norm_num [τ, hy']
          rw [this, H.apply_one]
          rfl
        · simp only [G, dif_neg h]
      · rw [continuousOn_iff_continuous_domRestrict]
        have hd : Continuous fun y : ↥(S true) =>
            (⟨dir y.1, hdir y.1 y.2⟩ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) := by
          refine Continuous.subtype_mk ?_ _
          exact ((continuous_norm.comp continuous_subtype_val).inv₀ fun y => by
            have : (1 : ℝ) / 2 ≤ ‖y.1‖ := y.2
            exact ne_of_gt (lt_of_lt_of_le (by norm_num) this)).smul continuous_subtype_val
        refine (H.continuous.comp ((hτ.comp continuous_subtype_val).prodMk hd)).congr fun y => ?_
        have hy : (1 : ℝ) / 2 ≤ ‖y.1‖ := y.2
        simp only [Set.domRestrict_apply, G, dif_pos hy]
        rfl
  refine ⟨⟨G, hG⟩, fun y => ?_⟩
  have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  have h : (1 : ℝ) / 2 ≤ ‖y.1‖ := by rw [hy]; norm_num
  simp only [G, ContinuousMap.coe_mk, dif_pos h]
  have ht : τ y.1 = 0 := by simp [τ, hy]
  have hd : (⟨dir y.1, hdir y.1 h⟩ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) = y :=
    Subtype.ext (by simp [dir, hy])
  rw [ht, hd, H.apply_zero]

/-- The rate at which the `j`-th coordinate moves in the retraction of the region where exactly
the coordinates in `S` are not positive. -/
def wallRate (S : Finset (Fin (l + 2))) (j : Fin (l + 2)) : ℝ :=
  if j ∈ S then (Sᶜ.card : ℝ) else -(S.card : ℝ)

/-- The time after which the region of `S` is left. -/
noncomputable def wallTime (S : Finset (Fin (l + 2))) (x : ExtSimplex (l + 1)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j => -x.1 j / wallRate S j

/-- The rates sum to zero. -/
theorem sum_wallRate (S : Finset (Fin (l + 2))) : ∑ j, wallRate S j = 0 := by
  have h1 : ∑ j ∈ S, wallRate S j = ∑ _j ∈ S, (Sᶜ.card : ℝ) :=
    Finset.sum_congr rfl fun j hj => if_pos hj
  have h2 : ∑ j ∈ Sᶜ, wallRate S j = ∑ _j ∈ Sᶜ, -(S.card : ℝ) :=
    Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_compl.1 hj)
  rw [← S.sum_add_sum_compl, h1, h2]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- The retraction of the region of `S` onto its walls. -/
noncomputable def wallRetract (S : Finset (Fin (l + 2))) (x : ExtSimplex (l + 1)) :
    ExtSimplex (l + 1) :=
  ⟨fun j => x.1 j + wallTime S x * wallRate S j, by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_wallRate, mul_zero, add_zero]
    exact x.2⟩

/-- The retraction onto the walls is continuous. -/
theorem continuous_wallRetract (S : Finset (Fin (l + 2))) : Continuous (wallRetract S) := by
  have ht : Continuous (wallTime S) := by
    unfold wallTime
    exact Continuous.finset_inf'_apply _ fun j _ =>
      (((continuous_apply j).comp continuous_subtype_val).neg).div_const _
  exact Continuous.subtype_mk (continuous_pi fun j =>
    ((continuous_apply j).comp continuous_subtype_val).add (ht.mul continuous_const)) _

/-- The retraction takes its values in the walls. -/
theorem exists_wallRetract_eq_zero {S : Finset (Fin (l + 2))} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) (x : ExtSimplex (l + 1)) : ∃ j, (wallRetract S x).1 j = 0 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun j => -x.1 j / wallRate S j
  have hr : wallRate S j ≠ 0 := by
    unfold wallRate
    split_ifs
    · rw [Nat.cast_ne_zero, Finset.card_ne_zero, Finset.nonempty_iff_ne_empty, Ne,
        Finset.compl_eq_empty_iff]
      exact hS'
    · rw [neg_ne_zero, Nat.cast_ne_zero, Finset.card_ne_zero]
      exact hS
  refine ⟨j, ?_⟩
  change x.1 j + wallTime S x * wallRate S j = 0
  rw [show wallTime S x = -x.1 j / wallRate S j from hj, div_mul_cancel₀ _ hr, add_neg_cancel]

/-- The region of the points whose coordinates in `S` are not positive and whose other
coordinates are not negative. -/
def wallRegion (S : Finset (Fin (l + 2))) : Set (ExtSimplex (l + 1)) :=
  {x | (∀ j ∈ S, x.1 j ≤ 0) ∧ ∀ j ∉ S, 0 ≤ x.1 j}

/-- The regions are closed. -/
theorem isClosed_wallRegion (S : Finset (Fin (l + 2))) : IsClosed (wallRegion S) := by
  have h : wallRegion S = (⋂ j ∈ S, {x | (x : ExtSimplex (l + 1)).1 j ≤ 0}) ∩
      ⋂ j ∈ Sᶜ, {x | 0 ≤ (x : ExtSimplex (l + 1)).1 j} := by
    ext x
    simp [wallRegion]
  rw [h]
  exact (isClosed_biInter fun j _ => isClosed_le
    ((continuous_apply j).comp continuous_subtype_val) continuous_const).inter
    (isClosed_biInter fun j _ => isClosed_le continuous_const
      ((continuous_apply j).comp continuous_subtype_val))

/-- The retraction fixes the points of the region that lie on a wall. -/
theorem wallRetract_eq_self {S : Finset (Fin (l + 2))} {x : ExtSimplex (l + 1)}
    (hx : x ∈ wallRegion S) (h0 : ∃ j, x.1 j = 0) : wallRetract S x = x := by
  obtain ⟨j₀, hj₀⟩ := h0
  have ht : wallTime S x = 0 := by
    refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).2 fun j _ => ?_)
    · exact (Finset.inf'_le _ (Finset.mem_univ j₀)).trans (by simp [hj₀])
    · unfold wallRate
      split_ifs with hj
      · exact div_nonneg (neg_nonneg.2 (hx.1 j hj)) (Nat.cast_nonneg _)
      · exact div_nonneg_of_nonpos (neg_nonpos.2 (hx.2 j hj))
          (neg_nonpos.2 (Nat.cast_nonneg _))
  apply ext
  funext j
  change x.1 j + wallTime S x * wallRate S j = x.1 j
  rw [ht, zero_mul, add_zero]

/-- Continuous maps on the faces of the extended simplex that agree on the overlaps extend over
the extended simplex, if all homotopy groups and the set of path components of the target are
trivial. -/
theorem exists_boundary_filler {X : Type*} [TopologicalSpace X]
    (hX : ∀ (k : ℕ) (x : X), Subsingleton (HomotopyGroup.Pi k X x))
    (σ : Fin (l + 2) → C(ExtSimplex l, X))
    (hσ : ∀ (j k : Fin (l + 2)) (y : ExtSimplex (l + 1)),
      y.1 j = 0 → y.1 k = 0 → σ j (faceProj j y) = σ k (faceProj k y)) :
    ∃ τ : C(ExtSimplex (l + 1), X), ∀ (j : Fin (l + 2)) (z : ExtSimplex l),
      τ (map j.succAbove z) = σ j z := by
  classical
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have h0 := hX 0 (σ 1 (vertex 0))
    have h1 : Subsingleton (ZerothHomotopy X) :=
      (HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := σ 1 (vertex 0))).symm.subsingleton
    obtain ⟨γ⟩ : Joined (σ 1 (vertex 0)) (σ 0 (vertex 0)) :=
      Quotient.exact (h1.elim (Quotient.mk _ _) (Quotient.mk _ _))
    refine ⟨⟨fun x => γ.extend (x.1 1),
      γ.continuous_extend.comp ((continuous_apply 1).comp continuous_subtype_val)⟩, fun j z => ?_⟩
    rw [eq_vertex_zero z]
    have hv : map j.succAbove (vertex (0 : Fin 1)) = vertex (j.succAbove 0) := map_vertex _ _
    change γ.extend ((map j.succAbove (vertex (0 : Fin 1))).1 1) = _
    rw [hv]
    fin_cases j
    · refine Eq.trans (congrArg γ.extend ?_) γ.extend_one
      simp [ExtSimplex.vertex]
    · refine Eq.trans (congrArg γ.extend ?_) γ.extend_zero
      simp [ExtSimplex.vertex]
  -- the given map on the union of the faces
  let W : Set (ExtSimplex (l + 1)) := {x | ∃ j, x.1 j = 0}
  let K : W → Fin (l + 2) := fun x => Classical.choose x.2
  have hK : ∀ x : W, x.1.1 (K x) = 0 := fun x => Classical.choose_spec x.2
  let g : W → X := fun x => σ (K x) (faceProj (K x) x.1)
  have hgval : ∀ (x : W) (j : Fin (l + 2)), x.1.1 j = 0 → g x = σ j (faceProj j x.1) :=
    fun x j hj => hσ _ _ _ (hK x) hj
  have hgc : Continuous g := by
    refine LocallyFinite.continuous (f := fun j : Fin (l + 2) => {x | (x : W).1.1 j = 0})
      (locallyFinite_of_finite _) ?_ ?_ ?_
    · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨K x, hK x⟩
    · intro j
      exact isClosed_eq ((continuous_apply j).comp
        (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    · intro j
      have hc : Continuous fun x : W => σ j (faceProj j x.1) :=
        (σ j).continuous.comp ((continuous_faceProj j).comp continuous_subtype_val)
      exact hc.continuousOn.congr fun x hx => hgval x j hx
  -- the extension over the standard simplex
  obtain ⟨h, hh1, hh2⟩ := exists_homeomorph_ball (l := l)
  let gS : C(sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1, X) :=
    ⟨fun y => g ⟨ofTailCoord (h.symm y.1), (hh2 y.1 (mem_sphere_zero_iff_norm.1 y.2)).2⟩,
      hgc.comp (Continuous.subtype_mk
        (continuous_ofTailCoord.comp (h.symm.continuous.comp continuous_subtype_val)) _)⟩
  obtain ⟨G, hG⟩ := exists_extension_of_nullhomotopic gS (by
    by_contra hn
    exact EuclideanSpace.not_subsingleton_homotopyGroup_of_not_nullhomotopic hl gS hn (hX l _))
  -- the map on each region
  let F : Finset (Fin (l + 2)) → ExtSimplex (l + 1) → X := fun S x =>
    if hS : S.Nonempty ∧ S ≠ Finset.univ then
      g ⟨wallRetract S x, exists_wallRetract_eq_zero hS.1 hS.2 x⟩
    else G (h (tailCoord x))
  have hFc : ∀ S, Continuous (F S) := by
    intro S
    by_cases hS : S.Nonempty ∧ S ≠ Finset.univ
    · simp only [F, dif_pos hS]
      exact hgc.comp (Continuous.subtype_mk (continuous_wallRetract S) _)
    · simp only [F, dif_neg hS]
      exact G.continuous.comp (h.continuous.comp continuous_tailCoord)
  have hwall : ∀ (S : Finset (Fin (l + 2))) (x : ExtSimplex (l + 1)), S ≠ Finset.univ →
      x ∈ wallRegion S → ∀ hx : x ∈ W, F S x = g ⟨x, hx⟩ := by
    intro S x hS hxS hx
    by_cases hne : S.Nonempty
    · simp only [F, dif_pos (And.intro hne hS)]
      exact congrArg g (Subtype.ext (wallRetract_eq_self hxS hx))
    · simp only [F, dif_neg (fun h' => hne (And.left h') :
        ¬(S.Nonempty ∧ S ≠ Finset.univ))]
      have hxs : tailCoord x ∈ tailSimplex l := by
        intro j
        rw [ofTailCoord_tailCoord]
        exact hxS.2 j fun hj => hne ⟨j, hj⟩
      have hn : ‖h (tailCoord x)‖ = 1 :=
        hh1 _ hxs (by rw [ofTailCoord_tailCoord]; exact hx)
      refine (hG ⟨_, mem_sphere_zero_iff_norm.2 hn⟩).trans (congrArg g (Subtype.ext ?_))
      change ofTailCoord (h.symm (h (tailCoord x))) = x
      rw [h.symm_apply_apply, ofTailCoord_tailCoord]
  let N : ExtSimplex (l + 1) → Finset (Fin (l + 2)) := fun x =>
    Finset.univ.filter fun j => x.1 j < 0
  have hN : ∀ x, x ∈ wallRegion (N x) ∧ N x ≠ Finset.univ := fun x => by
    refine ⟨⟨fun j hj => ((Finset.mem_filter.1 hj).2).le, fun j hj => ?_⟩, fun hu => ?_⟩
    · exact not_lt.1 fun h' => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    · have : ∑ j, x.1 j < 0 := Finset.sum_neg
        (fun j _ => (Finset.mem_filter.1 (hu ▸ Finset.mem_univ j : j ∈ N x)).2)
        Finset.univ_nonempty
      have h1 := x.2
      linarith
  have hagree : ∀ (S : Finset (Fin (l + 2))) x, S ≠ Finset.univ → x ∈ wallRegion S →
      F (N x) x = F S x := by
    intro S x hS hxS
    by_cases he : S = N x
    · rw [he]
    have hsub : N x ⊆ S := fun j hj => by
      by_contra hj'
      exact absurd (Finset.mem_filter.1 hj).2 (not_lt.2 (hxS.2 j hj'))
    obtain ⟨j, hjS, hjN⟩ := Finset.exists_of_ssubset (hsub.ssubset_of_ne (Ne.symm he))
    have hj0 : x.1 j = 0 := le_antisymm (hxS.1 j hjS)
      (not_lt.1 fun h' => hjN (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
    rw [hwall S x hS hxS ⟨j, hj0⟩, hwall (N x) x (hN x).2 (hN x).1 ⟨j, hj0⟩]
  have hτ : Continuous fun x => F (N x) x := by
    refine LocallyFinite.continuous
      (f := fun S : {S : Finset (Fin (l + 2)) // S ≠ Finset.univ} => wallRegion S.1)
      (locallyFinite_of_finite _) ?_ (fun S => isClosed_wallRegion S.1) ?_
    · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨⟨N x, (hN x).2⟩, (hN x).1⟩
    · intro S
      exact (hFc S.1).continuousOn.congr fun x hx => hagree S.1 x S.2 hx
  refine ⟨⟨fun x => F (N x) x, hτ⟩, fun j z => ?_⟩
  have hj : (map j.succAbove z).1 j = 0 := map_succAbove_val_self j z
  change F (N _) (map j.succAbove z) = σ j z
  rw [hwall _ _ (hN _).2 (hN _).1 ⟨j, hj⟩, hgval _ j hj]
  exact congrArg (σ j) (faceProj_map j z)

end ExtSimplex

end HigherBord

namespace HigherCat

open HigherBord

/-- The extended singular complex of a weakly contractible space has fillers for all
boundaries. -/
theorem extSing.exists_boundary_filler {X : Type u} [TopologicalSpace X]
    (hne : Nonempty X) (hX : ∀ (k : ℕ) (x : X), Subsingleton (HomotopyGroup.Pi k X x))
    (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop X) :
    ∃ g : Δ[n] ⟶ ContinuousMap.yonedaPresheaf extSimplexTop X, ∂Δ[n].ι ≫ g = f := by
  obtain _ | l := n
  · obtain ⟨x⟩ := hne
    let v : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋0⦌ :=
      ContinuousMap.const (ExtSimplex 0) x
    refine ⟨SSet.yonedaEquiv.symm v, ?_⟩
    refine NatTrans.ext (funext fun c => ?_)
    ext s
    have hs := s.2
    simp only [SSet.boundary_zero] at hs
    exact hs.elim
  let σ : Fin (l + 2) → C(ExtSimplex l, X) := fun j => SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)
  have key : ∀ (j k : Fin (l + 2)) (y : ExtSimplex (l + 1)), j < k →
      y.1 j = 0 → y.1 k = 0 → σ j (ExtSimplex.faceProj j y) = σ k (ExtSimplex.faceProj k y) := by
    intro j k y hjk hyj hyk
    obtain _ | n := l
    · exfalso
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by
        constructor <;> ext <;> simp only [Fin.lt_def, Fin.val_zero, Fin.val_one] at * <;> omega
      have h := y.2
      rw [Fin.sum_univ_two, hyj, hyk] at h
      norm_num at h
    · have hι : SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ SSet.boundary.ι.{u} j =
          SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ SSet.boundary.ι.{u} k := by
        rw [← cancel_mono (∂Δ[n + 1 + 1] : (Δ[n + 1 + 1] : SSet.{u}).Subcomplex).ι,
          Category.assoc, Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
        have h := SimplexCategory.δ_comp_δ' (n := n) (i := j.castPred (Fin.ne_last_of_lt hjk))
          (j := k) (by simpa using hjk)
        exact ((SSet.stdSimplex.{u}.map_comp _ _).symm.trans
          ((congrArg (SSet.stdSimplex.{u}.map) h.symm).trans (SSet.stdSimplex.{u}.map_comp _ _)))
      have hc := congrArg SSet.yonedaEquiv (congrArg (fun φ => φ ≫ f) hι)
      simp only [Category.assoc] at hc
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at hc
      have hu := ExtSimplex.map_faceProj j y hyj
      have hu0 : (ExtSimplex.faceProj j y).1 (k.pred (Fin.ne_zero_of_lt hjk)) = 0 := by
        have := ExtSimplex.map_succAbove_val_succAbove j (ExtSimplex.faceProj j y)
          (k.pred (Fin.ne_zero_of_lt hjk))
        rw [hu, Fin.succAbove_pred_of_lt j k hjk] at this
        rw [← this, hyk]
      have hw := ExtSimplex.map_faceProj _ _ hu0
      set w := ExtSimplex.faceProj (k.pred (Fin.ne_zero_of_lt hjk)) (ExtSimplex.faceProj j y)
      have hk' : ExtSimplex.faceProj k y =
          ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w := by
        rw [← ExtSimplex.faceProj_map k
          (ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w),
          map_succAbove_map_succAbove j k hjk w, hw, hu]
      rw [hk', ← hw]
      exact congrArg (fun τ : C(ExtSimplex n, X) => τ w) hc
  obtain ⟨τ, hτ⟩ := ExtSimplex.exists_boundary_filler hX σ fun j k y hj hk => by
    rcases lt_trichotomy j k with h | rfl | h
    · exact key j k y h hj hk
    · rfl
    · exact (key k j y h hk hj).symm
  let τ' : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋l + 1⦌ := τ
  refine ⟨SSet.yonedaEquiv.symm τ', SSet.boundary.hom_ext fun j => ?_⟩
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (rfl : σ j = SSet.yonedaEquiv (SSet.boundary.ι j ≫ f))
  rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply]
  exact ContinuousMap.ext fun z => hτ j z

end HigherCat
