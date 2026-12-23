import Canon.Lemmas.Links2.Proofs.TangleGeneral.LevelPlanes
import Canon.Published2.FramedLevelSet

/-!
# The equations of framed level sets

Let the members of a family of framed tangles be framed level sets, of the coordinates in the
directions of space before the last one and of one equation for the whole family. Then the family of
bordisms is the one that the proofs make of an equation in the coordinate plane: the gradient of the
equation has the components that they ask for. A multiple of the equation by a function without
zeros in the boxes serves as well.

## Main definitions

* `Published2.Links.LevelTangle.IsLevelFamily f τ`: the members of the family `τ` are the framed
  level sets of the equation `f`.

## Main results

* `Published2.Links.LevelTangle.IsLevelFamily.exists_equation`: the family of bordisms is that of an
  equation of the proofs.
-/

open Set Function HigherBord HigherTangle TangleGeneral TangleGeneral.Values
open TangleGeneral.Values.Equation (point)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Published2.Links.LevelTangle

variable {j n l : ℕ} {K : Fin (j + 1 + n) → ℕ}
  {f : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}

/-- The members of a family of framed tangles are the framed level sets, in the boxes, of the
coordinates in the directions of space before the last one and of the equation `f`. -/
def IsLevelFamily (f : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (τ : TangSimplex 0 (j + 1) n K l) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ s, FramedLevelSet.IsLevelFraming (levelMap f s) {v | point v s ∈ boxFamily τ.I}
    (τ.framing s)

/-- The gradient of the equation along the plane, as a vector. -/
def gradVector (f : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (q : Space j n × ExtSimplex l) :
    Space j n :=
  planeVector (planeGradient f (point q.1 q.2))

/-- It is orthogonal to the fixed axes. -/
theorem gradVector_mem_orthogonal (q : Space j n × ExtSimplex l) :
    gradVector f q ∈ (fixedPlane j n)ᗮ :=
  mem_orthogonal_fixedPlane.2 fun a => if_neg (not_le.2 a.2)

/-- It is continuous. -/
theorem continuous_gradVector (hf : ContDiff ℝ ∞ f) :
    Continuous (gradVector (j := j) (n := n) (l := l) f) := by
  refine continuous_planeVector.comp (continuous_pi fun i => ?_)
  unfold planeGradient
  split_ifs with h
  · exact ((hf.continuous_fderiv (by simp)).comp (f := fun q : Space j n × ExtSimplex l =>
      (coords q.1, q.2.1)) (by fun_prop)).clm_apply continuous_const
  · exact continuous_const

/-- The gradient of a multiple of an equation at its zeros. -/
theorem gradient_mul {g : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l} (h0 : f (q.1, q.2.1) = 0)
    (a : Fin (j + 1 + n)) :
    gradient (fun p => g p * f p) q a = g (q.1, q.2.1) * gradient f q a := by
  have h1 := ((hg.differentiable (by simp)) (q.1, q.2.1)).hasFDerivAt.mul
    ((hf.differentiable (by simp)) (q.1, q.2.1)).hasFDerivAt
  rw [gradient, show (fun p => g p * f p) = g * f from rfl, h1.fderiv, h0]
  simp [gradient]

/-- A function that vanishes on a submanifold has no derivative along its tangent vectors. -/
theorem fderiv_eq_zero_of_isLocalEquation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (hF : HigherBord.IsLocalEquation M x F) (hx : x ∈ M) {v : E} (hv : fderiv ℝ F x v = 0)
    {g : E → ℝ} (hg : DifferentiableAt ℝ g x) (h0 : ∀ y ∈ M, g y = 0) : fderiv ℝ g x v = 0 := by
  obtain ⟨γ, hγ, rfl, hM⟩ := hF.exists_curve hx hv
  have h1 := hg.hasFDerivAt.comp_hasDerivAt 0 hγ
  exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (hM.mono fun t ht => h0 _ ht))

namespace IsLevelFamily

variable {τ : TangSimplex 0 (j + 1) n K l} (h : IsLevelFamily f τ)
include h

/-- The points of the family are the zeros of the equation in the boxes. -/
theorem isZero_iff_mem_fibre (q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l) :
    IsZero τ.I f q ↔ planeVector q.1 ∈ fibre τ.M q.2 :=
  (isZero_iff τ.I q.2 (planeVector q.1)).trans ((h.2 q.2).mem_iff _).symm

/-- At the first time the plane of the framing is the normal plane of the level set. -/
theorem range_plane_zero (q : Points τ.M) :
    (plane τ q 0).range = (fderiv ℝ (levelMap f q.1.2) q.1.1).kerᗮ := by
  have h1 : HigherBord.IsLocalEquation (fibre τ.M q.1.2) q.1.1 (levelMap f q.1.2) := by
    refine ⟨contDiff_levelMap h.1 _, (h.2 q.1.2).surjective _ q.2, _, (h.2 q.1.2).isOpen,
      (((h.2 q.1.2).mem_iff _).1 q.2).1, ?_⟩
    ext v
    have h2 := (h.2 q.1.2).mem_iff v
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    tauto
  have h3 := (τ.framing q.1.2).map_zero ⟨q.1.1, q.2⟩
  rw [StableFraming.gaussPlane_self, tangentSpace_eq_ker h1 q.2] at h3
  exact h3

/-- The gradient along the plane does not vanish on the family. -/
theorem exists_gradient_ne_zero (q : Points τ.M) :
    ∃ a : Fin (j + 1 + n), j ≤ (a : ℕ) ∧ gradient f (point q.1.1 q.1.2) a ≠ 0 := by
  obtain ⟨w, hw⟩ := (h.2 q.1.2).surjective _ q.2 (Pi.single (lastIndex j) 1)
  have h1 : ∀ i, fderiv ℝ (levelMap f q.1.2) q.1.1 w i =
      (Pi.single (lastIndex j) 1 : Fin (0 + (j + 1)) → ℝ) i := fun i => congrFun hw i
  simp only [fderiv_levelMap_apply h.1] at h1
  by_contra! h0
  have h2 := h1 (lastIndex j)
  rw [dif_neg (show ¬ (lastIndex j : ℕ) < j from lt_irrefl j), Pi.single_eq_same] at h2
  refine zero_ne_one ((Finset.sum_eq_zero fun b _ => ?_).symm.trans h2)
  rcases le_or_gt j (b : ℕ) with hb | hb
  · rw [h0 b hb, mul_zero]
  · have h3 := h1 ⟨b, by omega⟩
    rw [dif_pos hb, Pi.single_eq_of_ne (Fin.ne_of_val_ne hb.ne)] at h3
    rw [show b = fixedAxis ⟨b, hb⟩ from Fin.ext rfl, h3, zero_mul]

/-- The gradient along the plane, as a vector, does not vanish. -/
theorem gradVector_ne_zero (q : Points τ.M) : gradVector f q.1 ≠ 0 := by
  obtain ⟨a, ha, h1⟩ := h.exists_gradient_ne_zero q
  intro h2
  have h3 : planeGradient f (point q.1.1 q.1.2) a = 0 := congrArg (fun v => v (Sum.inr a)) h2
  rw [planeGradient, if_pos ha] at h3
  exact h1 h3

/-- Over the intervals of a direction the gradient has a component before that direction. -/
theorem exists_gradient_ne_zero_of_mem_interval {x : Total 0 (j + 1 + n) l} (hx : x ∈ τ.M)
    {i : Fin (j + 1 + n)} {t : Fin (K i + 1)} (h₁ : (τ.I i).a t x.2.2 ≤ x.2.1 i)
    (h₂ : x.2.1 i ≤ (τ.I i).b t x.2.2) :
    ∃ a : Fin (j + 1 + n), j ≤ (a : ℕ) ∧ a < i ∧ gradient f x.2 a ≠ 0 := by
  by_contra! h0
  obtain ⟨-, c, F, -, hF, -, hT⟩ := τ.cut_submersive i t x hx h₁ h₂
  have hz : ∀ y ∈ τ.M, IsZero τ.I f y.2 := fun y hy =>
    (h.isZero_iff_mem_fibre y.2).2 ((mem_iff_mem_fibre y).1 hy)
  have h3 : ∀ b : Fin (j + 1 + n), j ≤ (b : ℕ) → gradient f x.2 b = 0 := fun b hb => by
    rcases lt_or_ge b i with hbi | hbi
    · exact h0 b hb hbi
    obtain ⟨e, he, he'⟩ := hT (Pi.single ⟨b, hbi⟩ 1, 0) ⟨trivial, Submodule.zero_mem _⟩
    have h4 : ∀ i' : Fin (j + 1 + n), i ≤ i' → e.2.1 i' = (Pi.single b 1 : _ → ℝ) i' :=
      fun i' hi' => by
        have h5 := congrFun (congrArg Prod.fst he') ⟨i', hi'⟩
        refine Eq.trans h5 ?_
        simp [Pi.single_apply, Subtype.ext_iff]
    have h5 : ∀ a : Fin j, e.2.1 (fixedAxis a) = 0 := fun a => by
      let p : Ambient 0 (j + 1 + n) l →L[ℝ] ℝ := (ContinuousLinearMap.proj (fixedAxis a)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
      have h6 := fderiv_eq_zero_of_isLocalEquation hF ⟨x, hx, rfl⟩ he (g := p) p.differentiableAt
        (by rintro _ ⟨y, hy, rfl⟩; exact (hz y hy).1 a)
      rwa [p.fderiv] at h6
    have h6 : fderiv ℝ f (x.2.1, x.2.2.1) (e.2.1, 0) = 0 := by
      have hd : HasFDerivAt (fun z : Ambient 0 (j + 1 + n) l => f z.2) _ x.toAmbient :=
        (h.1.differentiable (by simp) (x.2.1, x.2.2.1)).hasFDerivAt.comp x.toAmbient hasFDerivAt_snd
      have h7 := fderiv_eq_zero_of_isLocalEquation hF ⟨x, hx, rfl⟩ he hd.differentiableAt
        (by rintro _ ⟨y, hy, rfl⟩; exact (hz y hy).2.1)
      rw [hd.fderiv] at h7
      rwa [← show e.2.2 = 0 from congrArg Prod.snd he']
    rw [fderiv_apply_coords x.2 e.2.1] at h6
    rw [Finset.sum_eq_single b (fun b' _ hb' => ?_) fun h => (h (Finset.mem_univ _)).elim,
      h4 b hbi, Pi.single_eq_same, one_mul] at h6
    · exact h6
    · rcases lt_or_ge (b' : ℕ) j with h7 | h7
      · rw [show b' = fixedAxis ⟨b', h7⟩ from Fin.ext rfl, h5, zero_mul]
      rcases lt_or_ge b' i with h8 | h8
      · rw [h0 b' h7 h8, mul_zero]
      · rw [h4 b' h8, Pi.single_eq_of_ne hb', zero_mul]
  obtain ⟨b, hb, h4⟩ := h.exists_gradient_ne_zero
    ⟨(planeVector x.2.1, x.2.2), (mem_iff_mem_fibre x).1 hx⟩
  exact h4 (h3 b hb)

/-- **The bordisms of a family of framed level sets** are cut out by an equation of the proofs: by
the multiple of the equation of the family by any function without zeros in the boxes. -/
theorem exists_equation {g : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l, q ∈ boxFamily τ.I → g (q.1, q.2.1) ≠ 0) :
    ∃ E : Equation j n l K, E.toBord = τ.toPBordSimplex ∧
      ∀ q : Points τ.M, gradVector E.eqn q.1 = g (coords q.1.1, q.1.2.1) • gradVector f q.1 := by
  have hz : ∀ q, IsZero τ.I (fun p => g p * f p) q ↔ planeVector q.1 ∈ fibre τ.M q.2 :=
    fun q => (and_congr_right fun _ => and_congr_left fun hq =>
      mul_eq_zero_iff_left (hg0 q hq)).trans (h.isZero_iff_mem_fibre q)
  have hgrad : ∀ q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l, planeVector q.1 ∈ fibre τ.M q.2 → ∀ a,
      gradient (fun p => g p * f p) q a = g (q.1, q.2.1) * gradient f q a ∧
        g (q.1, q.2.1) ≠ 0 := fun q hq a => by
    rw [← h.isZero_iff_mem_fibre] at hq
    exact ⟨gradient_mul h.1 hg hq.2.1 a, hg0 q hq.2.2⟩
  refine ⟨⟨τ.I, fun p => g p * f p, hg.mul h.1, fun q hq => ?_, fun q hq i t h₁ h₂ => ?_⟩,
    PBordSimplex.ext rfl (Set.ext fun x => ?_), fun q => ?_⟩
  · rw [hz] at hq
    obtain ⟨a, ha, h1⟩ := h.exists_gradient_ne_zero ⟨(planeVector q.1, q.2), hq⟩
    exact ⟨a, ha, (hgrad q hq a).1 ▸ mul_ne_zero (hgrad q hq a).2 h1⟩
  · rw [hz] at hq
    obtain ⟨a, ha, hai, h1⟩ := h.exists_gradient_ne_zero_of_mem_interval
      (x := (Fin.elim0, q)) ((mem_iff_mem_fibre _).2 hq) h₁ h₂
    exact ⟨a, ha, hai, (hgrad q hq a).1 ▸ mul_ne_zero (hgrad q hq a).2 h1⟩
  · exact (hz x.2).trans (mem_iff_mem_fibre x).symm
  · ext (a | i)
    · exact a.elim0
    · show planeGradient (fun p => g p * f p) (point q.1.1 q.1.2) i =
        g (coords q.1.1, q.1.2.1) * planeGradient f (point q.1.1 q.1.2) i
      unfold planeGradient
      split_ifs
      · exact (hgrad (point q.1.1 q.1.2) ((planeVector_coords q.1.1).symm ▸ q.2) i).1
      · exact (mul_zero _).symm

end IsLevelFamily

end Published2.Links.LevelTangle
