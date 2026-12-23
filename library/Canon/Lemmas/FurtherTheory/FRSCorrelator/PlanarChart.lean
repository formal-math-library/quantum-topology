/-
A planar chart in which a closed network shows upright coupons.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Upright
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripLeg

/-!
# Planar charts of closed networks

A network whose ribbons lie in the slice and whose trace lies in a plane in the world sheet shows,
in a chart of that plane, upright coupons inside the unit square.

## Main results

* `FurtherTheory.FRSCorrelator.exists_stripChart`: such a chart.
-/

open CategoryTheory MonoidalCategory Set Filter Function DefectTQFT.FRS
open RibbonGraphB (unitSquare openSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RightRigidCategory C] in
/-- A chart multiplies areas by the area of the images of the axes. -/
theorem area_diff (Γ : ColumnChart X) (q u v : ℝ × ℝ) : area (Γ.diff q u) (Γ.diff q v) =
    area (Γ.diff q (1, 0)) (Γ.diff q (0, 1)) * planeArea u v := by
  have hd : ∀ w : ℝ × ℝ, w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := fun w => by simp
  conv_lhs => rw [hd u, hd v]
  simp only [area, planeArea, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

omit [RightRigidCategory C] in
/-- A chart carries the pairs of positive area to the positive pairs. -/
theorem isPositivePair_diff_iff (Γ : ColumnChart X) {q : ℝ × ℝ} (hq : q ∈ Γ.dom) (u v : ℝ × ℝ) :
    IsPositivePair X.orientation (Γ q) (Γ.diff q u) (Γ.diff q v) ↔ 0 < planeArea u v := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (Γ q)
  have h : 0 < σ * area (Γ.diff q (1, 0)) (Γ.diff q (0, 1)) := (hσ _ _).1 (Γ.positive q hq)
  refine (hσ _ _).trans (Iff.trans (b := 0 < σ * area (Γ.diff q u) (Γ.diff q v)) Iff.rfl ?_)
  rw [area_diff, ← mul_assoc]
  exact mul_pos_iff_of_pos_left h

/-- A chart defined on the whole plane after a positive embedding of the plane. -/
def precomp (Γ : ColumnChart X) (hΓ : Γ.dom = univ) (h : ℝ × ℝ → ℝ × ℝ) (hh : ContDiff ℝ ∞ h)
    (hinj : Function.Injective h)
    (hpos : ∀ q, 0 < planeArea (fderiv ℝ h q (1, 0)) (fderiv ℝ h q (0, 1))) : ColumnChart X where
  toFun := Γ ∘ h
  dom := univ
  isOpen_dom := isOpen_univ
  rect_subset := subset_univ _
  contMDiffOn := (Γ.contMDiffOn.comp hh.contMDiff.contMDiffOn fun q _ => hΓ ▸ mem_univ _)
  injOn := fun p _ q _ e => hinj (Γ.injOn (hΓ ▸ mem_univ _) (hΓ ▸ mem_univ _) e)
  mapsTo_interior q _ := Γ.mapsTo_interior (hΓ ▸ mem_univ _)
  positive q _ := by
    have hq : h q ∈ Γ.dom := hΓ ▸ mem_univ _
    have key : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Γ ∘ h) q v = Γ.diff (h q) (fderiv ℝ h q v) :=
      fun v => by
        rw [mfderiv_comp q (Γ.mdifferentiableAt hq)
          (hh.differentiable (by simp) q).mdifferentiableAt, mfderiv_eq_fderiv]
        rfl
    exact (congrArg₂ (IsPositivePair X.orientation (Γ (h q))) (key (1, 0)) (key (0, 1))).mpr
      ((isPositivePair_diff_iff Γ hq _ _).2 (hpos q))

/-- In a chart defined on the whole plane a coupon is a smooth positive square. -/
theorem planeArea_coupon_pos {N : Network X} (Γ : ColumnChart X) {c : Fin N.graph.coupons}
    (hc : ∀ p ∈ unitSquare, N.plaque c p ∈ Γ '' Γ.dom) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < planeArea (fderivWithin ℝ (Γ.inv ∘ N.plaque c) unitSquare q (1, 0))
        (fderivWithin ℝ (Γ.inv ∘ N.plaque c) unitSquare q (0, 1)) := by
  have hgq : Γ.inv (N.plaque c q) ∈ Γ.dom := Γ.inv_mem (hc q hq)
  have h := N.plaque_positive c q hq
  rw [squareDeriv_eq_diff hc hq, squareDeriv_eq_diff hc hq] at h
  have key : ∀ (x : X.carrier) (_ : Γ (Γ.inv (N.plaque c q)) = x) (a b : EuclideanSpace ℝ (Fin 2)),
      IsPositivePair X.orientation x a b →
        IsPositivePair X.orientation (Γ (Γ.inv (N.plaque c q))) a b := by
    rintro _ rfl a b
    exact id
  exact (isPositivePair_diff_iff Γ hgq _ _).1 (key _ (Γ.apply_inv (hc q hq)) _ _ h)

/-- **A planar chart of a closed network.**  If the trace of a network lies in a plane, the ribbons
in the slice with vertical framing and with all ends at coupons, then in some chart of the plane the
coupons are upright and everything lies in the unit square. -/
theorem exists_stripChart (Γ₀ : ColumnChart X) (hΓ : Γ₀.dom = univ) (N : Network X)
    (hT : N.trace ⊆ range Γ₀)
    (hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0 ∧ N.framing r s = (0, 1))
    (hends : ∀ p, ∃ c top, p ∈ N.graph.legs c top) :
    ∃ Γ : ColumnChart X, Γ.dom = univ ∧ IsStripPart Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0 ∧
      IsUprightIn Γ N ∧ N.trace ⊆ Γ '' openSquare := by
  have hdom : ∀ c, ∀ p ∈ unitSquare, N.plaque c p ∈ Γ₀ '' Γ₀.dom := fun c p hp => by
    rw [hΓ, image_univ]
    exact hT (Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩))
  obtain ⟨φ, -, hφ⟩ := exists_isotopy_upright_family (g := fun c => Γ₀.inv ∘ N.plaque c)
    (fun c p hp => ((Γ₀.contMDiffAt_inv (hdom c p hp)).comp_contMDiffWithinAt p
      (N.plaque_contMDiffOn c p hp)).contDiffWithinAt)
    (fun c c' q hq q' hq' e => by
      have e' := congrArg Γ₀ e
      simp only [Function.comp_apply] at e'
      rw [Γ₀.apply_inv (hdom c q hq), Γ₀.apply_inv (hdom c' q' hq')] at e'
      exact N.plaque_injective c c' q hq q' hq' e')
    (fun c q hq => planeArea_coupon_pos Γ₀ (hdom c) hq) isOpen_univ fun _ => subset_univ _
  -- the moved points in the plane are bounded
  have hinvC : ContinuousOn Γ₀.inv N.trace := fun x hx =>
    (Γ₀.contMDiffAt_inv (by rw [hΓ, image_univ]; exact hT hx)).continuousAt.continuousWithinAt
  have hK : IsCompact (φ.toFun 1 '' (Γ₀.inv '' N.trace)) :=
    (N.isCompact_trace.image_of_continuousOn hinvC).image (φ.contMDiff 1).continuous
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℝ × ℝ)
  have hR' : ∀ x ∈ N.trace, |(φ.toFun 1 (Γ₀.inv x)).1| < R ∧ |(φ.toFun 1 (Γ₀.inv x)).2| < R :=
    fun x hx => by
      have := hR (mem_image_of_mem _ (mem_image_of_mem _ hx))
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at this
      exact this
  -- the new chart
  let h : ℝ × ℝ → ℝ × ℝ := fun q => φ.invFun 1 (4 * R * (q.1 - 1 / 2), 4 * R * (q.2 - 1 / 2))
  have hh : ContDiff ℝ ∞ h := (φ.contMDiff_inv 1).contDiff.comp (by fun_prop)
  have hinj : Function.Injective h := fun p q e => by
    have e' := congrArg (φ.toFun 1) e
    simp only [h, φ.right_inv, Prod.mk.injEq] at e'
    have hR4 : 4 * R ≠ 0 := by positivity
    exact Prod.ext (by simpa using mul_left_cancel₀ hR4 e'.1)
      (by simpa using mul_left_cancel₀ hR4 e'.2)
  have hd : ∀ q v : ℝ × ℝ, fderiv ℝ h q v =
      fderiv ℝ (φ.symm.toFun 1) (4 * R * (q.1 - 1 / 2), 4 * R * (q.2 - 1 / 2)) ((4 * R) • v) :=
    fun q v => by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => (4 * R * (q.1 - 1 / 2), 4 * R * (q.2 - 1 / 2)))
          ((4 * R) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := by
        exact ((hasFDerivAt_id (𝕜 := ℝ) q).sub_const ((1 / 2, 1 / 2) : ℝ × ℝ)).const_smul (4 * R)
      have h3 := (((φ.symm.contMDiff 1).contDiff.differentiable (by simp) _).hasFDerivAt).comp q h1
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) h3.fderiv
  have hpos : ∀ q, 0 < planeArea (fderiv ℝ h q (1, 0)) (fderiv ℝ h q (0, 1)) := fun q => by
    rw [hd, hd, planeArea_map]
    refine mul_pos (planeArea_isotopy_pos φ.symm 1 _) ?_
    simp [planeArea]
    positivity
  let Γ := precomp Γ₀ hΓ h hh hinj hpos
  -- coordinates in the new chart
  let α : X.carrier → ℝ × ℝ := fun x =>
    (1 / 2 + (φ.toFun 1 (Γ₀.inv x)).1 / (4 * R), 1 / 2 + (φ.toFun 1 (Γ₀.inv x)).2 / (4 * R))
  have hα : ∀ x ∈ range Γ₀, Γ (α x) = x := fun x hx => by
    have hR4 : 4 * R ≠ 0 := by positivity
    have e : h (α x) = Γ₀.inv x := by
      have : (4 * R * ((α x).1 - 1 / 2), 4 * R * ((α x).2 - 1 / 2)) = φ.toFun 1 (Γ₀.inv x) := by
        refine Prod.ext ?_ ?_ <;> simp only [α] <;> field_simp <;> ring
      simp only [h]
      rw [this, φ.left_inv]
    show Γ₀ (h (α x)) = x
    rw [e]
    exact Γ₀.apply_inv (by rwa [hΓ, image_univ])
  have hmem : ∀ x ∈ N.trace,
      (α x).1 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ (α x).2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := fun x hx => by
      obtain ⟨h1, h2⟩ := hR' x hx
      have key : ∀ t : ℝ, |t| < R → 1 / 2 + t / (4 * R) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := fun t ht => by
        have h3 : |t / (4 * R)| < 1 / 4 := by
          rw [abs_div, abs_of_pos (by positivity : 0 < 4 * R), div_lt_iff₀ (by positivity)]
          linarith
        obtain ⟨h4, h5⟩ := abs_lt.1 h3
        exact ⟨by linarith, by linarith⟩
      exact ⟨key _ h1, key _ h2⟩
  have htr : ∀ q, Γ q ∈ N.trace → q.1 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ q.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) :=
    fun q hq => by
      have e : α (Γ q) = q := Γ.injOn (mem_univ _) (mem_univ _) (hα _ (hT hq))
      exact e ▸ hmem _ hq
  have hsub : N.trace ⊆ Γ '' openSquare := fun x hx => by
    obtain ⟨h1, h2⟩ := hmem x hx
    exact ⟨α x, ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩,
      hα x (hT hx)⟩
  have hcoup : ∀ c, N.plaque c '' unitSquare ⊆ N.trace := fun c x hx =>
    Or.inl (mem_iUnion.2 ⟨c, hx⟩)
  refine ⟨Γ, rfl, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun c => Or.inl ((hcoup c).trans hsub), fun r s hs _ => hslice r s hs, fun p _ => hends p,
    fun q _ hq => ?_, 1 / 4, by norm_num, fun q _ => ⟨fun hq => ?_, fun hq => ?_⟩⟩,
    fun c _ => ?_, hsub⟩
  · have := (htr q hq).1
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · refine iff_of_false (fun hT' => ?_) fun ⟨i, _⟩ => i.elim0
    linarith [(htr q hT').2.2]
  · refine iff_of_false (fun hT' => ?_) fun ⟨i, _⟩ => i.elim0
    linarith [(htr q hT').2.1]
  · obtain ⟨l, r, b, t, hlr, hbt, hq⟩ := hφ c
    have hR4 : 0 < 4 * R := by positivity
    refine ⟨1 / 2 + l / (4 * R), 1 / 2 + r / (4 * R), 1 / 2 + b / (4 * R), 1 / 2 + t / (4 * R),
      by gcongr, by gcongr, fun q hqS => ?_⟩
    have e : α (N.plaque c q) = (1 / 2 + l / (4 * R) + (1 / 2 + r / (4 * R) -
        (1 / 2 + l / (4 * R))) * q.1, 1 / 2 + b / (4 * R) + (1 / 2 + t / (4 * R) -
        (1 / 2 + b / (4 * R))) * q.2) := by
      have := hq q hqS
      simp only [Function.comp_apply] at this
      simp only [α]
      rw [this]
      refine Prod.ext ?_ ?_ <;> simp only <;> ring
    have hx := hcoup c (mem_image_of_mem _ hqS)
    rw [← e]
    obtain ⟨h1, h2⟩ := hmem _ hx
    exact ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩,
      (hα _ (hT hx)).symm⟩

end FurtherTheory.FRSCorrelator

end
