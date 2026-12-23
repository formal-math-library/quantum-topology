/-
Fields with transition classes that differ by extending classes are homologous.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameGauge
import Canon.Lemmas.FurtherProofs.RationalSurgery.SeibergWitten.HalfClassFibre.SmoothLift
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.SeibergWitten.Dirac
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The criterion

A field without zeros whose direction lifts to spinors on the two sides of a splitting gives a
map of the common part to the circle.  When the classes of these maps for two fields differ by a
sum of classes which extend over either side, the lifts of one field can be rescaled so that
the two factors agree, and the fields then have one class.

## Main results

* `SeibergWitten.isSpinor_of_smul`: spinors of a positive multiple.
* `SeibergWitten.coordPair_direction`: the direction is a positive multiple of the coordinates.
* `SeibergWitten.mk_eq_mk_of_cls_sub_mem`: the criterion.
-/

open scoped Manifold ContDiff Topology
open Set Bruschlinsky PoleDegree EulerVect Manifold FloerAnalysis.SpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.SeibergWitten

open _root_.SeibergWitten

/-- A spinor of a positive multiple of a vector is a spinor of the vector. -/
theorem isSpinor_of_smul {v : ℝ × ℂ} {r : ℝ} (hr : 0 < r) {s : ℂ × ℂ}
    (h : IsSpinor (r • v) s) : IsSpinor v s := by
  have hlen : len (r • v) = r * len v := by
    unfold len
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hr.le, smul_eq_mul, mul_pow,
      mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  obtain ⟨h1, h2⟩ := h
  rw [hlen, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul] at h1 h2
  have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [map_mul, Complex.conj_ofReal] at h1
  constructor <;> refine mul_left_cancel₀ hne ?_
  · push_cast at h1 ⊢
    linear_combination h1
  · push_cast at h2 ⊢
    linear_combination h2

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

omit [T2Space M] [CompactSpace M] in
/-- The direction of a field without zeros is a positive multiple of its coordinates. -/
theorem coordPair_direction {u : ∀ x : M, TangentSpace (𝓡 3) x} (x : M) (h0 : u x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ coordPair (direction he u x) = r • frameCoord he x (u x) := by
  refine ⟨(Real.sqrt (∑ j, he.coeff j x (u x) ^ 2))⁻¹, inv_pos.2 (Real.sqrt_pos.2 ?_), ?_⟩
  · refine (Finset.sum_nonneg fun j _ => sq_nonneg _).lt_of_ne fun h => ?_
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h.symm
    refine frameCoord_ne_zero he h0 ?_
    simp only [frameCoord, fun j => pow_eq_zero_iff two_ne_zero |>.1 (h' j (Finset.mem_univ j))]
    rfl
  · simp [coordPair, direction, frameCoord, Complex.ext_iff]

include he

/-- **The criterion.** -/
theorem mk_eq_mk_of_cls_sub_mem {u u' : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u') {H₁ H₂ : Set M}
    (h₁ : IsClosed H₁) (h₂ : IsClosed H₂) (hH : H₁ ∪ H₂ = univ) {s₁ s₂ s₁' s₂' : M → ℂ × ℂ}
    (hs₁ : ContinuousOn s₁ H₁) (hs₂ : ContinuousOn s₂ H₂) (hs₁' : ContinuousOn s₁' H₁)
    (hs₂' : ContinuousOn s₂' H₂)
    (l₁ : ∀ x ∈ H₁, IsSpinor (coordPair (direction he u x)) (s₁ x) ∧ s₁ x ≠ 0)
    (l₂ : ∀ x ∈ H₂, IsSpinor (coordPair (direction he u x)) (s₂ x) ∧ s₂ x ≠ 0)
    (l₁' : ∀ x ∈ H₁, IsSpinor (coordPair (direction he u' x)) (s₁' x) ∧ s₁' x ≠ 0)
    (l₂' : ∀ x ∈ H₂, IsSpinor (coordPair (direction he u' x)) (s₂' x) ∧ s₂' x ≠ 0)
    {c c' : C(↥(H₁ ∩ H₂), Circle)}
    (hc : ∀ x : ↥(H₁ ∩ H₂), (c x : ℂ) = spinorFactor (s₁ x) (s₂ x))
    (hc' : ∀ x : ↥(H₁ ∩ H₂), (c' x : ℂ) = spinorFactor (s₁' x) (s₂' x))
    (hrel : cls c - cls c' ∈
      LinearMap.range (pullback (ContinuousMap.inclusion (inter_subset_left (t := H₂) (s := H₁))))
      ⊔ LinearMap.range
        (pullback (ContinuousMap.inclusion (inter_subset_right (t := H₂) (s := H₁))))) :
    SmoothEulerStructure.mk u hu = SmoothEulerStructure.mk u' hu' := by
  classical
  obtain ⟨_, ⟨a', rfl⟩, _, ⟨b', rfl⟩, hab⟩ := Submodule.mem_sup.1 hrel
  obtain ⟨a, rfl⟩ := cls_surjective a'
  obtain ⟨b, rfl⟩ := cls_surjective b'
  rw [pullback_cls, pullback_cls, ← cls_mul, ← cls_div, eq_comm, cls_eq_cls_iff] at hab
  obtain ⟨f, hf⟩ := hab
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (h₁.inter h₂) f
  -- the factors
  let α : M → ℂ := fun x => if hx : x ∈ H₁ then ((a ⟨x, hx⟩)⁻¹ : Circle) else 1
  let β : M → ℂ := fun x => if hx : x ∈ H₂ then (b ⟨x, hx⟩ * Circle.exp (F x) : Circle) else 1
  have hα : ∀ x : H₁, α x = ((a x)⁻¹ : Circle) := fun x => dif_pos x.2
  have hβ : ∀ x : H₂, β x = (b x * Circle.exp (F x) : Circle) := fun x => dif_pos x.2
  have hαc : ContinuousOn α H₁ := continuousOn_iff_continuous_domRestrict.2 <| by
    rw [show H₁.domRestrict α = _ from funext hα]
    fun_prop
  have hβc : ContinuousOn β H₂ := continuousOn_iff_continuous_domRestrict.2 <| by
    rw [show H₂.domRestrict β = _ from funext hβ]
    fun_prop
  have hα0 : ∀ x ∈ H₁, α x ≠ 0 := fun x hx => by
    rw [hα ⟨x, hx⟩]
    exact Circle.coe_ne_zero _
  have hβ0 : ∀ x ∈ H₂, β x ≠ 0 := fun x hx => by
    rw [hβ ⟨x, hx⟩]
    exact Circle.coe_ne_zero _
  have htr : ∀ {w : ∀ x : M, TangentSpace (𝓡 3) x}
      (_ : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) w) {x : M} {p : ℂ × ℂ},
      IsSpinor (coordPair (direction he w x)) p → IsSpinor (frameCoord he x (w x)) p := by
    intro w hw x p h
    obtain ⟨r, hr, e⟩ := coordPair_direction he x (hw.2.1 x)
    exact isSpinor_of_smul hr (e ▸ h)
  have hne : ∀ (x : M) (μ : ℂ) (p : ℂ × ℂ), μ ≠ 0 → p ≠ 0 → (μ * p.1, μ * p.2) ≠ (0 : ℂ × ℂ) :=
    fun x μ p hμ hp h => hp (Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst h)).resolve_left hμ)
      ((mul_eq_zero.1 (congrArg Prod.snd h)).resolve_left hμ))
  refine FloerAnalysis.SpinClass.mk_eq_mk_of_lifts he hu hu' h₁ h₂ hH hs₁ hs₂
    (s₁' := fun x => (α x * (s₁' x).1, α x * (s₁' x).2))
    (s₂' := fun x => (β x * (s₂' x).1, β x * (s₂' x).2))
    ((hαc.mul hs₁'.fst).prodMk (hαc.mul hs₁'.snd)) ((hβc.mul hs₂'.fst).prodMk (hβc.mul hs₂'.snd))
    (fun x hx => ⟨htr hu (l₁ x hx).1, (l₁ x hx).2⟩)
    (fun x hx => ⟨htr hu (l₂ x hx).1, (l₂ x hx).2⟩)
    (fun x hx => ⟨(htr hu' (l₁' x hx).1).mul (α x), hne x _ _ (hα0 x hx) (l₁' x hx).2⟩)
    (fun x hx => ⟨(htr hu' (l₂' x hx).1).mul (β x), hne x _ _ (hβ0 x hx) (l₂' x hx).2⟩)
    fun x hx => ?_
  have hv : coordPair (direction he u' x) ≠ 0 := fun h => by
    obtain ⟨r, hr, e⟩ := coordPair_direction he x (hu'.2.1 x)
    exact (smul_ne_zero hr.ne' (frameCoord_ne_zero he (hu'.2.1 x))) (e.symm.trans h)
  have e2 := eq_spinorFactor hv (l₁' x hx.1).1 (l₁' x hx.1).2 (l₂' x hx.2).1
  rw [← hc ⟨x, hx⟩]
  have hcc : c ⟨x, hx⟩ = a ⟨x, hx.1⟩ * b ⟨x, hx.2⟩ * Circle.exp (F x) * c' ⟨x, hx⟩ := by
    have e : F x = f ⟨x, hx⟩ := DFunLike.congr_fun hF ⟨x, hx⟩
    rw [e, ← hf ⟨x, hx⟩]
    exact ((congrArg (· * c' ⟨x, hx⟩) (mul_div_cancel _ _)).trans (div_mul_cancel _ _)).symm
  have hfac : (β x * (s₂' x).1, β x * (s₂' x).2) =
      ((c ⟨x, hx⟩ : ℂ) * (α x * (s₁' x).1), (c ⟨x, hx⟩ : ℂ) * (α x * (s₁' x).2)) := by
    rw [e2, ← hc' ⟨x, hx⟩, hcc, hα ⟨x, hx.1⟩, hβ ⟨x, hx.2⟩]
    have ha := Circle.coe_ne_zero (a ⟨x, hx.1⟩)
    simp only [Circle.coe_mul, Circle.coe_inv]
    refine Prod.ext ?_ ?_ <;> field_simp
  show (c ⟨x, hx⟩ : ℂ) = spinorFactor (α x * (s₁' x).1, α x * (s₁' x).2) _
  rw [hfac]
  exact (spinorFactor_mul (hne x _ _ (hα0 x hx.1) (l₁' x hx.1).2) _).symm

end FurtherProofs.RationalSurgery.SeibergWitten
