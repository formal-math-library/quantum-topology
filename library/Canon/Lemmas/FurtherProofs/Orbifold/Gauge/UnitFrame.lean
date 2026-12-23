/-
Frames of bundles of quaternion algebras which are conjugations by unit quaternions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GlueRelative
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TrivialAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitLift

/-!
# Frames of unit quaternions

Near a point which is not singular a bundle of quaternion algebras has a frame, which is given by
unit quaternions that are unique up to their signs.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isUnitFrame`: frames near a point.
* `FurtherProofs.Orbifold.QuaternionBundle.IsUnitFrame.continuousAt_conj`: the ratio of two frames
  is continuous up to its sign.
* `FurtherProofs.Orbifold.QuaternionBundle.IsUnitFrame.exists_isConjugation`: isomorphisms.
-/

open scoped Quaternion
open Set Filter Topology

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- The signs of a frame may be changed. -/
theorem IsUnitFrame.of_eq_or_eq_neg {F : QuaternionBundle T} {O O' : Set X} {e s : X → ℍ[ℝ]}
    (h : F.IsUnitFrame O e) (hO : O' ⊆ O) (hs : ∀ x, s x = e x ∨ s x = -e x) :
    F.IsUnitFrame O' s := by
  refine ⟨fun x => by rcases hs x with h1 | h1 <;> simp [h1, h.1], fun x hx q => ?_⟩
  convert h.2 x (hO hx) q using 2 with y
  rcases hs y with h1 | h1 <;> simp [h1, inv_neg]

/-- The ratio of two frames is continuous up to its sign. -/
theorem IsUnitFrame.continuousAt_conj {F : QuaternionBundle T} {O O' : Set X} {e e' : X → ℍ[ℝ]}
    (h : F.IsUnitFrame O e) (h' : F.IsUnitFrame O' e') {x : X} (hx : x ∈ O ∩ O') (q : ℍ[ℝ]) :
    ContinuousAt (fun z => (e z)⁻¹ * e' z * q * ((e z)⁻¹ * e' z)⁻¹) x := by
  have h0 (z : X) : e z ≠ 0 := norm_ne_zero_iff.1 (by simp [h.1])
  set R := fun z => (e z)⁻¹ * e' z * q * ((e z)⁻¹ * e' z)⁻¹
  have h1 := ((h'.2 x hx.2 q).add (h.2 x hx.1 (-R x))).continuousAt_norm
  have h2 (z : X) (r : ℍ[ℝ]) : ‖e' z * q * (e' z)⁻¹ + e z * (-r) * (e z)⁻¹‖ = ‖R z - r‖ := by
    have h3 : e' z * q * (e' z)⁻¹ + e z * (-r) * (e z)⁻¹ = e z * (R z - r) * (e z)⁻¹ := by
      simp [R, mul_assoc, h0, mul_sub, sub_mul, ← sub_eq_add_neg]
    rw [h3, norm_mul, norm_mul, norm_inv, h.1, one_mul, inv_one, mul_one]
  simp only [h2] at h1
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  simpa [ContinuousAt] using h1

variable [I.Boundaryless]

/-- Near points which are not singular there are frames. -/
theorem exists_isUnitFrame (F : QuaternionBundle T) {x : X} (hx : x ∉ singularSet I X) :
    ∃ (O : Set X) (e : X → ℍ[ℝ]), IsOpen O ∧ x ∈ O ∧ F.IsUnitFrame O e := by
  classical
  obtain ⟨W, hW, hi⟩ := not_forall₂.1 hx
  rw [not_not] at hi
  set k := T.cover.index (lift x)
  obtain ⟨A, hA, hAo, hxA⟩ := mem_nhds_iff.1 (inter_mem hW
    ((T.cover.isOpen_source k).mem_nhds (T.cover.mem_source_index (lift x))))
  have hc (z : Cover I X) : ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ ∀ p, (F.cover.turn k z).symm p = q * p * q⁻¹ := by
    obtain ⟨u, -, hu⟩ := InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
      (τ := fun _ => (F.cover.turn k z).symm) (fun _ p q => (F.cover.turn k z).injective (by
        simp [F.turn_mul])) fun p => contDiffOn_const
    exact ⟨u 0, hu 0 (mem_univ _)⟩
  choose c hc1 hc using hc
  have : Nonempty (Cover I X) := ⟨lift x⟩
  let ζ (y : X) : Cover I X := Function.invFunOn proj A y
  have hζ {z : Cover I X} (hz : z ∈ A) : ζ (proj z) = z :=
    (hi.mono fun z hz => (hA hz).1).leftInvOn_invFunOn hz
  refine ⟨proj '' A, fun y => c (ζ y), isOpenMap_proj A hAo, ⟨_, hxA, proj_lift x⟩,
    fun y => hc1 _, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ q
  refine MetricBundle.isSmoothAt_proj.2 ((InstantonKnot.MetricBundle.isSmoothAt_iff (hA hz).2).2 ?_)
  refine (contMDiffAt_const (c := q)).congr_of_eventuallyEq ?_
  filter_upwards [hAo.mem_nhds hz] with u hu
  show F.cover.turn k u (c (ζ (proj u)) * q * (c (ζ (proj u)))⁻¹) = q
  rw [hζ hu, ← hc, LinearIsometryEquiv.apply_symm_apply]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']
  {T' : MetricFrame I' X' n}

/-- **Bundles with frames** are isomorphic. -/
theorem IsUnitFrame.exists_isConjugation {F : QuaternionBundle T} {F' : QuaternionBundle T'}
    {j : OpenPartialHomeomorph X X'} {x : X} (hx : x ∈ j.source)
    (hj : ∃ e, OrbifoldSpace.IsLift (I := I') (I' := I) j x e) {O : Set X} {O' : Set X'}
    {e : X → ℍ[ℝ]} {e' : X' → ℍ[ℝ]} (h : F.IsUnitFrame O e) (h' : F'.IsUnitFrame O' e')
    (hO : O ∈ 𝓝 x) (hO' : O' ∈ 𝓝 (j x)) (V : Set X) :
    ∃ (A : Set X) (hA : IsOpen A), x ∈ A ∧
      F.IsConjugation F' (j.restrOpen A hA) V fun y => e' (j y) * (e y)⁻¹ := by
  have h0 (y : X) : e y ≠ 0 := norm_ne_zero_iff.1 (by simp [h.1])
  have h1 : ∀ᶠ y in 𝓝 x, ∀ q, (trivial T).IsSmoothAt (fun _ => q) y :=
    .of_forall fun y q => MetricBundle.isSmoothAt_trivial.2 contMDiffAt_const
  obtain ⟨A, hA, hxA, -, U, hU, hm, hUe⟩ := (trivial T).exists_isConjugation_of_mem F
    (j := .refl X) (mem_univ x) ⟨_, isLift_refl x⟩ h1 h.1 (mem_of_superset hO h.2) univ
  obtain ⟨A', hA', hxA', -, U', hU', hm', hUe'⟩ := (trivial T).exists_isConjugation_of_mem F' hx hj
    h1 h'.1 (mem_of_superset hO' h'.2) univ
  refine ⟨A ∩ A', hA.inter hA', ⟨hxA, hxA'⟩, IsConjugation.of_eqOn (j :=
    ((OpenPartialHomeomorph.refl X).restrOpen A hA).symm.trans (j.restrOpen A' hA'))
    ⟨fun y => by simp [h.1, h'.1], _, hU.symm.trans hU', fun y p q => ?_, fun y hy q => ?_⟩
    (fun y hy => ⟨⟨mem_univ y, hy.2.1⟩, hy.1, hy.2.2⟩) fun y hy => rfl⟩
  · have h2 : (U y).symm (p * q) = (U y).symm p * (U y).symm q := (U y).injective (by simp [hm])
    exact (congrArg (U' y) h2).trans (hm' y _ _)
  · have h2 : (U y).symm q = (e y)⁻¹ * q * e y := (U y).injective (by
      rw [LinearIsometryEquiv.apply_symm_apply, hUe y ⟨hy.1.1, mem_univ y⟩]
      simp [mul_assoc, h0])
    refine (congrArg (U' y) h2).trans ((hUe' y ⟨hy.1.2, mem_univ y⟩ _).trans ?_)
    simp [mul_assoc]

end FurtherProofs.Orbifold.QuaternionBundle
