/-
The exponent of the antipode in Kuperberg's rule for framed 3-manifolds.
-/
import Canon.Lemmas.Hennings.Proofs.TypedFramedValue
import Canon.Lemmas.Kuperberg.ExistsIntegrals
import Canon.Lemmas.FurtherProofs.KuperbergExponent.SphereValues
import Canon.Lemmas.FurtherProofs.KuperbergExponent.TaftValue
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.SphereDiagram

/-!
# The exponent of the antipode is forced

In Kuperberg's rule for a framed Heegaard diagram a crossing carries a power of the antipode. Its
exponent is printed as `2 (θ_l - θ_u) - 1/2`. Let it be `2 (θ_l - θ_u) - 1/2 + m` for an integer
`m`, with the rotations from just after the base points. Two diagrams of the 3-sphere with one
crossing show that framed 3-manifolds have at most one value for `m = 1` only, whatever the order of
the crossings on the circles. For `m = 1` they have exactly one, by
`AdditionalLemmas.Hennings.existsUnique_isFramedValue`.

## Main results

* `FurtherProofs.KuperbergExponent.isShiftedValue_quatFrame_qPow`: the values of the 3-sphere for
  every exponent.
* `FurtherProofs.KuperbergExponent.isShiftedValue_one_and_neg_one`: with the exponent as printed
  they are `1` and `-1` for Sweedler's algebra.
* `FurtherProofs.KuperbergExponent.exists_isShiftedValue_ne`: for every `m` other than `1` the
  3-sphere has two values.
* `FurtherProofs.KuperbergExponent.existsUnique_isShiftedValue_iff`: framed 3-manifolds have
  exactly one value if and only if `m = 1`.
* `FurtherProofs.KuperbergExponent.existsUnique_isShiftedValue_iff_isFramedValue`: they have
  exactly one value if and only if it is that of `Kuperberg.Integrals.IsFramedValue`.
-/

open CategoryTheory MonoidalCategory Hopf Kuperberg
open AdditionalLemmas.Hennings (qPow qPow_zero qPow_comp)
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergExponent

/-- For every `N` there is a Hopf algebra over the complex numbers whose scalar `q` has the order
`N`: the Taft algebra. -/
theorem exists_qPow_eq_id_iff {N : ℕ} (hN : N ≠ 0) :
    ∃ (A : Type) (_ : Ring A) (_ : HopfAlgebra ℂ A) (_ : Module.Finite ℂ A)
      (Q : Integrals (Hopf.fgObject ℂ A).X), ∀ j : ℤ, qPow Q.typed j = 𝟙 _ ↔ (N : ℤ) ∣ j := by
  have := NeZero.mk hN
  have hζ := Complex.isPrimitiveRoot_exp N hN
  have := finite_taftHopfAlgebra hζ
  obtain ⟨Q⟩ := nonempty_integrals ℂ (Published.Taft.taftHopfAlgebra hζ)
  refine ⟨_, _, _, this, Q, fun j => ?_⟩
  rw [← hζ.zpow_eq_one_iff_dvd, qPow_taft]
  exact ⟨fun h => Hopf.smul_id_tensorUnit_bijective.1 (h.trans (one_smul ℂ _).symm),
    fun h => by rw [h, one_smul]⟩

/-- The 3-sphere is connected. -/
theorem connectedSpace_sphere : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere
    (Module.lt_rank_of_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)) 0 zero_le_one)

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] {P : Integrals H} {k : Type*} [Field k] [Linear k C]
  {F : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {n t : Fin 1 → ℤ}

/-- The values of the 3-sphere from a diagram with one crossing. -/
theorem isShiftedValue_of_oneCrossing
    (hF : Manifold.FramingHomotopic (Manifold.sphereOrientation 3) Manifold.quatFrame F)
    (hP : Integrals.IsFramedValue.IsPresented (Manifold.sphereOrientation 3) F H₁ H₂ α β)
    (hc : IsFramedHeegaardCode (Manifold.sphereOrientation 3) F H₁ H₂ α β
      (fun _ => (-(1 / 2), [(0 : Fin 1)])) (fun _ => (1 / 2, [0])) n t)
    (m : ℤ) (r r' : Bool) {z : k} (hz : z • 𝟙 (𝟙_ C) = qPow P.typed ((n 0 + m + 1) / 2)) :
    IsShiftedValue P k m r r' (Manifold.sphereOrientation 3) Manifold.quatFrame z := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact isShiftedValue_of_crossing hF hP hc 0 0 (by norm_num) (by norm_num) m r r'
    (hz.trans (right_crossing_right P _ _).symm)

end General

/-- The crossing of such a diagram has the number `-2` or `-1`, as the 3-sphere has the value `1`
for `m = 1`. -/
theorem eq_zero_of_oneCrossing
    {F : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {n t : Fin 1 → ℤ}
    (hF : Manifold.FramingHomotopic (Manifold.sphereOrientation 3) Manifold.quatFrame F)
    (hP : Integrals.IsFramedValue.IsPresented (Manifold.sphereOrientation 3) F H₁ H₂ α β)
    (hc : IsFramedHeegaardCode (Manifold.sphereOrientation 3) F H₁ H₂ α β
      (fun _ => (-(1 / 2), [(0 : Fin 1)])) (fun _ => (1 / 2, [0])) n t) : (n 0 + 2) / 2 = 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have := connectedSpace_sphere
  set j := (n 0 + 2) / 2
  obtain ⟨A, _, _, _, Q, hQ⟩ := exists_qPow_eq_id_iff (N := j.natAbs + 1) (by omega)
  have hk : Function.Bijective fun a : ℂ => a • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) :=
    Hopf.smul_id_tensorUnit_bijective
  obtain ⟨z, hz⟩ := hk.2 (qPow Q.typed j)
  have h1 : IsShiftedValue Q ℂ 1 false false (Manifold.sphereOrientation 3) Manifold.quatFrame z :=
    isShiftedValue_of_oneCrossing hF hP hc 1 false false (hz.trans (by rw [add_assoc]; rfl))
  have h2 : IsShiftedValue Q ℂ 1 false false (Manifold.sphereOrientation 3) Manifold.quatFrame 1 :=
    isShiftedValue_quatFrame 1 false false
  have h : z = 1 := (AdditionalLemmas.Hennings.existsUnique_isFramedValue hk Q.typed
    Manifold.isFraming_quatFrame).unique (isShiftedValue_one_iff.1 h1) (isShiftedValue_one_iff.1 h2)
  have h3 : ((j.natAbs + 1 : ℕ) : ℤ) ∣ j := (hQ j).1 (hz.symm.trans (by rw [h]; exact one_smul _ _))
  exact Int.eq_zero_of_abs_lt_dvd h3 (by push_cast; omega)

/-- **The values of the 3-sphere for every exponent.** By the rule with the exponent
`2 (θ_l - θ_u) - 1/2 + m` the quaternion framing of the 3-sphere has the values `q ^ ⌊m / 2⌋` and
`q ^ ⌊(m - 1) / 2⌋`, for every Hopf object with integrals and its scalar `q`, and for every order of
the crossings on the circles. -/
theorem isShiftedValue_quatFrame_qPow {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [Preadditive C] {H : C} [HopfObj H] {P : Integrals H} {k : Type*}
    [Field k] [Linear k C] (m : ℤ) (r r' : Bool) {z : k}
    (hz : z • 𝟙 (𝟙_ C) = qPow P.typed (m / 2) ∨ z • 𝟙 (𝟙_ C) = qPow P.typed ((m - 1) / 2)) :
    IsShiftedValue P k m r r' (Manifold.sphereOrientation 3) Manifold.quatFrame z := by
  obtain hz | hz := hz
  · obtain ⟨F, H₁, H₂, α, β, n, t, hF, hP, hc, hn⟩ :=
      KuperbergFramed.exists_isPresented_sphere_of_odd
    have h := eq_zero_of_oneCrossing hF hP hc
    refine isShiftedValue_of_oneCrossing hF hP hc m r r' (hz.trans ?_)
    congr 1
    obtain ⟨i, hi⟩ := hn
    omega
  · obtain ⟨F, H₁, H₂, α, β, n, t, hF, hP, hc, hn⟩ :=
      KuperbergFramed.exists_isPresented_sphere_of_even
    have h := eq_zero_of_oneCrossing hF hP hc
    refine isShiftedValue_of_oneCrossing hF hP hc m r r' (hz.trans ?_)
    congr 1
    obtain ⟨i, hi⟩ := hn
    omega

/-- **By the rule as printed the 3-sphere has two values**: with the quaternion framing they are
`1` and `-1`, for Sweedler's algebra over the rational numbers and for every order of the crossings
on the circles. -/
theorem isShiftedValue_one_and_neg_one (r r' : Bool) :
    IsShiftedValue (sweedlerIntegrals ℚ) ℚ 0 r r' (Manifold.sphereOrientation 3) Manifold.quatFrame
        1 ∧
      IsShiftedValue (sweedlerIntegrals ℚ) ℚ 0 r r' (Manifold.sphereOrientation 3)
        Manifold.quatFrame (-1) := by
  refine ⟨isShiftedValue_quatFrame 0 r r', isShiftedValue_quatFrame_qPow 0 r r' (.inr ?_)⟩
  have h1 : qPow (sweedlerIntegrals ℚ).typed 1 = (-1 : ℚ) • 𝟙 (𝟙_ (FGModuleCat ℚ)) :=
    (right_crossing_right (sweedlerIntegrals ℚ) 1 0).symm.trans
      (sweedlerIntegrals_right_antipode_right ℚ)
  have h2 := qPow_comp (sweedlerIntegrals ℚ).typed 1 (-1)
  rw [h1, add_neg_cancel, qPow_zero, Linear.smul_comp, Category.id_comp] at h2
  change _ = qPow (sweedlerIntegrals ℚ).typed (-1)
  rw [← h2, smul_smul]
  norm_num

/-- **The exponent of the antipode is forced.** Kuperberg's rule with the exponent
`2 (θ_l - θ_u) - 1/2 + m` gives framed 3-manifolds at most one value for `m = 1` only: otherwise the
3-sphere has two different values for some Hopf algebra, whatever the order of the crossings on the
circles. -/
theorem exists_isShiftedValue_ne {m : ℤ} (hm : m ≠ 1) (r r' : Bool) :
    ∃ (A : Type) (_ : Ring A) (_ : HopfAlgebra ℂ A) (_ : Module.Finite ℂ A)
      (Q : Integrals (Hopf.fgObject ℂ A).X) (z z' : ℂ), z ≠ z' ∧
        IsShiftedValue Q ℂ m r r' (Manifold.sphereOrientation 3) Manifold.quatFrame z ∧
        IsShiftedValue Q ℂ m r r' (Manifold.sphereOrientation 3) Manifold.quatFrame z' := by
  have hk : Function.Bijective fun a : ℂ => a • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) :=
    Hopf.smul_id_tensorUnit_bijective
  obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' m
  · obtain ⟨A, _, _, _, Q, hQ⟩ := exists_qPow_eq_id_iff two_ne_zero
    obtain ⟨z, hz⟩ := hk.2 (qPow Q.typed a)
    obtain ⟨z', hz'⟩ := hk.2 (qPow Q.typed (a - 1))
    refine ⟨A, _, _, _, Q, z, z', fun h => ?_, isShiftedValue_quatFrame_qPow _ r r' (.inl ?_),
      isShiftedValue_quatFrame_qPow _ r r' (.inr ?_)⟩
    · have e : qPow Q.typed a = qPow Q.typed (a - 1) := by rw [← hz, ← hz', h]
      have h1 := qPow_comp Q.typed a (1 - a)
      rw [e, qPow_comp, sub_add_sub_cancel, sub_self, qPow_zero, add_sub_cancel] at h1
      have h2 := (hQ 1).1 h1.symm
      omega
    · refine hz.trans ?_
      congr 1
      omega
    · refine hz'.trans ?_
      congr 1
      omega
  · have ha : a ≠ 0 := fun h => hm (by rw [h]; norm_num)
    obtain ⟨A, _, _, _, Q, hQ⟩ := exists_qPow_eq_id_iff (N := a.natAbs + 1) (by omega)
    obtain ⟨z, hz⟩ := hk.2 (qPow Q.typed a)
    refine ⟨A, _, _, _, Q, z, 1, fun h => ha ?_, isShiftedValue_quatFrame_qPow _ r r' (.inl ?_),
      isShiftedValue_quatFrame _ r r'⟩
    · have h1 : ((a.natAbs + 1 : ℕ) : ℤ) ∣ a :=
        (hQ a).1 (hz.symm.trans (by rw [h]; exact one_smul _ _))
      exact Int.eq_zero_of_abs_lt_dvd h1 (by push_cast; omega)
    · refine hz.trans ?_
      congr 1
      omega

/-- **Kuperberg's Theorem 4.1 holds for one exponent.** Let the crossings be in the order of travel.
By the rule with the exponent `2 (θ_l - θ_u) - 1/2 + m` every framed closed connected oriented
3-manifold has exactly one value for every finite-dimensional Hopf algebra over the complex numbers
if and only if `m = 1`. -/
theorem existsUnique_isShiftedValue_iff {m : ℤ} :
    (∀ (A : Type) [Ring A] [HopfAlgebra ℂ A] [Module.Finite ℂ A]
      (Q : Integrals (Hopf.fgObject ℂ A).X) {B : Type} [TopologicalSpace B]
      (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B) (M : Type) [TopologicalSpace M]
      [T2Space M] [SecondCountableTopology M] [ChartedSpace B M] [IsManifold I ∞ M] [CompactSpace M]
      [BoundarylessManifold I M] [ConnectedSpace M] (o : Manifold.Orientation I M)
      (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p), Manifold.IsFraming o F →
        ∃! z : ℂ, IsShiftedValue Q ℂ m false false o F z) ↔ m = 1 := by
  constructor
  · intro h
    by_contra hm
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
    have := connectedSpace_sphere
    obtain ⟨A, _, _, _, Q, z, z', hz, h1, h2⟩ := exists_isShiftedValue_ne hm false false
    exact hz ((h A Q (𝓡 3) _ _ _ Manifold.isFraming_quatFrame).unique h1 h2)
  · rintro rfl A _ _ _ Q B _ I M _ _ _ _ _ _ _ _ o F hF
    exact (existsUnique_congr fun _ => isShiftedValue_one_iff).2
      (AdditionalLemmas.Hennings.existsUnique_isFramedValue Hopf.smul_id_tensorUnit_bijective Q.typed hF)

/-- **The values of the library are those for which Kuperberg's Theorem 4.1 holds.** Let the
crossings be in the order of travel. By the rule with the exponent `2 (θ_l - θ_u) - 1/2 + m` every
framed closed connected oriented 3-manifold has exactly one value for every finite-dimensional Hopf
algebra over the complex numbers if and only if these values are always those of
`Kuperberg.Integrals.IsFramedValue`. -/
theorem existsUnique_isShiftedValue_iff_isFramedValue {m : ℤ} :
    (∀ (A : Type) [Ring A] [HopfAlgebra ℂ A] [Module.Finite ℂ A]
      (Q : Integrals (Hopf.fgObject ℂ A).X) {B : Type} [TopologicalSpace B]
      (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B) (M : Type) [TopologicalSpace M]
      [T2Space M] [SecondCountableTopology M] [ChartedSpace B M] [IsManifold I ∞ M] [CompactSpace M]
      [BoundarylessManifold I M] [ConnectedSpace M] (o : Manifold.Orientation I M)
      (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p), Manifold.IsFraming o F →
        ∃! z : ℂ, IsShiftedValue Q ℂ m false false o F z) ↔
    ∀ (A : Type) [Ring A] [HopfAlgebra ℂ A] [Module.Finite ℂ A]
      (Q : Integrals (Hopf.fgObject ℂ A).X) {B : Type} [TopologicalSpace B]
      (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B) (M : Type) [TopologicalSpace M]
      [T2Space M] [SecondCountableTopology M] [ChartedSpace B M] [IsManifold I ∞ M] [CompactSpace M]
      [BoundarylessManifold I M] [ConnectedSpace M] (o : Manifold.Orientation I M)
      (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p), Manifold.IsFraming o F →
        ∀ z : ℂ, IsShiftedValue Q ℂ m false false o F z ↔ Integrals.IsFramedValue Q ℂ o F z := by
  rw [existsUnique_isShiftedValue_iff]
  constructor
  · rintro rfl A _ _ _ Q B _ I M _ _ _ _ _ _ _ _ o F _ z
    exact isShiftedValue_one_iff
  · intro h
    by_contra hm
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
    have := connectedSpace_sphere
    obtain ⟨A, _, _, _, Q, z, z', hz, h1, h2⟩ := exists_isShiftedValue_ne hm false false
    have h := h A Q (𝓡 3) _ _ _ Manifold.isFraming_quatFrame
    exact hz ((AdditionalLemmas.Hennings.existsUnique_isFramedValue Hopf.smul_id_tensorUnit_bijective
      Q.typed Manifold.isFraming_quatFrame).unique ((h z).1 h1) ((h z').1 h2))

end FurtherProofs.KuperbergExponent
