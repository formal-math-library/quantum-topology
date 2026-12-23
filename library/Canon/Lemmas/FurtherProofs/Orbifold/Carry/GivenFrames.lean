/-
A bundle is carried to an isometric orbifold with given frames and ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IsometricBundle

/-!
# Bundles on isometric orbifolds with ends

Two isometric four-orbifolds with ends have the same frames off a compact set.  Let a bundle over
one of them be isomorphic to a bundle over the other one, and on the ends by isomorphisms of the
bundles of the slices.  Then it is carried there, with its ends, and the carried bundle is
isomorphic to the other bundle in the same way.

## Main result

* `FurtherProofs.Orbifold.exists_isEquivalence_of_isIsometry`
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*}
  [TopologicalSpace N] [T2Space N] [OrbifoldSpace I' N] {T' : MetricFrame I' N 4}
  {F' : QuaternionBundle T'}
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ}
  {B : ∀ k, QuaternionBundle (S k).frame} {Q : ∀ k, SliceTerm (B k)}
  {V : ∀ k, (S k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : ∀ k, (S k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (W : F.Ends (fun k => (S k).withBundle (B k) (Q k)) ε) (W' : F'.Ends S ε) {j : M ≃ₜ N}
  {K : Set M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {R : ℝ}

/-- **A bundle is carried to an isometric orbifold with given frames.**  The frames agree off the
compact set `K`.  If an isomorphism to the bundle `F'` is on the ends one of the slices, then the
carried bundle is isomorphic to `F'` in the same way. -/
theorem exists_isEquivalence_of_isIsometry (hV : ∀ k, (B k).IsTurn (S k).bundle (V k) (b k))
    (hK : IsCompact K) (hj : T.IsIsometry T' j.toOpenPartialHomeomorph)
    (hjK : T.IsIdentification T' (j.toOpenPartialHomeomorph.restr Kᶜ))
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F.toMetricBundle.IsCovered F'.toMetricBundle j.toOpenPartialHomeomorph U)
    (hKW : ∀ x ∈ K, W.time x ≤ 0)
    (hjW : ∀ k t y, 0 < ε k * t → j ((W.endAt k).map (t, y)) = (W'.endAt k).map (t, y))
    (hR : 0 ≤ R) (hUV : ∀ k t y, R < ε k * t →
      lift ((W.endAt k).map (t, y)) ∈ (regular : Set (Cover I M)) →
        U ((W.endAt k).map (t, y)) = V k y) :
    ∃ (F₁ : QuaternionBundle T') (W₁ : F₁.Ends (fun k => (S k).withBundle (B k) (Q k)) ε)
      (V' : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (d : N → FormSpace),
      F₁.IsEquivalence F j.symm.toOpenPartialHomeomorph (fun _ => .refl ℝ ℍ[ℝ]) (j '' K) ∧
      F₁.IsTurn F' V' d ∧ W₁.IsCarried W' V' V R ∧
      ∀ x, lift x ∈ (regular : Set (Cover I M)) → V' (j x) = U x := by
  have hKo := hK.isClosed.isOpen_compl
  obtain ⟨F₁, D, V', d, hD, h1, h2, h3⟩ := QuaternionBundle.exists_isBundleMap_of_isIsometry
    (j := j.toOpenPartialHomeomorph) rfl rfl hj hK.isClosed (hjK.of_eqOnSource ⟨by
      rw [OpenPartialHomeomorph.restr_source, hKo.interior_eq]
      rfl, fun _ _ => rfl⟩) hmul hU
  have h4 : F.toMetricBundle.IsIdentification F₁.toMetricBundle
      (j.toOpenPartialHomeomorph.restrOpen Kᶜ hKo) :=
    (h1.restrOpen _).isIdentification fun x hx => ⟨rfl, hD x hx.2, rfl⟩
  -- the ends
  have h5 (k : κ) : (B k).toMetricBundle.cylinder.IsIdentification F₁.toMetricBundle
      (W'.endAt k).map := by
    refine ((W.endAt k).isIdentification.trans h4).of_eqOnSource ⟨?_, fun p hp =>
      (hjW k p.1 p.2 (((W'.endAt k).mem_source_map p).1 hp)).symm⟩
    ext p
    refine ((W'.endAt k).mem_source_map p).trans ⟨fun hp => ?_, fun hp =>
      ((W.endAt k).mem_source_map p).1 hp.1⟩
    have hp' := ((W.endAt k).mem_source_map p).2 hp
    refine ⟨hp', trivial, fun hpK => (hKW _ hpK).not_gt ?_⟩
    exact hp.trans_eq (W.isEndSystem.apply_map k p hp').symm
  let W₁ : F₁.Ends (fun k => (S k).withBundle (B k) (Q k)) ε :=
    { endAt k := ⟨(W'.endAt k).map, (W'.endAt k).mem_source_map, h5 k⟩
      sign_mul_self := W'.sign_mul_self
      time := W'.time
      isEndSystem := W'.isEndSystem }
  have h6 : W₁.IsCarried W' V' V R := by
    refine ⟨rfl, fun _ _ _ => rfl, hR, fun k p hp hr => ?_⟩
    have h6 := hjW k p.1 p.2 (hR.trans_lt hp)
    have h7 : lift ((W.endAt k).map p) ∈ (regular : Set (Cover I M)) :=
      (hj.isPositive.lift_mem_regular_iff (mem_univ _)).1 <|
        (congrArg (fun y => lift y ∈ (regular : Set (Cover I' N))) h6).mpr hr
    exact (congrArg V' h6.symm).trans ((h3 _ h7).trans (hUV k p.1 p.2 hp h7))
  refine ⟨F₁, W₁, V', d, ⟨rfl, rfl, ?_, ?_, fun _ _ _ => rfl, hK.image j.continuous, ?_,
    fun _ => rfl⟩, h6.isTurn hV h2, h6, h3⟩
  · exact hj.isPositive.symm
  · exact (h1.symm hj.isPositive).isCovered
  · refine h4.symm.of_eqOnSource ⟨?_, fun _ _ => rfl⟩
    rw [OpenPartialHomeomorph.restr_source,
      (hK.image j.continuous).isClosed.isOpen_compl.interior_eq, j.image_eq_preimage_symm]
    ext y
    simp

end FurtherProofs.Orbifold
