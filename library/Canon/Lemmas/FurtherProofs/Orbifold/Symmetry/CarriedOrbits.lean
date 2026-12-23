/-
Numbers of solutions modulo automorphisms under equivalences of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Isomorphism
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Equivalence
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SymmetricFields

/-!
# Numbers of solutions modulo automorphisms under equivalences

Two orbifolds with ends have equivalent bundles, by a homeomorphism which is the identity far out on
the ends.  Then automorphisms of the bundles correspond, and so do the solutions of an equation
modulo automorphisms which keep it.

## Main definition

* `FurtherProofs.Orbifold.Problem.Isomorphism.coarsen`: isomorphisms of problems with more
  equivalent fields.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_isTurn`: automorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.areSymmetric_carry_iff`: fields.
* `FurtherProofs.Orbifold.Family.orbitNumber_of_isImage`,
  `FurtherProofs.Orbifold.Family.orbitNumber_carry`: **the numbers of solutions**.
-/

open scoped Manifold Quaternion
open Set Manifold
open FurtherProofs.InstantonKnot (formMap norm_formMap_one)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Coarsen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I' M']
  [MeasurableSpace M'] [BorelSpace M'] {T' : MetricFrame I' M' 4} {V D V' D' : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup D']
  [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D'] {𝒯 : Theory T V D} {𝒯' : Theory T' V' D'}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Problem 𝒯 Λ Φ} {P' : Problem 𝒯' Λ Φ}

/-- Isomorphisms of problems with more equivalent fields. -/
def Problem.Isomorphism.coarsen (e : P.Isomorphism P') {r : (M → V) → (M → V) → Prop}
    {r' : (M' → V') → (M' → V') → Prop} (h : ∀ A B, 𝒯.IsField A → 𝒯.IsField B →
      ((𝒯'.coarsen r').IsGaugeEquivalent (e.field A) (e.field B) ↔
        (𝒯.coarsen r).IsGaugeEquivalent A B)) :
    (P.coarsen r).Isomorphism (P'.coarsen r') where
  field := e.field
  jets := e.jets
  values := e.values
  isField_iff := e.isField_iff
  isGaugeEquivalent_iff hA hB := h _ _ hA hB
  isSolution_iff l A :=
    ⟨fun ⟨h1, h2, h3⟩ => let h := (e.isSolution_iff l A).1 ⟨h1, h2, h3⟩; ⟨h.1, h.2, h.3⟩,
      fun ⟨h1, h2, h3⟩ => let h := (e.isSolution_iff l A).2 ⟨h1, h2, h3⟩; ⟨h.1, h.2, h.3⟩⟩
  isLinearization_iff h := e.isLinearization_iff ⟨h.1, h.2, h.3⟩

end Coarsen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [OrbifoldSpace I₁ M₁]
  [I₁.Boundaryless] [T2Space M₁] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {T₁ : MetricFrame I₁ M₁ 4} {F₁ : QuaternionBundle T₁} {j : OpenPartialHomeomorph M₁ M}
  {V : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set M₁} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {W : F.Ends N ε} {W₁ : F₁.Ends N ε} {R : ℝ}

namespace QuaternionBundle

namespace IsEquivalence

variable (e : F₁.IsEquivalence F j V K)
  (hj : ∀ k t y, R < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y))
include e hj

omit [T2Space M] [T2Space M₁] in
/-- Automorphisms whose slices far out are in the groups `G` are carried to such. -/
theorem conj_mem_symmetries {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ W.symmetries G) :
    (fun x => (V x).trans ((U (j x)).trans (V x).symm)) ∈ W₁.symmetries G := by
  obtain ⟨r, hr⟩ := (e.isCompact.image W₁.isEndSystem.contMDiff.continuous).bddAbove
  obtain ⟨R', hR'⟩ := hU.2
  refine ⟨conj_mem_automorphisms e.isCovered e.source_eq e.map_mul hU.1, max (max 0 r) (max R R'),
    fun k t ht => ?_⟩
  obtain ⟨⟨h0, hr'⟩, hR, ht'⟩ := (max_lt_iff.1 ht).imp max_lt_iff.1 max_lt_iff.1
  convert hR' k t ht' using 2 with y
  beta_reduce
  rw [e.lift_eq fun hK => ?_, hj k t y hR]
  · rfl
  · exact ((hr (mem_image_of_mem _ hK)).trans_lt hr').ne
      (W₁.isEndSystem.apply_map k (t, y) (((W₁.endAt k).mem_source_map (t, y)).2 h0))

/-- **Automorphisms which correspond.** -/
theorem exists_isTurn {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ W.symmetries G) {b : M → FormSpace}
    (h : F.IsTurn F U b) : ∃ U₁ ∈ W₁.symmetries G, (∃ b₁, F₁.IsTurn F₁ U₁ b₁) ∧
      ∀ x q, V x (U₁ x q) = U (j x) (V x q) := by
  have h1 := e.conj_mem_symmetries hj hU
  have h2 (x : M₁) (q : ℍ[ℝ]) :
      V x ((V x).trans ((U (j x)).trans (V x).symm) q) = U (j x) (V x q) := (V x).apply_symm_apply _
  refine ⟨_, h1, ?_, h2⟩
  -- the shift is bounded
  obtain ⟨b₁, hb₁⟩ := h1.1
  have h3 : F.theory.IsField 0 := ⟨isConnection_zero, 0, fun x => by simp⟩
  obtain ⟨C, hC⟩ := (e.isField_carry.2 h3).2
  obtain ⟨D, hD⟩ := (e.isField_carry.2 (h.isField_carry.2 h3)).2
  refine ⟨b₁, hb₁, D + C, fun x => ?_⟩
  rw [eq_sub_of_add_eq' (e.carry_add h2 h3.1 h.isBundleMap hb₁ x)]
  exact (norm_sub_le _ _).trans (add_le_add (hD x) ((norm_formMap_one _ _).trans_le (hC x)))

/-- Automorphisms which correspond, in the other direction. -/
theorem exists_isTurn_symm {U₁ : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U₁ ∈ W₁.symmetries G)
    {b₁ : M₁ → FormSpace} (h : F₁.IsTurn F₁ U₁ b₁) : ∃ U ∈ W.symmetries G,
      (∃ b, F.IsTurn F U b) ∧ ∀ x q, V x (U₁ x q) = U (j x) (V x q) := by
  obtain ⟨U, hU, hb, h1⟩ := e.symm.exists_isTurn (W := W₁) (W₁ := W) (R := R) (fun k t y ht => by
    rw [← hj k t y ht, e.symm_apply_apply]) hU h
  refine ⟨U, hU, hb, fun x q => ?_⟩
  have h2 := h1 (j x) (V x q)
  simp only [e.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply] at h2
  rw [← h2, LinearIsometryEquiv.apply_symm_apply]

/-- **Fields which correspond** under automorphisms. -/
theorem areSymmetric_carry_iff {A B : M → FormSpace} (hA : F.IsConnection A) :
    F₁.AreSymmetric (W₁.symmetries G) (e.carry A) (e.carry B) ↔
      F.AreSymmetric (W.symmetries G) A B := by
  refine ⟨fun ⟨U₁, hU₁, b₁, h₁, hAB⟩ => ?_, fun ⟨U, hU, b, h, hAB⟩ => ?_⟩
  · obtain ⟨U, hU, ⟨b, h⟩, hUU⟩ := e.exists_isTurn_symm hj hU₁ h₁
    exact ⟨U, hU, b, h, e.carry.injective ((e.carry_carry hUU hA h h₁).symm.trans hAB)⟩
  · obtain ⟨U₁, hU₁, ⟨b₁, h₁⟩, hUU⟩ := e.exists_isTurn hj hU h
    exact ⟨U₁, hU₁, b₁, h₁, (e.carry_carry hUU hA h h₁).trans (congrArg e.carry hAB)⟩

end IsEquivalence

variable [J.Boundaryless]

omit [T2Space M] in
/-- Gauge transformations are automorphisms whose slices far out are gauge transformations. -/
theorem innerAutomorphisms_le_symmetries (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k) :
    F.innerAutomorphisms ≤ W.symmetries G := fun _ ⟨v, hv, hU⟩ =>
  ⟨F.innerAutomorphisms_le ⟨v, hv, hU⟩, 0, fun k _ ht =>
    hG k ⟨_, (W.toEnd k).slice_mem_gaugeGroup hv ht, fun _ => hU _⟩⟩

end QuaternionBundle

variable [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace M₁] [BorelSpace M₁]

open QuaternionBundle in
/-- **Numbers of solutions modulo automorphisms** are the same for equations which correspond under
an equivalence which is the identity far out on the ends. -/
theorem Family.orbitNumber_of_isImage (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (e : F₁.IsEquivalence F j V K)
    (hj : ∀ k t y, R < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    {P : Family F Unit} {P₁ : Family F₁ Unit}
    (hI : e.IsImage (P.problem fun _ _ => ()) (P₁.problem fun _ _ => ()))
    (hPG : (P.metric (), P.term ()) ∈ F.commutingData (W.symmetries G))
    (s : ∀ k, (N k).Orbit (G k)) :
    F₁.orbitNumber (W₁.symmetries G) (P₁.problem fun _ _ => ()) {z | z.2 ∈ W₁.withOrbits G s} 1 =
      F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ()) {z | z.2 ∈ W.withOrbits G s} 1 := by
  set i := (hI.transfer (fun _ => continuous_of_discreteTopology)
    fun _ => continuous_of_discreteTopology).isomorphism
  have h1 (A B : M → FormSpace) (hA : F.theory.IsField A) (hB : F.theory.IsField B) :
      (F₁.theory.coarsen (F₁.AreSymmetric (W₁.symmetries G))).IsGaugeEquivalent (i.field A)
        (i.field B) ↔ (F.theory.coarsen (F.AreSymmetric (W.symmetries G))).IsGaugeEquivalent A B :=
    (isGaugeEquivalent_coarsen_iff (innerAutomorphisms_le_symmetries hG) (e.isField_carry.2 hA)
      (e.isField_carry.2 hB)).trans ((e.areSymmetric_carry_iff hj hA.1).trans
        (isGaugeEquivalent_coarsen_iff (innerAutomorphisms_le_symmetries hG) hA hB).symm)
  have hK : (i.coarsen h1).pairs ⁻¹' {z | z.2 ∈ W₁.withOrbits G s} = {z | z.2 ∈ W.withOrbits G s} :=
    ext fun z => exists_congr fun x => and_congr_right' (e.carry_mem_withLimits hj)
  refine ((i.coarsen h1).count_eq (σ := 1) ?_).symm.trans ?_
  · intro z hz z' hz' _ hzz hr
    obtain ⟨y, rfl⟩ := i.pairs.surjective z
    obtain ⟨y', rfl⟩ := i.pairs.surjective z'
    have hy : (P.problem fun _ _ => ()).IsSolution y :=
      (i.isSolution_iff y.1 y.2).1 ⟨hz.1.1, hz.1.2, hz.1.3⟩
    have hy' : (P.problem fun _ _ => ()).IsSolution y' :=
      (i.isSolution_iff y'.1 y'.2).1 ⟨hz'.1.1, hz'.1.2, hz'.1.3⟩
    obtain ⟨U, hU, b, h, h2⟩ := (isGaugeEquivalent_coarsen_iff
      (innerAutomorphisms_le_symmetries hG) hy.1 hy'.1).1 ((h1 _ _ hy.1 hy'.1).1 hzz)
    have h3 : h.IsImage (P.problem fun _ _ => ()) (P.problem fun _ _ => ()) :=
      ⟨fun _ _ => rfl, fun _ _ x hA => hPG U hU b h _ hA x, fun _ _ => rfl⟩
    have h4 : h3.transfer.isomorphism.pairs y = y' := Prod.ext rfl h2
    exact ⟨(i.isRegular_iff hy').2 (h4 ▸ (h3.transfer.isomorphism.isRegular_iff hy).2
      ((i.isRegular_iff hy).1 hr)), rfl⟩
  · rw [hK]
    rfl

/-- **Numbers of solutions modulo automorphisms** do not change along equivalences which are the
identity far out on the ends. -/
theorem Family.orbitNumber_carry {C₀ : Set M} (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (e : F₁.IsEquivalence F j V K)
    (hj : ∀ k t y, R < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hKC : ∀ x ∈ K, j x ∉ C₀) (hC₀ : IsClosed C₀) {P : Family F Unit} (hP : P.IsWithin C₀)
    (hPs : ∀ x, ((P.metric ()).toFun x).PosDef)
    (hPG : (P.metric (), P.term ()) ∈ F.commutingData (W.symmetries G))
    (s : ∀ k, (N k).Orbit (G k)) :
    F₁.orbitNumber (W₁.symmetries G) ((P.carry hP e hC₀ hKC).problem fun _ _ => ())
        {z | z.2 ∈ W₁.withOrbits G s} 1 =
      F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ()) {z | z.2 ∈ W.withOrbits G s} 1 :=
  orbitNumber_of_isImage hG e hj (isImage_carry hP e hC₀ hKC (fun _ => hPs) fun _ _ => rfl) hPG s

end FurtherProofs.Orbifold
