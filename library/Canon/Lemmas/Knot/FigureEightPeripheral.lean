/-
The peripheral pair of the figure-eight knot, as words in the Artin presentation of its group.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Braid.ClosedBraidPeripheral
import Canon.Lemmas.Braid.FigureEightConjugator
import Canon.Lemmas.Braid.FigureEightRigid
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereComplementGroup

/-!
# The peripheral pair of the figure-eight knot as words

The figure-eight knot is the closed braid of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands, and its
group is presented by the generators `x₀, x₁, x₂` and the Artin relators of this word.
`Braid.IsClosedBraid.exists_isPeripheralPair_figureEight`: for a knot `L` of `ℝ³` that is the
closed braid of this word, the group of `L` in the 3-sphere has a peripheral pair `(μ, ℓ)` and
an isomorphism with the presented group that carries `μ` to `x₀` or its inverse and `ℓ` to
`Braid.figureEightLongitude` or its inverse.

The two loops come from the closed-braid model (`Braid.IsClosedBraid.exists_loops_presentedGroup`):
a small circle about the first strand and a push-off of the knot, inside the trace in `ℝ³` of a
zero-framed tube of the knot in the sphere.  The inverse stereographic projection carries them
to the sphere without changing the group, and `Knot.Tube.exists_isPeripheralPair_of_loops`
recognises a peripheral pair `(μ, ℓ)` with `μ` the class of the circle or its inverse and `ℓ` the
class of the push-off times a power of the class of the circle.  In the presentation the
push-off is the inverse of a conjugator of `x₀` to its image under the third power of the
automorphism of the word, which is the longitude word up to a power of `x₀`
(`Braid.figureEight_mk_conjugator`); the powers of `x₀` cancel because `ℓ` is trivial in the
abelianised group while `x₀` generates it.
-/

open scoped Manifold
open unitInterval Metric

namespace Braid

open Straighten

/-- A loop and a power of a generator, read by an exponent sum: in a group with elements `x`, `l`
that commute and a homomorphism `χ` to the integers with `χ x = 1`, `χ l = 0`, an element of the
form `(x ^ m * l) ^ {±1} * a ^ k` with `a = x ^ {±1}` on which `χ` vanishes is `l ^ {±1}`. -/
theorem eq_or_eq_inv_of_exponentSum {G : Type*} [Group G] {x l : G} (hxl : Commute x l)
    (χ : G →* Multiplicative ℤ) (hχx : χ x = Multiplicative.ofAdd 1) (hχl : χ l = 1)
    {a g : G} (ha : a = x ∨ a = x⁻¹) (m k : ℤ)
    (hg : g = x ^ m * l * a ^ k ∨ g = (x ^ m * l)⁻¹ * a ^ k) (hχg : χ g = 1) :
    g = l ∨ g = l⁻¹ := by
  obtain ⟨k', hk'⟩ : ∃ k' : ℤ, a ^ k = x ^ k' := by
    rcases ha with rfl | rfl
    · exact ⟨k, rfl⟩
    · exact ⟨-k, by rw [inv_zpow, zpow_neg]⟩
  rw [hk'] at hg
  have hχz : ∀ j : ℤ, χ (x ^ j) = Multiplicative.ofAdd j := by
    intro j
    rw [map_zpow, hχx, ← ofAdd_zsmul]
    simp
  rcases hg with rfl | rfl
  · left
    have h1 : x ^ m * l * x ^ k' = l * x ^ (m + k') := by
      rw [(hxl.zpow_left m).eq, mul_assoc, ← zpow_add]
    rw [h1] at hχg ⊢
    rw [map_mul, hχl, one_mul, hχz] at hχg
    have h2 : m + k' = 0 := Multiplicative.ofAdd.injective hχg
    rw [h2, zpow_zero, mul_one]
  · right
    have h1 : (x ^ m * l)⁻¹ * x ^ k' = l⁻¹ * x ^ (-m + k') := by
      rw [mul_inv_rev, mul_assoc, ← zpow_neg, ← zpow_add]
    rw [h1] at hχg ⊢
    rw [map_mul, map_inv, hχl, inv_one, one_mul, hχz] at hχg
    have h2 : -m + k' = 0 := Multiplicative.ofAdd.injective hχg
    rw [h2, zpow_zero, mul_one]

open FundamentalGroup Knot in
/-- **The peripheral pair of the figure-eight knot in the Artin presentation.**  Let `L` be a
knot of `ℝ³` that is the closed braid of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands.  Then the
group of `L`, seen in the 3-sphere, has a peripheral pair `(μ, ℓ)` and an isomorphism with the
group presented by the Artin relators of the word that carries the meridian `μ` to the generator
`x₀` or to its inverse, and the longitude `ℓ` to the word
`x₀ x₂ x₀⁻¹ x₂⁻¹ x₀ x₂⁻¹ x₁⁻¹ x₂` (`Braid.figureEightLongitude`) or to its inverse. -/
theorem IsClosedBraid.exists_isPeripheralPair_figureEight
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : IsClosedBraid figureEightWord L) :
    ∃ (x : L.toSphere.complement) (μ ℓ : FundamentalGroup L.toSphere.complement x)
      (Θ : FundamentalGroup L.toSphere.complement x ≃*
        PresentedGroup (Set.range (artinRelator figureEightWord))),
      Knot.IsPeripheralPair L.toSphere μ ℓ ∧
        (Θ μ = PresentedGroup.of 0 ∨ Θ μ = (PresentedGroup.of 0)⁻¹) ∧
        (Θ ℓ = figureEightLongitude ∨ Θ ℓ = figureEightLongitude⁻¹) := by
  have hw : figureEightWord ≠ [] := by simp [figureEightWord]
  -- a zero-framed tube of the knot in the sphere, and its trace in space
  obtain ⟨T, hz, hT, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere L.toSphere
    isOpen_univ (Set.subset_univ _)
  have hTo : IsOpen (Set.range (T 0)) := (T.isOpenMap 0).isOpen_range
  have hU : IsOpen (stereoInv ⁻¹' Set.range (T 0)) := hTo.preimage continuous_stereoInv
  have hLU : L.carrier ⊆ stereoInv ⁻¹' Set.range (T 0) := by
    intro z hz
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hz
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨(t, 0), T.core 0 t⟩
  obtain ⟨y, M, Λ, E, b, ⟨Hμ, hHμ, hHμ0, hHμ1⟩, ⟨Hℓ, θ, hθ, hHℓ, hHℓ0, hHℓ1⟩, hEM, hb, hEΛ⟩ :=
    hL.exists_loops_presentedGroup hw hU hLU 0 (N := 3) (by norm_num)
      minimalPeriod_strandPerm_figureEightWord
      (fun z hz => by simpa using iterate_wordMap_figureEightWord hz)
  -- the inverse stereographic projection, from the complement in space to that in the sphere
  have hpc := (hL.exists_mulEquiv_presentedGroup hw).1
  have hcar : L.toSphere.carrier = stereoInv '' L.carrier := Knot.Link.carrier_toSphere L
  have hconn : PathConnectedSpace ↥(L.toSphere.carrier)ᶜ := by
    rw [hcar]
    exact isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_compl_image_stereoInv L.isCompact_carrier hpc)
  have hAC : ∀ z, stereoInv z ∈ L.toSphere.carrier ↔ z ∈ L.carrier := by
    intro z
    rw [hcar]
    exact ⟨fun ⟨z', hz', h⟩ => stereoInv_injective h ▸ hz', fun hz => ⟨z, hz, rfl⟩⟩
  have hpole : spherePole ∉ L.toSphere.carrier := by
    rw [hcar]
    rintro ⟨z, -, hz⟩
    have h1 : stereoInv z ∈ Set.range stereoInv := Set.mem_range_self z
    rw [range_stereoInv_eq_compl_pole] at h1
    exact h1 hz
  let ι : C(↥(L.carrierᶜ), ↥(L.toSphere.carrier)ᶜ) :=
    ⟨fun z => ⟨stereoInv z, fun hz => z.2 ((hAC z).1 hz)⟩,
      (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  have hbij := map_bijective_of_coe_eq_stereoInv L.toSphere.isClosed_carrier hpole hAC ι
    (fun _ => rfl) y
  let e₁ : FundamentalGroup ↥(L.carrierᶜ) y ≃* FundamentalGroup L.toSphere.complement (ι y) :=
    MulEquiv.ofBijective (FundamentalGroup.map ι y) hbij
  let Θ : FundamentalGroup L.toSphere.complement (ι y) ≃*
      PresentedGroup (Set.range (artinRelator figureEightWord)) := e₁.symm.trans E
  -- the two loops and the two homotopies in the sphere
  let cμ : Path (X := L.toSphere.complement) (ι y) (ι y) := M.map ι.continuous
  let cℓ : Path (X := L.toSphere.complement) (ι y) (ι y) := Λ.map ι.continuous
  have hΘμ : Θ (fromPath (Path.Homotopic.Quotient.mk cμ)) =
      E (fromPath (Path.Homotopic.Quotient.mk M)) :=
    congrArg E (e₁.symm_apply_apply (fromPath (Path.Homotopic.Quotient.mk M)))
  have hΘℓ : Θ (fromPath (Path.Homotopic.Quotient.mk cℓ)) =
      E (fromPath (Path.Homotopic.Quotient.mk Λ)) :=
    congrArg E (e₁.symm_apply_apply (fromPath (Path.Homotopic.Quotient.mk Λ)))
  let Hμ' : C(I × I, Set.range (T 0)) :=
    ⟨fun p => ⟨stereoInv (Hμ p), (Hμ p).2⟩,
      (continuous_stereoInv.comp (continuous_subtype_val.comp Hμ.continuous)).subtype_mk _⟩
  let Hℓ' : C(I × I, Set.range (T 0)) :=
    ⟨fun p => ⟨stereoInv (Hℓ p), (Hℓ p).2⟩,
      (continuous_stereoInv.comp (continuous_subtype_val.comp Hℓ.continuous)).subtype_mk _⟩
  -- the class of `cμ` generates the abelianised group
  have hμa : Subgroup.zpowers
      (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk cμ))) = ⊤ := by
    have h1 : Subgroup.zpowers (Θ.abelianizationCongr
        (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk cμ)))) = ⊤ := by
      rw [abelianizationCongr_of, hΘμ, hEM, zpowers_abelianization_of_zero_figureEight]
    refine eq_top_iff.2 fun b _ => ?_
    have h2 : Θ.abelianizationCongr b ∈ Subgroup.zpowers (Θ.abelianizationCongr
        (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk cμ)))) := by
      rw [h1]
      trivial
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h2
    refine Subgroup.mem_zpowers_iff.2 ⟨j, Θ.abelianizationCongr.injective ?_⟩
    rw [map_zpow, hj]
  obtain ⟨ε, hε, k, hpp⟩ := T.exists_isPeripheralPair_of_loops hz hT cμ cℓ Hμ'
    (fun r => Subtype.ext (congrArg (fun q : ↥(stereoInv ⁻¹' Set.range (T 0)) =>
      stereoInv q) (hHμ r)))
    (fun s => congrArg stereoInv (hHμ0 s))
    (fun s => Subtype.ext (congrArg (fun q : ↥(stereoInv ⁻¹' Set.range (T 0)) =>
      stereoInv q) (hHμ1 s))) hμa Hℓ' θ hθ
    (fun r => Subtype.ext (congrArg (fun q : ↥(stereoInv ⁻¹' Set.range (T 0)) =>
      stereoInv q) (hHℓ r)))
    (fun s => congrArg stereoInv (hHℓ0 s))
    (fun s => congrArg stereoInv (hHℓ1 s))
  refine ⟨ι y, _, _, Θ, hpp, ?_, ?_⟩
  · rw [map_zpow, hΘμ, hEM]
    rcases hε with rfl | rfl <;> simp
  · obtain ⟨m, hm⟩ := figureEight_mk_conjugator b hb
    obtain ⟨χ, hχ, hχl⟩ := exists_hom_figureEight_exponentSum
    have hχg : χ (Θ (fromPath (Path.Homotopic.Quotient.mk cℓ) *
        fromPath (Path.Homotopic.Quotient.mk cμ) ^ k)) = 1 := by
      have h1 := congrArg (Abelianization.lift (χ.comp Θ.toMonoidHom))
        hpp.abelianization_of_eq_one
      rwa [Abelianization.lift_apply_of, map_one] at h1
    refine eq_or_eq_inv_of_exponentSum commute_of_zero_figureEightLongitude χ (hχ 0) hχl
      (a := PresentedGroup.of 0) (Or.inl rfl) m k (Or.inr ?_) hχg
    rw [map_mul, map_zpow, hΘμ, hΘℓ, hEM, hEΛ, hm]

end Braid
