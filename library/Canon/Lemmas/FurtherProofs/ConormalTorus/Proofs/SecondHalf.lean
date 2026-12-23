/-
Knots with isotopic conormal tori are isotopic, up to a reflection.
-/
import Canon.Lemmas.Knot.ConormalSheaf.BoundaryMonodromy
import Canon.Lemmas.Knot.ConormalSheaf.Commutative
import Canon.Lemmas.Knot.ConormalSheaf.Hearts
import Canon.Lemmas.Knot.ConormalSheaf.KnotGlued
import Canon.Lemmas.Knot.ConormalSheaf.KnotRepresentations
import Canon.Lemmas.Knot.ConormalSheaf.Proofs.KnotGroup
import Canon.Lemmas.Knot.ConormalSheaf.Representations
import Canon.Lemmas.Knot.ConormalSheaf.Units
import Canon.Lemmas.MicrolocalSheaf.Movie.SheafEquivalence
import Canon.Lemmas.FurtherProofs.ConormalTorus.Isotopy
import Canon.Lemmas.FurtherProofs.ConormalTorus.Proofs.PeripheralSystem
import Canon.Lemmas.FurtherProofs.ConormalTorus.Tube

/-!
# Conormal tori determine knots

A Legendrian isotopy of the conormal tori of two knots extends to a homogeneous Hamiltonian isotopy,
which carries the sheaves with micro-support in one conormal to those with micro-support in the
other. These sheaves are glued from representations of the group of the knot and of `ℤ`, and their
extensions see the meridian and the longitude. So the knots have isomorphic peripheral systems.

## Main results

* `FurtherProofs.ConormalTorus.exists_mulEquiv_of_equivalence`: from sheaves to knot groups.
* `FurtherProofs.ConormalTorus.LegendrianIsotopic.ambientIsotopic_or_mirror`
-/

universe w w'

open CategoryTheory Set TopCat.Sheaf.Microlocal KnotContact MicrolocalSheaf Knot.ConormalSheaf
open scoped Manifold

noncomputable section

namespace FurtherProofs.ConormalTorus

/-- The zero section does not matter for a class of sheaves. -/
theorem microClass_inter_puncturedCotangent {k : Type} [Field k]
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of Space))]
    (Γ : Set (Manifold.CotangentBundle 𝓘(ℝ, Space) Space)) :
    microClass (k := k) 𝓘(ℝ, Space) (Γ ∩ puncturedCotangent 𝓘(ℝ, Space)) =
      microClass 𝓘(ℝ, Space) Γ := by
  have h : Γ ∩ puncturedCotangent 𝓘(ℝ, Space) ∪ {q | q.2 = 0} = Γ ∪ {q | q.2 = 0} := by
    ext q
    by_cases hq : q.2 = 0 <;> simp [puncturedCotangent, hq]
  unfold microClass
  rw [h]

/-- An equivalence between the sheaves with micro-support in the conormals of two knots that keeps
the stalk at a point off the knots gives an **isomorphism of the knot groups** that carries meridian
and longitude to conjugates, by one element, of meridian and longitude or their inverses. -/
theorem exists_mulEquiv_of_equivalence {k : Type} [Field k] [Subsingleton kˣ]
    [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory.{w'} (ModuleCat.{0} k)] {K K' : SpaceKnot}
    {ν ν' : Circle × Metric.closedBall (0 : ℂ) 1 → Space} (hν : Knot.IsTube K.carrier ν)
    (hν' : Knot.IsTube K'.carrier ν') (p p' : Circle × Circle) {m : Space} (hm : m ∉ K.carrier)
    (hm' : m ∉ K'.carrier)
    (e : (microClass (k := k) 𝓘(ℝ, Space)
        (knotConormal K ∩ puncturedCotangent 𝓘(ℝ, Space))).FullSubcategory ≌
      (microClass (k := k) 𝓘(ℝ, Space)
        (knotConormal K' ∩ puncturedCotangent 𝓘(ℝ, Space))).FullSubcategory)
    [e.functor.CommShift ℤ]
    (i : e.functor ⋙ (microClass (k := k) 𝓘(ℝ, Space)
        (knotConormal K' ∩ puncturedCotangent 𝓘(ℝ, Space))).ι ⋙ derivedStalk k m ≅
      (microClass (k := k) 𝓘(ℝ, Space)
        (knotConormal K ∩ puncturedCotangent 𝓘(ℝ, Space))).ι ⋙ derivedStalk k m) :
    ∃ (φ : FundamentalGroup ↥K.carrierᶜ (hν.boundaryTorus p) ≃*
        FundamentalGroup ↥K'.carrierᶜ (hν'.boundaryTorus p'))
      (c : FundamentalGroup ↥K'.carrierᶜ (hν'.boundaryTorus p')) (δ δ' : ℤˣ),
      φ (hν.meridian p) = c * hν'.meridian p' ^ (δ : ℤ) * c⁻¹ ∧
        φ (hν.longitude p) = c * hν'.longitude p' ^ (δ' : ℤ) * c⁻¹ := by
  have hK := isGlued_knotConormal (k := k) K hm
  have hK' := isGlued_knotConormal (k := k) K' hm'
  rw [← microClass_inter_puncturedCotangent] at hK hK'
  have := hν.uniqueProds p
  -- the sheaves on the complements give an isomorphism of the groups
  obtain ⟨f, ⟨hf⟩⟩ := exists_openEquivalence hK hK' e i
  obtain ⟨E, ⟨ε⟩⟩ := exists_openRepresentationEquiv hm hm' (hν.boundaryTorus p)
    (hν'.boundaryTorus p') f hf
  obtain ⟨φ⟩ := nonempty_mulEquiv_of_equivalence E ε
  by_cases hG : ∀ x y : FundamentalGroup ↥K.carrierᶜ (hν.boundaryTorus p), x * y = y * x
  · exact exists_mulEquiv_of_commutative φ hG (hν.zpowers_meridian_sup_commutator p)
      (hν.longitude_mem_commutator p) (hν'.zpowers_meridian_sup_commutator p')
      (fun n => hν'.eq_zero_of_meridian_zpow_mem_commutator p') (hν'.longitude_mem_commutator p')
  have hG' : ¬ ∀ x y : FundamentalGroup ↥K'.carrierᶜ (hν'.boundaryTorus p'), x * y = y * x :=
    fun h => hG fun x y => φ.injective (by rw [map_mul, map_mul, h])
  -- the knots are not trivial, so each sheaf on a knot has an extension
  obtain ⟨hQ, M, ⟨θ⟩⟩ := hν.exists_boundaryPart_iso (k := k) p (hν.commute_peripheral p)
    (hν.exists_parallel_mul_eq_longitude (hν.zpowers_meridian_sup_commutator p)
      fun n => hν.eq_zero_of_meridian_zpow_mem_commutator p)
  obtain ⟨hQ', M', ⟨θ'⟩⟩ := hν'.exists_boundaryPart_iso (k := k) p' (hν'.commute_peripheral p')
    (hν'.exists_parallel_mul_eq_longitude (hν'.zpowers_meridian_sup_commutator p')
      fun n => hν'.eq_zero_of_meridian_zpow_mem_commutator p')
  obtain ⟨f, g, β, ⟨hf⟩, hβ, hβ'⟩ := exists_openEquivalence_closedEquivalence hK hK'
    (fun Y hY hY₀ => exists_shift_hom_ne_zero _ (fun a b h => ((hν.zpow_mul_zpow_eq_one_iff p
      (mt (hν.longitude_eq_one_iff p).1 hG)).1 h).2) hQ M _ θ hY hY₀)
    (fun Y hY hY₀ => exists_shift_hom_ne_zero _ (fun a b h => ((hν'.zpow_mul_zpow_eq_one_iff p'
      (mt (hν'.longitude_eq_one_iff p').1 hG')).1 h).2) hQ' M' _ θ' hY hY₀) e i
  obtain ⟨E, ε, F, α, hα, hα'⟩ := exists_representationEquiv hm hm' M θ M' θ' hf hβ hβ'
  exact Knot.ConormalSheaf.exists_mulEquiv_of_equivalence _ _ (hν.zpowers_meridian_sup_commutator p)
    (fun n => hν.eq_zero_of_meridian_zpow_mem_commutator p) (hν.longitude_mem_commutator p)
    (hν'.zpowers_meridian_sup_commutator p')
    (fun n => hν'.eq_zero_of_meridian_zpow_mem_commutator p') (hν'.longitude_mem_commutator p')
    E ε F α hα hα'

/-- **Knots with Legendrian isotopic conormal tori are isotopic, up to a reflection.** -/
theorem LegendrianIsotopic.ambientIsotopic_or_mirror {K K' : SpaceKnot}
    (h : LegendrianIsotopic (unitConormal K) (unitConormal K')) :
    Skein.AmbientIsotopic 𝓘(ℝ, Space) K.carrier K'.carrier ∨
      Skein.AmbientIsotopic 𝓘(ℝ, Space) K.mirror.carrier K'.carrier := by
  obtain ⟨Φ, C, hΦ, hC, hK, hK', hid, hΦK⟩ := h.exists_isHomogeneousHamiltonianIsotopy
  obtain ⟨m, hm⟩ := (ne_univ_iff_exists_notMem _).1 hC.ne_univ
  have (X : TopCat.{0}) := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{0} (ZMod 2)) X)
  have := HasDerivedCategory.standard (ModuleCat.{0} (ZMod 2))
  have he := exists_sheafEquivalence (ZMod 2) hΦ hC hid
    (B := knotConormal K ∩ puncturedCotangent 𝓘(ℝ, Space)) inter_subset_right
    (fun q ⟨⟨t, ht, _⟩, _⟩ => hK (ht ▸ mem_iUnion_of_mem 0 ⟨t, rfl⟩)) hm
  rw [hΦK] at he
  obtain ⟨e, _, ⟨i⟩⟩ := he
  obtain ⟨f, -, -, -, hν, hor⟩ := exists_isTube_preservesOrientation K
  obtain ⟨f', -, -, -, hν', hor'⟩ := exists_isTube_preservesOrientation K'
  obtain ⟨φ, c, δ, δ', hμ, hl⟩ := exists_mulEquiv_of_equivalence hν hν' (1, 1) (1, 1)
    (fun h => hm (hK h)) (fun h => hm (hK' h)) e i
  refine ambientIsotopic_or_mirror_of_mulEquiv hν hν' hor hor' φ c ?_ ?_
  · obtain rfl | rfl := Int.units_eq_one_or δ <;> simp [hμ]
  · obtain rfl | rfl := Int.units_eq_one_or δ' <;> simp [hl]

end FurtherProofs.ConormalTorus
