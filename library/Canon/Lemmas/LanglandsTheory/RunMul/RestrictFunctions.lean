import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint
import Canon.Lemmas.LanglandsTheory.RunMul.PuncturedPoles
import Canon.Lemmas.LanglandsSpectral.HK.DiscStages
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.DiscQuotientChange

/-!
# Restricting functions on the disc of a chain to fewer labels

Restriction from the disc around some labels to that around fewer of them is surjective modulo
the powers of the ideal of the graphs, whose inverse images are the powers of one ideal.  On the
disc punctured at the fewer points this ideal generates the unit ideal and bounds all poles.

## Main results

* `LanglandsTheory.RunMul.comap_graphsSumIdeal_pow`
* `LanglandsTheory.RunMul.exists_map_sub_mem_graphsSumIdeal_pow`
* `LanglandsTheory.RunMul.map_comap_graphsSumIdeal_eq_top`
* `LanglandsTheory.RunMul.exists_pow_mul_mem_range`
* `LanglandsTheory.RunMul.injective_of_injective_comp`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.ChainPoint LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.RunMul

section Algebra

variable {S T S' T' : Type*} [CommRing S] [CommRing T] [CommRing S'] [CommRing T']

/-- Inverse images of ideals along maps identified by isomorphisms. -/
theorem comap_map_of_bijective {θ : S →+* S'} {θ' : T →+* T'} {d : S →+* T} {φ : S' →+* T'}
    (hθ : Function.Bijective θ) (hθ' : Function.Bijective θ') (h : ∀ s, φ (θ s) = θ' (d s))
    (𝔞 : Ideal T) : (𝔞.map θ').comap φ = (𝔞.comap d).map θ := by
  refine Ideal.comap_injective_of_surjective θ hθ.2 ?_
  rw [Ideal.comap_map_of_bijective θ hθ, Ideal.comap_comap, show φ.comp θ = θ'.comp d from
    RingHom.ext h, ← Ideal.comap_comap, Ideal.comap_map_of_bijective θ' hθ']

/-- A map of rings off a divisor is injective when it is on the functions and poles are bounded. -/
theorem injective_of_injective_comp (ι : S →+* T) (g : T →+* T')
    (hg : Function.Injective (g.comp ι)) {I : Ideal S} (hI : I.map ι = ⊤)
    (hpole : ∀ c, ∃ E, ∀ t ∈ I ^ E, ι t * c ∈ ι.range) : Function.Injective g := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨E, hE⟩ := hpole c
  have h : (I ^ E).map ι ≤ (Submodule.span T {c}).annihilator := Ideal.map_le_iff_le_comap.2
    fun t ht => by
      obtain ⟨s, hs⟩ := hE t ht
      have hs0 : s = 0 := hg (by rw [RingHom.comp_apply, hs, map_mul, hc, mul_zero, map_zero])
      rw [Ideal.mem_comap, Submodule.mem_annihilator_span_singleton, smul_eq_mul, ← hs, hs0,
        map_zero]
  rw [Ideal.map_pow, hI, Ideal.top_pow] at h
  simpa [Submodule.mem_annihilator_span_singleton] using h (Submodule.mem_top (x := (1 : T)))

end Algebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (A : ChainPoint.{u, w} X (hopfGroup k H)) {L L' : Set (FactorisationOperation.Label A.operation)}
  (hL : L' ⊆ L)
omit [Algebra.FiniteType k H]

/-- The disc around some labels, punctured at some of them. -/
abbrev puncturedOn : PuncturedDiscData X where
  algebra := A.algebra
  points := ChainNode.pointsAt A.points L
  punctured := ChainNode.pointsAt A.points L'
  punctured_subset _ hq := by
    rw [ChainNode.mem_pointsAt] at hq ⊢
    exact hq.imp fun i hi => ⟨hL hi.1, hi.2⟩

/-- The inverse image of the ideal of the graphs of fewer labels is that of a subtuple. -/
theorem comap_graphsSumIdeal_pow_eq (E : ℕ) :
    (A.graphsSumIdeal L' ^ E).comap
        (PuncturedDiscData.functionsFunctor.map (A.discOnHom hL)).hom.toRingHom =
      (subtupleIdeal (PuncturedDiscData.isSubtuple (A.discOnHom hL))).map
        (toPuncturedAt (A.discOn L).tuple (A.discOn L).puncturedLabels).hom ^ E := by
  rcases E with _ | n
  · rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, Ideal.comap_top]
  refine Eq.trans ?_ ((congrArg (Ideal.map _) (comap_discKer_eq_pow
    (PuncturedDiscData.isSubtuple (A.discOnHom hL))
    (PuncturedDiscData.testHom_id A.algebra) n)).trans (Ideal.map_pow _ _ _))
  refine (congrArg (Ideal.comap _) ((congrArg (Ideal.map _)
    (discKer_eq_pow (A.discOn L').tuple n)).trans (Ideal.map_pow _ _ _)).symm).trans ?_
  exact comap_map_of_bijective (bijective_toPuncturedAt (discOn_punctured A))
    (bijective_toPuncturedAt (discOn_punctured A)) (functionsMap_toPuncturedAt (A.discOnHom hL)) _

/-- The inverse image of a power of the ideal of the graphs of fewer labels is a power. -/
theorem comap_graphsSumIdeal_pow (E : ℕ) :
    (A.graphsSumIdeal L' ^ E).comap
        (PuncturedDiscData.functionsFunctor.map (A.discOnHom hL)).hom.toRingHom =
      (A.graphsSumIdeal L').comap
        (PuncturedDiscData.functionsFunctor.map (A.discOnHom hL)).hom.toRingHom ^ E := by
  have h₁ := comap_graphsSumIdeal_pow_eq A hL 1
  rw [pow_one, pow_one] at h₁
  rw [h₁, comap_graphsSumIdeal_pow_eq A hL E]

/-- **Restriction of functions to fewer labels is surjective modulo powers of the ideal of their
graphs.** -/
theorem exists_map_sub_mem_graphsSumIdeal_pow (E : ℕ)
    (c : PuncturedDiscData.functionsFunctor.obj (A.discOn L')) :
    ∃ s, (PuncturedDiscData.functionsFunctor.map (A.discOnHom hL)).hom.toRingHom s - c ∈
      A.graphsSumIdeal L' ^ E := by
  rcases E with _ | n
  · exact ⟨0, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
  obtain ⟨r, rfl⟩ := (bijective_toPuncturedAt (D := A.discOn L') (discOn_punctured A)).2 c
  obtain ⟨b, hb⟩ := exists_discMap_sub_mem (PuncturedDiscData.isSubtuple (A.discOnHom hL))
    (PuncturedDiscData.testHom_id A.algebra) n r
  refine ⟨(toPuncturedAt (A.discOn L).tuple (A.discOn L).puncturedLabels).hom b, ?_⟩
  erw [functionsMap_toPuncturedAt (A.discOnHom hL) b, ← map_sub, ← Ideal.map_pow]
  refine Ideal.mem_map_of_mem _ ?_
  rw [discKer_eq_pow] at hb
  exact hb

variable (f : A.discOn L ⟶ puncturedOn A hL) (hf : f.map = 𝟙 A.algebra)
include hf

/-- Restriction to a disc with more punctures, read on the ring of the disc. -/
theorem map_toPuncturedAt_of_eq_id (r : discRing (A.discOn L).tuple) :
    (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom
        ((toPuncturedAt (A.discOn L).tuple (A.discOn L).puncturedLabels).hom r) =
      (toPuncturedAt (puncturedOn A hL).tuple (puncturedOn A hL).puncturedLabels).hom r := by
  refine (functionsMap_toPuncturedAt f r).trans ?_
  rw [(PuncturedDiscData.isSubtuple f).discMap_id
    ((congrArg testHom hf).trans (PuncturedDiscData.testHom_id A.algebra))]
  rfl

/-- **On the disc punctured at the fewer labels their ideal generates the unit ideal.** -/
theorem map_comap_graphsSumIdeal_eq_top :
    ((A.graphsSumIdeal L').comap
        (PuncturedDiscData.functionsFunctor.map (A.discOnHom hL)).hom.toRingHom).map
      (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom = ⊤ := by
  have h₁ := comap_graphsSumIdeal_pow_eq A hL 1
  rw [pow_one, pow_one] at h₁
  rw [h₁, Ideal.map_map, show (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.comp
      (toPuncturedAt (A.discOn L).tuple (A.discOn L).puncturedLabels).hom =
    (toPuncturedAt (puncturedOn A hL).tuple (puncturedOn A hL).puncturedLabels).hom from
      RingHom.ext (map_toPuncturedAt_of_eq_id A hL f hf)]
  exact map_subtupleIdeal_eq_top _ (PuncturedDiscData.testHom_id A.algebra)
    (fun q => ⟨q.1, (puncturedOn A hL).punctured_subset q.2⟩) (fun _ => rfl) fun q => q.2

/-- **On the disc punctured at the fewer labels poles are bounded by their ideal.** -/
theorem exists_pow_mul_mem_range
    (c : PuncturedDiscData.functionsFunctor.obj (puncturedOn A hL)) :
    ∃ E, ∀ t ∈ (A.graphsSumIdeal L').comap
        (PuncturedDiscData.functionsFunctor.map (A.discOnHom hL)).hom.toRingHom ^ E,
      (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom t * c ∈
        (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.range := by
  obtain ⟨E, hE⟩ := exists_pow_subtupleIdeal_mul_mem_range
    (PuncturedDiscData.isSubtuple (A.discOnHom hL)) (PuncturedDiscData.testHom_id A.algebra)
    (P := (puncturedOn A hL).puncturedLabels) (fun p hp => ⟨⟨p.1, hp⟩, rfl⟩) c
  refine ⟨E, fun t ht => ?_⟩
  have hθ := bijective_toPuncturedAt (D := A.discOn L) (discOn_punctured A)
  rw [← comap_graphsSumIdeal_pow, comap_graphsSumIdeal_pow_eq, ← Ideal.map_pow] at ht
  obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hθ.2).1 ht
  obtain ⟨b, hb⟩ := hE r hr
  refine ⟨(toPuncturedAt (A.discOn L).tuple (A.discOn L).puncturedLabels).hom b, ?_⟩
  rw [map_toPuncturedAt_of_eq_id A hL f hf, map_toPuncturedAt_of_eq_id A hL f hf]
  exact hb

end LanglandsTheory.RunMul

end
