/-
Pairs of handlebodies bend: their settings with one more circle on a torus each.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairingsOver
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.SewnSettings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ThinGuards

/-!
# Pairs of handlebodies bend

A pair of handlebodies of a surface gives one of the surface with one more handle: each of the two
circles of the handle bounds in one of them. Settings of the pair off a disc, with the coordinate
circles of a torus or circles close to them, are settings of the new pair.

## Main results

* `FurtherProofs.FloerNaturality.IsPairSetting.addCircle`: settings with circles on a torus.
* `FurtherProofs.FloerNaturality.NeckPlace.bends_bodyPair`: pairs of handlebodies bend.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles Canon
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} (N : NeckPlace E) {c : BoundaryCoordinates E.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2)) {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
  {K : Cut F'} {e : K.Dual} {β : Diffeo F K.base}

/-- The coordinate circles of the torus are a system. -/
theorem isTorusSystem_pair : IsTorusSystem ![torusLower, torusUpper] := by
  have h := isTorusSystem_comp (isTorusSystem_thinTriple one_ne_zero abs_one.le) (e := ![0, 2])
    (by decide)
  rwa [show thinTriple 1 ∘ ![0, 2] = ![torusLower, torusUpper] from
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at h

section Setting

variable {P : BodyPair F} {P' : BodyPair F'}
  (hO : ∀ χ ∈ pairPairings d P, ∃ χ' ∈ pairPairings (E := N.model hc) d' P', IsPairingOver c χ χ')
  {n : ℕ} {f : Flavour} {a : Fin n → CircleFamily E} {δ : Fin n → Circle → AngleTorus}
  {T T' : Set (Fin n)}

include hO in
/-- **Settings of a pair of handlebodies**, with one more circle each on the torus. -/
theorem IsPairSetting.addCircle (h : IsPairSetting d m P f a T T') (ha : ∀ i, N.Misses (a i))
    {b : Fin n → CircleFamily (N.model hc)} (hb : ∀ i, b i = N.addCircle hc (a i) (δ i))
    (hδ : IsTorusSystem δ) (hδ' : AreTorusGuarded δ)
    (hl : ∀ i ∈ T, IsDiagramFamily E (a i) →
      AreEquivalentFamilies (E.w m) (bodyCircles d m P.lower) (a i) →
      AreEquivalentFamilies ((N.model hc).w m) (bodyCircles (E := N.model hc) d' m P'.lower) (b i))
    (hu : ∀ i ∈ T', IsDiagramFamily E (a i) →
      AreEquivalentFamilies (E.w m) (bodyCircles d m P.upper) (a i) →
      AreEquivalentFamilies ((N.model hc).w m) (bodyCircles (E := N.model hc) d' m P'.upper)
        (b i)) :
    IsPairSetting (E := N.model hc) d' m P' f b T T' := by
  obtain rfl : b = fun i => N.addCircle hc (a i) (δ i) := funext hb
  obtain ⟨χ, hχ, h⟩ := h
  obtain ⟨χ', hχ', ho⟩ := hO χ hχ
  exact ⟨χ', hχ', h.addCircle N hc ha ho hδ hδ'
    (fun i hi => hl i hi (h.areFamilies.isDiagramFamily i))
    fun i hi => hu i hi (h.areFamilies.isDiagramFamily i)⟩

end Setting

variable (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
  (hK : K.curve.range = d' '' (newMap c '' range torusLower))
  (he : e.curve.range = d' '' (newMap c '' range torusUpper))
  (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x)))
include hk hd hd' hK he hβ

/-- **Pairs of handlebodies bend.** -/
theorem NeckPlace.bends_bodyPair {P : BodyPair F} {P' : BodyPair F'}
    (hP : BodyPair.bend K e (BodyPair.move β P) = P') :
    N.Bends hc m (pairTuples d m P) (IsPairSetting d m P) (bodyCircles d m P.lower)
      (bodyCircles d m P.upper) (pairTuples (E := N.model hc) d' m P')
      (IsPairSetting (E := N.model hc) d' m P') (bodyCircles (E := N.model hc) d' m P'.lower)
      (bodyCircles (E := N.model hc) d' m P'.upper) := by
  have hl : ∀ {a : CircleFamily E} {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus},
      N.Misses a → IsDiagramFamily E a → IsTorusMotion σ →
      AreEquivalentFamilies (E.w m) (bodyCircles d m P.lower) a →
      AreEquivalentFamilies ((N.model hc).w m) (bodyCircles (E := N.model hc) d' m P'.lower)
        (N.addCircle hc a (σ ∘ torusLower)) := fun ha ha' hσ h =>
    hP ▸ N.areEquivalentFamilies_addCut hc hk hd hd' hK hβ P.exists_lower ha ha' hσ h
  have hu : ∀ {b : CircleFamily E} {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus},
      N.Misses b → IsDiagramFamily E b → IsTorusMotion σ →
      AreEquivalentFamilies (E.w m) (bodyCircles d m P.upper) b →
      AreEquivalentFamilies ((N.model hc).w m) (bodyCircles (E := N.model hc) d' m P'.upper)
        (N.addCircle hc b (σ ∘ torusUpper)) := fun hb hb' hσ h =>
    hP ▸ N.areEquivalentFamilies_addDual hc hk hd hd' hK he hβ P.exists_upper hb hb' hσ h
  have hO : ∀ χ ∈ pairPairings d P, ∃ χ' ∈ pairPairings (E := N.model hc) d' P',
      IsPairingOver c χ χ' := fun χ hχ =>
    let ⟨χ', ho, _, h⟩ := exists_isPairingOver hc hk hK hβ hχ
    ⟨χ', hP ▸ h e, ho⟩
  exact
    { lower := hl
      upper := hu
      pair {f a b} ha hb h := h.addCircle N hc hO (δ := ![torusLower, torusUpper])
        (Fin.forall_fin_two.2 ⟨ha, hb⟩) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) isTorusSystem_pair
        areTorusGuarded_pair
        (by rintro _ rfl h h'; exact hl ha h isTorusMotion_refl h')
        (by rintro _ rfl h h'; exact hu hb h isTorusMotion_refl h')
      lower_triple {f a' a b σ} ha' ha hb hσ hδ ht h := by
        refine h.addCircle N hc hO (δ := ![torusLower, σ ∘ torusLower, torusUpper])
          (Fin.forall_fin_succ.2 ⟨ha', Fin.forall_fin_two.2 ⟨ha, hb⟩⟩)
          (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩) hδ
          (ht.areTorusGuarded injective_id) ?_ ?_
        · rintro _ (rfl | rfl) h h'
          exacts [hl ha' h isTorusMotion_refl h', hl ha h hσ h']
        · rintro _ rfl h h'
          exact hu hb h isTorusMotion_refl h'
      upper_triple {f a b b' σ δ} ha hb hb' hσ hδ hr ht h := by
        have hm : ∀ i, N.Misses (![a, b, b'] i) :=
          Fin.forall_fin_succ.2 ⟨ha, Fin.forall_fin_two.2 ⟨hb, hb'⟩⟩
        have H := (h.choose_spec.2.areFamilies.addCircle N hc hm hδ).isDiagramFamily
        refine h.addCircle N hc hO hm (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩)
          hδ (ht.areTorusGuarded (by decide)) ?_ ?_
        · rintro _ rfl h h'
          exact N.areEquivalentFamilies_of_range_eq (hl ha h isTorusMotion_refl h') (H 0)
            (congrFun hr 0)
        · rintro _ (rfl | rfl) h h'
          exacts [N.areEquivalentFamilies_of_range_eq (hu hb h isTorusMotion_refl h') (H 1)
            (congrFun hr 1), N.areEquivalentFamilies_of_range_eq (hu hb' h hσ h') (H 2)
              (congrFun hr 2)]
      mem_iff {a b σ σ' ρ} ha hb ha' hb' hx hσ hσ' hρ hl hu h h' x hx' p hp := hP ▸
        N.gluePoint_mem_pairTuples_iff hc hk hd hd' hK he hβ ha hb ha' hb' hx h h' hx' hσ hσ' hρ hl
          hu hp }

end FurtherProofs.FloerNaturality

end
