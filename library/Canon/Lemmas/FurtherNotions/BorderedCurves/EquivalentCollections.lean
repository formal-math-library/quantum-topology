/-
Reduced collections of curves that are equivalent as collections.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.RegularClass
import Canon.Lemmas.BorderedFloer.CurveUniqueness.EquivalenceClass

/-!
# Equivalent reduced collections match component by component

Equivalence of collections of decorated curves allows parallel components to be joined and periodic
ones to be unwound.  Between two reduced collections, one of them pulled tight, none of this
remains: their components correspond, each moved by a regular homotopy, possibly reversed, with
conjugate local systems.  Every collection equivalent to a pulled tight one turns tightly, so the
type D structure, which sees free homotopy classes only, tells its components apart.

## Main results

* `FurtherNotions.BorderedCurves.isRegularlyHomotopic_of_hasTightTurning`: free homotopy is enough for
  curves that turn tightly.
* `FurtherNotions.BorderedCurves.isTypeDOfCurves_iff_of_isEquivalent`: equivalent collections have the
  same type D structures.
* `FurtherNotions.BorderedCurves.exists_equiv_isEquivalent`: the matching of reduced collections.
* `FurtherNotions.BorderedCurves.exists_pulledTight_of_isEquivalent`: pulled tight positions of the
  components of a reduced collection.
-/

noncomputable section

namespace FurtherNotions.BorderedCurves

open BorderedFloer BorderedFloer.PuncturedTorus BorderedFloer.CurvePosition
  BorderedFloer.CurveUniqueness BorderedFloer.RegularHomotopy

/-- All components of a collection turn tightly exactly when those of an equivalent one do. -/
theorem forall_hasTightTurning_iff {S T : Multiset DecoratedCurve}
    (h : DecoratedCurve.IsEquivalent S T) :
    (∀ d ∈ S, HasTightTurning d.curve) ↔ ∀ d ∈ T, HasTightTurning d.curve := by
  induction h with
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b d _ _ ih ih' => exact ih.trans ih'
  | rel a b hab =>
    obtain ⟨U, ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, d, ⟨ha, hb, -⟩, rfl, rfl⟩⟩ := hab
    · simp only [Multiset.forall_mem_cons]
      refine and_congr_left' ?_
      rcases hab with ⟨-, ⟨hr, -⟩ | ⟨hr, -⟩⟩ | ⟨n, -, hn, hr, -⟩
      · exact hasTightTurning_iff_of_isRegularlyHomotopic a.isImmersed hr
      · exact (hasTightTurning_iff_of_isRegularlyHomotopic a.isImmersed hr).trans
          hasTightTurning_reverse_iff
      · exact (hasTightTurning_iff_of_isRegularlyHomotopic a.isImmersed hr).trans
          (hasTightTurning_comp_mul_iff b.isImmersed (by omega))
    · simp only [Multiset.forall_mem_cons,
        hasTightTurning_iff_of_isRegularlyHomotopic a.isImmersed ha,
        hasTightTurning_iff_of_isRegularlyHomotopic b.isImmersed hb]
      tauto

/-- Freely homotopic curves that turn tightly are regularly homotopic. -/
theorem isRegularlyHomotopic_of_hasTightTurning {γ γ' : ℝ → ℝ × ℝ} (hγ : IsImmersedCurve γ)
    (hγ' : IsImmersedCurve γ') (ht : HasTightTurning γ) (ht' : HasTightTurning γ')
    (h : IsFreelyHomotopic γ γ') : IsRegularlyHomotopic γ γ' := by
  obtain ⟨δ, L, W, q, m, hδ, hγδ, hL, hp, hinj, hm, hγm⟩ := ht
  obtain ⟨δ', L', W', q', m', hδ', hγδ', hL', hp', hinj', hm', hγm'⟩ := ht'
  obtain rfl := hasTurning_eq_of_isFreelyHomotopic hδ hL hp hinj hδ' hL' hp' hinj'
    (isFreelyHomotopic_trans (isFreelyHomotopic_symm hγδ) (isFreelyHomotopic_trans h hγδ')) hm hm'
  exact isRegularlyHomotopic_of_isFreelyHomotopic hγ hγ' h hγm hγm'

variable {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G} {H : ℝ × ℝ ≃ₜ ℝ × ℝ} {r r' : ℕ}
  {C : Fin r → DecoratedCurve} {C' : Fin r' → DecoratedCurve}

/-- **Equivalent collections have the same type D structures.** -/
theorem isTypeDOfCurves_iff_of_isEquivalent (hH : IsTorusChange H)
    (h : DecoratedCurve.IsEquivalent (Finset.univ.val.map C) (Finset.univ.val.map C')) :
    IsTypeDOfCurves N C H ↔ IsTypeDOfCurves N C' H := by
  suffices key : ∀ S T, Relation.EqvGen CollectionStep S T →
      ((∃ (r : ℕ) (C : Fin r → DecoratedCurve), (List.ofFn C : Multiset DecoratedCurve) = S ∧
          IsTypeDOfCurves N C H) ↔
        ∃ (r : ℕ) (C : Fin r → DecoratedCurve), (List.ofFn C : Multiset DecoratedCurve) = T ∧
          IsTypeDOfCurves N C H) by
    have key' := key _ _ h
    simp only [Fin.univ_val_map] at key'
    refine ⟨fun hN => ?_, fun hN => ?_⟩
    · obtain ⟨s, D, hD, hN'⟩ := key'.1 ⟨r, C, rfl, hN⟩
      exact isTypeDOfCurves_of_perm hD hN'
    · obtain ⟨s, D, hD, hN'⟩ := key'.2 ⟨r', C', rfl, hN⟩
      exact isTypeDOfCurves_of_perm hD hN'
  intro S T hST
  induction hST with
  | rel a b hab => exact exists_isTypeDOfCurves_iff_of_collectionStep hH hab
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b d _ _ ih ih' => exact ih.trans ih'

/-- A reduced collection of curves that turn tightly has no proper powers and no two parallel
components. -/
theorem not_isProperPower_and_pairwise (hC : IsReducedCollection C)
    (ht : ∀ c, HasTightTurning (C c).curve) :
    (∀ c, ¬ (C c).IsProperPower) ∧ Pairwise fun a b => ¬ IsParallel (C a).curve (C b).curve := by
  refine ⟨fun c hc => hC.1 c (isPeriodic_of_hasTightTurning (ht c) hc), fun a b hab hp => ?_⟩
  rcases hp with hp | hp
  · exact (hC.2 hab).1
      (isRegularlyHomotopic_of_hasTightTurning (C a).isImmersed (C b).isImmersed (ht a) (ht b) hp)
  · exact (hC.2 hab).2 (isRegularlyHomotopic_of_hasTightTurning (C a).isImmersed
      (isImmersedCurve_reverse (C b).isImmersed) (ht a) (hasTightTurning_reverse_iff.2 (ht b)) hp)

/-- **Equivalent reduced collections match**: if two reduced collections, one of them of pulled
tight curves, are equivalent as collections, then their components correspond so that partners are
equivalent. -/
theorem exists_equiv_isEquivalent (hC : IsReducedCollection C) (hC' : IsReducedCollection C')
    (ht' : ∀ c, (C' c).IsPulledTight)
    (h : DecoratedCurve.IsEquivalent (Finset.univ.val.map C) (Finset.univ.val.map C')) :
    ∃ e : Fin r ≃ Fin r', ∀ c, DecoratedCurve.IsEquivalent {C c} {C' (e c)} := by
  have hrefl : IsTorusChange (Homeomorph.refl (ℝ × ℝ)) :=
    ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩
  have htt' : ∀ c, HasTightTurning (C' c).curve := fun c => hasTightTurning_of_isPulledTight (ht' c)
  have htt : ∀ c, HasTightTurning (C c).curve := fun c =>
    (forall_hasTightTurning_iff h).2 (by simpa using htt') _
      (Multiset.mem_map_of_mem C (Finset.mem_univ c))
  obtain ⟨hper, hne⟩ := not_isProperPower_and_pairwise hC htt
  obtain ⟨hper', hne'⟩ := not_isProperPower_and_pairwise hC' htt'
  choose k w hw hcw using fun c =>
    exists_isReducedWord (C' c).isImmersed.1 (not_isFreelyHomotopic_const (hper' c))
  have h₂ : IsTypeDOfCurves (wordTypeD w hw fun c => (C' c).monodromy) C'
      (Homeomorph.refl (ℝ × ℝ)) :=
    isTypeDOfCurves_of_wordTypeD hrefl hw hcw (CurveExistence.isHomotopyEquivalent_refl _)
  obtain ⟨σ, hσ⟩ := exists_equiv_of_isTypeDOfCurves hper hne hper' hne'
    ((isTypeDOfCurves_iff_of_isEquivalent hrefl h).2 h₂) h₂
  refine ⟨σ, fun c => Relation.EqvGen.rel _ _ ⟨0, Or.inl ⟨C c, C' (σ c), Or.inl ?_, rfl, rfl⟩⟩⟩
  obtain ⟨Λ, ⟨hh, hv⟩ | ⟨hh, hv⟩⟩ := hσ c
  · exact ⟨Λ, Or.inl ⟨isRegularlyHomotopic_of_hasTightTurning (C c).isImmersed (C' _).isImmersed
      (htt c) (htt' _) hh, hv⟩⟩
  · exact ⟨Λ, Or.inr ⟨isRegularlyHomotopic_of_hasTightTurning (C c).isImmersed
      (isImmersedCurve_reverse (C' _).isImmersed) (htt c)
      (hasTightTurning_reverse_iff.2 (htt' _)) hh, hv⟩⟩

/-- **Pulled tight positions component by component**: a reduced collection that is equivalent, as a
collection, to a reduced one of pulled tight curves is equivalent component by component to one with
the same type D structures. -/
theorem exists_pulledTight_of_isEquivalent (hC : IsReducedCollection C)
    (hC' : IsReducedCollection C') (ht' : ∀ c, (C' c).IsPulledTight)
    (h : DecoratedCurve.IsEquivalent (Finset.univ.val.map C) (Finset.univ.val.map C'))
    (hN : IsTypeDOfCurves N C' H) :
    ∃ D : Fin r → DecoratedCurve, IsReducedCollection D ∧
      (∀ c, (D c).IsPulledTight ∧ DecoratedCurve.IsEquivalent {C c} {D c}) ∧
        IsTypeDOfCurves N D H := by
  obtain ⟨e, he⟩ := exists_equiv_isEquivalent hC hC' ht' h
  refine ⟨fun c => C' (e c), ⟨fun c => hC'.1 _, fun a b hab => hC'.2 (e.injective.ne hab)⟩,
    fun c => ⟨ht' _, he c⟩, isTypeDOfCurves_of_perm ?_ hN⟩
  rw [← Fin.univ_val_map, ← Fin.univ_val_map, ← Finset.univ_map_equiv_to_embedding e,
    Finset.map_val, Multiset.map_map]
  rfl

end FurtherNotions.BorderedCurves
