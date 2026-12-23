/-
The fourth k-invariant over a non-degenerate braided fusion category.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorCochain
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorFrame
import Canon.TensorCat.Picard.FourthKInvariant

/-!
# The k-invariant `k₄` exists, is one class and pulls back to the fourth obstructions

* `FurtherTheory.FourthInvariant.AutSectors.isFourthKInvariant`,
  `FurtherTheory.FourthInvariant.AutSectors.isFourthKInvariant_iff`: the class of the phases by
  which the pentagons of flux sectors fail, and only this class, is the k-invariant.
* `FurtherTheory.FourthInvariant.exists_isFourthKInvariant`,
  `FurtherTheory.FourthInvariant.IsFourthKInvariant.unique`: over a non-degenerate braided fusion
  category there is exactly one k-invariant.
* `FurtherTheory.FourthInvariant.IsFourthKInvariant.isFourthObstruction`: its pullback along a
  monoidal functor from a group is that functor's fourth obstruction.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open TensorCat CategoryTheory MonoidalCategory

universe w t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {G : Type (max w t)} [Group G]
  {κ κ' : classifyingCohomology (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4}

/-- **The class of the pentagon phases is the k-invariant.** -/
theorem AutSectors.isFourthKInvariant {S : AutSectors C} {t : S.Identifications} {a : t.Associators}
    {c : (coboundary (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4).ker}
    (hc : ∀ x, IsPhase a x (Additive.toMul (c.1 x))) :
    IsFourthKInvariant C (classifyingCohomology.mk c) := by
  obtain ⟨u, hu, hu'⟩ := AutSectors.exists_cochain S.isNondegenerate.2 a hc
  exact ⟨S.isNondegenerate.2, c, u, rfl, hu, hu'⟩

/-- **The k-invariant exists.** -/
theorem exists_isFourthKInvariant (hC : HasTrivialMugerCenter C.carrier) :
    ∃ κ, IsFourthKInvariant C κ := by
  obtain ⟨S, ⟨t⟩⟩ := AutSectors.exists_identifications hC
  obtain ⟨a⟩ := t.nonempty_associators
  obtain ⟨c, hc⟩ := AutSectors.exists_cocycle a
  exact ⟨_, AutSectors.isFourthKInvariant hc⟩

/-- **The k-invariant is one class.** -/
theorem IsFourthKInvariant.unique (h : IsFourthKInvariant C κ) (h' : IsFourthKInvariant C κ') :
    κ = κ' := by
  obtain ⟨⟨hC, c, u, rfl, hu, hu'⟩, ⟨_, c', v, rfl, hv, hv'⟩⟩ := And.intro h h'
  exact mk_eq_mk_of_cochain
    (fun x z => by rw [hu', hv', add_sub_cancel_left, add_sub_cancel_left]) hu hv

/-- **The k-invariant is the obstruction to a section.** Flux sectors with identifications of their
products and with associativity isomorphisms are a section of `BPic(C)` over the 3-skeleton of
`BAut^br(C)`. The k-invariant is the class of the phases by which their pentagons fail on the
4-simplices, and no other class is. -/
theorem AutSectors.isFourthKInvariant_iff {S : AutSectors C} {t : S.Identifications}
    {a : t.Associators} {c : (coboundary (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4).ker}
    (hc : ∀ x, IsPhase a x (Additive.toMul (c.1 x))) :
    IsFourthKInvariant C κ ↔ κ = classifyingCohomology.mk c :=
  ⟨fun h => h.unique (isFourthKInvariant hc), fun h => h ▸ isFourthKInvariant hc⟩

/-- **The pullback of the k-invariant is the fourth obstruction.** -/
theorem IsFourthKInvariant.isFourthObstruction (hκ : IsFourthKInvariant C κ)
    (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)) :
    IsFourthObstruction.{w, w, w + 1, t} L (kInvariantPullback.{w, w, w + 1, t} L κ) := by
  have hC : HasTrivialMugerCenter C.carrier := hκ.1
  obtain ⟨S, ⟨t⟩⟩ := AutSectors.exists_identifications hC
  obtain ⟨a⟩ := t.nonempty_associators
  obtain ⟨c, hc⟩ := AutSectors.exists_cocycle a
  obtain rfl := hκ.unique (AutSectors.isFourthKInvariant hc)
  exact AutSectors.isFourthObstruction hc L

/-- **The k-invariant of a non-degenerate braided fusion category.** There is one class, and along
each monoidal functor from a finite group it decides the extensions with that lift. -/
theorem exists_kInvariant_obstructions (hC : HasTrivialMugerCenter C.carrier) :
    ∃ κ, (∀ κ', IsFourthKInvariant C κ' ↔ κ' = κ) ∧
      ∀ {G : Type (max w t)} [Group G] [Finite G]
        (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)),
        (∀ y, IsFourthObstruction.{w, w, w + 1, t} L y ↔
            y = kInvariantPullback.{w, w, w + 1, t} L κ) ∧
          (Nonempty (LiftedExtension L) ↔ kInvariantPullback.{w, w, w + 1, t} L κ = 0) := by
  obtain ⟨κ, hκ⟩ := exists_isFourthKInvariant hC
  refine ⟨κ, fun κ' => ⟨fun h => h.unique hκ, fun h => h ▸ hκ⟩, fun {G} _ _ L => ?_⟩
  obtain ⟨x, hx, hE⟩ := exists_fourthObstruction_liftedExtension_iff.{w, t} L hC
  obtain rfl := (hx _).1 (hκ.isFourthObstruction L)
  exact ⟨hx, hE⟩

end FurtherTheory.FourthInvariant

end
