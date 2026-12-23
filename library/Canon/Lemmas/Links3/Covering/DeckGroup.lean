/-
The group of deck transformations of a connected regular covering.
-/
import Canon.Lemmas.Covering.FibreIndex
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Topology.CirclePower
import Canon.Lemmas.Topology.CirclePower.Core
import Canon.Topology.Covering.Classification
import Canon.Topology.Covering.Deck
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Topology.Covering.Quotient

/-!
# The deck group of a connected regular covering

A connected regular covering is the quotient of its total space by the group of deck
transformations. Conversely, if a map with connected total space is a quotient covering map for the
action of a group, this group is the group of deck transformations.

## Main results

* `Published3.isQuotientCoveringMap_deck`: a regular covering is the quotient by its deck group.
* `Published3.deckMulEquiv`: the group of a quotient covering map is its deck group.
* `Published3.natCard_fibre_eq`: a fibre has as many points as the deck group has elements.
* `Published3.commutator_le_range`: for a commutative deck group the commutators of loops of the
  base lift to loops.
-/

noncomputable section

namespace Published3

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- A connected regular covering is the quotient of its total space by the deck transformations. -/
theorem isQuotientCoveringMap_deck [PreconnectedSpace E] (hp : IsNormalCovering p)
    (hs : Function.Surjective p) : IsQuotientCoveringMap p (deckTransformations p) := by
  refine (isQuotientCoveringMap_iff_isCoveringMap_and p _).2 ⟨hp.isCoveringMap, hs,
    ⟨fun g => g.1.continuous⟩, ⟨fun g g' e he => ?_⟩, fun {e₁ e₂} => ⟨fun he => ?_, ?_⟩⟩
  · exact Subtype.ext (Homeomorph.ext (congrFun (hp.isCoveringMap.eq_of_comp_eq g.1.continuous
      g'.1.continuous (g.2.trans g'.2.symm) e he)))
  · obtain ⟨f, hf, h⟩ := hp.exists_deck e₂ e₁ he.symm
    exact ⟨⟨f, hf⟩, h⟩
  · rintro ⟨g, rfl⟩
    exact congrFun g.2 e₂

section Action

variable {G : Type*} [Group G] [MulAction G E]

/-- The group of a quotient covering map with connected total space is its group of deck
transformations. -/
def deckMulEquiv [ConnectedSpace E] (hp : IsQuotientCoveringMap p G) :
    G ≃* deckTransformations p :=
  haveI := hp.toContinuousConstSMul
  MulEquiv.ofBijective
    ({ toFun := fun g => ⟨Homeomorph.smul g, funext fun _ => hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩⟩
       map_one' := Subtype.ext (Homeomorph.ext fun e => one_smul G e)
       map_mul' := fun g h => Subtype.ext (Homeomorph.ext fun e => mul_smul g h e) } :
      G →* deckTransformations p)
    ⟨fun g h hgh => by
      obtain ⟨e⟩ := (inferInstance : Nonempty E)
      have := hp.isCancelSMul
      exact IsCancelSMul.right_cancel g h e (DFunLike.congr_fun (congrArg Subtype.val hgh) e),
    fun f => by
      obtain ⟨e⟩ := (inferInstance : Nonempty E)
      obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (congrFun f.2 e)
      exact ⟨g, Subtype.ext (Homeomorph.ext (congrFun (hp.isCoveringMap.eq_of_comp_eq
        (continuous_const_smul g) f.1.continuous (funext fun a =>
          (hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩).trans (congrFun f.2 a).symm) e hg)))⟩⟩

/-- A quotient covering map is a regular covering. -/
theorem isNormalCovering_of_isQuotientCoveringMap (hp : IsQuotientCoveringMap p G) :
    IsNormalCovering p := by
  have := hp.toContinuousConstSMul
  refine ⟨hp.isCoveringMap, fun e e' h => ?_⟩
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h.symm
  exact ⟨Homeomorph.smul g, funext fun _ => hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩, hg⟩

end Action

/-- A fibre of a connected regular covering has as many points as the group of deck transformations
has elements. -/
theorem natCard_fibre_eq [PreconnectedSpace E] (hp : IsNormalCovering p)
    (hs : Function.Surjective p) (x : X) :
    Nat.card (p ⁻¹' {x}) = Nat.card (deckTransformations p) := by
  obtain ⟨e, rfl⟩ := hs x
  refine (Nat.card_congr (Equiv.ofBijective
    (fun f : deckTransformations p => (⟨f.1 e, congrFun f.2 e⟩ : p ⁻¹' {p e})) ⟨?_, ?_⟩)).symm
  · exact fun f g h => Subtype.ext (Homeomorph.ext (congrFun (hp.isCoveringMap.eq_of_comp_eq
      f.1.continuous g.1.continuous (f.2.trans g.2.symm) e (congrArg Subtype.val h))))
  · rintro ⟨e', he'⟩
    obtain ⟨f, hf, h⟩ := hp.exists_deck e e' he'.symm
    exact ⟨⟨f, hf⟩, Subtype.ext h⟩

/-- If the deck transformations of a connected regular covering commute, the commutators of the
loops of the base lift to loops. -/
theorem commutator_le_range [PreconnectedSpace E] (hp : IsNormalCovering p)
    (hs : Function.Surjective p) (hc : ∀ f g : deckTransformations p, f * g = g * f) {x : X}
    (e : p ⁻¹' {x}) :
    commutator (FundamentalGroup X x) ≤
      (FundamentalGroup.mapOfEq ⟨p, hp.isCoveringMap.continuous⟩ e.2).range := by
  have hq := isQuotientCoveringMap_deck hp hs
  refine le_of_le_of_eq ?_
    ((hq.ker_fundamentalGroupToMulOpposite e).trans (hq.ker_monodromyPerm e))
  rw [commutator_def, Subgroup.commutator_le]
  intro γ _ δ _
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact MulOpposite.unop_injective (hc _ _)

section Torus

/-- The covering `(z, w) ↦ (z², w²)` of the torus. -/
def torusSquare (z : Circle × Circle) : Circle × Circle := (z.1 ^ 2, z.2 ^ 2)

/-- The rotation of the torus by `(a, b)`, as a deck transformation of `(z, w) ↦ (z², w²)`. -/
def squareDeck (a b : Circle) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) : deckTransformations torusSquare :=
  ⟨(Homeomorph.mulLeft a).prodCongr (Homeomorph.mulLeft b), funext fun z => by
    simp [torusSquare, mul_pow, ha, hb]⟩

/-- Different rotations are different. -/
theorem squareDeck_ne {a b a' b' : Circle} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (ha' : a' ^ 2 = 1)
    (hb' : b' ^ 2 = 1) (h : (a, b) ≠ (a', b')) : squareDeck a b ha hb ≠ squareDeck a' b' ha' hb' :=
  fun he => h (by simpa [squareDeck] using congrArg (fun f => f.1 (1, 1)) he)

/-- The square of a rotation by square roots of `1` is the identity. -/
theorem squareDeck_sq {a b : Circle} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    squareDeck a b ha hb ^ 2 = 1 := by
  rw [sq]
  refine Subtype.ext (Homeomorph.ext fun z => Prod.ext ?_ ?_)
  · change a * (a * z.1) = z.1
    rw [← mul_assoc, ← sq, ha, one_mul]
  · change b * (b * z.2) = z.2
    rw [← mul_assoc, ← sq, hb, one_mul]

/-- The covering `(z, w) ↦ (z², w²)` is regular. -/
theorem isNormalCovering_torusSquare : IsNormalCovering torusSquare := by
  have h := Circle.isCoveringMap_zpow_natCast two_pos
  refine ⟨h.prodMap h, fun z w hzw => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hzw
  have key : ∀ {a b : Circle}, a ^ 2 = b ^ 2 → (b * a⁻¹) ^ 2 = 1 := fun hab => by
    rw [mul_pow, inv_pow, mul_inv_eq_one]
    exact hab.symm
  exact ⟨_, (squareDeck (w.1 * z.1⁻¹) (w.2 * z.2⁻¹) (key h1) (key h2)).2,
    Prod.ext (inv_mul_cancel_right _ _) (inv_mul_cancel_right _ _)⟩

/-- The covering `(z, w) ↦ (z², w²)` is onto. -/
theorem surjective_torusSquare : Function.Surjective torusSquare := by
  have h := (Circle.isQuotientCoveringMap_npow 2).surjective
  exact h.prodMap h

/-- The covering `(z, w) ↦ (z², w²)` has four deck transformations. -/
theorem natCard_deck_torusSquare : Nat.card (deckTransformations torusSquare) = 4 := by
  have h := Circle.card_zpow_preimage two_pos 1
  rw [← natCard_fibre_eq isNormalCovering_torusSquare surjective_torusSquare (1, 1)]
  refine (Nat.card_congr ((Equiv.subtypeEquivRight fun _ => Prod.ext_iff).trans
    (Equiv.subtypeProdEquivProd (p := fun a : Circle => a ^ 2 = 1)
      (q := fun b : Circle => b ^ 2 = 1)))).trans ?_
  exact (Nat.card_prod _ _).trans (congrArg₂ (· * ·) h h)

/-- The deck transformations of `(z, w) ↦ (z², w²)` do not form a cyclic group: more than one of
them has order two. -/
theorem not_isCyclic_deck_torusSquare : ¬IsCyclic (deckTransformations torusSquare) := fun h => by
  have hfin : Finite (deckTransformations torusSquare) :=
    Nat.finite_of_card_ne_zero (natCard_deck_torusSquare.symm ▸ four_ne_zero)
  classical
  have := Fintype.ofFinite (deckTransformations torusSquare)
  have h1 : (1 : Circle) ^ 2 = 1 := one_pow 2
  have h2 : (-1 : Circle) ^ 2 = 1 := neg_one_sq
  have hne : (-1 : Circle) ≠ 1 := fun h => by
    have h' : (-1 : ℂ) = 1 := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at h'
  refine (IsCyclic.card_pow_eq_one_le two_pos).not_gt (Finset.two_lt_card.2
    ⟨squareDeck 1 1 h1 h1, ?_, squareDeck (-1) 1 h2 h1, ?_, squareDeck 1 (-1) h1 h2, ?_,
      squareDeck_ne _ _ _ _ ?_, squareDeck_ne _ _ _ _ ?_, squareDeck_ne _ _ _ _ ?_⟩)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, squareDeck_sq h1 h1⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, squareDeck_sq h2 h1⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, squareDeck_sq h1 h2⟩
  · exact fun h => hne (congrArg Prod.fst h).symm
  · exact fun h => hne (congrArg Prod.snd h).symm
  · exact fun h => hne (congrArg Prod.fst h)

end Torus

end Published3
