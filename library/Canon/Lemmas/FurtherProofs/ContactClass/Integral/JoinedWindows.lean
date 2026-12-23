/-
Vertices with families of sets of generators that moves over the integers carry to each other.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.CrossingCarrying
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.ExactClass
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedMoves
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Vertex
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Composites

/-!
# Families of generators that are joined over the integers

Let a family of sets of generators be given at each of two vertices.  Moves over the integers *join*
these families if from every system of orientations at either end a composite of moves leads to the
other end and restricts to the subcomplexes on the sets of the two families.

## Main definitions

* `FurtherProofs.ContactClass.LeadsWindows T T'`: isomorphisms from every system at the first end.
* `FurtherProofs.ContactClass.JoinsWindows T T'`: isomorphisms both ways.

## Main results

* `FurtherProofs.ContactClass.JoinsWindows.refl`,
  `FurtherProofs.ContactClass.JoinsWindows.symm`,
  `FurtherProofs.ContactClass.JoinsWindows.trans`: an equivalence relation.
* `FurtherProofs.ContactClass.LeadsWindows.exists_of_eq`: the classes of generators that span.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer StatementNotions
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {ι : Type*} [Preorder ι]
  {n n' n'' : FloerVertex X Flavour.hat s} {T : ι → Set (n.diagram.spinGenerators s)}
  {T' : ι → Set (n'.diagram.spinGenerators s)} {T'' : ι → Set (n''.diagram.spinGenerators s)}

/-- From every system of orientations at `n` a composite of moves leads to the group at `n'` and
restricts to the subcomplexes on the families `T` and `T'`. -/
def LeadsWindows (T : ι → Set (n.diagram.spinGenerators s))
    (T' : ι → Set (n'.diagram.spinGenerators s)) : Prop :=
  ∀ o : n.diagram.Orientations, ∃ (o' : n'.diagram.Orientations)
    (e : n.diagram.integralHomology o n.path Flavour.hat (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
      n'.diagram.integralHomology o' n'.path Flavour.hat (n'.diagram.spinGenerators s)),
    SignedFloerLimit.IsMoveComposite n n' o o' e ∧ RestrictsTo T T' e

/-- Moves over the integers *join* the families `T` and `T'` of sets of generators. -/
def JoinsWindows (T : ι → Set (n.diagram.spinGenerators s))
    (T' : ι → Set (n'.diagram.spinGenerators s)) : Prop :=
  LeadsWindows T T' ∧ LeadsWindows T' T

theorem LeadsWindows.refl (hT : Monotone T) : LeadsWindows T T :=
  fun o => ⟨o, .refl _ _, .refl, .refl hT⟩

theorem LeadsWindows.trans (h : LeadsWindows T T') (h' : LeadsWindows T' T'') :
    LeadsWindows T T'' := fun o => by
  obtain ⟨o', e, he, hT⟩ := h o
  obtain ⟨o'', e', he', hT'⟩ := h' o'
  exact ⟨o'', e.trans e', he.trans he', hT.trans hT'⟩

theorem JoinsWindows.refl (hT : Monotone T) : JoinsWindows T T :=
  ⟨.refl hT, .refl hT⟩

theorem JoinsWindows.symm (h : JoinsWindows T T') : JoinsWindows T' T :=
  And.symm h

theorem JoinsWindows.trans (h : JoinsWindows T T') (h' : JoinsWindows T' T'') :
    JoinsWindows T T'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

/-- Families that are joined have joined parts. -/
theorem JoinsWindows.comp_monotone (h : JoinsWindows T T') {ι' : Type*} [Preorder ι'] {r : ι' → ι}
    (hr : Monotone r) : JoinsWindows (T ∘ r) (T' ∘ r) :=
  ⟨fun o => let ⟨o', e, he, hT⟩ := h.1 o; ⟨o', e, he, hT.comp hr⟩,
    fun o => let ⟨o', e, he, hT⟩ := h.2 o; ⟨o', e, he, hT.comp hr⟩⟩

/-- The change of all signs is a step, so an element and its negative are the same up to sign. -/
theorem signedFloerLimit_of_neg (o : n.diagram.Orientations)
    (h : n.diagram.integralHomology o n.path Flavour.hat (n.diagram.spinGenerators s)) :
    SignedFloerLimit.of n o (-h) = SignedFloerLimit.of n o h := by
  have := AnalyticBridge.finite_generator n.diagram
  have := Fintype.ofFinite (n.diagram.spinGenerators s)
  have h1 : levelMap (signedPointCoefficient (fun x y : n.diagram.spinGenerators s => x.1.1 = y.1.1)
      fun _ _ => -1) Flavour.hat.levels = -LinearMap.id := by
    refine Finsupp.lhom_ext fun p r => ?_
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    refine congrArg (r • ·) ?_
    rw [levelMap_signedPointCoefficient_single, Finset.sum_eq_single p.1]
    · simp [signedPointCoefficient]
    · intro y _ hy
      have h2 : ¬ p.1.1.1 = y.1.1 := fun h => hy (Subtype.ext (Subtype.ext h.symm))
      simp [signedPointCoefficient, h2]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : InducesOnHomology (cG := orientedCount o n.path) (cG' := orientedCount o n.path)
      (levelMap (signedPointCoefficient (fun x y : n.diagram.spinGenerators s => x.1.1 = y.1.1)
        fun _ _ => -1) Flavour.hat.levels) (-LinearMap.id) := by
    rw [h1]
    refine ⟨by simp, by simp, fun v hv => ⟨?_, ?_⟩⟩
    · exact map_neg (Module.AEval'.of (lowerLevel ℤ _ Flavour.hat.levels)) v ▸ neg_mem hv
    · exact ((congrArg Submodule.Quotient.mk (Subtype.ext (map_neg _ v))).trans
        (Submodule.Quotient.mk_neg _)).symm
  exact SignedFloerLimit.of_apply (F := .neg ℤ[X])
    (.signs (fun _ => -1) (fun x _ y _ φ J r b _ _ _ => by simp) _ h2)

/-- **The classes of generators that span.**  Let the families `T`, `T'` be led to each other, and
let `x` and `x'` span the homology of the subcomplexes on one member, for all orientations.  Every
class of `x` is then the same element up to sign as a class of `x'`. -/
theorem LeadsWindows.exists_of_eq (h : LeadsWindows T T') {i : ι} {x : n.diagram.spinGenerators s}
    {x' : n'.diagram.spinGenerators s}
    (hx : ∀ o : n.diagram.Orientations, Spans (orientedCount o n.path) (T i) (hatChain x))
    (hx' : ∀ o : n'.diagram.Orientations, Spans (orientedCount o n'.path) (T' i) (hatChain x'))
    (o : n.diagram.Orientations)
    {a : n.diagram.integralHomology o n.path Flavour.hat (n.diagram.spinGenerators s)}
    (ha : IsGeneratorClass x a) :
    ∃ o' a', IsGeneratorClass x' a' ∧ SignedFloerLimit.of n o a = SignedFloerLimit.of n' o' a' := by
  obtain ⟨o', e, he, hT⟩ := h o
  obtain ⟨a', ha'⟩ := exists_hasClass (hx' o').mem.2
  refine ⟨o', a', ha', (he.of_eq a).symm.trans ?_⟩
  rcases hT.eq_or_eq_neg (hx o) (hx' o') ha ha' with h1 | h1
  · exact congrArg (SignedFloerLimit.of n' o') h1
  · exact (congrArg (SignedFloerLimit.of n' o') h1).trans (signedFloerLimit_of_neg o' a')

/-- A member on which the homology has rank one leads to one that is not empty. -/
theorem LeadsWindows.nonempty (h : LeadsWindows T T') {i : ι} {x : n.diagram.spinGenerators s}
    (o : n.diagram.Orientations) (hx : Spans (orientedCount o n.path) (T i) (hatChain x)) :
    (T' i).Nonempty := by
  obtain ⟨o', e, he, hT⟩ := h o
  obtain ⟨w, hw, hwi, -⟩ := hT.exists_spans le_rfl hx hx.mem
  refine Set.nonempty_iff_ne_empty.2 fun h0 => ?_
  have h1 : w = 0 := by
    have h2 := hw.1
    rw [h0] at h2
    ext p
    by_contra h3
    exact h2 (Finsupp.mem_support_iff.2 h3)
  exact one_ne_zero (hwi.eq_zero 1 (by simp [h1]))

end FurtherProofs.ContactClass

end
