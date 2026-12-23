/-
The value of a stack of relative 2-handlebodies is the composite of the values.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.HandlebodyValue
import Canon.Lemmas.FurtherNotions.KirbyAssembly.StandardValue
import Canon.Lemmas.FurtherNotions.KirbyFullness.Full
import Canon.Lemmas.FurtherNotions.KirbyStack.StackLayers
import Canon.Lemmas.FurtherNotions.KirbyStack.StackUp
import Canon.Lemmas.FurtherNotions.KirbyValue.Invariance

/-!
# The value of a stack

A stack of two relative 2-handlebodies in standard form is straight at its feet, with legs on both
sides of the feet at the seam.  When these are turned up, the value of the stack is read off: it is
the composite of the values of the two parts.  As every relative 2-handlebody is 2-equivalent to
one in standard form, this holds for all of them.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.hasVal_stack`: the value of a stack.
-/

open CategoryTheory Kirby Kirby.KirbyTangleCat RibbonGraphB Set Skein
open FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement FurtherNotions.KirbyHandles
open FurtherNotions.KirbyIsotopy
open scoped Manifold

noncomputable section

namespace FurtherNotions.RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

variable {s t r n n' : ℕ}

/-- The framed link of a stack is swept by the bands of the two framed links. -/
theorem Handlebody.IsSweptBy.stackBands {W : Handlebody s t} {W' : Handlebody t r}
    {b : Fin n → ℝ × ℝ → W.region.Front} {b' : Fin n' → ℝ × ℝ → W'.region.Front}
    (h : W.IsSweptBy b) (h' : W'.IsSweptBy b') :
    (W.stack W').IsSweptBy (OneHandlebody.stackBands b b') := by
  have key {k : ℕ} {R R' : Region} {e : Space → Space} (he : R.IsEmbedding R' e)
      {g : Fin k → ℝ × ℝ → R.Front} (hg : IsBandFamily (𝓡 3) g) :
      IsBandFamily (𝓡 3) fun i => he.map ∘ g i :=
    hg.comp_of_injOn he.contMDiff_map he.injective_map.injOn
      (fun x _ => he.injective_mfderiv_map x) fun _ _ => BoundarylessManifold.isInteriorPoint
  have e₁ := (bandSet_comp (W.isEmbedding_id W'.toOneHandlebody).map b).trans
    (congrArg _ h.link_eq.symm)
  have e₂ := (bandSet_comp (W.isEmbedding_raise W'.toOneHandlebody).map b').trans
    (congrArg _ h'.link_eq.symm)
  exact ⟨.append (key _ h.isBandFamily) (key _ h'.isBandFamily)
    ((W.disjoint_image_map W').mono e₁.le e₂.le),
    (congrArg₂ (· ∪ ·) e₁ e₂).symm.trans (bandSet_append _ _).symm⟩

/-- Two normal forms are realised by relative 2-handlebodies whose stack has the composite value. -/
theorem exists_hasVal_stack (x : NormalForm (2 * s) (2 * t)) (y : NormalForm (2 * t) (2 * r)) :
    ∃ (W : Handlebody s t) (W' : Handlebody t r) (f : KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩)
      (g : KirbyTangleCat.mk (2 * t) ⟶ ⟨2 * r⟩), x.Realises W ∧ y.Realises W' ∧
        W.HasVal ((linear kirbyRings _).of f) ∧ W'.HasVal ((linear kirbyRings _).of g) ∧
          (W.stack W').HasVal ((linear kirbyRings _).of (f ≫ g)) := by
  obtain ⟨W, n, b, w, hW, hb, hlink, h, hf⟩ := x.exists_realises_hasLegs
  obtain ⟨W', n', b', w', hW', hb', hlink', h', hf'⟩ := y.exists_realises_hasLegs
  obtain ⟨N₁, F₁, h₁, hv₁⟩ := exists_isLayered_hasVal hb hlink h hf
  obtain ⟨N₂, F₂, h₂, hv₂⟩ := exists_isLayered_hasVal hb' hlink' h' hf'
  have hstr := h.isStraight_stack h'
  have hup : ∀ φ ∈ (W.stack W').handles, IsUpright φ := by
    have h1 : (W.stack W').handles =
        W.handles ∪ standardFeet t W.height ∪ raiseFeet W.height W'.handles := rfl
    rw [h1, h.handles_eq, h'.handles_eq]
    rintro φ ((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | ⟨_, ⟨i, -, rfl⟩, rfl⟩)
    · exact isUpright_standardFoot _ _
    · exact isUpright_standardFoot _ _
    · exact (congrArg IsUpright (raise_standardFoot W.height (t + i) (1 / 2))).mpr
        (isUpright_standardFoot _ _)
  obtain ⟨N, ι, hι, hι'⟩ := OneHandlebody.exists_numbering (W.stack W').toOneHandlebody
  obtain ⟨u, hu⟩ := OneHandlebody.exists_plugColours (V := (W.stack W').toOneHandlebody)
    (cutRadius fun _ => 1) (OneHandlebody.stackBands b b') hι hι'
  obtain ⟨D, hD⟩ := hstr.exists_isDrawn hup rfl hu.isColouring
  obtain ⟨f, g, e₁, e₂, e⟩ := exists_contract_stacked h₁ h₂ (h.isStacked h' hu hD hf hf')
  refine ⟨W, W', f, g, hW, hW', e₁ ▸ hv₁, e₂ ▸ hv₂, ?_⟩
  have hsw := Handlebody.IsSweptBy.stackBands ⟨hb, hlink⟩ ⟨hb', hlink'⟩
  obtain ⟨F, hF, hF', hval⟩ := h.exists_isStraightUp_stack h' ⟨N, ι, u, D, hu, hD, rfl⟩
  rw [← e]
  exact ⟨_, _, hsw, ⟨(W.stack W').toOneHandlebody, _, hF'.1.isBandGerm⟩, 1,
    .rel _ _ (.germ hsw.isBandFamily.isBandGerm hF'.1.isBandGerm
      (hF.germIsotopic hsw.isBandFamily.isBandGerm)), ⟨by norm_num, hup, hF'⟩, hval⟩

/-- **The value of a stack** is the composite of the values. -/
theorem Handlebody.hasVal_stack
    (sound : ∀ {s t : ℕ} {W W' : Handlebody s t}, W.TwoEquivalent W' →
      ∀ a, W.HasVal a ↔ W'.HasVal a)
    {W : Handlebody s t} {W' : Handlebody t r}
    {f : KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩} {g : KirbyTangleCat.mk (2 * t) ⟶ ⟨2 * r⟩}
    (hf : W.HasVal ((linear kirbyRings _).of f)) (hg : W'.HasVal ((linear kirbyRings _).of g)) :
    (W.stack W').HasVal ((linear kirbyRings _).of (f ≫ g)) := by
  obtain ⟨x, W₁, -, hx, h₁⟩ := W.exists_realises_twoEquivalent
  obtain ⟨y, W₂, -, hy, h₂⟩ := W'.exists_realises_twoEquivalent
  obtain ⟨W₃, W₄, f', g', hx', hy', hf', hg', h⟩ := exists_hasVal_stack x y
  have e₁ := h₁.trans _ _ _ (hx.twoEquivalent hx')
  have e₂ := h₂.trans _ _ _ (hy.twoEquivalent hy')
  have hf₂ := (existsUnique_hasVal _).unique ((sound e₁ _).1 hf) hf'
  have hg₂ := (existsUnique_hasVal _).unique ((sound e₂ _).1 hg) hg'
  rw [linear_of_injective hf₂, linear_of_injective hg₂]
  exact (sound (.stack e₁ e₂) _).2 h

end FurtherNotions.RelativeHandlebody

end
