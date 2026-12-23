import Canon.Lemmas.LanglandsSpectral.HK.Segal.CompositeNodes
import Canon.Lemmas.LanglandsSpectral.HK.Segal.RootCover

/-!
# The cuts of a composite operation form a cover

In a composite of two operations every cut is one of the inner part at the module or is, in exactly
one way, the cut after an initial run of the inner part at a colour that acts in the outer one.

## Main results

* `LanglandsSpectral.isCutCover_composite`
-/

noncomputable section

universe u w

open CategoryTheory InfinityCat AlgebraicGeometry ClassicalLanglands
open LanglandsStatement LanglandsStatement.HeckeActionOperad

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {X Y Z : HeckeActionOperad.{w}} (f : X ⟶ Y) (g : Y ⟶ Z)
  {b : Fin Y.points.index.card} (hb : (g.act b).isSome)

/-- The colours that act before those over one colour of the middle. -/
def actingBefore : Set (Fin X.points.index.card) :=
  {a | a ∉ (toInnerColour f g hb).inputsBelow ∧
    ∃ c ∈ (toInnerColour f g hb).inputsBelow, (moduleOp (f ≫ g)).hom.before a c}

/-- A colour over one colour of the middle is over no other. -/
theorem index_of_mem_run {D : RootSet (ColourOperation.toFactorisation.obj (colourOp f b))}
    {a : Fin X.points.index.card} (ha : a ∈ D.carrier) :
    (X.points.colour a).isHecke = true ∧ f.points.index a = some b :=
  D.subset_heckeInputs ha

/-- The node after an initial run is the one before it with the run. -/
theorem inputs_lift_after {D : RootSet (ColourOperation.toFactorisation.obj (colourOp f b))}
    (hD : D.before.inputs = ∅) :
    ((toInnerColour f g hb).lift D.after).inputs = actingBefore f g hb ∪ D.carrier := by
  ext a
  constructor
  · rintro (⟨-, a', ha' | ha', hpre, -⟩ | ha)
    · exact absurd ha' (Set.eq_empty_iff_forall_notMem.1 hD a')
    · exact Or.inr ((Option.some_injective _ hpre) ▸ ha')
    · exact Or.inl ha
  · rintro (ha | ha)
    · exact Or.inr ha
    · exact Or.inl ⟨(index_of_mem_run f ha).1, a, Or.inr ha, rfl, (index_of_mem_run f ha).2⟩

/-- The node before an initial run. -/
theorem inputs_lift_before {D : RootSet (ColourOperation.toFactorisation.obj (colourOp f b))}
    (hD : D.before.inputs = ∅) :
    ((toInnerColour f g hb).lift D.before).inputs = actingBefore f g hb := by
  ext a
  exact ⟨fun h => h.elim (fun ⟨_, a', ha', _⟩ => absurd ha'
    (Set.eq_empty_iff_forall_notMem.1 hD a')) id, Or.inr⟩

/-- A run is disjoint from what acts before its colour. -/
theorem notMem_actingBefore {D : RootSet (ColourOperation.toFactorisation.obj (colourOp f b))}
    {a : Fin X.points.index.card} (ha : a ∈ D.carrier) : a ∉ actingBefore f g hb :=
  fun h => h.1 ⟨(index_of_mem_run f ha).1, a, rfl, (index_of_mem_run f ha).2⟩

/-- What acts after a colour over one of the middle lies over a later one. -/
theorem before_of_actingBefore {b' : Fin Y.points.index.card} (hb' : (g.act b').isSome)
    {a : Fin X.points.index.card} (ha : f.points.index a = some b) (hne : b ≠ b')
    (h : a ∈ actingBefore f g hb') : g.before b b' := by
  obtain ⟨-, c, ⟨-, c', hc, hcb⟩, hac⟩ := h
  obtain rfl : c = c' := Option.some_injective _ hc
  change compBefore f g a c at hac
  obtain ⟨-, -, ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨x, y, hax, hcy, hxy⟩⟩ := hac
  · exact absurd hs (not_isSome_act f ha)
  · exact absurd hs (not_isSome_act f ha)
  obtain rfl : b = x := Option.some_injective _ (ha.symm.trans hax)
  obtain rfl : b' = y := Option.some_injective _ (hcb.symm.trans hcy)
  exact hxy.resolve_right fun e => hne e.1

/-- The cuts of the inner part at the module keep their colours. -/
theorem inputs_lift_toInner (d : GlobalNode (moduleOp f)) :
    (d.lift (toInner f g)).inputs = d.inputs := by
  ext a
  constructor
  · rintro ⟨-, h | ⟨a', ha', h⟩⟩
    · exact nomatch h
    · exact (Option.some_injective _ ha') ▸ h
  · exact fun ha => ⟨⟨(isSome_compAct f g a).2 (Or.inl (d.inputs_subset ha).1),
      (d.inputs_subset ha).2⟩, Or.inr ⟨a, rfl, ha⟩⟩

/-- The cuts of the inner part at the module are distinct. -/
theorem toInner_lift_injective : Function.Injective (GlobalCut.lift (toInner f g)) := fun d d' h =>
  Subtype.ext (GlobalNode.ext ((inputs_lift_toInner f g d.1).symm.trans
    ((congrArg (fun c : GlobalCut _ => c.1.inputs) h).trans (inputs_lift_toInner f g d'.1)))
    (d.2.trans d'.2.symm))

/-- A cut of the inner part at the module has no colour over the middle. -/
theorem lift_after_ne_lift_toInner
    {D : RootSet (ColourOperation.toFactorisation.obj (colourOp f b))}
    (hD : D.before.inputs = ∅) (d : GlobalNode (moduleOp f)) :
    (toInnerColour f g hb).lift D.after ≠ d.lift (toInner f g) := fun h => by
  obtain ⟨a, ha⟩ := D.nonempty
  have : a ∈ d.inputs := by
    rw [← inputs_lift_toInner f g d, ← h, inputs_lift_after f g hb hD]
    exact Or.inr ha
  exact not_isSome_act f (index_of_mem_run f ha).2 (d.inputs_subset this).1

/-- A cut is the cut after one initial run only. -/
theorem stage_eq_of_lift_eq {b' : Fin Y.points.index.card} (hb' : (g.act b').isSome)
    {D : RootSet (ColourOperation.toFactorisation.obj (colourOp f b))}
    {D' : RootSet (ColourOperation.toFactorisation.obj (colourOp f b'))}
    (hD : D.before.inputs = ∅) (hD' : D'.before.inputs = ∅)
    (h : (toInnerColour f g hb).lift D.after = (toInnerColour f g hb').lift D'.after) :
    ∃ e : b = b', e ▸ D = D' := by
  have hs : actingBefore f g hb ∪ D.carrier = actingBefore f g hb' ∪ D'.carrier :=
    (inputs_lift_after f g hb hD).symm.trans
      ((congrArg GlobalNode.inputs h).trans (inputs_lift_after f g hb' hD'))
  by_cases e : b = b'
  · subst e
    refine ⟨rfl, RootSet.ext (Set.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩)⟩
    · exact ((Set.ext_iff.1 hs a).1 (Or.inr ha)).resolve_left (notMem_actingBefore f g hb ha)
    · exact ((Set.ext_iff.1 hs a).2 (Or.inr ha)).resolve_left (notMem_actingBefore f g hb ha)
  obtain ⟨a, ha⟩ := D.nonempty
  obtain ⟨a', ha'⟩ := D'.nonempty
  have h₁ : a ∈ actingBefore f g hb' := ((Set.ext_iff.1 hs a).1 (Or.inr ha)).resolve_right
    fun h => e (Option.some_injective _
      ((index_of_mem_run f ha).2.symm.trans (index_of_mem_run f h).2))
  have h₂ : a' ∈ actingBefore f g hb := ((Set.ext_iff.1 hs a').2 (Or.inr ha')).resolve_right
    fun h => e (Option.some_injective _
      ((index_of_mem_run f h).2.symm.trans (index_of_mem_run f ha').2))
  exact absurd (g.before_trans _ _ _ (before_of_actingBefore f g hb' (index_of_mem_run f ha).2 e h₁)
    (before_of_actingBefore f g hb (index_of_mem_run f ha').2 (Ne.symm e) h₂)) (g.before_irrefl b)

/-- Every cut of the composite is one of the inner part at the module or after an initial run. -/
theorem cut_runs (c : GlobalNode (moduleOp (f ≫ g))) (hc : c.punctured = ∅) :
    (∃ d : GlobalNode (moduleOp f), d.punctured = ∅ ∧ d.lift (toInner f g) = c) ∨
      ∃ (b : Fin Y.points.index.card) (hb : (g.act b).isSome)
        (D : RootSet (ColourOperation.toFactorisation.obj (colourOp f b))),
        D.before.inputs = ∅ ∧ (toInnerColour f g hb).lift D.after = c := by
  refine (cut_cases f g c hc).imp id ?_
  rintro ⟨b, hb, m, -, -, hmp, hm, rfl⟩
  have hU : ∀ {a a'}, Relation.TransGen
      (FactorisationOperation.Precedes (ColourOperation.toFactorisation.obj (colourOp f b))) a a' →
        a' ∈ m.inputs → a ∈ m.inputs := by
    intro a a' h
    induction h with
    | single h => exact m.mem_of_precedes _ _ h
    | tail _ h ih => exact fun hc => ih (m.mem_of_precedes _ _ h hc)
  let D : RootSet (ColourOperation.toFactorisation.obj (colourOp f b)) :=
    ⟨m.inputs, m.inputs_subset, hm, fun _ hy _ hcy => hU hcy hy⟩
  have hD : D.before.inputs = ∅ :=
    Set.eq_empty_of_forall_notMem fun a ⟨ha, y, hy, h⟩ => ha (hU h hy)
  refine ⟨b, hb, D, hD, GlobalNode.ext ?_ ?_⟩
  · change CrossMap.inputsOver _ (D.before.inputs ∪ m.inputs) ∪ _ = _
    rw [hD, Set.empty_union]
    rfl
  · change _ '' (∅ : Set _) = _ '' m.punctured
    rw [hmp]

section Chains

variable {k : Type u} [CommRing k] {C : Over (Spec (CommRingCat.of k))} [IsProper C.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A run of a chain on discs as one of its operation. -/
def runOf (B₁ : ColourChain.{u, w} C G) (D : RootSet B₁.chain.operation) :
    RootSet (ColourOperation.toFactorisation.obj B₁.operation) :=
  B₁.operation_eq ▸ D

/-- The nodes at the ends of a run of a chain on discs. -/
theorem node_runOf (B₁ : ColourChain.{u, w} C G) (D : RootSet B₁.chain.operation) :
    B₁.node D.before = (runOf B₁ D).before ∧ B₁.node D.after = (runOf B₁ D).after ∧
      ((runOf B₁ D).before.inputs = ∅ ↔ D.before.inputs = ∅) := by
  obtain ⟨τ, c, e⟩ := B₁
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
  dsimp only at e
  subst e
  exact ⟨rfl, rfl, Iff.rfl⟩

/-- Every run of the operation is one of the chain. -/
theorem bijective_runOf (B₁ : ColourChain.{u, w} C G) : Function.Bijective (runOf B₁) := by
  obtain ⟨τ, c, e⟩ := B₁
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
  dsimp only at e
  subst e
  exact Function.bijective_id

end Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : Over (Spec (CommRingCat.of k))} [IsProper C.hom]
  {L : StackLine (bunStack C (hopfGroup k H))} {χ : RatioFamily.{u, w} L}

/-- **The parts of a chain over a composite cover its cuts.** -/
theorem isCutCover_composite {B Q : RootedGlobalChain.{u, w} L}
    {B₀ : {b // (g.act b).isSome ∧ (Y.points.colour b).isHecke = true} →
      RootedColourChain.{u, w} k H C} {v' : B ⟶ Q}
    {vc' : ∀ b, RootedCrossChain χ B (B₀ b)} (hB : B.chain.operation = moduleOp (f ≫ g))
    (hQ : Q.chain.operation = moduleOp f) (hB₀ : ∀ b, (B₀ b).operation = colourOp f b.1)
    (hv : v'.chain.operation = eqToHom hB ≫ toInner f g ≫ eqToHom hQ.symm)
    (hvc : ∀ b, (vc' b).chain.operation =
      ((toInnerColour f g b.2.1).precomp (eqToHom hB)).postcomp (eqToHom (hB₀ b).symm)) :
    IsCutCover v'.chain fun b => (vc' b).chain := by
  have key : ∀ {ρ σ : ModuleOperation.{w}} {τ :
    {b // (g.act b).isSome ∧ (Y.points.colour b).isHecke = true} → ColourOperation.{w}}
      (hρ : ρ = moduleOp (f ≫ g)) (hσ : σ = moduleOp f) (hτ : ∀ b, τ b = colourOp f b.1)
      (V : ρ ⟶ σ) (F : ∀ b, CrossMap ρ (τ b)),
      V = eqToHom hρ ≫ toInner f g ≫ eqToHom hσ.symm →
      (∀ b, F b = ((toInnerColour f g b.2.1).precomp (eqToHom hρ)).postcomp
        (eqToHom (hτ b).symm)) →
      (∀ c : GlobalNode ρ, c.punctured = ∅ → (∃ d : GlobalNode σ, d.punctured = ∅ ∧ d.lift V = c) ∨
        ∃ (b : _) (D : RootSet (ColourOperation.toFactorisation.obj (τ b))),
          D.before.inputs = ∅ ∧ (F b).lift D.after = c) ∧
      (∀ b (D : RootSet (ColourOperation.toFactorisation.obj (τ b))), D.before.inputs = ∅ →
        ((F b).lift D.before).inputs ⊂ ((F b).lift D.after).inputs) ∧
      Function.Injective (GlobalCut.lift V) ∧
      (∀ b (D : RootSet (ColourOperation.toFactorisation.obj (τ b))), D.before.inputs = ∅ →
        ∀ d : GlobalNode σ, (F b).lift D.after ≠ d.lift V) ∧
      ∀ b (D : RootSet (ColourOperation.toFactorisation.obj (τ b))) b'
        (D' : RootSet (ColourOperation.toFactorisation.obj (τ b'))), D.before.inputs = ∅ →
        D'.before.inputs = ∅ → (F b).lift D.after = (F b').lift D'.after →
          ∃ e : b = b', e ▸ D = D' := by
    intro ρ σ τ hρ hσ hτ V F hV hF
    obtain rfl : τ = fun b => colourOp f b.1 := funext hτ
    subst hρ hσ
    obtain rfl : V = toInner f g := by simpa using hV
    obtain rfl : F = fun b => toInnerColour f g b.2.1 := funext fun b => (hF b).trans
      ((congrArg (fun z => CrossMap.postcomp z (𝟙 (colourOp f b.1)))
        (Category.id_comp (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}) _)).trans
        (Category.comp_id (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}) _))
    refine ⟨fun c hc => ?_, fun b D hD => ?_, toInner_lift_injective f g,
      fun b D hD d => lift_after_ne_lift_toInner f g b.2.1 hD d, fun b D b' D' hD hD' h => ?_⟩
    · refine (cut_runs f g c hc).imp id ?_
      rintro ⟨b, hb, D, hD, e⟩
      exact ⟨⟨b, hb, D.isHecke⟩, D, hD, e⟩
    · rw [inputs_lift_after f g b.2.1 hD, inputs_lift_before f g b.2.1 hD]
      refine Set.ssubset_iff_of_subset Set.subset_union_left |>.2 ?_
      obtain ⟨a, ha⟩ := D.nonempty
      exact ⟨a, Or.inr ha, notMem_actingBefore f g b.2.1 ha⟩
    · obtain ⟨b, hb, hk⟩ := b
      obtain ⟨b', hb', hk'⟩ := b'
      obtain ⟨rfl, rfl⟩ := stage_eq_of_lift_eq f g hb hb' hD hD' h
      exact ⟨rfl, rfl⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := key hB hQ hB₀ _ _ hv hvc
  let r := fun b => runOf (B₀ b).colourChain
  have hn := fun b D => node_runOf (B₀ b).colourChain D
  refine ⟨fun c => ?_, fun {b D} hD => ?_, h₃, fun {b D} hD d h => ?_,
    fun {b D b' D'} hD hD' h => ?_⟩
  · rcases h₁ c.1 c.2 with ⟨d, hd, e⟩ | ⟨b, D₁, hD₁, e⟩
    · exact Or.inl ⟨⟨d, hd⟩, Subtype.ext e.symm⟩
    · obtain ⟨D, rfl⟩ := (bijective_runOf (B₀ b).colourChain).2 D₁
      exact Or.inr ⟨b, D, (hn b D).2.2.1 hD₁, Subtype.ext
        ((congrArg (vc' b).chain.operation.lift (hn b D).2.1).trans e)⟩
  · change ((vc' b).chain.operation.lift ((B₀ b).colourChain.node D.before)).inputs ⊂
      ((vc' b).chain.operation.lift ((B₀ b).colourChain.node D.after)).inputs
    rw [(hn b D).1, (hn b D).2.1]
    exact h₂ b (r b D) ((hn b D).2.2.2 hD)
  · exact h₄ b (r b D) ((hn b D).2.2.2 hD) d.1
      ((congrArg (vc' b).chain.operation.lift (hn b D).2.1).symm.trans (congrArg Subtype.val h))
  · have e₁ := (congrArg (vc' b).chain.operation.lift (hn b D).2.1).symm.trans
      ((congrArg Subtype.val h).trans (congrArg (vc' b').chain.operation.lift (hn b' D').2.1))
    obtain ⟨rfl, e⟩ := h₅ b (r b D) b' (r b' D') ((hn b D).2.2.2 hD) ((hn b' D').2.2.2 hD') e₁
    exact congrArg (Sigma.mk b) ((bijective_runOf (B₀ b).colourChain).1 e)

end LanglandsSpectral

end
