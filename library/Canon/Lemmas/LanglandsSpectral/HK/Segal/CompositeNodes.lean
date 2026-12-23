import Canon.LanglandsStatement.CrossNode
import Canon.Lemmas.LanglandsSpectral.HK.Segal.MorphismsFromCuts

/-!
# The nodes of a composite operation

In a composite of two operations the colours that act in the first come first, and those over a
colour that acts in the second act without a gap.  So a set of colours that is closed under
predecessors is either one of the first operation or, above the first, a set over one colour of
the second together with everything before that colour.

## Main definitions

* `LanglandsSpectral.toOuter`, `LanglandsSpectral.toInner`, `LanglandsSpectral.toInnerColour`: the
  maps of the composite to its parts.

## Main results

* `LanglandsSpectral.cut_cases`
-/

noncomputable section

universe w

open CategoryTheory InfinityCat
open LanglandsStatement LanglandsStatement.HeckeActionOperad

namespace LanglandsSpectral

variable {X Y Z : HeckeActionOperad.{w}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The operation of a morphism with the module as output. -/
abbrev moduleOp {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y) : ModuleOperation.{w} :=
  ⟨X, Y, f⟩

/-- The operation of a morphism with a colour as output. -/
abbrev colourOp {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y) (b : Fin Y.points.index.card) :
    ColourOperation.{w} :=
  ⟨X, Y, f, b⟩

/-- The composite to its outer part. -/
def toOuter : moduleOp (f ≫ g) ⟶ moduleOp g where
  pre := f
  post := 𝟙 Z
  fac := by simp
  map_root := positionsMap_id Z _

/-- The composite to its inner part at the module. -/
def toInner : moduleOp (f ≫ g) ⟶ moduleOp f where
  pre := 𝟙 X
  post := g
  fac := by simp
  map_root := ModuleOperation.positionsMap_modulePosition g

/-- The outer part to the identity of the middle. -/
def outerToMiddle : moduleOp g ⟶ moduleOp (𝟙 Y) where
  pre := 𝟙 Y
  post := g
  fac := by simp
  map_root := ModuleOperation.positionsMap_modulePosition g

/-- The inner part at the module to the identity of the middle. -/
def innerToMiddle : moduleOp f ⟶ moduleOp (𝟙 Y) where
  pre := f
  post := 𝟙 Y
  fac := by simp
  map_root := positionsMap_id Y _

/-- A colour that acts goes to the module. -/
theorem positionsMap_of_isSome {b : Fin Y.points.index.card} (hb : (g.act b).isSome) :
    positionsMap g (Fin.castAdd _ b) = some (ModuleOperation.modulePosition Z) := by
  rw [positionsMap, Fin.addCases_left, if_pos hb]

/-- The composite to its inner part at a colour that acts. -/
def toInnerColour {b : Fin Y.points.index.card} (hb : (g.act b).isSome) :
    CrossMap (moduleOp (f ≫ g)) (colourOp f b) where
  pre := 𝟙 X
  post := g
  fac := by simp
  map_root := positionsMap_of_isSome g hb

/-- The outer part to the identity of a colour that acts. -/
def outerToColour {b : Fin Y.points.index.card} (hb : (g.act b).isSome) :
    CrossMap (moduleOp g) (colourOp (𝟙 Y) b) where
  pre := 𝟙 Y
  post := g
  fac := by simp
  map_root := positionsMap_of_isSome g hb

/-- The inner part at a colour to the identity of the colour. -/
def innerToColour (b : Fin Y.points.index.card) : colourOp f b ⟶ colourOp (𝟙 Y) b where
  pre := f
  post := 𝟙 Y
  fac := by simp
  map_root := positionsMap_id Y _

/-- The two ways to the identity of the middle agree. -/
theorem toOuter_outerToMiddle :
    toOuter f g ≫ outerToMiddle g = toInner f g ≫ innerToMiddle f :=
  InfinityCat.Operation.Hom.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.comp_id g).trans (Category.id_comp g).symm)

/-- The two ways to the identity of a colour agree. -/
theorem toOuter_outerToColour {b : Fin Y.points.index.card} (hb : (g.act b).isSome) :
    (outerToColour g hb).precomp (toOuter f g) =
      (toInnerColour f g hb).postcomp (innerToColour f b) :=
  InfinityCat.Operation.Hom.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.comp_id g).trans (Category.id_comp g).symm)

/-- Every node restricts to one with all labels punctured. -/
theorem le_of_punctured_eq_univ {ρ : ModuleOperation.{w}} (n : GlobalNode ρ) {m : GlobalNode ρ}
    (hm : m.punctured = Set.univ) : n ≤ m :=
  ⟨hm ▸ Set.subset_univ _, fun _ _ j _ => hm ▸ Set.mem_univ j⟩

/-- Every node around all labels restricts to one with all of them punctured. -/
theorem chainNode_le_of_punctured_eq_univ {ρ : FactorisationOperation.{w}} (n : ChainNode ρ)
    {m : ChainNode ρ} (hn : n.support = Set.univ) (hm : m.punctured = Set.univ) : n ≤ m :=
  ⟨hn ▸ Set.subset_univ _, fun j _ _ => hm ▸ Set.mem_univ j, fun _ _ j _ _ => hm ▸ Set.mem_univ j⟩

/-- Lifting to the whole along a map that keeps the labels keeps all of them punctured. -/
theorem toOuter_wholeNode_punctured :
    ((wholeNode (moduleOp g)).lift (toOuter f g)).punctured = Set.univ :=
  Set.eq_univ_of_forall fun i => ⟨i, Set.mem_univ _, rfl⟩

/-- Along the inner part every label of the middle is punctured. -/
theorem innerToMiddle_wholeNode_punctured :
    ((wholeNode (moduleOp (𝟙 Y))).lift (innerToMiddle f)).punctured = Set.univ :=
  Set.eq_univ_of_forall fun i => ⟨i, Set.mem_univ _, rfl⟩

/-- A set closed under predecessors is one of the inner part at the module, or lies over one
colour that acts in the outer part with what comes before it. -/
theorem cut_cases (n : GlobalNode (moduleOp (f ≫ g))) (hn : n.punctured = ∅) :
    (∃ c : GlobalNode (moduleOp f), c.punctured = ∅ ∧ c.lift (toInner f g) = n) ∨
      ∃ (b : Fin Y.points.index.card) (hb : (g.act b).isSome)
        (m : ChainNode (ColourOperation.toFactorisation.obj (colourOp f b))),
        (Y.points.colour b).isHecke = true ∧ m.support = Set.univ ∧ m.punctured = ∅ ∧
          m.inputs.Nonempty ∧ (toInnerColour f g hb).lift m = n := by
  classical
  by_cases hU : ∀ a ∈ n.inputs, (f.act a).isSome
  · left
    refine ⟨⟨n.inputs, ∅, fun a ha => ⟨hU a ha, (n.inputs_subset ha).2⟩,
      fun a c hac hc => n.mem_of_before a c ?_ hc⟩, rfl,
      GlobalNode.ext (Set.ext fun a => ?_) ((Set.image_empty _).trans hn.symm)⟩
    · obtain ⟨ha, hc'⟩ := f.acting_of_before a c hac
      exact ⟨⟨(isSome_compAct f g a).2 (Or.inl ha.1), ha.2⟩,
        ⟨(isSome_compAct f g c).2 (Or.inl hc'.1), hc'.2⟩, Or.inl ⟨ha.1, hc'.1, hac⟩⟩
    · constructor
      · rintro ⟨-, h | ⟨a', ha', h⟩⟩
        · exact nomatch h
        · exact (Option.some_injective _ ha') ▸ h
      · exact fun ha => ⟨n.inputs_subset ha, Or.inr ⟨a, rfl, ha⟩⟩
  right
  let S : Set (Fin X.points.index.card) := {a ∈ n.inputs | ¬ (f.act a).isSome}
  let before : Fin X.points.index.card → Fin X.points.index.card → Prop :=
    fun x y => (moduleOp (f ≫ g)).hom.before y x
  have : IsStrictOrder (Fin X.points.index.card) before :=
    { irrefl := fun x => (moduleOp (f ≫ g)).hom.before_irrefl x
      trans := fun x y z hxy hyz => (moduleOp (f ≫ g)).hom.before_trans z y x hyz hxy }
  have hS : S.Nonempty := by
    push Not at hU
    obtain ⟨a, ha, hf⟩ := hU
    exact ⟨a, ha, by simpa using hf⟩
  obtain ⟨a₀, ⟨ha₀, hf₀⟩, hmax⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl before).has_min S hS
  obtain ⟨b, hab, hb⟩ := ((isSome_compAct f g a₀).1 (n.inputs_subset ha₀).1).resolve_left hf₀
  have hk : (Y.points.colour b).isHecke = true :=
    f.points.hecke_of_meets hab (n.inputs_subset ha₀).2
  have hsub : ∀ a, (X.points.colour a).isHecke = true → f.points.index a = some b →
      a ∈ (toInnerColour f g hb).inputsBelow := fun a ha h => ⟨ha, a, rfl, h⟩
  let m : ChainNode (ColourOperation.toFactorisation.obj (colourOp f b)) :=
    { support := Set.univ
      punctured := ∅
      inputs := {a | (X.points.colour a).isHecke = true ∧ f.points.index a = some b ∧ a ∈ n.inputs}
      isHecke := hk
      punctured_subset := Set.empty_subset _
      inputs_subset := fun a ha => ⟨ha.1, ha.2.1⟩
      mem_of_precedes := by
        rintro a c ⟨j, hj⟩ ⟨-, hcb, hc⟩
        obtain ⟨⟨ha, hab', -⟩, ⟨hck, -, -⟩⟩ := f.points.meets_of_before b j a c hj
        refine ⟨ha, hab', n.mem_of_before a c ?_ hc⟩
        exact ⟨⟨(isSome_compAct f g a).2 (Or.inr ⟨b, hab', hb⟩), ha⟩,
          ⟨(isSome_compAct f g c).2 (Or.inr ⟨b, hcb, hb⟩), hck⟩,
          Or.inr (Or.inr ⟨b, b, hab', hcb, Or.inr ⟨rfl, j, hj⟩⟩)⟩ }
  refine ⟨b, hb, m, hk, rfl, rfl, ⟨a₀, (n.inputs_subset ha₀).2, hab, ha₀⟩,
    GlobalNode.ext (Set.ext fun a => ?_)
    ((Set.image_empty _).trans hn.symm)⟩
  constructor
  · rintro (⟨-, a', ⟨-, -, ha'⟩, hpre, -⟩ | ⟨hna, c, ⟨hck, c', hpre, hc'⟩, hac⟩)
    · exact (Option.some_injective _ hpre) ▸ ha'
    · obtain rfl : c = c' := Option.some_injective _ hpre
      have hact : IsActingHecke (moduleOp (f ≫ g)).hom.act a :=
        ((moduleOp (f ≫ g)).hom.acting_of_before a c hac).1
      rcases eq_or_ne a a₀ with rfl | hne
      · exact ha₀
      rcases (moduleOp (f ≫ g)).hom.before_total a a₀ hact (n.inputs_subset ha₀) hne with h | h
      · exact n.mem_of_before a a₀ h ha₀
      · exact absurd ((toInnerColour f g hb).mem_inputsBelow_of_between
          (hsub a₀ (n.inputs_subset ha₀).2 hab) (hsub c hck hc') h hac) hna
  · intro ha
    by_cases hbelow : a ∈ (toInnerColour f g hb).inputsBelow
    · obtain ⟨hak, a', hpre, ha'⟩ := hbelow
      obtain rfl : a = a' := Option.some_injective _ hpre
      exact Or.inl ⟨hak, a, ⟨hak, ha', ha⟩, rfl, ha'⟩
    · refine Or.inr ⟨hbelow, a₀, hsub a₀ (n.inputs_subset ha₀).2 hab, ?_⟩
      have hne : a ≠ a₀ := fun e => hbelow (e ▸ hsub a₀ (n.inputs_subset ha₀).2 hab)
      rcases (moduleOp (f ≫ g)).hom.before_total a a₀ (n.inputs_subset ha) (n.inputs_subset ha₀)
        hne with h | h
      · exact h
      · by_cases hfa : (f.act a).isSome
        · exact ⟨n.inputs_subset ha, n.inputs_subset ha₀,
            Or.inr (Or.inl ⟨hfa, not_isSome_act f hab⟩)⟩
        · exact absurd h (hmax a ⟨ha, hfa⟩)

end LanglandsSpectral

end
