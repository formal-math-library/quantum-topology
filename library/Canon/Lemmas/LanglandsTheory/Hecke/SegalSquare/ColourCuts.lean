import Canon.Lemmas.LanglandsTheory.Hecke.Segal.CompositeCuts
import Canon.Lemmas.LanglandsTheory.Hecke.Segal.CutFits
import Canon.Lemmas.LanglandsTheory.HeckeSteps.Steps

/-!
# The cuts of a composite with one colour of the middle that is not kept

Let the first of two operations let no colour act and keep every Hecke colour that acts in the
second but one.  A cut of the composite is a cut of the outer part unless it splits the colours
over that one; then it is a cut of the inner part at it.  So the composite is composed from the
outer part, taken also as inner part at the module, and the inner part at this colour.

## Main results

* `LanglandsTheory.Segal.exists_outer_or_colour`, `LanglandsTheory.Segal.exists_outer_or_colour_step`
* `LanglandsTheory.Segal.isCompositeOperation_colour`
-/

noncomputable section

universe u w

open CategoryTheory InfinityCat AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsSpectral
open LanglandsTheory.HeckeSteps (IsKeptColour)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Segal

variable {S T Z : HeckeActionOperad.{w}} (f : S ⟶ T) (g : T ⟶ Z)

/-- A Hecke colour over one that acts in the outer operation acts in the composite. -/
theorem acting_of_index {a : Fin S.points.index.card} {x : Fin T.points.index.card}
    (hax : f.points.index a = some x) (hx : (g.act x).isSome)
    (hk : (S.points.colour a).isHecke = true) :
    a ∈ ModuleOperation.actingInputs (moduleOp (f ≫ g)) :=
  ⟨(isSome_compAct f g a).2 (Or.inr ⟨x, hax, hx⟩), hk⟩

/-- Colours over colours that act in the outer operation act in the order of these. -/
theorem before_of_index {a a' : Fin S.points.index.card} {x y : Fin T.points.index.card}
    (hax : f.points.index a = some x) (hay : f.points.index a' = some y)
    (hk : (S.points.colour a).isHecke = true) (hk' : (S.points.colour a').isHecke = true)
    (h : g.before x y) : (moduleOp (f ≫ g)).hom.before a a' :=
  ⟨acting_of_index f g hax (g.acting_of_before x y h).1.1 hk,
    acting_of_index f g hay (g.acting_of_before x y h).2.1 hk',
    Or.inr (Or.inr ⟨x, y, hax, hay, Or.inl h⟩)⟩

variable {f g} (hf : ∀ a, f.act a = none) {b : Fin T.points.index.card}

include hf in
/-- Without colours that act in the inner operation every colour that acts lies over one of the
middle. -/
theorem exists_index {a : Fin S.points.index.card}
    (ha : a ∈ ModuleOperation.actingInputs (moduleOp (f ≫ g))) :
    ∃ x, f.points.index a = some x ∧ IsActingHecke g.act x :=
  (acting_comp f g ha).resolve_left fun h => by
    have := h.1
    rw [hf a] at this
    exact Bool.false_ne_true this

/-- Nodes around all labels of the common colour without punctures lift to distinct cuts. -/
theorem eq_of_outerToColour_lift_eq
    {n n' : ChainNode (ColourOperation.toFactorisation.obj (colourOp (𝟙 T) b))}
    (hns : n.support = Set.univ) (hn : n.punctured = ∅) (hns' : n'.support = Set.univ)
    (hn' : n'.punctured = ∅)
    (hb : (g.act b).isSome) (h : (outerToColour g hb).lift n = (outerToColour g hb).lift n') :
    n = n' := by
  have key : ∀ m : ChainNode (ColourOperation.toFactorisation.obj (colourOp (𝟙 T) b)),
      b ∈ ((outerToColour g hb).lift m).inputs ↔ b ∈ m.inputs := by
    intro m
    constructor
    · rintro (⟨-, y, hy, hpre, -⟩ | ⟨hn, -⟩)
      · have hyb : b = y := Option.some_injective _ hpre
        rwa [← hyb] at hy
      · exact absurd ⟨m.isHecke, b, rfl, rfl⟩ hn
    · exact fun hm => Or.inl ⟨m.isHecke, b, hm, rfl, rfl⟩
  refine ChainNode.ext (hns.trans hns'.symm) (hn.trans hn'.symm) (Set.ext fun y => ?_)
  constructor <;> intro hy
  · have hyb : y = b := Option.some_injective _ (n.inputs_subset hy).2
    rw [hyb] at hy ⊢
    exact (key n').1 (h ▸ (key n).2 hy)
  · have hyb : y = b := Option.some_injective _ (n'.inputs_subset hy).2
    rw [hyb] at hy ⊢
    exact (key n).1 (h ▸ (key n').2 hy)

section Colour

variable (hb : (g.act b).isSome)
include hf

/-- A cut that contains what acts before the colours over one of the middle and nothing after
them is a cut of the inner part at it. -/
theorem exists_colour_cut {c : GlobalNode (moduleOp (f ≫ g))} (hc : c.punctured = ∅)
    (hbk : (T.points.colour b).isHecke = true)
    (hlow : ∀ a x, f.points.index a = some x → (S.points.colour a).isHecke = true →
      g.before x b → a ∈ c.inputs)
    (hhigh : ∀ a x, f.points.index a = some x → a ∈ c.inputs → x ≠ b → g.before x b) :
    ∃ m : ChainNode (ColourOperation.toFactorisation.obj (colourOp f b)),
      m.support = Set.univ ∧ m.punctured = ∅ ∧
        (∀ a, a ∈ m.inputs ↔ ((S.points.colour a).isHecke = true ∧ f.points.index a = some b) ∧
          a ∈ c.inputs) ∧ (toInnerColour f g hb).lift m = c := by
  let m : ChainNode (ColourOperation.toFactorisation.obj (colourOp f b)) :=
    { support := Set.univ
      punctured := ∅
      inputs := {a | ((S.points.colour a).isHecke = true ∧ f.points.index a = some b) ∧
        a ∈ c.inputs}
      isHecke := hbk
      punctured_subset := Set.empty_subset _
      inputs_subset := fun a ha => ha.1
      mem_of_precedes := by
        rintro a a' ⟨j, hj⟩ ⟨⟨-, -⟩, hc'⟩
        obtain ⟨⟨hk, hab, -⟩, ⟨hk', hab', -⟩⟩ := f.points.meets_of_before b j a a' hj
        exact ⟨⟨hk, hab⟩, c.mem_of_before a a' ⟨acting_of_index f g hab hb hk,
          acting_of_index f g hab' hb hk', Or.inr (Or.inr ⟨b, b, hab, hab', Or.inr ⟨rfl, j, hj⟩⟩)⟩
          hc'⟩ }
  refine ⟨m, rfl, rfl, fun a => Iff.rfl,
    GlobalNode.ext (Set.ext fun a => ⟨?_, fun ha => ?_⟩) ((Set.image_empty _).trans hc.symm)⟩
  · rintro (⟨-, a', ⟨-, ha'⟩, hpre, -⟩ | ⟨hna, e, ⟨hek, e', hpre, he⟩, hae⟩)
    · exact (Option.some_injective _ hpre) ▸ ha'
    · obtain rfl : e = e' := Option.some_injective _ hpre
      have hact := ((moduleOp (f ≫ g)).hom.acting_of_before a e hae).1
      obtain ⟨x, hax, hx⟩ := exists_index hf hact
      have hxb : x ≠ b := fun h => hna ⟨hact.2, a, rfl, h ▸ hax⟩
      rcases g.before_total x b hx ⟨hb, hbk⟩ hxb with h | h
      · exact hlow a x hax hact.2 h
      · exact absurd ((moduleOp (f ≫ g)).hom.before_trans _ _ _
          (before_of_index f g he hax hek hact.2 h) hae) ((moduleOp (f ≫ g)).hom.before_irrefl e)
  · have hact := c.inputs_subset ha
    obtain ⟨x, hax, hx⟩ := exists_index hf hact
    by_cases hxb : x = b
    · exact Or.inl ⟨hact.2, a, ⟨⟨hact.2, hxb ▸ hax⟩, ha⟩, rfl, hxb ▸ hax⟩
    · obtain ⟨e, he, -, hek, -⟩ := f.points.exists_eq_label b hbk 0
      refine Or.inr ⟨?_, e, ⟨hek, e, rfl, he⟩,
        before_of_index f g hax he hact.2 hek (hhigh a x hax ha hxb)⟩
      rintro ⟨-, a', hpre, ha'⟩
      obtain rfl : a = a' := Option.some_injective _ hpre
      exact hxb (Option.some_injective _ (hax.symm.trans ha'))

omit hf in
/-- A colour over the one of the middle in a cut puts what acts before that one in the cut. -/
theorem mem_of_before_colour {c : GlobalNode (moduleOp (f ≫ g))} {e : Fin S.points.index.card}
    (he : f.points.index e = some b) (hec : e ∈ c.inputs) {a : Fin S.points.index.card}
    {x : Fin T.points.index.card} (hax : f.points.index a = some x)
    (hak : (S.points.colour a).isHecke = true) (h : g.before x b) : a ∈ c.inputs :=
  c.mem_of_before a e (before_of_index f g hax he hak (c.inputs_subset hec).2 h) hec

include hb in
/-- A colour over the one of the middle outside a cut keeps what acts after that one out of it. -/
theorem before_of_notMem_colour {c : GlobalNode (moduleOp (f ≫ g))}
    {e : Fin S.points.index.card} (he : f.points.index e = some b)
    (hek : (S.points.colour e).isHecke = true) (hec : e ∉ c.inputs)
    {a : Fin S.points.index.card} {x : Fin T.points.index.card} (hax : f.points.index a = some x)
    (hac : a ∈ c.inputs) (hxb : x ≠ b) : g.before x b := by
  obtain ⟨x', hax', hx⟩ := exists_index hf (c.inputs_subset hac)
  obtain rfl : x = x' := Option.some_injective _ (hax.symm.trans hax')
  refine (g.before_total x b hx ⟨hb, f.points.hecke_of_meets he hek⟩ hxb).resolve_right fun h => ?_
  exact hec (c.mem_of_before e a (before_of_index f g he hax hek (c.inputs_subset hac).2 h) hac)

end Colour

variable (hk : ∀ x, (g.act x).isSome → x ≠ b → (T.points.colour x).isHecke = true →
  IsKeptColour f x)
include hf hk

omit hf in
/-- A colour of the middle other than the one not kept has one colour over it. -/
theorem eq_of_index_eq {a a' : Fin S.points.index.card} {x : Fin T.points.index.card}
    (hx : IsActingHecke g.act x) (hxb : x ≠ b) (ha : f.points.index a = some x)
    (ha' : f.points.index a' = some x) : a = a' := by
  obtain ⟨a₀, h₀, -⟩ := hk x hx.1 hxb hx.2
  exact ((h₀ a).1 ha).trans ((h₀ a').1 ha').symm

/-- A cut that does not split the colours over the one not kept is one of the outer part. -/
theorem exists_outer_of_saturated {c : GlobalNode (moduleOp (f ≫ g))} (hc : c.punctured = ∅)
    (hsat : ∀ a a', f.points.index a = some b → f.points.index a' = some b → a ∈ c.inputs →
      (S.points.colour a').isHecke = true → a' ∈ c.inputs) :
    ∃ p : GlobalNode (moduleOp g), p.punctured = ∅ ∧ p.lift (toOuter f g) = c := by
  refine ⟨⟨{x | IsActingHecke g.act x ∧ ∃ a ∈ c.inputs, f.points.index a = some x}, ∅,
    fun x hx => hx.1, fun x y hxy hy => ?_⟩, rfl,
    GlobalNode.ext (Set.ext fun a => ⟨?_, fun ha => ?_⟩) ((Set.image_empty _).trans hc.symm)⟩
  · obtain ⟨-, ay, hay, hayy⟩ := hy
    obtain ⟨hx, -⟩ := g.acting_of_before x y hxy
    obtain ⟨ax, hax, -, hak, -⟩ := f.points.exists_eq_label x hx.2 0
    exact ⟨hx, ax, c.mem_of_before ax ay
      (before_of_index f g hax hayy hak (c.inputs_subset hay).2 hxy) hay, hax⟩
  · rintro ⟨hact, hs | ⟨x, hx, ⟨hx', a', ha', ha''⟩⟩⟩
    · change (f.act a).isSome at hs
      rw [hf a] at hs
      exact absurd hs Bool.false_ne_true
    · by_cases hxb : x = b
      · exact hsat a' a (hxb ▸ ha'') (hxb ▸ hx) ha' hact.2
      · exact eq_of_index_eq hk hx' hxb ha'' hx ▸ ha'
  · obtain ⟨x, hax, hx⟩ := exists_index hf (c.inputs_subset ha)
    exact ⟨c.inputs_subset ha, Or.inr ⟨x, hax, hx, a, ha, hax⟩⟩

variable (hb : (g.act b).isSome)

/-- **Every cut is one of the outer part or of the inner part at the colour not kept.** -/
theorem exists_outer_or_colour (c : GlobalNode (moduleOp (f ≫ g))) (hc : c.punctured = ∅) :
    (∃ p : GlobalNode (moduleOp g), p.punctured = ∅ ∧ p.lift (toOuter f g) = c) ∨
      ∃ m : ChainNode (ColourOperation.toFactorisation.obj (colourOp f b)),
        m.support = Set.univ ∧ m.punctured = ∅ ∧ (toInnerColour f g hb).lift m = c := by
  by_cases hsat : ∀ a a', f.points.index a = some b → f.points.index a' = some b → a ∈ c.inputs →
      (S.points.colour a').isHecke = true → a' ∈ c.inputs
  · exact Or.inl (exists_outer_of_saturated hf hk hc hsat)
  · push Not at hsat
    obtain ⟨e, e', he, he', hec, hek', hec'⟩ := hsat
    obtain ⟨m, hs, hm, -, h⟩ := exists_colour_cut hf hb hc
      (f.points.hecke_of_meets he' hek')
      (fun a x hax hak h => mem_of_before_colour he hec hax hak h)
      fun a x hax hac hxb => before_of_notMem_colour hf hb he' hek' hec' hax hac hxb
    exact Or.inr ⟨m, hs, hm, h⟩

/-- **Two cuts that differ by one colour come from one of the two parts.** -/
theorem exists_outer_or_colour_step (c n : GlobalNode (moduleOp (f ≫ g)))
    (a : Fin S.points.index.card) (hc : c.punctured = ∅) (ha : a ∉ c.inputs)
    (hn : n.inputs = insert a c.inputs)
    (hj : n.punctured = {j | ModuleOperation.Reaches (moduleOp (f ≫ g)) a j}) :
    (∃ p p' : GlobalNode (moduleOp g), p ≤ p' ∧ p.punctured = ∅ ∧ p.lift (toOuter f g) = c ∧
        p'.lift (toOuter f g) = n) ∨
      ∃ m m' : ChainNode (ColourOperation.toFactorisation.obj (colourOp f b)), m ≤ m' ∧
        m.support = Set.univ ∧ m.punctured = ∅ ∧ m'.support = Set.univ ∧
          (toInnerColour f g hb).lift m = c ∧ (toInnerColour f g hb).lift m' = n := by
  have han : a ∈ n.inputs := hn ▸ Set.mem_insert _ _
  have hak := (n.inputs_subset han).2
  obtain ⟨x, hax, hx⟩ := exists_index hf (n.inputs_subset han)
  let n₀ : GlobalNode (moduleOp (f ≫ g)) := ⟨n.inputs, ∅, n.inputs_subset, n.mem_of_before⟩
  have hne : ∀ {e}, f.points.index e ≠ some x → e ∈ n.inputs → e ∈ c.inputs := fun {e} he h =>
    (hn ▸ h : e ∈ insert a c.inputs).resolve_left fun h => he (h.symm ▸ hax)
  by_cases hxb : x = b
  · subst hxb
    obtain ⟨m, hs, hm, hmi, hmc⟩ := exists_colour_cut hf hb hc hx.2
      (fun e y hey hek h => hne (fun h' => g.before_irrefl y
        (Option.some_injective _ (hey.symm.trans h') ▸ h))
          (mem_of_before_colour (c := n) hax han hey hek h))
      fun e y hey hec hyb => before_of_notMem_colour hf hb hax hak ha hey hec hyb
    obtain ⟨m₀, -, -, hm₀i, hm₀c⟩ := exists_colour_cut hf hb (c := n₀) rfl hx.2
      (fun e y hey hek h => mem_of_before_colour (c := n) hax han hey hek h)
      fun e y hey hec hyb => before_of_notMem_colour hf hb hax hak ha hey
        (hne (fun h' => hyb (Option.some_injective _ (hey.symm.trans h'))) hec) hyb
    let m' : ChainNode (ColourOperation.toFactorisation.obj (colourOp f x)) :=
      ⟨Set.univ, {i | FactorisationOperation.Reaches
        (ColourOperation.toFactorisation.obj (colourOp f x)) a i}, m₀.inputs, m.isHecke,
        Set.subset_univ _, m₀.inputs_subset, m₀.mem_of_precedes⟩
    refine Or.inr ⟨m, m', ⟨hs ▸ Set.subset_univ _, fun j h => absurd h (hm ▸ Set.notMem_empty j),
      fun e he i hei _ => ?_⟩, hs, hm, rfl, hmc, GlobalNode.ext
        (congrArg GlobalNode.inputs hm₀c :) ?_⟩
    · obtain rfl : e = a := by
        by_contra hea
        refine he ((hmi e).trans (Iff.trans ?_ (hm₀i e).symm))
        change _ ↔ _ ∧ e ∈ n.inputs
        simp [hn, hea]
      exact hei
    · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hb
      have e : compAct f g a = some fun i => l (f.points.label a x hax i) := by
        rw [compAct_of_index f g hax, hl]
        rfl
      have hlab : (toInnerColour f g hb).labelMap = l :=
        Option.some_injective _ ((toInnerColour f g hb).act_post.symm.trans hl)
      rw [hj]
      change (toInnerColour f g hb).labelMap '' _ = _
      rw [hlab]
      refine Set.ext fun j => ⟨?_, ?_⟩
      · rintro ⟨_, ⟨-, i, rfl⟩, rfl⟩
        exact ⟨_, e, i, rfl⟩
      · rintro ⟨l', hl', i, rfl⟩
        obtain rfl := Option.some_injective _ (e.symm.trans hl')
        exact ⟨_, ⟨hax, i, rfl⟩, rfl⟩
  · have hsatc : ∀ e e', f.points.index e = some b → f.points.index e' = some b → e ∈ c.inputs →
        (S.points.colour e').isHecke = true → e' ∈ c.inputs := by
      intro e e' he he' hec hek'
      rcases g.before_total x b hx ⟨hb, f.points.hecke_of_meets he' hek'⟩ hxb with h | h
      · exact absurd (mem_of_before_colour he hec hax hak h) ha
      · exact hne (fun h' => hxb (Option.some_injective _ (h'.symm.trans he')))
          (n.mem_of_before e' a (before_of_index f g he' hax hek' hak h) han)
    obtain ⟨p, hp, hpc⟩ := exists_outer_of_saturated hf hk hc hsatc
    obtain ⟨q, -, hqc⟩ := exists_outer_of_saturated hf hk (c := n₀) rfl
      fun e e' he he' hen hek' => show e' ∈ n.inputs from hn ▸ Or.inr (hsatc e e' he he'
        (hne (fun h' => hxb (Option.some_injective _ (h'.symm.trans he))) hen) hek')
    let p' : GlobalNode (moduleOp g) :=
      ⟨q.inputs, {j | ModuleOperation.Reaches (moduleOp g) x j}, q.inputs_subset, q.mem_of_before⟩
    have hmem : ∀ (y : GlobalNode (moduleOp g)) {d : Fin T.points.index.card}
        {e : Fin S.points.index.card}, IsActingHecke g.act d → f.points.index e = some d →
          (S.points.colour e).isHecke = true →
          (e ∈ (y.lift (toOuter f g)).inputs ↔ d ∈ y.inputs) :=
      fun y {d e} hd he hek => ⟨fun h => h.2.elim (fun hs => absurd hs (not_isSome_act f he))
        fun ⟨d', hd', h'⟩ => Option.some_injective _ (he.symm.trans hd') ▸ h',
        fun h => ⟨acting_of_index f g he hd.1 hek, Or.inr ⟨d, he, h⟩⟩⟩
    refine Or.inl ⟨p, p', ⟨hp ▸ Set.empty_subset _, fun d hd j hdj => ?_⟩, hp, hpc,
      GlobalNode.ext (congrArg GlobalNode.inputs hqc :) ?_⟩
    · obtain rfl : d = x := by
        by_contra hdx
        refine hd ⟨fun h => ?_, fun h => ?_⟩
        all_goals
          have hd' : IsActingHecke g.act d := by
            first | exact p.inputs_subset h | exact q.inputs_subset h
          obtain ⟨e, he, -, hek, -⟩ := f.points.exists_eq_label d hd'.2 0
          have hen : e ∈ n.inputs ↔ e ∈ c.inputs :=
            ⟨hne fun h' => hdx (Option.some_injective _ (he.symm.trans h')),
              fun h => hn ▸ Or.inr h⟩
          have h₁ := hmem p hd' he hek
          have h₂ := hmem q hd' he hek
          rw [hpc] at h₁
          rw [hqc] at h₂
        · exact h₂.1 (hen.2 (h₁.2 h))
        · exact h₁.1 (hen.1 (h₂.2 h))
      exact hdj
    · rw [hj]
      obtain ⟨a₀, h₀, -, h, hbij, -⟩ := hk x hx.1 hxb hx.2
      obtain rfl : a = a₀ := (h₀ a).1 hax
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hx.1
      have e : compAct f g a = some fun i => l (f.points.label a x hax i) := by
        rw [compAct_of_index f g hax, hl]
        rfl
      refine Set.ext fun j => ⟨?_, ?_⟩
      · rintro ⟨_, ⟨l', hl', i, rfl⟩, rfl⟩
        obtain rfl := Option.some_injective _ (hl.symm.trans hl')
        obtain ⟨i', rfl⟩ := hbij.2 i
        exact ⟨_, e, i', rfl⟩
      · rintro ⟨l', hl', i, rfl⟩
        obtain rfl := Option.some_injective _ (e.symm.trans hl')
        exact ⟨_, ⟨l, hl, f.points.label a x hax i, rfl⟩, rfl⟩

section Chains

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- **The composite is composed from the outer part and the inner part at the colour not kept.** -/
theorem isCompositeOperation_colour {P : GlobalChain.{u, w} X G}
    {B₀ E₀ : ColourChain.{u, w} X G} {pc : CrossChain P E₀} {qc : B₀ ⟶ E₀}
    (hP : P.operation = moduleOp g) (hB₀ : B₀.operation = colourOp f b)
    (hE₀ : E₀.operation = colourOp (𝟙 T) b)
    (hpc : pc.operation =
      ((outerToColour g hb).precomp (eqToHom hP)).postcomp (eqToHom hE₀.symm))
    (hqc : ColourChain.Hom.operation qc =
      eqToHom hB₀ ≫ innerToColour f b ≫ eqToHom hE₀.symm) :
    IsCompositeOperation (ι := PLift ((T.points.colour b).isHecke = true))
      (toOuter f g ≫ eqToHom hP.symm) (toOuter f g ≫ eqToHom hP.symm)
      (fun _ => (toInnerColour f g hb).postcomp (eqToHom hB₀.symm))
      (𝟙 P) (𝟙 P) (fun _ => pc) fun _ => qc := by
  obtain ⟨op, R, xP, tP, rP, rP₁, rP₂⟩ := P
  obtain ⟨τ, c₀, he₀⟩ := B₀
  obtain ⟨τ', c₁, he₁⟩ := E₀
  obtain ⟨o₁, m₁, hp₁, t₁, hn₁⟩ := pc
  obtain ⟨o₂, q, he⟩ := qc
  obtain ⟨opB, RB, xB, hxB, tB, rB, rB₁, rB₂⟩ := c₀
  obtain ⟨opE, RE, xE, hxE, tE, rE, rE₁, rE₂⟩ := c₁
  obtain ⟨oq, φq, hpq, tq, hnq⟩ := q
  dsimp only at hP hB₀ hE₀ he₀ he₁ hpc hqc he
  subst hP hB₀ hE₀ he₀ he₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at he hqc ⊢
  subst hqc
  obtain rfl : o₁ = outerToColour g hb :=
    hpc.trans ((congrArg (fun z => CrossMap.postcomp z (𝟙 (colourOp (𝟙 T) b)))
      (Category.id_comp (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}) _)).trans
        (Category.comp_id (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}) _))
  have hoc : (toInnerColour f g hb).postcomp (𝟙 (colourOp f b)) = toInnerColour f g hb :=
    Category.comp_id (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}) _
  simp only [hoc]
  obtain rfl : oq = ColourOperation.toFactorisation.map (innerToColour f b) := he
  have hinj : ∀ p p' : GlobalNode (moduleOp g), p.punctured = ∅ → p'.punctured = ∅ →
      p.lift (toOuter f g) = p'.lift (toOuter f g) → p = p' :=
    fun p p' hp hp' h => toOuter_lift_injective f g hp hp' h
  refine
    { square := rfl
      colour_square := fun _ => toOuter_outerToColour f g hb
      label_bijective := fun _ => ⟨fun i j h => Fin.ext (congrArg Fin.val h :),
        fun i => ⟨i, Fin.ext rfl⟩⟩
      isHecke := fun i => i.down
      middle_whole := congrArg GlobalNode.punctured (GlobalNode.lift_id _)
      outer_whole := toOuter_wholeNode_punctured f g
      outer_injective := hinj
      inner_injective := hinj
      exists_middle := fun p d hp hd h => ?_
      exists_colourMiddle := fun _ m p hs hm hp h =>
        exists_eq_lift_of_toInnerColour f g hb hs hm hp h
      colour_inner := fun _ m d _ _ hd h => ⟨d, hd, h.symm⟩
      colour_colour := fun i m i' m' hs hm hs' hm' h _ => ?_
      colour_injective := fun _ n n' hns hn hns' hn' h => ?_
      cover := fun c hc => ?_
      step := fun c n a hc ha hn hj => ?_ }
  · obtain rfl := hinj d p hd hp h
    exact ⟨d, hd, GlobalNode.lift_id _, GlobalNode.lift_id _⟩
  · obtain rfl : i = i' := Subsingleton.elim _ _
    exact congrArg (Sigma.mk i) (eq_of_lift_toInnerColour_eq f g hb hs hm hs' hm' h)
  · refine eq_of_outerToColour_lift_eq hns hn hns' hn' hb
      (hinj _ _ ((congrArg (_ '' ·) hn).trans (Set.image_empty _))
        ((congrArg (_ '' ·) hn').trans (Set.image_empty _)) ?_)
    rw [← CrossMap.lift_precomp, ← CrossMap.lift_precomp, toOuter_outerToColour,
      CrossMap.lift_postcomp, CrossMap.lift_postcomp]
    exact congrArg _ h
  · exact (exists_outer_or_colour hf hk hb c hc).imp id fun ⟨m, hs, hm, h⟩ =>
      Or.inr ⟨⟨m.isHecke⟩, m, hs, hm, h⟩
  · exact (exists_outer_or_colour_step hf hk hb c n a hc ha hn hj).imp id
      fun ⟨m, m', hle, hs, hm, hs', h, h'⟩ =>
        Or.inr ⟨⟨m.isHecke⟩, m, m', hle, hs, hm, hs', h, h'⟩

end Chains

end LanglandsTheory.Segal

end
