import Canon.Lemmas.LanglandsSpectral.HK.Segal.CompositeCover

/-!
# Where the cuts of the parts of a composite meet

A cut of a composite is the lift of at most one cut of the outer part.  A cut of an inner part
lifts to such a cut exactly when it is the lift of a cut of the common part with that inner part,
and any other cut of the composite comes from exactly one inner part.

## Main results

* `LanglandsTheory.Segal.toOuter_lift_injective`
* `LanglandsTheory.Segal.exists_eq_lift_of_toInner`
* `LanglandsTheory.Segal.exists_eq_lift_of_toInnerColour`
-/

noncomputable section

universe w

open CategoryTheory InfinityCat
open LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Segal

variable {S T Z : HeckeActionOperad.{w}} (f : S ⟶ T) (g : T ⟶ Z)

/-- The cuts of the outer part lift to distinct cuts. -/
theorem toOuter_lift_injective {p p' : GlobalNode (moduleOp g)} (hp : p.punctured = ∅)
    (hp' : p'.punctured = ∅) (h : p.lift (toOuter f g) = p'.lift (toOuter f g)) : p = p' := by
  refine GlobalNode.ext ?_ (hp.trans hp'.symm)
  have key : ∀ {q q' : GlobalNode (moduleOp g)},
      q.lift (toOuter f g) = q'.lift (toOuter f g) → q.inputs ⊆ q'.inputs := by
    intro q q' h x hx
    obtain ⟨a, ha, -, hk, -⟩ := f.points.exists_eq_label x (q.inputs_subset hx).2 0
    have hact : a ∈ ModuleOperation.actingInputs (moduleOp (f ≫ g)) :=
      ⟨(isSome_compAct f g a).2 (Or.inr ⟨x, ha, (q.inputs_subset hx).1⟩), hk⟩
    obtain ⟨-, hs | ⟨y, hy, hy'⟩⟩ :=
      h ▸ (show a ∈ (q.lift (toOuter f g)).inputs from ⟨hact, Or.inr ⟨x, ha, hx⟩⟩)
    · exact absurd hs (not_isSome_act f ha)
    · exact (Option.some_injective _ (ha.symm.trans hy)) ▸ hy'
  exact (key h).antisymm (key h.symm)

/-- A cut of the inner part at the module lifts to one of the outer part only from the common
middle. -/
theorem exists_eq_lift_of_toInner {p : GlobalNode (moduleOp g)} {d : GlobalNode (moduleOp f)}
    (hp : p.punctured = ∅) (hd : d.punctured = ∅)
    (h : d.lift (toInner f g) = p.lift (toOuter f g)) :
    ∃ e : GlobalNode (moduleOp (𝟙 T)), e.punctured = ∅ ∧ e.lift (innerToMiddle f) = d ∧
      e.lift (outerToMiddle g) = p := by
  let e : GlobalNode (moduleOp (𝟙 T)) := ⟨∅, ∅, Set.empty_subset _, fun _ _ _ h => h.elim⟩
  have hde : e.lift (innerToMiddle f) = d := by
    refine GlobalNode.ext (Set.ext fun a => ⟨?_, fun ha => ?_⟩)
      ((Set.image_empty _).trans hd.symm)
    · rintro ⟨hact, hs | ⟨x, -, hx⟩⟩
      · rw [← inputs_lift_toInner f g d, h]
        exact ⟨⟨(isSome_compAct f g a).2 (Or.inl hs), hact.2⟩, Or.inl hs⟩
      · exact hx.elim
    · exact ⟨d.inputs_subset ha, Or.inl (d.inputs_subset ha).1⟩
  refine ⟨e, rfl, hde, toOuter_lift_injective f g (Set.image_empty _) hp ?_⟩
  rw [← GlobalNode.lift_comp, toOuter_outerToMiddle, GlobalNode.lift_comp, hde, h]

section Colour

variable {b : Fin T.points.index.card} (hb : (g.act b).isSome)

/-- Lifts from one colour of the middle have the same colours below it only from one set of
inputs. -/
theorem mem_lift_toInnerColour_iff
    {m : ChainNode (ColourOperation.toFactorisation.obj (colourOp f b))}
    {a : Fin S.points.index.card} (hk : (S.points.colour a).isHecke = true)
    (ha : f.points.index a = some b) :
    a ∈ ((toInnerColour f g hb).lift m).inputs ↔ a ∈ m.inputs := by
  constructor
  · rintro (⟨-, a', h, hpre, -⟩ | ⟨hn, -⟩)
    · exact (Option.some_injective _ hpre) ▸ h
    · exact absurd ⟨hk, a, rfl, ha⟩ hn
  · exact fun h => Or.inl ⟨hk, a, h, rfl, ha⟩

/-- Nodes around all labels of one colour without punctures lift to distinct cuts. -/
theorem eq_of_lift_toInnerColour_eq
    {m m' : ChainNode (ColourOperation.toFactorisation.obj (colourOp f b))}
    (hms : m.support = Set.univ) (hm : m.punctured = ∅) (hms' : m'.support = Set.univ)
    (hm' : m'.punctured = ∅)
    (h : (toInnerColour f g hb).lift m = (toInnerColour f g hb).lift m') : m = m' := by
  refine ChainNode.ext (hms.trans hms'.symm) (hm.trans hm'.symm) (Set.ext fun a => ?_)
  constructor <;> intro ha
  · obtain ⟨hk, hab⟩ := m.inputs_subset ha
    rwa [← mem_lift_toInnerColour_iff f g hb hk hab, ← h,
      mem_lift_toInnerColour_iff f g hb hk hab]
  · obtain ⟨hk, hab⟩ := m'.inputs_subset ha
    rwa [← mem_lift_toInnerColour_iff f g hb hk hab, h,
      mem_lift_toInnerColour_iff f g hb hk hab]

/-- A node of an inner part at a colour lifts to a cut of the outer part only from the common
colour. -/
theorem exists_eq_lift_of_toInnerColour
    {m : ChainNode (ColourOperation.toFactorisation.obj (colourOp f b))}
    (hms : m.support = Set.univ) (hm : m.punctured = ∅) {p : GlobalNode (moduleOp g)}
    (hp : p.punctured = ∅) (h : (toInnerColour f g hb).lift m = p.lift (toOuter f g)) :
    ∃ n : ChainNode (ColourOperation.toFactorisation.obj (colourOp (𝟙 T) b)),
      n.support = Set.univ ∧ n.punctured = ∅ ∧
        n.lift (ColourOperation.toFactorisation.map (innerToColour f b)) = m ∧
        (outerToColour g hb).lift n = p := by
  let n : ChainNode (ColourOperation.toFactorisation.obj (colourOp (𝟙 T) b)) :=
    { support := Set.univ
      punctured := ∅
      inputs := {x | x = b ∧ b ∈ p.inputs}
      isHecke := m.isHecke
      punctured_subset := Set.empty_subset _
      inputs_subset := by
        rintro x ⟨hx, -⟩
        rw [hx]
        exact ⟨m.isHecke, rfl⟩
      mem_of_precedes := fun x y hxy hy =>
        ⟨Option.some_injective _ (FactorisationOperation.mem_heckeInputs_of_precedes hxy).1.2,
          hy.2⟩ }
  have hnm : n.lift (ColourOperation.toFactorisation.map (innerToColour f b)) = m := by
    refine ChainNode.ext ?_ ((Set.image_empty _).trans hm.symm)
      (Set.ext fun a => ⟨?_, fun ha => ?_⟩)
    · rw [hms]
      exact Set.eq_univ_of_forall fun i => ⟨i, Set.mem_univ _, rfl⟩
    · rintro (⟨hk, x, ⟨hx, hbp⟩, hax, -⟩ | ⟨hn, c, -, hac⟩)
      · rw [hx] at hax
        rw [← mem_lift_toInnerColour_iff f g hb hk hax, h]
        exact ⟨⟨(isSome_compAct f g a).2 (Or.inr ⟨_, hax, hb⟩), hk⟩, Or.inr ⟨_, hax, hbp⟩⟩
      · obtain ⟨d, hd, -⟩ := Relation.TransGen.head'_iff.1 hac
        obtain ⟨hk, hab⟩ := (FactorisationOperation.mem_heckeInputs_of_precedes hd).1
        exact absurd ⟨hk, b, trivial, hab, rfl⟩ hn
    · obtain ⟨hk, hab⟩ := m.inputs_subset ha
      have hl : a ∈ (p.lift (toOuter f g)).inputs :=
        h ▸ (mem_lift_toInnerColour_iff f g hb hk hab).2 ha
      obtain ⟨-, hs | ⟨x, hx, hx'⟩⟩ := hl
      · exact absurd hs (not_isSome_act f hab)
      · obtain rfl : b = x := Option.some_injective _ (hab.symm.trans hx)
        exact Or.inl ⟨hk, b, ⟨rfl, hx'⟩, hab, rfl⟩
  refine ⟨n, rfl, rfl, hnm, toOuter_lift_injective f g (Set.image_empty _) hp ?_⟩
  rw [← CrossMap.lift_precomp, toOuter_outerToColour, CrossMap.lift_postcomp, hnm, h]

/-- Without inputs the lift is a cut of the outer part. -/
theorem exists_toOuter_lift_eq
    {m : ChainNode (ColourOperation.toFactorisation.obj (colourOp f b))}
    (hms : m.support = Set.univ) (hm : m.punctured = ∅) (he : m.inputs = ∅) :
    ∃ p : GlobalNode (moduleOp g), p.punctured = ∅ ∧
      p.lift (toOuter f g) = (toInnerColour f g hb).lift m := by
  let n : ChainNode (ColourOperation.toFactorisation.obj (colourOp (𝟙 T) b)) :=
    ⟨Set.univ, ∅, ∅, m.isHecke, Set.empty_subset _, Set.empty_subset _, fun _ _ _ h => h.elim⟩
  have hnm : n.lift (ColourOperation.toFactorisation.map (innerToColour f b)) = m := by
    refine ChainNode.ext ?_ ((Set.image_empty _).trans hm.symm)
      (Set.ext fun a => ⟨?_, fun ha => ?_⟩)
    · rw [hms]
      exact Set.eq_univ_of_forall fun i => ⟨i, Set.mem_univ _, rfl⟩
    · rintro (⟨-, x, hx, -⟩ | ⟨hn, c, -, hac⟩)
      · exact hx.elim
      · obtain ⟨d, hd, -⟩ := Relation.TransGen.head'_iff.1 hac
        obtain ⟨hk, hab⟩ := (FactorisationOperation.mem_heckeInputs_of_precedes hd).1
        exact absurd ⟨hk, b, trivial, hab, rfl⟩ hn
    · exact absurd ha (Set.eq_empty_iff_forall_notMem.1 he a)
  refine ⟨(outerToColour g hb).lift n, Set.image_empty _, ?_⟩
  rw [← CrossMap.lift_precomp, toOuter_outerToColour, CrossMap.lift_postcomp, hnm]

end Colour

end LanglandsTheory.Segal

end
