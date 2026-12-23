import Canon.Lemmas.LanglandsTheory.Hecke.Segal.CompositeCuts
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.ColourCoverRoots
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.ColourCuts

/-!
# Roots on a chain over a composite with one middle colour that is not kept

Let a chain over a composite, in which one middle Hecke colour that acts is not kept, map along
isomorphisms of algebras to chains with roots over the outer part and over the inner part at that
colour, compatibly over the colour.  Then it has roots with maps to both, compatible over the
colour.

## Main results

* `LanglandsTheory.SegalSquare.exists_rooted_colourObject`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.SegalSquare

section Runs

variable {S T Z : HeckeActionOperad.{w}} (f : S ⟶ T) (g : T ⟶ Z) {b : Fin T.points.index.card}
  (hb : (g.act b).isSome)

include hb in
/-- Every label of an acting colour is near every run of the part at it. -/
theorem near_run {ρ : FactorisationOperation.{w}}
    (hρ : ρ = ColourOperation.toFactorisation.obj (colourOp f b)) (D : RootSet ρ)
    (j : FactorisationOperation.Label ρ) : FactorisationOperation.Near ρ D.labels j := by
  subst hρ
  obtain ⟨i, hi⟩ := D.labels_nonempty
  exact ⟨i, hi, g.cluster_of_act b hb j i⟩

/-- The only run of the identity at a colour is that colour. -/
theorem carrier_eq_singleton
    (D : RootSet (ColourOperation.toFactorisation.obj (colourOp (𝟙 T) b))) : D.carrier = {b} := by
  have h : ∀ x ∈ D.carrier, x = b := fun x hx =>
    Option.some_injective _ (D.subset_heckeInputs hx).2
  obtain ⟨x, hx⟩ := D.nonempty
  exact Set.ext fun y => ⟨h y, fun hy => (Set.mem_singleton_iff.1 hy).trans (h x hx).symm ▸ hx⟩

/-- The run over that colour has all steps. -/
theorem heckeInputs_subset_comap {ρ ρ' : FactorisationOperation.{w}}
    (hρ : ρ = ColourOperation.toFactorisation.obj (colourOp f b))
    (hρ' : ρ' = ColourOperation.toFactorisation.obj (colourOp (𝟙 T) b)) (o : ρ ⟶ ρ')
    (ho : o = eqToHom hρ ≫ ColourOperation.toFactorisation.map (innerToColour f b) ≫
      eqToHom hρ'.symm) (D : RootSet ρ') :
    FactorisationOperation.heckeInputs ρ ⊆ (RootSet.comap o D).carrier := by
  subst hρ hρ'
  obtain rfl : o = ColourOperation.toFactorisation.map (innerToColour f b) := by simpa using ho
  exact fun a ha => ⟨ha.1, b, (carrier_eq_singleton D).symm.subset rfl, ha.2, rfl⟩

/-- A run of all steps has none before it. -/
theorem before_inputs_eq_empty {ρ : FactorisationOperation.{w}} {D : RootSet ρ}
    (h : FactorisationOperation.heckeInputs ρ ⊆ D.carrier) : D.before.inputs = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ha =>
    D.isBefore_before.not_mem ha (h (D.before.inputs_subset ha))

/-- A cut after an initial run that is a cut of the outer part comes from the run of all steps. -/
theorem heckeInputs_subset_of_lift_eq
    {D : RootSet (ColourOperation.toFactorisation.obj (colourOp f b))}
    (hD : D.before.inputs = ∅) {p : GlobalNode (moduleOp g)} (hp : p.punctured = ∅)
    (e : (toInnerColour f g hb).lift D.after = p.lift (toOuter f g)) :
    FactorisationOperation.heckeInputs (ColourOperation.toFactorisation.obj (colourOp f b)) ⊆
      D.carrier := by
  let m : ChainNode (ColourOperation.toFactorisation.obj (colourOp f b)) :=
    ⟨Set.univ, ∅, D.after.inputs, D.isHecke, Set.empty_subset _, D.after.inputs_subset,
      D.after.mem_of_precedes⟩
  obtain ⟨n, -, -, hn, -⟩ := Segal.exists_eq_lift_of_toInnerColour f g hb (m := m) rfl rfl hp
    ((GlobalNode.ext rfl rfl : (toInnerColour f g hb).lift m = _).trans e)
  have hm : m.inputs = D.carrier := by
    change D.before.inputs ∪ D.carrier = _
    rw [hD, Set.empty_union]
  have hbelow : ∀ {a}, a ∈ FactorisationOperation.heckeInputs
      (ColourOperation.toFactorisation.obj (colourOp f b)) →
        a ∈ FactorisationOperation.inputsBelow
          (ColourOperation.toFactorisation.map (innerToColour f b)) :=
    fun ha => ⟨ha.1, b, trivial, ha.2, rfl⟩
  obtain ⟨a, ha⟩ := D.nonempty
  have hbn : b ∈ n.inputs := by
    rcases (congrArg ChainNode.inputs hn).symm.subset (hm.symm.subset ha) with
      ⟨-, x, hx, hax, -⟩ | ⟨h, -⟩
    · obtain rfl : b = x := Option.some_injective _ ((D.subset_heckeInputs ha).2.symm.trans hax)
      exact hx
    · exact absurd (hbelow (D.subset_heckeInputs ha)) h
  exact fun x hx => hm ▸ (congrArg ChainNode.inputs hn).subset
    (Or.inl ⟨hx.1, b, hbn, hx.2, rfl⟩)

variable {f g}

/-- Every cut is one of the outer part or after an initial run at the colour not kept. -/
theorem exists_outer_or_run (hf : ∀ a, f.act a = none)
    (hk : ∀ x, (g.act x).isSome → x ≠ b → (T.points.colour x).isHecke = true →
      HeckeSteps.IsKeptColour f x)
    (n : GlobalNode (moduleOp (f ≫ g))) (hn : n.punctured = ∅) :
    (∃ p : GlobalNode (moduleOp g), p.punctured = ∅ ∧ p.lift (toOuter f g) = n) ∨
      ∃ D : RootSet (ColourOperation.toFactorisation.obj (colourOp f b)),
        D.before.inputs = ∅ ∧ (toInnerColour f g hb).lift D.after = n := by
  rcases Segal.exists_outer_or_colour hf hk hb n hn with h | ⟨m, hms, hm, hmn⟩
  · exact Or.inl h
  by_cases he : m.inputs = ∅
  · obtain ⟨p, hp, e⟩ := Segal.exists_toOuter_lift_eq f g hb hms hm he
    exact Or.inl ⟨p, hp, e.trans hmn⟩
  have hU : ∀ {a a'}, Relation.TransGen
      (FactorisationOperation.Precedes (ColourOperation.toFactorisation.obj (colourOp f b))) a a' →
        a' ∈ m.inputs → a ∈ m.inputs := by
    intro a a' h
    induction h with
    | single h => exact m.mem_of_precedes _ _ h
    | tail _ h ih => exact fun hc => ih (m.mem_of_precedes _ _ h hc)
  let D : RootSet (ColourOperation.toFactorisation.obj (colourOp f b)) :=
    ⟨m.inputs, m.inputs_subset, Set.nonempty_iff_ne_empty.2 he, fun _ hy _ hcy => hU hcy hy⟩
  have hD : D.before.inputs = ∅ :=
    Set.eq_empty_of_forall_notMem fun a ⟨ha, y, hy, h⟩ => ha (hU h hy)
  refine Or.inr ⟨D, hD, (GlobalNode.ext ?_ ?_).trans hmn⟩
  · change CrossMap.inputsOver _ (D.before.inputs ∪ m.inputs) ∪ _ = _
    rw [hD, Set.empty_union]
    rfl
  · change _ '' (∅ : Set _) = _ '' m.punctured
    rw [hm]

/-- The cuts of the composite in terms of those of the outer part and the runs at the colour. -/
theorem cuts_of_colour (hf : ∀ a, f.act a = none)
    (hk : ∀ x, (g.act x).isSome → x ≠ b → (T.points.colour x).isHecke = true →
      HeckeSteps.IsKeptColour f x)
    {ρ σ : ModuleOperation.{w}} {τ : ColourOperation.{w}} (hρ : ρ = moduleOp (f ≫ g))
    (hσ : σ = moduleOp g) (hτ : τ = colourOp f b) {V : ρ ⟶ σ} {F : CrossMap ρ τ}
    (hV : V = eqToHom hρ ≫ toOuter f g ≫ eqToHom hσ.symm)
    (hF : F = ((toInnerColour f g hb).precomp (eqToHom hρ)).postcomp (eqToHom hτ.symm)) :
    Function.Injective (GlobalCut.lift V) ∧
      (∀ n : GlobalNode ρ, n.punctured = ∅ →
        (∃ p : GlobalCut σ, p.1.lift V = n) ∨
          ∃ D : RootSet (ColourOperation.toFactorisation.obj τ),
            D.before.inputs = ∅ ∧ F.lift D.after = n) ∧
      (∀ D D' : RootSet (ColourOperation.toFactorisation.obj τ), D.before.inputs = ∅ →
        D'.before.inputs = ∅ → F.lift D.after = F.lift D'.after → D = D') ∧
      ∀ (D : RootSet (ColourOperation.toFactorisation.obj τ)) (p : GlobalCut σ),
        D.before.inputs = ∅ → F.lift D.after = p.1.lift V →
          FactorisationOperation.heckeInputs (ColourOperation.toFactorisation.obj τ) ⊆
            D.carrier := by
  subst hρ hσ hτ
  obtain rfl : V = toOuter f g := by simpa using hV
  obtain rfl : F = toInnerColour f g hb := hF.trans
    ((congrArg (fun z => CrossMap.postcomp z (𝟙 (colourOp f b)))
      (Category.id_comp (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}) _)).trans
      (Category.comp_id (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}) _))
  refine ⟨fun p p' e => Subtype.ext
      (Segal.toOuter_lift_injective f g p.2 p'.2 (congrArg Subtype.val e)), fun n hn => ?_,
    fun D D' hD hD' e => ?_, fun D p hD e => heckeInputs_subset_of_lift_eq f g hb hD p.2 e⟩
  · exact (exists_outer_or_run hb hf hk n hn).imp (fun ⟨p, hp, e⟩ => ⟨⟨p, hp⟩, e⟩) id
  · obtain ⟨_, h⟩ := stage_eq_of_lift_eq f g hb hb hD hD' e
    exact h

end Runs

section Transport

variable {k : Type u} [CommRing k] {C : Over (Spec (CommRingCat.of k))} [IsProper C.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A run has all steps exactly when its run of the operation has. -/
theorem heckeInputs_subset_runOf (B₁ : ColourChain.{u, w} C G) (D : RootSet B₁.chain.operation) :
    FactorisationOperation.heckeInputs (ColourOperation.toFactorisation.obj B₁.operation) ⊆
        (runOf B₁ D).carrier ↔
      FactorisationOperation.heckeInputs B₁.chain.operation ⊆ D.carrier := by
  obtain ⟨τ, c, e⟩ := B₁
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
  dsimp only at e
  subst e
  exact Iff.rfl

end Transport

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}

/-- **A chain over such a composite has roots with maps to both parts.** -/
theorem exists_rooted_colourObject (hχ : IsDetRatio χ) {a b z : HeckeActionOperad.{w}}
    (h : a ⟶ b) (g : b ⟶ z) (c : Fin b.points.index.card) (hc : (g.act c).isSome)
    (hH : (b.points.colour c).isHecke = true)
    (hk : ∀ c', (g.act c').isSome → (b.points.colour c').isHecke = true → c' ≠ c →
      HeckeSteps.IsKeptColour h c')
    (hm : ∀ x, h.act x = none) (P : RootedGlobalChain.{u, w} L)
    (B₀ E₀ : RootedColourChain.{u, w} k H X) (pc : RootedCrossChain χ P E₀) (qc : B₀ ⟶ E₀)
    [IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain (RootedColourChain.Hom.colourChain qc)))]
    (hP : P.chain.operation = moduleOp g) (hB₀ : B₀.operation = colourOp h c)
    (hE₀ : E₀.operation = colourOp (𝟙 b) c)
    (hqc : qc.operation = eqToHom hB₀ ≫ innerToColour h c ≫ eqToHom hE₀.symm)
    (hmul : ∀ {D₁ D₂ D₃ : RootSet B₀.colourChain.chain.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : TensorProduct B₀.colourChain.chain.algebra (B₀.colourChain.chain.RunDet D₁)
          (B₀.colourChain.chain.RunDet D₂) →ₗ[B₀.colourChain.chain.algebra]
            B₀.colourChain.chain.RunDet D₃,
        ∀ a₁ a₂ a₃, B₀.colourChain.chain.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    {C : GlobalChain.{u, w} X (hopfGroup k H)} (hC : C.operation = moduleOp (h ≫ g))
    (u₀ : GlobalChain.Hom C P.chain) [IsIso u₀.map] (vc₀ : CrossChain C B₀.colourChain)
    [IsIso vc₀.map]
    (hu₀ : u₀.operation = eqToHom hC ≫ toOuter h g ≫ eqToHom hP.symm)
    (hvc₀ : vc₀.operation =
      ((toInnerColour h g hc).precomp (eqToHom hC)).postcomp (eqToHom hB₀.symm))
    (hchain : CrossChain.precomp u₀ pc.chain =
      vc₀.postcomp (RootedColourChain.Hom.colourChain qc)) :
    ∃ (B : RootedGlobalChain.{u, w} L) (hB : B.chain.operation = moduleOp (h ≫ g))
      (u : B ⟶ P) (vc : RootedCrossChain χ B B₀),
      u.chain.operation = eqToHom hB ≫ toOuter h g ≫ eqToHom hP.symm ∧
      vc.chain.operation =
        ((toInnerColour h g hc).precomp (eqToHom hB)).postcomp (eqToHom hB₀.symm) ∧
      IsIso u.chain.map ∧ IsIso vc.chain.map ∧ pc.precomp u hχ = vc.postcomp hχ qc := by
  have eB : B₀.colourChain.chain.operation =
      ColourOperation.toFactorisation.obj (colourOp h c) :=
    B₀.operation_eq.trans (congrArg ColourOperation.toFactorisation.obj hB₀)
  have eE : E₀.colourChain.chain.operation =
      ColourOperation.toFactorisation.obj (colourOp (𝟙 b) c) :=
    E₀.operation_eq.trans (congrArg ColourOperation.toFactorisation.obj hE₀)
  -- the run of the colour and the run of all steps over it
  have hexists : ∀ {ρ : FactorisationOperation.{w}},
      ρ = ColourOperation.toFactorisation.obj (colourOp (𝟙 b) c) →
        ∃ D₁ : RootSet ρ, ∀ D, D = D₁ := by
    rintro _ rfl
    refine ⟨⟨{c}, ?_, ⟨c, rfl⟩, ?_⟩, fun D => RootSet.ext (carrier_eq_singleton D)⟩
    · intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact ⟨hH, rfl⟩
    · intro x y d _ hy _ h₂
      obtain ⟨e, hde, -⟩ := Relation.TransGen.head'_iff.1 h₂
      exact Set.mem_singleton_iff.2
        (Option.some_injective _ (FactorisationOperation.mem_heckeInputs_of_precedes hde).1.2)
  obtain ⟨D₁, hone⟩ := hexists eE
  let o := ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain qc).chain
  have ho : o = eqToHom eB ≫ ColourOperation.toFactorisation.map (innerToColour h c) ≫
      eqToHom eE.symm := by
    have e := (RootedColourChain.Hom.colourChain qc).operation_eq
    rw [show (RootedColourChain.Hom.colourChain qc).operation = qc.operation from rfl, hqc,
      Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, eqToHom_comp_iff,
      comp_eqToHom_iff] at e
    refine e.trans ?_
    simp
  have hD₀ := heckeInputs_subset_comap h eB eE o ho D₁
  have hD₀' := before_inputs_eq_empty hD₀
  obtain ⟨hinj, hcases, hruns, hfull⟩ :=
    cuts_of_colour hc hm (fun x hx hne hxk => hk x hx hxk hne) hC hP hB₀ hu₀ hvc₀
  let r := runOf B₀.colourChain
  have hr := fun D => node_runOf B₀.colourChain D
  have hafter : vc₀.cut (RootSet.comap o D₁).after rfl =
      GlobalCut.lift u₀.operation (pc.chain.cutAfter D₁) := by
    refine Eq.trans ?_ ((congrArg (fun f : CrossChain C E₀.colourChain => f.cut D₁.after rfl)
      hchain).symm.trans (show (CrossChain.precomp u₀ pc.chain).cut D₁.after rfl = _ from
        Subtype.ext (pc.chain.operation.lift_precomp u₀.operation
          (E₀.colourChain.node D₁.after))))
    exact cut_after_postcomp vc₀ (RootedColourChain.Hom.colourChain qc)
      (RootSet.isComap_comap o D₁)
  have hnot : ∀ {D} p, D.before.inputs = ∅ →
      vc₀.cut D.after rfl = GlobalCut.lift u₀.operation p → D = RootSet.comap o D₁ := by
    intro D p hD e
    have h₁ := hfull (r D) p ((hr D).2.2.2 hD)
      ((congrArg vc₀.operation.lift (hr D).2.1).symm.trans (congrArg Subtype.val e))
    refine RootSet.ext (Set.Subset.antisymm (fun x hx => hD₀ (D.subset_heckeInputs hx))
      fun x hx => (heckeInputs_subset_runOf B₀.colourChain D).1 h₁
        ((RootSet.comap o D₁).subset_heckeInputs hx))
  obtain ⟨N, hN, s, hs, u, vc, rfl, rfl, w⟩ :=
    exists_rooted_of_colourCover hχ pc qc (bijective_toRingHom_of_isIso _) u₀ vc₀
      (bijective_toRingHom_of_isIso _) hchain D₁ hone (RootSet.isComap_comap o D₁) hD₀'
      (near_run h g hc eB) hmul
      (fun n => by
        rcases hcases n.1 n.2 with ⟨p, e⟩ | ⟨D', hD', e⟩
        · exact Or.inl ⟨p, Subtype.ext e.symm⟩
        obtain ⟨D, rfl⟩ := (bijective_runOf B₀.colourChain).2 D'
        have en : vc₀.cut D.after rfl = n :=
          Subtype.ext ((congrArg vc₀.operation.lift (hr D).2.1).trans e)
        by_cases h₀ : D = RootSet.comap o D₁
        · subst h₀
          exact Or.inl ⟨_, en.symm.trans hafter⟩
        · exact Or.inr ⟨D, (hr D).2.2.1 hD', h₀, en⟩)
      hinj
      (fun {D D'} hD hD' _ _ e => (bijective_runOf B₀.colourChain).1
        (hruns (r D) (r D') ((hr D).2.2.2 hD) ((hr D').2.2.2 hD')
          ((congrArg vc₀.operation.lift (hr D).2.1).symm.trans ((congrArg Subtype.val e).trans
            (congrArg vc₀.operation.lift (hr D').2.1)))))
      (fun p hD hne e => hne (hnot p hD e))
  exact ⟨⟨C, N, hN, s, hs⟩, hC, u, vc, hu₀, hvc₀, inferInstance, inferInstance, w⟩

end LanglandsTheory.SegalSquare

end
