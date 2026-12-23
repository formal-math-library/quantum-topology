import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.PartHoms
import Canon.Lemmas.LanglandsSpectral.HK.Segal.CompositeCover
import Canon.Lemmas.LanglandsSpectral.HK.Segal.RootedHomExists

/-!
# Morphisms into a chain with roots over a composite operation

A chain with roots over a composite of two operations receives exactly one morphism from
compatible morphisms to its outer part and to its inner parts at the module and at the Hecke
colours that act in the outer operation: the morphism of chains is that of the parts, and the
roots are those carried from the inner parts, which cover all cuts.

## Main results

* `LanglandsTheory.SegalSquare.rootedHom_eq_of_compositeParts`
* `LanglandsTheory.SegalSquare.exists_rootedHom_of_compositeParts`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.SegalSquare

variable {S T Z : HeckeActionOperad.{w}}

/-- A map out of the operation of an equal composite is given by its maps of positions. -/
theorem eqToHom_comp_moduleOp {g g' : T ⟶ Z} (e : g = g') {σ : ModuleOperation.{w}}
    (s : moduleOp g' ⟶ σ) (t : moduleOp g ⟶ σ) (h₁ : s.pre = t.pre) (h₂ : s.post = t.post) :
    eqToHom (congrArg moduleOp e) ≫ s = t := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact InfinityCat.Operation.Hom.ext h₁ h₂

/-- A crossing map out of the operation of an equal composite is given by its maps of
positions. -/
theorem precomp_eqToHom_moduleOp {g g' : T ⟶ Z} (e : g = g') {ρ : ModuleOperation.{w}}
    (hρ : ρ = moduleOp g) {τ : ColourOperation.{w}} (s : CrossMap (moduleOp g') τ)
    (t : CrossMap (moduleOp g) τ) (h₁ : s.pre = t.pre) (h₂ : s.post = t.post) :
    t.precomp (eqToHom hρ) = s.precomp (eqToHom (hρ.trans (congrArg moduleOp e))) := by
  subst hρ e
  obtain rfl : s = t := InfinityCat.Operation.Hom.ext h₁ h₂
  rfl

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, w} L} (f : S ⟶ T) (g : T ⟶ Z)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- Along a map to the identity of a colour the node of that colour around all labels with all of
them punctured lifts to one with all labels punctured. -/
theorem exists_colourNode_punctured {C D : ColourChain.{u, w} X (hopfGroup k H)}
    (a : C ⟶ D) {b : Fin T.points.index.card} (hb : (T.points.colour b).isHecke = true)
    (hC : C.operation = colourOp f b) (hD : D.operation = colourOp (𝟙 T) b)
    (ha : ColourChain.Hom.operation a = eqToHom hC ≫ innerToColour f b ≫ eqToHom hD.symm) :
    ∃ n : ChainNode D.chain.operation,
      (n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain a))).punctured = Set.univ := by
  obtain ⟨τ, C, eC⟩ := C
  obtain ⟨τ', D, eD⟩ := D
  obtain ⟨o, a, e⟩ := a
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := C
  obtain ⟨op', R', x', hx', t', r', r₁', r₂'⟩ := D
  dsimp only at eC eD e hC hD ha ⊢
  subst hC hD ha eC eD
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
  refine ⟨⟨Set.univ, Set.univ, ∅, hb, subset_rfl, Set.empty_subset _,
    fun _ _ _ h => h.elim⟩, ?_⟩
  rw [e]
  exact Set.eq_univ_of_forall fun i => ⟨i, trivial, rfl⟩

variable {A B P Q E : RootedGlobalChain.{u, w} L}
  {B₀ E₀ : {b // (g.act b).isSome ∧ (T.points.colour b).isHecke = true} →
    RootedColourChain.{u, w} k H X}
  {u' : B ⟶ P} [IsIso u'.chain.map] {v' : B ⟶ Q} [IsIso v'.chain.map]
  {vc' : ∀ b, RootedCrossChain χ B (B₀ b)} [∀ b, IsIso (vc' b).chain.map]
  (hB : B.chain.operation = moduleOp (f ≫ g)) (hP : P.chain.operation = moduleOp g)
  (hQ : Q.chain.operation = moduleOp f) (hB₀ : ∀ b, (B₀ b).operation = colourOp f b.1)
  (hu' : u'.chain.operation = eqToHom hB ≫ toOuter f g ≫ eqToHom hP.symm)
  (hv' : v'.chain.operation = eqToHom hB ≫ toInner f g ≫ eqToHom hQ.symm)
  (hvc' : ∀ b, (vc' b).chain.operation =
    ((toInnerColour f g b.2.1).precomp (eqToHom hB)).postcomp (eqToHom (hB₀ b).symm))
include hu' hv' hvc'

/-- **A morphism into a chain with roots over a composite is determined by its composites to the
parts.** -/
theorem rootedHom_eq_of_compositeParts (hχ : IsDetRatio χ) {h h' : A ⟶ B}
    (ho : h.chain.operation = h'.chain.operation) (hm : h.chain.map = h'.chain.map)
    (hu : h ≫ u' = h' ≫ u') (hv : h ≫ v' = h' ≫ v')
    (hvc : ∀ b, (vc' b).precomp h hχ = (vc' b).precomp h' hχ) : h = h' := by
  have hu0 : ((wholeNode P.chain.operation).lift u'.chain.operation).punctured = Set.univ := by
    rw [hu']
    clear hu' hv' hvc'
    revert hB hP
    generalize B.chain.operation = ρ, P.chain.operation = σ
    rintro rfl rfl
    simpa using toOuter_wholeNode_punctured f g
  have : IsIso (GlobalChain.Hom.map (show B.chain ⟶ P.chain from u'.chain)) := ‹_›
  exact rootedHom_eq_of_comp_eq hχ (isCutCover_composite f g hB hQ hB₀ hv' hvc')
    (bijective_toRingHom_of_isIso _) (fun b => bijective_toRingHom_of_isIso _)
    (hom_eq_of_comp_eq (show B.chain ⟶ P.chain from u'.chain) hu0 ho hm
      (congrArg RootedGlobalChain.Hom.chain hu)) hv hvc

variable {pE : P ⟶ E} [IsIso pE.chain.map] {qE : Q ⟶ E} [IsIso qE.chain.map]
  {pc : ∀ b, RootedCrossChain χ P (E₀ b)} [∀ b, IsIso (pc b).chain.map] {qc : ∀ b, B₀ b ⟶ E₀ b}
  [∀ b, IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain
    (RootedColourChain.Hom.colourChain (qc b))))]
  (hE : E.chain.operation = moduleOp (𝟙 T)) (hE₀ : ∀ b, (E₀ b).operation = colourOp (𝟙 T) b.1)
  (hpE : pE.chain.operation = eqToHom hP ≫ outerToMiddle g ≫ eqToHom hE.symm)
  (hqE : qE.chain.operation = eqToHom hQ ≫ innerToMiddle f ≫ eqToHom hE.symm)
  (hpc : ∀ b, (pc b).chain.operation =
    ((outerToColour g b.2.1).precomp (eqToHom hP)).postcomp (eqToHom (hE₀ b).symm))
  (hqc : ∀ b, (qc b).operation = eqToHom (hB₀ b) ≫ innerToColour f b.1 ≫ eqToHom (hE₀ b).symm)
include hpE hqE hpc hqc

omit hu' in
/-- **Compatible morphisms to the parts of a chain with roots over a composite come from a
morphism into it.** -/
theorem exists_rootedHom_of_compositeParts (hχ : IsDetRatio χ) (sq' : u' ≫ pE = v' ≫ qE)
    (sqc' : ∀ b, (pc b).precomp u' hχ = (vc' b).postcomp hχ (qc b))
    (o : A.chain.operation ⟶ B.chain.operation) (φ : A.chain.algebra ⟶ B.chain.algebra)
    (hp : ∀ i, B.chain.points i =
      testHom φ ≫ A.chain.points (ModuleOperation.labelMap o i))
    {u : A ⟶ P} {v : A ⟶ Q} {vc : ∀ b, RootedCrossChain χ A (B₀ b)}
    (hu : o ≫ u'.chain.operation = u.chain.operation)
    (hv : o ≫ v'.chain.operation = v.chain.operation)
    (hvc : ∀ b, (vc' b).chain.operation.precomp o = (vc b).chain.operation)
    (hmu : φ ≫ u'.chain.map = u.chain.map) (hmv : φ ≫ v'.chain.map = v.chain.map)
    (hmc : ∀ b, φ ≫ (vc' b).chain.map = (vc b).chain.map) (sq : u ≫ pE = v ≫ qE)
    (sqc : ∀ b, (pc b).precomp u hχ = (vc b).postcomp hχ (qc b)) :
    ∃ h : A ⟶ B, h.chain.operation = o ∧ h.chain.map = φ ∧ h ≫ u' = u ∧ h ≫ v' = v ∧
      ∀ b, (vc' b).precomp h hχ = vc b := by
  have hcov := isCutCover_composite f g hB hQ hB₀ hv' hvc'
  have hid : 𝟙 T ≫ g = g := Category.id_comp g
  have hcov' : IsCutCover pE.chain fun b => (pc b).chain :=
    isCutCover_composite (𝟙 T) g (hP.trans (congrArg moduleOp hid.symm)) hE hE₀
      (by
        rw [hpE, ← eqToHom_trans hP (congrArg moduleOp hid.symm), Category.assoc,
          ← Category.assoc (eqToHom (congrArg moduleOp hid.symm)),
          eqToHom_comp_moduleOp hid.symm (toInner (𝟙 T) g) (outerToMiddle g) rfl rfl])
      fun b => (hpc b).trans (congrArg (CrossMap.postcomp · _)
        (precomp_eqToHom_moduleOp hid.symm hP (toInnerColour (𝟙 T) g b.2.1)
          (outerToColour g b.2.1) rfl rfl))
  have hq0 : ((wholeNode E.chain.operation).lift qE.chain.operation).punctured = Set.univ := by
    rw [hqE]
    clear hpE hqE hv'
    revert hQ hE
    generalize Q.chain.operation = ρ, E.chain.operation = σ
    rintro rfl rfl
    simpa using innerToMiddle_wholeNode_punctured f
  choose nc hnc using fun b => exists_colourNode_punctured f
    (RootedColourChain.Hom.colourChain (qc b)) b.2.2 (hB₀ b) (hE₀ b) (hqc b)
  let cu : B.chain ⟶ P.chain := u'.chain
  let cv : B.chain ⟶ Q.chain := v'.chain
  let cp : P.chain ⟶ E.chain := pE.chain
  let cq : Q.chain ⟶ E.chain := qE.chain
  have : IsIso (GlobalChain.Hom.map cu) := ‹IsIso u'.chain.map›
  have : IsIso (GlobalChain.Hom.map cv) := ‹IsIso v'.chain.map›
  have : IsIso (GlobalChain.Hom.map cq) := ‹IsIso qE.chain.map›
  obtain ⟨h, hho, hhm, hhu, hhv, hhc⟩ := exists_hom_to_parts (u' := cu) (v' := cv) (pE := cp)
    (qE := cq) (vc' := fun b => (vc' b).chain) (pc := fun b => (pc b).chain)
    (qc := fun b => RootedColourChain.Hom.colourChain (qc b)) (u := (u.chain : A.chain ⟶ P.chain))
    (v := (v.chain : A.chain ⟶ Q.chain)) (vc := fun b => (vc b).chain) (nc := nc)
    hq0 hnc (congrArg RootedGlobalChain.Hom.chain sq')
    (fun b => congrArg RootedCrossChain.chain (sqc' b))
    (fun c hc => (hcov.cases ⟨c, hc⟩).imp
      (fun ⟨d, hd⟩ => ⟨d.1, congrArg Subtype.val hd⟩)
      fun ⟨b, D, _, hD⟩ => ⟨b, Segal.fullNode D.after, rfl, rfl,
        (congrArg Subtype.val hD).symm.trans
          (Segal.lift_fullNode (vc' b).chain.operation D.after).symm⟩)
    o φ hp hu hv hvc hmu hmv hmc
    (congrArg RootedGlobalChain.Hom.chain sq) fun b => congrArg RootedCrossChain.chain (sqc b)
  obtain ⟨r, rfl, hrv, hrc⟩ := exists_rootedHom_of_parts hχ hcov
    (bijective_toRingHom_of_isIso _) (fun b => bijective_toRingHom_of_isIso _) h v hhv vc hhc
  refine ⟨r, hho, hhm, rootedHom_eq_of_comp_eq hχ hcov' (bijective_toRingHom_of_isIso _)
    (fun b => bijective_toRingHom_of_isIso _) hhu ?_ fun b => ?_, hrv, hrc⟩
  · rw [Category.assoc, sq', ← Category.assoc, hrv, sq]
  · exact (RootedCrossChain.precomp_comp hχ r u' (pc b)).trans
      ((congrArg (fun z => RootedCrossChain.precomp r z hχ) (sqc' b)).trans
        ((RootedCrossChain.postcomp_precomp hχ r (vc' b) (qc b)).symm.trans
          (by rw [hrc b, sqc b])))

end LanglandsTheory.SegalSquare

end
