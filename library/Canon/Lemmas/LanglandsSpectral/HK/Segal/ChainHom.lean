import Canon.Lemmas.LanglandsSpectral.HK.Segal.EmptyDisc
import Canon.Lemmas.LanglandsSpectral.HK.Segal.PartMaps

/-!
# A chain covered by parts receives one map from compatible maps to them

Let a chain map along isomorphisms of algebras to an outer part, to an inner part with the module
as output and to parts with colours as outputs, so that every cut lies over a node of an inner
part.  Then a morphism to it is the same as compatible maps to the parts.  This is the essential
uniqueness in the gluing of a chain over a composite from chains over its factors.

## Main results

* `LanglandsSpectral.globalHom_eq_of_comp_eq`
* `LanglandsSpectral.exists_hom_of_parts`
-/

noncomputable section

universe u w v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B P Q E : GlobalChain.{u, w} X (hopfGroup k H)}

/-- A node around all labels restricts to one with all of them punctured. -/
theorem le_of_punctured_univ {ρ : FactorisationOperation.{w}} {n m : ChainNode ρ}
    (hn : n.support = Set.univ) (hm : m.punctured = Set.univ) : n ≤ m :=
  ⟨hn ▸ Set.subset_univ _, fun j _ _ => hm ▸ Set.mem_univ j,
    fun _ _ j _ _ => hm ▸ Set.mem_univ j⟩

/-- A morphism carries a map that agrees with its map at the whole node. -/
theorem torsor_eq_of_agree (h : A ⟶ B) (n : GlobalNode B.operation)
    (t : NodeMap (GlobalChain.Hom.operation h) (GlobalChain.Hom.map h)
      (GlobalChain.Hom.points_eq h) n)
    (ht : Agree (le_wholeNode n) t (GlobalChain.Hom.torsor h (wholeNode B.operation))) :
    GlobalChain.Hom.torsor h n = t :=
  mapOver_eq_of_restrictDomain B.points (le_wholeNode n) (B.restrict (le_wholeNode n))
    ((GlobalChain.Hom.naturality h (le_wholeNode n)).trans ht.symm)

omit [IsAlgClosed k] in
/-- A morphism carries itself to its composites. -/
theorem isCarried_torsor (h : A ⟶ B) (u' : B ⟶ P) (e : GlobalNode P.operation) :
    IsCarried (h ≫ u') u' (o := GlobalChain.Hom.operation h)
      (hp := GlobalChain.Hom.points_eq h) rfl e
      (GlobalChain.Hom.torsor h (e.lift (GlobalChain.Hom.operation u'))) := by
  show _ = ((GlobalChain.Hom.torsor u' e).hom ≫ _) ≫ _
  exact (Category.assoc _ _ _).symm

/-- Where the lift of the whole node of a part has every label punctured, morphisms are determined
by their composites to the part. -/
theorem globalHom_eq_of_comp_eq (u' : B ⟶ P) [IsIso (GlobalChain.Hom.map u')]
    (hu0 : ((wholeNode P.operation).lift (GlobalChain.Hom.operation u')).punctured = Set.univ)
    {h h' : A ⟶ B} (ho : GlobalChain.Hom.operation h = GlobalChain.Hom.operation h')
    (hm : GlobalChain.Hom.map h = GlobalChain.Hom.map h') (he : h ≫ u' = h' ≫ u') : h = h' := by
  obtain ⟨o, φ, hp, t, hn⟩ := h
  obtain ⟨o', φ', hp', t', hn'⟩ := h'
  change o = o' at ho
  change φ = φ' at hm
  subst ho hm
  refine globalHom_ext rfl rfl ((GlobalChain.comp_restrict_self _ _).trans ?_)
  let n₀ := (wholeNode P.operation).lift (GlobalChain.Hom.operation u')
  let h : A ⟶ B := ⟨o, φ, hp, t, hn⟩
  let h' : A ⟶ B := ⟨o, φ, hp, t', hn'⟩
  have hc : IsCarried (h ≫ u') u' (o := o) (hp := hp) rfl (wholeNode P.operation) (t' n₀) := by
    have e := isCarried_torsor h' u' (wholeNode P.operation)
    have key : ∀ (w : A ⟶ P) (hw : o ≫ GlobalChain.Hom.operation u' =
        GlobalChain.Hom.operation w), w = h' ≫ u' →
        IsCarried w u' (o := o) (hp := hp) hw (wholeNode P.operation) (t' n₀) := by
      rintro w hw rfl
      exact e
    exact key _ _ he
  have e₀ : t n₀ = t' n₀ := (isCarried_torsor h u' (wholeNode P.operation)).unique hc
  have hle : wholeNode B.operation ≤ n₀ := ⟨hu0 ▸ Set.subset_univ _, fun _ _ j _ =>
    hu0 ▸ Set.mem_univ j⟩
  have : Mono (A.restrict (GlobalNode.lift_monotone o (le_wholeNode n₀))).hom := by
    have hid : (A.restrict (GlobalNode.lift_monotone o (le_wholeNode n₀))).hom ≫
        (A.restrict (GlobalNode.lift_monotone o hle)).hom = 𝟙 _ :=
      (A.restrict_trans _ _).trans (A.restrict_refl _)
    exact (SplitMono.mk _ hid).mono
  refine (cancel_mono (A.restrict (GlobalNode.lift_monotone o (le_wholeNode n₀))).hom).1 ?_
  rw [← hn (le_wholeNode n₀), ← hn' (le_wholeNode n₀), e₀]

/-- A map to a chain on discs is determined at a node by its value at a node that restricts to
it. -/
theorem restriction_eq_of_le {B₁ : ColourChain.{u, w} X (hopfGroup k H)} (f g : CrossChain A B₁)
    (ho : f.operation = g.operation) (hm : f.map = g.map)
    {m n : ChainNode B₁.chain.operation} (h : m ≤ n) (hn : n.support.Nonempty)
    (e : (f.restriction m).torsor.hom ≫ (A.restrict (n := g.operation.lift (B₁.node m))
      (n' := f.operation.lift (B₁.node m)) (by rw [ho])).hom = (g.restriction m).torsor.hom) :
    (f.restriction n).torsor.hom ≫ (A.restrict (n := g.operation.lift (B₁.node n))
      (n' := f.operation.lift (B₁.node n)) (by rw [ho])).hom = (g.restriction n).torsor.hom := by
  obtain ⟨o, φ, hp, r, hr⟩ := f
  obtain ⟨o', φ', hp', r', hr'⟩ := g
  change o = o' at ho
  change φ = φ' at hm
  subst ho hm
  refine (GlobalChain.comp_restrict_self _ _).trans ?_
  have e' : (r m).torsor.hom = (r' m).torsor.hom :=
    (GlobalChain.comp_restrict_self _ _).symm.trans e
  refine (A.restrict (o.lift_mono (B₁.node_mono h)
    (B₁.node_support_nonempty hn))).isPullback.hom_ext
    ?_ ?_
  · rw [← hr h hn, ← hr' h hn, e']
  · rw [(r n).torsor.isPullback.w, (r' n).torsor.isPullback.w]
    exact congrArg (_ ≫ ·) (graphsComplement.hom_ext
      (discToCurve_eq (r n).isDiscToCurve (r' n).isDiscToCurve))

/-- Two maps over one map of algebras to a chain on discs send each disc to the curve in one
way. -/
theorem base_comp_eq_of_map_eq {B₁ : ColourChain.{u, w} X (hopfGroup k H)} (f g : CrossChain A B₁)
    (hm : f.map = g.map) (n : ChainNode B₁.chain.operation) :
    (f.restriction n).base ≫ domainι A.points _ = (g.restriction n).base ≫ domainι A.points _ := by
  obtain ⟨o, φ, hp, r, hr⟩ := f
  obtain ⟨o', φ', hp', r', hr'⟩ := g
  change φ = φ' at hm
  subst hm
  exact discToCurve_eq (r n).isDiscToCurve (r' n).isDiscToCurve

variable {ι : Type v} {B₀ E₀ : ι → ColourChain.{u, w} X (hopfGroup k H)}
  {u' : B ⟶ P} [IsIso (GlobalChain.Hom.map u')] {v' : B ⟶ Q} [IsIso (GlobalChain.Hom.map v')]
  {pE : P ⟶ E} {qE : Q ⟶ E} [IsIso (GlobalChain.Hom.map qE)]
  {vc' : ∀ b, CrossChain B (B₀ b)} [∀ b, IsIso (vc' b).map]
  {pc : ∀ b, CrossChain P (E₀ b)} {qc : ∀ b, B₀ b ⟶ E₀ b}
  [∀ b, IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain (qc b)))]
  {nc : ∀ b, ChainNode (E₀ b).chain.operation}

/-- **Compatible maps to the parts give a morphism.** -/
theorem exists_hom_of_parts
    (hq0 : ((wholeNode E.operation).lift (GlobalChain.Hom.operation qE)).punctured = Set.univ)
    (hnc : ∀ b, ((nc b).lift
      (ChainPoint.Hom.operation (ColourChain.Hom.chain (qc b)))).punctured = Set.univ)
    (sq' : u' ≫ pE = v' ≫ qE) (sqc' : ∀ b, (pc b).precomp u' = (vc' b).postcomp (qc b))
    (hcuts : ∀ c : GlobalNode B.operation, c.punctured = ∅ →
      (∃ d : GlobalNode Q.operation, d.lift (GlobalChain.Hom.operation v') = c) ∨
        ∃ b, ∃ m : ChainNode (B₀ b).chain.operation, m.support = Set.univ ∧ m.punctured = ∅ ∧
          (vc' b).operation.lift ((B₀ b).node m) = c)
    (o : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))
    {u : A ⟶ P} {v : A ⟶ Q} {vc : ∀ b, CrossChain A (B₀ b)}
    (hu : o ≫ GlobalChain.Hom.operation u' = GlobalChain.Hom.operation u)
    (hv : o ≫ GlobalChain.Hom.operation v' = GlobalChain.Hom.operation v)
    (hvc : ∀ b, (vc' b).operation.precomp o = (vc b).operation)
    (hmu : φ ≫ GlobalChain.Hom.map u' = GlobalChain.Hom.map u)
    (hmv : φ ≫ GlobalChain.Hom.map v' = GlobalChain.Hom.map v)
    (hmc : ∀ b, φ ≫ (vc' b).map = (vc b).map)
    (sq : u ≫ pE = v ≫ qE) (sqc : ∀ b, (pc b).precomp u = (vc b).postcomp (qc b)) :
    ∃ h : A ⟶ B, GlobalChain.Hom.operation h = o ∧ GlobalChain.Hom.map h = φ ∧ h ≫ u' = u ∧
      h ≫ v' = v ∧ ∀ b, (vc' b).precomp h = vc b := by
  obtain ⟨t₀, ht₀⟩ := exists_isCarried (o := o) (φ := φ) (hp := hp) (ho := hu) hmu
    (wholeNode P.operation)
  obtain ⟨top, htop₀⟩ := exists_agree (le_wholeNode _) t₀
  have htop : ∀ e t, IsCarried u u' hu e t → Agree (le_wholeNode _) t top :=
    fun e t ht => (ht.agree (le_wholeNode e) ht₀).trans htop₀
  obtain ⟨h, rfl, rfl, htor⟩ := exists_torsor_of_cuts o φ hp top fun c hc => by
    rcases hcuts c hc with ⟨d, rfl⟩ | ⟨b, m, hms, hm, rfl⟩
    · obtain ⟨t, -, ht⟩ := exists_agree_of_part hmu htop (hv := hv) hmv sq sq'
        (wholeNode E.operation) (c := d) ⟨hq0 ▸ Set.subset_univ _, fun _ _ j _ =>
          hq0 ▸ Set.mem_univ j⟩
      exact ⟨t, ht⟩
    · obtain ⟨t, ht, -⟩ := exists_agree_of_colourPart hmu htop (hvc b) (hmc b) (sqc b) (sqc' b)
        (nc b) hms hm (hnc b) (le_of_punctured_univ hms (hnc b))
      exact ⟨t, ht⟩
  have htw : GlobalChain.Hom.torsor h (wholeNode B.operation) = top :=
    MapOver.ext ((GlobalChain.comp_restrict_self _ _).symm.trans htor)
  subst htw
  refine ⟨h, rfl, rfl, ?_, ?_, fun b => ?_⟩
  · refine globalHom_ext hu hmu ?_
    rw [← ht₀, ← torsor_eq_of_agree h _ t₀ htop₀]
    show (((GlobalChain.Hom.torsor u' _).hom ≫ _) ≫ _) ≫ _ = _
    simp only [Category.assoc, A.restrict_trans]
  · obtain ⟨t, ht, ht'⟩ := exists_agree_of_part hmu htop (hv := hv) hmv sq sq'
      (wholeNode E.operation) (c := wholeNode Q.operation) ⟨hq0 ▸ Set.subset_univ _, fun _ _ j _ =>
        hq0 ▸ Set.mem_univ j⟩
    refine globalHom_ext hv hmv ?_
    rw [← ht, ← torsor_eq_of_agree h _ t ht']
    show (((GlobalChain.Hom.torsor v' _).hom ≫ _) ≫ _) ≫ _ = _
    simp only [Category.assoc, A.restrict_trans]
  · refine CrossChain.ext' (hvc b) (hmc b) (fun n => ?_) fun n => ?_
    · exact base_comp_eq_of_map_eq ((vc' b).precomp h) (vc b) (hmc b) n
    · by_cases hn : n.support.Nonempty
      swap
      · have : IsEmpty (((B₀ b).chain.torsor n).tot).left := by
          have := isEmpty_functionsScheme (D := n.disc (B₀ b).chain.points) (by
            show ChainNode.pointsAt _ n.support = ∅
            rw [Set.not_nonempty_iff_eq_empty.1 hn]
            exact Finset.eq_empty_of_forall_notMem fun q hq => by
              obtain ⟨j, hj, -⟩ := (ChainNode.mem_pointsAt _).1 hq
              exact hj)
          exact Function.isEmpty ((B₀ b).chain.torsor n).proj.left.base
        exact Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)
      let m : ChainNode (B₀ b).chain.operation :=
        ⟨Set.univ, ∅, n.inputs, n.isHecke, Set.empty_subset _, n.inputs_subset, n.mem_of_precedes⟩
      have hmn : m ≤ n :=
        ⟨Set.subset_univ _, fun j hj => hj.elim, fun a ha => absurd Iff.rfl ha⟩
      obtain ⟨t, ht, ht'⟩ := exists_agree_of_colourPart hmu htop (hvc b) (hmc b) (sqc b) (sqc' b)
        (m := m) (nc b) rfl rfl (hnc b) (le_of_punctured_univ (n := m) rfl (hnc b))
      obtain rfl := torsor_eq_of_agree h _ t ht
      exact restriction_eq_of_le ((vc' b).precomp h) (vc b) (hvc b) (hmc b) hmn hn (by
        have hle := ((vc' b).operation.lift_precomp (GlobalChain.Hom.operation h)
          ((B₀ b).node m)).ge.trans (congrArg (fun f => CrossMap.lift f _) (hvc b)).le
        show (((vc' b).restriction m).torsor.hom ≫ _) ≫ _ ≫ _ = _
        rw [ht' hle]
        simp only [Category.assoc, A.restrict_trans]
        exact GlobalChain.comp_restrict_self _ _)

end LanglandsSpectral

end
