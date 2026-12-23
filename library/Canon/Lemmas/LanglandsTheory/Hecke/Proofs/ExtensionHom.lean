import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BottomModification
import Canon.Lemmas.LanglandsTheory.Hecke.NodeExtension
import Canon.LanglandsStatement.RootedGlobalChain

/-!
# Morphisms into chains that extend a part

Let a chain `W'` map to a chain `U'` by a node extension over an isomorphism of algebras.  A
morphism into `W'` is then the same as a morphism into `U'` through that map, together with maps
at the cuts outside the part that agree with it at some node.

## Main results

* `LanglandsTheory.Hecke.chainHom_eq_of_comp`: morphisms into an extension are determined by their
  composites.
* `LanglandsTheory.Hecke.exists_chainHom_of_comp`: they exist.
* `LanglandsTheory.Hecke.exists_rootedHom_of_comp`, `LanglandsTheory.Hecke.rootedHom_eq_of_comp`:
  the same for morphisms of chains with roots.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.ModuleOperation LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace LanglandsTheory.Hecke

section Inverse

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B} {P : SchemeTorsor G Y}
  {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y}

/-- The inverse of a map of torsors over an isomorphism. -/
def invOver [IsIso f] (m : MapOver f Q P) : MapOver (inv f) P Q :=
  m.lift (MapOver.idMap P (f := 𝟙 Y) rfl) (inv f) (IsIso.inv_hom_id f)

/-- It is a right inverse. -/
theorem hom_comp_invOver [IsIso f] (m : MapOver f Q P) : m.hom ≫ (invOver m).hom = 𝟙 _ := by
  have : IsIso m.hom := m.isPullback.isIso_fst_of_isIso
  rw [← cancel_mono m.hom, Category.assoc,
    show (invOver m).hom ≫ m.hom = 𝟙 _ from MapOver.lift_hom_fst _ _ _ _, Category.comp_id,
    Category.id_comp]

end Inverse

section Chains

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {W W' U U' : GlobalChain.{u, u + 1} X (hopfGroup k H)} (f : GlobalChain.Hom W U)
  (f' : GlobalChain.Hom W' U') [IsIso f'.map] (j : GlobalChain.Hom U U')
  (e : W.operation ⟶ W'.operation) (ψ : W.algebra ⟶ W'.algebra)

omit [IsAlgClosed k] in
/-- A restriction followed by its reverse is the identity. -/
theorem restrict_restrict_self (A : GlobalChain.{u, w} X (hopfGroup k H))
    {n n' : GlobalNode A.operation} (h : n ≤ n') (h' : n' ≤ n) :
    (A.restrict h).hom ≫ (A.restrict h').hom = 𝟙 _ :=
  (A.restrict_trans h' h).trans (A.restrict_refl n')

omit [IsAlgClosed k] in
/-- The map of parts of the curve to a lift lies over the map of algebras. -/
theorem liftDomain_ι {A B : GlobalChain.{u, w} X (hopfGroup k H)} (g : GlobalChain.Hom A B)
    (n : GlobalNode B.operation) :
    GlobalChain.liftDomain g.operation g.map g.points_eq n ≫
        domainι A.points (n.lift g.operation) =
      domainι B.points n ≫ X ◁ testHom g.map :=
  GlobalNode.domainHom_ι ..

omit [IsAlgClosed k] in
/-- Four successive restrictions after two maps make one. -/
theorem restrict_four (A : GlobalChain.{u, w} X (hopfGroup k H))
    {n n₁ n₂ n₃ n₄ : GlobalNode A.operation} {P Q : Over (Spec (CommRingCat.of k))} (a : P ⟶ Q)
    (b : Q ⟶ (A.torsor n).tot) (h₁ : n₁ ≤ n) (h₂ : n₂ ≤ n₁) (h₃ : n₃ ≤ n₂) (h₄ : n₄ ≤ n₃)
    (h₅ : n₄ ≤ n) :
    (a ≫ b ≫ (A.restrict h₁).hom ≫ (A.restrict h₂).hom ≫ (A.restrict h₃).hom) ≫
        (A.restrict h₄).hom =
      a ≫ b ≫ (A.restrict h₅).hom := by
  simp only [Category.assoc, A.restrict_trans]

omit [IsAlgClosed k] in
/-- Over an isomorphism the inclusion of the part of the curve of a node of a part, read at its
lift. -/
theorem inv_liftDomain_ι (N : GlobalNode U'.operation) :
    haveI := isIso_liftDomain f'.operation f'.map f'.points_eq N
    inv (GlobalChain.liftDomain f'.operation f'.map f'.points_eq N) ≫ domainι U'.points N =
      domainι W'.points (N.lift f'.operation) ≫ X ◁ testHom (inv f'.map) := by
  have := isIso_liftDomain f'.operation f'.map f'.points_eq N
  rw [IsIso.inv_comp_eq, ← Category.assoc, GlobalChain.liftDomain, GlobalNode.domainHom_ι,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp,
    IsIso.inv_hom_id]
  simp [testHom]

variable {e ψ} (hA : IsNodeExtension f'.operation)
  (hop : e ≫ f'.operation = f.operation ≫ j.operation)
  (hmap : ψ ≫ f'.map = f.map ≫ j.map)

omit [IsAlgClosed k] in
include hA hop hmap in
/-- The points of the extension come from those of the source. -/
theorem points_eq_of_comp (i : Fin W'.operation.tgt.size) :
    W'.points i = testHom ψ ≫ W.points (labelMap e i) := by
  obtain ⟨i', rfl⟩ := hA.label_bijective.2 i
  have h₁ : testHom f'.map ≫ W'.points (labelMap f'.operation i') =
      testHom f'.map ≫ testHom ψ ≫ W.points (labelMap e (labelMap f'.operation i')) := by
    rw [← f'.points_eq, j.points_eq, f.points_eq, ← Category.assoc, ← Category.assoc,
      ← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp, hmap]
    exact congrArg (fun o => _ ≫ W.points (labelMap o i')) hop.symm
  have : IsIso (testHom f'.map) :=
    inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map f'.map.op))
  exact (cancel_epi _).1 h₁

omit [IsAlgClosed k] [IsIso f'.map] in
include hop in
/-- The lifts of a node of the part along the two composites agree. -/
theorem lift_lift_eq (N : GlobalNode U'.operation) :
    (N.lift f'.operation).lift e = (N.lift j.operation).lift f.operation := by
  rw [← GlobalNode.lift_comp, hop, GlobalNode.lift_comp]

omit [IsAlgClosed k] in
include hmap in
/-- The parts of the curve along the transfer. -/
theorem transferDomain (hp : ∀ i, W'.points i = testHom ψ ≫ W.points (labelMap e i))
    (n : GlobalNode W'.operation) (N : GlobalNode U'.operation) (h : N.lift f'.operation ≤ n)
    (hn : n.lift e ≤ (N.lift j.operation).lift f.operation) :
    haveI := isIso_liftDomain f'.operation f'.map f'.points_eq N
    (((GlobalNode.restrictDomain W'.points h ≫
        inv (GlobalChain.liftDomain f'.operation f'.map f'.points_eq N)) ≫
      GlobalChain.liftDomain j.operation j.map j.points_eq N) ≫
      GlobalChain.liftDomain f.operation f.map f.points_eq (N.lift j.operation)) ≫
      GlobalNode.restrictDomain W.points hn = GlobalChain.liftDomain e ψ hp n := by
  have := isIso_liftDomain f'.operation f'.map f'.points_eq N
  refine graphsComplement.hom_ext ?_
  simp only [Category.assoc, restrictDomain_domainι]
  rw [liftDomain_ι, ← Category.assoc (GlobalChain.liftDomain j.operation _ _ _), liftDomain_ι,
    Category.assoc, ← Category.assoc (inv _), inv_liftDomain_ι f' N, Category.assoc,
    ← Category.assoc (GlobalNode.restrictDomain _ _), restrictDomain_domainι,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    ← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp, ← hmap, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]
  exact (GlobalNode.domainHom_ι ..).symm

/-- The bundle of the extension over a node of the part, sent to the source through the part. -/
def extensionTransferMap (hp : ∀ i, W'.points i = testHom ψ ≫ W.points (labelMap e i))
    (n : GlobalNode W'.operation) (N : GlobalNode U'.operation) (h : N.lift f'.operation ≤ n)
    (hn : n.lift e ≤ (N.lift j.operation).lift f.operation) :
    MapOver (GlobalChain.liftDomain e ψ hp n) (W'.torsor n) (W.torsor (n.lift e)) :=
  have := isIso_liftDomain f'.operation f'.map f'.points_eq N
  ((((W'.restrict h).comp (invOver (f'.torsor N))).comp (j.torsor N)).comp
    (f.torsor (N.lift j.operation))).compOver (W.restrict hn)
      (transferDomain f f' j hmap hp n N h hn)

/-- It extends the map of the part. -/
theorem extensionTransferMap_spec (hp : ∀ i, W'.points i = testHom ψ ≫ W.points (labelMap e i))
    (n : GlobalNode W'.operation) (N : GlobalNode U'.operation) (h : N.lift f'.operation ≤ n)
    (hn : n.lift e ≤ (N.lift j.operation).lift f.operation) (h' : n ≤ N.lift f'.operation) :
    ((f'.torsor N).hom ≫ (W'.restrict h').hom) ≫
      (extensionTransferMap f f' j hmap hp n N h hn).hom =
      ((j.torsor N).hom ≫ (f.torsor (N.lift j.operation)).hom) ≫ (W.restrict hn).hom := by
  have := isIso_liftDomain f'.operation f'.map f'.points_eq N
  show ((f'.torsor N).hom ≫ (W'.restrict h').hom) ≫
    ((((W'.restrict h).hom ≫ (invOver (f'.torsor N)).hom) ≫ (j.torsor N).hom) ≫
      (f.torsor (N.lift j.operation)).hom) ≫ (W.restrict hn).hom = _
  simp only [Category.assoc]
  rw [← Category.assoc (W'.restrict h').hom, restrict_restrict_self W' h' h, Category.id_comp,
    ← Category.assoc (f'.torsor N).hom, hom_comp_invOver, Category.id_comp]

omit [IsAlgClosed k] in
include hA in
/-- Maps on the extension that agree after its map to the part are equal. -/
theorem epi_torsor_restrict :
    Epi ((f'.torsor (wholeNode U'.operation)).hom ≫
      (W'.restrict (hA.le_lift_wholeNode (wholeNode W'.operation))).hom) := by
  have : IsIso (f'.torsor (wholeNode U'.operation)).hom :=
    isIso_torsor_hom (A := W') (B := U') f' (wholeNode U'.operation)
  have : IsIso (W'.restrict (hA.le_lift_wholeNode (wholeNode W'.operation))).hom :=
    ⟨(W'.restrict (le_wholeNode _)).hom, restrict_restrict_self _ _ _,
      restrict_restrict_self _ _ _⟩
  infer_instance

omit [IsAlgClosed k] [IsIso f'.map] in
include hA hop in
/-- The whole node over the source lies under that of the part. -/
theorem wholeNode_lift_le :
    (wholeNode W'.operation).lift e ≤
      ((wholeNode U'.operation).lift j.operation).lift f.operation :=
  (GlobalNode.lift_monotone e (hA.le_lift_wholeNode _)).trans_eq (lift_lift_eq f f' j hop _)

/-- The map at the node with all labels punctured. -/
def transferTop (hp : ∀ i, W'.points i = testHom ψ ≫ W.points (labelMap e i)) :
    MapOver (GlobalChain.liftDomain e ψ hp (wholeNode W'.operation))
      (W'.torsor (wholeNode W'.operation)) (W.torsor ((wholeNode W'.operation).lift e)) :=
  extensionTransferMap f f' j hmap hp _ (wholeNode U'.operation) (le_wholeNode _)
    (wholeNode_lift_le f f' j hA hop)

/-- A map at a node that agrees with the part at a node agrees with the map at the top. -/
theorem restrict_comp_of_compat (hp : ∀ i, W'.points i = testHom ψ ≫ W.points (labelMap e i))
    {c : GlobalNode W'.operation} {N' : GlobalNode U'.operation} (h : c ≤ N'.lift f'.operation)
    {N : GlobalNode U.operation} (hN : N ≤ N'.lift j.operation)
    (hD : c.lift e ≤ N.lift f.operation)
    (m : MapOver (GlobalChain.liftDomain e ψ hp c) (W'.torsor c) (W.torsor (c.lift e)))
    (hm : ((f'.torsor N').hom ≫ (W'.restrict h).hom) ≫ m.hom =
      ((j.torsor N').hom ≫ (U.restrict hN).hom) ≫ (f.torsor N).hom ≫ (W.restrict hD).hom) :
    (W'.restrict (le_wholeNode c)).hom ≫ m.hom =
      (transferTop f f' j hA hop hmap hp).hom ≫
        (W.restrict (GlobalNode.lift_monotone e (le_wholeNode c))).hom := by
  have := epi_torsor_restrict f' hA
  have hP := GlobalNode.lift_monotone f'.operation (le_wholeNode N')
  rw [← cancel_epi ((f'.torsor (wholeNode U'.operation)).hom ≫
    (W'.restrict (hA.le_lift_wholeNode (wholeNode W'.operation))).hom)]
  rw [← Category.assoc _ (transferTop f f' j hA hop hmap hp).hom, transferTop,
    extensionTransferMap_spec f f' j hmap hp _ _ (le_wholeNode _) _ (hA.le_lift_wholeNode _)]
  rw [← Category.assoc, Category.assoc _ _ (W'.restrict (le_wholeNode c)).hom, W'.restrict_trans,
    ← W'.restrict_trans h hP, ← Category.assoc (f'.torsor (wholeNode U'.operation)).hom,
    ← f'.naturality (le_wholeNode N')]
  simp only [Category.assoc] at hm ⊢
  rw [hm, ← Category.assoc (U'.restrict _).hom, j.naturality (le_wholeNode N'), Category.assoc,
    ← Category.assoc (U.restrict _).hom (U.restrict hN).hom, U.restrict_trans,
    ← Category.assoc (U.restrict _).hom, f.naturality, Category.assoc, W.restrict_trans,
    W.restrict_trans]

include hA in
/-- **A morphism into an extension is determined by its composite.** -/
theorem chainHom_eq_of_comp {h h' : GlobalChain.Hom W W'} (ho : h.operation = h'.operation)
    (hm : h.map = h'.map) (hc : GlobalChain.Hom.comp h f' = GlobalChain.Hom.comp h' f') :
    h = h' := by
  obtain ⟨o, φ, hp, t, hn⟩ := h
  obtain ⟨o', φ', hp', t', hn'⟩ := h'
  dsimp only at ho hm
  subst ho hm
  refine globalHom_ext rfl rfl ((GlobalChain.comp_restrict_self _ _).trans ?_)
  let P := (wholeNode U'.operation).lift f'.operation
  have key : ∀ g : GlobalChain.Hom W W', (W'.restrict (le_wholeNode P)).hom ≫ (g.torsor P).hom =
      (g.torsor (wholeNode W'.operation)).hom ≫
        (W.restrict (GlobalNode.lift_monotone g.operation (le_wholeNode P))).hom :=
    fun g => g.naturality (le_wholeNode P)
  have hT : ((f'.torsor (wholeNode U'.operation)).hom ≫ (t P).hom) =
      ((f'.torsor (wholeNode U'.operation)).hom ≫ (t' P).hom) := by
    have : IsIso (W.restrict (GlobalNode.lift_comp o f'.operation
        (wholeNode U'.operation)).le).hom :=
      ⟨(W.restrict (GlobalNode.lift_comp o f'.operation (wholeNode U'.operation)).ge).hom,
        restrict_restrict_self _ _ _, restrict_restrict_self _ _ _⟩
    refine (cancel_mono (W.restrict (GlobalNode.lift_comp o f'.operation
      (wholeNode U'.operation)).le).hom).1 ?_
    exact eq_of_heq (congr_arg_heq (fun g : GlobalChain.Hom W U' =>
      (g.torsor (wholeNode U'.operation)).hom) hc)
  have := isIso_torsor_hom (A := W') (B := U') f' (wholeNode U'.operation)
  have hP : (t P).hom = (t' P).hom := (cancel_epi _).1 hT
  have : IsIso (W.restrict (GlobalNode.lift_monotone o (le_wholeNode P))).hom :=
    ⟨(W.restrict (GlobalNode.lift_monotone o (hA.le_lift_wholeNode (wholeNode W'.operation)))).hom,
      restrict_restrict_self _ _ _, restrict_restrict_self _ _ _⟩
  refine (cancel_mono (W.restrict (GlobalNode.lift_monotone o (le_wholeNode P))).hom).1 ?_
  exact (key ⟨o, φ, hp, t, hn⟩).symm.trans
    ((congrArg (_ ≫ ·) hP).trans (key ⟨o, φ, hp', t', hn'⟩))

include hA hop hmap in
/-- **A morphism into an extension from its composite**, given at the cuts outside the part. -/
theorem exists_chainHom_of_comp
    (hout : ∀ c : GlobalCut W'.operation, (∀ m : GlobalNode U'.operation,
      m.lift f'.operation ≠ c.1) →
      ∀ hp, ∃ (N' : GlobalNode U'.operation) (h : c.1 ≤ N'.lift f'.operation)
        (N : GlobalNode U.operation) (hN : N ≤ N'.lift j.operation)
        (hD : c.1.lift e ≤ N.lift f.operation)
        (m : MapOver (GlobalChain.liftDomain e ψ hp c.1) (W'.torsor c.1) (W.torsor (c.1.lift e))),
        ((f'.torsor N').hom ≫ (W'.restrict h).hom) ≫ m.hom =
          ((j.torsor N').hom ≫ (U.restrict hN).hom) ≫ (f.torsor N).hom ≫ (W.restrict hD).hom) :
    ∃ h : GlobalChain.Hom W W', h.operation = e ∧ h.map = ψ ∧
      GlobalChain.Hom.comp h f' = GlobalChain.Hom.comp f j := by
  have hp := points_eq_of_comp f f' j hA hop hmap
  have hc : ∀ c : GlobalNode W'.operation, c.punctured = ∅ →
      ∃ m : MapOver (GlobalChain.liftDomain e ψ hp c) (W'.torsor c) (W.torsor (c.lift e)),
        (W'.restrict (le_wholeNode c)).hom ≫ m.hom =
          (transferTop f f' j hA hop hmap hp).hom ≫
            (W.restrict (GlobalNode.lift_monotone e (le_wholeNode c))).hom := by
    intro c hc
    by_cases him : ∃ m : GlobalNode U'.operation, m.lift f'.operation = c
    · obtain ⟨N', rfl⟩ := him
      have hn := (lift_lift_eq f f' j hop N').le
      refine ⟨extensionTransferMap f f' j hmap hp _ N' le_rfl hn,
        restrict_comp_of_compat f f' j hA hop hmap hp le_rfl (le_refl (N'.lift j.operation)) hn _
          ?_⟩
      rw [extensionTransferMap_spec f f' j hmap hp _ N' le_rfl hn le_rfl, U.restrict_refl,
        Category.comp_id, Category.assoc]
    · rw [not_exists] at him
      obtain ⟨N', h, N, hN, hD, m, hm⟩ := hout ⟨c, hc⟩ him hp
      exact ⟨m, restrict_comp_of_compat f f' j hA hop hmap hp h hN hD m hm⟩
  obtain ⟨h, ho, hψ, ht⟩ := exists_torsor_of_cuts e ψ hp (transferTop f f' j hA hop hmap hp) hc
  refine ⟨h, ho, hψ, ?_⟩
  obtain ⟨o, φ, hp', t, hn⟩ := h
  dsimp only at ho hψ
  subst ho hψ
  have ht' : (t (wholeNode W'.operation)).hom = (transferTop f f' j hA hop hmap hp).hom :=
    (GlobalChain.comp_restrict_self _ _).symm.trans ht
  refine globalHom_ext hop hmap ?_
  rw [comp_torsor_hom, comp_torsor_hom]
  have hnat := hn (le_wholeNode ((wholeNode U'.operation).lift f'.operation))
  have hspec : ((f'.torsor (wholeNode U'.operation)).hom ≫
      (W'.restrict (hA.le_lift_wholeNode (wholeNode W'.operation))).hom) ≫
        (transferTop f f' j hA hop hmap hp).hom = _ :=
    extensionTransferMap_spec f f' j hmap hp _ (wholeNode U'.operation) (le_wholeNode _)
      (wholeNode_lift_le f f' j hA hop) (hA.le_lift_wholeNode _)
  rw [← ht'] at hspec
  have e₁ : (t ((wholeNode U'.operation).lift f'.operation)).hom =
      (W'.restrict (hA.le_lift_wholeNode (wholeNode W'.operation))).hom ≫
        (t (wholeNode W'.operation)).hom ≫
          (W.restrict (GlobalNode.lift_monotone o (le_wholeNode _))).hom := by
    rw [← hnat, ← Category.assoc, restrict_restrict_self, Category.id_comp]
  rw [e₁]
  simp only [Category.assoc] at hspec ⊢
  rw [reassoc_of% hspec]
  exact restrict_four W _ _ _ _ _ _ _

end Chains

section Bundles

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {W W' U U' : GlobalChain.{u, u + 1} X (hopfGroup k H)} (f : GlobalChain.Hom W U)
  (f' : GlobalChain.Hom W' U') [IsIso f'.map] (j : GlobalChain.Hom U U')

/-- **Maps out of the bundle at a cut are determined at a node of an extended part.** -/
theorem bunHom_ext_of_sourceMap {c : GlobalCut W'.operation}
    {C : BunPoint X (hopfGroup k H)} (μ μ' : C ⟶ W'.cutBundle c.1 c.2)
    (hm : BunPoint.Hom.map μ = BunPoint.Hom.map μ') (N : GlobalNode U'.operation)
    (h : c.1 ≤ N.lift f'.operation)
    (he : (sourceMap f' c N h).hom ≫ (BunPoint.Hom.torsor μ).hom =
      (sourceMap f' c N h).hom ≫ (BunPoint.Hom.torsor μ').hom) : μ = μ' := by
  obtain ⟨φ, t⟩ := μ
  obtain ⟨φ', t'⟩ := μ'
  dsimp only at hm
  subst hm
  refine BunPoint.Hom.ext rfl ?_
  have := isIso_torsor_hom (A := W') (B := U') f' N
  have hι := GlobalNode.isIso_ι W'.points c.2
  have : IsIso (cutι W' c) := hι
  have : IsIso (toCutBundle W' c).hom := (toCutBundle W' c).isPullback.isIso_fst_of_isIso
  have key : (toCutBundle W' c).comp t = (toCutBundle W' c).comp t' := by
    refine mapOver_eq_of_restrictDomain W'.points h (W'.restrict h) ?_
    rw [comp_hom, comp_hom, ← cancel_epi (f'.torsor N).hom]
    simp only [sourceMap_hom, Category.assoc] at he
    exact he
  exact (cancel_epi (toCutBundle W' c).hom).1 (congrArg MapOver.hom key)

variable {e : W.operation ⟶ W'.operation} {ψ : W.algebra ⟶ W'.algebra}

omit [IsAlgClosed k] [IsIso f'.map] in
/-- The inverse of the inclusion of the part of the curve of a cut, from the curve of its bundle. -/
abbrev cutInv (A : GlobalChain.{u, u + 1} X (hopfGroup k H)) (d : GlobalCut A.operation) :
    X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op (A.cutBundle d.1 d.2).algebra) ⟶
      d.1.domain A.points :=
  d.1.wholeCurve A.points d.2

/-- The projection of the bundle at a cut to the bundle at its node. -/
def cutFst (A : GlobalChain.{u, u + 1} X (hopfGroup k H)) (d : GlobalCut A.operation) :
    MapOver (cutInv A d) (A.cutBundle d.1 d.2).torsor (A.torsor d.1) :=
  MapOver.ofPullback (A.torsor d.1) (d.1.wholeCurve A.points d.2)

omit [IsAlgClosed k] in
/-- It is inverse to the inclusion. -/
theorem toCutBundle_cutFst (A : GlobalChain.{u, u + 1} X (hopfGroup k H))
    (d : GlobalCut A.operation) : (toCutBundle A d).hom ≫ (cutFst A d).hom = 𝟙 _ :=
  toCutBundle_hom_fst A d

omit [IsAlgClosed k] in
/-- A map of bundles at a cut gives one from the node of the cut. -/
theorem exists_mapAt {c : GlobalCut W'.operation} {D : GlobalCut W.operation}
    (μ : W.cutBundle D.1 D.2 ⟶ W'.cutBundle c.1 c.2)
    {L : c.1.domain W'.points ⟶ D.1.domain W.points}
    (hL : (cutι W' c ≫ X ◁ (algSpec (CommRingCat.of k)).map (BunPoint.Hom.map μ).op) ≫
      cutInv W D = L) :
    ∃ m : MapOver L (W'.torsor c.1) (W.torsor D.1),
      m.hom = ((toCutBundle W' c).hom ≫ (BunPoint.Hom.torsor μ).hom) ≫ (cutFst W D).hom :=
  ⟨((toCutBundle W' c).comp (BunPoint.Hom.torsor μ)).compOver (cutFst W D) hL,
    by rw [compOver_hom, comp_hom]⟩

omit [IsAlgClosed k] [IsIso f'.map] in
/-- A map of bundles at a cut outside the part gives one at its node. -/
theorem exists_mapAt_comp {c : GlobalCut W'.operation} {D : GlobalCut W.operation}
    (μ : W.cutBundle D.1 D.2 ⟶ W'.cutBundle c.1 c.2)
    {L : c.1.domain W'.points ⟶ D.1.domain W.points}
    (hL : L ≫ domainι W.points D.1 =
      domainι W'.points c.1 ≫ X ◁ testHom (BunPoint.Hom.map μ))
    {N' : GlobalNode U'.operation} (h : c.1 ≤ N'.lift f'.operation) {N : GlobalNode U.operation}
    (hN : N ≤ N'.lift j.operation) (hD : D.1 ≤ N.lift f.operation)
    (he : (sourceMap f' c N' h).hom ≫ (BunPoint.Hom.torsor μ).hom =
      (nodeMap j N N' hN).hom ≫ (sourceMap f D N hD).hom) :
    ∃ m : MapOver L (W'.torsor c.1) (W.torsor D.1),
      ((f'.torsor N').hom ≫ (W'.restrict h).hom) ≫ m.hom =
        ((j.torsor N').hom ≫ (U.restrict hN).hom) ≫ (f.torsor N).hom ≫ (W.restrict hD).hom := by
  obtain ⟨m, hm⟩ := exists_mapAt (c := c) (D := D) μ (L := L) (graphsComplement.hom_ext (by
    rw [Category.assoc, GlobalNode.wholeCurve_ι, Category.comp_id]
    exact hL.symm))
  refine ⟨m, ?_⟩
  have h₂ := congrArg (· ≫ (cutFst W D).hom) he
  rw [sourceMap_hom, sourceMap_hom, nodeMap, compOver_hom, Category.assoc _ _ (cutFst W D).hom,
    Category.assoc (_ ≫ _) (toCutBundle W' c).hom, Category.assoc _ _ (cutFst W D).hom,
    Category.assoc _ (toCutBundle W D).hom, toCutBundle_cutFst, Category.comp_id] at h₂
  rw [hm]
  refine Eq.trans ?_ h₂
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _))

omit [IsAlgClosed k] [IsIso f'.map] in
/-- The same, read at any node equal to the cut. -/
theorem exists_mapAt_of_bunHom {c : GlobalCut W'.operation} {D : GlobalCut W.operation}
    {n : GlobalNode W.operation} (hn : D.1 = n) (μ : W.cutBundle D.1 D.2 ⟶ W'.cutBundle c.1 c.2)
    {L : c.1.domain W'.points ⟶ n.domain W.points}
    (hL : L ≫ domainι W.points n = domainι W'.points c.1 ≫ X ◁ testHom (BunPoint.Hom.map μ))
    {N' : GlobalNode U'.operation} (h : c.1 ≤ N'.lift f'.operation) {N : GlobalNode U.operation}
    (hN : N ≤ N'.lift j.operation) (hD : D.1 ≤ N.lift f.operation)
    (he : (sourceMap f' c N' h).hom ≫ (BunPoint.Hom.torsor μ).hom =
      (nodeMap j N N' hN).hom ≫ (sourceMap f D N hD).hom) :
    ∃ m : MapOver L (W'.torsor c.1) (W.torsor n),
      ((f'.torsor N').hom ≫ (W'.restrict h).hom) ≫ m.hom =
        ((j.torsor N').hom ≫ (U.restrict hN).hom) ≫ (f.torsor N).hom ≫
          (W.restrict (n := n) (n' := N.lift f.operation) (hn ▸ hD)).hom := by
  subst hn
  exact exists_mapAt_comp f f' j μ hL h hN hD he

/-- A map of bundles that agrees with a morphism into the extension at a node of the part is its
map of bundles at the cut. -/
theorem eq_cutMap_of_sourceMap (g : GlobalChain.Hom W W')
    (hg : GlobalChain.Hom.comp g f' = GlobalChain.Hom.comp f j) {c : GlobalCut W'.operation}
    {D : GlobalCut W.operation} (hD₀ : D.1 ≤ c.1.lift g.operation)
    (μ : W.cutBundle D.1 D.2 ⟶ W'.cutBundle c.1 c.2) (hμ : BunPoint.Hom.map μ = g.map)
    {N' : GlobalNode U'.operation} (h : c.1 ≤ N'.lift f'.operation) {N : GlobalNode U.operation}
    (hN : N ≤ N'.lift j.operation) (hD : D.1 ≤ N.lift f.operation)
    (he : (sourceMap f' c N' h).hom ≫ (BunPoint.Hom.torsor μ).hom =
      (nodeMap j N N' hN).hom ≫ (sourceMap f D N hD).hom) :
    μ = GlobalChain.cutMap g hD₀ := by
  have h₀ : D.1 ≤ N'.lift (GlobalChain.Hom.comp g f').operation :=
    hD₀.trans ((GlobalNode.lift_monotone g.operation h).trans (GlobalNode.lift_comp _ _ _).ge)
  have h₁ : D.1 ≤ N'.lift (GlobalChain.Hom.comp f j).operation := hg ▸ h₀
  exact bunHom_ext_of_sourceMap f' μ _ hμ N' h (he.trans
    ((nodeMap_sourceMap f j D N N' hN hD h₁).trans
      ((sourceMap_congr hg.symm D N' h₁ h₀).trans
        (sourceMap_cutMap g f' D c hD₀ N' h h₀).symm)))

end Bundles

section Roots

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {W W' U U' : RootedGlobalChain.{u, u + 1} L} (f : RootedGlobalChain.Hom W U)
  (f' : RootedGlobalChain.Hom W' U') [IsIso f'.chain.map]

/-- The map of bundles at the cuts of a map of roots. -/
abbrev pointHom {A B : RootedGlobalChain.{u, u + 1} L} {D : GlobalCut A.chain.operation}
    {c : GlobalCut B.chain.operation} (m : A.rootPoint D ⟶ B.rootPoint c) :
    A.chain.cutBundle D.1 D.2 ⟶ B.chain.cutBundle c.1 c.2 :=
  SquareRootPoint.Hom.point m

omit [IsAlgClosed k] in
/-- A map of square roots over an isomorphism of algebras is an isomorphism. -/
theorem isIso_root {D : GlobalCut W'.chain.operation} {c : GlobalCut U'.chain.operation}
    (h : D = c.lift f'.chain.operation) : IsIso (f'.root h) := by
  have := SquareRootPoint.isStronglyCocartesian (f'.root h)
  have : IsIso ((SquareRootPoint.base L).map (f'.root h)) := by
    change IsIso ((bunStack X (hopfGroup k H)).p.map (f'.root h).point)
    rw [f'.root_point]
    exact inferInstanceAs (IsIso f'.chain.map)
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (SquareRootPoint.base L)
    ((SquareRootPoint.base L).map (f'.root h)) (f'.root h)

variable (hA : IsNodeExtension f'.chain.operation)

include hA in
/-- **A morphism with roots into an extension is determined** by its composite and its roots
outside the part. -/
theorem rootedHom_eq_of_comp {h h' : RootedGlobalChain.Hom W W'}
    (ho : h.chain.operation = h'.chain.operation) (hm : h.chain.map = h'.chain.map)
    (hc : RootedGlobalChain.Hom.comp h f' = RootedGlobalChain.Hom.comp h' f')
    (hr : ∀ (c : GlobalCut W'.chain.operation),
      (∀ m : GlobalNode U'.chain.operation, m.lift f'.chain.operation ≠ c.1) →
      ∀ {D : GlobalCut W.chain.operation} (e₁ : D = c.lift h.chain.operation)
        (e₂ : D = c.lift h'.chain.operation), h.root e₁ = h'.root e₂) : h = h' := by
  refine RootedGlobalChain.Hom.ext'
    (chainHom_eq_of_comp f'.chain hA ho hm (congrArg RootedGlobalChain.Hom.chain hc))
    fun {D c} e₁ e₂ => congrArg SquareRootPoint.Hom.root ?_
  rcases hA.exists_cut_lift_or_start c with ⟨c', rfl⟩ | ⟨-, hout⟩
  · have := isIso_root f' (D := c'.lift f'.chain.operation) (c := c') rfl
    rw [← cancel_mono (f'.root (D := c'.lift f'.chain.operation) (c := c') rfl)]
    have E₁ : D = c'.lift (RootedGlobalChain.Hom.comp h f').chain.operation :=
      e₁.trans (Subtype.ext (c'.1.lift_comp h.chain.operation f'.chain.operation).symm)
    have E₂ : D = c'.lift (RootedGlobalChain.Hom.comp h' f').chain.operation :=
      e₂.trans (Subtype.ext (c'.1.lift_comp h'.chain.operation f'.chain.operation).symm)
    rw [← RootedGlobalChain.Hom.comp_root h f' E₁ e₁ rfl,
      ← RootedGlobalChain.Hom.comp_root h' f' E₂ e₂ rfl]
    have aux : ∀ (a b : RootedGlobalChain.Hom W U') (hab : a = b)
        (ha : D = c'.lift a.chain.operation) (hb : D = c'.lift b.chain.operation),
        a.root ha = b.root hb := by
      rintro a b rfl ha hb
      rfl
    exact aux _ _ hc E₁ E₂
  · exact hr c hout e₁ e₂

omit [IsAlgClosed k] in
/-- A map of bundles read along equal morphisms. -/
theorem cutMap_congr {A B : GlobalChain.{u, u + 1} X (hopfGroup k H)} {a b : GlobalChain.Hom A B}
    (e : a = b) {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (ha : D.1 ≤ c.1.lift a.operation) (hb : D.1 ≤ c.1.lift b.operation) :
    GlobalChain.cutMap a ha = GlobalChain.cutMap b hb := by
  subst e
  rfl

omit [IsAlgClosed k] in
/-- At a cut of the part the map of roots of a lift is forced. -/
theorem exists_root_of_comp (g : GlobalChain.Hom W.chain W'.chain)
    (q : RootedGlobalChain.Hom W U') (hg : GlobalChain.Hom.comp g f'.chain = q.chain)
    {c' : GlobalCut U'.chain.operation} {D : GlobalCut W.chain.operation}
    (hD : D.1 ≤ (c'.lift f'.chain.operation).1.lift g.operation)
    (E : D = c'.lift q.chain.operation) :
    ∃ r : W.rootPoint D ⟶ W'.rootPoint (c'.lift f'.chain.operation),
      r.point = GlobalChain.cutMap g hD ∧
        r ≫ f'.root (D := c'.lift f'.chain.operation) (c := c') rfl = q.root E := by
  have := isIso_root f' (D := c'.lift f'.chain.operation) (c := c') rfl
  refine ⟨q.root E ≫ inv (f'.root (D := c'.lift f'.chain.operation) (c := c') rfl), ?_,
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))⟩
  have h' : D.1 ≤ c'.1.lift (GlobalChain.Hom.comp g f'.chain).operation :=
    hD.trans (GlobalNode.lift_comp g.operation f'.chain.operation c'.1).ge
  refine (SquareRootPoint.comp_point _ _).trans ((congrArg (· ≫ _) ((q.root_point E).trans
    ((cutMap_congr hg.symm _ h').trans
      (GlobalChain.cutMap_comp g f'.chain h' hD (le_refl _))))).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
  refine Eq.trans (congrArg (· ≫ _)
    (f'.root_point (D := c'.lift f'.chain.operation) (c := c') rfl).symm) ?_
  exact (SquareRootPoint.comp_point _ _).symm.trans
    ((congrArg SquareRootPoint.Hom.point (IsIso.hom_inv_id _)).trans (SquareRootPoint.id_point _))

variable (j : RootedGlobalChain.Hom U U') (e : W.chain.operation ⟶ W'.chain.operation)
  (ψ : W.chain.algebra ⟶ W'.chain.algebra)
  (hop : e ≫ f'.chain.operation = f.chain.operation ≫ j.chain.operation)
  (hmap : ψ ≫ f'.chain.map = f.chain.map ≫ j.chain.map)

include hA hop hmap in
/-- **A morphism with roots into an extension from its composite** and maps of roots at the cuts
outside the part that agree with it at a node. -/
theorem exists_rootedHom_of_comp
    (μ : ∀ c : GlobalCut W'.chain.operation,
      (∀ m : GlobalNode U'.chain.operation, m.lift f'.chain.operation ≠ c.1) →
        (W.rootPoint (c.lift e) ⟶ W'.rootPoint c))
    (hμmap : ∀ c hc, BunPoint.Hom.map (pointHom (μ c hc)) = ψ)
    (hμ : ∀ c hc, ∃ (N' : GlobalNode U'.chain.operation)
      (h : c.1 ≤ N'.lift f'.chain.operation) (N : GlobalNode U.chain.operation)
      (hN : N ≤ N'.lift j.chain.operation) (hD : (c.lift e).1 ≤ N.lift f.chain.operation),
      (sourceMap f'.chain c N' h).hom ≫ (BunPoint.Hom.torsor (pointHom (μ c hc))).hom =
        (nodeMap j.chain N N' hN).hom ≫ (sourceMap f.chain (c.lift e) N hD).hom) :
    ∃ (h : RootedGlobalChain.Hom W W') (ho : h.chain.operation = e), h.chain.map = ψ ∧
      RootedGlobalChain.Hom.comp h f' = RootedGlobalChain.Hom.comp f j ∧
      ∀ c hc, h.root (D := c.lift e) (c := c) (by rw [ho]) = μ c hc := by
  obtain ⟨g, ho, hψ, hg⟩ := exists_chainHom_of_comp f.chain f'.chain j.chain hA hop hmap
    fun c hc hp => by
      obtain ⟨N', h, N, hN, hD, he⟩ := hμ c hc
      exact ⟨N', h, N, hN, hD,
        exists_mapAt_of_bunHom f.chain f'.chain j.chain (n := c.1.lift e) rfl (pointHom (μ c hc))
          (L := GlobalChain.liftDomain e ψ hp c.1)
          (by rw [hμmap c hc]; exact GlobalNode.domainHom_ι ..) h hN hD he⟩
  subst ho hψ
  have key : ∀ c : GlobalCut W'.chain.operation,
      ∃ r : W.rootPoint (c.lift g.operation) ⟶ W'.rootPoint c,
        r.point = GlobalChain.cutMap g (le_refl (c.1.lift g.operation)) ∧
        (∀ (c' : GlobalCut U'.chain.operation) (e₁ : c = c'.lift f'.chain.operation)
          (E : c.lift g.operation = c'.lift (RootedGlobalChain.Hom.comp f j).chain.operation),
          r ≫ f'.root e₁ = (RootedGlobalChain.Hom.comp f j).root E) ∧
        ∀ hc, r = μ c hc := by
    intro c
    by_cases him : ∃ m : GlobalNode U'.chain.operation, m.lift f'.chain.operation = c.1
    · obtain ⟨m, hm⟩ := him
      have hmp : m.punctured = ∅ :=
        Set.image_eq_empty.1 ((congrArg GlobalNode.punctured hm).trans c.2)
      obtain rfl : c = GlobalCut.lift f'.chain.operation ⟨m, hmp⟩ := Subtype.ext hm.symm
      let c' : GlobalCut U'.chain.operation := ⟨m, hmp⟩
      have E : (c'.lift f'.chain.operation).lift g.operation =
          c'.lift (RootedGlobalChain.Hom.comp f j).chain.operation :=
        Subtype.ext ((GlobalNode.lift_comp _ _ _).symm.trans
          (congrArg (fun o => GlobalNode.lift o m) hop))
      obtain ⟨r, hr₁, hr₂⟩ :=
        exists_root_of_comp f' g (RootedGlobalChain.Hom.comp f j) hg (c' := c') le_rfl E
      refine ⟨r, hr₁, fun c'' e₁ E' => ?_, fun hc => absurd rfl (hc m)⟩
      obtain rfl : c'' = c' := hA.cut_lift_injective e₁.symm
      exact hr₂
    · rw [not_exists] at him
      refine ⟨μ c him, ?_, fun c' e₁ => absurd (congrArg Subtype.val e₁).symm (him c'.1),
        fun _ => rfl⟩
      obtain ⟨N', h, N, hN, hD, he⟩ := hμ c him
      exact eq_cutMap_of_sourceMap f.chain f'.chain j.chain g hg
        (D := c.lift g.operation) (le_refl _)
        (pointHom (μ c him)) (hμmap c him) h hN hD he
  choose r hrp hrc hrμ using key
  refine ⟨⟨g, fun {D c} hD => RootedGlobalChain.castPoint hD ≫ r c, ?_⟩, rfl, rfl, ?_,
    fun c hc => ?_⟩
  · intro D c hD
    subst hD
    exact (SquareRootPoint.comp_point _ _).trans ((Category.id_comp _).trans (hrp c))
  · refine RootedGlobalChain.Hom.ext' hg fun {D c'} h₁ h₂ => congrArg SquareRootPoint.Hom.root ?_
    have h₃ : D = (c'.lift f'.chain.operation).lift g.operation :=
      h₁.trans (Subtype.ext (c'.1.lift_comp g.operation f'.chain.operation))
    rw [RootedGlobalChain.Hom.comp_root _ f' h₁ h₃ rfl]
    subst h₃
    exact (congrArg (· ≫ _) (Category.id_comp _)).trans (hrc _ c' rfl h₂)
  · show RootedGlobalChain.castPoint (A := W) (rfl : c.lift g.operation = c.lift g.operation) ≫
      r c = μ c hc
    rw [hrμ c hc]
    exact Category.id_comp _

end Roots

end LanglandsTheory.Hecke

end
