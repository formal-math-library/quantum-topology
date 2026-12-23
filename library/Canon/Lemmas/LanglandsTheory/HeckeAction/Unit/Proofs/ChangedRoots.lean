import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ChangedMaps

/-!
# Maps of chains with one cut from the maps read

A chain whose cuts agree receives a map from its reading with all modifications made, read again.
Between chains with roots that have one cut, a map of the chains read over other operations with
a map of roots at one cut is that of exactly one map.  A chain read without colours has trivial
modification.

See more: Gaitsgory's outline for GL(2), the unit of the spherical category.

## Main results

* `LanglandsTheory.existsUnique_changedMap`
* `LanglandsTheory.exists_hom_changed_allActed`
* `LanglandsTheory.hasTrivialModification_changedGlobalChain`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

/-- An identification of operations keeps labels. -/
theorem labelMap_eqToHom {ρ σ : ModuleOperation.{u + 1}} (e : ρ = σ) (j : Fin σ.tgt.size) :
    (ModuleOperation.labelMap (eqToHom e) j : ℕ) = j := by
  subst e
  rfl

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {sA sB : HeckeActionOperad.{u + 1}} {tA tB : FactorisationOperad.{u + 1}}
  {vA vB : MarkedFin.{u + 1} Unit}

omit [IsAlgClosed k] in
/-- **A chain read without colours has trivial modification.** -/
theorem hasTrivialModification_changedGlobalChain (A : GlobalChain.{u, u + 1} X (hopfGroup k H))
    {hA : sA ⟶ ⟨tA, vA, A.operation.tgt.size⟩}
    (e : ModuleOperation.actingInputs A.operation = ∅) :
    UnitLocus.HasTrivialModification (changedGlobalChain A (NodeReading.idle e hA)) := by
  have key : ∀ (c₀ c₁ u : GlobalNode (⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩ :
      ModuleOperation.{u + 1})) (h₀ : c₀ ≤ u) (h₁ : c₁ ≤ u) (hc₁ : c₁.punctured = ∅),
      c₀.punctured = ∅ →
        UnitLocus.CutsAgree (changedGlobalChain A (NodeReading.idle e hA)) h₀ h₁ hc₁ := by
    intro c₀ c₁ u h₀ h₁ hc₁ hc₀
    have he : (NodeReading.idle e hA).node c₁ = (NodeReading.idle e hA).node c₀ :=
      GlobalNode.ext rfl (hc₁.trans hc₀.symm)
    have hb : GlobalNode.restrictDomain A.points he.le ≍
        UnitLocus.cutsHom (ρ := ⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩) A.points c₀ hc₁ := by
      refine heq_of_eq (graphsComplement.hom_ext ?_)
      exact (GlobalNode.domainHom_ι A.points _ _ _ _).trans (GlobalNode.domainHom_ι
        (ρ := ⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩) A.points c₁ c₀ _ _).symm
    let t : SchemeTorsor.MapOver
        (UnitLocus.cutsHom (ρ := ⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩) A.points c₀ hc₁)
        (changedTorsor A (NodeReading.idle e hA) c₀) (changedTorsor A (NodeReading.idle e hA) c₁) :=
      { hom := show (A.torsor ((NodeReading.idle e hA).node c₀)).tot ⟶
            (A.torsor ((NodeReading.idle e hA).node c₁)).tot from (A.restrict he.le).hom
        isPullback := GlobalChain.isPullback_of_eq (eq_of_heq hb) (A.restrict he.le).isPullback
        act_hom := (A.restrict he.le).act_hom }
    have ht : (A.restrict ((NodeReading.idle e hA).node_mono h₀)).hom ≫
        (A.restrict he.le).hom = (A.restrict ((NodeReading.idle e hA).node_mono h₁)).hom :=
      A.restrict_trans _ _
    refine ⟨t, ?_⟩
    unfold changedGlobalChain changedRestrict changedTorsor
    exact ht
  exact key (GlobalCut.start (changedGlobalChain A (NodeReading.idle e hA)).operation).1
    (UnitLocus.endCut (changedGlobalChain A (NodeReading.idle e hA)).operation).1
    (wholeNode (changedGlobalChain A (NodeReading.idle e hA)).operation) (le_wholeNode _)
    (le_wholeNode _) (UnitLocus.endCut _).2 (GlobalCut.start _).2

/-- A chain whose cuts agree receives a map from its reading with all modifications made, read
again, and its root at the last cut maps back over the inverse. -/
theorem exists_hom_changed_allActed {L : StackLine (bunStack X (hopfGroup k H))}
    (B : RootedGlobalChain.{u, u + 1} L)
    (hA : sA ⟶ ⟨tA, vA, B.chain.operation.tgt.size⟩)
    {h : B.chain.operation.src ⟶ B.chain.operation.tgt}
    (r : NodeReading (⟨sA, ⟨tA, vA, B.chain.operation.tgt.size⟩, hA⟩ : ModuleOperation.{u + 1}) h)
    (e : h = B.chain.operation.hom)
    (hagree : ∀ c : GlobalCut B.chain.operation, UnitLocus.CutsAgree B.chain (le_wholeNode c.1)
      (le_wholeNode (UnitLocus.endCut B.chain.operation).1)
      (UnitLocus.endCut B.chain.operation).2) :
    ∃ ψ : GlobalChain.Hom (changedGlobalChain
        (changedGlobalChain B.chain (NodeReading.allActed B.chain.operation hA)) r) B.chain,
      ψ.operation = eqToHom
          (congrArg (ModuleOperation.mk B.chain.operation.src B.chain.operation.tgt) e) ∧
      ψ.map = 𝟙 B.chain.algebra ∧
      ∀ (D : GlobalCut (changedGlobalChain (changedGlobalChain B.chain
            (NodeReading.allActed B.chain.operation hA)) r).operation)
        (c : GlobalCut B.chain.operation)
        (_ : D.1.inputs = ModuleOperation.actingInputs B.chain.operation)
        (_ : c = UnitLocus.endCut B.chain.operation) (hle : D.1 ≤ c.1.lift ψ.operation),
        ∃ v : B.rootPoint c ⟶
            (changedChain (changedChain B (NodeReading.allActed B.chain.operation hA))
              r).rootPoint D,
          v.point ≫ GlobalChain.cutMap ψ hle = 𝟙 _ := by
  have h₀ := exists_hom_allActed B.chain e hagree
  unfold changedGlobalChain changedRestrict changedTorsor at h₀ ⊢
  obtain ⟨ψ, hψo, hψm, hψ⟩ := h₀
  refine ⟨ψ, hψo, hψm, fun D c hD hc hle => ?_⟩
  subst hc
  let D' : GlobalCut B.chain.operation :=
    (NodeReading.allActed B.chain.operation hA).cut (r.cut D)
  have e' : D' = UnitLocus.endCut B.chain.operation := Subtype.ext (GlobalNode.ext rfl D.2)
  have key : ∀ (C : GlobalCut B.chain.operation) (e : C = UnitLocus.endCut B.chain.operation)
      (x : B.chain.cutBundle C.1 C.2 ⟶ B.chain.cutBundle (UnitLocus.endCut B.chain.operation).1
        (UnitLocus.endCut B.chain.operation).2),
      x ≍ 𝟙 (B.chain.cutBundle (UnitLocus.endCut B.chain.operation).1
        (UnitLocus.endCut B.chain.operation).2) →
      (RootedGlobalChain.castPoint (A := B) e.symm).point ≫ x = 𝟙 _ := by
    rintro C rfl x hx
    obtain rfl := eq_of_heq hx
    exact Category.comp_id _
  exact ⟨show B.rootPoint (UnitLocus.endCut B.chain.operation) ⟶ B.rootPoint D' from
    RootedGlobalChain.castPoint (A := B) (D := UnitLocus.endCut B.chain.operation) (c := D')
      e'.symm,
    key D' e' (GlobalChain.cutMap ψ hle) (hψ D hD hle)⟩

variable {L : StackLine (bunStack X (hopfGroup k H))} {A B : RootedGlobalChain.{u, u + 1} L}
  {hA : sA ⟶ ⟨tA, vA, A.chain.operation.tgt.size⟩}
  {hB : sB ⟶ ⟨tB, vB, B.chain.operation.tgt.size⟩}
  {rA : NodeReading A.chain.operation hA} {rB : NodeReading B.chain.operation hB}

/-- **Between chains with one cut a map of the chains read, with a map of roots at a cut, is that
of exactly one map.** -/
theorem existsUnique_changedMap [Subsingleton (GlobalCut A.chain.operation)]
    [Subsingleton (GlobalCut B.chain.operation)]
    (hW : rB.node (wholeNode (⟨sB, ⟨tB, vB, B.chain.operation.tgt.size⟩, hB⟩ :
      ModuleOperation.{u + 1})) = wholeNode B.chain.operation)
    (hc : ∀ c : GlobalNode B.chain.operation, c.punctured = ∅ →
      ∃ n : GlobalNode (⟨sB, ⟨tB, vB, B.chain.operation.tgt.size⟩, hB⟩ : ModuleOperation.{u + 1}),
        rB.node n = c)
    (o : A.chain.operation ⟶ B.chain.operation)
    (G : GlobalChain.Hom (changedGlobalChain A.chain rA) (changedGlobalChain B.chain rB))
    (hl : ∀ j, ModuleOperation.labelMap G.operation j = ModuleOperation.labelMap o j)
    (hn : ∀ n, rA.node (n.lift G.operation) = (rB.node n).lift o)
    {D : GlobalCut (changedChain A rA).chain.operation}
    {E : GlobalCut (changedChain B rB).chain.operation} (h : D = E.lift G.operation)
    (u : (changedChain A rA).rootPoint D ⟶ (changedChain B rB).rootPoint E)
    (hu : u.point = GlobalChain.cutMap G (congrArg Subtype.val h).le) :
    ∃! g : A ⟶ B, ∃ ho : g.chain.operation = o,
      changedGlobalMap (rA := rA) (rB := rB) g.chain G.operation (ho ▸ hl) (ho ▸ hn) = G ∧
        (g.root (D := rA.cut D) (c := rB.cut E) (Subsingleton.elim _ _)).root ≍ u.root := by
  obtain ⟨g₀, rfl, hg⟩ := exists_changedGlobalMap_eq (A := A.chain) (B := B.chain) hW hc o G hl hn
  let v : A.rootPoint (rA.cut D) ⟶ B.rootPoint (rB.cut E) := u
  have hD : (rA.cut D).1 ≤ (rB.cut E).1.lift g₀.operation :=
    ((congrArg (fun c : GlobalCut _ => rA.node c.1) h).trans (hn E.1)).le
  have hv : v.point = GlobalChain.cutMap g₀ hD := by
    refine hu.trans (Eq.trans ?_ (cutMap_changed g₀ G.operation hl hn (D := D) (c := E)
      (congrArg Subtype.val h).le hD).symm)
    have key : ∀ {G₁ G₂ : GlobalChain.Hom (changedGlobalChain A.chain rA)
        (changedGlobalChain B.chain rB)} (_ : G₁ = G₂) (h₁ : D.1 ≤ E.1.lift G₁.operation)
        (h₂ : D.1 ≤ E.1.lift G₂.operation),
        GlobalChain.cutMap G₁ h₁ = GlobalChain.cutMap G₂ h₂ := by
      rintro G₁ _ rfl h₁ h₂
      rfl
    exact key hg.symm _ _
  have cast : ∀ {D₁ D₂ : GlobalCut A.chain.operation} {c₁ c₂ : GlobalCut B.chain.operation}
      (e : D₁ = D₂) (e' : c₂ = c₁) (w : A.rootPoint D₂ ⟶ B.rootPoint c₂)
      (h₂ : D₂.1 ≤ c₂.1.lift g₀.operation) (h₁ : D₁.1 ≤ c₁.1.lift g₀.operation),
      w.point = GlobalChain.cutMap g₀ h₂ →
        (RootedGlobalChain.castPoint e ≫ w ≫ RootedGlobalChain.castPoint e').point =
          GlobalChain.cutMap g₀ h₁ := by
    rintro D₁ _ c₁ c₂ rfl rfl w h₂ h₁ hw
    exact ((congrArg SquareRootPoint.Hom.point
      ((Category.id_comp _).trans (Category.comp_id w))).trans hw)
  refine ⟨{ chain := g₀
            root := fun _ => RootedGlobalChain.castPoint (Subsingleton.elim _ _) ≫ v ≫
              RootedGlobalChain.castPoint (Subsingleton.elim _ _)
            root_point := fun h' => cast _ _ v hD _ hv }, ⟨rfl, hg, ?_⟩, ?_⟩
  · exact heq_of_eq (congrArg SquareRootPoint.Hom.root
      ((Category.id_comp _).trans (Category.comp_id v)))
  · rintro g' ⟨ho, hg', hr'⟩
    refine RootedGlobalChain.Hom.ext'
      (changedGlobalMap_injective hW ho (hg'.trans hg.symm)) fun {D' c'} h₁ h₂ => ?_
    obtain rfl := Subsingleton.elim D' (rA.cut D)
    obtain rfl := Subsingleton.elim c' (rB.cut E)
    exact (eq_of_heq hr').trans
      (congrArg SquareRootPoint.Hom.root ((Category.id_comp _).trans (Category.comp_id v))).symm

end LanglandsTheory

end
