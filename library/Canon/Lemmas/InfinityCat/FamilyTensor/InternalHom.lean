import Canon.Lemmas.InfinityCat.FamilyTensor.ContractibleSections
import Canon.Lemmas.InfinityCat.FamilyTensor.TensorAdjoint
import Canon.Lemmas.InfinityCat.Operators.TensorPairingEdges
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgePushout
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionArrows

/-!
# The right adjoint of tensoring preserves coCartesian edges

Let `x` be a coCartesian section of a family of symmetric monoidal infinity-categories over
parameters `P` with a dual at every vertex.  Over an edge the section has a dual, so every
object at the end of a coCartesian edge has a universal pairing with it over the edge, and the
right adjoint of tensoring with `x` sends the edge to a coCartesian edge (the internal homs out
of `x` are computed pointwise).

## Main results

* `InfinityCat.familyOver.exists_point`: the action at a vertex of the parameters.
* `InfinityCat.familyOver.isCoCartesianEdge_rightAdjoint`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

variable {X S P K : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} [Quasicategory S]
  {hq : IsCoCartesianFamily q} {f : P ⟶ S}

/-- The values of restricted sections are values of the sections. -/
theorem IsRestriction.comp_evalSection {L : SSet.{u}} {h : K ⟶ P} {h' : L ⟶ P} {a : L ⟶ K}
    {ρ : (sectionsCategory hq f h).total ⟶ (sectionsCategory hq f h').total}
    (hρ : IsRestriction hq f h h' a ρ) (ha : a ≫ h = h') (l : L _⦋0⦌) :
    (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom ≫ evalSection q f (NFin.pt 1) h' l =
      evalSection q f (NFin.pt 1) h (a.app _ l) := by
  rw [evalSection, evalSection, comp_lift_const_assoc, hρ.family_underlyingFunctor ha,
    lift_whiskerRight_assoc, const_comp]

variable [Quasicategory P] {x : P ⟶ familyOver q f (NFin.pt 1)} (τ : Tensoring q f x)
  (G : familyQCat hq.1 f (NFin.pt 1) ⟶ familyQCat hq.1 f (NFin.pt 1))
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk τ.map :
    familyQCat hq.1 f (NFin.pt 1) ⟶ familyQCat hq.1 f (NFin.pt 1)) G)
  (hG : G.hom ≫ proj q f (NFin.pt 1) = proj q f (NFin.pt 1))
  (hu : adj.unit ≫ proj q f (NFin.pt 1) = fst _ _ ≫ proj q f (NFin.pt 1))
  (hc : adj.counit ≫ proj q f (NFin.pt 1) = fst _ _ ≫ proj q f (NFin.pt 1))

include hG hu hc in
/-- **The action at a vertex.**  Restriction to a vertex carries the homotopies of a tensoring to
those at the vertex, where the unit and the counit have bijective transpositions. -/
theorem exists_point {h : K ⟶ P} (k : K _⦋0⦌)
    {φ : (sectionsCategory hq f h).underlyingQCat ⟶ (sectionsCategory hq f h).underlyingQCat}
    {b : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌}
    (hb : sectionMap q f (NFin.pt 1) h b = h ≫ x)
    {th : TensorHomotopies (sectionsCategory hq f h) φ b} (hth : τ.IsInduced th) :
    ∃ (ρ : (sectionsCategory hq f h).total ⟶
          (sectionsCategory hq f (SSet.const (h.app _ k) : (Δ[0] : SSet.{u}) ⟶ P)).total)
      (hρ : IsRestriction hq f h (SSet.const (h.app _ k)) (SSet.const k) ρ)
      (φ' g' :
        (sectionsCategory hq f (SSet.const (h.app _ k) : (Δ[0] : SSet.{u}) ⟶ P)).underlyingQCat
        ⟶ (sectionsCategory hq f (SSet.const (h.app _ k) : (Δ[0] : SSet.{u}) ⟶ P)).underlyingQCat)
      (th' : TensorHomotopies
        (sectionsCategory hq f (SSet.const (h.app _ k) : (Δ[0] : SSet.{u}) ⟶ P))
        φ' ((underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom.app _ b))
      (η ε : (underlying (sectionsCategory hq f
          (SSet.const (h.app _ k) : (Δ[0] : SSet.{u}) ⟶ P)).proj : SSet.{u}) ⊗ Δ[1] ⟶
        (underlying (sectionsCategory hq f
          (SSet.const (h.app _ k) : (Δ[0] : SSet.{u}) ⟶ P)).proj : SSet.{u})),
      ((Δ[0] : SSet.{u}) ◁ φ'.hom ≫ sectionFamily q f (NFin.pt 1) (SSet.const (h.app _ k)) =
          sectionFamily q f (NFin.pt 1) (SSet.const (h.app _ k)) ≫ τ.map) ∧
      ((Δ[0] : SSet.{u}) ◁ g'.hom ≫ sectionFamily q f (NFin.pt 1) (SSet.const (h.app _ k)) =
          sectionFamily q f (NFin.pt 1) (SSet.const (h.app _ k)) ≫ G.hom) ∧
      ((underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom ▷ Δ[1] ≫ th'.first = th.first ≫ ρ ∧
        (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom ▷ Δ[1] ≫ th'.second = th.second ≫ ρ ∧
        (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom ▷ Δ[1] ≫ th'.product =
          th.product ≫ ρ) ∧
      ((Δ[0] : SSet.{u}) ◁ η ≫ sectionFamily q f (NFin.pt 1) (SSet.const (h.app _ k)) =
        (α_ _ _ Δ[1]).inv ≫ sectionFamily q f (NFin.pt 1) (SSet.const (h.app _ k)) ▷ Δ[1] ≫
          adj.unit) ∧
      ((Δ[0] : SSet.{u}) ◁ ε ≫ sectionFamily q f (NFin.pt 1) (SSet.const (h.app _ k)) =
        (α_ _ _ Δ[1]).inv ≫ sectionFamily q f (NFin.pt 1) (SSet.const (h.app _ k)) ▷ Δ[1] ≫
          adj.counit) ∧
      HoCat.IsTransposing φ' g' η ε := by
  let h' : (Δ[0] : SSet.{u}) ⟶ P := SSet.const (h.app _ k)
  have ha : (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ≫ h = h' := const_comp k h
  obtain ⟨ρ, hρ⟩ := exists_isRestriction (hq := hq) (f := f) ha
  obtain ⟨φ', hφ'⟩ := exists_map_point hq.1 τ.map τ.map_proj h'
  obtain ⟨g', hg'⟩ := exists_map_point hq.1 G.hom hG h'
  obtain ⟨th', hth'⟩ := τ.exists_tensorHomotopies hq h' hφ'
    (b := (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom.app _ b)
    (by rw [hρ.sectionMap_underlyingFunctor ha, hb, ← ha, Category.assoc])
  obtain ⟨η, ε, hη, hε, htr⟩ := exists_counit τ G adj
    (φ := ObjectProperty.homMk φ') (g := ObjectProperty.homMk g') hφ' hg' hu hc
  exact ⟨ρ, hρ, ObjectProperty.homMk φ', ObjectProperty.homMk g', th', η, ε, hφ', hg',
    hρ.comp_tensorHomotopies ha τ hth hth', hη, hε, htr⟩

/-- An edge of a quasicategory with the simplex of a composite of invertible class is invertible. -/
theorem isInvertibleEdge_of_compStruct {Z : SSet.{u}} [Quasicategory Z] {a b c : Z _⦋0⦌}
    {d : Edge a b} {e : Edge b c} {l : Edge a c} (s : Edge.CompStruct d e l)
    (h : IsIso (Truncated.HomotopyCategory.homMk d.toTruncated ≫
      Truncated.HomotopyCategory.homMk e.toTruncated)) :
    Z.IsInvertibleEdge l.edge := by
  rw [Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated] at h
  exact (SSet.isInvertibleEdge_iff_isIso_homMk l).2 h

include hG hu hc in
/-- The value at a vertex of the transpose of a universal pairing is invertible. -/
theorem isIso_transpose_value {h : K ⟶ P} (k : K _⦋0⦌)
    {φ : (sectionsCategory hq f h).underlyingQCat ⟶ (sectionsCategory hq f h).underlyingQCat}
    (hφ : K ◁ φ.hom ≫ sectionFamily q f (NFin.pt 1) h = sectionFamily q f (NFin.pt 1) h ≫ τ.map)
    {b : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌}
    (hb : sectionMap q f (NFin.pt 1) h b = h ≫ x)
    {th : TensorHomotopies (sectionsCategory hq f h) φ b} (hth : τ.IsInduced th)
    {r w : (underlying (sectionsCategory hq f h).proj : SSet.{u}) _⦋0⦌}
    {γ : Edge (φ.hom.app _ r) w}
    (hγ : ∀ {D : SymmetricMonoidalInfinityCategory.{u}}
      {F : (sectionsCategory hq f h).total ⟶ D.total}
      (hF : IsSymmetricMonoidalFunctor (sectionsCategory hq f h) D F),
      IsTransposeUniversal (mapPairing (colourFunctor (isOperatorCategory_homotopyIndex _)
        (isOperatorCategory_homotopyIndex D) (ofSymMon hF)) (th.edgePairing γ)))
    {a a' c : (familyOver q f (NFin.pt 1)) _⦋0⦌} (d : Edge a a') (e : Edge a' c)
    (hd : d.edge = SSet.yonedaEquiv (CartesianMonoidalCategory.lift
      (SSet.const ((evalSection q f (NFin.pt 1) h k).app _ r)) (𝟙 Δ[1]) ≫ adj.unit))
    (he : e.edge = G.hom.app _ ((evalSection q f (NFin.pt 1) h k).app _ γ.edge)) :
    IsIso (Truncated.HomotopyCategory.homMk d.toTruncated ≫
      Truncated.HomotopyCategory.homMk e.toTruncated) := by
  obtain ⟨ρ, hρ, φ', g', th', η, ε, hφ', hg', ⟨e₀, e₁, e₂⟩, hη, -, htr⟩ :=
    exists_point τ G adj hG hu hc k hb hth
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let h' : (Δ[0] : SSet.{u}) ⟶ P := SSet.const (h.app _ k)
  have ha : (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ≫ h = h' := const_comp k h
  let ρA := (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom
  have hev : ρA ≫ evalSection q f (NFin.pt 1) h' o = evalSection q f (NFin.pt 1) h k :=
    (hρ.comp_evalSection ha o).trans (congrArg _ (const_app_vertex k o))
  have hsrc : ρA.app _ (φ.hom.app _ r) = φ'.hom.app _ (ρA.app _ r) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hρ.comp_action ha hφ hφ') (op ⦋0⦌)) r).symm
  let γ' : Edge (φ'.hom.app _ (ρA.app _ r)) (ρA.app _ w) :=
    Edge.mk (γ.map ρA).edge ((γ.map ρA).src_eq.trans hsrc) (γ.map ρA).tgt_eq
  have hu' : IsTransposeUniversal (th'.edgePairing γ') :=
    th.mapPairing_edge hρ.isSymmetricMonoidalFunctor th' e₀ e₁ e₂ γ γ' rfl ▸
      hγ hρ.isSymmetricMonoidalFunctor
  have hiso := htr.isIso_transpose (z := ρA.app _ r)
    (Truncated.HomotopyCategory.homMk γ'.toTruncated)
    (th'.bijective_of_isTransposeUniversal hu')
  let ev := evalSection q f (NFin.pt 1) h' o
  let η' := TwoCells.componentEdge (f := 𝟙 _) (g := φ' ≫ g') η htr.ι₀_unit htr.ι₁_unit
    (ρA.app _ r)
  let m := Truncated.HomotopyCategory.homMk η'.toTruncated ≫
    Truncated.HomotopyCategory.homMk (γ'.map g'.hom).toTruncated
  have : IsIso m := hiso
  have := (Truncated.mapHomotopyCategory ((truncation 2).map ev)).map_isIso m
  rw [Functor.map_comp] at this
  have hval : ∀ {n : ℕ} (z : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) :
      SSet.{u}) _⦋n⦌),
      ev.app _ (ρA.app _ z) = (evalSection q f (NFin.pt 1) h k).app _ z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hev _) z
  refine isIso_comp_of_edge_eq d e (η'.map ev) ((γ'.map g'.hom).map ev) ?_ ?_ this
  · refine hd.trans ((evalSection_component hη o (ρA.app _ r)).trans ?_).symm
    rw [hval]
  · refine he.trans ?_
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (comp_evalSection hg' o) (op ⦋1⦌))
      (ρA.app _ γ.edge)).trans (congrArg (G.hom.app _) (hval γ.edge))).symm

variable (hx : x ≫ proj q f (NFin.pt 1) = 𝟙 P)
  (hxc : ∀ e, IsCoCartesianEdge (proj q f (NFin.pt 1)) (x.app _ e))
  (hd : HasPointwiseDuals hq x)

include hG hu hc hx hxc hd in
/-- **The right adjoint preserves coCartesian edges.** -/
theorem isCoCartesianEdge_rightAdjoint (e : (familyOver q f (NFin.pt 1)) _⦋1⦌)
    (he : IsCoCartesianEdge (proj q f (NFin.pt 1)) e) :
    IsCoCartesianEdge (proj q f (NFin.pt 1)) (G.hom.app _ e) := by
  have hp := isCoCartesianFibration_proj (f := f) (v := NFin.pt 1) hq.1
  have := hp.1
  have : Quasicategory (familyOver q f (NFin.pt 1)) := quasicategory_of_innerFibration (proj q f _)
  let h : (Δ[1] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm ((proj q f (NFin.pt 1)).app _ e)
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hw : SSet.yonedaEquiv.symm e ≫ proj q f (NFin.pt 1) = h :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  obtain ⟨w, hwm⟩ := exists_vertex hq.1 h _ hw (isCoCartesianEdge_app_interval hq.1
    (by rwa [Equiv.apply_symm_apply]))
  obtain ⟨φ, hφ⟩ := exists_map hq.1 τ.map τ.map_proj τ.isCoCartesianEdge_map h
  obtain ⟨b, hb⟩ := exists_vertex hq.1 h (h ≫ x) (by rw [Category.assoc, hx, Category.comp_id])
    fun t => by rw [NatTrans.comp_app_apply]; exact hxc _
  obtain ⟨th, hth⟩ := τ.exists_tensorHomotopies hq h hφ hb
  -- the section has a dual over the edge
  have hdual : ∃ d, Nonempty (ExactPairing (colourAt (sectionsCategory hq f h) b) d) := by
    have ha : (SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ≫ h =
        SSet.const (h.app _ v₀) := const_comp v₀ h
    obtain ⟨ρ, hρ⟩ := exists_isRestriction (hq := hq) (f := f) ha
    refine hρ.exists_exactPairing_of_contraction ι₀_minMap ι₁_minMap ?_ ha b (hd _ _ ?_)
    · ext d t
      exact SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.zero_le _)
    · rw [hρ.sectionMap_underlyingFunctor ha, hb, reassoc_of% ha]
  obtain ⟨r, γ, hγ⟩ := th.exists_edge_universal hdual w
  -- the transpose along the unit, over the edge
  let z := sectionMap q f (NFin.pt 1) h r
  let c₁ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ familyOver q f (NFin.pt 1) :=
    Δ[1] ◁ SSet.yonedaEquiv.symm γ.edge ≫ sectionFamily q f (NFin.pt 1) h
  have hc₁₀ : ι₀ ≫ c₁ = z ≫ τ.map := by
    simp only [c₁, z, sectionMap, Category.assoc, ← hφ]
    rw [ι₀, lift_whiskerLeft_assoc, lift_whiskerLeft_assoc, const_comp, const_comp,
      yonedaEquiv_symm_app_vertex_zero, γ.src_eq]
    rfl
  have hc₁₁ : ι₁ ≫ c₁ = SSet.yonedaEquiv.symm e := by
    rw [← hwm]
    simp only [c₁, sectionMap]
    rw [ι₁, lift_whiskerLeft_assoc, const_comp, yonedaEquiv_symm_app_vertex_one, γ.tgt_eq]
  have hzp : z ≫ proj q f (NFin.pt 1) = h := sectionMap_proj h r
  obtain ⟨Q, hQp, hQ₂, hQ₀⟩ := exists_vertical_comp (proj q f (NFin.pt 1))
    (z ▷ Δ[1] ≫ adj.unit) (c₁ ≫ G.hom) h
    (by rw [Category.assoc, hu, whiskerRight_fst_assoc, hzp])
    (by rw [Category.assoc, hG, Category.assoc, sectionFamily_proj, whiskerLeft_fst_assoc])
    (by
      rw [ι₁_comp_assoc, adj.ι₁_unit, ← Category.assoc ι₀, hc₁₀, Category.assoc]
      rfl)
  let θ := (Δ[1] : SSet.{u}) ◁ stdSimplex.δ 1 ≫ Q
  have hθ₀ : ι₀ ≫ θ = z := by
    refine ((congrArg (ι₀ ≫ ·) hQ₂).symm.trans ?_).symm.trans ?_
    · simp only [θ, ← Category.assoc]
      exact congrArg (· ≫ Q) (ι₀_whiskerLeft_δ_two _)
    · rw [ι₀_comp_assoc, adj.ι₀_unit]
      exact Category.comp_id z
  have hθ₁ : ι₁ ≫ θ = SSet.yonedaEquiv.symm e ≫ G.hom := by
    rw [← hc₁₁, Category.assoc, ← hQ₀]
    simp only [θ, ← Category.assoc]
    exact congrArg (· ≫ Q) (ι₁_whiskerLeft_δ_zero _).symm
  have hθc : ∀ k, IsCoCartesianEdge (proj q f (NFin.pt 1))
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ θ)) := by
    intro k
    obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (σ := Q) (a₀ := rfl) (a₁ := rfl)
      (b₀ := congrArg (ι₀ ≫ ·) hQ₀ |>.symm.trans (by
        rw [← hQ₂]
        simp only [← Category.assoc]
        exact congrArg (· ≫ Q) (ι₀_whiskerLeft_δ_zero _)))
      (b₁ := rfl)
      (c₀ := hθ₀.trans (by rw [ι₀_comp_assoc, adj.ι₀_unit]; exact (Category.comp_id z).symm))
      (c₁ := hθ₁.trans (by rw [← hc₁₁, Category.assoc])) hQ₂ hQ₀ rfl k
    have hval : (evalSection q f (NFin.pt 1) h k).app _ r = z.app _ k := evalSection_app h k r
    refine isCoCartesianEdge_of_isInvertibleEdge hp.1 _
      (isInvertibleEdge_of_compStruct s (isIso_transpose_value τ G adj hG hu hc k hφ hb hth hγ
        _ _ ?_ ?_))
    · refine (HoCat.component_whiskerRight adj.unit z k).trans ?_
      rw [hval]
    · refine (SSet.yonedaEquiv_comp _ _).trans ?_
      rw [Category.assoc]
      refine congrArg (G.hom.app _) ?_
      refine congrArg ((sectionFamily q f (NFin.pt 1) h).app _) (Prod.ext rfl ?_)
      exact (SSet.yonedaEquiv_comp (𝟙 Δ[1]) (SSet.yonedaEquiv.symm γ.edge)).symm.trans
        ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (Equiv.apply_symm_apply _ _))
  have key := isCoCartesianEdge_app_end hp.1 θ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (by rw [hθ₀]; exact isCoCartesianEdge_sectionMap hq.1 h r _) hθc
  rw [hθ₁] at key
  refine (congrArg (IsCoCartesianEdge (proj q f (NFin.pt 1))) ?_).mp key
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

end InfinityCat.familyOver
