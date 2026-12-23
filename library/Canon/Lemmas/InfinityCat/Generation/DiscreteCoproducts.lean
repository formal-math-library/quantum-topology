import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.DiscreteDiagram
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Logic.UnivLE

/-!
# Coproducts in the homotopy category

A homotopy of maps out of a discrete simplicial set is a family of edges, and its class is
determined by the classes of these edges.  So a colimit cocone on a discrete diagram in a
quasicategory is a coproduct in the homotopy category, and the homotopy category of a cocomplete
quasicategory has small coproducts.

## Main results

* `InfinityCat.DiscreteDiagram.nonempty_isColimit_cofan`: colimit cocones are coproducts.
* `InfinityCat.DiscreteDiagram.exists_isColimitCocone_cofan`: coproducts come from colimit cocones.
* `InfinityCat.DiscreteDiagram.hasCoproducts`: the homotopy category has small coproducts.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.DiscreteDiagram

open MapEdge (cls mapVertex)

variable {S : Type u} {C : SSet.{u}}

/-- Maps out of a discrete simplicial set that agree at the vertices are equal. -/
theorem hom_ext {f g : sset S ⟶ C}
    (h : ∀ s : S, f.app (op ⦋0⦌) s = g.app (op ⦋0⦌) s) : f = g := by
  ext n s
  have hf := NatTrans.naturality_apply f (n.unop.const ⦋0⦌ 0).op s
  have hg := NatTrans.naturality_apply g (n.unop.const ⦋0⦌ 0).op s
  exact hf.trans ((congrArg (C.map _) (h s)).trans hg.symm)

/-- The family of cylinders of a family of simplices. -/
def family {n : ℕ} (e : S → C _⦋n⦌) : sset S ⊗ Δ[n] ⟶ C where
  app m := ↾fun q => (SSet.yonedaEquiv.symm (e q.1)).app m q.2
  naturality _ _ θ := by
    ext q
    exact NatTrans.naturality_apply (SSet.yonedaEquiv.symm (e q.1)) θ q.2

/-- The value at a point of the family of cylinders. -/
theorem lift_const_family {n : ℕ} (e : S → C _⦋n⦌) (s : (sset S) _⦋0⦌) :
    lift (SSet.const s) (𝟙 Δ[n]) ≫ family e = SSet.yonedaEquiv.symm (e s) := by
  ext m t
  rfl

/-- A map from a family of cylinders is determined by the cylinders. -/
theorem cylinder_ext {n : ℕ} {f g : sset S ⊗ Δ[n] ⟶ C}
    (h : ∀ s : (sset S) _⦋0⦌, lift (SSet.const s) (𝟙 Δ[n]) ≫ f =
      lift (SSet.const s) (𝟙 Δ[n]) ≫ g) : f = g := by
  ext m ⟨s, t⟩
  exact congrArg (fun φ : Δ[n] ⟶ C => φ.app m t) (h s)

/-- The edge of a homotopy at a point, with named ends. -/
def edgeAt (h : sset S ⊗ Δ[1] ⟶ C) (s : (sset S) _⦋0⦌) {a b : C _⦋0⦌}
    (ha : (ι₀ ≫ h).app _ s = a) (hb : (ι₁ ≫ h).app _ s = b) : Edge a b :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ h))
    ((MapEdge.component h rfl rfl s).src_eq.trans ha)
    ((MapEdge.component h rfl rfl s).tgt_eq.trans hb)

/-- A family of edges is a homotopy between the maps of its ends. -/
theorem exists_homotopy {p q : sset S ⟶ C}
    (e : ∀ s : (sset S) _⦋0⦌, Edge (p.app _ s) (q.app _ s)) :
    ∃ (h : sset S ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = q),
      ∀ s, MapEdge.component h h₀ h₁ s = e s := by
  let h : sset S ⊗ Δ[1] ⟶ C := family fun s => (e s).edge
  have he : ∀ s, SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ h) = (e s).edge := fun s => by
    rw [lift_const_family]
    exact Equiv.apply_symm_apply _ _
  have h₀ : ι₀ ≫ h = p := hom_ext fun s =>
    (δ_one_component h s).symm.trans ((congrArg (C.δ 1) (he s)).trans (e s).src_eq)
  have h₁ : ι₁ ≫ h = q := hom_ext fun s =>
    (δ_zero_component h s).symm.trans ((congrArg (C.δ 0) (he s)).trans (e s).tgt_eq)
  exact ⟨h, h₀, h₁, fun s => SSet.Edge.ext (he s)⟩

variable [Quasicategory C]

/-- Composites of classes of homotopies are taken point by point. -/
theorem homMk_edgeAt_comp {f g k : sset S ⟶ C} {a b c : sset S ⊗ Δ[1] ⟶ C}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = k}
    {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = k}
    (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁) (s : (sset S) _⦋0⦌) {x y z : C _⦋0⦌}
    (hx : (ι₀ ≫ a).app _ s = x) (hy : (ι₁ ≫ a).app _ s = y) (hy' : (ι₀ ≫ b).app _ s = y)
    (hz : (ι₁ ≫ b).app _ s = z) (hx' : (ι₀ ≫ c).app _ s = x) (hz' : (ι₁ ≫ c).app _ s = z) :
    Truncated.HomotopyCategory.homMk (edgeAt a s hx hy).toTruncated ≫
        Truncated.HomotopyCategory.homMk (edgeAt b s hy' hz).toTruncated =
      Truncated.HomotopyCategory.homMk (edgeAt c s hx' hz').toTruncated := by
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 h
  obtain ⟨t⟩ := MapEdge.nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (c₀ := c₀) (c₁ := c₁) s₂ s₀ s₁ s
  exact Truncated.HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := edgeAt a s hx hy) (e₁₂ := edgeAt b s hy' hz)
      (e₀₂ := edgeAt c s hx' hz') t.simplex t.d₂ t.d₀ t.d₁).toTruncated

omit [Quasicategory C] in
/-- Equal classes of two edges stay equal when the ends are renamed. -/
theorem homMk_eq_of_edge_eq {a b a' b' : C _⦋0⦌} (ha : a' = a) (hb : b' = b) {d d' : Edge a b}
    {e e' : Edge a' b'} (h : e.edge = d.edge) (h' : e'.edge = d'.edge)
    (hd : Truncated.HomotopyCategory.homMk d.toTruncated =
      Truncated.HomotopyCategory.homMk d'.toTruncated) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  subst ha hb
  rw [SSet.Edge.ext h, SSet.Edge.ext h', hd]

/-- The class of a homotopy out of a discrete simplicial set is determined by the classes of its
edges. -/
theorem cls_eq_of_forall {f g : sset S ⟶ C} {a b : sset S ⊗ Δ[1] ⟶ C}
    (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = f) (b₁ : ι₁ ≫ b = g)
    (h : ∀ s, Truncated.HomotopyCategory.homMk (MapEdge.component a a₀ a₁ s).toTruncated =
      Truncated.HomotopyCategory.homMk (MapEdge.component b b₀ b₁ s).toTruncated) :
    cls a a₀ a₁ = cls b b₀ b₁ := by
  have hσ : ∀ s, Nonempty (Edge.CompStruct (MapEdge.component a a₀ a₁ s)
      (MapEdge.component (fst (sset S) Δ[1] ≫ g) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) s)
      (MapEdge.component b b₀ b₁ s)) := fun s =>
    (TwoCells.nonempty_compStruct_iff _ _ _).2 (by
      rw [MapEdge.component_fst, ← h s]
      exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  let t := fun s => (hσ s).some
  refine Eq.trans ?_ ((MapEdge.cls_comp_cls_iff a (fst (sset S) Δ[1] ≫ g) b a₀ a₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) b₀ b₁).2
      ⟨family fun s => (t s).simplex, ?_, ?_, ?_⟩)
  · rw [MapEdge.cls_fst, Category.comp_id]
  all_goals
    refine cylinder_ext fun s => ?_
    rw [lift_whiskerLeft_assoc, Category.id_comp]
    have e : ∀ i, lift (SSet.const s) (stdSimplex.δ i) ≫ family (fun s => (t s).simplex) =
        SSet.yonedaEquiv.symm (C.δ i (t s).simplex) := fun i => by
      rw [← SSet.δ_comp_yonedaEquiv_symm, ← lift_const_family (fun s => (t s).simplex) s,
        ← Category.assoc, comp_lift,
        comp_const, Category.comp_id]
      rfl
    rw [e]
    first
      | exact (congrArg SSet.yonedaEquiv.symm (t s).d₂).trans (Equiv.symm_apply_apply _ _)
      | exact (congrArg SSet.yonedaEquiv.symm (t s).d₀).trans (Equiv.symm_apply_apply _ _)
      | exact (congrArg SSet.yonedaEquiv.symm (t s).d₁).trans (Equiv.symm_apply_apply _ _)

/-- The edge at a point of a cocone on a discrete diagram. -/
noncomputable abbrev leg {h : sset S ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : IsColimitCocone h x)
    (s : (sset S) _⦋0⦌) : Edge ((ι₀ ≫ h).app _ s) x :=
  edgeAt h s rfl (by rw [hh.1, SSet.const_app_vertex])

/-- **A colimit cocone on a discrete diagram is a coproduct in the homotopy category.** -/
theorem nonempty_isColimit_cofan {h : sset S ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hh : IsColimitCocone h x) :
    Nonempty (IsColimit (Cofan.mk (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x)
      fun s : (sset S) _⦋0⦌ => Truncated.HomotopyCategory.homMk (leg hh s).toTruncated)) := by
  have key : ∀ {z : C _⦋0⦌} (v : Edge x z) (c : sset S ⊗ Δ[1] ⟶ C) (c₀ : ι₀ ≫ c = ι₀ ≫ h)
      (c₁ : ι₁ ≫ c = SSet.const z),
      cls h rfl hh.1 ≫ constCls (sset S) v = cls c c₀ c₁ → ∀ s,
        Truncated.HomotopyCategory.homMk (leg hh s).toTruncated ≫
            Truncated.HomotopyCategory.homMk v.toTruncated =
          Truncated.HomotopyCategory.homMk (edgeAt c s
            (a := (ι₀ ≫ h).app _ s) (b := z) (by rw [c₀])
            (by rw [c₁, SSet.const_app_vertex])).toTruncated := by
    intro z v c c₀ c₁ hv s
    have hev : edgeAt (constEdge (sset S) v) s
        (by rw [ι₀_constEdge, SSet.const_app_vertex]) (by rw [ι₁_constEdge, SSet.const_app_vertex]) =
          v := by
      refine SSet.Edge.ext ((congrArg SSet.yonedaEquiv ?_).trans
        (Equiv.apply_symm_apply SSet.yonedaEquiv v.edge))
      rw [constEdge, ← Category.assoc, lift_snd, Category.id_comp]
    refine Eq.trans ?_ (homMk_edgeAt_comp (x := (ι₀ ≫ h).app _ s) (y := x) (z := z) hv s rfl
      (by rw [hh.1, SSet.const_app_vertex])
      (by rw [ι₀_constEdge, SSet.const_app_vertex]) (by rw [ι₁_constEdge, SSet.const_app_vertex])
      (by rw [c₀]) (by rw [c₁, SSet.const_app_vertex]))
    rw [hev]
  have uniq : ∀ {z : C _⦋0⦌} (v v' : Edge x z), (∀ s : (sset S) _⦋0⦌,
      Truncated.HomotopyCategory.homMk (leg hh s).toTruncated ≫
          Truncated.HomotopyCategory.homMk v.toTruncated =
        Truncated.HomotopyCategory.homMk (leg hh s).toTruncated ≫
          Truncated.HomotopyCategory.homMk v'.toTruncated) →
      Truncated.HomotopyCategory.homMk v.toTruncated =
        Truncated.HomotopyCategory.homMk v'.toTruncated := by
    intro z v v' hv
    obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq (cls h rfl hh.1 ≫ constCls (sset S) v)
    obtain ⟨c', c₀', c₁', hc'⟩ := MapEdge.exists_cls_eq (cls h rfl hh.1 ≫ constCls (sset S) v')
    refine hh.homMk_eq_of_cls_comp_eq rfl hh.1 v v' (hc.symm.trans (Eq.trans ?_ hc'))
    refine cls_eq_of_forall c₀ c₁ c₀' c₁' fun s => ?_
    exact homMk_eq_of_edge_eq rfl (SSet.const_app_vertex _ _) rfl rfl
      ((key v c c₀ c₁ hc.symm s).symm.trans ((hv s).trans (key v' c' c₀' c₁' hc'.symm s)))
  have ex : ∀ {z : C _⦋0⦌} (e : ∀ s : (sset S) _⦋0⦌, Edge ((ι₀ ≫ h).app _ s) z),
      ∃ v : Edge x z, ∀ s : (sset S) _⦋0⦌,
        Truncated.HomotopyCategory.homMk (leg hh s).toTruncated ≫
          Truncated.HomotopyCategory.homMk v.toTruncated =
        Truncated.HomotopyCategory.homMk (e s).toTruncated := by
    intro z e
    obtain ⟨c, c₀, c₁, hc⟩ := exists_homotopy (p := ι₀ ≫ h) (q := SSet.const z) fun s =>
      Edge.mk (e s).edge (e s).src_eq ((e s).tgt_eq.trans (SSet.const_app_vertex _ _).symm)
    obtain ⟨v, hv⟩ := hh.exists_cls_comp_constCls_eq rfl hh.1 (cls c c₀ c₁)
    refine ⟨v, fun s => (key v c c₀ c₁ hv s).trans ?_⟩
    exact congrArg (fun d => Truncated.HomotopyCategory.homMk d.toTruncated)
      (SSet.Edge.ext ((congrArg Edge.edge (hc s) : _) :) : edgeAt c s
        (a := (ι₀ ≫ h).app _ s) (b := z) _ _ = e s)
  have desc : ∀ t : Cofan fun s : (sset S) _⦋0⦌ =>
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) ((ι₀ ≫ h).app _ s),
      ∃! m, ∀ s, Truncated.HomotopyCategory.homMk (leg hh s).toTruncated ≫ m = t.inj s := by
    intro t
    obtain ⟨z, hz⟩ := Truncated.HomotopyCategory.mk_surjective t.pt
    obtain ⟨pt, g⟩ := t
    subst hz
    choose e he using fun s : (sset S) _⦋0⦌ => TwoCells.exists_homMk_eq (g.app ⟨s⟩)
    obtain ⟨v, hv⟩ := ex e
    refine ⟨Truncated.HomotopyCategory.homMk v.toTruncated, fun s => (hv s).trans (he s),
      fun m hm => ?_⟩
    obtain ⟨v', rfl⟩ := TwoCells.exists_homMk_eq m
    exact uniq v' v fun s => (hm s).trans ((hv s).trans (he s)).symm
  exact ⟨Cofan.IsColimit.mk _ (fun t => (desc t).choose) (fun t j => (desc t).choose_spec.1 j)
    (fun t m hm => (desc t).choose_spec.2 m hm)⟩

/-- In a cocomplete quasicategory every small family of objects of the homotopy category has a
coproduct given by a colimit cocone on a discrete diagram of these objects. -/
theorem exists_isColimitCocone_cofan (hC : SSet.IsCocomplete.{w} C) {J : Type w} [Small.{u} J]
    (X : J → ((truncation 2).obj C).HomotopyCategory) :
    ∃ (h : sset (Shrink.{u} J) ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) (c : Cofan X),
      IsColimitCocone h x ∧ Nonempty (IsColimit c) ∧ c.pt = Truncated.HomotopyCategory.mk x ∧
        ∀ j, X j = Truncated.HomotopyCategory.mk ((ι₀ ≫ h).app (op ⦋0⦌) (equivShrink J j)) := by
  choose y hy using fun j => Truncated.HomotopyCategory.mk_surjective (X j)
  obtain ⟨c, hc⟩ := hC (sset (Shrink.{u} J)) (fun n => small_map (equivShrink J).symm)
    (hom fun k => y ((equivShrink J).symm k))
  have hh := isColimitCocone_of_sset hc
  obtain ⟨L⟩ := nonempty_isColimit_cofan hh
  have he : ∀ j, X j = Truncated.HomotopyCategory.mk
      ((ι₀ ≫ coconeCylinder c).app (op ⦋0⦌) (equivShrink J j)) := fun j => by
    refine (hy j).symm.trans (congrArg Truncated.HomotopyCategory.mk ?_)
    have e := congrArg (fun φ => φ.app (op ⦋0⦌) (equivShrink J j)) (ι₀_coconeCylinder c)
    exact ((e.trans (hom_app_zero _ (equivShrink J j))).trans
      (congrArg y (Equiv.symm_apply_apply _ j))).symm
  let c' : Cofan X := Cofan.mk _ fun j => eqToHom (he j) ≫
    Truncated.HomotopyCategory.homMk (leg hh (equivShrink J j)).toTruncated
  refine ⟨coconeCylinder c, coconeApex c, c', hh, ⟨?_⟩, rfl, he⟩
  exact (IsColimit.precomposeHomEquiv (Discrete.natIso fun j => eqToIso (he j.as)) _).symm
    (IsColimit.whiskerEquivalence L (Discrete.equivalence (equivShrink J))) |>.ofIsoColimit
      (Cocone.ext (Iso.refl _) fun j => (Category.comp_id _).trans rfl)

/-- The homotopy category of a cocomplete quasicategory has small coproducts. -/
theorem hasCoproducts [UnivLE.{w, u}] (hC : SSet.IsCocomplete.{w} C) :
    HasCoproducts.{w} ((truncation 2).obj C).HomotopyCategory :=
  fun J => ⟨fun F => by
    obtain ⟨-, -, c, -, ⟨L⟩, -, -⟩ :=
      exists_isColimitCocone_cofan hC (J := J) fun j => F.obj ⟨j⟩
    have : HasColimit (Discrete.functor fun j => F.obj ⟨j⟩) := ⟨⟨c, L⟩⟩
    exact hasColimit_of_iso (F := Discrete.functor fun j => F.obj ⟨j⟩) Discrete.natIsoFunctor⟩

end InfinityCat.DiscreteDiagram
