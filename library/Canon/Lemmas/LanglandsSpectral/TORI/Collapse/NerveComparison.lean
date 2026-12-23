import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.Quasicategory.NerveArrows
import Canon.Lemmas.SSet.HomSpaceEdge

/-!
# Initial objects seen in the nerve of a category

Let a simplicial set that need not be a quasicategory be mapped to the nerve of a category.  Two
edges out of an object with contractible mapping spaces have one image.  If a homotopy joins the
constant map at an object to the identity, constantly at that object, then its component at such
an object has a left inverse in the category, and it is an isomorphism there when every map of
the category between the images of that object comes from an edge.

## Main results

* `LanglandsSpectral.homEquiv_map_eq_of_isHomInitial`
* `LanglandsSpectral.isIso_component_of_isHomInitial`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.LocalizationExistence

noncomputable section

namespace LanglandsSpectral

variable {Y : SSet.{u}} {D : Type u} [Category.{u} D] (G : Y ⟶ nerve D)

/-- Two edges out of an object with contractible mapping spaces have one image in a category. -/
theorem homEquiv_map_eq_of_isHomInitial {v w : Y _⦋0⦌} (hv : IsHomInitial Y v) (g g' : Edge v w) :
    nerve.homEquiv (g.map G) = nerve.homEquiv (g'.map G) := by
  have hvert : ∀ E : Edge v w, ∃ κ : (Δ[0] : SSet.{u}) ⟶ homSpace Y v w,
      homSpaceCylinder κ = fst _ _ ≫ yonedaEquiv.symm E.edge := fun E =>
    exists_homSpaceCylinder_eq _
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_zero _))
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_one _))
  obtain ⟨κ, hκ⟩ := hvert g
  obtain ⟨κ', hκ'⟩ := hvert g'
  obtain ⟨ee⟩ :=
    nonempty_edge_of_trivialFibrations_toUnit (hv w) (yonedaEquiv κ) (yonedaEquiv κ')
  obtain ⟨Dg, ⟨cA⟩, ⟨cB⟩⟩ := exists_compStruct_homSpaceEdge ee
  rw [homSpaceEdge_eq_of_homSpaceCylinder κ' g' hκ'] at cA
  rw [homSpaceEdge_eq_of_homSpaceCylinder κ g hκ] at cB
  have eA := nerve.homEquiv_comp (cA.map G)
  have eB := nerve.homEquiv_comp (cB.map G)
  rw [Edge.map_id] at eA eB
  exact (((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (nerve.homEquiv_id _).symm)).trans
    eB).trans (eA.symm.trans ((congrArg (· ≫ _) (nerve.homEquiv_id _)).trans (Category.id_comp _)))

variable {z : Y _⦋0⦌} (H : Y ⊗ Δ[1] ⟶ Y)

/-- The two ends of the interval and the edge between them. -/
abbrev intervalEdge :
    Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (stdSimplex.objEquiv.symm (𝟙 _)) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
    (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)

variable (h₀ : SSet.ι₀ ≫ H = SSet.const z) (h₁ : SSet.ι₁ ≫ H = 𝟙 Y)
  (hz : lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u})) ≫ H = SSet.const z)

include h₀ in
/-- The homotopy at time zero is constant. -/
theorem app_zero_time {m : ℕ} (x : Y _⦋m⦌) :
    H.app _ (x, (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm 0)) = Y.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op z := by
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋m⦌)) x).trans rfl)
  exact congrArg (fun t => H.app (op ⦋m⦌) (x, t)) (SSet.stdSimplex.ext _ _ fun _ => rfl)

include h₁ in
/-- The homotopy at time one is the identity. -/
theorem app_one_time {m : ℕ} (x : Y _⦋m⦌) :
    H.app _ (x, (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm 1)) = x := by
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋m⦌)) x).trans rfl)
  exact congrArg (fun t => H.app (op ⦋m⦌) (x, t)) (SSet.stdSimplex.ext _ _ fun _ => rfl)

include h₀ h₁ in
/-- The component of the homotopy at an object. -/
def homotopyComponent (v : Y _⦋0⦌) : Edge z v :=
  Edge.mk (H.app _ ((pairEdge (Edge.id v) intervalEdge).edge))
    ((NatTrans.naturality_apply H (SimplexCategory.δ 1).op _).symm.trans
      ((congrArg (H.app _) (pairEdge (Edge.id v) intervalEdge).src_eq).trans
        (((congrArg (fun t => H.app (op ⦋0⦌) (v, t)) (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) v)).trans
            (SSet.const_app_vertex _ _))))
    ((NatTrans.naturality_apply H (SimplexCategory.δ 0).op _).symm.trans
      ((congrArg (H.app _) (pairEdge (Edge.id v) intervalEdge).tgt_eq).trans
        ((congrArg (fun t => H.app (op ⦋0⦌) (v, t)) (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) v))))

include hz in
/-- The component at the object of constancy is degenerate. -/
theorem homotopyComponent_self :
    (homotopyComponent H h₀ h₁ z).edge = (Edge.id z).edge :=
  (congrArg (fun t => H.app (op ⦋1⦌) (t, intervalEdge.{u}.edge))
    (show (Edge.id z).edge = (SSet.const z : (Δ[1] : SSet.{u}) ⟶ Y).app (op ⦋1⦌)
      intervalEdge.{u}.edge from (const_app_one_eq_σ z _).symm)).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hz (op ⦋1⦌)) _).trans
      (const_app_one_eq_σ z _))

include hz in
/-- **The component at an object followed by an edge back is the identity** in the category. -/
theorem homEquiv_component_comp {v : Y _⦋0⦌} (e : Edge v z) :
    nerve.homEquiv ((homotopyComponent H h₀ h₁ v).map G) ≫ nerve.homEquiv (e.map G) = 𝟙 _ := by
  let P := pairEdge e intervalEdge.{u}
  have hd : ∀ (E : Edge (X := Y ⊗ (Δ[1] : SSet.{u})) (v, stdSimplex.obj₀Equiv.symm 0)
      (z, stdSimplex.obj₀Equiv.symm 1)), Y.δ 1 (H.app _ E.edge) = z ∧
        Y.δ 0 (H.app _ E.edge) = z := fun E => ⟨
    (NatTrans.naturality_apply H (SimplexCategory.δ 1).op _).symm.trans
      ((congrArg (H.app _) E.src_eq).trans
        (((congrArg (fun t => H.app (op ⦋0⦌) (v, t)) (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) v)).trans
            (SSet.const_app_vertex _ _))),
    (NatTrans.naturality_apply H (SimplexCategory.δ 0).op _).symm.trans
      ((congrArg (H.app _) E.tgt_eq).trans
        ((congrArg (fun t => H.app (op ⦋0⦌) (z, t)) (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) z)))⟩
  let d : Edge z z := Edge.mk (H.app _ P.edge) (hd P).1 (hd P).2
  let cA := pairCompStruct (Edge.CompStruct.idComp e) (Edge.CompStruct.compId intervalEdge.{u})
  let cB := pairCompStruct (Edge.CompStruct.compId e) (Edge.CompStruct.idComp intervalEdge.{u})
  have hf : ∀ {a b c : (Y ⊗ (Δ[1] : SSet.{u})) _⦋0⦌} {p : Edge a b} {q : Edge b c}
      {r : Edge a c} (C : Edge.CompStruct p q r), Y.δ 2 (H.app _ C.simplex) = H.app _ p.edge ∧
        Y.δ 0 (H.app _ C.simplex) = H.app _ q.edge ∧ Y.δ 1 (H.app _ C.simplex) = H.app _ r.edge :=
    fun C => ⟨(NatTrans.naturality_apply H (SimplexCategory.δ 2).op _).symm.trans
        (congrArg (H.app _) C.d₂),
      (NatTrans.naturality_apply H (SimplexCategory.δ 0).op _).symm.trans
        (congrArg (H.app _) C.d₀),
      (NatTrans.naturality_apply H (SimplexCategory.δ 1).op _).symm.trans
        (congrArg (H.app _) C.d₁)⟩
  let TA : Edge.CompStruct (homotopyComponent H h₀ h₁ v) e d :=
    Edge.CompStruct.mk (H.app _ cA.simplex) (hf cA).1
      ((hf cA).2.1.trans ((congrArg (fun t => H.app (op ⦋1⦌) (e.edge, t))
        (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans (app_one_time H h₁ e.edge))) (hf cA).2.2
  let TB : Edge.CompStruct (Edge.id z) (homotopyComponent H h₀ h₁ z) d :=
    Edge.CompStruct.mk (H.app _ cB.simplex)
      ((hf cB).1.trans ((congrArg (fun t => H.app (op ⦋1⦌) (e.edge, t))
        (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans ((app_zero_time H h₀ e.edge).trans
          (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Y.map φ.op z) (Subsingleton.elim _ _)))))
      (hf cB).2.1 (hf cB).2.2
  have eA := nerve.homEquiv_comp (TA.map G)
  have eB := nerve.homEquiv_comp (TB.map G)
  have hs : homotopyComponent H h₀ h₁ z = Edge.id z :=
    Edge.ext (homotopyComponent_self H h₀ h₁ hz)
  rw [hs, Edge.map_id] at eB
  exact eA.trans (eB.symm.trans (((congrArg₂ (· ≫ ·) (nerve.homEquiv_id _)
    (nerve.homEquiv_id _))).trans (Category.comp_id _)))

include hz in
/-- **The component at an initial object is an isomorphism** in the category, when every map
between the images of that object comes from an edge. -/
theorem isIso_component_of_isHomInitial {v : Y _⦋0⦌} (hv : IsHomInitial Y v)
    (hfull : ∀ m : nerveEquiv (G.app _ v) ⟶ nerveEquiv (G.app _ v),
      ∃ g : Edge v v, nerve.homEquiv (g.map G) = m) :
    IsIso (nerve.homEquiv ((homotopyComponent H h₀ h₁ v).map G)) := by
  obtain ⟨a⟩ := nonempty_hom_of_trivialFibrations_toUnit (hv z)
  obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ a
  obtain ⟨g, hg⟩ :=
    hfull (nerve.homEquiv (e.map G) ≫ nerve.homEquiv ((homotopyComponent H h₀ h₁ v).map G))
  refine ⟨⟨nerve.homEquiv (e.map G), homEquiv_component_comp G H h₀ h₁ hz e, ?_⟩⟩
  rw [← hg, homEquiv_map_eq_of_isHomInitial G hv g (Edge.id v), Edge.map_id]
  exact nerve.homEquiv_id _

end LanglandsSpectral

end
