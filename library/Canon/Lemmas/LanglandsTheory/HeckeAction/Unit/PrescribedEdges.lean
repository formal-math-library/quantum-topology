import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension

/-!
# Transports with prescribed components

In a coCartesian fibration a map over a vertex and coCartesian edges over an edge out of it, one
from each of its vertices, extend to a transport with these components.

## Main results

* `LanglandsTheory.exists_transport_with_components`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace LanglandsTheory

variable {T X S : SSet.{w}}

/-- The vertex of a simplex at the start. -/
def startVertex {d : SimplexCategoryᵒᵖ} (b : T.obj d) : T _⦋0⦌ :=
  T.map (SimplexCategory.const ⦋0⦌ d.unop 0).op b

variable (T) in
/-- The degenerate simplices of vertices. -/
def degenerateVertices : T.Subcomplex where
  obj d := {b | ∀ v : ⦋0⦌ ⟶ d.unop, b = T.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (T.map v.op b)}
  map {d d'} φ := by
    intro b hb v
    refine (congrArg (T.map φ) (hb (v ≫ φ.unop))).trans ?_
    simp only [← ConcreteCategory.comp_apply, ← T.map_comp]
    refine congrArg (fun g : d ⟶ d' => T.map g b) (Quiver.Hom.unop_inj ?_)
    simp only [unop_comp, Quiver.Hom.unop_op, ← Category.assoc]
    exact congrArg (fun g : d'.unop ⟶ ⦋0⦌ => (g ≫ v) ≫ φ.unop) (Subsingleton.elim _ _)

/-- The vertex at the start of a face of such a simplex. -/
theorem startVertex_map {d d' : SimplexCategoryᵒᵖ} (φ : d ⟶ d') {b : T.obj d}
    (hb : b ∈ (degenerateVertices T).obj d) : startVertex (T.map φ b) = startVertex b := by
  refine (congrArg startVertex (congrArg (T.map φ) (hb (SimplexCategory.const _ _ 0)))).trans ?_
  simp only [startVertex, ← ConcreteCategory.comp_apply, ← T.map_comp]
  refine congrArg (fun g : d ⟶ op ⦋0⦌ => T.map g b) (Quiver.Hom.unop_inj ?_)
  simp only [unop_comp, Quiver.Hom.unop_op, ← Category.assoc]
  exact (congrArg (· ≫ SimplexCategory.const ⦋0⦌ d.unop 0) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
    (Category.id_comp _)

variable [Quasicategory S] {p : X ⟶ S}

/-- **Transports with prescribed components.** -/
theorem exists_transport_with_components (hp : IsCoCartesianFibration p) (i : T ⟶ X)
    (φ : (Δ[1] : SSet.{w}) ⟶ S)
    (hi : i ≫ p = SSet.const (φ.app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2))))
    (e : T _⦋0⦌ → X _⦋1⦌) (he₁ : ∀ x, X.δ 1 (e x) = i.app _ x)
    (hep : ∀ x, p.app _ (e x) = SSet.yonedaEquiv φ) (hec : ∀ x, IsCoCartesianEdge p (e x)) :
    ∃ h : T ⊗ Δ[1] ⟶ X, ι₀ ≫ h = i ∧ h ≫ p = snd T Δ[1] ≫ φ ∧
      ∀ x, h.app (op ⦋1⦌) (T.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)) = e x := by
  have := hp.1
  let z : (Δ[1] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  let A := degenerateVertices T
  let Z := (Subcomplex.ofSimplex z).preimage (snd T Δ[1])
  let Y := A.preimage (fst T Δ[1])
  let fA : (Y : SSet.{w}) ⟶ X :=
    { app := fun d => ↾fun y => (SSet.yonedaEquiv.symm (e (startVertex y.1.1))).app d y.1.2
      naturality := fun d d' f => ConcreteCategory.hom_ext _ _ fun y => by
        change (SSet.yonedaEquiv.symm (e (startVertex (T.map f y.1.1)))).app d'
          ((Δ[1] : SSet.{w}).map f y.1.2) = _
        rw [startVertex_map f (show y.1.1 ∈ A.obj d from y.2)]
        exact NatTrans.naturality_apply (SSet.yonedaEquiv.symm (e (startVertex y.1.1))) f y.1.2 }
  have hz : ∀ (d : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{w}).obj d),
      t ∈ (Subcomplex.ofSimplex z).obj d →
        t = (SSet.const z : (Δ[0] : SSet.{w}) ⟶ Δ[1]).app d
          (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) := fun d t ht =>
    stdSimplex.ext _ _ fun k => by
      have h := vertex_of_mem_ofSimplex_vertex z ht (SimplexCategory.const _ _ k)
      exact congrArg (fun w : (Δ[1] : SSet.{w}) _⦋0⦌ => stdSimplex.obj₀Equiv w) h
  have hstart : ∀ (d : SimplexCategoryᵒᵖ) (y : (Y : SSet.{w}).obj d),
      y.1.2 ∈ (Subcomplex.ofSimplex z).obj d → fA.app d y = i.app d y.1.1 := fun d y hy => by
    have h₀ : (SSet.const z : (Δ[0] : SSet.{w}) ⟶ Δ[1]) ≫
        SSet.yonedaEquiv.symm (e (startVertex y.1.1)) =
          SSet.const (i.app _ (startVertex y.1.1)) := by
      rw [SSet.const_comp, InfinityCat.yonedaEquiv_symm_app_zero, he₁]
    refine (congrArg (fun t => (SSet.yonedaEquiv.symm (e (startVertex y.1.1))).app d t)
      (hz d _ hy)).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) _).trans ?_)
    refine Eq.trans ?_ (congrArg (i.app d) (y.2 (SimplexCategory.const _ _ 0))).symm
    exact (NatTrans.naturality_apply i (SimplexCategory.const d.unop ⦋0⦌ 0).op _).symm
  obtain ⟨k, hkZ, hkY⟩ := exists_desc_sup Z Y (Subfunctor.ι _ ≫ fst _ _ ≫ i) fA
    fun d x hx hy => (hstart d ⟨x, hy⟩ hx).symm
  let P := A.unionProd (Subcomplex.ofSimplex z)
  let f : (P : SSet.{w}) ⟶ X := Subcomplex.lift P.ι (B := Z ⊔ Y) (by
    rintro d _ ⟨x, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).1 x.2) ≫ k
  have hfZ : ∀ {d} (x : (P : SSet.{w}).obj d) (h : x.1.2 ∈ (Subcomplex.ofSimplex z).obj d),
      f.app d x = i.app d x.1.1 := fun {d} x h => hkZ d x.1 h
  have hfY : ∀ {d} (x : (P : SSet.{w}).obj d) (h : x.1.1 ∈ A.obj d),
      f.app d x = (SSet.yonedaEquiv.symm (e (startVertex x.1.1))).app d x.1.2 :=
    fun {d} x h => hkY d x.1 h
  obtain ⟨h, hPh, hhp, -⟩ := exists_transport_from_vertex_zero hp 1 A (∅ : Set (T _⦋1⦌))
    (snd T Δ[1] ≫ φ) f
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 x.2 with hx | hx
      · refine (congrArg (p.app d) (hfZ x hx)).trans
          ((ConcreteCategory.congr_hom (NatTrans.congr_app hi d) x.1.1).trans ?_)
        refine Eq.trans ?_ (congrArg (φ.app d) (hz d _ hx)).symm
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          (SSet.const_comp z φ : (SSet.const z : (Δ[0] : SSet.{w}) ⟶ _) ≫ φ = _) d) _).symm
      · refine (congrArg (p.app d) (hfY x hx)).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app
          (SSet.yonedaEquiv_symm_comp (e (startVertex x.1.1)) p) d) x.1.2).trans ?_
        rw [hep, Equiv.symm_apply_apply]
        rfl)
    (fun ε hε => by
      rcases hε with ⟨h, -⟩ | ⟨-, b, hb⟩
      · exact absurd h (Set.notMem_empty _)
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 ε.2 with hx | hx
      · rw [hfZ ε hx, hb, σ_naturality_apply]
        exact isCoCartesianEdge_σ hp.1 _
      · rw [hfY ε hx, hb]
        have ht : ε.1.2 = stdSimplex.objEquiv.symm (𝟙 _) ∨
            ∃ v, ε.1.2 = (Δ[1] : SSet.{w}).σ 0 v := by
          have hm := (stdSimplex.asOrderHom ε.1.2).monotone (Fin.zero_le (1 : Fin 2))
          by_cases he : stdSimplex.asOrderHom ε.1.2 0 = stdSimplex.asOrderHom ε.1.2 1
          · refine Or.inr ⟨stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom ε.1.2 0),
              stdSimplex.ext _ _ fun i => ?_⟩
            fin_cases i
            exacts [rfl, he.symm]
          · refine Or.inl (stdSimplex.ext _ _ fun i => ?_)
            change stdSimplex.asOrderHom ε.1.2 i = i
            revert he hm
            generalize h₀ : stdSimplex.asOrderHom ε.1.2 0 = a₀
            generalize h₁ : stdSimplex.asOrderHom ε.1.2 1 = a₁
            intro he hm
            fin_cases i <;> fin_cases a₀ <;> fin_cases a₁ <;> simp_all
        rcases ht with ht | ⟨v, hv⟩
        · rw [ht, show startVertex (T.σ 0 b) = b from ?_]
          · exact (congrArg (IsCoCartesianEdge p) (SSet.yonedaEquiv.apply_symm_apply _)).mpr (hec b)
          · simp only [startVertex, SimplicialObject.σ, ← ConcreteCategory.comp_apply,
              ← T.map_comp, ← op_comp]
            exact (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ => T.map g.op b)
              (Subsingleton.elim _ (𝟙 _))).trans (ConcreteCategory.congr_hom (T.map_id _) _)
        · rw [hv, σ_naturality_apply]
          exact isCoCartesianEdge_σ hp.1 _)
  refine ⟨h, ?_, hhp, fun x => ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun b => ?_
    have hb : ((b, (SSet.const z : T ⟶ Δ[1]).app d b) : (T ⊗ Δ[1] : SSet.{w}).obj d).2 ∈
        (Subcomplex.ofSimplex z).obj d :=
      (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hPh d)
      ⟨_, (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hb)⟩).trans (hfZ _ hb)
  · have hx : T.σ 0 x ∈ A.obj (op ⦋1⦌) := fun v => by
      simp only [SimplicialObject.σ, ← ConcreteCategory.comp_apply, ← T.map_comp, ← op_comp]
      exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => T.map g.op x) (Subsingleton.elim _ _)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hPh (op ⦋1⦌))
      ⟨(T.σ 0 x, _), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx)⟩).trans ((hfY _ hx).trans ?_)
    rw [show startVertex (T.σ 0 x) = x by
      simp only [startVertex, SimplicialObject.σ, ← ConcreteCategory.comp_apply, ← T.map_comp,
        ← op_comp]
      exact (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ => T.map g.op x) (Subsingleton.elim _ (𝟙 _))).trans
        (ConcreteCategory.congr_hom (T.map_id _) _)]
    exact SSet.yonedaEquiv.apply_symm_apply _

end LanglandsTheory

end
