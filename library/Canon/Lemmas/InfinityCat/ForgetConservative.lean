import Canon.InfinityCat.Conservative
import Canon.InfinityCat.LeftModules
import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.AlgebraConservative
import Canon.Lemmas.InfinityCat.CutBaseChange

/-!
# The forgetful maps from algebras and from modules are conservative

A morphism of algebras, commutative algebras or left modules over a fixed algebra is invertible
as soon as the morphism of underlying objects is (Lurie, *Higher algebra*, Lemma 3.2.2.6 and
Corollary 4.2.3.2).

## Main results

* `InfinityCat.isConservative_associativeAlgebraForget`
* `InfinityCat.isConservative_commutativeAlgebraForget`
* `InfinityCat.isConservative_leftModulesForget`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.LocalizationExistence (pairEdge pairCompStruct isInvertibleEdge_app)

namespace InfinityCat

/-- An edge is invertible if its image under a monomorphism is invertible, lies over a degenerate
edge and the range contains the simplices over it between its ends. -/
theorem isInvertibleEdge_of_mono {Y X S : SSet.{u}} (i : Y ⟶ X) [Mono i] (p : X ⟶ S)
    [InnerFibration p] {s : S _⦋0⦌} {x y : Y _⦋0⦌} (e : Edge x y)
    (hs : p.app _ (i.app _ e.edge) = S.σ 0 s)
    (hZ : ∀ {n : ℕ} (a : X _⦋n⦌), p.app _ a = S.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op s →
      (∀ v : ⦋0⦌ ⟶ ⦋n⦌, X.map v.op a = i.app _ x ∨ X.map v.op a = i.app _ y) →
        a ∈ (Subcomplex.range i).obj _)
    (he : IsInvertibleEdge (e.map i)) : IsInvertibleEdge e := by
  obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := isInvertibleEdge_subcomplex p (Subcomplex.range i)
    (e.map (Subcomplex.toRange i)) hs hZ he
  let j := inv (Subcomplex.toRange i)
  have hj : ∀ {n : SimplexCategoryᵒᵖ} (a : Y.obj n),
      j.app n ((Subcomplex.toRange i).app n a) = a := fun a =>
    (NatTrans.comp_app_apply _ _ _ _).symm.trans
      (congrArg (fun φ : Y ⟶ Y => φ.app _ a) (IsIso.hom_inv_id _))
  let g' : Edge y x :=
    Edge.mk (g.map j).edge ((g.map j).src_eq.trans (hj y)) ((g.map j).tgt_eq.trans (hj x))
  let l' : Edge y x :=
    Edge.mk (l.map j).edge ((l.map j).src_eq.trans (hj y)) ((l.map j).tgt_eq.trans (hj x))
  exact ⟨g', l',
    ⟨Edge.CompStruct.mk (j.app _ σ.simplex) ((σ.map j).d₂.trans (hj _)) (σ.map j).d₀
      ((σ.map j).d₁.trans ((σ_naturality_apply j 0 _).trans (congrArg (Y.σ 0) (hj x))))⟩,
    ⟨Edge.CompStruct.mk (j.app _ τ.simplex) (τ.map j).d₂ ((τ.map j).d₀.trans (hj _))
      ((τ.map j).d₁.trans ((σ_naturality_apply j 0 _).trans (congrArg (Y.σ 0) (hj y))))⟩⟩

/-- A pair of invertible edges is an invertible edge of the product. -/
theorem isInvertibleEdge_tensor {A B : SSet.{u}} {x y : A _⦋0⦌} {x' y' : B _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y'} (h : IsInvertibleEdge e) (h' : IsInvertibleEdge e') :
    IsInvertibleEdge (pairEdge e e') := by
  obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := h
  obtain ⟨g', l', ⟨σ'⟩, ⟨τ'⟩⟩ := h'
  refine ⟨pairEdge g g', pairEdge l l', ?_, ?_⟩
  · exact ⟨Edge.CompStruct.mk (X := A ⊗ B) (σ.simplex, σ'.simplex) (Prod.ext σ.d₂ σ'.d₂)
      (Prod.ext σ.d₀ σ'.d₀) (Prod.ext σ.d₁ σ'.d₁)⟩
  · exact ⟨Edge.CompStruct.mk (X := A ⊗ B) (τ.simplex, τ'.simplex) (Prod.ext τ.d₂ τ'.d₂)
      (Prod.ext τ.d₀ τ'.d₀) (Prod.ext τ.d₁ τ'.d₁)⟩

/-- The forgetful map from the algebras in a monoidal infinity-category is conservative. -/
theorem isConservative_algebraForget {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1} [IsDeltaMonoidal 1 p] :
    IsConservative (algebraForget p) := by
  intro x y e he
  let p' : C ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := p
  have : InnerFibration p' := (IsDeltaMonoidal.isCoCartesianFibration (n := 1) (p := p)).1
  have : SSet.Quasicategory C := quasicategory_of_innerFibration p'
  exact isInvertibleEdge_deltaAlg e
    ((isInvertibleEdge_iff_edge _).1 (he.map (deltaUnderlying 1 p).ι))

/-- The monoidal infinity-category underlying a symmetric monoidal one is monoidal. -/
theorem isDeltaMonoidal_associativeMonoidal {V : SSet.{u}} (q : V ⟶ NFin.{u})
    [hq : IsSymmetricMonoidal q] : IsDeltaMonoidal 1 (associativeMonoidal q) :=
  isDeltaMonoidal_of_isPullback_cut (IsPullback.of_hasPullback q (NDelta.cut.{u} 1)) hq

/-- The underlying infinity-category is unchanged by passing to the monoidal one. -/
theorem isIso_associativeUnderlying {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    IsIso (associativeUnderlying q) := by
  obtain ⟨e, he⟩ := exists_deltaUnderlying_iso_of_isPullback_cut
    (IsPullback.of_hasPullback q (NDelta.cut.{u} 1))
  rw [show associativeUnderlying q = e.hom from (cancel_mono (underlying q).ι).1 he.symm]
  exact ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- The forgetful map from the associative algebras in a symmetric monoidal infinity-category is
conservative. -/
theorem isConservative_associativeAlgebraForget {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    [IsSymmetricMonoidal q] : IsConservative (associativeAlgebraForget q) := by
  intro x y e he
  have := isDeltaMonoidal_associativeMonoidal q
  have := isIso_associativeUnderlying q
  refine isConservative_algebraForget e (isInvertibleEdge_of_edge_eq ?_
    (he.map (inv (associativeUnderlying q))))
  exact congrArg (fun φ : algebraObjects (associativeMonoidal q) ⟶ _ => φ.app _ e.edge)
    (show associativeAlgebraForget q ≫ inv (associativeUnderlying q) =
      algebraForget (associativeMonoidal q) by simp [associativeAlgebraForget])

/-- The forgetful map from the commutative algebras is conservative. -/
theorem isConservative_commutativeAlgebraForget {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    [IsSymmetricMonoidal q] : IsConservative (commutativeAlgebraForget q) := by
  intro x y e he
  let q' : V ⟶ nerve FinPtd.{u} := q
  have : InnerFibration q' := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : SSet.Quasicategory V := quasicategory_of_innerFibration q'
  exact isInvertibleEdge_operadAlgebras e
    ((isInvertibleEdge_iff_edge _).1 (he.map (underlying q).ι))

/-- The forgetful map from the left modules over an algebra is conservative. -/
theorem isConservative_leftModulesForget {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    (hr : IsLeftTensored p r) (a : (algebraObjects p) _⦋0⦌) :
    IsConservative (leftModulesForget p r a) := by
  intro x y e he
  have := hr.isIsofibration.2.2.1
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have : InnerFibration π := hr.isCoCartesianFibration.1
  let p' : A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := p
  have : InnerFibration p' := hr.isDeltaMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory M := quasicategory_of_innerFibration π
  have he₀ : M.IsInvertibleEdge
      ((evalAt M (NDelta.pt fun _ : Fin 1 => ⦋0⦌)).app _ e.edge.1.1) :=
    (isInvertibleEdge_iff_edge _).1 (he.map (tensoredUnderlying p r).ι)
  have hrε : ((ihom (NDelta.{u} 1)).map r).app _ e.edge.1.1 =
      ((ihom (NDelta.{u} 1)).obj A).σ 0 a.1 :=
    congrArg Subtype.val (eq_σ_of_mem_fibre e.edge.2)
  have hε : ((ihom (NDelta.{u} 1)).map π).app _ e.edge.1.1 =
      ((ihom (NDelta.{u} 1)).obj (NDelta.{u} 1)).σ 0
        (homVertexEquiv (NDelta.{u} 1) (NDelta.{u} 1) (𝟙 _)) :=
    eq_σ_of_mem_fibre e.edge.1.2.1
  have comps : ∀ b : (NDelta.{u} 1) _⦋0⦌,
      M.IsInvertibleEdge ((evalAt M b).app _ e.edge.1.1) := by
    intro b
    obtain ⟨⟨⟨I⟩⟩, rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨n, rfl⟩ : ∃ n, (fun _ : Fin 1 => ⦋n⦌) = I :=
      ⟨(I 0).len, funext fun i => (Subsingleton.elim i 0).symm ▸ SimplexCategory.ext rfl⟩
    obtain ⟨F, hF, hE⟩ := hr.segal n
    have hmem := evalAt_mem_fibre (p := π) (u := 𝟙 _) hε (NDelta.pt fun _ : Fin 1 => ⦋n⦌)
    let L := Edge.mk' (X := (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}))
      (⟨_, hmem⟩ : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) _⦋1⦌)
    have hlast : NDelta.IsLastVertexEdge (NDelta.lastVertexEdge.{u} n).edge := by
      refine ⟨fun k i => ?_, rfl⟩
      fin_cases i
      rfl
    have hc : ∀ w : leftModulesOver p r a _⦋0⦌, IsCoCartesianEdge (r ≫ p)
        (((homVertexEquiv _ M).symm w.1.1).app _ (NDelta.lastVertexEdge n).edge) := fun w =>
      ((vertex_mem_fullSubcomplex_iff _).1 w.1.2.2).isCoCartesianEdge _ hlast
    have hLF : IsInvertibleEdge (L.map F) :=
      IsAssociatedFunctor.isInvertibleEdge_map_evalAt (p := π) (u := 𝟙 _)
        (e.map ((fibre (leftModulesToAlgebras p r) a).ι ≫ (leftModules p r).ι)) hε
        (NDelta.lastVertexEdge n) hF (hc x) (hc y) he₀ L rfl
    have hLr : IsInvertibleEdge (L.map (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌))) := by
      let v : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋n⦌
      have e₁ : (L.map (fibreMap r rfl v)).edge.1 =
          A.σ 0 ((evalAt A v).app _ a.1) := by
        refine Eq.trans ?_ (σ_naturality_apply (evalAt A v) 0 a.1)
        refine Eq.trans ?_ (congrArg ((evalAt A v).app _) hrε)
        have h := congrArg (fun φ => φ.app _ (((SSet.const v : _ ⟶ NDelta.{u} 1).app _ e.edge.1.1,
          e.edge.1.1) : (NDelta.{u} 1 ⊗ _ : SSet.{u}) _⦋1⦌)) ((ihom.ev (NDelta.{u} 1)).naturality r)
        exact h.symm
      let w := (fibre p v : SSet.{u}).δ 1 (L.map (fibreMap r rfl v)).edge
      have hw : w.1 = (evalAt A v).app _ a.1 :=
        (congrArg (A.δ 1) e₁).trans (δ_comp_σ_succ_apply (0 : Fin 1) _)
      refine isInvertibleEdge_of_edge_eq (f := Edge.id w) (Subtype.ext ?_) (isInvertibleEdge_id w)
      exact ((congrArg (A.σ 0) hw).trans e₁.symm :)
    have hLp : IsInvertibleEdge
        (L.map (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F)) :=
      isInvertibleEdge_of_edge_eq (f := pairEdge
        (L.map (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌))) (L.map F)) rfl
        (isInvertibleEdge_tensor hLr hLF)
    have := hE.1
    exact isInvertibleEdge_app (fibre (r ≫ p) _).ι
      ((isInvertibleEdge_iff_edge L).1 (hE.isInvertibleEdge_of_map L hLp))
  let ι : leftModulesOver p r a ⟶ (ihom (NDelta.{u} 1)).obj M :=
    (fibre (leftModulesToAlgebras p r) a).ι ≫ (leftModules p r).ι
  refine isInvertibleEdge_of_mono ι ((ihom (NDelta.{u} 1)).map r) e hrε (fun b hb hv => ?_) ?_
  · have hm : b ∈ (leftModules p r).obj _ := by
      refine ⟨(Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨SimplexCategory.const _ ⦋0⦌ 0, ?_⟩, fun v => ?_⟩
      · refine Eq.trans ?_ (congrArg (fun φ => φ.app _ b)
          ((ihom (NDelta.{u} 1)).map_comp r p)).symm
        refine Eq.trans ?_ (congrArg (((ihom (NDelta.{u} 1)).map p).app _) hb).symm
        refine Eq.trans ?_ (NatTrans.naturality_apply ((ihom (NDelta.{u} 1)).map p) _ a.1).symm
        refine congrArg _ ?_
        obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 a.2.1
        exact ((congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ => ((ihom (NDelta.{u} 1)).obj (NDelta.{u} 1)).map g.op
          (homVertexEquiv (NDelta.{u} 1) (NDelta.{u} 1) (𝟙 _))) (Subsingleton.elim f (𝟙 _))).trans
            (Functor.map_id_apply _ _ _)).symm.trans hf
      · rcases hv v with h | h
        · exact Eq.mpr (congrArg (· ∈ _) h) ((vertex_mem_fullSubcomplex_iff _).1 x.1.2.2)
        · exact Eq.mpr (congrArg (· ∈ _) h) ((vertex_mem_fullSubcomplex_iff _).1 y.1.2.2)
    have hf : (⟨b, hm⟩ : (leftModules p r : SSet.{u}) _⦋_⦌) ∈
        (fibre (leftModulesToAlgebras p r) a).obj _ :=
      (Subcomplex.mem_ofSimplex_obj_iff a _).2 ⟨_, Subtype.ext hb.symm⟩
    exact ⟨⟨⟨b, hm⟩, hf⟩, rfl⟩
  · exact (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components (e.map ι) comps)

end InfinityCat
