import Canon.Lemmas.InfinityCat.PointwiseAdjoint.CommaSquares
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.RelativeCylinderLift

/-!
# Lifting along maps of comma categories given by squares

A square whose sides are inner fibrations gives an inner fibration between comma categories, and
an edge downstairs lifts from a given start to its end as soon as its object part lifts to an edge
with invertible image: the square of arrows then lifts by transport.

## Main results

* `InfinityCat.overObjects.innerFibration_mapSquare`.
* `InfinityCat.overObjects.exists_vertex_lift`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.overObjects

variable {C D C' D' : SSet.{u}} {F : C ⟶ D} {F' : C' ⟶ D'} {d : D _⦋0⦌} {d' : D' _⦋0⦌}
  {a : C ⟶ C'} {b : D ⟶ D'} {h : F ≫ b = a ≫ F'} {hd : b.app _ d = d'}

/-- The ends lie in the boundary part of a cylinder. -/
private theorem mem_ends {B : SSet.{u}} (S : B.Subcomplex) {e : SimplexCategoryᵒᵖ} (q : B.obj e)
    (j : Fin 2) : (q, endSimplex e j) ∈
      (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj e :=
  (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
    ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))

/-- **A square of inner fibrations gives an inner fibration.** -/
theorem innerFibration_mapSquare [InnerFibration a] [InnerFibration b] :
    InnerFibration (mapSquare a b h hd) := by
  refine ⟨?_⟩
  rintro A B j ⟨i, h0, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  let S : (Δ[_] : SSet.{u}).Subcomplex := Λ[_, i]
  have := mem_innerFibrations a S.ι ⟨i, h0, hn⟩
  have sqa : CommSq (σ ≫ base F d) S.ι a (τ ≫ base F' d') := ⟨by
    rw [Category.assoc, ← comp_mapSquare_base (hd := hd) (h := h), ← Category.assoc, sq.w,
      Category.assoc]⟩
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S (homotopy σ) (g₀ := sqa.lift ≫ F)
    (g₁ := SSet.const d)
    (by rw [ι₀_homotopy, ← Category.assoc S.ι, sqa.fac_left])
    (by rw [ι₁_homotopy, comp_const])
  have : HasLiftingProperty (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι b :=
    innerAnodyneExtensions_unionProd_ι' S _ (innerAnodyneExtensions.horn_ι h0 hn) b
      (mem_innerFibrations b)
  have h₀ : (sqa.lift ≫ F) ≫ b = ι₀ ≫ homotopy τ := by
    rw [ι₀_homotopy, Category.assoc, h, reassoc_of% sqa.fac_right, Category.assoc]
  have h₁ : SSet.const d ≫ b = (ι₁ ≫ homotopy τ : Δ[_] ⟶ D') := by
    rw [ι₁_homotopy, const_comp, hd]
  have hS : homotopy σ ≫ b = (S.ι ▷ Δ[1]) ≫ homotopy τ := by
    rw [← homotopy_comp_mapSquare (h := h) (hd := hd), sq.w, homotopy_comp]
  have sqb : CommSq f (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι b (homotopy τ) := ⟨by
    ext e ⟨⟨q, t⟩, ht⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 ht with hb | hq
    · obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary hb
      obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j
      · exact (congrArg (b.app e) (hf₀ e _ rfl)).trans (congrArg (fun φ => φ.app e q) h₀)
      · exact (congrArg (b.app e) (hf₁ e _ rfl)).trans (congrArg (fun φ => φ.app e q) h₁)
    · exact (congrArg (b.app e) (hfS e _ hq)).trans
        (congrArg (fun φ => φ.app e (⟨q, hq⟩, t)) hS)⟩
  refine ⟨⟨⟨mk sqa.lift sqb.lift ?_ ?_, hom_ext ?_ ?_, hom_ext ?_ ?_⟩⟩⟩
  · ext e q
    exact (congrArg (fun φ => φ.app e ⟨_, mem_ends S q 0⟩) sqb.fac_left).trans (hf₀ e _ rfl)
  · ext e q
    exact (congrArg (fun φ => φ.app e ⟨_, mem_ends S q 1⟩) sqb.fac_left).trans (hf₁ e _ rfl)
  · rw [Category.assoc, mk_base]
    exact sqa.fac_left
  · rw [homotopy_comp, homotopy_mk]
    ext e ⟨q, t⟩
    have hq := (Subcomplex.mem_unionProd_iff S (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
      ((q.1, t) : (_ ⊗ Δ[1] : SSet.{u}).obj e)).2 (Or.inr q.2)
    exact (congrArg (fun φ => φ.app e ⟨_, hq⟩) sqb.fac_left).trans (hfS e ⟨_, hq⟩ q.2)
  · rw [Category.assoc, comp_mapSquare_base, ← Category.assoc, mk_base, sqa.fac_right]
  · rw [homotopy_comp_mapSquare, homotopy_mk, sqb.fac_right]

/-- **Lifting a vertex along an edge.** An edge downstairs starting at an image lifts at its end
as soon as its object part lifts to an edge of `C` with invertible image in `D`. -/
theorem exists_vertex_lift [InnerFibration b] [Quasicategory D'] (w₀ : Δ[0] ⟶ overObjects F d)
    (e' : Δ[1] ⟶ overObjects F' d')
    (he' : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ e' = w₀ ≫ mapSquare a b h hd)
    (e : Δ[1] ⟶ C) (he₀ : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ e = w₀ ≫ base F d)
    (hea : e ≫ a = e' ≫ base F' d')
    (hinv : Nonempty (Edge.mk' (SSet.yonedaEquiv (e ≫ F))).InvStruct) :
    ∃ w : Δ[0] ⟶ overObjects F d,
      w ≫ mapSquare a b h hd = SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ e' := by
  let P : (Δ[1] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    (⊥ : (Δ[1] : SSet.{u}).Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let G : ((⊥ : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ D :=
    { app := fun d => TypeCat.ofHom fun x => x.1.2.elim
      naturality := fun d d' f => by
        ext x
        exact x.1.2.elim }
  obtain ⟨f, hf₀, hf₁, -⟩ := exists_glueEnds (⊥ : (Δ[1] : SSet.{u}).Subcomplex) G
    (g₀ := e ≫ F) (g₁ := SSet.const d) (by ext d x; exact x.2.elim) (by ext d x; exact x.2.elim)
  let g : Δ[1] ⊗ ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ D :=
    Subcomplex.lift (Δ[1] ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) (B := P) (by
      rintro k _ ⟨⟨t, y⟩, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl y.2)) ≫ f
  let v₀ : (Δ[1] : SSet.{u}) ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hA : ∀ y : (Δ[1] : SSet.{u}) _⦋0⦌, y ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) :=
    fun y => by simp [boundary_obj_eq_univ]
  have hv : (lift v₀ (𝟙 Δ[1]) ≫ homotopy w₀) ≫ b =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ homotopy e' := by
    rw [Category.assoc, ← homotopy_comp_mapSquare (h := h) (hd := hd), ← he', homotopy_comp,
      lift_whiskerRight_assoc, comp_const]
  have hs : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ e ≫ F = ι₀ ≫ homotopy w₀ := by
    rw [ι₀_homotopy, ← Category.assoc, he₀]
  have hb₀ : (e ≫ F) ≫ b = ι₀ ≫ homotopy e' := by
    rw [ι₀_homotopy, Category.assoc, h, reassoc_of% hea, Category.assoc]
  have hb₁ : SSet.const d ≫ b = (ι₁ ≫ homotopy e' : Δ[1] ⟶ D') := by
    rw [ι₁_homotopy, const_comp, hd]
  obtain ⟨l, hlA, hl₀, hlb⟩ := exists_lift_homotopy_zero (p := b)
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) hA g (lift v₀ (𝟙 Δ[1]) ≫ homotopy w₀) (homotopy e')
    (by
      ext k ⟨y, hy⟩
      obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary hy
      obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j
      · exact (hf₀ k _ rfl).trans
          (congrArg (fun φ => φ.app k (v₀.app k (endSimplex k 0))) hs)
      · exact (hf₁ k _ rfl).trans
          (congrArg (fun φ => φ.app k (v₀.app k (endSimplex k 1))) (ι₁_homotopy w₀)).symm)
    (by
      ext k ⟨t, ⟨y, hy⟩⟩
      obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary hy
      obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j
      · exact (congrArg (b.app k) (hf₀ k _ rfl)).trans (congrArg (fun φ => φ.app k t) hb₀)
      · exact (congrArg (b.app k) (hf₁ k _ rfl)).trans (congrArg (fun φ => φ.app k t) hb₁))
    hv
    (fun n c _ hcA => by
      have h0 : stdSimplex.asOrderHom c 0 = 0 := (endpoints_of_notMem_boundary hcA).1
      obtain ⟨I⟩ := hinv
      refine isCoCartesianEdge_of_invStruct b ⟨I.ofEq ?_⟩
      refine congrArg SSet.yonedaEquiv ?_
      ext k t
      exact (hf₀ k ⟨(t, ((SSet.const ⟨_, hA _⟩ : (Δ[1] : SSet.{u}) ⟶
          ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u})).app k t).1),
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _
          (hA ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op c))))⟩
        (stdSimplex.ext _ _ fun _ => h0)).symm)
  let v₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  refine ⟨mk (v₁ ≫ e) (v₁ ▷ Δ[1] ≫ l) ?_ ?_, hom_ext ?_ ?_⟩
  · ext k t
    exact (congrArg (fun φ => φ.app k (v₁.app k t, (⟨endSimplex k 0,
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (hA _)⟩ :
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).obj k))) hlA).trans (hf₀ k _ rfl)
  · ext k t
    exact (congrArg (fun φ => φ.app k (v₁.app k t, (⟨endSimplex k 1,
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (hA _)⟩ :
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).obj k))) hlA).trans (hf₁ k _ rfl)
  · rw [Category.assoc, comp_mapSquare_base, ← Category.assoc, mk_base, Category.assoc, hea,
      Category.assoc]
  · rw [homotopy_comp_mapSquare, homotopy_mk, homotopy_comp, Category.assoc, hlb]

end InfinityCat.overObjects
