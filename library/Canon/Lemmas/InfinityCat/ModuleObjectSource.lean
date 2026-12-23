import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.FreeLinear.FibrewiseBackwardLift
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Every object of the acted-on infinity-category is a marked object

Let `f : A ⟶ B` lie over `N(Δᵒᵖ)` between monoidal infinity-categories.  An object of `B` is the
marked source of an object over the empty family of `B`, as tensored over `A` through `f`: the
fibres over `[0]` have a single object up to equivalence, so a coCartesian edge forgetting the
marked vertex can be made to end at the image of any empty family of `A`.

## Main results

* `InfinityCat.IsDeltaMonoidal.exists_edge_fibre_zero`: objects over `[0]` are equivalent.
* `InfinityCat.exists_tensoredUnderlying_source_eq`: the object of `B`, as tensored over `A`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1}

/-- Any two objects over `[0]` of a monoidal infinity-category are joined by an invertible edge
of the fibre. -/
theorem IsDeltaMonoidal.exists_edge_fibre_zero (hq : IsDeltaMonoidal 1 q)
    (x y : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌) :
    ∃ e : Edge x y, IsInvertibleEdge e := by
  obtain ⟨F, -, hqf, -, G, ⟨h, h₀, h₁, hh⟩, -⟩ := hq.segal fun _ => ⦋0⦌
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  have hconst : ∀ a b : Δ[0] ⟶ (∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋0⦌) =>
      (fibre q (NDelta.corolla 1) : SSet.{u})), a = b := fun a b => Pi.hom_ext _ _ isEmptyElim
  have := hqf
  let z (w : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌) := G.app _ ((Pi.lift F).app _ w)
  have hz : z x = z y := congrArg (G.app _) (SSet.yonedaEquiv.symm.injective (hconst _ _))
  let k (w : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌) : Edge w (z w) :=
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ h))
      (by rw [δ_one_component, h₀]; rfl) (by rw [δ_zero_component, h₁]; rfl)
  have hk : ∀ w, IsIso (HomotopyCategory.homMk (k w).toTruncated) := fun w =>
    (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hh w))
  have := hk x
  have := hk y
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (k x).toTruncated ≫
      eqToHom (congrArg (HomotopyCategory.mk
        (V := (truncation 2).obj (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}))) hz) ≫
      inv (HomotopyCategory.homMk (k y).toTruncated))
  exact ⟨e, (isInvertibleEdge_iff_isIso_class e).2 (he ▸ inferInstance)⟩

/-- **Every object is a marked object**: for `f : A ⟶ B` over `N(Δᵒᵖ)` an object of the
underlying infinity-category of `B` is the marked source of an object over the empty family of
`B`, as tensored over `A` through `f`. -/
theorem exists_tensoredUnderlying_source_eq (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    {f : A ⟶ B} (hf : f ≫ q = p) (v : (deltaUnderlying 1 q : SSet.{u}) _⦋0⦌) :
    ∃ b : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) _⦋0⦌,
      (leftModuleOfFunctor.source q f).app _ b.1 = v.1 := by
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  have hinner := hq.isCoCartesianFibration.1
  -- the edge of the base
  let m := NDelta.markedArrow.{u}.app (op ⦋0⦌) s
  have hm₁ : (NDelta.{u} 1).δ 0 (ihomEdge m) = s :=
    (ihomEdge_δ_zero_eq m).trans (congrArg (fun φ => φ.app (op ⦋0⦌) s)
      NDelta.markedArrow_arrowEnd_one)
  have hm₀ : (NDelta.{u} 1).δ 1 (ihomEdge m) = q.app _ v.1 :=
    ((ihomEdge_δ_one_eq m).trans (congrArg (fun φ => φ.app (op ⦋0⦌) s)
      NDelta.markedArrow_arrowEnd_zero)).trans
      ((show NDelta.addMarked.{u}.app (op ⦋0⦌) s = NDelta.corolla 1 from nerveMap_app_mk₀ _ _).trans
        ((vertex_mem_fibre_iff _ _ _).1 v.2).symm)
  obtain ⟨r, hr₀, hrq, hrc⟩ := hq.isCoCartesianFibration.2 v.1 (ihomEdge m) hm₀
  -- an empty family of `A`
  obtain ⟨FA, -, -, -, GA, -, -⟩ := hp.segal fun _ => ⦋0⦌
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  let a := GA.app (op ⦋0⦌) (SSet.yonedaEquiv (Pi.lift isEmptyElim : Δ[0] ⟶ ∏ᶜ fun _ :
    DeltaN.Cell (fun _ : Fin 1 => ⦋0⦌) => (fibre p (NDelta.corolla 1) : SSet.{u})))
  have hfa : q.app _ (f.app _ a.1) = s := by
    rw [← NatTrans.comp_app_apply, hf]
    exact (vertex_mem_fibre_iff _ _ _).1 a.2
  have hw : q.app _ (B.δ 0 r) = s := by
    exact ((δ_naturality_apply q 0 r).trans (congrArg ((NDelta.{u} 1).δ 0) hrq)).trans hm₁
  obtain ⟨e, he⟩ := hq.exists_edge_fibre_zero ⟨B.δ 0 r, (vertex_mem_fibre_iff _ _ _).2 hw⟩
    ⟨f.app _ a.1, (vertex_mem_fibre_iff _ _ _).2 hfa⟩
  -- the two edges compose to a coCartesian one
  let c : Edge (B.δ 0 r) (f.app _ a.1) := e.map (fibre q s).ι
  have hcq : q.app _ c.edge = (NDelta.{u} 1).σ 0 s :=
    congrArg (fun φ => φ.app (op ⦋1⦌) e.edge) (fibre_ι_comp q s)
  have hce : IsCoCartesianEdge q c.edge :=
    Straightening.isCoCartesianEdge_of_vertical_invertible hq.isCoCartesianFibration c (he.map _) hcq
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have : B.Quasicategory := SSet.quasicategory_of_innerFibration q
  have := quasicategory₂_truncation (E := B)
  obtain ⟨⟨d, t⟩⟩ := Truncated.Quasicategory₂.fill21 (Edge.mk' r).toTruncated c.toTruncated
  let t' := SSet.Edge.CompStruct.ofTruncated (e₀₂ := SSet.Edge.ofTruncated d) t
  have hd : IsCoCartesianEdge q (SSet.Edge.ofTruncated d).edge := by
    rw [← t'.d₁]
    exact Straightening.isCoCartesianEdge_long hq.isCoCartesianFibration t'.simplex
      (by rw [t'.d₂]; exact hrc) (by rw [t'.d₀]; exact hce)
  have hdq : q.app _ (SSet.Edge.ofTruncated d).edge = ihomEdge m := by
    have key : q.app _ t'.simplex = (NDelta.{u} 1).σ 1 (ihomEdge m) := by
      refine nerve_ext_two ?_ ?_
      · exact ((δ_naturality_apply q 2 t'.simplex).symm.trans
          ((congrArg (q.app _) t'.d₂).trans hrq)).trans (δ_comp_σ_succ_apply 1 _).symm
      · exact ((δ_naturality_apply q 0 t'.simplex).symm.trans
          ((congrArg (q.app _) t'.d₀).trans hcq)).trans
          ((congrArg ((NDelta.{u} 1).σ 0) hm₁.symm).trans
            (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).symm)
    exact ((congrArg (q.app _) t'.d₁).symm.trans (δ_naturality_apply q 1 t'.simplex)).trans
      ((congrArg ((NDelta.{u} 1).δ 1) key).trans (δ_comp_σ_self_apply 1 _))
  -- the vertex
  obtain ⟨y, hy⟩ := exists_ihomEdge_eq (SSet.Edge.ofTruncated d).edge
  have hy₀ : (arrowEnd B 0).app _ y = v.1 :=
    ((ihomEdge_δ_one_eq y).symm.trans ((congrArg (B.δ 1) hy).trans
      (SSet.Edge.ofTruncated d).src_eq)).trans hr₀
  have hy₁ : (arrowEnd B 1).app _ y = f.app _ a.1 :=
    (ihomEdge_δ_zero_eq y).symm.trans ((congrArg (B.δ 0) hy).trans
      (SSet.Edge.ofTruncated d).tgt_eq)
  have hmem : y ∈ (selfTensored q).obj (op ⦋0⦌) := by
    refine ⟨(vertex_mem_fullSubcomplex_iff _).2 (by
      change IsCoCartesianEdge q (ihomEdge y); rwa [hy]), ihomEdge_injective ?_⟩
    rw [ihomEdge_map_app, hy, hdq]
    change ihomEdge m = ihomEdge (NDelta.markedArrow.{u}.app _ (q.app _ ((arrowEnd B 1).app _ y)))
    rw [hy₁, hfa]
  obtain ⟨b, hb₁, hb₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback f (selfTensored.toOperad q)) (Δ := op ⦋0⦌) a.1 ⟨y, hmem⟩ hy₁.symm
  refine ⟨⟨b, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, ?_⟩
  · exact (congrArg (p.app _) hb₁).trans ((vertex_mem_fibre_iff _ _ _).1 a.2)
  · exact (congrArg ((selfTensored.source q).app _) hb₂).trans hy₀

end InfinityCat
