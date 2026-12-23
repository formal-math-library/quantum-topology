import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.SelfTensored

/-!
# Objects of the tensored infinity-category of a monoidal functor

For a monoidal functor `f : A ⟶ B` the image of an object of `A` is the marked source of an
object of `B`, as tensored over `A`, over the empty family.

## Main results

* `InfinityCat.IsMonoidalFunctor.exists_tensoredUnderlying_object`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- An object of `A` gives an object over the empty family of `B`, as tensored over `A` through a
monoidal functor `f`, with marked source its image. -/
theorem IsMonoidalFunctor.exists_tensoredUnderlying_object {A B : SSet.{u}}
    {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B} (hf : IsMonoidalFunctor p q f)
    (hp : IsCoCartesianFibration p) (v : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) :
    ∃ b : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) _⦋0⦌,
      (leftModuleOfFunctor.source q f).app _ b.1 = f.app _ v.1 := by
  have hbase : (NDelta.addMarked.{u}).app _ (NDelta.pt fun _ => ⦋0⦌) = NDelta.corolla 1 :=
    nerveMap_app_mk₀ _ _
  have hv : p.app _ v.1 = (NDelta.addMarked.{u}).app _ (NDelta.pt fun _ => ⦋0⦌) :=
    ((vertex_mem_fibre_iff _ _ _).1 v.2).trans hbase.symm
  obtain ⟨σ, -, h₁, h₂⟩ := selfTensored.exists_extension hp
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (Subcomplex.isInitialBot.to _)
    (SSet.yonedaEquiv.symm (NDelta.pt fun _ => ⦋0⦌)) (SSet.yonedaEquiv.symm v.1)
    (Subcomplex.isInitialBot.hom_ext _ _)
    (by rw [SSet.yonedaEquiv_symm_comp, hv]
        exact (SSet.yonedaEquiv_symm_comp _ (NDelta.addMarked.{u})).symm)
    (Subcomplex.isInitialBot.hom_ext _ _)
  let x : (selfTensored p : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv σ
  have hx₁ : (selfTensored.toBase p).app _ x = NDelta.pt fun _ => ⦋0⦌ := by
    rw [← SSet.yonedaEquiv_comp, h₁, Equiv.apply_symm_apply]
  have hx₂ : (selfTensored.source p).app _ x = v.1 := by
    rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]
  let y := ((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) x.1
  have hend : ∀ i, (arrowEnd B i).app _ y = f.app _ ((arrowEnd A i).app _ x.1) := fun i =>
    congrArg (fun φ => φ.app (op ⦋0⦌) x.1) (map_arrowEnd f i)
  have hy : y ∈ (selfTensored q).obj (op ⦋0⦌) := by
    refine ⟨(vertex_mem_fullSubcomplex_iff _).2 ?_, ?_⟩
    · change IsCoCartesianEdge q (ihomEdge y)
      rw [ihomEdge_map_app]
      exact hf.2 _ (selfTensored.isCoCartesianEdge_vertex x)
    · have hx : ((ihom (Δ[1] : SSet.{u})).map p).app _ x.1 =
          (NDelta.markedArrow.{u}).app _ ((selfTensored.toBase p).app _ x) := x.2.2
      have h : (ihom (Δ[1] : SSet.{u})).map f ≫ (ihom (Δ[1] : SSet.{u})).map q =
          (ihom (Δ[1] : SSet.{u})).map p := by rw [← Functor.map_comp, hf.1]
      refine ((congrArg (fun φ => φ.app (op ⦋0⦌) x.1) h).trans hx).trans
        (congrArg ((NDelta.markedArrow.{u}).app _) ?_)
      change p.app _ ((arrowEnd A 1).app _ x.1) = q.app _ ((arrowEnd B 1).app _ y)
      rw [hend]
      exact (congrArg (fun φ : A ⟶ NDelta.{u} 1 => φ.app (op ⦋0⦌) ((arrowEnd A 1).app _ x.1)) hf.1).symm
  obtain ⟨b, hb₁, hb₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback f (selfTensored.toOperad q)) (Δ := op ⦋0⦌)
    ((selfTensored.toOperad p).app _ x) ⟨y, hy⟩ (hend 1).symm
  refine ⟨⟨b, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, ?_⟩
  · exact (congrArg (p.app _) hb₁).trans hx₁
  · refine (congrArg ((selfTensored.source q).app _) hb₂).trans ((hend 0).trans ?_)
    exact congrArg (f.app _) hx₂

end InfinityCat
