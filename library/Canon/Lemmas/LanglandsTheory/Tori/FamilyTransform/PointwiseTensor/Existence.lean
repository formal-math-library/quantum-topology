import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.SegalPairs

/-!
# The pointwise tensor product of a family

A coCartesian family `q : X ⟶ S × N(Fin_*)` of symmetric monoidal infinity-categories has a map
over `S × N(Fin_*)` from pairs of objects over one tuple to objects over it that is tensoring
position by position: with the two projections it is the end of operations out of one family of
objects over two copies of the tuple.  It carries pairs of coCartesian edges to coCartesian edges,
so it acts on families of sections.

## Main definitions and results

* `InfinityCat.PointwiseTensor`, with `map_comp` and `isCoCartesianEdge_map`.
* `InfinityCat.IsCoCartesianFamily.nonempty_pointwiseTensor`: it exists.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {X S : SSet.{u}}

open PointwiseTensor in
/-- A map of pairs over the base that is the tensor product at each position: it and the two
projections are the ends of operations out of one family over two copies. -/
structure PointwiseTensor (q : X ⟶ S ⊗ NFin.{u}) where
  /-- The tensor product. -/
  map : Limits.pullback q q ⟶ X
  /-- The objects over two copies. -/
  pair : Limits.pullback q q ⟶ X
  isCoCartesianEdge_pair : ∀ e, IsCoCartesianEdge q ((pullback.fst q q).app _ e) →
    IsCoCartesianEdge q ((pullback.snd q q).app _ e) → IsCoCartesianEdge q (pair.app _ e)
  /-- The operation to the first projection. -/
  first : Limits.pullback q q ⊗ Δ[1] ⟶ X
  /-- The operation to the second projection. -/
  second : Limits.pullback q q ⊗ Δ[1] ⟶ X
  /-- The operation to the tensor product. -/
  product : Limits.pullback q q ⊗ Δ[1] ⟶ X
  isOperation_first : IsOperation q (pairsProj q) (copy 0) pair (pullback.fst q q) first
  isOperation_second : IsOperation q (pairsProj q) (copy 1) pair (pullback.snd q q) second
  isOperation_product : IsOperation q (pairsProj q) fold pair map product

namespace PointwiseTensor

variable {q : X ⟶ S ⊗ NFin.{u}} (τ : PointwiseTensor q)

/-- The tensor product lies over the base. -/
@[reassoc]
theorem map_comp : τ.map ≫ q = pullback.fst q q ≫ q :=
  τ.isOperation_product.finish_comp

/-- The tensor product of coCartesian edges is coCartesian. -/
theorem isCoCartesianEdge_map [Quasicategory S] (hq : IsCoCartesianFibration q)
    (e : (Limits.pullback q q) _⦋1⦌) (h₀ : IsCoCartesianEdge q ((pullback.fst q q).app _ e))
    (h₁ : IsCoCartesianEdge q ((pullback.snd q q).app _ e)) :
    IsCoCartesianEdge q (τ.map.app _ e) :=
  τ.isOperation_product.isCoCartesianEdge_app hq e (τ.isCoCartesianEdge_pair e h₀ h₁)

end PointwiseTensor

open PointwiseTensor in
/-- **The pointwise tensor product of a family exists.** -/
theorem IsCoCartesianFamily.nonempty_pointwiseTensor [Quasicategory S] {q : X ⟶ S ⊗ NFin.{u}}
    (hq : IsCoCartesianFamily q) : Nonempty (PointwiseTensor q) := by
  have := quasicategory_tensor_NFin S
  have hc : pullback.fst q (doubleMap S) ≫ q = doubledProj q ≫ doubleMap S := pullback.condition
  choose R Θ hR using fun j : Fin 2 =>
    PointwiseTensor.exists_operation hq.1 (doubledProj q) (copy.{u} j) _ hc
  obtain ⟨A, ΘA, hA⟩ :=
    PointwiseTensor.exists_operation hq.1 (doubledProj q) fold.{u} _ hc
  let F : doubled q ⟶ Limits.pullback q q :=
    pullback.lift (R 0) (R 1) ((hR 0).finish_comp.trans (hR 1).finish_comp.symm)
  have hF₀ : F ≫ pullback.fst q q = R 0 := pullback.lift_fst _ _ _
  have hF₁ : F ≫ pullback.snd q q = R 1 := pullback.lift_snd _ _ _
  have hsrc : IsCoCartesianFibration (doubledProj q) :=
    hq.1.of_isPullback (IsPullback.of_hasPullback _ _)
  have htgt : IsCoCartesianFibration (pairsProj q) :=
    hq.1.comp_of_isPullback hq.1 (IsPullback.of_hasPullback q q)
  have := htgt.1
  have := hq.1.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  have : Quasicategory (Limits.pullback q q) := quasicategory_of_innerFibration (pairsProj q)
  have hFe := isEquivalence_toPairs hq hR hF₀ hF₁
  obtain ⟨J, -, N, hJ, -, hN₀, hN₁, hN, hNi⟩ := hFe.exists_inverse_over_isofibration
    (isIsofibration_of_isCoCartesianFibration hsrc) (toPairs_proj hR hF₀)
  -- the restricted operations end at the projections
  have hend : ∀ (j : Fin 2) (π : Limits.pullback q q ⟶ X), F ≫ π = R j → π ≫ q = pairsProj q →
      ∃ d, IsOperation q (pairsProj q) (copy j) (J ≫ pullback.fst q (doubleMap S)) π d := by
    intro j π hπ hπq
    have hd := (hR j).precomp J
    rw [hJ] at hd
    refine hd.exists_comp hq.1 (N ≫ π) ?_ ?_ ?_ fun z => ?_
    · rw [← Category.assoc, hN₀, Category.assoc, hπ]
    · rw [← Category.assoc, hN₁, Category.id_comp]
    · rw [Category.assoc, hπq, hN]
    · refine (isInvertibleEdge_iff_edge _).2 ?_
      obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 (hNi z)
      refine ⟨(I.map π).ofEq ?_⟩
      rw [Edge.mk'_edge, SSet.Edge.mk'_edge]
      refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      rw [Category.assoc]
      rfl
  obtain ⟨d₀, hd₀⟩ := hend 0 _ hF₀ rfl
  obtain ⟨d₁, hd₁⟩ := hend 1 _ hF₁ pullback.condition.symm
  refine ⟨⟨J ≫ A, J ≫ pullback.fst q (doubleMap S), fun e h₀ h₁ => ?_, d₀, d₁, J ▷ Δ[1] ≫ ΘA,
    hd₀, hd₁, hJ ▸ hA.precomp J⟩⟩
  rw [NatTrans.comp_app_apply]
  refine hq.1.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback q (doubleMap S)) ?_
  refine hFe.isCoCartesianEdge_of_map (toPairs_proj hR hF₀) hsrc htgt
    (isCoCartesianEdge_toPairs hq hR hF₀ hF₁) _ ?_
  obtain ⟨N', hN'₀, hN'₁, -, hN'i⟩ := MapEdge.exists_cls_comp_eq_id N hN₀ hN₁ hNi
  have := isCoCartesianEdge_app_end htgt.1 N' e
    (by
      rw [hN'₀]
      exact isCoCartesianEdge_comp_of_isPullback (IsPullback.of_hasPullback q q) h₀ h₁)
    fun z => isCoCartesianEdge_of_isInvertibleEdge htgt.1 (Edge.mk' _)
      ((isInvertibleEdge_iff_edge _).1 (hN'i z))
  rw [hN'₁] at this
  exact this

end InfinityCat
