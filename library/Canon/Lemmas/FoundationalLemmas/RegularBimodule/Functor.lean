import Canon.Lemmas.FoundationalLemmas.RegularBimodule.FromHomotopies

/-!
# Symmetric monoidal functors and algebras as bimodules over themselves

A symmetric monoidal functor carries the coCartesian edges that make an algebra a bimodule over
itself to such edges.  So it carries the bimodule of an algebra to the bimodule of its image.

## Main results

* `InfinityCat.IsRegularBimodule.exists_map`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace InfinityCat

/-- **A symmetric monoidal functor carries an algebra as a bimodule over itself** to one. -/
theorem IsRegularBimodule.exists_map {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}}
    [hq : IsSymmetricMonoidal q] [IsSymmetricMonoidal q'] {F : V ⟶ V'} (hF : F ≫ q' = q)
    (hFc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (F.app (op ⦋1⦌) e))
    {A : {A : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A}}
    {A' : {A : NDelta.{u} 1 ⟶ pullback q' (NDelta.cut.{u} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd q' (NDelta.cut.{u} 1)) A}}
    (hA : A'.1 ≫ pullback.fst _ _ = A.1 ≫ pullback.fst _ _ ≫ F) {N}
    (hN : IsRegularBimodule q A N) :
    ∃ N', IsRegularBimodule q' A' N' ∧
      MonoidalClosed.uncurry (N'.1 ≫ Subcomplex.ι _) ≫ pullback.fst q' (NDelta.cut.{u} 1) =
        MonoidalClosed.uncurry (N.1 ≫ Subcomplex.ι _) ≫ pullback.fst q (NDelta.cut.{u} 1) ≫ F := by
  obtain ⟨k, hkq, hk₀, hk₁, hk⟩ := hN
  let p := pullback.snd q (NDelta.cut.{u} 1)
  let G : Δ[1] ⊗ NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1) :=
    MonoidalClosed.uncurry (N.1 ≫ Subcomplex.ι _)
  have := isDeltaMonoidal_of_isPullback_cut (IsPullback.of_hasPullback q (NDelta.cut.{u} 1)) hq
  have hNb : N.1 ≫ selfTensored.toBase p = 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans N.2.isAlgebra.1
  have hG : G ≫ p = MonoidalClosed.uncurry NDelta.markedArrow := by
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, selfTensored.ι_map,
      ← Category.assoc, hNb, Category.id_comp]
  have hs : ∀ {X Y Z : SSet.{u}} (g : X ⊗ Y ⟶ Z),
      lift (snd X Y) (fst X Y) ≫ lift (snd Y X) (fst Y X) ≫ g = g := fun g => by
    rw [comp_lift_assoc, lift_snd, lift_fst, lift_fst_snd, Category.id_comp]
  let H : NDelta.{u} 1 ⊗ Δ[1] ⟶ V :=
    lift (snd _ _) (fst _ _) ≫ G ≫ pullback.fst q (NDelta.cut.{u} 1)
  have hH : H ≫ q = nerveHomotopy (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _) ≫
      NDelta.cut.{u} 1 := by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc G, hG,
      NDelta.markedArrow, MonoidalClosed.uncurry_curry]
    exact (congrArg (lift _ _ ≫ ·) (Category.assoc _ _ _)).trans (hs _)
  have hH₀ : ι₀ ≫ H = ι₁ ≫ k := by
    rw [hk₁, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (lift_const_uncurry (N.1 ≫ Subcomplex.ι _) 0)
  have hHc : ∀ x : (NDelta.{u} 1) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) := fun x => by
    have h := (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq.isCoCartesianFibration
      (IsPullback.of_hasPullback q (NDelta.cut.{u} 1)) _).2
        (selfTensored.isCoCartesianEdge_vertex (N.1.app _ x))
    refine (congrArg (IsCoCartesianEdge q) ?_).mp h
    exact congrArg ((pullback.fst q (NDelta.cut.{u} 1)).app _)
      (ihomEdge_app (N.1 ≫ Subcomplex.ι _) x)
  have hc : ∀ {K : NDelta.{u} 1 ⊗ Δ[1] ⟶ V}, (∀ x : (NDelta.{u} 1) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ K))) →
        ∀ x : (NDelta.{u} 1) _⦋0⦌,
          IsCoCartesianEdge q' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ K ≫ F)) :=
    fun hK x => hFc _ (hK x)
  obtain ⟨N', hN', h⟩ :=
    FoundationalLemmas.RegularBimodule.exists_regularBimodule_of_homotopies q' A' (k ≫ F) (H ≫ F)
      ((Category.assoc _ _ _).trans ((congrArg (k ≫ ·) hF).trans hkq))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) hk₀).trans
        ((Category.assoc _ _ _).trans (congrArg (nerveMap _ ≫ ·)
          ((Category.assoc _ _ _).trans hA.symm)))))
      ((Category.assoc _ _ _).trans ((congrArg (H ≫ ·) hF).trans hH))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) hH₀).trans (Category.assoc _ _ _)))
      (hc hk) (hc hHc)
  refine ⟨N', hN', h.trans ?_⟩
  exact (congrArg (lift _ _ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (lift _ _ ≫ ·)
    (Category.assoc _ _ _)))).trans (hs _)

end InfinityCat
