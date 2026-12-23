import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.LinearFibreAdjoint
import Canon.Lemmas.InfinityCat.LinearTransform.Postcomposition
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom

/-!
# Equivalences of linear functors

A linear functor between left-tensored infinity-categories whose underlying functor is an
equivalence is an equivalence on every fibre by Segal's condition, hence an equivalence (Lurie,
*Higher algebra*, 4.6.2.15 and *Higher topos theory*, 3.3.1.5), and has an inverse over `A` that
is again linear.  So composition with it is an equivalence of infinity-categories of linear
functors.

## Main results

* `InfinityCat.IsLinearFunctor.isEquivalence`: the functor of total categories is an equivalence.
* `InfinityCat.IsLinearFunctor.exists_linear_inverse`: the linear inverse over `A`.
* `InfinityCat.IsLinearFunctor.isEquivalence_cocontinuousPostcomposition`: composition with it.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A M E E' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {s : E ⟶ A} {s' : E' ⟶ A}
  {F : E ⟶ E'}

/-- A linear functor of left-tensored infinity-categories whose underlying functor is an
equivalence is an equivalence. -/
theorem IsLinearFunctor.isEquivalence (hF : IsLinearFunctor p s s' F) (hE : IsLeftTensored p s)
    (hE' : IsLeftTensored p s') (h : IsEquivalence hF.underlying) : IsEquivalence F := by
  have := hE.isDeltaMonoidal.isCoCartesianFibration.1
  have := hE.isCoCartesianFibration.1
  have := hE'.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hFp : F ≫ s' ≫ p = s ≫ p := by rw [← Category.assoc, hF.1]
  have key : ∀ (q : E ⟶ NDelta.{u} 1) (hq : F ≫ s' ≫ p = q), q = s ≫ p →
      IsCoCartesianFibration q →
      ∀ t : (NDelta.{u} 1) _⦋0⦌, IsEquivalence (fibreMap F hq t) := by
    rintro q hq rfl - t
    obtain ⟨n, rfl⟩ := NDelta.exists_pt_eq t
    obtain ⟨ΦM, ΦN, hM', hN', e⟩ := hF.exists_segal_square hE hE' n
    have : Quasicategory (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) :=
      quasicategory_fibre _ _
    have := hN'.2.1
    exact hN'.of_comp_right
      ((hM'.comp (h.whiskerRight _)).of_areNaturallyEquivalent e.symm)
  exact isEquivalence_of_fibrewise hE'.isCoCartesianFibration
    (hFp.symm ▸ hE.isCoCartesianFibration) (fun e he => hF.2 e (by rwa [hFp] at he))
    (key _ rfl hFp (hFp.symm ▸ hE.isCoCartesianFibration))

/-- An inverse over `A` of a linear functor is linear. -/
theorem IsLinearFunctor.isLinearFunctor_of_inverse (hF : IsLinearFunctor p s s' F)
    (hE : IsLeftTensored p s) (hE' : IsLeftTensored p s') (hFe : IsEquivalence F) (G : E' ⟶ E)
    (hG : G ≫ s = s') (K : E' ⊗ Δ[1] ⟶ E') (K₀ : ι₀ ≫ K = G ≫ F) (K₁ : ι₁ ≫ K = 𝟙 E')
    (hK : IsInvertibleTransformation K) : IsLinearFunctor p s' s G := by
  refine ⟨hG, fun e he => ?_⟩
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have := hE'.isIsofibration.1
  have := hE.isIsofibration.1
  have hq' := hE'.isCoCartesianFibration.1
  have hq := hE.isCoCartesianFibration.1
  obtain ⟨K', K'₀, K'₁, -, hK'⟩ := MapEdge.exists_cls_comp_eq_id K K₀ K₁ hK
  have hFG : IsCoCartesianEdge (s' ≫ p) (F.app _ (G.app _ e)) := by
    have := isCoCartesianEdge_app_end hq' K' e (by rw [K'₀]; exact he) fun k =>
      isCoCartesianEdge_of_isInvertibleEdge hq' (Edge.mk' _)
        ((isInvertibleEdge_iff_edge _).1 (hK' k))
    rwa [K'₁] at this
  obtain ⟨e', he'₁, he'p, he'⟩ := hE.isCoCartesianFibration.2 (E.δ 1 (G.app _ e))
    ((s ≫ p).app _ (G.app _ e)) (δ_naturality_apply (s ≫ p) 1 _).symm
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he'.exists_two_simplex (G.app _ e) he'₁.symm
    ((NDelta.{u} 1).σ 1 ((s ≫ p).app _ (G.app _ e)))
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans he'p.symm)
    (δ_comp_σ_self_apply (1 : Fin 2) _)
  let t : Edge (E.δ 1 (E.δ 0 σ)) (E.δ 0 (E.δ 0 σ)) := Edge.mk' (E.δ 0 σ)
  have hFt : IsCoCartesianEdge (s' ≫ p) (F.app _ (E.δ 0 σ)) := by
    rw [δ_naturality_apply]
    exact IsCoCartesianEdge.second_of_triangle hq' _
      (by rw [← δ_naturality_apply, hσ₂]; exact hF.2 e' he')
      (by rw [← δ_naturality_apply, hσ₁]; exact hFG)
  have hbase : (s' ≫ p).app _ (F.app _ (E.δ 0 σ)) =
      (NDelta.{u} 1).σ 0 ((NDelta.{u} 1).δ 0 ((s ≫ p).app _ (G.app _ e))) := by
    rw [← NatTrans.comp_app_apply, ← Category.assoc, hF.1, δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  obtain ⟨I⟩ := hFt.invStruct_of_degenerate hbase
  have ht : IsInvertibleEdge t := hFe.isInvertibleEdge_of_map t
    ((isInvertibleEdge_iff_edge _).2 ⟨I.ofEq rfl⟩)
  rw [← hσ₁]
  exact IsCoCartesianEdge.long_of_triangle hq σ (by rw [hσ₂]; exact he')
    (isCoCartesianEdge_of_isInvertibleEdge hq t ((isInvertibleEdge_iff_edge _).1 ht))

/-- **A linear functor that is an equivalence on underlying infinity-categories has a linear
inverse**, with invertible transformations over `A` from both composites to the identities. -/
theorem IsLinearFunctor.exists_linear_inverse (hF : IsLinearFunctor p s s' F)
    (hE : IsLeftTensored p s) (hE' : IsLeftTensored p s') (h : IsEquivalence hF.underlying) :
    ∃ (G : E' ⟶ E) (hG : IsLinearFunctor p s' s G) (H : E ⊗ Δ[1] ⟶ E)
      (K : E' ⊗ Δ[1] ⟶ E'), IsEquivalence hG.underlying ∧
      (ι₀ ≫ H = F ≫ G ∧ ι₁ ≫ H = 𝟙 E ∧ H ≫ s = fst E Δ[1] ≫ s ∧
        IsInvertibleTransformation H) ∧
      (ι₀ ≫ K = G ≫ F ∧ ι₁ ≫ K = 𝟙 E' ∧ K ≫ s' = fst E' Δ[1] ≫ s' ∧
        IsInvertibleTransformation K) := by
  have := hE'.isIsofibration.2.2.1
  have hFe := hF.isEquivalence hE hE' h
  obtain ⟨G, H, K, hGs, ⟨H₀, H₁, hH, hHi⟩, K₀, K₁, hK, hKi⟩ :=
    hFe.exists_inverse_over_isofibration hE.isIsofibration hF.1
  have hG := hF.isLinearFunctor_of_inverse hE hE' hFe G hGs K K₀ K₁ hKi
  refine ⟨G, hG, H, K, ?_, ⟨H₀, H₁, hH, hHi⟩, K₀, K₁, hK, hKi⟩
  -- the underlying functor of the inverse is an inverse of the underlying functor
  have := hE'.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p s' : SSet.{u}) := quasicategory_fibre _ _
  have hFG : IsEquivalence (hG.underlying ≫ hF.underlying) := by
    have hid : IsEquivalence (𝟙 (tensoredUnderlying p s' : SSet.{u})) :=
      isEquivalence_of_isIso _
    refine hid.of_areNaturallyEquivalent (AreNaturallyEquivalent.symm ?_)
    let T := (tensoredUnderlying p s')
    have hr : Subcomplex.range ((T.ι ▷ Δ[1]) ≫ K) ≤ T := range_le_fibre (s' ≫ p) _ _ (by
      rw [Category.assoc, ← Category.assoc K, hK, Category.assoc, whiskerRight_fst_assoc,
        fibre_ι_comp, comp_const])
    refine ⟨Subcomplex.lift _ hr, ?_, ?_, fun x => ?_⟩
    · rw [← cancel_mono T.ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, K₀]
      rfl
    · rw [← cancel_mono T.ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc, K₁,
        Category.comp_id, Category.id_comp]
    · obtain ⟨e, he, hi⟩ := exists_invertible_fibre_edge (q := s' ≫ p) (hKi x.1)
        (s := NDelta.pt fun _ : Fin 1 => ⦋0⦌) (by
          rw [Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc, ← Category.assoc K, hK,
            Category.assoc, component_fst_comp]
          exact congrArg _ ((vertex_mem_fibre_iff _ _ _).1 x.2))
      refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e) (Subtype.ext (he.trans ?_)) hi
      rw [Edge.mk'_edge]
      refine Eq.trans ?_
        (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ Subcomplex.lift _ hr) T.ι)
      rw [Category.assoc, Subcomplex.lift_ι, lift_whiskerRight_assoc, const_comp]
      rfl
  exact h.of_comp_right hFG

/-- Composition of colimit-preserving linear functors with a linear functor that is an
equivalence on underlying infinity-categories is an equivalence. -/
theorem IsLinearFunctor.isEquivalence_cocontinuousPostcomposition
    (hF : IsLinearFunctor p s s' F) (hE : IsLeftTensored p s) (hE' : IsLeftTensored p s')
    (h : IsEquivalence hF.underlying) (hM : IsCoCartesianFibration (r ≫ p))
    (hFc : SSet.PreservesSmallColimits.{w} hF.underlying) :
    IsEquivalence (cocontinuousPostcomposition (r := r) hF hFc) := by
  obtain ⟨G, hG, H, K, hGu, ⟨H₀, H₁, hH, hHi⟩, K₀, K₁, hK, hKi⟩ :=
    hF.exists_linear_inverse hE hE' h
  have := hE.isCoCartesianFibration.1
  have := hE'.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p s : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p s' : SSet.{u}) := quasicategory_fibre _ _
  exact InfinityCat.isEquivalence_cocontinuousPostcomposition hE hE' hM hF hFc hG
    hGu.preservesSmallColimits H H₀ H₁ hH (fun e => hHi e.1) K K₀ K₁ hK (fun e => hKi e.1)

end InfinityCat
