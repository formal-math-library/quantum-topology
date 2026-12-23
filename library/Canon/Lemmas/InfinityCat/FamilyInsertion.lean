import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.FamilyTransport
import Canon.Lemmas.InfinityCat.FamilyTriangles

/-!
# Pushing families of objects forward along triangles

Let `π : Y ⟶ V` be a coCartesian fibration and `m` a family of diagrams `N ⟶ V` over `P`.  A
triangle of families whose second side is an arrow of `N` gives arrows in the base change of `π`.

## Main definitions and results

* `InfinityCat.arrowsAt`: the arrows of `N ⊗ P` over an arrow of `N`.
* `InfinityCat.exists_familyInsertion`: pushing forward along a section of an arrow of `N`.
* `InfinityCat.exists_familyPushforward`: pushing forward along two arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {Y V N P K : SSet.{u}} {π : Y ⟶ V} {m : N ⊗ P ⟶ V}

/-- The arrow `φ` of `N` at the parameters `k`. -/
def arrowsAt (φ : Δ[1] ⟶ N) (k : K ⟶ P) : K ⊗ Δ[1] ⟶ N ⊗ P :=
  lift (snd _ _ ≫ φ) (fst _ _ ≫ k)

/-- The vertex `x` of `N` at the parameters `k`. -/
def pointsAt (x : N _⦋0⦌) (k : K ⟶ P) : K ⟶ N ⊗ P :=
  lift (SSet.const x) k

/-- The start of the arrow at the parameters. -/
theorem ι₀_arrowsAt (φ : Δ[1] ⟶ N) (k : K ⟶ P) :
    ι₀ ≫ arrowsAt φ k = pointsAt (φ.app _ (stdSimplex.obj₀Equiv.symm 0)) k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [arrowsAt, pointsAt, Category.assoc, lift_fst, lift_fst, ι₀_snd_assoc, const_comp]
  · rw [arrowsAt, pointsAt, Category.assoc, lift_snd, lift_snd, ι₀_fst_assoc]

/-- The end of the arrow at the parameters. -/
theorem ι₁_arrowsAt (φ : Δ[1] ⟶ N) (k : K ⟶ P) :
    ι₁ ≫ arrowsAt φ k = pointsAt (φ.app _ (stdSimplex.obj₀Equiv.symm 1)) k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [arrowsAt, pointsAt, Category.assoc, lift_fst, lift_fst, ι₁_snd_assoc, const_comp]
  · rw [arrowsAt, pointsAt, Category.assoc, lift_snd, lift_snd, ι₁_fst_assoc]

/-- Change of parameters. -/
theorem whiskerRight_comp_arrowsAt (φ : Δ[1] ⟶ N) (k : K ⟶ P) :
    k ▷ Δ[1] ≫ arrowsAt φ (𝟙 P) = arrowsAt φ k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [arrowsAt, arrowsAt, Category.assoc, lift_fst, lift_fst, whiskerRight_snd_assoc]
  · rw [arrowsAt, arrowsAt, Category.assoc, lift_snd, lift_snd, whiskerRight_fst_assoc,
      Category.comp_id]

variable [Quasicategory V] (hπ : IsCoCartesianFibration π) {k : K ⟶ P}
include hπ

/-- **Pushing forward along a section** `e` of an arrow `φ` of `N`: the triangle `t` has the sides
`e`, `φ` and a constant one. -/
theorem exists_familyInsertion {φ : Δ[1] ⟶ N} {e : P ⊗ Δ[1] ⟶ V} {t : P ⊗ Δ[2] ⟶ V}
    (h₂ : P ◁ stdSimplex.δ 2 ≫ t = e) (h₀ : P ◁ stdSimplex.δ 0 ≫ t = arrowsAt φ (𝟙 P) ≫ m)
    (h₁ : P ◁ stdSimplex.δ 1 ≫ t = fst _ _ ≫ ι₀ ≫ e) {a : K ⟶ pullback π m}
    (ha : a ≫ pullback.snd π m = pointsAt (φ.app _ (stdSimplex.obj₀Equiv.symm 1)) k) :
    ∃ (E : K ⟶ pullback π m) (H : K ⊗ Δ[1] ⟶ Y) (Q : K ⊗ Δ[1] ⟶ pullback π m),
      E ≫ pullback.snd π m = pointsAt (φ.app _ (stdSimplex.obj₀Equiv.symm 0)) k ∧
      (H ≫ π = k ▷ Δ[1] ≫ e ∧ ι₀ ≫ H = a ≫ pullback.fst π m ∧
        ι₁ ≫ H = E ≫ pullback.fst π m ∧ IsCoCartesianArrows π H) ∧
      Q ≫ pullback.snd π m = arrowsAt φ k ∧ ι₀ ≫ Q = E ∧ ι₁ ≫ Q = a ∧
        IsCoCartesianArrows π (Q ≫ pullback.fst π m) := by
  have start : ι₀ ≫ e = ι₁ ≫ arrowsAt φ (𝟙 P) ≫ m := by
    rw [← h₀, ι₁_second, h₁, ι₁_fst_assoc]
  have fin : ι₁ ≫ e = ι₀ ≫ arrowsAt φ (𝟙 P) ≫ m := by
    rw [← h₀, ι₀_second, h₂]
  have ha' : (a ≫ pullback.fst π m) ≫ π = k ≫ ι₀ ≫ e := by
    rw [Category.assoc, pullback.condition, reassoc_of% ha, ← ι₁_arrowsAt, start, Category.assoc,
      ← whiskerRight_comp_arrowsAt φ k, Category.assoc, ι₁_comp_assoc]
  obtain ⟨H, hH, H₀, Hc⟩ := hπ.exists_coCartesian_homotopy (a ≫ pullback.fst π m) (k ▷ Δ[1] ≫ e)
    (by rw [ι₀_comp_assoc, ha'])
  have hE : (ι₁ ≫ H) ≫ π = pointsAt (φ.app _ (stdSimplex.obj₀Equiv.symm 0)) k ≫ m := by
    rw [Category.assoc, hH, ι₁_comp_assoc, fin, ← ι₀_arrowsAt, ← whiskerRight_comp_arrowsAt φ k,
      Category.assoc, Category.assoc, ι₀_comp_assoc]
  obtain ⟨T, hT, T₂, T₁⟩ := exists_triangle_of_coCartesian hπ.1 (k ▷ Δ[2] ≫ t)
    (h₂ := H) (h₁ := fst _ _ ≫ a ≫ pullback.fst π m) (by
      rw [hH, whisker_exchange_assoc, h₂]) (by
      rw [whisker_exchange_assoc, h₁, whiskerRight_fst_assoc, Category.assoc, ha'])
    (by rw [H₀, ι₀_fst_assoc]) Hc
  have hQ : (K ◁ stdSimplex.δ 0 ≫ T) ≫ π = arrowsAt φ k ≫ m := by
    rw [Category.assoc, hT, whisker_exchange_assoc, h₀, ← whiskerRight_comp_arrowsAt φ k,
      Category.assoc]
  have hc : IsCoCartesianArrows π (K ◁ stdSimplex.δ 0 ≫ T) := IsCoCartesianArrows.second hπ.1
    (T₂.symm ▸ Hc) (T₁.symm ▸ isCoCartesianArrows_fst_comp hπ.1 _)
  refine ⟨pullback.lift _ _ hE, H, pullback.lift _ _ hQ, pullback.lift_snd _ _ _,
    ⟨hH, H₀, (pullback.lift_fst _ _ _).symm, Hc⟩, pullback.lift_snd _ _ _,
    pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ι₀_second, T₂]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ι₀_arrowsAt]
  · rw [Category.assoc, pullback.lift_fst, ι₁_second, T₁, ι₁_fst_assoc]
  · rw [Category.assoc, pullback.lift_snd, ι₁_arrowsAt, ha]
  · rwa [pullback.lift_fst]

/-- **Pushing forward along two arrows**, the second of them in `N`. -/
theorem exists_familyPushforward {φ : Δ[1] ⟶ N} {e : P ⊗ Δ[1] ⟶ V} {t : P ⊗ Δ[2] ⟶ V}
    (h₂ : P ◁ stdSimplex.δ 2 ≫ t = e) (h₀ : P ◁ stdSimplex.δ 0 ≫ t = arrowsAt φ (𝟙 P) ≫ m)
    {E : K ⟶ pullback π m} {H : K ⊗ Δ[1] ⟶ Y}
    (hE : E ≫ pullback.snd π m = pointsAt (φ.app _ (stdSimplex.obj₀Equiv.symm 0)) k)
    (hH : H ≫ π = k ▷ Δ[1] ≫ e) (H₁ : ι₁ ≫ H = E ≫ pullback.fst π m)
    (Hc : IsCoCartesianArrows π H) :
    ∃ (B : K ⟶ pullback π m) (G : K ⊗ Δ[1] ⟶ Y) (Q : K ⊗ Δ[1] ⟶ pullback π m),
      B ≫ pullback.snd π m = pointsAt (φ.app _ (stdSimplex.obj₀Equiv.symm 1)) k ∧
      (G ≫ π = k ▷ Δ[1] ≫ P ◁ stdSimplex.δ 1 ≫ t ∧ ι₀ ≫ G = ι₀ ≫ H ∧
        ι₁ ≫ G = B ≫ pullback.fst π m ∧ IsCoCartesianArrows π G) ∧
      Q ≫ pullback.snd π m = arrowsAt φ k ∧ ι₀ ≫ Q = E ∧ ι₁ ≫ Q = B ∧
        IsCoCartesianArrows π (Q ≫ pullback.fst π m) := by
  obtain ⟨Q, hQ, Q₀, Qc⟩ := hπ.exists_coCartesian_homotopy (E ≫ pullback.fst π m)
    (arrowsAt φ k ≫ m) (by
      rw [Category.assoc, pullback.condition, reassoc_of% hE, ← ι₀_arrowsAt, Category.assoc])
  have := hπ.1
  obtain ⟨T, T₂, T₀, hT⟩ := exists_prism_over H Q (by rw [H₁, Q₀]) (k ▷ Δ[2] ≫ t)
    (by rw [hH, whisker_exchange_assoc, h₂]) (by
      rw [hQ, whisker_exchange_assoc, h₀, ← whiskerRight_comp_arrowsAt φ k, Category.assoc])
  have hB : (ι₁ ≫ Q) ≫ π = pointsAt (φ.app _ (stdSimplex.obj₀Equiv.symm 1)) k ≫ m := by
    rw [Category.assoc, hQ, ← ι₁_arrowsAt, Category.assoc]
  refine ⟨pullback.lift _ _ hB, K ◁ stdSimplex.δ 1 ≫ T, pullback.lift _ _ hQ,
    pullback.lift_snd _ _ _, ⟨?_, ?_, ?_, ?_⟩, pullback.lift_snd _ _ _,
    pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, hT, whisker_exchange_assoc]
  · rw [ι₀_long, T₂]
  · rw [pullback.lift_fst, ← ι₁_second, T₀]
  · exact IsCoCartesianArrows.long hπ.1 (T₂.symm ▸ Hc) (T₀.symm ▸ Qc)
  · rw [Category.assoc, pullback.lift_fst, Q₀]
  · rw [Category.assoc, pullback.lift_snd, ι₀_arrowsAt, hE]
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ι₁_arrowsAt]
  · rwa [pullback.lift_fst]

omit [Quasicategory V] hπ in
/-- CoCartesian families of arrows over arrows of `N` are coCartesian over `N`. -/
theorem isCoCartesianArrows_snd_fst [Quasicategory P] {φ : Δ[1] ⟶ N} {Q : K ⊗ Δ[1] ⟶ pullback π m}
    (hQ : Q ≫ pullback.snd π m = arrowsAt φ k)
    (hc : IsCoCartesianArrows π (Q ≫ pullback.fst π m)) :
    IsCoCartesianArrows (pullback.snd π m ≫ fst _ _) Q := fun x => by
  have h := hc x
  rw [← Category.assoc, SSet.yonedaEquiv_comp] at h
  refine (IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback π m) h).comp_of_app
    (isCoCartesianEdge_fst_of_invertible ?_)
  have e : (lift (SSet.const x) (𝟙 Δ[1]) ≫ Q) ≫ pullback.snd π m ≫ snd _ _ =
      SSet.const (k.app _ x) := by
    rw [Category.assoc, reassoc_of% hQ, arrowsAt, lift_snd, lift_fst_assoc, const_comp]
  have e' : ((pullback.snd π m).app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ Q))).2 =
      (Edge.id (k.app _ x)).edge := by
    refine Eq.trans ?_ (yonedaEquiv_const_one (k.app _ x))
    rw [← e, SSet.yonedaEquiv_comp]
    rfl
  rw [e']
  exact (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id _)

/-- **Comparison with a constant object**: the family `B` of arrows, pushed forward from the objects
`a` after `H`, ends at objects equivalent to the end of `η`, since `a` maps to families whose
objects are all equivalent. -/
theorem exists_familyRestriction {e W : P ⊗ Δ[1] ⟶ V} {t t' : P ⊗ Δ[2] ⟶ V}
    (h₂ : P ◁ stdSimplex.δ 2 ≫ t = e) (h₀ : P ◁ stdSimplex.δ 0 ≫ t = W)
    (h₁ : P ◁ stdSimplex.δ 1 ≫ t = P ◁ stdSimplex.δ 1 ≫ t') {η : Δ[1] ⟶ Y}
    (h₀' : P ◁ stdSimplex.δ 0 ≫ t' = snd _ _ ≫ η ≫ π)
    (hη : IsCoCartesianEdge π (SSet.yonedaEquiv η))
    (hZ : ∀ c : K ⟶ Y, c ≫ π = SSet.const (π.app _ (η.app _ (stdSimplex.obj₀Equiv.symm 0))) →
      ∃ Z : K ⊗ Δ[1] ⟶ Y, Z ≫ π = fst _ _ ≫ c ≫ π ∧ ι₀ ≫ Z = c ∧
        ι₁ ≫ Z = SSet.const (η.app _ (stdSimplex.obj₀Equiv.symm 0)) ∧ IsCoCartesianArrows π Z)
    {H B : K ⊗ Δ[1] ⟶ Y} (hH : H ≫ π = k ▷ Δ[1] ≫ e) (Hc : IsCoCartesianArrows π H)
    (hB : B ≫ π = k ▷ Δ[1] ≫ W) (B₀ : ι₀ ≫ B = ι₁ ≫ H) (Bc : IsCoCartesianArrows π B) :
    ∃ G : K ⊗ Δ[1] ⟶ Y, G ≫ π = fst _ _ ≫ ι₁ ≫ B ≫ π ∧ ι₀ ≫ G = ι₁ ≫ B ∧
      ι₁ ≫ G = SSet.const (η.app _ (stdSimplex.obj₀Equiv.symm 1)) ∧ IsCoCartesianArrows π G := by
  have := hπ.1
  obtain ⟨T, T₂, T₀, hT⟩ := exists_prism_over H B B₀.symm (k ▷ Δ[2] ≫ t)
    (by rw [hH, whisker_exchange_assoc, h₂]) (by rw [hB, whisker_exchange_assoc, h₀])
  have start : (ι₀ ≫ H) ≫ π = ι₀ ≫ k ▷ Δ[1] ≫ P ◁ stdSimplex.δ 2 ≫ t' := by
    rw [Category.assoc, hH, ι₀_comp_assoc, ι₀_comp_assoc, ← ι₀_long, ← h₁, ι₀_long, h₂]
  obtain ⟨O, hO, O₀, Oc⟩ := hπ.exists_coCartesian_homotopy (ι₀ ≫ H)
    (k ▷ Δ[1] ≫ P ◁ stdSimplex.δ 2 ≫ t') start.symm
  obtain ⟨Z, hZπ, Z₀, Z₁, Zc⟩ := hZ (ι₁ ≫ O) (by
    rw [Category.assoc, hO, ι₁_comp_assoc, ← ι₀_second, h₀', ι₀_snd_assoc, const_comp, comp_const]
    rfl)
  obtain ⟨U, U₂, U₀, hU⟩ := exists_prism_over O Z Z₀.symm (K ◁ stdSimplex.σ 1 ≫ O ≫ π)
    (by rw [reassoc_of% whiskerLeft_δ_σ K 2 (by decide)])
    (by rw [whiskerLeft_δ_σ_zero, hZπ, Category.assoc])
  have hU₁ : (K ◁ stdSimplex.δ 1 ≫ U) ≫ π = O ≫ π := by
    rw [Category.assoc, hU, reassoc_of% whiskerLeft_δ_σ K 1 (by decide)]
  have Uc : IsCoCartesianArrows π (K ◁ stdSimplex.δ 1 ≫ U) :=
    IsCoCartesianArrows.long hπ.1 (U₂.symm ▸ Oc) (U₀.symm ▸ Zc)
  obtain ⟨R, R₂, R₀, hR⟩ := exists_prism_over (K ◁ stdSimplex.δ 1 ≫ U) (snd _ _ ≫ η)
    (by rw [← ι₁_second, U₀, Z₁, ι₀_snd_assoc, const_comp]) (k ▷ Δ[2] ≫ t')
    (by rw [hU₁, hO, whisker_exchange_assoc])
    (by rw [Category.assoc, whisker_exchange_assoc, h₀', whiskerRight_snd_assoc])
  have ηc : IsCoCartesianArrows π (snd K Δ[1] ≫ η) := fun x => by
    rwa [lift_snd_assoc, Category.id_comp]
  obtain ⟨G, hG, G₀, G₁, Gc⟩ := exists_comparison_of_coCartesian hπ.1 (h := K ◁ stdSimplex.δ 1 ≫ T)
    (h' := K ◁ stdSimplex.δ 1 ≫ R)
    (by rw [Category.assoc, Category.assoc, hT, hR, whisker_exchange_assoc, whisker_exchange_assoc,
      h₁])
    (by rw [ι₀_long, ι₀_long, T₂, R₂, ι₀_long, U₂, O₀])
    (IsCoCartesianArrows.long hπ.1 (T₂.symm ▸ Hc) (T₀.symm ▸ Bc))
    (IsCoCartesianArrows.long hπ.1 (R₂.symm ▸ Uc) (R₀.symm ▸ ηc))
  refine ⟨G, ?_, ?_, ?_, Gc⟩
  · rw [hG, ← Category.assoc ι₁, ← ι₁_second, T₀, Category.assoc]
  · rw [G₀, ← ι₁_second, T₀]
  · rw [G₁, ← ι₁_second, R₀, ι₁_snd_assoc, const_comp]

end InfinityCat

end
