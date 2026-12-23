import Canon.Lemmas.InfinityCat.BarExistence.Proofs.LevelUniversal
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.Realization
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.BarCompletion

/-!
# Existence of the bar construction

Let `M` and `N` be presentable infinity-categories tensored over `A` from the right and from the
left. The tensor products `M ⊗ Aⁿ ⊗ N` are the values of a simplicial object of infinity-categories
with small colimits. If `N` is stable, they are presentable and stable, and the colimits of this
simplicial object are the relative tensor products `M ⊗_A N`.

## Main results

* `InfinityCat.BarExistence.exists_isBarConstruction`: the simplicial object exists.
* `InfinityCat.BarExistence.exists_isBarConstruction_stablePrL`: it is one of presentable stable
  infinity-categories if `N` is stable.
* `InfinityCat.BarExistence.exists_isBarConstruction_isStableRelativeTensor_iff`: relative tensor
  products are geometric realisations of the bar construction.

See more: Lurie, *Higher Algebra*, Section 4.8.4.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FurtherTheory.StableRelativeTensor
open MonoidalClosed (pre)

noncomputable section

namespace InfinityCat.BarExistence

open BarRealization

section Class

variable {A M N : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (l : N ⟶ A)

/-- The functors on the fibres of the bar construction that preserve colimits separately in each
variable. -/
def IsSeparatelyCocontinuous (k : (NDelta.{u} 1) _⦋0⦌) (E : SSet.{u})
    (F : (fibre (barToBase p r l) k : SSet.{u}) ⟶ E) : Prop :=
  ∀ (n : ℕ) (h : (NDelta.pt fun _ : Fin 1 => ⦋n⦌) = k), PreservesColimitsInEachEntry.{w} p r l n
    (eqToHom (congrArg (fun k => (fibre (barToBase p r l) k : SSet.{u})) h) ≫ F)

variable {p r l}

theorem isSeparatelyCocontinuous_pt_iff {n : ℕ} {E : SSet.{u}}
    {F : (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ E} :
    IsSeparatelyCocontinuous.{w} p r l _ E F ↔ PreservesColimitsInEachEntry.{w} p r l n F := by
  refine ⟨fun h => ?_, fun h m hm => ?_⟩
  · have := h n rfl
    rwa [eqToHom_refl, Category.id_comp] at this
  · obtain rfl : m = n := congrArg (fun s => ((nerveEquiv s).unop.shape 0).len) hm
    rwa [eqToHom_refl, Category.id_comp]

end Class

variable {A M N : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- **The bar construction exists in a class of infinity-categories with small colimits** if the
tensor products `M ⊗ Aⁿ ⊗ N` do. -/
theorem exists_isBarConstruction_of_isUniversalIn {Q : SSet.{w + 1} → Prop}
    (hQ : ∀ E, Q E → Quasicategory E)
    (hr : FurtherTheory.IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : FurtherTheory.IsCocontinuouslyTensored.{w} p l)
    (h : ∀ n : ℕ, ∃ (Z : SSet.{w + 1})
      (g : (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{w + 1}) ⟶ Z),
        IsUniversalIn.{w} Q (fun E F => PreservesColimitsInEachEntry.{w} p r l n (E := E) F) g) :
    ∃ (B : SSet.uliftFunctor.{w + 2, w + 1}.obj (NDelta.{w + 1} 1) ⟶ CatInfty.{w + 1})
      (θ : pullback r l ⟶ catElements B), IsBarConstruction.{w} p r l Q B θ := by
  obtain ⟨hbar, -⟩ := isCoCartesianFibration_and_components
    hl.tensored.isDeltaMonoidal.isCoCartesianFibration
    (FurtherTheory.RightTensored.isCoCartesianFibration hr.tensored)
    hl.tensored.isCoCartesianFibration
    (FurtherTheory.RightTensored.isCoCartesianEdge_map hr.tensored)
    hl.tensored.isCoCartesianEdge_map hl.tensored.isIsofibration
  have h₁ : ∀ k {E : SSet.{w + 1}} {F G : (fibre (barToBase p r l) k : SSet.{w + 1}) ⟶ E}, Q E →
      AreNaturallyEquivalent F G → IsSeparatelyCocontinuous.{w} p r l k E F →
        IsSeparatelyCocontinuous.{w} p r l k E G := by
    intro k E F G hE e h
    obtain ⟨n, rfl⟩ := FurtherTheorems.SmallTensor.exists_eq_pt k
    have := hQ E hE
    exact isSeparatelyCocontinuous_pt_iff.2 ((isSeparatelyCocontinuous_pt_iff.1 h).congr e)
  have h₂ : ∀ k {E E' : SSet.{w + 1}} (F : (fibre (barToBase p r l) k : SSet.{w + 1}) ⟶ E)
      (G : E ⟶ E'), Q E → Q E' → IsSeparatelyCocontinuous.{w} p r l k E F →
        PreservesSmallColimits.{w} G → IsSeparatelyCocontinuous.{w} p r l k E' (F ≫ G) := by
    intro k E E' F G _ _ h hG
    obtain ⟨n, rfl⟩ := FurtherTheorems.SmallTensor.exists_eq_pt k
    refine isSeparatelyCocontinuous_pt_iff.2 fun K j R c L hR hc hL hj => ?_
    exact (congrArg PreservesSmallColimits.{w} (Category.assoc _ _ _)).mp
      (PresentableObj.preservesSmallColimits_comp
        (isSeparatelyCocontinuous_pt_iff.1 h K j R c L hR hc hL hj) hG)
  have h₃ : ∀ {k k'} (e : Edge k k') (t : (fibre (barToBase p r l) k : SSet.{w + 1}) ⟶
      fibre (barToBase p r l) k'), IsAssociatedFunctor (barToBase p r l) e t → ∀ {E : SSet.{w + 1}}
        (G : (fibre (barToBase p r l) k' : SSet.{w + 1}) ⟶ E), Q E →
          IsSeparatelyCocontinuous.{w} p r l k' E G →
            IsSeparatelyCocontinuous.{w} p r l k E (t ≫ G) := by
    intro k k' e t ht E G _ h
    obtain ⟨n, rfl⟩ := FurtherTheorems.SmallTensor.exists_eq_pt k
    obtain ⟨m, rfl⟩ := FurtherTheorems.SmallTensor.exists_eq_pt k'
    obtain ⟨α, rfl⟩ := FurtherTheorems.SmallTensor.exists_eq_edgeOf e
    exact isSeparatelyCocontinuous_pt_iff.2
      (preservesColimitsInEachEntry_transport hr hl α ht (isSeparatelyCocontinuous_pt_iff.1 h))
  have h₄ : ∀ k, ∃ (Z : SSet.{w + 1}) (g : (fibre (barToBase p r l) k : SSet.{w + 1}) ⟶ Z),
      IsUniversalIn.{w} Q (IsSeparatelyCocontinuous.{w} p r l k) g := by
    intro k
    obtain ⟨n, rfl⟩ := FurtherTheorems.SmallTensor.exists_eq_pt k
    rw [show IsSeparatelyCocontinuous.{w} p r l (NDelta.pt fun _ : Fin 1 => ⦋n⦌) = fun E F =>
      PreservesColimitsInEachEntry.{w} p r l n (E := E) F from
        funext fun E => funext fun F => propext isSeparatelyCocontinuous_pt_iff]
    exact h n
  obtain ⟨B, θ, hθ, hθc, hu⟩ := exists_universal_map.{w} (D := (DeltaN.{w + 1} 1)ᵒᵖ) hbar
    (Q := Q) hQ (IsSeparatelyCocontinuous.{w} p r l) h₁ h₂ h₃ h₄
  refine ⟨B ≫ Subcomplex.ι _, θ, ?_, hθ, hθc, fun n E hE => ?_⟩
  · rintro d _ ⟨x, rfl⟩
    exact (B.app d x).2
  · exact (congrArg (IsEquivalenceBetween _ _)
      (Set.ext fun F => isSeparatelyCocontinuous_pt_iff)).mp (hu (NDelta.pt fun _ => ⦋n⦌) E hE)

/-- **The bar construction exists.** Let `M` and `N` be presentable infinity-categories tensored
over a presentable monoidal infinity-category `A`, from the right and from the left, by actions that
preserve small colimits in each variable. Then there is a simplicial object `[n] ↦ M ⊗ Aⁿ ⊗ N` of
the infinity-category of infinity-categories with small colimits. -/
theorem exists_isBarConstruction
    (hr : FurtherTheory.IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : FurtherTheory.IsCocontinuouslyTensored.{w} p l)
    (hA : ∃ _ : Quasicategory (deltaUnderlying 1 p : SSet.{w + 1}),
      IsPresentable.{w} (deltaUnderlying 1 p : SSet.{w + 1}))
    (hM : ∃ _ : Quasicategory (tensoredUnderlying p r : SSet.{w + 1}),
      IsPresentable.{w} (tensoredUnderlying p r : SSet.{w + 1}))
    (hN : ∃ _ : Quasicategory (tensoredUnderlying p l : SSet.{w + 1}),
      IsPresentable.{w} (tensoredUnderlying p l : SSet.{w + 1})) :
    ∃ (B : SSet.uliftFunctor.{w + 2, w + 1}.obj (NDelta.{w + 1} 1) ⟶
        (cocompleteCategories.{w, w + 1} : SSet.{w + 2}))
      (θ : pullback r l ⟶ catElements (B ≫ Subcomplex.ι _)),
        IsBarConstruction.{w} p r l IsCocompleteCategory.{w} (B ≫ Subcomplex.ι _) θ := by
  obtain ⟨B, θ, h⟩ := exists_isBarConstruction_of_isUniversalIn (fun E hE => hE.choose) hr hl
    fun n => (exists_isUniversalIn hr.tensored hl.tensored hA hM hN n).imp
      fun Z => Exists.imp fun g h => h.2.2
  obtain ⟨B, rfl⟩ : ∃ B', B = B' ≫ cocompleteCategories.{w, w + 1}.ι :=
    ⟨Subcomplex.lift B h.range_le, (Subcomplex.lift_ι B h.range_le).symm⟩
  exact ⟨B, θ, h⟩

/-- **The bar construction exists in presentable stable infinity-categories** if, in addition, `N`
is stable. -/
theorem exists_isBarConstruction_stablePrL
    (hr : FurtherTheory.IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : FurtherTheory.IsCocontinuouslyTensored.{w} p l)
    (hA : ∃ _ : Quasicategory (deltaUnderlying 1 p : SSet.{w + 1}),
      IsPresentable.{w} (deltaUnderlying 1 p : SSet.{w + 1}))
    (hM : ∃ _ : Quasicategory (tensoredUnderlying p r : SSet.{w + 1}),
      IsPresentable.{w} (tensoredUnderlying p r : SSet.{w + 1}))
    (hN : IsPresentableStable.{w} (tensoredUnderlying p l : SSet.{w + 1})) :
    ∃ (B : SSet.uliftFunctor.{w + 2, w + 1}.obj (NDelta.{w + 1} 1) ⟶
        (stablePrL.{w, w + 1} : SSet.{w + 2}))
      (θ : pullback r l ⟶ catElements (B ≫ stableInclusion)),
        IsBarConstruction.{w} p r l IsPresentableStable.{w} (B ≫ stableInclusion) θ := by
  have H : ∃ (B : SSet.uliftFunctor.{w + 2, w + 1}.obj (NDelta.{w + 1} 1) ⟶ CatInfty.{w + 1})
      (θ : pullback r l ⟶ catElements B),
        IsBarConstruction.{w} p r l IsPresentableStable.{w} B θ := by
    refine exists_isBarConstruction_of_isUniversalIn (fun E hE => hE.1.choose) hr hl fun n => ?_
    obtain ⟨Z, g, hZ, hs, h⟩ := exists_isUniversalIn hr.tensored hl.tensored hA hM hN.1 n
    exact ⟨Z, g, ⟨hZ, hs hN.2⟩, fun E hE => h.2 E ⟨hE.1.choose, hE.1.choose_spec.1⟩⟩
  obtain ⟨B, θ, h⟩ := H
  obtain ⟨e, he⟩ := exists_iso_stablePrL.{w, w + 1}
  obtain ⟨B, rfl⟩ : ∃ B', B = B' ≫ stableInclusion :=
    ⟨Subcomplex.lift B h.range_le ≫ e.inv, (Subcomplex.lift_ι B h.range_le).symm.trans
      ((congrArg (_ ≫ ·) ((Iso.eq_inv_comp e).2 he)).trans (Category.assoc _ _ _).symm)⟩
  exact ⟨B, θ, h⟩

/-- **The relative tensor product is the geometric realisation of the bar construction.** Let `M`
and `N` be presentable infinity-categories tensored over a presentable monoidal infinity-category
`A`, from the right and from the left, by actions that preserve small colimits in each variable, and
let `N` be stable. Then there is a simplicial object `B` of the infinity-category of presentable
stable infinity-categories with `B_n = M ⊗ Aⁿ ⊗ N`, and `T` is a relative tensor product `M ⊗_A N`
exactly when it is the colimit of `B`. -/
theorem exists_isBarConstruction_isStableRelativeTensor_iff
    (hr : FurtherTheory.IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : FurtherTheory.IsCocontinuouslyTensored.{w} p l)
    (hA : ∃ _ : Quasicategory (deltaUnderlying 1 p : SSet.{w + 1}),
      IsPresentable.{w} (deltaUnderlying 1 p : SSet.{w + 1}))
    (hM : ∃ _ : Quasicategory (tensoredUnderlying p r : SSet.{w + 1}),
      IsPresentable.{w} (tensoredUnderlying p r : SSet.{w + 1}))
    (hN : IsPresentableStable.{w} (tensoredUnderlying p l : SSet.{w + 1})) :
    ∃ (B : SSet.uliftFunctor.{w + 2, w + 1}.obj (NDelta.{w + 1} 1) ⟶
        (stablePrL.{w, w + 1} : SSet.{w + 2}))
      (θ : pullback r l ⟶ catElements (B ≫ stableInclusion)),
        IsBarConstruction.{w} p r l IsPresentableStable.{w} (B ≫ stableInclusion) θ ∧
        ∀ T, (∃ P : pullback r l ⟶ carrier T, IsStableRelativeTensor.{w} p r l P) ↔
          ∃ c : SSet.uliftFunctor.{w + 2, w + 1}.obj (NDelta.{w + 1} 1) ⊗ Δ[1] ⟶
            (stablePrL.{w, w + 1} : SSet.{w + 2}), ι₀ ≫ c = B ∧ IsColimitCocone c T := by
  obtain ⟨B, θ, h⟩ := exists_isBarConstruction_stablePrL hr hl hA hM hN
  exact ⟨B, θ, h, exists_isStableRelativeTensor_iff hr hl h⟩

end InfinityCat.BarExistence
