import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.PointwiseInvertible

/-!
# Natural equivalences on cores

A natural equivalence between maps of quasicategories restricts to a homotopy between the maps of
cores.  So an equivalence of quasicategories gives a map of cores with an inverse up to homotopy.

## Main results

* `InfinityCat.AreNaturallyEquivalent.exists_homotopy_coreMap`: the homotopy.
* `InfinityCat.IsEquivalence.exists_homotopy_inverse_coreMap`: the inverse.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- A map from the interval lands in the core as soon as its edge is invertible. -/
theorem range_le_core_of_stdSimplex_one [Quasicategory X] (g : Δ[1] ⟶ X)
    (hg : X.IsInvertibleEdge (yonedaEquiv g)) : Subcomplex.range g ≤ core X := by
  rintro d _ ⟨s, rfl⟩ e
  rw [← NatTrans.naturality_apply]
  generalize (Δ[1] : SSet.{u}).map e.op s = t
  obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  by_cases hφ : φ = 𝟙 _
  · subst hφ
    obtain ⟨I⟩ := hg
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (yonedaEquiv g)) rfl
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  · obtain ⟨i, rfl⟩ : ∃ i, φ = SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i := by
      refine ⟨φ.toOrderHom 0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))⟩
      change φ.toOrderHom j = φ.toOrderHom 0
      have hle : φ.toOrderHom 0 ≤ φ.toOrderHom 1 := φ.toOrderHom.monotone (by decide)
      by_contra hne
      refine hφ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
      fin_cases j
      · exact absurd rfl hne
      · have key : ∀ a b : Fin 2, a ≤ b → ¬b = a → a = 0 ∧ b = 1 := by decide
        obtain ⟨e₀, e₁⟩ := key _ _ hle hne
        fin_cases k
        · exact e₀
        · exact e₁
    refine isInvertibleEdge_of_edge_eq (f := Edge.id (g.app _
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)))) ?_ (isInvertibleEdge_id _)
    exact (NatTrans.naturality_apply g (SimplexCategory.σ 0).op _).symm

/-- **A natural equivalence restricts to a homotopy of maps of cores.** -/
theorem AreNaturallyEquivalent.exists_homotopy_coreMap [Quasicategory Y] {f g : X ⟶ Y}
    (h : AreNaturallyEquivalent f g) :
    ∃ H : (core X : SSet.{u}) ⊗ Δ[1] ⟶ (core Y : SSet.{u}),
      ι₀ ≫ H = coreMap f ∧ ι₁ ≫ H = coreMap g := by
  obtain ⟨η, h₀, h₁, hη⟩ := h
  have hc := range_le_core_of_stdSimplex_one (curry η) hη.isInvertibleEdge_curry
  have hH : Subcomplex.range ((core X).ι ▷ Δ[1] ≫ η) ≤ core Y := by
    rintro d _ ⟨⟨⟨x, hx⟩, t⟩, rfl⟩ e
    refine isInvertibleEdge_of_edge_eq ?_ ((IsInvertibleEdge.of_prod
      (e := Edge.mk' (X := (X ⊗ (ihom X).obj Y : SSet.{u}))
        (X.map e.op x, ((ihom X).obj Y).map e.op ((curry η).app d t)))
      (isInvertibleEdge_of_edge_eq rfl (hx e))
      (isInvertibleEdge_of_edge_eq rfl (hc d ⟨t, rfl⟩ e))).map ((ihom.ev X).app Y))
    refine (NatTrans.naturality_apply ((ihom.ev X).app Y) e.op
      (show (X ⊗ (ihom X).obj Y : SSet.{u}).obj d from (x, (curry η).app d t))).trans ?_
    exact congrArg (fun k : X ⊗ Δ[1] ⟶ Y => Y.map e.op (k.app d (x, t)))
      ((uncurry_eq (curry η)).symm.trans (uncurry_curry η))
  refine ⟨Subcomplex.lift _ hH, ?_, ?_⟩ <;>
    rw [← cancel_mono (core Y).ι, Category.assoc, Subcomplex.lift_ι, coreMap_ι]
  · rw [← h₀, ← Category.assoc, ← Category.assoc]
    rfl
  · rw [← h₁, ← Category.assoc, ← Category.assoc]
    rfl

/-- **An equivalence of quasicategories has an inverse up to homotopy on cores.** -/
theorem IsEquivalence.exists_homotopy_inverse_coreMap {F : X ⟶ Y} (h : IsEquivalence F) :
    ∃ (ψ : (core Y : SSet.{u}) ⟶ (core X : SSet.{u}))
      (H : (core X : SSet.{u}) ⊗ Δ[1] ⟶ (core X : SSet.{u}))
      (K : (core Y : SSet.{u}) ⊗ Δ[1] ⟶ (core Y : SSet.{u})),
      ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = coreMap F ≫ ψ ∧ ι₀ ≫ K = 𝟙 _ ∧ ι₁ ≫ K = ψ ≫ coreMap F := by
  obtain ⟨_, _, G, h₁, h₂⟩ := h
  obtain ⟨H, hH₀, hH₁⟩ := h₁.exists_homotopy_coreMap
  obtain ⟨K, hK₀, hK₁⟩ := h₂.symm.exists_homotopy_coreMap
  exact ⟨coreMap G, H, K, hH₀.trans (coreMap_id X), hH₁.trans (coreMap_comp F G),
    hK₀.trans (coreMap_id Y), hK₁.trans (coreMap_comp G F)⟩

end InfinityCat
