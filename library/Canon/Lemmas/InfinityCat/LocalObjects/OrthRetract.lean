import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.Stable.SquareDuality

/-!
# Orthogonality along homotopy retractions over the base

A map that lifts homotopies from the end `1` and is a homotopy retract over the base of another
map is orthogonal to all the maps of diagrams to which that one is: push the lifts there, extend
them, pull the extension back and carry it along the homotopy.  The homotopy retractions between
left fibrations give such data after reversing the simplices.  Orthogonality to a base change is
orthogonality over the composite diagrams.

## Main results

* `InfinityCat.LiftsHomotopiesFromOne.isOrth_of_retraction`
* `InfinityCat.exists_op_retraction`
* `InfinityCat.isOrth_iff_of_isPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {R R' C A W : SSet.{u}} {π : R ⟶ C} {π' : R' ⟶ C}

/-- A homotopy retract over the base of a map orthogonal to `i` is orthogonal to `i`, if it lifts
homotopies from the end `1`. -/
theorem LiftsHomotopiesFromOne.isOrth_of_retraction (hπ : LiftsHomotopiesFromOne π) (f : R ⟶ R')
    (g : R' ⟶ R) (hf : f ≫ π' = π) (hg : g ≫ π = π') (Φ : R ⊗ Δ[1] ⟶ R) (h₀ : ι₀ ≫ Φ = 𝟙 R)
    (h₁ : ι₁ ≫ Φ = f ≫ g) (hΦ : Φ ≫ π = fst _ _ ≫ π) {p : W ⟶ C} {i : A ⟶ W} [Mono i]
    (h : IsOrth π' p i) : IsOrth π p i := by
  intro N M g₁ g₂ hg₁ hg₂ hc
  obtain ⟨k, hk₁, hk₂, hk⟩ := h M (g₁ ≫ f) (g₂ ≫ f) (by rw [Category.assoc, hf, hg₁])
    (by rw [Category.assoc, hf, hg₂]) (by rw [reassoc_of% hc])
  let S : W.Subcomplex := Subcomplex.range i
  let r : (S : SSet.{u}) ⟶ A := inv (Subcomplex.toRange i)
  have hr : r ≫ i = S.ι := by rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  -- the lifts on the union
  obtain ⟨a, ha₁, ha₂⟩ := exists_desc_unionProd_of_eq M S (N ◁ r ≫ g₁) g₂ (by
    rw [← whisker_exchange_assoc, hc, ← hr, whiskerLeft_comp_assoc])
  have ha : a ≫ π = (M.unionProd S).ι ≫ snd _ _ ≫ p := by
    refine (Subcomplex.unionProd.isPushout M S).hom_ext ?_ ?_
    · rw [reassoc_of% ha₁, hg₁, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_snd_assoc,
        whiskerLeft_snd_assoc, reassoc_of% hr]
    · rw [reassoc_of% ha₂, hg₂, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_snd_assoc]
  have hak : a ≫ f ≫ g = (M.unionProd S).ι ≫ k ≫ g := by
    refine (Subcomplex.unionProd.isPushout M S).hom_ext ?_ ?_
    · rw [reassoc_of% ha₁, Subcomplex.unionProd.ι₁_ι_assoc, ← hr, whiskerLeft_comp_assoc,
        reassoc_of% hk₁]
    · rw [reassoc_of% ha₂, Subcomplex.unionProd.ι₂_ι_assoc, reassoc_of% hk₂]
  obtain ⟨L, hLA, -, hL⟩ := hπ (M.unionProd S) (fst _ _ ≫ snd N W ≫ p) (a ▷ Δ[1] ≫ Φ) (k ≫ g)
    (by
      rw [Category.assoc, hΦ, whiskerRight_fst_assoc, ha, whiskerRight_fst_assoc])
    (by rw [Category.assoc, hg, hk, ι₁_fst_assoc])
    (by rw [ι₁_comp_assoc, h₁, hak])
  have hL₀ : (M.unionProd S).ι ≫ ι₀ ≫ L = a := by
    rw [← ι₀_comp_assoc, hLA, ι₀_comp_assoc, h₀, Category.comp_id]
  refine ⟨ι₀ ≫ L, ?_, ?_, by rw [Category.assoc, hL, ι₀_fst_assoc]⟩
  · calc N ◁ i ≫ ι₀ ≫ L
        = N ◁ Subcomplex.toRange i ≫ Subcomplex.unionProd.ι₁ M S ≫ (M.unionProd S).ι ≫ ι₀ ≫ L := by
          rw [Subcomplex.unionProd.ι₁_ι_assoc, ← whiskerLeft_comp_assoc, Subcomplex.toRange_ι]
      _ = g₁ := by
          rw [hL₀, ha₁, ← whiskerLeft_comp_assoc, IsIso.hom_inv_id,
            MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [← Subcomplex.unionProd.ι₂_ι_assoc M S, hL₀, ha₂]

/-- Reversing the simplices turns a homotopy retraction over a base, with the identity at the end
`1`, into one with the identity at the end `0`. -/
theorem exists_op_retraction {T U B : SSet.{u}} {p : T ⟶ B} {f : T ⟶ U} {g : U ⟶ T}
    {Φ : T ⊗ Δ[1] ⟶ T} (h₀ : ι₀ ≫ Φ = f ≫ g) (h₁ : ι₁ ≫ Φ = 𝟙 T)
    (hΦ : Φ ≫ p = fst _ _ ≫ p) :
    ∃ Ψ : T.op ⊗ Δ[1] ⟶ T.op, ι₀ ≫ Ψ = 𝟙 _ ∧
      ι₁ ≫ Ψ = opFunctor.map f ≫ opFunctor.map g ∧
      Ψ ≫ opFunctor.map p = fst _ _ ≫ opFunctor.map p := by
  refine ⟨T.op ◁ (stdSimplexOpIso 1).inv ≫ opPair T Δ[1] ≫ opFunctor.map Φ, ?_, ?_, ?_⟩
  · rw [← opFunctor.map_id, ← h₁]
    ext d x
    exact congrArg (fun t => opObjEquiv.symm (Φ.app _ (opObjEquiv x, t)))
      (SSet.stdSimplex.ext _ _ fun _ => rfl)
  · rw [← opFunctor.map_comp, ← h₀]
    ext d x
    exact congrArg (fun t => opObjEquiv.symm (Φ.app _ (opObjEquiv x, t)))
      (SSet.stdSimplex.ext _ _ fun _ => rfl)
  · rw [Category.assoc, Category.assoc, ← opFunctor.map_comp, hΦ]
    ext d ⟨x, t⟩
    rfl

/-- Orthogonality to a base change is orthogonality over the composite diagram. -/
theorem isOrth_iff_of_isPullback {C' : SSet.{u}} {G : C' ⟶ C} {G' : R' ⟶ R} {π' : R' ⟶ C'}
    (sq : IsPullback G' π' π G) {p : W ⟶ C'} {i : A ⟶ W} :
    IsOrth π' p i ↔ IsOrth π (p ≫ G) i := by
  refine ⟨fun h N M g₁ g₂ h₁ h₂ hc => ?_, fun h => h.of_isPullback sq⟩
  obtain ⟨g, hg₁, hg₂, hg⟩ := h M (sq.lift g₁ (snd _ _ ≫ i ≫ p) (by simpa using h₁))
    (sq.lift g₂ (snd _ _ ≫ p) (by simpa using h₂)) (sq.lift_snd _ _ _) (sq.lift_snd _ _ _)
    (sq.hom_ext (by simpa using hc) (by simp))
  refine ⟨g ≫ G', ?_, ?_, ?_⟩
  · rw [reassoc_of% hg₁, sq.lift_fst]
  · rw [reassoc_of% hg₂, sq.lift_fst]
  · rw [Category.assoc, sq.w, reassoc_of% hg]

end InfinityCat
