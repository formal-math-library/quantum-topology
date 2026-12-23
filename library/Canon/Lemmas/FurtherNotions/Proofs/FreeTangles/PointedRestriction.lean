import Canon.Lemmas.CobordismProgram.KanLifts
import Canon.Lemmas.FurtherNotions.FreeTangles.PointedSquares
import Canon.TangleGeneral.Free.Proofs.Freeness.PointedSupport
import Canon.TangleGeneral.Free.Proofs.Freeness.UliftPointed
import Canon.TangleGeneral.Local.Proofs.Pointed

/-!
# Restriction of pointed maps, in every universe

A commutative square of small spaces restricts the pointed maps into a space `X`.  A lifting problem
for this restriction lies in a small subdiagram of `X`, so restriction is a weak equivalence when it
is one for enough small subdiagrams.  Isomorphisms of targets and the lift to a larger universe keep
that property.

## Main results

* `FurtherNotions.FreeTangles.isWeakEquivalence_map_of_subDiagrams`
* `FurtherNotions.FreeTangles.isWeakEquivalence_map_uliftFunctor_iff`
* `FurtherNotions.FreeTangles.isWeakEquivalence_map_of_iso`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HigherCat TangleGeneral TangleGeneral.Freeness

noncomputable section

namespace FurtherNotions.FreeTangles

variable {N : ℕ}

section SubDiagrams

variable {A₀ A B₀ B X : NUpleSimplicialSpace.{u} N} {j : A₀ ⟶ A} {i : B₀ ⟶ B}

/-- Restriction along a square is natural in the target. -/
theorem map_pointedTarget (f₀ : B₀ ⟶ A₀) (f : B ⟶ A) (w : i ≫ f = f₀ ≫ j)
    {C : NUpleSimplicialSpace.{u} N} (g : C ⟶ X) (x : C.Obj) :
    pointedMapSpace.map f₀ f w C x ≫ pointedTarget i g x =
      pointedTarget j g x ≫ pointedMapSpace.map f₀ f w X _ := by
  unfold pointedMapSpace.map pointedTarget
  rw [hoPullback.map_comp, hoPullback.map_comp]
  simp only [coherentNat.precomp_postcomp, Category.comp_id]

/-- Pointed maps into a subdiagram are determined by their images. -/
theorem pointedTarget_incl_cancel (Y : SubDiagram X) (y : Y.diagram.Obj) {K : SSet.{u}}
    {s t : K ⟶ pointedMapSpace j Y.diagram y}
    (h : s ≫ pointedTarget j Y.incl y = t ≫ pointedTarget j Y.incl y) : s = t := by
  refine hoPullback.hom_ext (Y.postcomp_cancel A ?_) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (uncurry_injective (Y.postcomp_cancel A₀ ?_))
  · simpa [pointedTarget] using h =≫ hoPullback.fst _ _
  · have h' := congrArg uncurry (h =≫ hoPullback.path _ _)
    rw [Category.assoc, Category.assoc, pointedTarget, hoPullback.map_path, ← Category.assoc,
      ← Category.assoc, uncurry_natural_right, uncurry_natural_right] at h'
    exact h'

/-- A map from a small simplicial set to the pointed maps out of a small space comes from every
subdiagram that contains a certain small one. -/
theorem exists_small_support_map (hA₀ : IsSmallDiagram A₀) (hA : IsSmallDiagram A) (x : X.Obj)
    {d : (Fin N → SimplexCategory)ᵒᵖ} (a : A.obj d _⦋0⦌) {K : SSet.{u}}
    (hK : ∀ m, Small.{0} (K.obj m)) (σ : K ⟶ pointedMapSpace j X x) :
    ∃ T : SubDiagram X, T.IsSmall ∧ ∀ Y : SubDiagram X, T ≤ Y →
      ∃ (hx : x ∈ Y.obj (op (zeroIndex N), op ⦋0⦌))
        (σ' : K ⟶ pointedMapSpace j Y.diagram ⟨x, hx⟩),
        σ' ≫ pointedTarget j Y.incl ⟨x, hx⟩ = σ := by
  obtain ⟨T, hT, h⟩ := exists_small_support j hA₀ hA x d a (𝟙 K) hK hK σ
    (σ ≫ pointedMapSpace.evalAt j X x d a) (Category.id_comp _).symm
  exact ⟨T, hT, fun Y hY ↦ let ⟨hx, σ', _, hσ, _⟩ := h Y hY; ⟨hx, σ', hσ⟩⟩

/-- **Restriction of pointed maps between small spaces is decided on small subdiagrams**: it is a
weak equivalence into a space with Kan levels when each small subdiagram lies in one with Kan levels
for which it is a weak equivalence at every object. -/
theorem isWeakEquivalence_map_of_subDiagrams (f₀ : B₀ ⟶ A₀) (f : B ⟶ A) (w : i ≫ f = f₀ ≫ j)
    (hA₀ : IsSmallDiagram A₀) (hA : IsSmallDiagram A) (hB₀ : IsSmallDiagram B₀)
    (hB : IsSmallDiagram B) {d : (Fin N → SimplexCategory)ᵒᵖ} (b : B.obj d _⦋0⦌)
    (hX : ∀ K, SSet.KanComplex (X.obj K)) (x : X.Obj)
    (h : ∀ T : SubDiagram X, T.IsSmall → ∃ Y : SubDiagram X, T ≤ Y ∧
      (∀ K, SSet.KanComplex (Y.diagram.obj K)) ∧
      ∀ y, IsWeakEquivalence (pointedMapSpace.map f₀ f w Y.diagram y)) :
    IsWeakEquivalence (pointedMapSpace.map f₀ f w X x) := by
  have := Local.kanComplex_pointedMapSpace j hX x
  have := Local.kanComplex_pointedMapSpace i hX x
  refine CobordismProgram.KanLifts.isWeakEquivalence_of_lifts _ fun l σ τ e ↦ ?_
  have hΔ : ∀ m, Small.{0} ((Δ[l] : SSet.{u}).obj m) :=
    CobordismGeneral.Localisation.small_stdSimplex_obj ⦋l⦌
  obtain ⟨T, hT, hσ⟩ := exists_small_support_map hA₀ hA x ((f.app d).app (op ⦋0⦌) b)
    (fun m ↦ have := hΔ m; inferInstance) σ
  obtain ⟨T', hT', hτ⟩ := exists_small_support_map hB₀ hB x b hΔ τ
  obtain ⟨Y, hY, hYK, hw⟩ := h (T ⊔ T') fun c ↦ by
    have := hT c
    have := hT' c
    rw [Subfunctor.max_obj]
    infer_instance
  obtain ⟨hx, σ', hσ'⟩ := hσ Y (le_sup_left.trans hY)
  obtain ⟨_, τ', hτ'⟩ := hτ Y (le_sup_right.trans hY)
  have := Local.kanComplex_pointedMapSpace j hYK ⟨x, hx⟩
  have := Local.kanComplex_pointedMapSpace i hYK ⟨x, hx⟩
  let P := pointedTarget j Y.incl ⟨x, hx⟩
  let Q := pointedTarget i Y.incl ⟨x, hx⟩
  have n : pointedMapSpace.map f₀ f w Y.diagram ⟨x, hx⟩ ≫ Q = P ≫ pointedMapSpace.map f₀ f w X x :=
    map_pointedTarget f₀ f w Y.incl ⟨x, hx⟩
  obtain ⟨L, G, hL, hG₀, hG₁, hG⟩ := CobordismProgram.KanLifts.exists_lift_homotopy_rel
    (pointedMapSpace.map f₀ f w Y.diagram ⟨x, hx⟩) (hw _) ∂Δ[l].ι σ' τ'
    (pointedTarget_incl_cancel Y ⟨x, hx⟩ ((Category.assoc _ _ _).trans
      ((congrArg (σ' ≫ ·) n).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pointedMapSpace.map f₀ f w X x) hσ').trans
          (e.trans ((congrArg (∂Δ[l].ι ≫ ·) hτ').symm.trans (Category.assoc _ _ _).symm)))))))
  refine ⟨L ≫ P, G ≫ Q, ?_, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P) hL).trans hσ')
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q) hG₀).trans hτ')
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q) hG₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (L ≫ ·) n).trans (Category.assoc _ _ _).symm)))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q) hG).trans
      ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (σ' ≫ ·) n).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ pointedMapSpace.map f₀ f w X x) hσ')))))))

/-- Composition with an isomorphism of squares keeps the property that restriction is a weak
equivalence of pointed maps. -/
theorem isWeakEquivalence_map_isIso_comp {f₀ : B₀ ⟶ A₀} {f : B ⟶ A} {w : i ≫ f = f₀ ≫ j} {x : X.Obj}
    (h : IsWeakEquivalence (pointedMapSpace.map f₀ f w X x)) {E₀ E : NUpleSimplicialSpace.{u} N}
    {l : E₀ ⟶ E} {g₀ : E₀ ⟶ B₀} {g : E ⟶ B} [IsIso g₀] [IsIso g] (v : l ≫ g = g₀ ≫ i)
    {h₀ : E₀ ⟶ A₀} {h₁ : E ⟶ A} (e₀ : g₀ ≫ f₀ = h₀) (e₁ : g ≫ f = h₁) (w' : l ≫ h₁ = h₀ ≫ j) :
    IsWeakEquivalence (pointedMapSpace.map h₀ h₁ w' X x) := by
  have : IsIso (pointedMapSpace.map g₀ g v X x) := by
    refine ⟨pointedMapSpace.map (inv g₀) (inv g) (by simp [← reassoc_of% v]) X x, ?_, ?_⟩ <;>
      rw [pointedMapSpace.map_comp] <;>
      simp only [IsIso.inv_hom_id, IsIso.hom_inv_id, pointedMapSpace.map_id]
  exact isWeakEquivalence_map_comp h (isWeakEquivalence_of_isIso _) e₀ e₁ w'

/-- An isomorphism of targets keeps the property that restriction along a square is a weak
equivalence of pointed maps. -/
theorem isWeakEquivalence_map_of_iso (f₀ : B₀ ⟶ A₀) (f : B ⟶ A) (w : i ≫ f = f₀ ≫ j)
    {C : NUpleSimplicialSpace.{u} N} (e : C ≅ X) (x : C.Obj)
    (h : IsWeakEquivalence (pointedMapSpace.map f₀ f w C x)) :
    IsWeakEquivalence (pointedMapSpace.map f₀ f w X (NUpleSimplicialSpace.objMap e.hom x)) := by
  have hiso : ∀ E : NUpleSimplicialSpace.{u} N, IsIso (coherentNat.postcomp E e.hom) := fun E ↦
    ⟨coherentNat.postcomp E e.inv, by
      constructor <;> rw [← coherentNat.postcomp_comp] <;> simp [coherentNat.postcomp_id]⟩
  have hp : ∀ {E₀ E : NUpleSimplicialSpace.{u} N} (k : E₀ ⟶ E), IsIso (pointedTarget k e.hom x) :=
    fun {E₀ E} k ↦ have := hiso E; have := hiso E₀; hoPullback.isIso_map _ _ _ _ _
  have := hp j
  have := hp i
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso (pointedTarget j e.hom x)) ?_
  exact (congrArg IsWeakEquivalence (map_pointedTarget f₀ f w e.hom x)).mp
    (h.comp (isWeakEquivalence_of_isIso (pointedTarget i e.hom x)))

end SubDiagrams

section Ulift

variable {A₀ A B₀ B : NUpleSimplicialSpace.{0} N}

/-- The lifted space of pointed maps is the space of pointed maps between the lifts. -/
def pointedUlift (j : A₀ ⟶ A) (Z : NUpleSimplicialSpace.{0} N) (z : Z.Obj) :
    SSet.uliftFunctor.{u, 0}.obj (pointedMapSpace j Z z) ⟶
      pointedMapSpace (Functor.whiskerRight j SSet.uliftFunctor.{u, 0})
        (Z ⋙ SSet.uliftFunctor.{u, 0}) (ULift.up z) :=
  hoPullbackUlift.{u} _ _ ≫ hoPullback.map (coherentNatUliftIso A Z).hom
    (SSet.stdSimplexUliftIso 0).hom (coherentNatUliftIso A₀ Z).hom (coherentNatUliftIso_precomp j)
    (by
      refine SSet.hom_ext fun _ ↦ ?_
      refine ConcreteCategory.hom_ext _ _ fun _ ↦ ?_
      exact Subtype.ext (funext fun _ ↦ funext fun _ ↦
        SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))

instance isIso_pointedUlift (j : A₀ ⟶ A) (Z : NUpleSimplicialSpace.{0} N) (z : Z.Obj) :
    IsIso (pointedUlift.{u} j Z z) :=
  IsIso.comp_isIso' (isIso_hoPullbackUlift _ _) (hoPullback.isIso_map _ _ _ _ _)

/-- Restriction along a lifted square is a weak equivalence of pointed maps exactly when restriction
along the square is one. -/
theorem isWeakEquivalence_map_uliftFunctor_iff {j : A₀ ⟶ A} {i : B₀ ⟶ B} (f₀ : B₀ ⟶ A₀) (f : B ⟶ A)
    (w : i ≫ f = f₀ ≫ j) (Z : NUpleSimplicialSpace.{0} N) (z : Z.Obj) :
    IsWeakEquivalence (pointedMapSpace.map (Functor.whiskerRight f₀ SSet.uliftFunctor.{u, 0})
      (Functor.whiskerRight f SSet.uliftFunctor.{u, 0})
      (j := Functor.whiskerRight j SSet.uliftFunctor.{u, 0})
      (i := Functor.whiskerRight i SSet.uliftFunctor.{u, 0})
      (by rw [← Functor.whiskerRight_comp, w, Functor.whiskerRight_comp])
      (Z ⋙ SSet.uliftFunctor.{u, 0}) (ULift.up z)) ↔
      IsWeakEquivalence (pointedMapSpace.map f₀ f w Z z) := by
  have hj := isWeakEquivalence_of_isIso (pointedUlift.{u} j Z z)
  have hi := isWeakEquivalence_of_isIso (pointedUlift.{u} i Z z)
  have e : SSet.uliftFunctor.{u, 0}.map (pointedMapSpace.map f₀ f w Z z) ≫ pointedUlift.{u} i Z z =
      pointedUlift.{u} j Z z ≫ pointedMapSpace.map
        (Functor.whiskerRight f₀ SSet.uliftFunctor.{u, 0})
        (Functor.whiskerRight f SSet.uliftFunctor.{u, 0})
        (by rw [← Functor.whiskerRight_comp, w, Functor.whiskerRight_comp])
        (Z ⋙ SSet.uliftFunctor.{u, 0}) (ULift.up z) := by
    have e₀ : SSet.uliftFunctor.{u, 0}.map (𝟙 Δ[0]) ≫ (SSet.stdSimplexUliftIso.{u} 0).hom =
        (SSet.stdSimplexUliftIso 0).hom := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    unfold pointedUlift pointedMapSpace.map
    rw [map_hoPullbackUlift_assoc, Category.assoc, hoPullback.map_comp, hoPullback.map_comp]
    simp only [coherentNatUliftIso_precomp, e₀, Category.comp_id]
  refine ⟨fun h ↦ isWeakEquivalence_of_uliftFunctor_map.{u} (.of_comp_right hi ?_),
    fun h ↦ .of_comp_left hj ?_⟩
  · rw [e]
    exact hj.comp h
  · rw [← e]
    exact (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map h).comp hi

end Ulift

end FurtherNotions.FreeTangles
