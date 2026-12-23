import Canon.Lemmas.FurtherTheory.RelativeTensor.RightTensored
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.InfinityCat.ProductWithOrder
import Canon.Lemmas.InfinityCat.ReversedMonoidal

/-!
# Right tensored infinity-categories over the monoidal infinity-category itself

A right action of a monoidal infinity-category `p : A ⟶ N(Δᵒᵖ)` is a left action `r : M ⟶ A` of
its reverse.  Read over `p` itself, a family of `M` over `[n]` has its marked entry first: the
inclusion of the first vertex keeps it alone, and that of the last vertex lets all scalars act.

## Main results

* `FurtherTheory.RightTensored.isCoCartesianFibration`,
  `FurtherTheory.RightTensored.isCoCartesianEdge_map`: the fibration over `N(Δᵒᵖ)`.
* `FurtherTheory.RightTensored.segal`: the Segal condition.
* `FurtherTheory.RightTensored.exists_action`: the action.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory.RightTensored

/-- The face of `[1]` that leaves out the first vertex is the inclusion of the last. -/
theorem edgeOf_δ_zero :
    NDelta.lastVertexEdge.{u} 1 = NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2)) :=
  congrArg NDelta.edgeOf (by ext i : 3; fin_cases i; rfl)

/-- The face of `[1]` that leaves out the last vertex is the inclusion of the first. -/
theorem edgeOf_δ_one : NDelta.edgeOf.{u} (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) =
    NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2)) :=
  congrArg NDelta.edgeOf (by ext i : 3; fin_cases i; rfl)

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The square of a right tensored infinity-category over the reversal. -/
theorem isPullback_reverse_comp (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) :
    IsPullback (𝟙 M) (r ≫ p) (r ≫ reversedMonoidal p) (NDelta.reverse 1) :=
  IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.assoc, reversedMonoidal]⟩

/-- A right tensored infinity-category is a coCartesian fibration over `N(Δᵒᵖ)`. -/
theorem isCoCartesianFibration (h : IsLeftTensored (reversedMonoidal p) r) :
    IsCoCartesianFibration (r ≫ p) :=
  h.isCoCartesianFibration.of_isPullback (isPullback_reverse_comp p r)

/-- The map of a right tensored infinity-category to `A` preserves coCartesian edges. -/
theorem isCoCartesianEdge_map (h : IsLeftTensored (reversedMonoidal p) r) (e : M _⦋1⦌)
    (he : IsCoCartesianEdge (r ≫ p) e) : IsCoCartesianEdge p (r.app _ e) := by
  refine (ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff p _).1
    (h.isCoCartesianEdge_map e ?_)
  have := (ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff (r ≫ p) e).2 he
  rwa [reversedMonoidal, Category.assoc] at this

/-- The fibres over `N(Δᵒᵖ)` do not change when the base is reversed. -/
theorem exists_fibre_iso (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (n : ℕ) :
    ∃ (e : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ≅
        fibre (r ≫ reversedMonoidal p) (NDelta.pt fun _ => ⦋n⦌))
      (a : (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ≅
        fibre (reversedMonoidal p) (NDelta.pt fun _ => ⦋n⦌)),
      e.hom ≫ (fibre (r ≫ reversedMonoidal p) (NDelta.pt fun _ => ⦋n⦌)).ι =
          (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌)).ι ∧
        a.hom ≫ (fibre (reversedMonoidal p) (NDelta.pt fun _ => ⦋n⦌)).ι =
          (fibre p (NDelta.pt fun _ => ⦋n⦌)).ι ∧
        e.hom ≫ fibreMap r rfl _ = fibreMap r rfl _ ≫ a.hom := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback (isPullback_reverse_comp p r)
    (NDelta.reverse_app_pt fun _ => ⦋n⦌)
  obtain ⟨a, ha⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩ : IsPullback (𝟙 A) p (reversedMonoidal p) _)
    (NDelta.reverse_app_pt fun _ => ⦋n⦌)
  rw [Category.comp_id] at he ha
  refine ⟨e, a, he, ha, ?_⟩
  rw [← cancel_mono (fibre (reversedMonoidal p) (NDelta.pt fun _ => ⦋n⦌)).ι, Category.assoc,
    Category.assoc, ha, fibreMap, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι, ← Category.assoc,
    he]

/-- **The Segal condition.**  Over `[n]` a right tensored infinity-category is the product of `n`
scalars and its marked first entry. -/
theorem segal (h : IsLeftTensored (reversedMonoidal p) r) (n : ℕ) :
    ∃ F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r,
      IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) F ∧
        IsEquivalence (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F) := by
  obtain ⟨F, hF, hE⟩ := h.segal n
  obtain ⟨e, a, he, ha, hea⟩ := exists_fibre_iso p r n
  obtain ⟨e₀, -, he₀, -, -⟩ := exists_fibre_iso p r 0
  refine ⟨e.hom ≫ F ≫ e₀.inv, hF.of_isPullback_named (isPullback_reverse_comp p r) _ _
    ((reverse_app_edgeOf_const n 0).trans ?_) (NDelta.reverse_app_pt _) (NDelta.reverse_app_pt _)
    (by rw [he, Category.comp_id]) (by rw [he₀, Category.comp_id]), ?_⟩
  · rw [Fin.rev_zero]
    rfl
  · have h' := hE.iso_comp_iso e (a.symm ⊗ᵢ e₀.symm)
    convert h' using 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [reassoc_of% hea]
    · simp

/-- **The action.**  Over `[1]` the last vertex is the scalar acting on the marked entry, by a
functor of two variables that preserves colimits in each of them if the actions do. -/
theorem exists_action (h : IsLeftTensored (reversedMonoidal p) r) :
    ∃ (F D : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ tensoredUnderlying p r)
      (T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
        (tensoredUnderlying p r : SSet.{u})),
      IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) F ∧
        IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) D ∧
        AreNaturallyEquivalent D (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ T) ∧
        ((∀ T, IsActionFunctor (reversedMonoidal p) r T → PreservesColimitsInEachVariable.{w} T) →
          PreservesColimitsInEachVariable.{w} T) := by
  obtain ⟨F, hF, hE⟩ := h.segal 1
  have hM := h.isCoCartesianFibration
  have := hM.1
  obtain ⟨D, hD⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hM
    (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
  obtain ⟨e, a, he, ha, hea⟩ := exists_fibre_iso p r 1
  obtain ⟨e₀, -, he₀, -, -⟩ := exists_fibre_iso p r 0
  obtain ⟨-, -, G, hG, -⟩ := hE
  have hT : AreNaturallyEquivalent D
      (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ G ≫ D) := by
    simpa using hG.comp_right D
  refine ⟨e.hom ≫ F ≫ e₀.inv, e.hom ≫ D ≫ e₀.inv, (a.hom ⊗ₘ e₀.hom) ≫ (G ≫ D) ≫ e₀.inv,
    hF.of_isPullback_named (isPullback_reverse_comp p r) _ _ (reverse_app_edgeOf_const 1 0)
      (NDelta.reverse_app_pt _) (NDelta.reverse_app_pt _) (by rw [he, Category.comp_id])
      (by rw [he₀, Category.comp_id]),
    hD.of_isPullback_named (isPullback_reverse_comp p r) _ _ (reverse_app_edgeOf_const 1 1)
      (NDelta.reverse_app_pt _) (NDelta.reverse_app_pt _) (by rw [he, Category.comp_id])
      (by rw [he₀, Category.comp_id]), ?_,
    fun hc => (hc (G ≫ D) ⟨F, D, edgeOf_δ_zero ▸ hF, edgeOf_δ_one ▸ hD, hT⟩).conj a e₀ e₀.symm⟩
  have h' := (hT.comp_left e.hom).comp_right e₀.inv
  simp only [Category.assoc] at h'
  have key : lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) (e.hom ≫ F ≫ e₀.inv) ≫
      (a.hom ⊗ₘ e₀.hom) = e.hom ≫ lift (fibreMap r rfl _) F :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [hea]) (by simp)
  have key' : lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) (e.hom ≫ F ≫ e₀.inv) ≫
      (a.hom ⊗ₘ e₀.hom) ≫ (G ≫ D) ≫ e₀.inv =
        e.hom ≫ lift (fibreMap r rfl _) F ≫ G ≫ D ≫ e₀.inv := by
    rw [reassoc_of% key, Category.assoc]
  exact (congrArg (AreNaturallyEquivalent _) key').mpr h'

end FurtherTheory.RightTensored
