import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.LastVertexEdges

/-!
# The objects of a left-tensored infinity-category over an object at `[0]`

In a left-tensored infinity-category the fibre over `[0]` of the monoidal infinity-category is
contractible, so the objects of `M` over any of its objects make up the underlying
infinity-category (Lurie, *Higher algebra*, Definition 4.2.2.2).

## Main results

* `InfinityCat.IsAssociatedFunctor.areNaturallyEquivalent_id`: a functor associated to a
  degenerate edge is naturally equivalent to the identity.
* `InfinityCat.IsLeftTensored.exists_isEquivalence_fibre`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A functor associated to a degenerate edge is naturally equivalent to the identity. -/
theorem IsAssociatedFunctor.areNaturallyEquivalent_id {D : Type u} [Category.{0} D] {X : SSet.{u}}
    {π : X ⟶ nerve D} (hπ : IsCoCartesianFibration π) {s : (nerve D) _⦋0⦌} {f : Edge s s}
    (hf : f.edge = (nerve D).σ 0 s) {F : (fibre π s : SSet.{u}) ⟶ fibre π s}
    (hF : IsAssociatedFunctor π f F) : AreNaturallyEquivalent F (𝟙 (fibre π s : SSet.{u})) := by
  have := hπ.1
  obtain ⟨h, hh, h₀, h₁⟩ := hF
  have hσ : ∀ {Y : SSet.{u}} (x : Y _⦋0⦌),
      SSet.yonedaEquiv (SSet.const x : Δ[1] ⟶ Y) = Y.σ 0 x := fun {Y} x =>
    congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => Y.map ψ.op x)
      (SimplexCategory.eq_const_to_zero _).symm
  have hs : SSet.yonedaEquiv.symm f.edge = (SSet.const s : Δ[1] ⟶ nerve D) :=
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, hf, hσ])
  refine hπ.areNaturallyEquivalent_transport f (h := h)
    (h' := fst _ _ ≫ (fibre π s).ι) hh ⟨?_, fun k => ?_⟩ ?_ h₁ ?_
  · rw [hs, Category.assoc, fibre_ι_comp, comp_const, comp_const]
  · rw [lift_fst_assoc, const_comp]
    rw [hσ]
    exact isCoCartesianEdge_σ_zero hπ.1 _
  · rw [h₀, ι₀_fst_assoc]
  · rw [ι₁_fst_assoc, Category.id_comp]

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The objects over an object of the fibre over `[0]` make up the underlying
infinity-category. -/
theorem IsLeftTensored.exists_isEquivalence_fibre (hr : IsLeftTensored p r) {α : A _⦋0⦌}
    (hα : p.app _ α = NDelta.pt fun _ : Fin 1 => ⦋0⦌) :
    ∃ j : (fibre r α : SSet.{u}) ⟶ (tensoredUnderlying p r : SSet.{u}),
      j ≫ (tensoredUnderlying p r).ι = (fibre r α).ι ∧ IsEquivalence j := by
  let P : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋0⦌
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have hπ : IsCoCartesianFibration π := hr.isCoCartesianFibration
  have := hπ.1
  have : InnerFibration p := hr.isDeltaMonoidal.isCoCartesianFibration.1
  have : InnerFibration r := hr.isIsofibration.2.2.1
  let M₀ : SSet.{u} := tensoredUnderlying p r
  have : Quasicategory M₀ := quasicategory_fibre π _
  obtain ⟨F, hF, hE⟩ := hr.segal 0
  have hFid : AreNaturallyEquivalent F (𝟙 M₀) :=
    IsAssociatedFunctor.areNaturallyEquivalent_id hπ lastVertexEdge_zero_edge hF
  have hj : Subcomplex.range (fibre r α).ι ≤ fibre (r ≫ p) P := range_le_fibre _ _ _ <| by
    rw [← Category.assoc, fibre_ι_comp, const_comp, hα]
  refine ⟨Subcomplex.lift _ hj, Subcomplex.lift_ι _ _, ?_⟩
  let q : (fibre (r ≫ p) P : SSet.{u}) ⟶ fibre p P := fibreMap r rfl P
  have hαmem : α ∈ (fibre p P).obj (op ⦋0⦌) := (vertex_mem_fibre_iff _ _ _).2 hα
  have : Quasicategory (Δ[0] : SSet.{u}) :=
    ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  let y : (Δ[0] : SSet.{u}) ⟶ fibre p P := SSet.const ⟨α, hαmem⟩
  have hiso := IsEquivalence.pullback_lift (isIsofibration_fibreMap p r hr.isIsofibration P) hE y
  let φ : (fibre r α : SSet.{u}) ⟶ pullback y q :=
    pullback.lift (stdSimplex.isTerminalObj₀.from _) (Subcomplex.lift _ hj) (by
      refine (cancel_mono (fibre p P).ι).1 ?_
      have hq : q ≫ (fibre p P).ι = (fibre (r ≫ p) P).ι ≫ r := Subcomplex.lift_ι _ _
      rw [Category.assoc, Category.assoc, hq, ← Category.assoc (Subcomplex.lift _ hj),
        Subcomplex.lift_ι, fibre_ι_comp]
      exact (congrArg (stdSimplex.isTerminalObj₀.from _ ≫ ·) (SSet.const_comp _ _)).trans
        (SSet.comp_const _ _))
  have hψ : Subcomplex.range (pullback.snd y q ≫ (fibre (r ≫ p) P).ι) ≤ fibre r α :=
    range_le_fibre _ _ _ <| by
      have e := congrArg (· ≫ (fibre p P).ι) (pullback.condition (f := y) (g := q))
      simp only [Category.assoc] at e
      rw [show q ≫ (fibre p P).ι = (fibre (r ≫ p) P).ι ≫ r from Subcomplex.lift_ι _ _] at e
      rw [Category.assoc, ← e]
      exact (congrArg (pullback.fst y q ≫ ·) (SSet.const_comp _ _)).trans (SSet.comp_const _ _)
  have : IsIso φ := by
    refine ⟨Subcomplex.lift _ hψ, ?_, ?_⟩
    · rw [← cancel_mono (fibre r α).ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc,
        pullback.lift_snd, Subcomplex.lift_ι, Category.id_comp]
    · refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← cancel_mono (fibre (r ≫ p) P).ι,
        Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
  have : Quasicategory (fibre r α : SSet.{u}) := quasicategory_fibre r α
  have : Quasicategory (Δ[0] ⊗ M₀ : SSet.{u}) := hiso.2.1
  have : IsIso (snd (Δ[0] : SSet.{u}) M₀) :=
    ⟨lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
      lift_snd _ _⟩
  have h₁ := hiso.comp (isEquivalence_of_isIso (snd (Δ[0] : SSet.{u}) M₀))
  rw [lift_snd] at h₁
  have h₂ := h₁.of_areNaturallyEquivalent (hFid.comp_left (pullback.snd y q))
  have h₃ := (isEquivalence_of_isIso φ).comp h₂
  refine cast (congrArg IsEquivalence ?_) h₃
  exact (congrArg (φ ≫ ·) (Category.comp_id _)).trans (pullback.lift_snd _ _ _)

end InfinityCat
