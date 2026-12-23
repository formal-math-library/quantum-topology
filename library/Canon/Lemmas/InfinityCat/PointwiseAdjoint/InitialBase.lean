import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ChangeOfBase
import Canon.Lemmas.InfinityCat.RelativeCylinderLift
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.InfinityCat.UnderObjects

/-!
# Final extensions over a base with an initial point

If `y` is a strongly initial point of `K`, the arrows out of it map to `K` by a trivial
fibration, and so do the triples to `Z`.  So a final extension over `K` restricts to a final
object at `y`: over such a base, as the points of an affine, a right adjoint of restriction is
automatically pointwise at the initial point.

## Main results

* `InfinityCat.LocalComma.trivialFibrations_tripleEnd`: the triples of an initial point.
* `InfinityCat.LocalComma.isStronglyFinal_map_toComma_of_initial`: finality at the initial point.
-/

universe u

open CategoryTheory SSet Simplicial Limits MonoidalCategory CartesianMonoidalCategory
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

open MarkedPair

namespace LocalComma

variable {X S K Z L : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K}
  {d : (sectionsOver q (z ≫ v)) _⦋0⦌}

/-- The triples are the base change of the arrows along the ends. -/
theorem isPullback_tripleEnd (σ : L ⟶ K) (z : Z ⟶ K) :
    IsPullback (tripleEnd σ z) (toSlice σ z) z (tripleEnd σ (𝟙 K)) := by
  refine ⟨⟨(toSlice_end σ z).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => triplesLift σ z (s.snd ≫ triplePoint σ (𝟙 K)) (s.snd ≫ tripleArrow σ (𝟙 K)) s.fst
      ((Category.assoc _ _ _).trans ((congrArg (s.snd ≫ ·) (triplePoint_comp σ (𝟙 K))).trans
        (Category.assoc _ _ _).symm))
      ((Category.assoc _ _ _).trans ((congrArg (s.snd ≫ ·)
        ((tripleArrow_comp σ (𝟙 K)).trans (Category.comp_id _))).trans s.condition.symm)))
    (fun s => triplesLift_end _ _ _ _ _ _ _) (fun s => ?_) (fun s m h₁ h₂ => ?_)⟩⟩
  · apply triples_ext
    · simp only [Category.assoc, toSlice, triplesLift_point]
    · simp only [Category.assoc, toSlice, triplesLift_arrow]
    · rw [Category.assoc, toSlice_end, ← Category.assoc, triplesLift_end, s.condition]
  · apply triples_ext
    · rw [triplesLift_point, ← h₂]
      simp only [Category.assoc, toSlice, triplesLift_point]
    · rw [triplesLift_arrow, ← h₂]
      simp only [Category.assoc, toSlice, triplesLift_arrow]
    · rw [triplesLift_end]
      exact h₁

/-- **The arrows out of a strongly initial point map to the base by a trivial fibration.** -/
theorem trivialFibrations_arrowEnd {y : (Δ[0] : SSet.{u}) ⟶ K}
    (hy : IsStronglyInitial (SSet.yonedaEquiv y)) :
    trivialFibrations (tripleEnd y (𝟙 K)) := by
  unfold trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {top bot} sq => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, y = SSet.const x :=
    ⟨SSet.yonedaEquiv y, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  rw [SSet.yonedaEquiv_const] at hy
  let pt : K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from K
  have hx : IsInitialOver pt x := fun n σ τ _ hσ =>
    (hy n σ hσ).imp fun _ h => ⟨h, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let G := toHomotopy (top ≫ tripleArrow (SSet.const x) (𝟙 K))
  obtain ⟨F, hF, hF₀, hF₁, -⟩ := IsInitialOver.exists_cylinder_lift (π := pt) ∂Δ[m] G
    (g₀ := SSet.const x) (g₁ := bot)
    (by rw [← comp_source, Category.assoc, ← triplePoint_comp]; simp [comp_const])
    (by rw [← comp_target, Category.assoc, tripleArrow_comp, Category.comp_id, sq.w])
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun k c' _ => by rwa [const_app_vertex]
  refine ⟨⟨⟨triplesLift (SSet.const x) (𝟙 K) (stdSimplex.isTerminalObj₀.from _) (toArrows F) bot
    (by rw [comp_source, toHomotopy_toArrows, hF₀, comp_const])
    (by rw [comp_target, toHomotopy_toArrows, hF₁, Category.comp_id]), ?_, triplesLift_end ..⟩⟩⟩
  apply triples_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.assoc, triplesLift_arrow]
    refine toHomotopy_injective ?_
    rw [toHomotopy_comp, toHomotopy_toArrows, hF]
  · rw [Category.assoc, triplesLift_end, sq.w]

/-- The triples of a strongly initial point map to the points over the base by a trivial
fibration. -/
theorem trivialFibrations_tripleEnd {y : (Δ[0] : SSet.{u}) ⟶ K}
    (hy : IsStronglyInitial (SSet.yonedaEquiv y)) (z : Z ⟶ K) :
    trivialFibrations (tripleEnd y z) :=
  trivialFibrations_of_isPullback (isPullback_tripleEnd y z).flip (trivialFibrations_arrowEnd hy)

/-- **A final extension over a base with an initial point is final at that point.** -/
theorem isStronglyFinal_map_toComma_of_initial [Quasicategory S] (hq : IsCoCartesianFibration q)
    {y : (Δ[0] : SSet.{u}) ⟶ K} (hy : IsStronglyInitial (SSet.yonedaEquiv y))
    {u : (restrictionComma q v z d) _⦋0⦌} (hu : IsStronglyFinal u) :
    IsStronglyFinal
      ((map q v z d y (Category.comp_id y)).app _ ((toComma q v z d).app _ u)) := by
  let E := tripleEnd y (𝟙 K)
  let E' := tripleEnd y z
  let φ : restrictionComma q v z d ⟶ comma q v z d y :=
    restrictionSquare E E' rfl rfl (toSlice_end y z).symm rfl
  have hφ : toComma q v z d ≫ map q v z d y (Category.comp_id y) = φ := by
    unfold φ toComma restrictionSquare
    exact overObjects.mapSquare_comp _ _ _ _
      (restriction_comp_eq _ _ _ (arrowTriplesMap_end _ _ _))
      (restriction_comp_eq _ _ _ (arrowTriplesMap_end _ _ _))
  obtain ⟨s, -, hs, -⟩ := exists_section_homotopy_over E fun n =>
    trivialFibrations_arrowEnd hy _ (MorphismProperty.monomorphisms.infer_property _)
  have hsz : z = (z ≫ s) ≫ E := by rw [Category.assoc, hs, Category.comp_id]
  let s' : Z ⟶ arrowTriples y z :=
    (isPullback_tripleEnd y z).lift (𝟙 Z) (z ≫ s) ((Category.id_comp z).trans hsz)
  have hs' : s' ≫ E' = 𝟙 Z := (isPullback_tripleEnd y z).lift_fst _ _ _
  have hs't : s' ≫ toSlice y z = z ≫ s := (isPullback_tripleEnd y z).lift_snd _ _ _
  have hsv : s ≫ E ≫ v = v := by rw [reassoc_of% hs]
  have hs'v : s' ≫ E' ≫ z ≫ v = z ≫ v := by rw [reassoc_of% hs']
  let ψ : comma q v z d y ⟶ restrictionComma q v z d :=
    restrictionSquare s s' hsv hs'v hs't
      ((restriction_app_app rfl hs'v (Category.id_comp _) hs' d).trans
        (by rw [restriction_id]; rfl))
  have hψ : trivialFibrations ψ := trivialFibrations_restrictionSquare
    (trivialFibrations_restriction_section hq (trivialFibrations_arrowEnd hy) hs rfl hsv)
    (trivialFibrations_restriction_section hq (trivialFibrations_tripleEnd hy z) hs' rfl hs'v)
  have hφψ : φ ≫ ψ = 𝟙 _ :=
    (restrictionSquare_comp (𝟙 K) (𝟙 Z) hs hs').trans (restrictionSquare_eq_id rfl rfl)
  rw [← NatTrans.comp_app_apply, hφ]
  refine IsStronglyFinal.of_trivialFibration hψ ?_
  rw [← NatTrans.comp_app_apply, hφψ]
  exact hu

end LocalComma

end InfinityCat
