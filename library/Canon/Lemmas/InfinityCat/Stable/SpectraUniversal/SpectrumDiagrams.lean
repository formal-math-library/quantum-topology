import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.BandStaircase
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.FullPart
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.Tower
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Spectrum diagrams on the cylinder of the band

A spectrum of spaces is a diagram of pointed spaces on the staircase, so a diagram of spaces on
the product of the nerve of the band with the interval: terminal at the end `0`, and at the end
`1` pullback squares with terminal corners.  The same conditions make sense in any
`∞`-category `Y`; when `Y` is pointed and its loop squares are determined by their first corner,
such a diagram is determined by its value at `((0, 0), 1)`.

## Main definitions and results

* `InfinityFoundations.spectrumDiagrams Y`: the diagrams.
* `InfinityFoundations.hasLiftingProperty_spectrumDiagrams`: their determination by one value.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityFoundations

open InfinityCat (Band)

variable {Y Z S V : SSet.{u}}

/-- If a full part lies over a full part of the base by a map that lifts against boundary
inclusions, and the latter part lifts over a third simplicial set, then so does their composite. -/
theorem hasLiftingProperty_fullSubcomplex_comp {π : Z ⟶ S} {ρ : S ⟶ V} {P : Set (Z _⦋0⦌)}
    {Q : Set (S _⦋0⦌)} {n : ℕ}
    (h : HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((InfinityCat.fullSubcomplex Z P).ι ≫ π))
    (h' : HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((InfinityCat.fullSubcomplex S Q).ι ≫ ρ)) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((InfinityCat.fullSubcomplex Z {z | z ∈ P ∧ π.app _ z ∈ Q}).ι ≫ π ≫ ρ) := by
  refine ⟨fun {σ τ} sq ↦ ?_⟩
  let R := InfinityCat.fullSubcomplex Z {z | z ∈ P ∧ π.app _ z ∈ Q}
  have hR : ∀ z : (R : SSet.{u}) _⦋0⦌, z.1 ∈ P ∧ π.app _ z.1 ∈ Q := fun z ↦
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 z.2
  let σQ : (∂Δ[n] : SSet.{u}) ⟶ (InfinityCat.fullSubcomplex S Q : SSet.{u}) :=
    Subcomplex.lift (σ ≫ R.ι ≫ π) (InfinityCat.range_le_fullSubcomplex _ fun y ↦ (hR _).2)
  have sQ : CommSq σQ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((InfinityCat.fullSubcomplex S Q).ι ≫ ρ) τ := ⟨by
    rw [Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, sq.w]⟩
  let σP : (∂Δ[n] : SSet.{u}) ⟶ (InfinityCat.fullSubcomplex Z P : SSet.{u}) :=
    Subcomplex.lift (σ ≫ R.ι) (InfinityCat.range_le_fullSubcomplex _ fun y ↦ (hR _).1)
  have sP : CommSq σP (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((InfinityCat.fullSubcomplex Z P).ι ≫ π)
      (sQ.lift ≫ (InfinityCat.fullSubcomplex S Q).ι) := ⟨by
    rw [sQ.fac_left_assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc]⟩
  have hl : Subcomplex.range (sP.lift ≫ (InfinityCat.fullSubcomplex Z P).ι) ≤ R :=
    InfinityCat.range_le_fullSubcomplex _ fun y ↦
      ⟨(InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (sP.lift.app _ y).2, by
        have e := congrArg (fun φ : Δ[n] ⟶ S ↦ φ.app _ y) sP.fac_right
        exact (show π.app _ (sP.lift.app _ y).1 = (sQ.lift.app _ y).1 from e) ▸
          (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (sQ.lift.app _ y).2⟩
  refine ⟨⟨⟨Subcomplex.lift _ hl, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono R.ι, Category.assoc, Subcomplex.lift_ι, sP.fac_left_assoc, Subcomplex.lift_ι]
  · rw [Subcomplex.lift_ι_assoc, Category.assoc, ← Category.assoc (InfinityCat.fullSubcomplex Z P).ι,
      ← Category.assoc, sP.fac_right, Category.assoc, sQ.fac_right]

/-- The square `k` of the band, at the end `1` of its cylinder. -/
def bandSquare (k : ℕ) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve Band.{u} ⊗ Δ[1] :=
  (staircaseSquare k ≫ staircaseToBand) ≫ ι₁

/-- The diagrams on the cylinder of the band that are terminal at the end `0` and, at the end
`1`, pullback squares with terminal corners off the diagonal. -/
def spectrumDiagrams (Y : SSet.{u}) : ((ihom (nerve Band.{u} ⊗ Δ[1])).obj Y).Subcomplex :=
  InfinityCat.fullSubcomplex _ {G |
    (∀ p : (nerve Band.{u}) _⦋0⦌,
      IsHomTerminal Y ((homOfVertex G).app _ (p, stdSimplex.obj₀Equiv.symm 0))) ∧
    ∀ k, IsHomTerminal Y ((bandSquare k ≫ homOfVertex G).app _ (unitSquareVertex 0 1)) ∧
      IsHomTerminal Y ((bandSquare k ≫ homOfVertex G).app _ (unitSquareVertex 1 0)) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map (bandSquare k ≫ homOfVertex G))
        ((unitSquareTriangle 1 0).map (bandSquare k ≫ homOfVertex G))}

/-- The map of a vertex of a simplicial set of diagrams. -/
theorem homVertexEquiv_symm_eq_homOfVertex {A : SSet.{u}} (G : ((ihom A).obj Y) _⦋0⦌) :
    (InfinityCat.homVertexEquiv A Y).symm G = homOfVertex G := by
  rw [Equiv.symm_apply_eq]
  refine (diagramVertex_homOfVertex_eq G).symm.trans ?_
  apply Functor.functorHom_ext
  intro _ _
  rfl

/-- If every terminal vertex of the quasicategory `Y` is a zero vertex, one exists, and loop
squares are determined by their first corner, then spectrum diagrams are determined by their
value at `((0, 0), 1)`. -/
theorem hasLiftingProperty_spectrumDiagrams [Quasicategory Y]
    (hzero : ∀ y, IsHomTerminal Y y → IsZeroVertex Y y) (hex : ∃ y, IsHomTerminal Y y)
    (hloop : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((loopDiagrams Y).ι ≫ evalAt Y (unitSquareVertex 0 0))) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((spectrumDiagrams Y).ι ≫ evalAt Y
        ((ι₁ : nerve Band.{u} ⟶ nerve Band.{u} ⊗ Δ[1]).app _
          (staircaseToBand.app _ (staircaseVertex 0)))) := by
  have hinit : ∀ y, IsHomTerminal Y y → InfinityCat.IsStronglyInitial y :=
    fun y h ↦ InfinityCat.isStronglyInitial_of_isHomInitial (hzero y h).1
  obtain ⟨y₀, hy₀⟩ := hex
  have hend : HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((InfinityCat.fullSubcomplex ((ihom (nerve Band.{u} ⊗ Δ[1])).obj Y) {G | ∀ p,
          IsHomTerminal Y ((homOfVertex G).app _ (p, stdSimplex.obj₀Equiv.symm 0))}).ι ≫
        (MonoidalClosed.pre (ι₁ : nerve Band.{u} ⟶ nerve Band.{u} ⊗ Δ[1])).app Y) := by
    refine InfinityCat.hasLiftingProperty_fullSubcomplex_of_isInitialOver (fun G hG ↦ ?_)
      (fun c ↦ ?_) n
    · have h := InfinityCat.isInitialExtension_ι₁_of_isStronglyInitial
        (z := (InfinityCat.homVertexEquiv _ _).symm G) fun p ↦ by
          rw [homVertexEquiv_symm_eq_homOfVertex]
          exact hinit _ (hG p)
      rwa [InfinityCat.IsInitialExtension, Equiv.apply_symm_apply] at h
    · obtain ⟨H, hH, hH₀⟩ := InfinityCat.exists_extension_ι₁_of_isStronglyInitial
        (hinit y₀ hy₀) (homOfVertex c)
      exact ⟨diagramVertex H, fun p ↦ by rw [homOfVertex_diagramVertex_eq, hH₀]; exact hy₀,
        (pre_app_diagramVertex _ H).trans (by rw [hH, diagramVertex_homOfVertex_eq])⟩
  have hband : HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((InfinityCat.fullSubcomplex ((ihom (nerve Band.{u})).obj Y) Set.univ).ι ≫
        (MonoidalClosed.pre staircaseToBand.{u}).app Y) := by
    have := hasLiftingProperty_pre_staircaseToBand (X := Y) n
    have : IsIso (InfinityCat.fullSubcomplex ((ihom (nerve Band.{u})).obj Y) Set.univ).ι := by
      have e : InfinityCat.fullSubcomplex ((ihom (nerve Band.{u})).obj Y) Set.univ = ⊤ :=
        top_le_iff.1 fun _ _ _ _ ↦ trivial
      rw [e]
      infer_instance
    infer_instance
  have h := hasLiftingProperty_fullSubcomplex_comp hend (hasLiftingProperty_fullSubcomplex_comp
    hband (spectra.objects.hasLiftingProperty_evalAt_zero hloop n))
  rw [← pre_comp_evalAt (ι₁ : nerve Band.{u} ⟶ nerve Band.{u} ⊗ Δ[1]),
    ← pre_comp_evalAt staircaseToBand]
  convert h using 4
  all_goals
    refine congrArg (InfinityCat.fullSubcomplex _) (Set.ext fun G ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
    rw [loopDiagrams, vertex_mem_fullSubcomplex_iff_pred]
    have e : homOfVertex (((MonoidalClosed.pre (staircaseSquare k)).app Y).app _
        (((MonoidalClosed.pre staircaseToBand.{u}).app Y).app _
          (((MonoidalClosed.pre (ι₁ : nerve Band.{u} ⟶ _)).app Y).app _ G))) =
        bandSquare k ≫ homOfVertex G := by
      rw [homOfVertex_pre_app_vertex, homOfVertex_pre_app_vertex, homOfVertex_pre_app_vertex,
        bandSquare, Category.assoc, Category.assoc]
    show _ ↔ (IsExactTriangle Y _ ∧ IsZeroVertex Y _)
    rw [IsExactTriangle, squareCorner, squareCorner, e]
    exact ⟨fun h ↦ ⟨⟨hzero _ h.1, h.2.2⟩, hzero _ h.2.1⟩, fun h ↦ ⟨h.1.1.2, h.2.2, h.1.2⟩⟩

end InfinityFoundations
