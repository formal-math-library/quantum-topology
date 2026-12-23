/-
Teichmüller space has smooth global coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Coordinates
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Existence
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.MarkingFamily
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.SmoothLift

/-!
# Smooth coordinates of Teichmüller space

The discrete faithful representations of the group of a closed surface of genus at least two in
`PGL(2, ℝ)` have smooth global coordinates.  Lifted to `SL(2, ℝ)` they are smooth global coordinates
of Teichmüller space.

## Main statements

* `FurtherTheory.Faithful.exists_teichmullerCoordinates`
-/

open FlatConnection FockGoncharov GarsideBaxter.HigherTeichmuller LowDimensionalTopology.TwistedHodge
open FurtherTheory.Faithful.Marking QuantumRep.SUn
open scoped ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g : ℕ}

/-- The class of a matrix of determinant one is a smooth function of its entries. -/
theorem smoothClassOn_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E}
    {z : E} (hz : z ∈ R) {m : E → Matrix (Fin 2) (Fin 2) ℝ}
    (hm : ∀ i j, ContDiffAt ℝ ∞ (fun y => m y i j) z) {f : E → RealPGL 2}
    (hf : ∀ y ∈ R, ∃ a : SL(2, ℝ), a.1 = m y ∧ f y = pslToPGL (a : PSL(2, ℝ))) :
    SmoothClassOn R {z} f := by
  classical
  have hdet : ∀ᶠ y in 𝓝 z, (m y).det ≠ 0 := by
    refine ContinuousAt.eventually_ne ?_ ?_
    · simp only [Matrix.det_fin_two]
      exact ((hm 0 0).continuousAt.mul (hm 1 1).continuousAt).sub
        ((hm 0 1).continuousAt.mul (hm 1 0).continuousAt)
    · obtain ⟨a, ha, -⟩ := hf z hz
      simp [← ha]
  refine ⟨fun y => if h : (m y).det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero _ h else 1, ?_⟩
  rintro _ rfl
  refine ⟨fun i j => (hm i j).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hdet] with y hy
    simp only [dif_pos hy]
    rfl
  · filter_upwards [self_mem_nhdsWithin, hdet.filter_mono nhdsWithin_le_nhds] with y hyR hy
    obtain ⟨a, ha, hfa⟩ := hf y hyR
    rw [hfa, dif_pos hy]
    exact congrArg Matrix.ProjGenLinGroup.mk (Units.ext ha.symm)

/-- **Teichmüller space has smooth global coordinates.** -/
theorem exists_teichmullerCoordinates (hg : 2 ≤ g) :
    ∃ N, Nonempty (TeichmullerCoordinates g N) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨e⟩ := nonempty_cellGroup_mulEquiv_relatorGroup r
  obtain ⟨M⟩ := nonempty_polygonModel r
  obtain ⟨ι₀, hι₀⟩ := exists_isTeichmullerPoint hg
  obtain ⟨N, Φ, Θ, hΦ, hΦs, hconj, hinv, hleft, hsm⟩ := exists_smoothCellCoord r
  -- the representation of the surface group underneath a marking
  have hrep : ∀ h : SurfaceGroupExtension (r + 2) →* SL(2, ℝ),
      ∃ ι, IsTeichmullerPoint (inflate ι) ∧ (IsTeichmullerPoint h → inflate ι = h) := fun h => by
    by_cases hh : IsTeichmullerPoint h
    · obtain ⟨ι, rfl⟩ := exists_inflate_eq hh.1
      exact ⟨ι, hh, fun _ => rfl⟩
    · exact ⟨ι₀, hι₀, fun h => absurd h hh⟩
  choose ι hι hιh using hrep
  have hιι : ∀ κ, IsTeichmullerPoint (inflate κ) → ι (inflate κ) = κ := fun κ hκ =>
    PresentedGroup.ext fun x => by
      rw [← markedGenerator_inflate, hιh _ hκ, markedGenerator_inflate]
  -- the representation in `PGL(2, ℝ)` of the group of the cell
  let P (κ : RelatorGroup (r + 2) →* SL(2, ℝ)) : CellGroup r →* RealPGL 2 :=
    pslToPGL.comp ((projectivise κ).comp e.toMonoidHom)
  have hPe : ∀ κ γ, pslToPGL (projectivise κ γ) = P κ (e.symm γ) := fun κ γ => by simp [P]
  have hP : ∀ κ, IsTeichmullerPoint (inflate κ) → IsDiscreteFaithful (P κ) := fun κ hκ =>
    (isPositiveRep_iff_isDiscreteFaithful M).1 (isPositiveRep_pslToPGL_comp M
      (isDiscreteFaithful_comp_mulEquiv (isTeichmullerPoint_inflate_iff.1 hκ).1 e))
  -- the smooth family of the cell, in `PSL(2, ℝ)` and then in `SL(2, ℝ)`
  obtain ⟨c, hc⟩ := hconj (P ι₀) (hP ι₀ hι₀)
  have hΨ : ∀ w, ∃ τ : CellGroup r →* PSL(2, ℝ), IsDiscreteFaithful τ ∧
      ∀ γ, pslToPGL (τ γ) = c * Φ w γ * c⁻¹ := fun w => by
    obtain ⟨C, rfl⟩ := QuotientGroup.mk_surjective c
    have h1 : IsPositiveRep M.hol ((MulAut.conj (C : RealPGL 2)).toMonoidHom.comp (Φ w)) :=
      IsPositiveRep.conj ((isPositiveRep_iff_isDiscreteFaithful M).2 (hΦ w)) C fun _ => rfl
    obtain ⟨τ, h2, h3⟩ := exists_pslToPGL_comp_eq_cellGroup
      ((isPositiveRep_iff_isDiscreteFaithful M).1 h1)
    exact ⟨τ, h3, fun γ => DFunLike.congr_fun h2 γ⟩
  choose τ hτ hτc using hΨ
  have hA : ∀ x : Fin (r + 2) × Fin 2, ∃ A : EuclideanSpace ℝ (Fin N) → SL(2, ℝ),
      (∀ i j, ContDiff ℝ ∞ fun y => (A y).1 i j) ∧
        ∀ y, (A y : PSL(2, ℝ)) = τ y (e.symm (PresentedGroup.of x)) := fun x => by
    refine SmoothClassOn.exists_specialLinear ?_
    simp only [hτc]
    exact ((SmoothClassOn.const _ _ c).mul (hΦs (e.symm (PresentedGroup.of x)))).mul
      (SmoothClassOn.const _ _ c).inv
  choose A hAs hAτ using hA
  have hAc : ∀ x, Continuous (A x) := fun x =>
    Continuous.subtype_mk (continuous_matrix fun i j => (hAs x i j).continuous) _
  have hτ₀ : projectivise ι₀ = (τ (Θ (P ι₀))).comp e.symm.toMonoidHom :=
    MonoidHom.ext fun γ => pslToPGL_continuous_injective.2 <| by
      simpa [P] using (hc (e.symm γ)).trans (hτc _ _).symm
  obtain ⟨f, hf⟩ := exists_relatorHom_of_connected hAc
    (τ := fun y => (τ y).comp e.symm.toMonoidHom) (fun y x => (hAτ x y).symm) hτ₀
  have hfτ : ∀ y, projectivise (f y) = (τ y).comp e.symm.toMonoidHom := fun y =>
    PresentedGroup.ext fun x => (congrArg QuotientGroup.mk (hf y x)).trans (hAτ x y)
  have hfT : ∀ y, IsTeichmullerPoint (inflate (f y)) := fun y => by
    refine isTeichmullerPoint_of_connected hg (fun x => by simpa only [hf] using hAc x)
      (fun y => hfτ y ▸ isDiscreteFaithful_comp_mulEquiv (hτ y) e.symm) (y₀ := Θ (P ι₀))
      (isTeichmullerPoint_of_projective_conj hι₀ 1 fun x => ?_) y
    rw [one_mul, inv_one, mul_one]
    exact DFunLike.congr_fun ((hfτ _).trans hτ₀.symm) _
  have hPf : ∀ y γ, P (f y) γ = c * Φ y γ * c⁻¹ := fun y γ => by
    simpa [P, hfτ] using hτc y γ
  refine ⟨N, ⟨{
    coord := fun h => Θ (P (ι h))
    lift := fun y => inflate (f y)
    isTeichmullerPoint_lift := hfT
    contDiff_lift := fun x i j => by simpa only [markedGenerator_inflate, hf] using hAs x i j
    same_lift_coord := fun h hh => ?_
    coord_congr := fun h h' hhh => ?_
    coord_lift := fun y => ?_
    exists_coord_eq := fun h hh => ?_ }⟩⟩
  · obtain ⟨a, ha⟩ := hconj (P (ι h)) (hP _ (hι h))
    have := (sameMarkedStructure_inflate_iff (hfT (Θ (P (ι h)))) (hι h)).2 ⟨a * c⁻¹, fun γ => by
      rw [hPe, hPe, ha, hPf]
      group⟩
    rwa [hιh h hh] at this
  · obtain ⟨a, ha⟩ := (sameMarkedStructure_inflate_iff (hι h) (hι h')).1
      ((hιh h hhh.1).symm ▸ (hιh h' hhh.2.1).symm ▸ hhh)
    exact (hinv _ _ (hP _ (hι h)) (hP _ (hι h')) ⟨a, fun γ => ha (e γ)⟩).symm
  · rw [hιι _ (hfT y)]
    exact (hinv _ _ (hΦ y) (hP _ (hfT y)) ⟨c, hPf y⟩).trans (hleft y)
  · set R : Set (Fin (r + 2) × Fin 2 → Fin 2 → Fin 2 → ℝ) :=
      {a | ∃ h', IsTeichmullerPoint h' ∧ generatorEntries h' = a}
    have hk : ∀ a, ∃ κ : RelatorGroup (r + 2) →* SL(2, ℝ), IsTeichmullerPoint (inflate κ) ∧
        (a ∈ R → generatorEntries (inflate κ) = a) := fun a => by
      by_cases ha : a ∈ R
      · obtain ⟨h', h1, rfl⟩ := ha
        exact ⟨ι h', hι h', fun _ => by rw [hιh h' h1]⟩
      · exact ⟨ι₀, hι₀, fun h1 => absurd h1 ha⟩
    choose k hkT hka using hk
    have hzR : generatorEntries h ∈ R := ⟨h, hh, rfl⟩
    obtain ⟨T, hT, hTe⟩ := hsm (R := R) (z := generatorEntries h) (fun a => P (k a))
      (fun a => hP _ (hkT a)) hzR fun γ => by
        refine (SmoothClassOn.of_closure (R := R) (K := {generatorEntries h})
          (PresentedGroup.closure_range_of {FreeGroup.mk (surfaceWord (r + 2))})
          (f := fun a => pslToPGL.comp (projectivise (k a))) ?_ (e γ)).congr fun a _ => rfl
        rintro _ ⟨x, rfl⟩
        refine smoothClassOn_of_entries hzR (m := fun a => Matrix.of (a x)) (fun i j => ?_)
          fun a ha => ⟨k a (PresentedGroup.of x), ?_, rfl⟩
        · exact (contDiff_apply_apply ℝ ℝ i j).contDiffAt.comp _ (contDiff_apply ℝ _ x).contDiffAt
        · rw [← markedGenerator_inflate]
          exact congrFun (hka a ha) x
    refine ⟨T, hT, ?_⟩
    filter_upwards [eventually_nhdsWithin_iff.1 hTe] with a ha h' hh' e'
    have haR : a ∈ R := ⟨h', hh', e'⟩
    rw [← ha haR]
    refine congrArg (fun κ => Θ (P κ)) (PresentedGroup.ext fun x => Subtype.ext ?_)
    rw [← markedGenerator_inflate, ← markedGenerator_inflate, hιh h' hh']
    exact congrFun (e'.trans (hka a haR).symm) x

end FurtherTheory.Faithful
