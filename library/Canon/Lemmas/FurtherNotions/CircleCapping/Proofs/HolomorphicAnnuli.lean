/-
The complex structures with holomorphic annuli at ends of a thick surface.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.Marked
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.ModelAnnuli
import Canon.Lemmas.FurtherNotions.CircleCapping.Structures
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Turn

/-!
# Complex structures with holomorphic annuli

Annuli at ends of a thick surface are holomorphic for some complex structure that is the given one
on the collars. The structures with such annuli are trivially fibrant up to isotopy.

## Main results

* `FurtherNotions.CircleCapping.AreAnnuli.exists_structure`
* `FurtherNotions.CircleCapping.trivialFibrations_capped`
-/

open Set Function Topology Manifold OpenClosedTFT StatementNotions.OpenModuli
open CategoryTheory.CartesianMonoidalCategory (toUnit)
open scoped ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

attribute [local instance] inhabitedExtendedSimplex

open SurfaceFamily

/-- A map of the half plane that is a collar on the half annulus is holomorphic there. -/
theorem mfderiv_planeI_of_isCollar {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}
    {J : ExtendedSimplex n → ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    {c : ExtendedSimplex n → halfAnnulus → S} {E : Set halfAnnulus} (hc : IsCollar J c E)
    {b : ExtendedSimplex n} {f : EuclideanHalfSpace 2 → S} (hf : ∀ w : halfAnnulus, f w = c b w)
    (w : halfAnnulus) (v : Plane) : mfderiv (𝓡∂ 2) (𝓡∂ 2) f w (planeI v) =
      J b (f w) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f w v) := by
  have h1 : c b = f ∘ Subtype.val := funext fun w => (hf w).symm
  have h2 := isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_subtype_val halfAnnulus w)
    (h1 ▸ hc.isEmbeddingFamily.isLocalDiffeomorph_apply b w)
  have h3 := mfderiv_comp w (h2.mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) halfAnnulus w).mdifferentiableAt
      (by simp))
  rw [mfderiv_opens_subtype_val, ← h1] at h3
  have h4 : ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) f w v = mfderiv (𝓡∂ 2) (𝓡∂ 2) (c b) w v :=
    fun v => (DFunLike.congr_fun h3 v).symm
  have h5 := hc.holomorphic b w v
  rw [← hf w] at h5
  exact (h4 _).trans (h5.trans (congrArg (J b (f w)) (h4 v).symm))

variable {L : Type u} {α β : OpenClosedBoundary L} {κ : Type} {Y : SurfaceFamily α β 0}
  {s : κ → Fin α.numOpen ⊕ Fin β.numOpen} {g : κ → EuclideanHalfSpace 2 → Y.carrier}

/-- The ends of a surface are collars on the half annulus. -/
theorem exists_isCollar_ends (i : Fin α.numOpen ⊕ Fin β.numOpen) :
    ∃ (c : ExtendedSimplex 0 → halfAnnulus → Y.carrier) (E : Set halfAnnulus), IsCollar Y.J c E ∧
      ∀ w : halfAnnulus, Y.ends default i w = c default w := by
  rcases i with i | i
  · exact ⟨_, _, Y.isCollar_incoming i, fun w => congrArg (Y.incoming i default)
      (Subtype.ext (coe_toHalfAnnulus w.2))⟩
  · exact ⟨_, _, IsCollar.comp_turnAnnulus (l := false) (Y.isCollar_outgoing i), fun w =>
      congrArg (Y.outgoing i default) (Subtype.ext (coe_toHalfAnnulus (turnAnnulus w).2))⟩

/-- **Annuli at ends are holomorphic** for some complex structure. -/
theorem AreAnnuli.exists_structure (hg : AreAnnuli Y s g) (hY : Y.IsThick) :
    ∃ J : Y.Structures 0, ∀ k, ∀ x ∈ annulus 1, ∀ v : Plane,
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x (planeI v) =
        J.1 default (g k x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x v) := by
  obtain ⟨o, ho⟩ := Y.exists_isComplexOrientation default
  obtain ⟨R, e, hR, he, hYe⟩ := hY.exists_isEnds ho
  obtain ⟨R', ρ, o', e', hR', hρ, he', hYe', hg⟩ := hg
  obtain ⟨t, ht, htR, hg⟩ := hg.exists_of_isEnds (by linarith) he hR he' hR'
    fun i z hz hz' => (hYe i z hz hz').symm.trans (hYe' i z hz hz')
  choose c E hc h1 using fun k => exists_isCollar_ends (Y := Y) (s k)
  obtain ⟨J, hJ, hJo, hJe, hJg⟩ := hg.exists_structure (isEnds_mono he htR) ht hρ
    (J₀ := Y.J default) (default : Y.Structures 0).2.isComplexFamily ho fun k z hz hz' v =>
      mfderiv_planeI_of_isCollar (hc k) (b := default)
        (fun w => (hYe (s k) w w.2.1 w.2.2).symm.trans (h1 k w)) ⟨z, hz, hz'⟩ v
  refine ⟨⟨fun _ => J, hJ, fun _ x v => ?_, fun _ x hx => ?_⟩, hJg⟩
  · have h2 := hJo.exists_eq ho (hJ.comp_self default) (Y.isComplexFamily.comp_self default)
      (o.preservesAt_id x) v
    have h3 : mfderiv (𝓡∂ 2) (𝓡∂ 2) (id : Y.carrier → Y.carrier) x = .id ℝ _ := mfderiv_id
    rwa [h3] at h2
  · rw [collars_eq fun b => Subsingleton.elim default b ▸ hYe] at hx
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
    exact hJe i z hz.1 hz.2

/-- **Complex structures with annuli** at ends that are alone on their boundary circles are
trivially fibrant up to isotopy. -/
theorem trivialFibrations_capped (hY : Y.IsThick) (hs : Injective s)
    (h : ∀ k, Y.next (s k) = s k) :
    SSet.trivialFibrations (toUnit (capped Y s : SSet.{0})) := by
  obtain ⟨g, hg⟩ := exists_isModel hY hs h
  obtain ⟨J, hJ⟩ := hg.areAnnuli.exists_structure hY
  exact hg.trivialFibrations_capped hY J hJ

end FurtherNotions.CircleCapping
