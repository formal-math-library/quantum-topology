/-
Holomorphic discs in a submanifold as discs of the ambient manifold.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.HolomorphicStrips

/-!
# Holomorphic discs in a submanifold

Let `j : Z → X` be a smooth embedding whose differential carries the path `J'` of almost complex
structures of `Z` to the path `J` of `X`.  A disc in `Z` is `J'`-holomorphic exactly when it is
`J`-holomorphic in `X`.  So if all `J`-holomorphic discs between two points of `Z` lie in `Z`, and
the discs of index one are the same in `Z` and in `X`, the rigid strips are equally many.

## Main results

* `SeidelSmith.isHolomorphicDisk_comp_iff`: discs of `Z` in `X`.
* `SeidelSmith.ncard_rigidStrips_comp`: rigid strips of `Z` and of `X`.
-/

open Set Metric HeegaardFloer EmbeddedKahler Manifold Filter
open scoped ContDiff

namespace SeidelSmith

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {j : C(Z, X)}

/-- The differential of `j` carries the structures of the path `J'` to those of `J`. -/
def IntertwinesPaths (j : Z → X) (J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : Z) (v : TangentSpace 𝓘(ℝ, Fin m → ℂ) p),
    mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j p (J' s p v) =
      J s (j p) (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j p v)

/-- A disc in the submanifold is holomorphic in it exactly when it is holomorphic in the ambient
manifold. -/
theorem isHolomorphicDisk_comp_iff
    (hj : IsSmoothEmbedding 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j) (h : IntertwinesPaths j J' J)
    {u : C(closedBall (0 : ℂ) 1, Z)} :
    IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J (j.comp u) ↔ IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) J' u := by
  have hext : diskExtension (j.comp u) = j ∘ diskExtension u :=
    funext fun z => by unfold diskExtension; rw [Function.comp_apply]; split_ifs <;> rfl
  have huc : ∀ z ∈ ball (0 : ℂ) 1, ContinuousAt (diskExtension u) z := fun z hz =>
    (continuousOn_diskExtension u).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (j ∘ diskExtension u) (ball 0 1) ↔
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ (diskExtension u) (ball 0 1) := by
    refine ⟨fun hu z hz => ContMDiffAt.contMDiffWithinAt ?_,
      fun hu => hj.contMDiff.comp_contMDiffOn hu⟩
    exact (ContMDiffAt.iff_comp_isImmersionAt (hj.isImmersion.isImmersionAt _)).2
      ⟨huc z hz, hu.contMDiffAt (isOpen_ball.mem_nhds hz)⟩
  unfold IsHolomorphicDisk
  rw [hext, hsm]
  refine and_congr_right fun hu => forall₂_congr fun z hz => ?_
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) (diskExtension u) z :=
    (hu.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hjd : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j (diskExtension u z) :=
    (hj.contMDiff _).mdifferentiableAt (by simp)
  have hinj : Function.Injective
      (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j (diskExtension u z)) :=
    (hj.isImmersion.isImmersionAt _).injective_mfderiv (by simp)
  rw [mfderiv_comp z hjd hd]
  change mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j (diskExtension u z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) (diskExtension u) z Complex.I) =
    J (stripCoordinate z) (j (diskExtension u z))
      (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j (diskExtension u z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) (diskExtension u) z (1 : ℂ))) ↔ _
  rw [← h _ (MultiplicityPositive.stripCoordinate_mem_Icc hz)]
  exact hinj.eq_iff

/-- A Whitney disc of the submanifold is one of the ambient manifold. -/
theorem isWhitneyDisk_comp_iff (hj : Function.Injective j) {Tα Tβ : Set X} {x y : Z}
    {u : C(closedBall (0 : ℂ) 1, Z)} :
    IsWhitneyDisk Tα Tβ (j x) (j y) (j.comp u) ↔
      IsWhitneyDisk (j ⁻¹' Tα) (j ⁻¹' Tβ) x y u := by
  simp only [IsWhitneyDisk, ContinuousMap.comp_apply, hj.eq_iff, mem_preimage]

/-- A disc with values in the submanifold is a disc of it. -/
theorem exists_comp_eq (hj : Topology.IsEmbedding j) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : ∀ z, u z ∈ range j) : ∃ v : C(closedBall (0 : ℂ) 1, Z), j.comp v = u := by
  choose v hv using hu
  have hc : j ∘ v = u := funext hv
  exact ⟨⟨v, hj.continuous_iff.2 (hc ▸ u.continuous)⟩, ContinuousMap.ext hv⟩

/-- **Rigid strips of a submanifold.**  If all holomorphic discs of `X` between two points of `Z`
lie in `Z`, and are cut out with index one in `Z` and in `X` alike, the rigid strips of `Z` and `X`
are equally many. -/
theorem ncard_rigidStrips_comp
    (hj : IsSmoothEmbedding 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j) (h : IntertwinesPaths j J' J)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J')
    {Tα Tβ : Set X} {x y : Z}
    (hS : ∀ u, IsWhitneyDisk Tα Tβ (j x) (j y) u → IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
      ∀ z, u z ∈ range j)
    (hcut : ∀ (v : C(closedBall (0 : ℂ) 1, Z)) (hv : IsWhitneyDisk (j ⁻¹' Tα) (j ⁻¹' Tβ) x y v)
      (hv' : IsWhitneyDisk Tα Tβ (j x) (j y) (j.comp v)), IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) J' v →
      (IsCutOutWithIndex J (Quot.mk _ ⟨j.comp v, hv'⟩ : WhitneyClass Tα Tβ (j x) (j y))
          (j.comp v) 1 ↔
        IsCutOutWithIndex J' (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (j ⁻¹' Tα) (j ⁻¹' Tβ) x y) v 1)) :
    (rigidStrips J Tα Tβ (j x) (j y)).ncard =
      (rigidStrips J' (j ⁻¹' Tα) (j ⁻¹' Tβ) x y).ncard := by
  have hinj : Function.Injective fun v : C(closedBall (0 : ℂ) 1, Z) => j.comp v := fun v w hvw =>
    ContinuousMap.ext fun z => hj.isEmbedding.injective (DFunLike.congr_fun hvw z)
  have himage : ∀ v : C(closedBall (0 : ℂ) 1, Z), (fun w => j.comp w) '' {w | IsTranslate v w} =
      {w | IsTranslate (j.comp v) w} := by
    intro v
    ext w
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (ModuliTransport.isTranslate_comp_iff hj.isEmbedding.injective).2 hw
    · intro hw
      obtain ⟨c, hc, rfl⟩ := IsTranslate.exists_eq_comp_diskTranslation hw
      exact ⟨v.comp _, isTranslate_comp_diskTranslation v hc, rfl⟩
  have key : rigidStrips J Tα Tβ (j x) (j y) =
      (fun O => (fun v => j.comp v) '' O) '' rigidStrips J' (j ⁻¹' Tα) (j ⁻¹' Tβ) x y := by
    ext O
    constructor
    · rintro ⟨φ, hO, u, huO, hu⟩
      obtain ⟨hO', hJ1, hw, hφ, hh⟩ := FloerAnalysis.GLUB.eq_setOf_isTranslate hO huO
      obtain ⟨v, rfl⟩ := exists_comp_eq hj.isEmbedding (hS u hw hh)
      have hv := (isWhitneyDisk_comp_iff hj.isEmbedding.injective).1 hw
      have hvh := (isHolomorphicDisk_comp_iff hj h).1 hh
      refine ⟨{w | IsTranslate v w}, ⟨Quot.mk _ ⟨v, hv⟩, ⟨v, ⟨hJ', hv, rfl, hvh⟩, rfl⟩, v,
        IsTranslate.refl v, (hcut v hv hw hvh).1 (by rwa [hφ])⟩, ?_⟩
      exact (himage v).trans hO'.symm
    · rintro ⟨O, ⟨φ, hO, v, hvO, hv⟩, rfl⟩
      obtain ⟨hO', hJ1, hw, hφ, hh⟩ := FloerAnalysis.GLUB.eq_setOf_isTranslate hO hvO
      have hw' := (isWhitneyDisk_comp_iff hj.isEmbedding.injective).2 hw
      refine ⟨Quot.mk _ ⟨j.comp v, hw'⟩, ⟨j.comp v, ⟨hJ, hw', rfl,
        (isHolomorphicDisk_comp_iff hj h).2 hh⟩, ?_⟩, j.comp v, mem_image_of_mem _ hvO,
        (hcut v hw hw' hh).2 (by rwa [hφ])⟩
      exact (congrArg _ hO').trans (himage v)
  rw [key]
  exact ncard_image_of_injective _ (image_injective.2 hinj)

end SeidelSmith
