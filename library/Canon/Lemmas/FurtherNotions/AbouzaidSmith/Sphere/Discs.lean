/-
The holomorphic discs between two spheres in a quadric, seen as a manifold.
-/
import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Sphere.Bigons
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.AmbientRegion
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.DiscsInSubmanifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Velocity

/-!
# Discs of a Kähler submanifold

Holomorphic discs of a Kähler submanifold are holomorphic maps to the ambient space.

## Main results

* `FurtherNotions.AbouzaidSmith.Sphere.isHolomorphicDisk_iff_differentiableOn`: discs of submanifolds.
* `FurtherNotions.AbouzaidSmith.Sphere.disc_cases`, `FurtherNotions.AbouzaidSmith.Sphere.exists_disc`: the
  discs between the two spheres.
-/

open Set Metric EmbeddedKahler HeegaardFloer FloerAnalysis
open SymplecticKhovanov (Slice fibre symmetricPoints)
open SeidelSmith (IsDiscBetween)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.AbouzaidSmith.Sphere

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}
  {u : C(closedBall (0 : ℂ) 1, M)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The embedding is holomorphic. -/
theorem isHolomorphicForOn_embedding (hι : IsKahlerEmbedding (d := d) ι) :
    SeidelSmith.IsHolomorphicForOn (complexStructurePath (d := d) M) ι univ := fun p _ =>
  ⟨differentialAt ι p, ((hι.1.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt,
    fun _ _ v => hι.2.2 p v⟩

/-- **Holomorphic discs of a Kähler submanifold** are holomorphic maps to the ambient space. -/
theorem isHolomorphicDisk_iff_differentiableOn [CompleteSpace E]
    (hι : IsKahlerEmbedding (d := d) ι) :
    IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) M) u ↔
      DifferentiableOn ℂ (fun z => ι (diskExtension u z)) (ball 0 1) := by
  constructor
  · exact fun hu z hz => ((isHolomorphicForOn_embedding hι).differentiableAt_comp hu hz
      (mem_univ _)).differentiableWithinAt
  · intro h
    have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) := fun z hz => by
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (ι ∘ diskExtension u) z :=
        (((h.contDiffOn isOpen_ball).restrict_scalars ℝ).contDiffAt
          (isOpen_ball.mem_nhds hz)).contMDiffAt
      exact ((ContMDiffAt.iff_comp_isImmersionAt
        (hι.1.isImmersion.isImmersionAt (diskExtension u z))).2
          ⟨hι.1.isEmbedding.continuousAt_iff.2 h1.continuousAt, h1⟩).contMDiffWithinAt
    refine ⟨hs, fun z hz => ?_⟩
    let A : ℂ →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z
    let B : (Fin d → ℂ) →L[ℝ] E := differentialAt ι (diskExtension u z)
    let C : ℂ →L[ℝ] E := B.comp A
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z A :=
      ((hs.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι (diskExtension u z) B :=
      ((hι.1.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (ι ∘ diskExtension u) z C := h2.comp z h1
    obtain ⟨D, hD⟩ := (h z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have h4 : HasFDerivAt (ι ∘ diskExtension u) C z := h3.hasFDerivAt
    have h5 : ∀ w, B (A w) = D w := fun w =>
      congrArg (fun L : ℂ →L[ℝ] E => L w) (h4.unique (hD.restrictScalars ℝ))
    refine SeidelSmith.injective_mfderiv_of_isKahlerEmbedding hι _
      (?_ : B (A Complex.I) = B (Complex.I • A 1))
    refine (h5 Complex.I).trans (Eq.trans ?_ (hι.2.2 _ _).symm)
    refine Eq.trans ?_ (congrArg (Complex.I • ·) (h5 1)).symm
    exact (congrArg D (by simp)).trans (D.map_smul Complex.I 1)

end Embedding

section Quadric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * 1) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * 1) → ℂ) ∞ M] {ι : M → Slice 1}
  (hι : IsKahlerEmbedding (d := 2 * 1) ι)
  (hr : range ι = fibre 1 fun k => (symmetricPoints 1 k : ℂ)) {x y : M}

omit [ChartedSpace (Fin (2 * 1) → ℂ) M] [IsManifold 𝓘(ℝ, Fin (2 * 1) → ℂ) ∞ M] in
/-- The points of these discs on the strip. -/
theorem embedding_stripForm {u : C(closedBall (0 : ℂ) 1, M)} {a : ℝ} {c : Circle}
    (hu : ∀ z, ι (u z) = translate a (sphereDisc c) z) {q : ℝ × ℝ} (hq : q ∈ strip) :
    ι (stripForm u q) = bigonPoint c (movedBigon a q) := by
  have h1 : stripMap (q.1 + q.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
    StripDisc.stripMap_mem_closedBall (by simpa using hq.1)
  rw [← stripForm_translate_sphereDisc a c hq, stripForm, stripForm,
    StripDisc.diskExtension_apply h1, StripDisc.diskExtension_apply h1, hu]

include hι hr

/-- **The discs between the spheres** are constant, or translates of those over the bigon. -/
theorem disc_cases {u : C(closedBall (0 : ℂ) 1, M)} (hu : IsDiscBetween (ι ⁻¹' roundSphere)
    (ι ⁻¹' bentSphere) (complexStructurePath (d := 2 * 1) M) x y u) :
    (x = y ∧ u = ContinuousMap.const _ x) ∨ (ι x = pole (-1) ∧ ι y = pole 1 ∧
      ∃ (a : ℝ) (c : Circle), ∀ z, ι (u z) = translate a (sphereDisc c) z) := by
  let j : C(M, Slice 1) := ⟨ι, hι.1.contMDiff.continuous⟩
  have hj : Function.Injective j := hι.1.isEmbedding.injective
  have hw : IsWhitneyDisk roundSphere bentSphere (ι x) (ι y) (j.comp u) :=
    (SeidelSmith.isWhitneyDisk_comp_iff hj).2 hu.isWhitneyDisk
  have hd : DifferentiableOn ℂ (diskExtension (j.comp u)) (ball 0 1) :=
    ((isHolomorphicDisk_iff_differentiableOn hι).1 hu.isHolomorphicDisk).congr fun z hz => by
      rw [StripDisc.diskExtension_apply (ball_subset_closedBall hz),
        StripDisc.diskExtension_apply (ball_subset_closedBall hz)]
      rfl
  have hf : ∀ z, j.comp u z ∈ fibre 1 fun k => (symmetricPoints 1 k : ℂ) :=
    fun z => hr ▸ mem_range_self (u z)
  have hconst : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ι x = pole σ → ι y = pole σ →
      x = y ∧ u = ContinuousMap.const _ x := fun σ hσ hx hy => by
    refine ⟨hj (hx.trans hy.symm), ContinuousMap.ext fun z => hj ?_⟩
    rw [hx, hy] at hw
    exact (eq_pole_of_ends hd hf hσ hw z).trans hx.symm
  rcases mem_both_iff.1 hu.left_mem with hx | hx <;> rcases mem_both_iff.1 hu.right_mem with hy | hy
  · exact Or.inl (hconst 1 (Or.inl rfl) hx hy)
  · rw [hx, hy] at hw
    exact absurd hw (not_isWhitneyDisk_reversed hd)
  · rw [hx, hy] at hw
    obtain ⟨a, c, h⟩ := exists_eq_translate hd hf hw
    exact Or.inr ⟨hx, hy, a, c, fun z => DFunLike.congr_fun h z⟩
  · exact Or.inl (hconst (-1) (Or.inr rfl) hx hy)

/-- **Every translate of a disc over the bigon** is a disc between the spheres. -/
theorem exists_disc (hx : ι x = pole (-1)) (hy : ι y = pole 1) (a : ℝ) (c : Circle) :
    ∃ u : C(closedBall (0 : ℂ) 1, M), IsDiscBetween (ι ⁻¹' roundSphere) (ι ⁻¹' bentSphere)
      (complexStructurePath (d := 2 * 1) M) x y u ∧ ∀ z, ι (u z) = translate a (sphereDisc c) z := by
  let j : C(M, Slice 1) := ⟨ι, hι.1.contMDiff.continuous⟩
  obtain ⟨u, hu⟩ := SeidelSmith.exists_comp_eq (j := j) hι.1.isEmbedding
    (u := translate a (sphereDisc c)) fun z => (hr ▸ sphereDisc_mem_fibre c _ : _ ∈ range ι)
  have hw : IsWhitneyDisk roundSphere bentSphere (ι x) (ι y) (j.comp u) := by
    rw [hu, hx, hy]
    exact (isWhitneyDisk_sphereDisc c).comp_diskTranslation (abs_shiftParam_lt a)
  refine ⟨u, ⟨mem_both_iff.2 (Or.inr hx), mem_both_iff.2 (Or.inl hy),
    (SeidelSmith.isWhitneyDisk_comp_iff (j := j) hι.1.isEmbedding.injective).1 hw,
    (isHolomorphicDisk_iff_differentiableOn hι).2 ?_⟩, fun z => DFunLike.congr_fun hu z⟩
  refine (differentiableOn_translate (differentiableOn_sphereDisc c) a).congr fun z hz => ?_
  rw [StripDisc.diskExtension_apply (ball_subset_closedBall hz),
    StripDisc.diskExtension_apply (ball_subset_closedBall hz)]
  exact DFunLike.congr_fun hu _

end Quadric

end FurtherNotions.AbouzaidSmith.Sphere
