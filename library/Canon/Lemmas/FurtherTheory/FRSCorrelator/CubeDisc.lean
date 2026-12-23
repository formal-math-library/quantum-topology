/-
Any two open cubes of a connected 3-manifold agree near a compact part up to a diffeomorphism.
-/
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereDrawing
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The disc theorem for cubes

The disc theorem compares balls defined on all of Euclidean space.  Space is squeezed into the open
cube, so that the image of the open cube covers a given compact part; then the theorem compares open
cubes of a connected manifold, near that part.

## Main definitions

* `FurtherTheory.FRSCorrelator.squash`: the squeezing.

## Main results

* `FurtherTheory.FRSCorrelator.exists_diffeomorph_eventuallyEq`: the disc theorem for cubes.
-/

open RibbonGraphB Set Function Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherTheory.FRSCorrelator

/-- Space squeezed into the open cube, the open cube filling it up to `1 / n`. -/
def squash (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.sigmoid (n * (p.1 - 1 / 2)), Real.sigmoid (n * (p.2.1 - 1 / 2)),
    Real.sigmoid (n * (p.2.2 - 1 / 2)))

/-- The squeezing is smooth. -/
theorem contDiff_squash (n : ℕ) : ContDiff ℝ ∞ (squash n) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => Real.sigmoid (n * (t - 1 / 2)) :=
    (contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact (h.comp contDiff_fst).prodMk ((h.comp contDiff_snd.fst).prodMk (h.comp contDiff_snd.snd))

/-- The squeezing is injective. -/
theorem squash_injective {n : ℕ} (hn : n ≠ 0) : Function.Injective (squash n) := fun p q h => by
  have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [squash, Prod.mk.injEq, Real.sigmoid_inj, mul_right_inj' h0, sub_left_inj] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

/-- The squeezing has its values in the open cube. -/
theorem squash_mem_openCube (n : ℕ) (p : ℝ × ℝ × ℝ) : squash n p ∈ openCube :=
  ⟨⟨⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩,
    Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- The squeezing preserves orientation. -/
theorem preserves_squash {n : ℕ} (hn : n ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (squash n) := fun p => by
  have h0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  refine preservesAt_space_of_det3_pos ?_
  have hd : ∀ t : ℝ, ∃ c > 0, HasDerivAt (fun t : ℝ => Real.sigmoid (n * (t - 1 / 2))) c t :=
    fun t => ⟨_, mul_pos (mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _))) h0,
      (Real.hasDerivAt_sigmoid _).comp t (by
        simpa using ((hasDerivAt_id t).sub_const _).const_mul _)⟩
  obtain ⟨a, ha, h1⟩ := hd p.1
  obtain ⟨b, hb, h2⟩ := hd p.2.1
  obtain ⟨c, hc, h3⟩ := hd p.2.2
  have e : fderiv ℝ (squash n) p = _ := ((h1.hasFDerivAt.comp p hasFDerivAt_fst).prodMk
    ((h2.hasFDerivAt.comp (f := fun p : ℝ × ℝ × ℝ => p.2.1) p hasFDerivAt_snd.fst).prodMk
      (h3.hasFDerivAt.comp (f := fun p : ℝ × ℝ × ℝ => p.2.2) p hasFDerivAt_snd.snd))).fderiv
  rw [e]
  simp only [det3]
  simp
  positivity

/-- A compact part of the open cube is inside the image of the open cube. -/
theorem exists_subset_image_squash {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (h : K ⊆ openCube) :
    ∃ n ≠ 0, ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ squash n '' openCube := by
  let J : ℕ → Set ℝ := fun n =>
    Ioo (Real.sigmoid (-((n + 1 : ℕ) / 2 : ℝ))) (Real.sigmoid ((n + 1 : ℕ) / 2 : ℝ))
  have hJ : Monotone J := fun m n hmn => by
    have h : ((m + 1 : ℕ) / 2 : ℝ) ≤ (n + 1 : ℕ) / 2 := by gcongr
    exact Ioo_subset_Ioo (Real.sigmoid_le (neg_le_neg h)) (Real.sigmoid_le h)
  have hJ₁ : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, x ∈ J n := fun x hx => by
    have h : Tendsto (fun n : ℕ => ((n + 1 : ℕ) / 2 : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_div_const two_pos
    filter_upwards [(Real.tendsto_sigmoid_atTop.comp h).eventually_const_lt hx.2,
      ((Real.tendsto_sigmoid_atBot.comp tendsto_neg_atTop_atBot).comp h).eventually_lt_const hx.1]
      with n h1 h2 using ⟨h2, h1⟩
  have hJ₂ : ∀ n, ∀ x ∈ J n, ∃ t ∈ Ioo (0 : ℝ) 1,
      Real.sigmoid ((n + 1 : ℕ) * (t - 1 / 2)) = x := by
    rintro n x ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ : x ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨(Real.sigmoid_pos _).trans h1, h2.trans (Real.sigmoid_lt_one _)⟩
    rw [Real.sigmoid_lt_iff] at h1 h2
    have h0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    refine ⟨t / (n + 1 : ℕ) + 1 / 2, ⟨?_, ?_⟩, by congr 1; field_simp; ring⟩
    · have : -(1 / 2) < t / (n + 1 : ℕ) := by rw [lt_div_iff₀ h0]; linarith
      linarith
    · have : t / (n + 1 : ℕ) < 1 / 2 := by rw [div_lt_iff₀ h0]; linarith
      linarith
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => J n ×ˢ J n ×ˢ J n)
    (fun n => isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)) (fun q hq => by
      obtain ⟨n, h1, h2, h3⟩ := ((hJ₁ _ (h hq).1.1).and
        ((hJ₁ _ (h hq).1.2).and (hJ₁ _ (h hq).2))).exists
      exact mem_iUnion.2 ⟨n, h1, h2, h3⟩)
    (Monotone.directed_le fun m n h => prod_mono (hJ h) (prod_mono (hJ h) (hJ h)))
  refine ⟨n + 1, n.succ_ne_zero, _, isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo), hn, ?_⟩
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
  obtain ⟨a, ha, rfl⟩ := hJ₂ n x hx
  obtain ⟨b, hb, rfl⟩ := hJ₂ n y hy
  obtain ⟨c, hc, rfl⟩ := hJ₂ n z hz
  exact ⟨(a, b, c), ⟨⟨ha, hb⟩, hc⟩, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [ConnectedSpace M]

/-- **The disc theorem for cubes.**  Two positively oriented open cubes of a connected manifold
correspond near any compact part under a diffeomorphism. -/
theorem exists_diffeomorph_eventuallyEq (o : Manifold.Orientation I M) {f f' : ℝ × ℝ × ℝ → M}
    (hf : ∀ p ∈ openCube, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o f p)
    (hinj : InjOn f openCube)
    (hf' : ∀ p ∈ openCube, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f' p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o f' p)
    (hinj' : InjOn f' openCube) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (h : K ⊆ openCube) :
    ∃ ψ : M ≃ₘ^∞⟮I, I⟯ M, o.Preserves o ψ ∧ ∀ p ∈ K, ψ ∘ f =ᶠ[𝓝 p] f' := by
  obtain ⟨n, hn, V, hV, hKV, hVn⟩ := exists_subset_image_squash hK h
  have key : ∀ f : ℝ × ℝ × ℝ → M, (∀ p ∈ openCube, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o f p) →
      InjOn f openCube → IsLocalDiffeomorph (𝓡 3) I ∞ (f ∘ squash n ∘ cubeBall) ∧
        Injective (f ∘ squash n ∘ cubeBall) ∧
        (Manifold.Orientation.euclidean 3).Preserves o (f ∘ squash n ∘ cubeBall) := by
    intro f hf hinj
    have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (squash n ∘ cubeBall) :=
      ((contDiff_squash n).comp contDiff_cubeBall).contMDiff
    have hso : (Manifold.Orientation.euclidean 3).Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (squash n ∘ cubeBall) :=
      fun v => (preserves_squash hn _).comp (preserves_cubeBall v)
        ((contDiff_squash n).contMDiff.mdifferentiableAt (by simp))
        (contDiff_cubeBall.contMDiff.mdifferentiableAt (by simp))
    have h1 : ContMDiff (𝓡 3) I ∞ (f ∘ squash n ∘ cubeBall) := fun v =>
      (hf _ (squash_mem_openCube n _)).1.comp v (hs v)
    have h2 : (Manifold.Orientation.euclidean 3).Preserves o (f ∘ squash n ∘ cubeBall) := fun v =>
      (hf _ (squash_mem_openCube n (cubeBall v))).2.comp (f := squash n ∘ cubeBall) (hso v)
        ((hf _ (squash_mem_openCube n (cubeBall v))).1.mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp))
    exact ⟨isLocalDiffeomorph_of_preserves h1 h2, fun v w e => cubeBall_injective (squash_injective
      hn (hinj (squash_mem_openCube n _) (squash_mem_openCube n _) e)), h2⟩
  obtain ⟨h1, h2, h3⟩ := key f hf hinj
  obtain ⟨h1', h2', h3'⟩ := key f' hf' hinj'
  obtain ⟨g, hg, -, he⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected o isOpen_univ
    isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint) h1 h2 h3
    (fun _ => mem_univ _) h1' h2' h3' fun _ => mem_univ _
  refine ⟨g, hg o, fun p hp => ?_⟩
  filter_upwards [hV.mem_nhds (hKV hp)] with q hq
  obtain ⟨x, hx, rfl⟩ := hVn hq
  obtain ⟨v, hv, rfl⟩ := mem_closedBall_of_mem_openCube hx
  exact he v hv

end FurtherTheory.FRSCorrelator

end
