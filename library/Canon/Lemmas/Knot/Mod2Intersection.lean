/-
The mod 2 intersection number of an isotopy with a knot: uniqueness, and a push to general position.
-/
import Canon.Geometry.Manifold.Transversality
import Canon.Knot.Mod2Intersection
import Canon.Lemmas.Skein.TubeCollapse
import Canon.Lemmas.Skein.TwoCores.Isotopy

/-!
# The mod 2 intersection number: uniqueness and general position

The relation `Knot.IsMod2IntersectionNumber I F K n` counts, modulo 2, the hits with the knot `K` of
some map of the annulus that is transversal to `K` and homotopic to the isotopy `F` relative to the
boundary.  For a knot `K` with a tube in a Hausdorff three-manifold the residue `n` does not depend
on the map.  Indeed the complement of the tube is collapsed to the point at infinity of the
projective line (`Skein.IsLatticeCover.exists_collapse`), so that the hits become the zeros of a map
of the annulus to the projective line, and their parity is invariant under homotopy
(`Complex.card_zeros_eq_of_homotopy`).

The number can be counted after a diffeotopy of the manifold that fixes the two ends of the isotopy
and makes it transversal to `K`.

## Main results

* `Knot.IsMod2IntersectionNumber.unique`: the number is unique.
* `Knot.isMod2IntersectionNumber_of_diffeotopy`: the number counted after a diffeotopy.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K : Link I M 1} {a : M → ℝ} {b : M → ℂ}

/-- **The hits of a transversal map.**  The knot `K` is the set of zeros of the function `a`, and
the complex function `b` is a submersion there.  The points of the annulus that a transversal map
`F'` sends into `K`, counted for the angles `0 ≤ x < 2π`, are the zeros of `a ∘ F'` for the angles
from `x₀` to `x₀ + 2π` if `x₀ < 0` is close to `0`, and they are nondegenerate zeros of `b ∘ F'`. -/
theorem hits_eq_zeros {F' : ℝ → ℝ → M} {S : Finset (ℝ × ℝ)} {x₀ : ℝ}
    (haK : ∀ x, a x = 0 ↔ x ∈ range (K 0)) (hb0 : ∀ x, a x = 0 → b x = 0)
    (hb : ∀ x, a x = 0 → MDifferentiableAt I 𝓘(ℝ, ℂ) b x ∧ Surjective (mfderiv I 𝓘(ℝ, ℂ) b x))
    (hper : ∀ x, ∀ t ∈ Icc (1 : ℝ) 2, F' (x + 2 * Real.pi) t = F' x t)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => F' p.1 p.2) (univ ×ˢ Icc 1 2))
    (hend : ∀ x, a (F' x 1) ≠ 0 ∧ a (F' x 2) ≠ 0)
    (htr : ∀ x, ∀ t ∈ Icc (1 : ℝ) 2, ∀ θ, F' x t = K 0 θ → ∀ v : E, ∃ (y : ℝ × ℝ) (c : ℝ),
      (show E from mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => F' p.1 p.2)
        (univ ×ˢ Icc 1 2) (x, t) y) + (show E from mfderiv 𝓘(ℝ, ℝ) I (K 0) θ c) = v)
    (hS : ∀ p : ℝ × ℝ, p ∈ S ↔ p.1 ∈ Ico 0 (2 * Real.pi) ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
      F' p.1 p.2 ∈ range (K 0))
    (hx₀ : x₀ < 0) (hx₀' : -(2 * Real.pi) < x₀) (hxS : ∀ p ∈ S, p.1 < x₀ + 2 * Real.pi) :
    (∀ p : ℝ × ℝ, p ∈ S ↔
      p ∈ Icc x₀ (x₀ + 2 * Real.pi) ×ˢ Icc (1 : ℝ) 2 ∧ a (F' p.1 p.2) = 0) ∧
    (∀ t ∈ Icc (1 : ℝ) 2, a (F' x₀ t) ≠ 0) ∧
    ∀ p ∈ S, ∃ A : ℝ × ℝ →L[ℝ] ℂ,
      HasFDerivAt (fun p : ℝ × ℝ => b (F' p.1 p.2)) A p ∧ Injective A := by
  have hshift : ∀ x < 0, x₀ ≤ x → ∀ t ∈ Icc (1 : ℝ) 2, a (F' x t) ≠ 0 := by
    intro x hx hxx t ht h
    have hmem : (x + 2 * Real.pi, t) ∈ S :=
      (hS _).2 ⟨⟨by linarith, by linarith⟩, ht, by rw [hper x t ht]; exact (haK _).1 h⟩
    have := hxS _ hmem
    simp only at this
    linarith
  have hrect : ∀ p : ℝ × ℝ, p ∈ S ↔
      p ∈ Icc x₀ (x₀ + 2 * Real.pi) ×ˢ Icc (1 : ℝ) 2 ∧ a (F' p.1 p.2) = 0 := by
    intro p
    constructor
    · intro hp
      obtain ⟨h1, h2, h3⟩ := (hS p).1 hp
      exact ⟨⟨⟨hx₀.le.trans h1.1, (hxS p hp).le⟩, h2⟩, (haK _).2 h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine (hS p).2 ⟨⟨?_, by linarith [h1.2]⟩, h2, (haK _).1 h3⟩
      by_contra hlt
      exact hshift p.1 (not_le.1 hlt) h1.1 p.2 h2 h3
  refine ⟨hrect, hshift x₀ hx₀ le_rfl, fun p hp => ?_⟩
  obtain ⟨hpr, ha0⟩ := (hrect p).1 hp
  have ht : p.2 ∈ Ioo (1 : ℝ) 2 := by
    refine ⟨lt_of_le_of_ne hpr.2.1 fun e => ?_, lt_of_le_of_ne hpr.2.2 fun e => ?_⟩
    · exact (hend p.1).1 (by rw [e]; exact ha0)
    · exact (hend p.1).2 (by rw [← e]; exact ha0)
  have hnhds : (univ : Set ℝ) ×ˢ Icc (1 : ℝ) 2 ∈ 𝓝 p :=
    prod_mem_nhds Filter.univ_mem (Icc_mem_nhds ht.1 ht.2)
  have hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => F' q.1 q.2) p :=
    ((hsm p ⟨trivial, hpr.2⟩).contMDiffAt hnhds).mdifferentiableAt (by simp)
  obtain ⟨hΦ, hΦs⟩ := hb _ ha0
  have hcomp := mfderiv_comp p hΦ hF
  rw [mfderiv_eq_fderiv] at hcomp
  have hgd : DifferentiableAt ℝ (b ∘ fun q : ℝ × ℝ => F' q.1 q.2) p :=
    mdifferentiableAt_iff_differentiableAt.1 (hΦ.comp p hF)
  refine ⟨_, hgd.hasFDerivAt, ?_⟩
  obtain ⟨θ, hθ⟩ := (haK _).1 ha0
  have hKd : MDifferentiableAt 𝓘(ℝ, ℝ) I (K 0) θ := (K.contMDiff 0 θ).mdifferentiableAt (by simp)
  have hzK : ∀ c : ℝ, mfderiv I 𝓘(ℝ, ℂ) b (F' p.1 p.2) (mfderiv 𝓘(ℝ, ℝ) I (K 0) θ c) = 0 := by
    intro c
    have hconst : b ∘ (K 0) = fun _ : ℝ => (0 : ℂ) :=
      funext fun y => hb0 _ ((haK _).2 ⟨y, rfl⟩)
    have hc := mfderiv_comp θ (by rw [hθ]; exact hΦ) hKd
    rw [hconst, mfderiv_const, hθ] at hc
    exact (congrArg (fun L : ℝ →L[ℝ] ℂ => L c) hc).symm
  have hsurj : Surjective (fderiv ℝ (b ∘ fun q : ℝ × ℝ => F' q.1 q.2) p) := by
    intro w
    obtain ⟨v, hv⟩ := hΦs w
    obtain ⟨y, c, hac⟩ := htr p.1 p.2 hpr.2 θ hθ.symm v
    rw [mfderivWithin_of_mem_nhds hnhds] at hac
    refine ⟨y, ?_⟩
    rw [hcomp, ← hv, ← hac]
    refine ((map_add (mfderiv I 𝓘(ℝ, ℂ) b (F' p.1 p.2)) _ _).trans ?_).symm
    exact (congrArg₂ (· + ·) rfl (hzK c)).trans (add_zero _)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (b ∘ fun q : ℝ × ℝ => F' q.1 q.2) p : ℝ × ℝ →ₗ[ℝ] ℂ))
    (by simp [Module.finrank_prod, Complex.finrank_real_complex])).2 hsurj

/-- **The mod 2 intersection number is unique.**  For a knot `K` with tubes, in a Hausdorff
three-manifold, an isotopy has at most one mod 2 intersection number with `K`. -/
theorem IsMod2IntersectionNumber.unique [T2Space M] [IsManifold I ∞ M]
    (hE : Module.finrank ℝ E = 3) (hK : Skein.IsTubedCircle I (range (K 0))) {F : ℝ → ℝ → M}
    {n n' : ZMod 2} (h : IsMod2IntersectionNumber I F K n)
    (h' : IsMod2IntersectionNumber I F K n') : n = n' := by
  obtain ⟨⟨K₁, K₂, ⟨-, -, hK₁, hK₂⟩, hdisj⟩, F₀, G₀, S₀, hper₀, hGper₀, hsm₀, hGc₀, hGF₀, hGb₀,
    htr₀, hS₀, rfl⟩ := h
  obtain ⟨-, F₁, G₁, S₁, hper₁, hGper₁, hsm₁, hGc₁, hGF₁, hGb₁, htr₁, hS₁, rfl⟩ := h'
  obtain ⟨π, hπ, hπK, -⟩ := hK univ isOpen_univ (subset_univ _)
  obtain ⟨a, b, ha, hb, hab, ha0, hbs⟩ := hπ.exists_collapse hE
  rw [hπK] at ha0
  have hb0 : ∀ x, a x = 0 → b x = 0 := fun x hx => by
    have h := hab x
    rwa [hx, zero_mul, Complex.normSq_eq_zero] at h
  have hpi := Real.pi_pos
  have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨le_rfl, one_le_two⟩
  have h2 : (2 : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨one_le_two, le_rfl⟩
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the ends of the isotopy are disjoint from the knot
  have hF : ∀ x, a (F x 1) ≠ 0 ∧ a (F x 2) ≠ 0 := fun x =>
    ⟨fun h => disjoint_left.1 hdisj ((ha0 _).1 h) (Or.inl (hK₁ ▸ mem_range_self x)),
      fun h => disjoint_left.1 hdisj ((ha0 _).1 h) (Or.inr (hK₂ ▸ mem_range_self x))⟩
  -- an angle that avoids the points counted
  obtain ⟨x₀, hx₀, hx₀π, hxS⟩ : ∃ x₀ : ℝ, x₀ < 0 ∧ -(2 * Real.pi) < x₀ ∧
      ∀ p ∈ S₀ ∪ S₁, p.1 < x₀ + 2 * Real.pi := by
    have hev : ∀ᶠ x₀ in 𝓝[<] (0 : ℝ), ∀ p ∈ S₀ ∪ S₁, p.1 < x₀ + 2 * Real.pi := by
      refine (Finset.eventually_all _).2 fun p hp => ?_
      have : p.1 < 2 * Real.pi := (Finset.mem_union.1 hp).elim (fun h => ((hS₀ p).1 h).1.2)
        fun h => ((hS₁ p).1 h).1.2
      exact ((eventually_gt_nhds (show p.1 - 2 * Real.pi < 0 by linarith)).mono
        fun x hx => by linarith).filter_mono nhdsWithin_le_nhds
    have hlow : ∀ᶠ x₀ in 𝓝[<] (0 : ℝ), -(2 * Real.pi) < x₀ :=
      (eventually_gt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
    obtain ⟨x₀, ⟨hx, hlo⟩, hx'⟩ := ((hev.and hlow).and self_mem_nhdsWithin).exists
    exact ⟨x₀, hx', hlo, hx⟩
  -- the homotopy from the first map to the isotopy and on to the second map
  let G : ℝ × ℝ × ℝ → M := fun q =>
    if q.1 ≤ 1 / 2 then G₀ (1 - 2 * q.1) q.2.1 q.2.2 else G₁ (2 * q.1 - 1) q.2.1 q.2.2
  have hGc : ContinuousOn G (Icc 0 1 ×ˢ univ ×ˢ Icc 1 2) := by
    refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have e : q.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hq.2
      rw [e]
      norm_num
      rw [(hGF₀ _ _ hq.1.2.2).1, (hGF₁ _ _ hq.1.2.2).1]
    · refine hGc₀.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ =>
        (1 - 2 * q.1, q.2.1, q.2.2)).continuousOn fun q hq => ?_
      have hq2 : q.1 ≤ 1 / 2 :=
        (isClosed_le continuous_fst continuous_const).closure_subset hq.2
      exact ⟨⟨by linarith, by linarith [hq.1.1.1]⟩, hq.1.2⟩
    · refine hGc₁.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ =>
        (2 * q.1 - 1, q.2.1, q.2.2)).continuousOn fun q hq => ?_
      have hq2 : 1 / 2 ≤ q.1 :=
        (isClosed_le continuous_const continuous_fst).closure_subset
          (closure_mono (fun y hy => (not_le.1 hy).le) hq.2)
      exact ⟨⟨by linarith, by linarith [hq.1.1.2]⟩, hq.1.2⟩
  have hGs : ∀ s ∈ Icc (0 : ℝ) 1, (∃ r ∈ Icc (0 : ℝ) 1, ∀ p, G (s, p) = G₀ r p.1 p.2) ∨
      ∃ r ∈ Icc (0 : ℝ) 1, ∀ p, G (s, p) = G₁ r p.1 p.2 := by
    intro s hs
    by_cases h : s ≤ 1 / 2
    · exact Or.inl ⟨1 - 2 * s, ⟨by linarith, by linarith [hs.1]⟩, fun p => if_pos h⟩
    · exact Or.inr ⟨2 * s - 1, ⟨by linarith [not_le.1 h], by linarith [hs.2]⟩, fun p => if_neg h⟩
  have hG0 : ∀ p : ℝ × ℝ, p.2 ∈ Icc (1 : ℝ) 2 → G (0, p) = F₀ p.1 p.2 := fun p hp => by
    rw [← (hGF₀ p.1 p.2 hp).2]
    simp [G]
  have hG1 : ∀ p : ℝ × ℝ, p.2 ∈ Icc (1 : ℝ) 2 → G (1, p) = F₁ p.1 p.2 := fun p hp => by
    rw [← (hGF₁ p.1 p.2 hp).2]
    norm_num [G]
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc x₀ (x₀ + 2 * Real.pi) ×ˢ Icc (1 : ℝ) 2 ⊆
      Icc 0 1 ×ˢ univ ×ˢ Icc 1 2 := prod_mono_right (prod_mono_left (subset_univ _))
  have hend₀ : ∀ x, a (F₀ x 1) ≠ 0 ∧ a (F₀ x 2) ≠ 0 := fun x => by
    rw [← (hGF₀ x 1 h1).2, ← (hGF₀ x 2 h2).2, (hGb₀ 1 hu1 x).1, (hGb₀ 1 hu1 x).2]
    exact hF x
  have hend₁ : ∀ x, a (F₁ x 1) ≠ 0 ∧ a (F₁ x 2) ≠ 0 := fun x => by
    rw [← (hGF₁ x 1 h1).2, ← (hGF₁ x 2 h2).2, (hGb₁ 1 hu1 x).1, (hGb₁ 1 hu1 x).2]
    exact hF x
  obtain ⟨c₀, d₀, e₀⟩ := hits_eq_zeros ha0 hb0 hbs hper₀ hsm₀ hend₀ htr₀ hS₀ hx₀ hx₀π
    fun p hp => hxS p (Finset.mem_union_left _ hp)
  obtain ⟨c₁, d₁, e₁⟩ := hits_eq_zeros ha0 hb0 hbs hper₁ hsm₁ hend₁ htr₁ hS₁ hx₀ hx₀π
    fun p hp => hxS p (Finset.mem_union_right _ hp)
  have hkey := Complex.card_zeros_eq_of_homotopy (a := a ∘ G) (b := b ∘ G) (x₀ := x₀)
    (x₁ := x₀ + 2 * Real.pi) (t₀ := 1) (t₁ := 2) (by linarith) one_le_two
    (ha.comp_continuousOn (hGc.mono hsub)) (hb.comp_continuousOn (hGc.mono hsub))
    (fun q _ => hab _) ?_ ?_ (S := fun s => if s = 0 then S₀ else S₁) ?_ ?_ ?_
  · simpa using hkey
  · intro s hs t ht
    have : G (s, x₀ + 2 * Real.pi, t) = G (s, x₀, t) := by
      rcases hGs s hs with ⟨r, hr, hG⟩ | ⟨r, hr, hG⟩
      · rw [hG, hG]
        exact hGper₀ r hr x₀ t ht
      · rw [hG, hG]
        exact hGper₁ r hr x₀ t ht
    simp [this]
  · intro s hs x _
    rcases hGs s hs with ⟨r, hr, hG⟩ | ⟨r, hr, hG⟩
    · simp only [comp_apply, hG, (hGb₀ r hr x).1, (hGb₀ r hr x).2]
      exact hF x
    · simp only [comp_apply, hG, (hGb₁ r hr x).1, (hGb₁ r hr x).2]
      exact hF x
  · rintro s (rfl | rfl) p
    · rw [if_pos rfl, c₀]
      exact and_congr_right fun hp => by rw [comp_apply, hG0 p hp.2]
    · rw [if_neg one_ne_zero, c₁]
      exact and_congr_right fun hp => by rw [comp_apply, hG1 p hp.2]
  · rintro s (rfl | rfl) t ht
    · rw [comp_apply, hG0 _ ht]
      exact d₀ t ht
    · rw [comp_apply, hG1 _ ht]
      exact d₁ t ht
  · have hloc : ∀ (F' : ℝ → ℝ → M), (∀ x, a (F' x 1) ≠ 0 ∧ a (F' x 2) ≠ 0) → ∀ p : ℝ × ℝ,
        p.2 ∈ Icc (1 : ℝ) 2 → a (F' p.1 p.2) = 0 → ∀ᶠ y in 𝓝 p, y.2 ∈ Icc (1 : ℝ) 2 := by
      intro F' hF' p hp hap
      refine continuousAt_snd.eventually (Icc_mem_nhds ?_ ?_)
      · exact lt_of_le_of_ne hp.1 fun e => (hF' p.1).1 (by rw [e]; exact hap)
      · exact lt_of_le_of_ne hp.2 fun e => (hF' p.1).2 (by rw [← e]; exact hap)
    rintro s (rfl | rfl) p hp
    · rw [if_pos rfl] at hp
      obtain ⟨A, hA, hAi⟩ := e₀ p hp
      obtain ⟨hp1, hp2⟩ := (c₀ p).1 hp
      refine ⟨A, hA.congr_of_eventuallyEq ?_, hAi⟩
      filter_upwards [hloc F₀ hend₀ p hp1.2 hp2] with y hy
      rw [comp_apply, hG0 y hy]
    · rw [if_neg one_ne_zero] at hp
      obtain ⟨A, hA, hAi⟩ := e₁ p hp
      obtain ⟨hp1, hp2⟩ := (c₁ p).1 hp
      refine ⟨A, hA.congr_of_eventuallyEq ?_, hAi⟩
      filter_upwards [hloc F₁ hend₁ p hp1.2 hp2] with y hy
      rw [comp_apply, hG1 y hy]

/-- **The number counted after a diffeotopy.**  The isotopy `F` of bands joins two bands whose cores
are disjoint from the knot `K`, the core `y ↦ c (y, 0)` of a band of period `1`.  If a diffeotopy
`Φ` fixes the cores of the two ends of `F` and `Φ 1` carries the cores of `F` to a surface
transverse to `K`, the parity of the number of the points of this surface on `K` is a mod 2
intersection number of the core of `F` with `K`. -/
theorem isMod2IntersectionNumber_of_diffeotopy {F : ℝ → ℝ × ℝ → M} {c : ℝ × ℝ → M}
    {Φ : ℝ → M → M} (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 q.2)
    (hper : ∀ t ∈ Icc (1 : ℝ) 2, ∀ s, F t (s + 1, 0) = F t (s, 0))
    (hK : ∀ x, K 0 x = c (x / (2 * Real.pi), 0))
    (hΦ : Skein.IsInteriorDiffeotopy I Φ)
    (hΦF : ∀ u s, Φ u (F 1 (s, 0)) = F 1 (s, 0) ∧ Φ u (F 2 (s, 0)) = F 2 (s, 0))
    (htr : Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) I 𝓘(ℝ, ℝ)
      (fun q : ℝ × ℝ => Φ 1 (F q.2 (q.1, 0))) (fun y : ℝ => c (y, 0)) (univ ×ˢ Icc 1 2))
    (hfin : {p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
      ∃ y, Φ 1 (F p.2 (p.1, 0)) = c (y, 0)}.Finite)
    (hends : ∃ K₁ K₂ : Set M, IsKnotIsotopy I K₁ K₂ (fun x t => F t (x / (2 * Real.pi), 0)) ∧
      Disjoint (range (K 0)) (K₁ ∪ K₂)) :
    IsMod2IntersectionNumber I (fun x t => F t (x / (2 * Real.pi), 0)) K
      ({p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
        ∃ y, Φ 1 (F p.2 (p.1, 0)) = c (y, 0)}.ncard : ZMod 2) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hper' : ∀ x, ∀ t ∈ Icc (1 : ℝ) 2,
      F t ((x + 2 * Real.pi) / (2 * Real.pi), 0) = F t (x / (2 * Real.pi), 0) := fun x t ht => by
    rw [add_div, div_self hpi.ne', hper t ht]
  have hrange : range (K 0) = range fun y : ℝ => c (y, 0) := by
    ext x
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨θ / (2 * Real.pi), (hK θ).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y * (2 * Real.pi), by rw [hK, mul_div_cancel_right₀ y hpi.ne']⟩
  let e : ℝ × ℝ ≃ ℝ × ℝ := (Equiv.mulRight₀ (2 * Real.pi) hpi.ne').prodCongr (Equiv.refl ℝ)
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => Φ 1 (F p.2 (p.1, 0)) :=
    (hΦ.contMDiff_apply 1).comp (hF.comp (contMDiff_iff_contDiff.2 (by fun_prop :
      ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2, (p.1, (0 : ℝ))))))
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : (fun p : ℝ × ℝ => Φ 1 (F p.2 (p.1 / (2 * Real.pi), 0))) =
      (fun p : ℝ × ℝ => Φ 1 (F p.2 (p.1, 0))) ∘ L := by
    funext p
    simp [L, div_eq_inv_mul]
  refine ⟨hends, fun x t => Φ 1 (F t (x / (2 * Real.pi), 0)),
    fun s x t => Φ s (F t (x / (2 * Real.pi), 0)), hfin.toFinset.map e.toEmbedding,
    fun x t ht => congrArg (Φ 1) (hper' x t ht), fun s _ x t ht => congrArg (Φ s) (hper' x t ht),
    ?_, ?_, fun x t _ => ⟨congrFun hΦ.zero _, rfl⟩, fun s _ x => hΦF s _, ?_, fun p => ?_, ?_⟩
  · rw [hL]
    exact (hg.comp L.contDiff.contMDiff).contMDiffOn
  · exact (hΦ.contMDiff.continuous.comp (continuous_fst.prodMk (hF.continuous.comp (by fun_prop :
      Continuous fun q : ℝ × ℝ × ℝ => (q.2.2, (q.2.1 / (2 * Real.pi), (0 : ℝ))))))).continuousOn
  · intro x t ht θ hθ v
    have hLx : L (x, t) = (x / (2 * Real.pi), t) := by simp [L, div_eq_inv_mul]
    let ℓ : ℝ →L[ℝ] ℝ := (2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    have hℓ : ℓ θ = θ / (2 * Real.pi) := by simp [ℓ, div_eq_inv_mul]
    have hKℓ : K 0 = (fun y : ℝ => c (y, 0)) ∘ ℓ := by
      funext y
      rw [hK]
      simp [ℓ, div_eq_inv_mul]
    obtain ⟨hg1, hc1, htop⟩ := htr (L (x, t)) ⟨trivial, ht⟩ (ℓ θ) (by
      rw [hLx, hℓ]
      exact hθ.trans (hK θ))
    obtain ⟨y, r, hv⟩ : ∃ (y : ℝ × ℝ) (r : ℝ),
        (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => Φ 1 (F q.2 (q.1, 0))) (L (x, t)) y) +
          (show E from mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => c (y, 0)) (ℓ θ) r) = v := by
      obtain ⟨_, ⟨y, rfl⟩, _, ⟨r, rfl⟩, hv⟩ :=
        Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := v))
      exact ⟨y, r, hv⟩
    refine ⟨(2 * Real.pi * y.1, y.2), 2 * Real.pi * r, ?_⟩
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) ((univ : Set ℝ) ×ˢ Icc (1 : ℝ) 2) (x, t) :=
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc one_lt_two)).uniqueMDiffOn (x, t) ⟨trivial, ht⟩
    have hLd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) L (x, t) :=
      L.differentiableAt.mdifferentiableAt
    have hℓd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℓ θ := ℓ.differentiableAt.mdifferentiableAt
    have h1 := mfderiv_comp (x, t) hg1 hLd
    have h2 := mfderiv_comp θ hc1 hℓd
    rw [← hL, mfderiv_eq_fderiv (f := L), L.fderiv] at h1
    rw [← hKℓ, mfderiv_eq_fderiv (f := ℓ), ℓ.fderiv] at h2
    rw [mfderivWithin_eq_mfderiv hu (by rw [hL]; exact hg1.comp (x, t) hLd), h1, h2, ← hv]
    have h3 : L (2 * Real.pi * y.1, y.2) = y := by
      ext
      · show (2 * Real.pi)⁻¹ * (2 * Real.pi * y.1) = y.1
        field_simp
      · rfl
    have h4 : ℓ (2 * Real.pi * r) = r := by
      show (2 * Real.pi)⁻¹ * (2 * Real.pi * r) = r
      field_simp
    exact congrArg₂ (fun u w : E => u + w)
      (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => Φ 1 (F q.2 (q.1, 0))) (L (x, t))) h3)
      (congrArg (mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => c (y, 0)) (ℓ θ)) h4)
  · simp only [Finset.mem_map_equiv, Finite.mem_toFinset, hrange]
    have he : e.symm p = (p.1 / (2 * Real.pi), p.2) := rfl
    rw [he]
    refine and_congr ?_ (and_congr Iff.rfl (exists_congr fun y => eq_comm))
    rw [mem_Ico, mem_Ico, div_lt_one hpi, le_div_iff₀ hpi, zero_mul]
  · rw [Finset.card_map, ncard_eq_toFinset_card _ hfin]

end Knot
