/-
Clearing a segment of a band and a path leaving it of a closed set.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSum
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Clearing a segment and a path

A segment of the middle circle of a band, a part of which is free of a closed set, and a path
which leaves the segment are cleared of that set by an isotopy: the path is compressed into a
small neighbourhood of the segment, the segment is pushed along the band into its free part, and
the inverse isotopy moves the closed set off both.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_ambientIsotopy_implant`: families of the plane read
  in coordinates.
* `FloerTheory.BorderedUniqueness.Lower.exists_ambientIsotopy_clear`: the isotopy.
-/

open Set Function Filter Metric Manifold FloerAnalysis
open FloerAnalysis.Isotopy (IsBand AmbientIsotopy)
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- A closed rectangle in an open set has a larger one there. -/
theorem exists_enlarged_rectangle {W : Set (ℝ × ℝ)} (hW : IsOpen W) {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (h : Icc a b ×ˢ Icc c d ⊆ W) :
    ∃ η > 0, Icc (a - η) (b + η) ×ˢ Icc (c - η) (d + η) ⊆ W := by
  obtain ⟨η, hη, hsub⟩ := (isCompact_Icc.prod isCompact_Icc).exists_cthickening_subset_open hW h
  have hd : ∀ {a b x : ℝ}, a ≤ b → x ∈ Icc (a - η) (b + η) →
      max a (min x b) ∈ Icc a b ∧ dist x (max a (min x b)) ≤ η := fun {a b x} hab hx => by
    refine ⟨⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_le]
    rcases le_total x b with h1 | h1 <;> simp only [min_eq_left h1, min_eq_right h1, max_def] <;>
      split_ifs <;> constructor <;> linarith [hx.1, hx.2]
  refine ⟨η, hη, fun p hp => hsub (mem_cthickening_of_dist_le p
    (max a (min p.1 b), max c (min p.2 d)) _ _ ⟨(hd hab hp.1).1, (hd hcd hp.2).1⟩ ?_)⟩
  rw [Prod.dist_eq]
  exact max_le (hd hab hp.1).2 (hd hcd hp.2).2

/-- A family supported in an interval moves any of its points to any other by increasing maps. -/
theorem exists_increasing_family {a b p q : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) :
    ∃ Θ : ℝ → ℝ → ℝ, IsSupportedFamily (Ioo a b) Θ ∧ Θ 1 p = q ∧ StrictMono (Θ 1) := by
  obtain ⟨Θ, hΘ, hpq⟩ := exists_isSupportedFamily_apply_eq isOpen_Ioo isPreconnected_Ioo hp hq
  refine ⟨Θ, hΘ, hpq,
    ((hΘ.contDiff 1).continuous.strictMono_of_inj (hΘ.bijective 1).1).resolve_right fun h => ?_⟩
  have := h (hp.1.trans hp.2)
  rw [hΘ.eq_of_notMem 1 (fun h => h.1.false), hΘ.eq_of_notMem 1 (fun h => h.2.false)] at this
  linarith [hp.1, hp.2]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A family of the plane supported where smooth coordinates are injective is read in them as an
ambient isotopy of the surface. -/
theorem exists_ambientIsotopy_implant {q : ℝ × ℝ → S} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hq : ∀ p ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ q p) (hinj : InjOn q W)
    {Θ : ℝ → ℝ × ℝ → ℝ × ℝ} (hΘ : IsSupportedFamily W Θ) :
    ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) (q '' W)ᶜ, ∀ t, ∀ p ∈ W, A.map t (q p) = q (Θ t p) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hsm : ∀ {T : ℝ → ℝ × ℝ → ℝ × ℝ}, IsSupportedFamily W T →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × S => implantOn q W (T p.1) p.2 :=
    fun {T} hT => by
      obtain ⟨C, hC, hCW, hid⟩ := hT.2.2.2
      exact contMDiff_implantOn hW hq hinj hC hCW
        (h := fun p : ℝ × (ℝ × ℝ) => T p.1 p.2) hT.1 hid fun t z hz => hT.mapsTo t hz
  have hcomp : ∀ {T T' : ℝ → ℝ × ℝ → ℝ × ℝ}, IsSupportedFamily W T → ∀ t,
      (∀ z, T' t (T t z) = z) → ∀ x, implantOn q W (T' t) (implantOn q W (T t) x) = x := by
    intro T T' hT t he x
    by_cases hx : x ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [implantOn_apply hinj _ hz, implantOn_apply hinj _ (hT.mapsTo t hz), he]
    · rw [implantOn_of_notMem _ hx, implantOn_of_notMem _ hx]
  have hslice : ∀ {T : ℝ → ℝ × ℝ → ℝ × ℝ}, IsSupportedFamily W T → ∀ t,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (implantOn q W (T t)) := fun hT t =>
    (hsm hT).comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  let A : AmbientIsotopy 𝓘(ℝ, ℂ) (q '' W)ᶜ :=
    { map := fun t =>
        { toFun := implantOn q W (Θ t)
          invFun := implantOn q W (Θ' t)
          left_inv := hcomp hΘ t fun z => (hinv t z).1
          right_inv := hcomp hΘ' t fun z => (hinv t z).2
          contMDiff_toFun := hslice hΘ t
          contMDiff_invFun := hslice hΘ' t }
      contMDiff_map := hsm hΘ
      contMDiff_symm := hsm hΘ'
      map_zero := fun x => by
        show implantOn q W (Θ 0) x = x
        rw [show Θ 0 = fun z => z from funext hΘ.2.1]
        exact implantOn_id hinj x
      map_eq_self := fun t x hx =>
        implantOn_of_notMem_image hinj (fun z hz => hΘ.eq_of_notMem t hz) hx }
  exact ⟨A, fun t p hp => implantOn_apply hinj _ hp⟩

variable {G ψ : ℝ × ℝ → S} {K B : Set S}

/-- **The segment.**  An isotopy off `K` pushes the segment along the band into its part off
`B`. -/
theorem exists_ambientIsotopy_segment (hK : IsClosed K) (hB : IsClosed B) (hG : IsBand G)
    {a u₁ u₂ : ℝ} (ha : a < u₁) (hu : u₁ ≤ u₂) (hper : u₂ - a < 2 * π)
    (hoff : ∀ u ∈ Icc a u₁, G (u, 0) ∉ K) (hfree : ∀ u ∈ Icc u₁ u₂, G (u, 0) ∉ B) :
    ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) K, ∀ u ∈ Icc a u₂, Φ.map 1 (G (u, 0)) ∉ B := by
  have hc := hG.contMDiff.continuous
  obtain ⟨η₁, hη₁, h₁⟩ := exists_enlarged_rectangle (c := 0) (d := 0)
    (hK.isOpen_compl.preimage hc) ha.le le_rfl fun ⟨x, y⟩ ⟨hx, hy⟩ => by
      obtain rfl : y = 0 := le_antisymm hy.2 hy.1
      exact hoff _ hx
  obtain ⟨η₂, hη₂, h₂⟩ := exists_enlarged_rectangle (c := 0) (d := 0)
    (hB.isOpen_compl.preimage hc) hu le_rfl fun ⟨x, y⟩ ⟨hx, hy⟩ => by
      obtain rfl : y = 0 := le_antisymm hy.2 hy.1
      exact hfree _ hx
  obtain ⟨η, hη, hle₁, hle₂, hlt, hlt'⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₁ ∧ η ≤ η₂ ∧ η < 1 ∧
      u₂ - a + 2 * η < 2 * π := by
    refine ⟨min (min η₁ η₂) (min (1 / 2) ((2 * π - (u₂ - a)) / 4)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min hη₁ hη₂) (lt_min one_half_pos (by linarith))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) one_half_lt_one
    · linarith [(min_le_right (min η₁ η₂) (min (1 / 2) ((2 * π - (u₂ - a)) / 4))).trans
        (min_le_right _ _)]
  obtain ⟨Θ, hΘ, hΘa, hmono⟩ := exists_increasing_family (a := a - η) (b := u₁ + η) (p := a)
    (q := u₁) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  let β : ContDiffBump (0 : ℝ) := ⟨η / 4, η / 2, by positivity, by linarith⟩
  have hβ : closedBall (0 : ℝ) β.rOut ⊆ Ioo (-η) η := fun y hy =>
    abs_lt.1 ((mem_closedBall_zero_iff.1 hy).trans_lt (half_lt_self hη))
  have hΞ := hΘ.fibre_fst (β := β) β.contDiff (isCompact_closedBall 0 β.rOut) hβ
    fun y hy => β.zero_of_le_dist (not_le.1 hy).le
  have habs : ∀ {y : ℝ}, y ∈ Ioo (-η) η → |y| < 1 := fun hy => (abs_lt.2 hy).trans hlt
  have hstrip : InjOn G (Ioo (a - η) (u₁ + η) ×ˢ Ioo (-η) η) := fun p hp q hq h => by
    obtain ⟨h2, n, hn⟩ := hG.injective p q (habs hp.2) (habs hq.2) h
    rcases lt_trichotomy n 0 with h0 | h0 | h0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      nlinarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2, Real.pi_pos]
    · exact Prod.ext (by simpa [h0, sub_eq_zero] using hn) h2
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
      nlinarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2, Real.pi_pos]
  obtain ⟨A, hA⟩ := exists_ambientIsotopy_implant (isOpen_Ioo.prod isOpen_Ioo)
    (fun p hp => hG.isLocalDiffeomorphAt p (habs hp.2)) hstrip hΞ
  have hKW : K ⊆ (G '' (Ioo (a - η) (u₁ + η) ×ˢ Ioo (-η) η))ᶜ := by
    rintro _ hx ⟨p, hp, rfl⟩
    exact h₁ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩ hx
  refine ⟨A.restrict hKW, fun u hu' => ?_⟩
  show A.map 1 (G (u, 0)) ∉ B
  have hval : A.map 1 (G (u, 0)) = G (Θ 1 u, 0) := by
    by_cases hub : u < u₁ + η
    · rw [hA 1 (u, 0) ⟨⟨by linarith [hu'.1], hub⟩, ⟨by linarith, by linarith⟩⟩]
      simp only [one_mul, β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)]
    · rw [hΘ.eq_of_notMem 1 fun h => hub h.2]
      refine A.map_eq_self 1 _ ?_
      rintro ⟨p, hp, hpu⟩
      obtain ⟨-, n, hn⟩ := hG.injective p (u, 0) (habs hp.2) (by simp) hpu
      have h3 : (n : ℝ) * (2 * π) < 0 := by linarith [hp.1.2]
      have h4 : -(2 * π) < (n : ℝ) * (2 * π) := by linarith [hp.1.1, hu'.2]
      have h5 : n < 0 := by exact_mod_cast (neg_iff_pos_of_mul_neg h3).2 Real.two_pi_pos
      have h6 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h5
      nlinarith [Real.pi_pos]
  rw [hval]
  refine h₂ ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
  · linarith [hmono.monotone hu'.1]
  · show Θ 1 u ≤ u₂ + η₂
    by_cases hub : u < u₁ + η
    · linarith [(hΘ.mapsTo 1 (show u ∈ Ioo (a - η) (u₁ + η) from ⟨by linarith [hu'.1], hub⟩)).2]
    · linarith [hΘ.eq_of_notMem 1 (x := u) fun h => hub h.2, hu'.2]

/-- **The path.**  An isotopy off a closed set compresses a rectangle to an open set around its
lower side, if the set misses the rest of the rectangle. -/
theorem exists_ambientIsotopy_compress {U : Set (ℝ × ℝ)} {C O : Set S} (hC : IsClosed C)
    (hO : IsOpen O) {δ : ℝ} (hδ : 0 < δ) (hU : IsOpen U)
    (hsub : Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 ⊆ U) (hinj : InjOn ψ U)
    (hψ : ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ ψ p)
    (hmiss : ∀ x y : ℝ, |x| ≤ δ → 0 < y → y ≤ 1 → ψ (x, y) ∉ C)
    (hbase : ∀ x : ℝ, |x| ≤ δ / 2 → ψ (x, 0) ∈ C ∩ O) :
    ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) C, ∀ x ∈ pathRect ψ (δ / 2) 1, Φ.map 1 x ∈ O := by
  have hcont : ContinuousOn ψ U := fun p hp =>
    (hψ p hp).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨η₁, hη₁, h₁⟩ := exists_enlarged_rectangle (c := 1) (d := 1)
    (hcont.isOpen_inter_preimage hU hC.isOpen_compl) (neg_le_self hδ.le) le_rfl
    fun ⟨x, y⟩ ⟨hx, hy⟩ => by
      obtain rfl : y = 1 := le_antisymm hy.2 hy.1
      exact ⟨hsub ⟨hx, zero_le_one, le_rfl⟩, hmiss _ _ (abs_le.2 hx) one_pos le_rfl⟩
  obtain ⟨η₀, hη₀, h₀⟩ := exists_enlarged_rectangle (c := 0) (d := 0)
    (hcont.isOpen_inter_preimage hU hO) (neg_le_self (half_pos hδ).le) le_rfl
    fun ⟨x, y⟩ ⟨hx, hy⟩ => by
      obtain rfl : y = 0 := le_antisymm hy.2 hy.1
      exact ⟨hsub ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, le_rfl, zero_le_one⟩,
        (hbase _ (abs_le.2 hx)).2⟩
  obtain ⟨Θ, hΘ, hΘ1, hmono⟩ := exists_increasing_family (a := 0) (b := 1 + η₁) (p := 1)
    (q := min η₀ 1) ⟨one_pos, by linarith⟩
    ⟨lt_min hη₀ one_pos, (min_le_right _ _).trans_lt (by linarith)⟩
  let β : ContDiffBump (0 : ℝ) := ⟨δ / 2, 3 * δ / 4, by positivity, by linarith⟩
  have hβ : closedBall (0 : ℝ) β.rOut ⊆ Ioo (-δ) δ := fun x hx =>
    abs_lt.1 ((mem_closedBall_zero_iff.1 hx).trans_lt (show 3 * δ / 4 < δ by linarith))
  have hΞ := hΘ.fibre_snd (β := β) β.contDiff (isCompact_closedBall 0 β.rOut) hβ
    fun x hx => β.zero_of_le_dist (not_le.1 hx).le
  have hV : Ioo (-δ) δ ×ˢ Ioo 0 (1 + η₁) ⊆ U ∩ ψ ⁻¹' Cᶜ := fun p hp => by
    rcases le_or_gt p.2 1 with hy | hy
    · exact ⟨hsub ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hy⟩,
        hmiss _ _ (abs_le.2 ⟨hp.1.1.le, hp.1.2.le⟩) hp.2.1 hy⟩
    · exact h₁ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith, hp.2.2.le⟩
  obtain ⟨A, hA⟩ := exists_ambientIsotopy_implant (isOpen_Ioo.prod isOpen_Ioo)
    (fun p hp => hψ p (hV hp).1) (hinj.mono fun p hp => (hV hp).1) hΞ
  have hCV : C ⊆ (ψ '' (Ioo (-δ) δ ×ˢ Ioo 0 (1 + η₁)))ᶜ := by
    rintro _ hx ⟨p, hp, rfl⟩
    exact (hV hp).2 hx
  refine ⟨A.restrict hCV, ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  show A.map 1 (ψ (x, y)) ∈ O
  rcases hy.1.eq_or_lt with rfl | hy0
  · have := hbase x (abs_le.2 hx)
    rw [A.map_eq_self 1 _ (hCV this.1)]
    exact this.2
  · have hp : (x, y) ∈ Ioo (-δ) δ ×ˢ Ioo 0 (1 + η₁) :=
      ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy0, by linarith [hy.2]⟩
    rw [hA 1 _ hp]
    simp only [one_mul, β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (abs_le.2 hx))]
    have h0 : Θ 1 0 = 0 := hΘ.eq_of_notMem 1 fun h => h.1.false
    exact (h₀ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hmono hy0],
      by linarith [hmono.monotone hy.2, min_le_left η₀ 1]⟩).2

/-- **Clearing a segment and a path.** -/
theorem exists_ambientIsotopy_clear {K B : Set S} (hK : IsClosed K) (hB : IsClosed B)
    {G : ℝ × ℝ → S} (hG : IsBand G) {ψ : ℝ × ℝ → S} {U : Set (ℝ × ℝ)} {u₀ u₁ u₂ δ : ℝ}
    (hU : IsOpen U) (hδ : 0 < δ) (hsub : Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 ⊆ U) (hinj : InjOn ψ U)
    (hψ : ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ ψ p)
    (hu₁ : u₀ + δ ≤ u₁) (hu₂ : u₁ ≤ u₂) (hper : u₂ - (u₀ - δ) < 2 * π)
    (hstart : ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ → ψ (x, y) = G (u₀ + x, y))
    (hcore : ∀ x y : ℝ, |x| ≤ δ → 0 < y → y ≤ 1 → ψ (x, y) ∉ range fun u => G (u, 0))
    (hoff : ∀ u ∈ Icc (u₀ - δ) u₁, G (u, 0) ∉ K) (hψK : Disjoint (pathRect ψ δ 1) K)
    (hfree : ∀ u ∈ Icc u₁ u₂, G (u, 0) ∉ B) :
    ∃ (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) K) (δ' : ℝ), 0 < δ' ∧ δ' ≤ δ ∧
      Disjoint (Φ.map 1 '' B)
        ((fun u => G (u, 0)) '' Icc (u₀ - δ') u₂ ∪ pathRect ψ δ' 1) := by
  obtain ⟨P, hP⟩ := exists_ambientIsotopy_segment hK hB hG (by linarith) hu₂ hper hoff hfree
  have hC : IsClosed (range fun u => G (u, 0)) := by
    have hper' : Periodic (fun u => G (u, 0)) (2 * π) := fun u => hG.periodic u 0
    rw [← hper'.image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image (hG.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  obtain ⟨Q, hQ⟩ := exists_ambientIsotopy_compress (C := K ∪ range fun u => G (u, 0))
    (O := P.map 1 ⁻¹' Bᶜ) (hK.union hC) (hB.isOpen_compl.preimage (P.map 1).continuous) hδ hU
    hsub hinj hψ
    (fun x y hx h0 h1 h => h.elim (disjoint_left.1 hψK
      ⟨(x, y), ⟨abs_le.1 hx, h0.le, h1⟩, rfl⟩) (hcore x y hx h0 h1))
    fun x hx => by
      rw [hstart x 0 (hx.trans (half_le_self hδ.le)) (by simp [hδ.le])]
      have hx' := abs_le.1 hx
      exact ⟨Or.inr (mem_range_self _), hP _ ⟨by linarith, by linarith⟩⟩
  obtain ⟨R, hR⟩ := (Q.restrict subset_union_left).exists_trans subset_rfl P
  refine ⟨R.inv, δ / 2, half_pos hδ, half_le_self hδ.le, disjoint_left.2 ?_⟩
  rintro _ ⟨b, hb, rfl⟩ hT
  suffices h : R.map 1 (R.inv.map 1 b) ∉ B from
    h (by rwa [show R.map 1 (R.inv.map 1 b) = b from (R.map 1).apply_symm_apply b])
  rw [(hR _).1]
  rcases hT with ⟨u, hu, hux⟩ | hT
  · have hfix : Q.map 1 (R.inv.map 1 b) = R.inv.map 1 b :=
      Q.map_eq_self 1 _ (Or.inr ⟨u, hux⟩)
    show P.map 1 (Q.map 1 (R.inv.map 1 b)) ∉ B
    rw [hfix, ← hux]
    exact hP u ⟨by linarith [hu.1], hu.2⟩
  · exact hQ _ hT

end FloerTheory.BorderedUniqueness.Lower

end
