/-
Polygons inscribed in a transverse isotopy.
-/
import Canon.Knot.Transverse.BraidAxis
import Canon.Lemmas.Knot.Transverse.ContactPath
import Canon.Lemmas.PLMarkov.Assembly
import Canon.Lemmas.PLMarkov.Family
import Canon.Lemmas.PLMarkov.Transverse.Defs
import Canon.Braid.PositiveStabilisation
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Polygons inscribed in a transverse isotopy

Along a smooth family of transverse links fine inscribed polygons, moved by one small horizontal
translation, are embedded transverse polygonal links with short edges and no vertex on the axis.
Where a link of the family is a closed braid, its polygon is braided and carries the braid.

* `Knot.Link.exists_isotopy_polygons`: the family of polygons.
-/

open Set Real Reidemeister
open scoped InnerProductSpace Manifold ContDiff

noncomputable section

namespace Knot

open PolyLink

/-- A horizontal vector. -/
def horizontalShift (z : ℝ × ℝ) : R3 := !₂[z.1, z.2, 0]

theorem horizontalShift_apply (z : ℝ × ℝ) :
    horizontalShift z 0 = z.1 ∧ horizontalShift z 1 = z.2 ∧ horizontalShift z 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

theorem norm_horizontalShift_le (z : ℝ × ℝ) : ‖horizontalShift z‖ ≤ 2 * ‖z‖ := by
  have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
  have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  simp only [Fin.sum_univ_three, horizontalShift_apply z, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs z.1, sq_abs z.2, abs_nonneg z.1, abs_nonneg z.2]

/-- Finitely many differentiable curves in the plane leave points arbitrarily close to the
origin free. -/
theorem exists_small_notMem_range_curves {ι : Type*} [Countable ι] (f : ι → ℝ → ℝ × ℝ)
    (hf : ∀ i, ContDiff ℝ 1 (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, ‖z‖ < ε ∧ ∀ i, z ∉ range (f i) := by
  have hd : dimH (⋃ i, range (f i)) < Module.finrank ℝ (ℝ × ℝ) := by
    refine lt_of_le_of_lt ((dimH_iUnion _).trans_le (iSup_le fun i => (hf i).dimH_range_le)) ?_
    simp [Module.finrank_prod]
  obtain ⟨z, hz, hzε⟩ := (dense_compl_of_dimH_lt_finrank hd).exists_dist_lt 0 hε
  exact ⟨z, by simpa [dist_comm] using hzε, fun i hi => hz (mem_iUnion.2 ⟨i, hi⟩)⟩

/-- The quantity `x y' - y x'`, as an inner product. -/
theorem inner_quarterTurn_sub (p q : R3) : ⟪q - p, quarterTurn p⟫_ℝ = cross2 p q := by
  rw [inner_quarterTurn, cross2]
  simp only [PiLp.sub_apply]
  ring

/-- A function whose derivative pairs at least `c` with `w` gains at least `c` times the
elapsed parameter in the direction `w`. -/
theorem mul_sub_le_inner_sub {γ : ℝ → R3} (hγ : Differentiable ℝ γ) {w : R3} {c a b : ℝ}
    (hab : a ≤ b) (h : ∀ τ ∈ Icc a b, c ≤ ⟪deriv γ τ, w⟫_ℝ) :
    c * (b - a) ≤ ⟪γ b - γ a, w⟫_ℝ := by
  have hd : ∀ τ, HasDerivAt (fun x => ⟪γ x, w⟫_ℝ) ⟪deriv γ τ, w⟫_ℝ τ := fun τ => by
    simpa using (hγ τ).hasDerivAt.inner ℝ (hasDerivAt_const τ w)
  rw [inner_sub_left]
  exact Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b)
    (f := fun x => ⟪γ x, w⟫_ℝ)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hd x).deriv]
      exact h x (interior_subset hx))
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab

/-- The pairings with two directions differ by at most the norms. -/
theorem sub_le_inner_of_le {v w w' : R3} {c δ D : ℝ} (h : c ≤ ⟪v, w⟫_ℝ) (hw : ‖w' - w‖ ≤ δ)
    (hv : ‖v‖ ≤ D) : c - D * δ ≤ ⟪v, w'⟫_ℝ := by
  have h1 := neg_le_of_abs_le (abs_real_inner_le_norm v (w' - w))
  have h2 := mul_le_mul hv hw (norm_nonneg _) ((norm_nonneg _).trans hv)
  rw [inner_sub_right] at h1
  linarith

/-- Quarter turns do not lengthen. -/
theorem norm_quarterTurn_sub_le (p q : R3) : ‖quarterTurn p - quarterTurn q‖ ≤ ‖p - q‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp [Fin.sum_univ_three, quarterTurn]
  nlinarith [sq_nonneg (p 2 - q 2)]

/-- Points of the segment stay as close to its first end as the second one. -/
theorem dist_left_le_of_mem_segment {A B x : R3} (hx : x ∈ segment ℝ A B) :
    dist x A ≤ dist B A := by
  have := segment_subset_closedBall_left A B hx
  rwa [Metric.mem_closedBall, dist_comm A B] at this

/-- The interpolation of a translated curve is the translated interpolation. -/
theorem interp_add_const {h a : ℝ} (hh : 0 < h) (f : ℝ → R3) (d : R3) (t : ℝ) :
    interp h a (fun s => f s + d) t = interp h a f t + d := by
  have h1 : a + (⌊(t - a) / h⌋ : ℝ) * h ≤ t := by
    have := Int.floor_le ((t - a) / h)
    rw [le_div_iff₀ hh] at this
    linarith
  have h2 : t ≤ a + ((⌊(t - a) / h⌋ : ℝ) + 1) * h := by
    have := (Int.lt_floor_add_one ((t - a) / h)).le
    rw [div_le_iff₀ hh] at this
    linarith
  rw [interp_of_mem hh _ h1 h2, interp_of_mem hh _ h1 h2]
  module

end Knot

namespace Braid

open PolyLink

variable {C : Type*}

/-- The holonomies at the ends of a continuous family of winding systems are conjugate, so
positively Markov equivalent. -/
theorem IsHolonomyOf.positiveMarkovEquiv_of_family {m m' : ℕ}
    {Γ : ℝ → C → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ∀ c, Continuous fun p : ℝ × ℝ => Γ p.1 c p.2)
    (hw : ∀ u ∈ Icc (0 : ℝ) 1, IsWinding (Γ u)) {g : BraidGroup (m + 1)}
    {g' : BraidGroup (m' + 1)} (hg : IsHolonomyOf (Γ 0) g) (hg' : IsHolonomyOf (Γ 1) g') :
    PositiveMarkovEquiv ⟨m + 1, g⟩ ⟨m' + 1, g'⟩ := by
  obtain ⟨d, Θ, e, hΘ, hg₁⟩ := hg
  obtain ⟨d', Θ', e', hΘ', hg₁'⟩ := hg'
  obtain rfl : d = d' := hΘ.winding_eq_of_family hΓ hw hΘ'
  obtain rfl : m = m' := by
    have h1 := Fin.equiv_iff_eq.1 ⟨e.symm.trans e'⟩
    omega
  obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_of_winding_family hΓ hw hΘ hΘ' e e' hg₁ hg₁')
  exact .rel _ _ (Or.inl ⟨c⁻¹, by simp [hc]⟩)

/-- A translated interpolation winds around the axis if the interpolation does and all translated
edges run counterclockwise. -/
theorem IsWinding.interp_add {L : C → ℝ → EuclideanSpace ℝ (Fin 3)} {h : ℝ} (hh : 0 < h)
    (hw : IsWinding fun c => interp h 0 (L c)) (d : EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ c (k : ℤ), 0 < cross2 (L c (k * h) + d) (L c ((k + 1) * h) + d)) :
    IsWinding fun c t => interp h 0 (L c) t + d where
  continuous c := (hw.continuous c).add continuous_const
  periodic c t := congrArg (· + d) (hw.periodic c t)
  injective c c' t t' e := hw.injective c c' t t' (add_right_cancel e)
  chord_pos c t := by
    set k := ⌊t / h⌋
    have h1 : (k : ℝ) * h ≤ t := (le_div_iff₀ hh).1 (Int.floor_le _)
    have h2 : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one _)
    refine ⟨((k : ℝ) + 1) * h - t, sub_pos.2 h2, fun s hts hs => ?_⟩
    simp only
    rw [interp_of_mem hh k (by linarith) (by linarith), interp_of_mem hh k (by linarith)
      (by linarith)]
    have key := mul_pos (div_pos (sub_pos.2 hts) hh) (hpos c k)
    simp only [cross2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, sub_zero,
      zero_add] at key ⊢
    calc (0 : ℝ) < _ := key
      _ = _ := by rw [sub_div]; ring

end Braid

namespace Knot.Link

open PolyLink Braid

variable {k : ℕ}

/-- A polygonal link on the grid points of curves has short edges when the edges are fine
compared with the separation of the curves and with the modulus of their velocities. -/
theorem shortEdges_of_grid {f : Fin k → ℝ → R3} {D μ δ c h : ℝ} {N : ℕ} {d : R3} (hD : 0 < D)
    (hμ : 0 < μ) (hper : ∀ i, Function.Periodic (f i) (2 * π))
    (hdiff : ∀ i, Differentiable ℝ (f i)) (hspeed : ∀ i t, ‖deriv (f i) t‖ ≤ D)
    (hmod : ∀ i s t, |s - t| ≤ δ → ‖deriv (f i) s - deriv (f i) t‖ ≤ μ / 8)
    (hsep : ∀ i j s t, ‖f i s - f j t‖ < c → i = j ∧ ∃ l : ℤ, |s - t - l * (2 * π)| < δ / 2)
    (hhδ : h ≤ δ / 4) (hhc : h ≤ c / (5 * D)) (hh : h = 2 * π / N) [NeZero N]
    (hinc : ∀ i, ∀ j : ℤ,
      μ / 2 * h ≤ contactIncrement (f i (j * h) + d) (f i ((j + 1) * h) + d))
    {Q : PolyLink k} (hedge : ∀ e ∈ Q.edges, ∃ (i : Fin k) (j : ℤ),
      e = (f i (j * h) + d, f i ((j + 1) * h) + d)) : Q.ShortEdges := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hhpos : 0 < h := by rw [hh]; positivity
  intro U hU V hV hne hUc hVc
  obtain ⟨i, a, rfl⟩ := hedge U hU
  obtain ⟨i', b, rfl⟩ := hedge V hV
  by_cases hnear : i = i' ∧ ∃ l : ℤ, |(a : ℝ) * h - b * h - l * (2 * π)| < δ / 2
  · obtain ⟨rfl, l, hl⟩ := hnear
    -- move the second index by whole turns
    have hlN : (l : ℝ) * (2 * π) = ((l * N : ℤ) : ℝ) * h := by
      rw [hh]; push_cast; field_simp
    obtain ⟨b', rfl⟩ : ∃ b', b = b' - l * N := ⟨b + l * N, by ring⟩
    have hb' : |(a : ℝ) * h - b' * h| < δ / 2 := by
      rw [hlN] at hl
      push_cast at hl
      ring_nf at hl ⊢
      exact hl
    have hperi : ∀ y : ℝ, f i ((y - ((l * N : ℤ) : ℝ)) * h) = f i (y * h) := fun y => by
      rw [sub_mul, ← hlN]
      exact (hper i).sub_int_mul_eq l
    have hper0 : f i (((b' - l * N : ℤ) : ℝ) * h) = f i (b' * h) := by
      rw [← hperi b']
      push_cast
      rfl
    have hper1 : f i ((((b' - l * N : ℤ) : ℝ) + 1) * h) = f i (((b' : ℝ) + 1) * h) := by
      rw [← hperi ((b' : ℝ) + 1)]
      push_cast
      ring_nf
    rw [hper0, hper1] at hne hVc ⊢
    -- both edges rise, and so does the link between them
    have hrise : ∀ y : ℤ, cross2 (f i (y * h) + d) (f i ((y + 1) * h) + d) ≤ 0 →
        StrictMonoOn (fun t => f i t 2) (Icc (y * h - 3 * δ / 4) (y * h + 3 * δ / 4)) := by
      intro y hy
      have hz : μ / 2 * h ≤ f i ((y + 1) * h) 2 - f i (y * h) 2 := by
        have := hinc i y
        simp only [contactIncrement, PiLp.add_apply] at this hy
        linarith
      have hd2 : ∀ t, HasDerivAt (fun t => f i t 2) (deriv (f i) t 2) t := fun t =>
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (f i t) 2).comp_hasDerivAt t (hdiff i t).hasDerivAt
      obtain ⟨τ, hτ, hτz⟩ := exists_hasDerivAt_eq_slope (fun t => f i t 2)
        (fun t => deriv (f i) t 2) (show (y : ℝ) * h < (y + 1) * h by linarith)
        (fun t _ => (hd2 t).continuousAt.continuousWithinAt) fun t _ => hd2 t
      have hτμ : μ / 2 ≤ deriv (f i) τ 2 := by
        rw [hτz, le_div_iff₀ (by linarith)]
        linarith
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t _ => (hd2 t).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [(hd2 t).deriv]
      rw [interior_Icc] at ht
      have h3 := (abs_apply_le_norm (deriv (f i) τ - deriv (f i) t) 2).trans
        (hmod i τ t (abs_le.2 ⟨by linarith [hτ.1, hτ.2, ht.1, ht.2],
          by linarith [hτ.1, hτ.2, ht.1, ht.2]⟩))
      simp only [PiLp.sub_apply] at h3
      linarith [(abs_le.1 h3).2]
    rcases lt_trichotomy a b' with hab | rfl | hab
    · rcases (Int.add_one_le_iff.2 hab).eq_or_lt with rfl | hab2
      · exact Or.inl (by push_cast; rfl)
      have h2 : ((a : ℝ) + 1) * h < b' * h :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hab2) hhpos
      have h3 := (abs_lt.1 hb').1
      refine Or.inr (Or.inr (Or.inl ?_))
      simp only [PiLp.add_apply, add_lt_add_iff_right]
      exact hrise a hUc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h2
    · exact absurd rfl hne
    · rcases (Int.add_one_le_iff.2 hab).eq_or_lt with rfl | hab2
      · exact Or.inr (Or.inl (by push_cast; rfl))
      have h2 : ((b' : ℝ) + 1) * h < a * h :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hab2) hhpos
      have h3 := (abs_lt.1 hb').2
      refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      simp only [PiLp.add_apply, add_lt_add_iff_right]
      exact hrise b' hVc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h2
  · refine Or.inr (Or.inr (Or.inr (Or.inr fun x hx y hy => ?_)))
    have hfar : c ≤ ‖f i (a * h) - f i' (b * h)‖ := by
      by_contra hlt
      exact hnear (hsep i i' _ _ (not_le.1 hlt))
    have hlen : ∀ i (j : ℤ), dist (f i ((j + 1) * h) + d) (f i (j * h) + d) ≤ D * h :=
      fun i j => by
      rw [dist_add_right, dist_eq_norm]
      refine (Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hdiff i x)
        (fun x _ => hspeed i x) convex_univ (mem_univ _) (mem_univ _)).trans ?_
      rw [Real.norm_eq_abs, show ((j : ℝ) + 1) * h - j * h = h by ring, abs_of_pos hhpos]
    have hx' := (dist_left_le_of_mem_segment hx).trans (hlen i a)
    have hy' := (dist_left_le_of_mem_segment hy).trans (hlen i' b)
    have hab := dist_triangle4 (f i (a * h) + d) x y (f i' (b * h) + d)
    rw [dist_add_right, dist_eq_norm (f i _), dist_comm (f i (a * h) + d) x] at hab
    have hch : 5 * (D * h) ≤ c := by
      have := (le_div_iff₀ (by positivity)).1 hhc
      linarith
    have ha := hlen i a
    have hb := hlen i' b
    rw [dist_comm] at ha hb
    linarith [mul_pos hD hhpos]

/-- The translated inscribed polygons of a braided link carry the braids that it represents. -/
theorem positiveMarkovEquiv_inscribed {L : Link (𝓡 3) R3 k} {h : ℝ} (hh : 0 < h) {d : R3}
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, IsWinding fun i t => (1 - s) • L i t + s • interp h 0 (L i) t)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ j : ℤ,
      0 < cross2 (L i (j * h) + s • d) (L i ((j + 1) * h) + s • d))
    {n : ℕ} {β : Braid.BraidGroup n} (hβ : L.RepresentsBraid β) {P : PolyLink k}
    {x : Σ N, Braid.BraidGroup N} (hx : Braid.Braids P x)
    (hP : (⋃ i, range fun t => interp h 0 (L i) t + d) = P.carrier) :
    Braid.PositiveMarkovEquiv ⟨n, β⟩ x := by
  have hk : 0 < k := hx.pos
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨v, C, σ, Φ, hv, hC₁, hΦ, hΦ0, hΦ1, hΦb⟩ := hβ
  obtain ⟨n, rfl⟩ : ∃ n₀, n = n₀ + 1 := by
    obtain ⟨f, hf⟩ := hC₁
    exact ⟨n - 1, by have := (f ⟨0, hk⟩).pos; omega⟩
  have hsmooth : ∀ K : Link (𝓡 3) R3 k, IsBraided K → IsWinding fun i => K i := fun K hK => by
    obtain ⟨M, hM⟩ := hK.exists_isWinding_interp
    simpa using hM M le_rfl 0 0 ⟨le_rfl, zero_le_one⟩
  have hint : ∀ s ∈ Icc (0 : ℝ) 1, IsWinding fun i t =>
      (1 - s) • L (σ i) t + s • interp h 0 (L (σ i)) t := fun s hs =>
    ⟨fun i => (hw s hs).continuous (σ i), fun i => (hw s hs).periodic (σ i),
      fun i => (hw s hs).chord_pos (σ i),
      fun i i' t t' e => ((hw s hs).injective _ _ t t' e).imp (σ.injective ·) id⟩
  have hint1 : IsWinding fun i => interp h 0 (L (σ i)) := by
    simpa using hint 1 ⟨zero_le_one, le_rfl⟩
  have hpoly : ∀ s ∈ Icc (0 : ℝ) 1, IsWinding fun i t => interp h 0 (L (σ i)) t + s • d :=
    fun s hs => hint1.interp_add hh _ fun i j => hpos s hs (σ i) j
  -- the chain of holonomies
  obtain ⟨m₁, g₁, hg₁⟩ := (hsmooth _ (hΦb 0)).exists_isHolonomyOf
  obtain ⟨m₂, g₂, hg₂⟩ := hint1.exists_isHolonomyOf
  have hp1 := hpoly 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨m₃, g₃, hg₃⟩ := hp1.exists_isHolonomyOf
  have hgC : IsHolonomyOf (fun i => C i) β := hv ▸ hC₁.isHolonomyOf
  have step₁ : PositiveMarkovEquiv ⟨m₁ + 1, g₁⟩ ⟨n + 1, β⟩ :=
    IsHolonomyOf.positiveMarkovEquiv_of_family (Γ := fun s i t => Φ s i t)
      (fun i => (Knot.Link.contMDiff_prod_iff_contDiff.1 (hΦ i)).continuous)
      (fun s _ => hsmooth _ (hΦb s)) hg₁ (by rwa [hΦ1])
  have step₂ : PositiveMarkovEquiv ⟨m₁ + 1, g₁⟩ ⟨m₂ + 1, g₂⟩ :=
    IsHolonomyOf.positiveMarkovEquiv_of_family
      (Γ := fun s i t => (1 - s) • L (σ i) t + s • interp h 0 (L (σ i)) t)
      (fun i => ((continuous_const.sub continuous_fst).smul
        ((L.contDiff (σ i)).continuous.comp continuous_snd)).add
        (continuous_fst.smul ((hint1.continuous i).comp continuous_snd))) hint
      (by rw [hΦ0] at hg₁
          have e : (fun i => (L.reindex σ) i) = fun i t => L (σ i) t := rfl
          rw [e] at hg₁
          simpa using hg₁) (by simpa using hg₂)
  have step₃ : PositiveMarkovEquiv ⟨m₂ + 1, g₂⟩ ⟨m₃ + 1, g₃⟩ :=
    IsHolonomyOf.positiveMarkovEquiv_of_family
      (Γ := fun s i t => interp h 0 (L (σ i)) t + s • d)
      (fun i => ((hint1.continuous i).comp continuous_snd).add
        (continuous_fst.smul continuous_const)) hpoly (by simpa using hg₂) hg₃
  have hcar : (⋃ i, range fun t => interp h 0 (L (σ i)) t + (1 : ℝ) • d) = P.carrier := by
    rw [σ.surjective.iUnion_comp (fun i => range fun t => interp h 0 (L i) t + (1 : ℝ) • d), ← hP]
    simp only [one_smul]
  obtain rfl := hx.unique (hg₃.braids hp1 hcar)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ step₁)
    (Relation.EqvGen.trans _ _ _ step₂ step₃)

/-- **Polygons along a transverse isotopy.**  A smooth family of transverse links whose two ends
are closed braids has a continuous family of embedded transverse polygonal links with short
edges and no vertex on the axis.  The end polygons are braided, and each of their braids is
positively Markov equivalent to every braid that the end of the family represents. -/
theorem exists_isotopy_polygons (F : ℝ → Link (𝓡 3) R3 k)
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hT : ∀ u, (F u).IsTransverse) (h0 : (F 0).IsClosedBraidAboutAxis)
    (h1 : (F 1).IsClosedBraidAboutAxis) :
    ∃ Q : ℝ → PolyLink k, ContFamily Q ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        (Q u).Embedded ∧ (Q u).Transverse ∧ (Q u).ShortEdges ∧ (Q u).OffAxis) ∧
      ∀ u, u = 0 ∨ u = 1 → (Q u).Braided ∧ ∀ {n : ℕ} (β : Braid.BraidGroup n)
        (x : Σ N, Braid.BraidGroup N), (F u).RepresentsBraid β → Braid.Braids (Q u) x →
          Braid.PositiveMarkovEquiv ⟨n, β⟩ x := by
  classical
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hG := isCurveFamily_of_isotopy F hF
  have hC : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2 := fun i =>
    Knot.Link.contMDiff_prod_iff_contDiff.1 (hF i)
  have hdiff : ∀ u i, Differentiable ℝ (F u i) := fun u i =>
    ((F u).contDiff i).differentiable (by simp)
  -- uniform bounds
  obtain ⟨D₀, hD₀, hspeed₀⟩ := hG.exists_speed_upper
  set D := D₀ + 1 with hD
  have hDpos : 0 < D := by positivity
  have hspeed : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ‖deriv (F u i) t‖ ≤ D := fun i u hu t =>
    (hspeed₀ i u hu t).trans (le_add_of_nonneg_right zero_le_one)
  have hpc : ∀ i, Continuous fun p : ℝ × ℝ => F p.1 i p.2 := fun i => hG.continuous i
  have hdc : ∀ i, Continuous fun p : ℝ × ℝ => deriv (F p.1 i) p.2 := fun i =>
    hG.continuous_deriv i
  have bound : ∀ (S : Set ℝ), IsCompact S → ∀ (e : R3), (∀ i u, u ∈ S → ∀ t,
      0 < ⟪deriv (F u i) t, quarterTurn (F u i t) + e⟫_ℝ) →
      ∃ m, 0 < m ∧ ∀ i, ∀ u ∈ S, ∀ t, m ≤ ⟪deriv (F u i) t, quarterTurn (F u i t) + e⟫_ℝ := by
    intro S hS e hpos
    have key : ∀ i, ∃ m, 0 < m ∧ ∀ u ∈ S, ∀ t,
        m ≤ ⟪deriv (F u i) t, quarterTurn (F u i t) + e⟫_ℝ := by
      intro i
      have hcont : Continuous fun p : ℝ × ℝ =>
          ⟪deriv (F p.1 i) p.2, quarterTurn (F p.1 i p.2) + e⟫_ℝ := by
        refine (hdc i).inner ?_
        unfold quarterTurn
        fun_prop (disch := exact hpc i)
      obtain ⟨m, hm, hle⟩ := Reidemeister.exists_pos_forall_le_of_continuousOn
        (hS.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))) hcont.continuousOn
        (fun p hp => hpos i p.1 hp.1 p.2)
      refine ⟨m, hm, fun u hu t => ?_⟩
      obtain ⟨j, hj⟩ := Reidemeister.exists_sub_int_mul_mem_Ico t
      have h := hle (u, t - j * (2 * π)) ⟨hu, Ico_subset_Icc_self hj⟩
      have e1 : F u i (t - j * (2 * π)) = F u i t := hG.sub_int_mul i u t j
      have e2 : deriv (F u i) (t - j * (2 * π)) = deriv (F u i) t := hG.deriv_sub_int_mul i u t j
      simpa [e1, e2] using h
    choose m hm hle using key
    obtain ⟨m₀, hm₀, hm₀le⟩ := Reidemeister.exists_pos_forall_le_of_finite m hm
    exact ⟨m₀, hm₀, fun i u hu t => (hm₀le i).trans (hle i u hu t)⟩
  obtain ⟨μ, hμ, hrate⟩ := bound (Icc 0 1) isCompact_Icc (EuclideanSpace.single 2 1)
    fun i u _ t => standardContactForm_eq_inner (F u i t) _ ▸ hT u i t
  obtain ⟨α, hα, hang⟩ := bound {0, 1} ((Set.toFinite _).isCompact) 0 fun i u hu t => by
    rw [add_zero, inner_quarterTurn]
    rcases hu with rfl | rfl
    exacts [by linarith [h0 i t], by linarith [h1 i t]]
  obtain ⟨δ, hδ, hmod⟩ := hG.exists_deriv_modulus (ε := μ / 8) (by positivity)
  obtain ⟨c, hc, hsep⟩ := hG.exists_separation (δ := δ / 2) (half_pos hδ)
  obtain ⟨N₁, κ, hκ, hemb⟩ := hG.exists_isEmbedded_of_close
  -- the size of the edges
  set h₀ := min (min (δ / 4) (c / (5 * D))) (min (μ / (4 * D * D)) (α / (4 * D * D))) with hh₀
  have hh₀pos : 0 < h₀ := by positivity
  -- polygons inscribed in the links braid isotopic to the two ends
  have hfine : ∀ L : Link (𝓡 3) R3 k, IsBraided L → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      ∀ u ∈ Icc (0 : ℝ) 1, IsWinding fun i t =>
        (1 - u) • L i t + u • interp (2 * π / N) 0 (L i) t :=
    fun L hL => hL.exists_isWinding_interp.imp fun M hM N hN => hM N hN 0
  obtain ⟨M₀, hM₀⟩ := hfine (F 0) h0
  obtain ⟨M₁, hM₁⟩ := hfine (F 1) h1
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * π / h₀)
  set N := N₁ + N₂ + M₀ + M₁ + 3 with hN
  have hN3 : 3 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < N := by positivity
  set h := 2 * π / N with hh
  have hhpos : 0 < h := by positivity
  have hhle : h ≤ h₀ := by
    rw [hh, div_le_iff₀ hNpos]
    rw [div_lt_iff₀ hh₀pos] at hN₂
    have : (N₂ : ℝ) ≤ N := by exact_mod_cast (show N₂ ≤ N by omega)
    nlinarith
  have hhδ : h ≤ δ / 4 := hhle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhc : h ≤ c / (5 * D) := hhle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hhμ : h ≤ μ / (4 * D * D) := hhle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhα : h ≤ α / (4 * D * D) := hhle.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the translation
  set ε := min (κ * h / 2) (min (μ / (8 * D)) (α / (8 * D))) with hε
  obtain ⟨z, hz, hzout⟩ := exists_small_notMem_range_curves
    (fun (p : Fin k × Fin N) (u : ℝ) =>
      (-F u p.1 ((p.2 : ℕ) * h) 0, -F u p.1 ((p.2 : ℕ) * h) 1))
    (fun p => by
      have hcd : ContDiff ℝ 1 fun u : ℝ => F u p.1 ((p.2 : ℕ) * h) :=
        ((hC p.1).of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
      exact ((EuclideanSpace.proj (0 : Fin 3)).contDiff.comp hcd).neg.prodMk
        ((EuclideanSpace.proj (1 : Fin 3)).contDiff.comp hcd).neg)
    (ε := ε) (by positivity)
  set d := horizontalShift z with hd
  have hdle : ‖d‖ ≤ 2 * ε := (norm_horizontalShift_le z).trans (by linarith)
  have hεκ : ε ≤ κ * h / 2 := min_le_left _ _
  have hdκ : ‖d‖ ≤ κ * h := by linarith
  set w : ℝ → Fin k × ZMod N → R3 := fun u p => inscribed N 0 (fun i => F u i) p + d with hw
  have hwint : ∀ u i (j : ℤ), w u (i, (j : ZMod N)) = F u i (j * h) + d := fun u i j => by
    simp only [hw]
    rw [inscribed_intCast (fun i => hG.periodic i u), zero_add]
  have hedge : ∀ u e, e ∈ (ofConfig (w u)).edges → ∃ (i : Fin k) (j : ℤ),
      e = (F u i (j * h) + d, F u i ((j + 1) * h) + d) := by
    rintro u e ⟨i, he⟩
    obtain ⟨q, rfl⟩ := mem_edgeList_ofConfig.1 he
    refine ⟨i, ((ZMod.val q : ℕ) : ℤ), ?_⟩
    have e1 : ((((ZMod.val q : ℕ) : ℤ)) : ZMod N) = q := by simp
    have e2 : cyclicNext (Fin k) N (i, q) = (i, ((((ZMod.val q : ℕ) : ℤ) + 1 : ℤ) : ZMod N)) := by
      simp [cyclicNext]
    refine Prod.ext ?_ ?_
    · show w u (i, q) = _
      rw [← hwint, e1]
    · show w u (cyclicNext (Fin k) N (i, q)) = _
      rw [e2, hwint]
      push_cast
      rfl
  have hgain : ∀ {d' : R3} (S : Set ℝ) (e : R3) (m : ℝ), S ⊆ Icc 0 1 → h ≤ m / (4 * D * D) →
      ε ≤ m / (8 * D) → ‖d'‖ ≤ 2 * ε →
      (∀ i, ∀ v ∈ S, ∀ t, m ≤ ⟪deriv (F v i) t, quarterTurn (F v i t) + e⟫_ℝ) →
      ∀ i, ∀ v ∈ S, ∀ j : ℤ, m / 2 * h ≤ ⟪(F v i ((j + 1) * h) + d') - (F v i (j * h) + d'),
        quarterTurn (F v i (j * h) + d') + e⟫_ℝ := by
    intro d' S e m hS hhm hεm hd' hm i v hv j
    rw [add_sub_add_right_eq_sub]
    refine le_of_eq_of_le (by ring) (mul_sub_le_inner_sub (hdiff v i) (c := m / 2)
      (a := j * h) (b := (j + 1) * h) (by linarith) fun τ hτ => ?_)
    have hlip : ‖F v i τ - F v i (j * h)‖ ≤ D * h := by
      refine (Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hdiff v i x)
        (fun x _ => hspeed i v (hS hv) x) convex_univ (mem_univ _) (mem_univ _)).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hτ.1)]
      exact mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hDpos.le
    have hclose : ‖(quarterTurn (F v i (j * h) + d') + e) - (quarterTurn (F v i τ) + e)‖ ≤
        D * h + 2 * ε := by
      rw [add_sub_add_right_eq_sub]
      refine (norm_quarterTurn_sub_le _ _).trans ?_
      rw [show F v i (j * h) + d' - F v i τ = d' - (F v i τ - F v i (j * h)) by abel]
      linarith [norm_sub_le d' (F v i τ - F v i (j * h))]
    refine le_trans ?_ (sub_le_inner_of_le (hm i v hv τ) hclose (hspeed i v (hS hv) τ))
    have e1 : D * (D * h) ≤ m / 4 := by
      calc D * (D * h) ≤ D * (D * (m / (4 * D * D))) := by gcongr
        _ = m / 4 := by field_simp
    have e2 : D * (2 * ε) ≤ m / 4 := by
      calc D * (2 * ε) ≤ D * (2 * (m / (8 * D))) := by gcongr
        _ = m / 4 := by field_simp; ring
    linarith
  have hinc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ j : ℤ,
      μ / 2 * h ≤ contactIncrement (F u i (j * h) + d) (F u i ((j + 1) * h) + d) := by
    intro u hu i j
    rw [← inner_sub_contactDir, contactDir]
    exact hgain (Icc 0 1) _ μ Subset.rfl hhμ ((min_le_right _ _).trans (min_le_left _ _))
      hdle hrate i u hu j
  have hcross : ∀ u : ℝ, u = 0 ∨ u = 1 → ∀ i, ∀ j : ℤ,
      0 < cross2 (F u i (j * h) + d) (F u i ((j + 1) * h) + d) := by
    intro u hu i j
    rw [← inner_quarterTurn_sub]
    have h := hgain {0, 1} 0 α
      (fun v hv => by rcases hv with rfl | rfl <;> simp) hhα
      ((min_le_right _ _).trans (min_le_right _ _)) hdle hang i u hu j
    rw [add_zero] at h
    exact lt_of_lt_of_le (by positivity) h
  have hE : ∀ u ∈ Icc (0 : ℝ) 1, (ofConfig (w u)).Embedded := fun u hu =>
    (embedded_ofConfig_iff hN3 _).2 (hemb N (by omega) u hu 0 _ fun p => by
      simp only [hw]
      rw [add_sub_cancel_left]
      exact hdκ)
  have htrans : ∀ u ∈ Icc (0 : ℝ) 1, (ofConfig (w u)).Transverse := fun u hu e he => by
    obtain ⟨i, j, rfl⟩ := hedge u e he
    exact lt_of_lt_of_le (by positivity) (hinc u hu i j)
  refine ⟨fun u => ofConfig (w u), fun i => ⟨fun u u' => by simp [ofConfig, ofVertices],
    fun j => ?_⟩, fun u hu => ?_, ?_⟩
  · by_cases hj : j < N
    · simp only [ofConfig, ofVertices, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj,
        dite_true, Option.getD_some]
      refine Continuous.add ?_ continuous_const
      exact (hpc _).comp (continuous_id.prodMk continuous_const)
    · simp only [ofConfig, ofVertices, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj,
        dite_false, Option.getD_none]
      exact continuous_const
  · refine ⟨hE u hu, htrans u hu, shortEdges_of_grid hDpos hμ (fun i => (F u).periodic i)
      (hdiff u) (fun i t => hspeed i u hu t) (fun i => hmod i u hu) (hsep u hu) hhδ hhc
      (show h = 2 * π / N from rfl) (hinc u hu) (hedge u), fun i v hv => ?_⟩
    · obtain ⟨q, hq⟩ := List.mem_ofFn.1 hv
      subst hq
      by_contra hax
      simp only [not_or, not_not] at hax
      obtain ⟨hax0, hax1⟩ := hax
      have e1 := hwint u i (q : ℕ)
      simp only [Int.cast_natCast] at e1
      simp only [e1, PiLp.add_apply, hd, horizontalShift_apply] at hax0 hax1
      exact hzout (i, q) ⟨u, Prod.ext (by simp only; linarith) (by simp only; linarith)⟩
  -- the braids of the ends
  intro u hu
  have huI : u ∈ Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> simp
  refine ⟨⟨hE u huI, fun e he => ?_, htrans u huI⟩, fun {n} β x hβ hx => ?_⟩
  · obtain ⟨i, j, rfl⟩ := hedge u e he
    exact hcross u hu i j
  refine positiveMarkovEquiv_inscribed (d := d) hhpos ?_ (fun s hs i j => ?_) hβ hx ?_
  · intro s hs
    rcases hu with rfl | rfl
    exacts [hM₀ N (by omega) s hs, hM₁ N (by omega) s hs]
  · -- positivity of the partly translated edges
    rw [← inner_quarterTurn_sub]
    have h := hgain (d' := s • d) {0, 1} 0 α
      (fun v hv => by rcases hv with rfl | rfl <;> simp) hhα
      ((min_le_right _ _).trans (min_le_right _ _))
      (by rw [norm_smul, Real.norm_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hdle) hang i u hu j
    rw [add_zero] at h
    exact lt_of_lt_of_le (by positivity) h
  rw [carrier_eq_iUnion_componentCarrier]
  refine iUnion_congr fun i => ?_
  rw [← range_polyCurve_ofConfig]
  have hper' : ∀ i, Function.Periodic (fun t => F u i t + d) (2 * π) := fun i t => by
    simp only [(F u).periodic i t]
  have hwc : w u = inscribed N 0 fun i t => F u i t + d := rfl
  refine congrArg range (funext fun t => ?_)
  rw [hwc, polyCurve_inscribed hper', zero_add, interp_add_const (by positivity), hh]
  congr 2
  field_simp

end Knot.Link
