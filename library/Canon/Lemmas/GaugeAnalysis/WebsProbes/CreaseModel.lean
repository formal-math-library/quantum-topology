/-
A crease is no point of a foam.
-/
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Data.Fin.Tuple.Sort
import Canon.InstantonFloer.Webs.Foam

/-!
# A crease has no model of a foam

The derivative of a change between two conical models of a set at one point carries one cone into
the other.  So two half-planes meeting at an angle are a model neither of a smooth surface, nor of
three half-planes at a seam, of which no two coincide, nor of a tetrahedral point, whose six
sectors meet only in their common edges.

* `GaugeAnalysis.WebsProbes.exists_linear_of_models`: the derivative of a change between two models.
* `GaugeAnalysis.WebsProbes.not_hasFoamModel_crease`: no model of a foam fits at a crease.
-/

noncomputable section

namespace GaugeAnalysis.WebsProbes

open Set Filter InstantonWeb
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A change between two conical models of one set at one point has an invertible derivative,
which carries the one cone into the other when that is closed; its inverse carries the other
cone into each closed cone containing the first. -/
theorem exists_linear_of_models {X S S' : Set E} {p : E} (h : HasLocalModel X p S)
    (h' : HasLocalModel X p S') (hS : IsClosed S) (hSc : ∀ r : ℝ, 0 < r → ∀ v ∈ S, r • v ∈ S)
    (hSc' : ∀ r : ℝ, 0 < r → ∀ v ∈ S', r • v ∈ S') :
    ∃ L L' : E →L[ℝ] E, (∀ v, L' (L v) = v) ∧ MapsTo L S' S ∧
      ∀ W : Set E, IsClosed W → (∀ r : ℝ, 0 < r → ∀ v ∈ W, r • v ∈ W) → S' ⊆ W → MapsTo L' S W := by
  obtain ⟨φ, hp, h0, hφ, hφ', hm⟩ := h
  obtain ⟨ψ, hq, k0, hψ, hψ', hn⟩ := h'
  have key : ∀ φ ψ : OpenPartialHomeomorph E E, p ∈ φ.source → φ p = 0 →
      ContDiffOn ℝ ∞ φ φ.source → p ∈ ψ.source → ψ p = 0 → ContDiffOn ℝ ∞ ψ.symm ψ.target →
      DifferentiableAt ℝ (fun v => φ (ψ.symm v)) 0 := by
    intro φ ψ hp h0 hφ hq k0 hψ'
    have ht : (0 : E) ∈ ψ.target := k0 ▸ ψ.map_source hq
    have hs : ψ.symm 0 = p := k0 ▸ ψ.left_inv hq
    refine DifferentiableAt.comp (g := φ) (f := ψ.symm) 0 ?_ ?_
    · rw [hs]
      exact (hφ.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hp)
    · exact (hψ'.differentiableOn (by simp)).differentiableAt (ψ.open_target.mem_nhds ht)
  have hd := key φ ψ hp h0 hφ hq k0 hψ'
  set L := fderiv ℝ (fun v => φ (ψ.symm v)) 0
  set L' := fderiv ℝ (fun v => ψ (φ.symm v)) 0
  have hmaps : ∀ (φ ψ : OpenPartialHomeomorph E E) (S S' : Set E), p ∈ φ.source → φ p = 0 →
      (∀ x ∈ φ.source, x ∈ X → φ x ∈ S) → p ∈ ψ.source → ψ p = 0 →
      (∀ x ∈ ψ.source, x ∈ X ↔ ψ x ∈ S') → DifferentiableAt ℝ (fun v => φ (ψ.symm v)) 0 →
      IsClosed S → (∀ r : ℝ, 0 < r → ∀ v ∈ S, r • v ∈ S) →
      (∀ r : ℝ, 0 < r → ∀ v ∈ S', r • v ∈ S') →
      MapsTo (fderiv ℝ (fun v => φ (ψ.symm v)) 0) S' S := by
    intro φ ψ S S' hp h0 hm hq k0 hn hd hS hSc hSc' v hv
    have ht : (0 : E) ∈ ψ.target := k0 ▸ ψ.map_source hq
    have hs : ψ.symm 0 = p := k0 ▸ ψ.left_inv hq
    have h1 : HasDerivAt (fun t : ℝ => φ (ψ.symm (t • v))) (fderiv ℝ (fun v => φ (ψ.symm v)) 0 v) 0 := by
      have e : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have hF : HasFDerivAt (fun v => φ (ψ.symm v))
          (fderiv ℝ (fun v => φ (ψ.symm v)) 0) ((fun t : ℝ => t • v) 0) := by
        simpa using hd.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • v) 0 hF e
    have h2 := h1.tendsto_slope_zero_right
    simp only [zero_add, zero_smul, hs, h0, sub_zero] at h2
    refine hS.mem_of_tendsto h2 ?_
    have hc : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 (0 : E)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto' (by fun_prop) 0 0 (zero_smul ℝ v))
    have hsrc : ∀ᶠ w in 𝓝 (0 : E), w ∈ ψ.target ∧ ψ.symm w ∈ φ.source := by
      refine (ψ.open_target.eventually_mem ht).and ?_
      exact (ψ.continuousAt_symm ht).eventually_mem (φ.open_source.mem_nhds (hs.symm ▸ hp))
    filter_upwards [hc.eventually hsrc, self_mem_nhdsWithin] with t ⟨h3, h4⟩ (ht0 : 0 < t)
    refine hSc _ (inv_pos.2 ht0) _ (hm _ h4 ((hn _ (ψ.map_target h3)).2 ?_))
    rw [ψ.right_inv h3]
    exact hSc' t ht0 v hv
  refine ⟨L, L', fun v => ?_, hmaps φ ψ S S' hp h0 (fun x hx => (hm x hx).1) hq k0 hn hd hS hSc hSc',
    fun W hW hWc hsub => hmaps ψ φ W S hq k0 (fun x hx h => hsub ((hn x hx).1 h)) hp h0 hm
      (key ψ φ hq k0 hψ hp h0 hφ') hW hWc hSc⟩
  have hL : HasFDerivAt (fun v => φ (ψ.symm v)) L 0 := hd.hasFDerivAt
  have hL' : HasFDerivAt (fun v => ψ (φ.symm v)) L' 0 :=
    (key ψ φ hq k0 hψ hp h0 hφ').hasFDerivAt
  have ht : (0 : E) ∈ ψ.target := k0 ▸ ψ.map_source hq
  have hs : ψ.symm 0 = p := k0 ▸ ψ.left_inv hq
  have e : (fun w => ψ (φ.symm (φ (ψ.symm w)))) =ᶠ[𝓝 0] id := by
    filter_upwards [ψ.open_target.eventually_mem ht,
      (ψ.continuousAt_symm ht).eventually_mem (φ.open_source.mem_nhds (hs.symm ▸ hp))] with w h1 h2
    rw [φ.left_inv h2, ψ.right_inv h1, id]
  have hc : HasFDerivAt (fun w => ψ (φ.symm (φ (ψ.symm w)))) (L' ∘L L) 0 := by
    refine HasFDerivAt.comp (g := fun v => ψ (φ.symm v)) (f := fun w => φ (ψ.symm w)) 0 ?_ hL
    rw [hs, h0]
    exact hL'
  exact congrArg (fun A : E →L[ℝ] E => A v)
    ((hc.congr_of_eventuallyEq e.symm).unique (hasFDerivAt_id (0 : E)))

/-- Two half-axes at a right angle. -/
def cornerSet : Set Space :=
  {x | x 2 = 0 ∧ ((x 1 = 0 ∧ 0 ≤ x 0) ∨ (x 0 = 0 ∧ 0 ≤ x 1))}

/-- Among four points of a closed half-plane on different rays one is a non-negative combination
of two others. -/
theorem exists_between (p c : Fin 4 → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h0 : ∀ i, p i ≠ 0 ∨ c i ≠ 0)
    (hne : ∀ i j, i ≠ j → ∀ r : ℝ, 0 ≤ r → ¬ (p i = r * p j ∧ c i = r * c j)) :
    ∃ a b e : Fin 4, a ≠ b ∧ e ≠ b ∧ a ≠ e ∧ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
      p b = s * p a + t * p e ∧ c b = s * c a + t * c e := by
  have hN : ∀ i, 0 < |p i| + c i := fun i => by
    rcases h0 i with h | h
    · linarith [abs_pos.2 h, hc i]
    · linarith [(lt_of_le_of_ne (hc i) (Ne.symm h)), abs_nonneg (p i)]
  -- the place of a ray on the segments from `(-1, 0)` through `(0, 1)` to `(1, 0)`
  set k : Fin 4 → ℝ := fun i => p i / (|p i| + c i)
  have hk : ∀ i, |k i| ≤ 1 := fun i => by
    simp only [k, abs_div, abs_of_pos (hN i), div_le_one (hN i)]
    linarith [hc i]
  have hp' : ∀ i, p i = (|p i| + c i) * k i := fun i => by
    simp only [k]
    field_simp [(hN i).ne']
  have hc' : ∀ i, c i = (|p i| + c i) * (1 - |k i|) := fun i => by
    simp only [k, abs_div, abs_of_pos (hN i)]
    field_simp [(hN i).ne']
    ring
  have hinj : Function.Injective k := fun i j e => by_contra fun hij => by
    refine hne i j hij ((|p i| + c i) / (|p j| + c j)) (div_nonneg (hN i).le (hN j).le) ⟨?_, ?_⟩
    · calc p i = (|p i| + c i) * k j := e ▸ hp' i
        _ = (|p i| + c i) / (|p j| + c j) * ((|p j| + c j) * k j) := by
          field_simp [(hN j).ne']
        _ = (|p i| + c i) / (|p j| + c j) * p j := congrArg _ (hp' j).symm
    · calc c i = (|p i| + c i) * (1 - |k j|) := e ▸ hc' i
        _ = (|p i| + c i) / (|p j| + c j) * ((|p j| + c j) * (1 - |k j|)) := by
          field_simp [(hN j).ne']
        _ = (|p i| + c i) / (|p j| + c j) * c j := congrArg _ (hc' j).symm
  set σ := Tuple.sort k
  have hm : StrictMono (k ∘ σ) :=
    (Tuple.monotone_sort k).strictMono_of_injective (hinj.comp σ.injective)
  have hD : ∀ i j : Fin 4, k i < k j → k j < 1 → p i * c j < c i * p j := fun i j hij h1 => by
    have : k i * (1 - |k j|) < (1 - |k i|) * k j := by
      have := hk i
      rcases abs_cases (k i) with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases abs_cases (k j) with ⟨e', h'⟩ | ⟨e', h'⟩ <;>
        rw [e] at this ⊢ <;> rw [e'] <;> nlinarith
    calc p i * c j = (|p i| + c i) * (|p j| + c j) * (k i * (1 - |k j|)) := by
          linear_combination c j * hp' i + (|p i| + c i) * k i * hc' j
      _ < (|p i| + c i) * (|p j| + c j) * ((1 - |k i|) * k j) :=
          mul_lt_mul_of_pos_left this (mul_pos (hN i) (hN j))
      _ = c i * p j := by
          linear_combination -p j * hc' i - (|p i| + c i) * (1 - |k i|) * hp' j
  have h23 : k (σ 2) < 1 :=
    lt_of_lt_of_le (hm (by decide : (2 : Fin 4) < 3)) (le_of_abs_le (hk _))
  have h12 : k (σ 1) < k (σ 2) := hm (by decide)
  have h01 : k (σ 0) < k (σ 1) := hm (by decide)
  have a1 := hD _ _ h01 (h12.trans h23)
  have a2 := hD _ _ h12 h23
  have a3 := hD _ _ (h01.trans h12) h23
  set D := c (σ 0) * p (σ 2) - p (σ 0) * c (σ 2) with hDdef
  have hDpos : 0 < D := by linarith
  refine ⟨σ 0, σ 1, σ 2, σ.injective.ne (by decide), σ.injective.ne (by decide),
    σ.injective.ne (by decide), (c (σ 1) * p (σ 2) - p (σ 1) * c (σ 2)) / D,
    (c (σ 0) * p (σ 1) - p (σ 0) * c (σ 1)) / D, div_nonneg (by linarith) hDpos.le,
    div_nonneg (by linarith) hDpos.le, ?_, ?_⟩ <;>
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hDpos.ne', hDdef]
    ring

/-- A plane in space-time with a crease along the time axis. -/
def creasePlane : Set SpaceTime := {q | q.2 ∈ cornerSet}

/-- The creased plane is closed. -/
theorem isClosed_creasePlane : IsClosed creasePlane := by
  have hc : ∀ k : Fin 3, Continuous fun x : Space => x k := fun k => PiLp.continuous_apply 2 _ k
  exact ((isClosed_eq (hc 2) continuous_const).inter
      (((isClosed_eq (hc 1) continuous_const).inter (isClosed_le continuous_const (hc 0))).union
        ((isClosed_eq (hc 0) continuous_const).inter (isClosed_le continuous_const (hc 1))))).preimage
    continuous_snd

/-- It is a cone. -/
theorem smul_mem_creasePlane (r : ℝ) (hr : 0 < r) (q : SpaceTime) (hq : q ∈ creasePlane) :
    r • q ∈ creasePlane :=
  ⟨by simp [hq.1], hq.2.imp (fun h => ⟨by simp [h.1], by simpa using mul_nonneg hr.le h.2⟩)
    (fun h => ⟨by simp [h.1], by simpa using mul_nonneg hr.le h.2⟩)⟩

/-- Both a point and its opposite lie in the creased plane only on the time axis. -/
theorem eq_time_of_mem_creasePlane {q : SpaceTime} (h : q ∈ creasePlane) (h' : -q ∈ creasePlane) :
    q.2 = 0 := by
  have a := h'.1
  rcases h.2 with ⟨b, c⟩ | ⟨b, c⟩ <;> rcases h'.2 with ⟨b', c'⟩ | ⟨b', c'⟩ <;>
    simp at b' c' <;>
    · ext k
      fin_cases k <;> simp <;> linarith [h.1]

/-- A set is modelled at the origin on itself. -/
theorem hasLocalModel_self (X : Set SpaceTime) : HasLocalModel X 0 X :=
  ⟨OpenPartialHomeomorph.refl SpaceTime, mem_univ _, rfl, contDiffOn_id, contDiffOn_id,
    fun _ _ => Iff.rfl⟩

/-- At a crease a surface has no model of a foam: of the three half-planes at a seam no two
coincide. -/
theorem not_hasFoamModel_crease : ¬ HasFoamModel creasePlane (0 : SpaceTime) := by
  rintro (h | ⟨d, hd, hne, h⟩ | ⟨v, mid, hv, h⟩)
  · obtain ⟨L, L', hL, hmap, -⟩ := exists_linear_of_models (hasLocalModel_self creasePlane) h
      isClosed_creasePlane smul_mem_creasePlane (fun r _ q hq => ⟨by simp [hq.1], by simp [hq.2]⟩)
    have key : ∀ q : SpaceTime, q ∈ facetModel → (L q).2 = 0 := fun q hq =>
      eq_time_of_mem_creasePlane (hmap hq)
        (by rw [← map_neg]; exact hmap ⟨by simp [hq.1], by simp [hq.2]⟩)
    set e : SpaceTime := (1, 0)
    set f : SpaceTime := (0, EuclideanSpace.single 0 1)
    have he := key e ⟨by simp [e], by simp [e]⟩
    have hf := key f ⟨by simp [f], by simp [f]⟩
    have h1 : L ((L f).1 • e - (L e).1 • f) = 0 := by
      rw [map_sub, map_smul, map_smul]
      exact Prod.ext (by simp [mul_comm]) (by simp [he, hf])
    have h2 := congrArg L' h1
    rw [hL, map_zero] at h2
    have h3 := congrArg (fun q : SpaceTime => q.2 0) h2
    simp [e, f] at h3
    have h4 : L e = 0 := Prod.ext h3 he
    have h5 := congrArg L' h4
    rw [hL, map_zero] at h5
    simpa [e] using congrArg Prod.fst h5
  · obtain ⟨L, L', hL, hmap, -⟩ := exists_linear_of_models (hasLocalModel_self creasePlane) h
      isClosed_creasePlane smul_mem_creasePlane
      (fun r hr q ⟨i, t, ht, e⟩ => ⟨i, r * t, mul_nonneg hr.le ht, by simp [e, smul_smul]⟩)
    set e : SpaceTime := (1, 0)
    have hmem : ∀ r : ℝ, r • e ∈ seamModel d := fun r => ⟨0, 0, le_rfl, by simp [e]⟩
    have he : (L e).2 = 0 := eq_time_of_mem_creasePlane
      (hmap (by simpa using hmem 1)) (by rw [← map_neg]; exact hmap (by simpa using hmem (-1)))
    have ha : (L e).1 ≠ 0 := fun h0 => by
      have := congrArg L' (Prod.ext h0 he : L e = 0)
      rw [hL, map_zero] at this
      simpa [e] using congrArg Prod.fst this
    set w : Fin 3 → SpaceTime := fun i => L (0, d i)
    have hw : ∀ i, w i ∈ creasePlane := fun i => hmap ⟨i, 1, zero_le_one, by simp⟩
    -- off the time axis the images of two directions in one half-plane are proportional
    have key : ∀ i j, i ≠ j → ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → (0 < α ∨ 0 < β) →
        ((α • w j).2 = (β • w i).2) → False := by
      intro i j hij α β hα hβ hpos e2
      have h1 : L ((α • ((0 : ℝ), d j) - β • ((0 : ℝ), d i)) -
          (((α • w j).1 - (β • w i).1) / (L e).1) • e) = 0 := by
        rw [map_sub, map_sub, map_smul, map_smul, map_smul]
        refine Prod.ext ?_ ?_
        · simp [w, div_mul_cancel₀ _ ha]
        · simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_zero, he, smul_zero, sub_zero]
          exact sub_eq_zero.2 (by simpa using e2)
      have h2 := congrArg (fun q => (L' q).2) h1
      simp only [hL, map_zero, e, Prod.snd_sub, Prod.smul_snd, smul_zero, sub_zero,
        Prod.snd_zero, sub_eq_zero] at h2
      rcases hpos with hp | hp
      · rcases hβ.eq_or_lt with rfl | hb
        · simp [hp.ne', hd j] at h2
        · exact hne i j hij (Or.inr (Or.inr ⟨β, α, hb, hp, h2.symm⟩))
      · rcases hα.eq_or_lt with rfl | hb
        · exact smul_ne_zero hp.ne' (hd i) (by simpa using h2.symm)
        · exact hne i j hij (Or.inr (Or.inr ⟨β, α, hp, hb, h2.symm⟩))
    obtain ⟨i, j, hij, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i => decide ((w i).2 1 = 0 ∧ 0 ≤ (w i).2 0)) (by simp)
    simp only [decide_eq_decide] at hsame
    by_cases hA : (w i).2 1 = 0 ∧ 0 ≤ (w i).2 0
    · obtain ⟨i1, i0⟩ := hA
      obtain ⟨j1, j0⟩ := hsame.1 ⟨i1, i0⟩
      rcases i0.eq_or_lt with i0 | i0
      · refine key i j hij 0 1 le_rfl zero_le_one (Or.inr one_pos) ?_
        ext k
        fin_cases k <;> simp [← i0, i1, (hw i).1]
      · refine key i j hij ((w i).2 0) ((w j).2 0) i0.le j0 (Or.inl i0) ?_
        ext k
        fin_cases k <;> simp [i1, j1, (hw i).1, (hw j).1, mul_comm]
    · have hi := (hw i).2.resolve_left hA
      have hj := (hw j).2.resolve_left fun h => hA (hsame.2 h)
      have hi0 : 0 < (w i).2 1 := hi.2.lt_of_ne fun e => hA ⟨e.symm, hi.1.ge⟩
      refine key i j hij ((w i).2 1) ((w j).2 1) hi0.le hj.2 (Or.inl hi0) ?_
      ext k
      fin_cases k <;> simp [hi.1, hj.1, (hw i).1, (hw j).1, mul_comm]
  · obtain ⟨hv1, hinj, -, hsep⟩ := hv
    obtain ⟨L, L', hL, hmap, -⟩ := exists_linear_of_models (hasLocalModel_self creasePlane) h
      isClosed_creasePlane smul_mem_creasePlane (by
        rintro r hr q ⟨h1, j, k, hjk, s, t, u, hs, ht, hu, e⟩
        exact ⟨by simp [h1], j, k, hjk, r * s, r * t, r * u, by positivity, by positivity,
          by positivity, by simp [e, smul_smul]⟩)
    -- the sectors: a non-negative combination of two vertices lies over their arc
    have hsec : ∀ a e : Fin 4, a ≠ e → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        ∃ j k, j < k ∧ s • v a + t • v e ∈ arcSector (v j) (v k) (mid j k) ∧
          (j = a ∧ k = e ∨ j = e ∧ k = a) := by
      intro a e hae s t hs ht
      rcases hae.lt_or_gt with h | h
      · exact ⟨a, e, h, ⟨s, t, 0, hs, ht, le_rfl, by simp⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨e, a, h, ⟨t, s, 0, ht, hs, le_rfl, by rw [zero_smul, add_zero, add_comm]⟩,
          Or.inr ⟨rfl, rfl⟩⟩
    set w : Fin 4 → SpaceTime := fun i => L (0, v i)
    have hwT : ∀ a e : Fin 4, a ≠ e → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        s • w a + t • w e ∈ creasePlane := by
      intro a e hae s t hs ht
      obtain ⟨j, k, hjk, hm, -⟩ := hsec a e hae s t hs ht
      have : L (0, s • v a + t • v e) ∈ creasePlane := hmap ⟨rfl, j, k, hjk, hm⟩
      convert this using 1
      simp only [w, ← map_smul, ← map_add]
      simp
    have hw : ∀ i, w i ∈ creasePlane := fun i => by
      simpa using hwT i (i + 1) (by decide +revert) 1 0 zero_le_one le_rfl
    -- all four images lie in one of the two half-planes
    have hside : (∀ i, (w i).2 1 = 0 ∧ 0 ≤ (w i).2 0) ∨ ∀ i, (w i).2 0 = 0 ∧ 0 ≤ (w i).2 1 := by
      by_contra! hno
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hno
      have hA := (hw a).2.resolve_left fun h => (ha h.1).not_ge h.2
      have hB := (hw b).2.resolve_right fun h => (hb h.1).not_ge h.2
      have ha1 : 0 < (w a).2 1 := hA.2.lt_of_ne fun e => (ha e.symm).not_ge hA.1.ge
      have hb0 : 0 < (w b).2 0 := hB.2.lt_of_ne fun e => (hb e.symm).not_ge hB.1.ge
      have hab : a ≠ b := fun e => ha1.ne' (e ▸ hB.1)
      rcases (hwT a b hab 1 1 zero_le_one zero_le_one).2 with h | h <;>
        simp [hA.1, hB.1] at h <;> linarith [h.1]
    obtain ⟨m, m', hmm, hall⟩ : ∃ m m' : Fin 3, (m = 0 ∧ m' = 1 ∨ m = 1 ∧ m' = 0) ∧
        ∀ i, (w i).2 m' = 0 ∧ 0 ≤ (w i).2 m := by
      rcases hside with h | h
      · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, h⟩
      · exact ⟨1, 0, Or.inr ⟨rfl, rfl⟩, h⟩
    have hext : ∀ x y : SpaceTime, x.1 = y.1 → x.2 m = y.2 m → x.2 m' = 0 → y.2 m' = 0 →
        x.2 2 = 0 → y.2 2 = 0 → x = y := by
      intro x y h1 h2 h3 h4 h5 h6
      refine Prod.ext h1 ?_
      ext k
      rcases hmm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp [h2, h3, h4, h5, h6]
    have hback : ∀ i, L' (w i) = (0, v i) := fun i => hL _
    obtain ⟨a, b, e, hab, heb, hae, s, t, hs, ht, hp, hcb⟩ := exists_between (fun i => (w i).1)
      (fun i => (w i).2 m) (fun i => (hall i).2) (fun i => by
        by_contra! h0
        have := congrArg L' (hext (w i) 0 h0.1 h0.2 (hall i).1 rfl (hw i).1 rfl)
        simp [hback] at this
        simpa [this] using hv1 i)
      (fun i j hij r hr hpq => hij (hinj (by
        have := congrArg L' (hext (w i) (r • w j) (by simpa using hpq.1) (by simpa using hpq.2)
          (hall i).1 (by simp [(hall j).1]) (hw i).1 (by simp [(hw j).1]))
        simp [hback] at this
        have hn := congrArg norm this
        rw [norm_smul, hv1, hv1, Real.norm_of_nonneg hr, mul_one] at hn
        simpa [← hn] using this)))
    have hb : v b = s • v a + t • v e := by
      have := congrArg L' (hext (w b) (s • w a + t • w e) (by simpa using hp) (by simpa using hcb)
        (hall b).1 (by simp [(hall a).1, (hall e).1]) (hw b).1 (by simp [(hw a).1, (hw e).1]))
      simpa [hback] using this
    obtain ⟨j, k, hjk, hm, hor⟩ := hsec a e hae s t hs ht
    obtain ⟨j', k', hjk', hm', hor'⟩ := hsec a b hab 0 1 le_rfl zero_le_one
    rw [← hb] at hm
    rw [zero_smul, one_smul, zero_add] at hm'
    have hne' : (j, k) ≠ (j', k') := by
      intro h
      simp only [Prod.mk.injEq] at h
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hor' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    have hx := (hsep j k j' k' hjk hjk' hne' (v b) ⟨hm, hm'⟩ (hv1 b)).1
    simp only [mem_insert_iff, mem_singleton_iff, hinj.eq_iff] at hx
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx with h3 | h3 <;> omega

end GaugeAnalysis.WebsProbes

end
