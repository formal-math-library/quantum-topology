import Canon.Lemmas.Hecke.SegmentSqueeze
import Canon.Lemmas.Hecke.VerticalStacking

/-!
# Vertical ribbon graphs are isotopic

Two vertical ribbon graphs on one framed set of points differ in the widths of their bands only.
Squeezing the bands of the first to a width that fits into both, then stretching them to the
widths of the second, is an isotopy through vertical ribbon graphs.

* `Homfly.SpecialRibbonGraph.IsVertical.exists_width`: the widths of the bands.
* `Homfly.SpecialRibbonGraph.IsVertical.exists_rescaled`: a plane homeomorphism linear on the
  segments under the bands carries a vertical graph to a vertical graph.
* `Homfly.SpecialRibbonGraph.isotopic_of_isVertical`: two vertical graphs are isotopic.
-/

open Set unitInterval

namespace Homfly

namespace FramedPoints

variable (ℓ : FramedPoints)

/-- The point over the segment of width `w p` at `p`, at the parameters `t` and `s`. -/
noncomputable def bandPoint (w : ℓ.points → ℝ) (p : ℓ.points) (t s : I) : ℂ × ℝ :=
  ((p : ℂ) + ((((s : ℝ) - 1 / 2) * w p : ℝ) : ℂ) * (ℓ.direction p : ℂ),
    if ℓ.sign p = 1 then (t : ℝ) else 1 - t)

/-- The flags of vertical bands of widths `w`. -/
noncomputable def bandFlags (w : ℓ.points → ℝ) : Set ((I → ℂ × ℝ) × Bool) :=
  {q | ∃ p, ∃ t s : C(I, I), Monotone t ∧ Monotone s ∧
    q = (fun u => ℓ.bandPoint w p (t u) (s u), false)}

/-- Every point of a segment is a point of its band. -/
theorem exists_bandPoint_eq {w : ℓ.points → ℝ} (p : ℓ.points) (hw : 0 < w p) {x : ℝ}
    (hx : |x| ≤ w p / 2) (t : I) :
    ∃ s, ℓ.bandPoint w p t s =
      ((p : ℂ) + x * (ℓ.direction p : ℂ), if ℓ.sign p = 1 then (t : ℝ) else 1 - t) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  refine ⟨⟨x / w p + 1 / 2, ?_, ?_⟩, ?_⟩
  · have : -(1 / 2) ≤ x / w p := (le_div_iff₀ hw).2 (by linarith)
    linarith
  · have : x / w p ≤ 1 / 2 := (div_le_iff₀ hw).2 (by linarith)
    linarith
  · simp [bandPoint, div_mul_cancel₀ _ hw.ne']

end FramedPoints

namespace SpecialRibbonGraph

variable {N : ℕ} {ℓ : FramedPoints}

namespace IsVertical

variable {R : SpecialRibbonGraph N ℓ ℓ}

/-- The bands of a vertical graph correspond to the points, with positive widths. -/
theorem exists_width (hR : R.IsVertical) :
    ∃ (β : Fin R.bands ≃ ℓ.points) (w : ℓ.points → ℝ), (∀ p, 0 < w p) ∧
      ∀ b t s, R.toFun (.inl (b, t, s)) = ℓ.bandPoint w (β b) t s := by
  obtain ⟨-, hc, hb⟩ := hR
  choose β w hw hf using hb
  let half : I := ⟨1 / 2, by norm_num⟩
  have hend : ∀ b e, R.attach (b, e) = .inl (.inl (β b)) ∨
      R.attach (b, e) = .inl (.inr (β b)) := by
    intro b e
    have hs := R.attach_spec b e
    cases hq : R.attach (b, e) with
    | inr q => exact absurd q.1.2 (by omega)
    | inl q =>
      rcases q with q | q <;> rw [hq] at hs <;> obtain ⟨-, v, -, hv⟩ := hs <;>
        have h := hv half <;> rw [hf] at h <;> simp [half] at h <;>
        simp [h.1]
  have inj : Function.Injective β := by
    intro b b' h
    by_contra hne
    rcases hend b false with h1 | h1 <;> rcases hend b true with h2 | h2 <;>
      rcases hend b' false with h3 | h3 <;> rw [← h] at h3 <;>
      first
        | exact Bool.noConfusion (Prod.ext_iff.1 (R.attach.injective (h1.trans h2.symm))).2
        | exact hne (Prod.ext_iff.1 (R.attach.injective (h1.trans h3.symm))).1
        | exact hne (Prod.ext_iff.1 (R.attach.injective (h2.trans h3.symm))).1
  have surj : Function.Surjective β := by
    intro p
    obtain ⟨⟨b, e⟩, h⟩ := R.attach.surjective (.inl (.inl p))
    refine ⟨b, ?_⟩
    rcases hend b e with h' | h' <;> rw [h] at h' <;> simp at h'
    exact h'.symm
  let e := Equiv.ofBijective β ⟨inj, surj⟩
  refine ⟨e, fun p => w (e.symm p), fun p => hw _, fun b t s => ?_⟩
  rw [hf]
  show _ = ℓ.bandPoint (fun p => w (e.symm p)) (β b) t s
  simp [FramedPoints.bandPoint, show e.symm (β b) = b from e.symm_apply_apply b]

variable {β : Fin R.bands ≃ ℓ.points} {w : ℓ.points → ℝ}

/-- The flags of a vertical graph are the flags of its bands. -/
theorem flags_eq (hR : R.IsVertical)
    (hf : ∀ b t s, R.toFun (.inl (b, t, s)) = ℓ.bandPoint w (β b) t s) :
    R.flags = ℓ.bandFlags w := by
  ext q
  simp only [hR.mem_flags_iff, FramedPoints.bandFlags, mem_ofPred_eq, hf]
  exact β.exists_congr fun b => Iff.rfl

/-- The segments under the bands are pairwise disjoint. -/
theorem segments_disjoint (hR : R.IsVertical) (hw : ∀ p, 0 < w p)
    (hf : ∀ b t s, R.toFun (.inl (b, t, s)) = ℓ.bandPoint w (β b) t s) (p q : ℓ.points)
    (x y : ℝ) (hx : |x| ≤ w p / 2) (hy : |y| ≤ w q / 2)
    (h : (p : ℂ) + x * (ℓ.direction p : ℂ) = q + y * (ℓ.direction q : ℂ)) : p = q := by
  let half : I := ⟨1 / 2, by norm_num⟩
  obtain ⟨s, hs⟩ := ℓ.exists_bandPoint_eq p (hw p) hx half
  obtain ⟨s', hs'⟩ := ℓ.exists_bandPoint_eq q (hw q) hy half
  have hall : ∀ z, z ∈ {z : (Fin R.bands × I × I) ⊕ (Fin R.annuli × Circle × I) ⊕
      (Fin R.coupons × I × I) | ∀ b e s, z = .inl (b, if e then 1 else 0, s) →
        (R.attach (b, e)).isLeft} := by
    intro z b e s _
    cases hq : R.attach (b, e) with
    | inl _ => rfl
    | inr c => exact absurd c.1.2 (by have := hR.2.1; omega)
  have he : R.toFun (.inl (β.symm p, half, s)) = R.toFun (.inl (β.symm q, half, s')) := by
    rw [hf, hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hs, hs', h]
    congr 1
    norm_num [half]
  have := R.injOn (hall _) (hall _) he
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact β.symm.injective this.1

/-- The segments under the bands lie in the open unit disc. -/
theorem segment_norm_lt_one (hw : ∀ p, 0 < w p)
    (hf : ∀ b t s, R.toFun (.inl (b, t, s)) = ℓ.bandPoint w (β b) t s) (p : ℓ.points)
    {x : ℝ} (hx : |x| ≤ w p / 2) : ‖(p : ℂ) + x * (ℓ.direction p : ℂ)‖ < 1 := by
  obtain ⟨s, hs⟩ := ℓ.exists_bandPoint_eq p (hw p) hx 0
  have := (R.mem (.inl (β.symm p, 0, s))).1
  rwa [hf, Equiv.apply_symm_apply, hs] at this

/-- A homeomorphism of the plane that is linear on the segments under the bands, and keeps them
in the disc, carries a vertical graph to a vertical graph. -/
theorem exists_rescaled (hR : R.IsVertical) (hw : ∀ p, 0 < w p)
    (hf : ∀ b t s, R.toFun (.inl (b, t, s)) = ℓ.bandPoint w (β b) t s) (e : ℂ ≃ₜ ℂ)
    (μ : ℓ.points → ℝ) (hμ : ∀ p, 0 < μ p)
    (he : ∀ (p : ℓ.points) (x : ℝ), |x| ≤ w p / 2 →
      e (p + x * (ℓ.direction p : ℂ)) = p + ((x * μ p : ℝ) : ℂ) * (ℓ.direction p : ℂ))
    (hd : ∀ (p : ℓ.points) (x : ℝ), |x| ≤ w p / 2 → ‖e (p + x * (ℓ.direction p : ℂ))‖ < 1) :
    ∃ R'' : SpecialRibbonGraph N ℓ ℓ,
      R''.flags = (fun q => (fun u => Prod.map e id (q.1 u), q.2)) '' R.flags ∧
      R''.flags = ℓ.bandFlags fun p => μ p * w p := by
  have hx : ∀ (p : ℓ.points) (s : I), |((s : ℝ) - 1 / 2) * w p| ≤ w p / 2 := fun p s => by
    have a : |(s : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    rw [abs_mul, abs_of_pos (hw p)]
    nlinarith [hw p]
  have hmap : ∀ b t s, Prod.map e id (R.toFun (.inl (b, t, s))) =
      ℓ.bandPoint (fun p => μ p * w p) (β b) t s := fun b t s => by
    rw [hf, FramedPoints.bandPoint, Prod.map_apply, he _ _ (hx _ _), FramedPoints.bandPoint, id]
    simp only [mul_assoc, mul_comm (μ (β b))]
  have einj : Function.Injective (Prod.map e (id : ℝ → ℝ)) :=
    e.injective.prodMap Function.injective_id
  let E : C(ℂ × ℝ, ℂ × ℝ) := ⟨Prod.map e id, by fun_prop⟩
  let R'' : SpecialRibbonGraph N ℓ ℓ :=
    { bands := R.bands
      annuli := R.annuli
      coupons := R.coupons
      toFun := E.comp R.toFun
      attach := R.attach
      attach_spec := by
        intro b u
        have hs := R.attach_spec b u
        have key : ∀ (q : ℓ.points) (v h : ℝ), (∀ s : I, R.toFun (.inl (b, if u then 1 else 0, s)) =
              ((q : ℂ) + ((((s : ℝ) - 1 / 2) * v : ℝ) : ℂ) * (ℓ.direction q : ℂ), h)) →
            ∃ v', 0 < v' ∧ ∀ s : I, E.comp R.toFun (.inl (b, if u then 1 else 0, s)) =
              ((q : ℂ) + ((((s : ℝ) - 1 / 2) * v' : ℝ) : ℂ) * (ℓ.direction q : ℂ), h) := by
          intro q v h hv
          have h0 := hv ⟨1 / 2, by norm_num⟩
          rw [hf] at h0
          simp [FramedPoints.bandPoint] at h0
          obtain rfl : β b = q := h0.1
          refine ⟨μ (β b) * w (β b), mul_pos (hμ _) (hw _), fun s => ?_⟩
          show Prod.map e id (R.toFun _) = _
          rw [hmap, FramedPoints.bandPoint, h0.2]
        cases hq : R.attach (b, u) with
        | inr c => exact absurd c.1.2 (by have := hR.2.1; omega)
        | inl q =>
          rcases q with q | q <;> rw [hq] at hs <;> obtain ⟨h1, v, -, hv⟩ := hs <;>
            exact ⟨h1, key q v _ hv⟩
      coupon_uniform := R.coupon_uniform
      injOn := einj.comp_injOn R.injOn
      mem := by
        rintro (⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, -⟩)
        · have hm := R.mem (.inl (b, t, s))
          refine ⟨?_, hm.2⟩
          show ‖e (R.toFun (.inl (b, t, s))).1‖ < 1
          rw [hf]
          exact hd _ _ (hx _ _)
        · exact absurd a.2 (by have := hR.1; omega)
        · exact absurd c.2 (by have := hR.2.1; omega)
      tame := by
        obtain ⟨⟨F, hF, hFi⟩, hG, -⟩ := R.tame
        refine ⟨⟨E.comp F, fun z => congrArg E (hF z), einj.comp_injOn hFi⟩, fun b => ?_,
          fun a => absurd a.2 (by have := hR.1; omega),
          fun c => absurd c.2 (by have := hR.2.1; omega)⟩
        obtain ⟨G, hG1, hG2⟩ := hG b
        exact ⟨E.comp G, fun t s => congrArg E (hG1 t s), einj.comp_injOn hG2⟩ }
  have hv : R''.IsVertical :=
    ⟨hR.1, hR.2.1, fun b => ⟨β b, μ (β b) * w (β b), mul_pos (hμ _) (hw _), fun t s => hmap b t s⟩⟩
  have hfl : R''.flags = ℓ.bandFlags fun p => μ p * w p :=
    IsVertical.flags_eq (R := R'') (β := β) hv fun b t s => hmap b t s
  refine ⟨R'', ?_, hfl⟩
  ext q
  simp only [hv.mem_flags_iff, mem_image, hR.mem_flags_iff]
  constructor
  · rintro ⟨b, t, s, ht, hs, rfl⟩
    exact ⟨_, ⟨b, t, s, ht, hs, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨b, t, s, ht, hs, rfl⟩, rfl⟩
    exact ⟨b, t, s, ht, hs, rfl⟩

end IsVertical

open SegmentSqueeze in
/-- Two vertical ribbon graphs on one framed set of points are isotopic. -/
theorem isotopic_of_isVertical {R R' : SpecialRibbonGraph N ℓ ℓ} (h : R.IsVertical)
    (h' : R'.IsVertical) : Isotopic R R' := by
  obtain ⟨β, w, hw, hf⟩ := h.exists_width
  obtain ⟨β', w', hw', hf'⟩ := h'.exists_width
  let a : ℓ.points → ℝ := fun p => w p / 2
  let a' : ℓ.points → ℝ := fun p => w' p / 2
  let m : ℓ.points → ℝ := fun p => min (a p) (a' p)
  have ha : ∀ p, 0 < a p := fun p => half_pos (hw p)
  have ha' : ∀ p, 0 < a' p := fun p => half_pos (hw' p)
  have hm : ∀ p, 0 < m p := fun p => lt_min (ha p) (ha' p)
  obtain ⟨ε, hε, hdisj⟩ := exists_thickness (fun p : ℓ.points => (p : ℂ)) ℓ.direction a ha
    fun p q x y hx hy he => h.segments_disjoint hw hf p q x y hx hy he
  obtain ⟨ε', hε', hdisj'⟩ := exists_thickness (fun p : ℓ.points => (p : ℂ)) ℓ.direction a' ha'
    fun p q x y hx hy he => h'.segments_disjoint hw' hf' p q x y hx hy he
  let f₁ := map (fun p : ℓ.points => (p : ℂ)) ℓ.direction ε a (fun p => a p + ε) fun p => m p - a p
  let f₂ := map (fun p : ℓ.points => (p : ℂ)) ℓ.direction ε' m (fun p => a' p + ε')
    fun p => a' p - m p
  have hL₁ : ∀ p, a p < a p + ε := fun p => lt_add_of_pos_right _ hε
  have hL₂ : ∀ p, m p < a' p + ε' := fun p =>
    (min_le_right _ _).trans_lt (lt_add_of_pos_right _ hε')
  have hd₁ : ∀ p, -a p < m p - a p ∧ m p - a p < a p + ε - a p := fun p =>
    ⟨by linarith [hm p], by linarith [min_le_left (a p) (a' p)]⟩
  have hd₂ : ∀ p, -m p < a' p - m p ∧ a' p - m p < a' p + ε' - m p := fun p =>
    ⟨by linarith [ha' p], by linarith⟩
  -- first squeeze, then stretch
  let τ₁ : I → ℝ := fun t => min 1 (2 * t)
  let τ₂ : I → ℝ := fun t => max 0 (2 * t - 1)
  have hτ₁ : ∀ t, τ₁ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩
  have hτ₂ : ∀ t, τ₂ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩
  let e : I → ℂ ≃ₜ ℂ := fun t =>
    ((isHomeomorph_map ha hL₁ hε hdisj (hτ₁ t) hd₁).homeomorph _).trans
      ((isHomeomorph_map hm hL₂ hε' hdisj' (hτ₂ t) hd₂).homeomorph _)
  let φ : C(I × (ℂ × ℝ), ℂ × ℝ) :=
    ⟨fun q => (f₂ (τ₂ q.1) (f₁ (τ₁ q.1) q.2.1), q.2.2), by
      have c₁ := continuous_map (fun p : ℓ.points => (p : ℂ)) ℓ.direction ε a
        (fun p => a p + ε) fun p => m p - a p
      have c₂ := continuous_map (fun p : ℓ.points => (p : ℂ)) ℓ.direction ε' m
        (fun p => a' p + ε') fun p => a' p - m p
      have t₁ : Continuous fun q : I × (ℂ × ℝ) => τ₁ q.1 := by fun_prop
      have t₂ : Continuous fun q : I × (ℂ × ℝ) => τ₂ q.1 := by fun_prop
      exact (c₂.comp (t₂.prodMk (c₁.comp (t₁.prodMk continuous_snd.fst)))).prodMk
        continuous_snd.snd⟩
  let μ : I → ℓ.points → ℝ := fun t p =>
    (1 + τ₁ t * (m p - a p) / a p) * (1 + τ₂ t * (a' p - m p) / m p)
  have hμ₁ : ∀ t p, 0 < 1 + τ₁ t * (m p - a p) / a p ∧
      1 + τ₁ t * (m p - a p) / a p ≤ 1 := fun t p => by
    have k0 := hτ₁ t
    have := ha p
    have := hm p
    have hle := min_le_left (a p) (a' p)
    constructor
    · rw [← add_div' _ _ _ (ha p).ne' |>.symm]
      refine div_pos ?_ (ha p)
      nlinarith [k0.1, k0.2]
    · have : τ₁ t * (m p - a p) / a p ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos k0.1 (by linarith)) (ha p).le
      linarith
  have hμ₂ : ∀ t p, 1 ≤ 1 + τ₂ t * (a' p - m p) / m p ∧
      m p * (1 + τ₂ t * (a' p - m p) / m p) ≤ a' p := fun t p => by
    have k0 := hτ₂ t
    have hle := min_le_right (a p) (a' p)
    constructor
    · have : 0 ≤ τ₂ t * (a' p - m p) / m p :=
        div_nonneg (mul_nonneg k0.1 (by linarith)) (hm p).le
      linarith
    · rw [mul_add, mul_one, mul_div_cancel₀ _ (hm p).ne']
      nlinarith [k0.2]
  have heq : ∀ t (p : ℓ.points) (x : ℝ), |x| ≤ a p →
      e t (p + x * (ℓ.direction p : ℂ)) = p + ((x * μ t p : ℝ) : ℂ) * (ℓ.direction p : ℂ) ∧
        ‖e t (p + x * (ℓ.direction p : ℂ))‖ < 1 := by
    intro t p x hx
    have h1 := map_segment ha hL₁ hε hdisj (d := fun p => m p - a p) (τ₁ t) p hx
    set x₁ := x * (1 + τ₁ t * (m p - a p) / a p) with hx₁
    have hx₁a : |x₁| ≤ a p := by
      rw [hx₁, abs_mul, abs_of_pos (hμ₁ t p).1]
      exact (mul_le_of_le_one_right (abs_nonneg x) (hμ₁ t p).2).trans hx
    show f₂ (τ₂ t) (f₁ (τ₁ t) _) = _ ∧ ‖f₂ (τ₂ t) (f₁ (τ₁ t) _)‖ < 1
    simp only [f₁]
    rw [h1]
    rcases le_or_gt (2 * (t : ℝ)) 1 with ht | ht
    · have h2 : τ₂ t = 0 := max_eq_left (by linarith)
      simp only [f₂, μ, h2, map_zero_time, zero_mul, zero_div, add_zero, mul_one]
      exact ⟨by rw [hx₁], IsVertical.segment_norm_lt_one hw hf p hx₁a⟩
    · have h2 : τ₁ t = 1 := min_eq_left ht.le
      have hx₁m : |x₁| ≤ m p := by
        rw [hx₁, h2, one_mul, sub_div, div_self (ha p).ne', add_sub_cancel, abs_mul,
          abs_of_pos (div_pos (hm p) (ha p)), ← mul_div_assoc, div_le_iff₀ (ha p)]
        nlinarith [hm p]
      have h3 := map_segment hm hL₂ hε' hdisj' (d := fun p => a' p - m p) (τ₂ t) p hx₁m
      simp only [f₂]
      rw [h3]
      refine ⟨by rw [hx₁, mul_assoc], IsVertical.segment_norm_lt_one hw' hf' p ?_⟩
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le one_pos (hμ₂ t p).1)]
      exact (mul_le_mul_of_nonneg_right hx₁m (zero_le_one.trans (hμ₂ t p).1)).trans (hμ₂ t p).2
  refine ⟨φ, fun t => ⟨(e t).prodCongr (Homeomorph.refl ℝ), rfl⟩, fun q => ?_, fun t => ?_, ?_⟩
  · refine Prod.ext ?_ rfl
    show f₂ (τ₂ 0) (f₁ (τ₁ 0) q.1) = q.1
    have h1 : τ₁ 0 = 0 := by simp [τ₁]
    have h2 : τ₂ 0 = 0 := by simp [τ₂]
    simp only [f₁, f₂, h1, h2, map_zero_time]
  · obtain ⟨R'', hR'', -⟩ := h.exists_rescaled hw hf (e t) (μ t)
      (fun p => mul_pos (hμ₁ t p).1 (lt_of_lt_of_le one_pos (hμ₂ t p).1))
      (fun p x hx => (heq t p x hx).1) fun p x hx => (heq t p x hx).2
    exact ⟨R'', hR''⟩
  · obtain ⟨R'', hR'', hR''w⟩ := h.exists_rescaled hw hf (e 1) (μ 1)
      (fun p => mul_pos (hμ₁ 1 p).1 (lt_of_lt_of_le one_pos (hμ₂ 1 p).1))
      (fun p x hx => (heq 1 p x hx).1) fun p x hx => (heq 1 p x hx).2
    have h1 : τ₁ 1 = 1 := by norm_num [τ₁]
    have h2 : τ₂ 1 = 1 := by norm_num [τ₂]
    have hwid : (fun p => μ 1 p * w p) = w' := funext fun p => by
      have h3 : w p = 2 * a p := by simp [a]; ring
      have h4 : w' p = 2 * a' p := by simp [a']; ring
      have := (ha p).ne'
      have := (hm p).ne'
      rw [h3, h4]
      simp only [μ, h1, h2, one_mul]
      field_simp
      ring
    rw [hwid, ← h'.flags_eq hf'] at hR''w
    rw [← hR''w, hR'']
    rfl

end SpecialRibbonGraph

end Homfly
