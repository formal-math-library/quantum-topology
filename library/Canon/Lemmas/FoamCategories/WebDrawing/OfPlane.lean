import Canon.Lemmas.Checks.PlaneGraph.LinePicture
import Canon.Lemmas.FoamCategories.WebDrawing.Halves
import Canon.Lemmas.FoamCategories.WebDrawing.Plane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A web in the disc has a drawing

When the orders at the vertices of a web embed it in a disc (`FoamCat.MarkedWeb.IsPlane`), the web
is drawn in the unit disc with these orders at the vertices.

Route: the ends of the segments are put on a line in such a way that the vertices, above the line,
and the segments, below it, do not cross (`CombinatorialMapB.exists_lineOrder`). The free ends come
first and go up from the line to the circle.

## Main results

* `FoamCat.MarkedWeb.IsPlane.exists_isDrawing_half`, `FoamCat.MarkedWeb.IsPlane.exists_isDrawing`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology CombinatorialMapB Checks.PlaneGraph

namespace FoamCat.MarkedWeb

variable {B : Type} {col : B → ℕ} {W : MarkedWeb B col}

/-- Of two darts the first one comes earlier on the way upwards from the place `k`, and from the top
back to the bottom. -/
def IsEarlier (k i j : ℕ) : Prop :=
  k ≤ i ∧ i < j ∨ k ≤ i ∧ j < k ∨ j < k ∧ i < j

/-- The list of the ends at a vertex runs once around the line, upwards. -/
theorem pairwise_isEarlier {σ : Equiv.Perm W.End}
    (hσ : ∀ v, (W.star v).map σ = (W.star v).rotate 1) {x : W.End → ℕ}
    (hx : Function.Injective x) (h : IsAscending x σ) {v : Fin W.numVertices} {f : W.End}
    {l : List W.End} (hl : W.star v = f :: l) :
    (W.star v).Pairwise fun e e' => IsEarlier (x f) (x e) (x e') := by
  have h0 : ∀ i (hi : i < (W.star v).length), (W.star v)[i] = f → i = 0 := fun i hi h1 => by
    have h2 : (W.star v)[i] = (W.star v)[0]'(by omega) := by
      rw [h1]
      simp [hl]
    exact (W.nodup_star v).getElem_inj_iff.1 h2
  have hstep : ∀ i (hi : i + 1 < (W.star v).length),
      IsEarlier (x f) (x (W.star v)[i]) (x (W.star v)[i + 1]) := by
    intro i hi
    have h1 : σ (W.star v)[i] = (W.star v)[i + 1] := by
      have h2 := List.getElem_of_eq (hσ v) (i := i) (by rw [List.length_map]; omega)
      rw [List.getElem_map, List.getElem_rotate] at h2
      rw [h2]
      congr 1
      exact Nat.mod_eq_of_lt hi
    have h2 : (W.star v)[i + 1] ≠ f := fun h2 => by simpa using h0 _ _ h2
    have h3 : σ.SameCycle f (W.star v)[i] :=
      (W.sameCycle_iff_mem_star hσ (by rw [hl]; exact List.mem_cons_self)).2 (List.getElem_mem _)
    rw [← h1] at h2 ⊢
    generalize (W.star v)[i] = e at *
    have h4 := hx.ne h2
    have h5 : x (σ e) ≠ x e := fun h5 => h2 ((hx h5).trans (h3.symm.eq_of_left (hx h5)))
    have h6 := fun h6 => h.sameCycle (d := e) h6 h3
    unfold InCyclicOrder at h6
    unfold IsEarlier
    omega
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  induction j, hij using Nat.le_induction with
  | base => exact hstep i hj
  | succ j hij ih =>
    have h1 := ih (by omega)
    have h2 := hstep j hj
    unfold IsEarlier at *
    omega

section Half

variable {D : Type*} (Q x m : D → ℂ)

/-- Half an edge of the picture: from the point `Q d` above the line through the point `x d` of the
line to the point `m d` below it. -/
noncomputable def half (d : D) (t : ℝ) : ℂ :=
  Q d + (min (2 * t) 1 : ℝ) * (x d - Q d) + (max (2 * t - 1) 0 : ℝ) * (m d - x d)

variable {Q x m} {d : D} {t : ℝ}

/-- The part above the line. -/
theorem half_of_le (ht : t ≤ 1 / 2) : half Q x m d t = Q d + (2 * t : ℝ) * (x d - Q d) := by
  rw [half, min_eq_left (by linarith), max_eq_right (by linarith), Complex.ofReal_zero, zero_mul,
    add_zero]

/-- The part below the line. -/
theorem half_of_ge (ht : 1 / 2 ≤ t) : half Q x m d t = x d + (2 * t - 1 : ℝ) * (m d - x d) := by
  rw [half, min_eq_right (by linarith), max_eq_left (by linarith), Complex.ofReal_one, one_mul,
    add_sub_cancel]

/-- Scaling. -/
theorem half_div (R : ℂ) :
    half Q x m d t / R = half (fun d => Q d / R) (fun d => x d / R) (fun d => m d / R) d t := by
  unfold half
  ring

/-- Half an edge is a curve. -/
theorem continuous_half : Continuous (half Q x m d) := by
  unfold half
  fun_prop

/-- The halves of the edges have no crossings if they have none on either side of the line. -/
theorem eq_of_half_eq {α : D → D} (hx : ∀ d, (x d).im = 0) (hQ : ∀ d, 0 < (Q d).im)
    (hm : ∀ d, (m d).im < 0)
    (h1 : ∀ d d', ∀ s ∈ Ioc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      Q d + s * (x d - Q d) = Q d' + s' * (x d' - Q d') → s' = s ∧ d' = d)
    (h2 : ∀ d d', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      x d + s * (m d - x d) = x d' + s' * (m d' - x d') → s' = s ∧ (d' = d ∨ d' = α d ∧ s = 1))
    {d d' : D} {r r' : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1)
    (h : half Q x m d r = half Q x m d' r') : r' = r ∧ (d' = d ∨ d' = α d ∧ r = 1) := by
  have hup : ∀ d, ∀ r ≤ (1 / 2 : ℝ), 0 ≤ (half Q x m d r).im := fun d r hr => by
    rw [half_of_le hr]
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, hx]
    nlinarith [hQ d]
  have hdown : ∀ d, ∀ r > (1 / 2 : ℝ), (half Q x m d r).im < 0 := fun d r hr => by
    rw [half_of_ge (le_of_lt hr)]
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, hx, sub_zero, zero_add]
    exact mul_neg_of_pos_of_neg (by linarith) (hm d)
  rcases le_or_gt r (1 / 2) with h3 | h3 <;> rcases le_or_gt r' (1 / 2) with h4 | h4
  · rw [half_of_le h3, half_of_le h4] at h
    obtain ⟨h5, h6⟩ := h1 d d' (2 * r) ⟨by linarith [hr.1], by linarith⟩ (2 * r')
      ⟨by linarith [hr'.1], by linarith⟩ h
    exact ⟨by linarith, Or.inl h6⟩
  · exact absurd (h ▸ hup d r h3) (hdown d' r' h4).not_ge
  · exact absurd (h ▸ hdown d r h3) (hup d' r' h4).not_gt
  · rw [half_of_ge h3.le, half_of_ge h4.le] at h
    obtain ⟨h5, h6⟩ := h2 d d' (2 * r - 1) ⟨by linarith, by linarith [hr.2]⟩ (2 * r' - 1)
      ⟨by linarith, by linarith [hr'.2]⟩ h
    exact ⟨by linarith, h6.imp id fun h7 => ⟨h7.1, by linarith [h7.2]⟩⟩

end Half

/-- The directions from a point above the line to the points of the line, with their angles. -/
theorem exists_angle {p : ℂ} (hp : 0 < p.im) : ∃ φ : ℝ → ℝ,
    (∀ x : ℝ, Complex.exp (φ x * Complex.I) = (x - p) / ‖(x : ℂ) - p‖) ∧ StrictMono φ ∧
      ∀ x y, φ x < φ y + Real.pi := by
  have key : ∀ x : ℝ, ‖(x : ℂ) - p‖ = p.im * √(1 + ((x - p.re) / p.im) ^ 2) := fun x => by
    rw [Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_sq hp.le, ← Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hp.le]
    congr 1
    simp
    field_simp
    ring
  refine ⟨fun x => Real.arctan ((x - p.re) / p.im) - Real.pi / 2, fun x => ?_, fun x y hxy => ?_,
    fun x y => ?_⟩
  · have h1 : 0 < √(1 + ((x - p.re) / p.im) ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [key]
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two, Real.sin_arctan,
        Complex.div_ofReal_re]
      simp
      field_simp
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two, Real.cos_arctan,
        Complex.div_ofReal_im]
      simp
      field_simp
  · have h1 : (x - p.re) / p.im < (y - p.re) / p.im := by gcongr
    linarith [Real.arctan_strictMono h1]
  · linarith [Real.arctan_lt_pi_div_two ((x - p.re) / p.im),
      Real.neg_pi_div_two_lt_arctan ((y - p.re) / p.im)]

/-- A web in the disc is drawn with four straight pieces for every segment. -/
theorem IsPlane.exists_isDrawing_half (h : W.IsPlane) : ∃ (Q X m : W.End → ℂ) (θ : W.End → ℝ),
    (∀ e, m (W.flipEnd e) = m e) ∧ W.IsDrawing (joinHalves (half Q X m)) θ := by
  classical
  cases nonempty_fintype W.End
  obtain ⟨σ, hσ, hfree, hpot⟩ := W.isPlane_iff.1 h
  rcases isEmpty_or_nonempty W.End with hE | hE
  · have hs : IsEmpty (B ⊕ W.Inner) := ⟨fun s => hE.false (s, true)⟩
    refine ⟨0, 0, 0, 0, fun _ => rfl, fun s => hs.elim s, fun s => hs.elim s, fun s => hs.elim s,
      fun v e => hE.elim e, fun e => hE.elim e, fun v e => hE.elim e, fun v => ?_⟩
    have hv : W.star v = [] := List.eq_nil_iff_forall_not_mem.2 fun e => hE.elim e
    rw [hv]
    exact List.Pairwise.nil
  -- the free ends come first on the line
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : W.End, ∀ e, (∀ v, e ∉ W.star v) → ∀ v, d₀ ∉ W.star v := by
    by_cases hex : ∃ e : W.End, ∀ v, e ∉ W.star v
    · exact ⟨hex.choose, fun _ _ => hex.choose_spec⟩
    · exact ⟨hE.some, fun e he => absurd ⟨e, he⟩ hex⟩
  obtain ⟨x, hx, hx0, hxσ, hxα⟩ := exists_lineOrder W.flipEnd_flipEnd hpot d₀
  obtain ⟨p, hpσ, hp0, hpmin, hpd⟩ := exists_stars hx hxσ
  set m := lowPoint x W.flipEnd with hm
  have hpc : ∀ e e', σ.SameCycle e e' → p e' = p e := fun e e' h =>
    Equiv.Perm.SameCycle.rel_of_forall_rel_apply (r := fun e e' => p e' = p e)
      ⟨fun _ => rfl, Eq.symm, fun h1 h2 => h2.trans h1⟩ hpσ h
  -- the circle
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ e, ‖p e‖ < R ∧ (x e : ℝ) < R ∧ ‖m e‖ < R := by
    obtain ⟨R, hR⟩ := (Set.finite_range fun e => ‖p e‖ + x e + ‖m e‖).bddAbove
    refine ⟨R + 1, fun e => ?_⟩
    have h1 := hR ⟨e, rfl⟩
    simp only at h1
    have h2 : (0 : ℝ) ≤ x e := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_⟩ <;> linarith [norm_nonneg (p e), norm_nonneg (m e)]
  have hR0 : 0 < R := (norm_nonneg _).trans_lt (hR d₀).1
  let T : W.End → ℝ := fun e => √(R ^ 2 - x e ^ 2)
  have hT : ∀ e, 0 < T e := fun e => Real.sqrt_pos.2 (by
    have h1 := (hR e).2.1
    have h2 : (0 : ℝ) ≤ x e := Nat.cast_nonneg _
    nlinarith)
  let Q : W.End → ℂ := fun e => if ∀ v, e ∉ W.star v then ⟨x e, T e⟩ else p e
  let X : W.End → ℂ := fun e => ((x e : ℝ) : ℂ)
  have hQfree : ∀ e, (∀ v, e ∉ W.star v) → Q e = ⟨x e, T e⟩ := fun e he => if_pos he
  have hQstar : ∀ e, ¬ (∀ v, e ∉ W.star v) → Q e = p e := fun e he => if_neg he
  have hQim : ∀ e, 0 < (Q e).im := fun e => by
    by_cases he : ∀ v, e ∉ W.star v
    · rw [hQfree e he]
      exact hT e
    · rw [hQstar e he]
      exact hp0 e
  have hmim : ∀ e, (m e).im < 0 := fun e => by
    have h1 : (x e : ℝ) - x (W.flipEnd e) ≠ 0 :=
      sub_ne_zero.2 fun h0 => W.flipEnd_ne e (hx (Nat.cast_injective h0)).symm
    have h2 := abs_pos.2 h1
    simp only [hm, lowPoint]
    linarith
  have hmflip : ∀ e, m (W.flipEnd e) = m e := fun e => by
    simp only [hm, lowPoint, W.flipEnd_flipEnd, abs_sub_comm, add_comm]
  -- a free end goes up between the vertices
  have hcross : ∀ d, (∀ v, d ∉ W.star v) → ∀ d', ¬ (∀ v, d' ∉ W.star v) → ∀ s ∈ Icc (0 : ℝ) 1,
      (p d' + s * (X d' - p d')).re ≠ x d := by
    intro d hd d' hd' s hs h0
    obtain ⟨f, hf, hfre, hfmin⟩ := hpmin d'
    push Not at hd'
    obtain ⟨v, hv⟩ := hd'
    have hfv := (W.sameCycle_iff_mem_star hσ hv).1 hf
    have h1 := hfmin d' (Equiv.Perm.SameCycle.refl _ _)
    have h2 : x f ≠ x d := fun h2 => hd v (hx h2 ▸ hfv)
    have h3 : x f ≠ x d₀ := fun h3 => hd₀ d hd v (hx h3 ▸ hfv)
    have h4 : x d' ≠ x d := fun h2 => hd v (hx h2 ▸ hv)
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, hfre, X,
      Complex.ofReal_re] at h0
    have h5 : (x f : ℝ) ≤ x d' := by exact_mod_cast h1
    have h6 : (x f : ℝ) ≤ x d := by nlinarith [hs.1]
    have h7 : (x d : ℝ) ≤ x d' := by nlinarith [hs.2]
    have h8 : x f ≤ x d := by exact_mod_cast h6
    have h9 : x d ≤ x d' := by exact_mod_cast h7
    have h10 := hxσ.not_crossing hx (hfree d₀ d (hd₀ d hd) hd) hf.symm
      (fun h => hd₀ d hd v ((W.sameCycle_iff_mem_star hσ hfv).1 h.symm)) (by omega) (by omega)
    omega
  have hup : ∀ d d', ∀ s ∈ Ioc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      Q d + s * (X d - Q d) = Q d' + s' * (X d' - Q d') → s' = s ∧ d' = d := by
    intro d d' s hs s' hs' h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    have hfr : ∀ e (s : ℝ), (∀ v, e ∉ W.star v) → (Q e + s * (X e - Q e)).re = x e ∧
        (Q e + s * (X e - Q e)).im = (1 - s) * T e := fun e s he => by
      rw [hQfree e he]
      constructor
      · simp [X]
      · simp [X]
        ring
    by_cases hd : ∀ v, d ∉ W.star v <;> by_cases hd' : ∀ v, d' ∉ W.star v
    · rw [(hfr d s hd).1, (hfr d' s' hd').1] at hre
      obtain rfl := hx (Nat.cast_injective hre)
      rw [(hfr d s hd).2, (hfr d s' hd).2] at him
      exact ⟨by linarith [mul_right_cancel₀ (hT d).ne' him], rfl⟩
    · rw [(hfr d s hd).1, hQstar d' hd'] at hre
      exact absurd hre.symm (hcross d hd d' hd' s' hs')
    · rw [(hfr d' s' hd').1, hQstar d hd] at hre
      exact absurd hre (hcross d' hd' d hd s ⟨hs.1.le, hs.2⟩)
    · rw [hQstar d hd, hQstar d' hd'] at h0 hre him
      by_cases hdd : σ.SameCycle d d'
      · rw [hpc d d' hdd] at hre him
        simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, X, Complex.ofReal_re,
          Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im] at hre him
        have h1 : s' = s := by
          have h2 : (s' - s) * (p d).im = 0 := by linarith
          linarith [(mul_eq_zero.1 h2).resolve_right (hp0 d).ne']
        have h3 : s * ((x d' : ℝ) - x d) = 0 := by
          rw [h1] at hre
          linarith
        exact ⟨h1, hx (Nat.cast_injective
          (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hs.1.ne')))⟩
      · have hseg : ∀ d, ∀ s ∈ Icc (0 : ℝ) 1, p d + s * (X d - p d) ∈ segment ℝ (p d) (x d : ℂ) :=
          fun d s hs => by
            rw [segment_eq_image']
            exact ⟨s, hs, by simp [X]⟩
        exact absurd (h0 ▸ hseg d' s' hs')
          (Set.disjoint_left.1 (hpd d d' hdd) (hseg d s ⟨hs.1.le, hs.2⟩))
  have hdown : ∀ d d', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      X d + s * (m d - X d) = X d' + s' * (m d' - X d') →
        s' = s ∧ (d' = d ∨ d' = W.flipEnd d ∧ s = 1) := by
    intro d d' s hs s' hs' h0
    have hone : ∀ d (s : ℝ), X d + s * (m d - X d) = m d → s = 1 := fun d s h1 => by
      have h2 := congrArg Complex.im h1
      simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, X, Complex.ofReal_im,
        sub_zero, zero_add] at h2
      exact (mul_eq_right₀ (hmim d).ne).1 h2
    by_cases hd : d' = d
    · subst hd
      have h2 := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, X, Complex.ofReal_im,
        sub_zero, zero_add] at h2
      exact ⟨(mul_right_cancel₀ (hmim d').ne h2).symm, Or.inl rfl⟩
    · have hseg : ∀ d, ∀ s ∈ Icc (0 : ℝ) 1, X d + s * (m d - X d) ∈ segment ℝ (x d : ℂ) (m d) :=
        fun d s hs => by
          rw [segment_eq_image']
          exact ⟨s, hs, by simp [X]⟩
      obtain ⟨rfl, h2⟩ := eq_lowPoint hx W.flipEnd_flipEnd hxα hd (hseg d s hs)
        (h0 ▸ hseg d' s' hs')
      have h3 := hone d s h2
      exact ⟨(hone _ s' ((h0.symm.trans h2).trans (hmflip d).symm)).trans h3.symm,
        Or.inr ⟨rfl, h3⟩⟩
  let η : W.End → ℝ → ℂ := fun e t => half Q X m e t / R
  have hη0 : ∀ e, η e 0 = Q e / R := fun e => by
    simp [η, half_of_le (Q := Q) (x := X) (m := m) (d := e) (t := 0) (by norm_num)]
  have hη1 : ∀ e, η (W.flipEnd e) 1 = η e 1 := fun e => by
    have h1 : ∀ e, half Q X m e 1 = m e := fun e => by
      rw [half_of_ge (by norm_num)]
      norm_num
    simp only [η, h1, hmflip]
  have hηeq : ∀ e e', ∀ r ∈ Ioc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, η e r = η e' r' →
      r' = r ∧ (e' = e ∨ e' = W.flipEnd e ∧ r = 1) := fun e e' r hr r' hr' h0 =>
    eq_of_half_eq (fun e => Complex.ofReal_im _) hQim hmim hup hdown hr hr'
      ((div_left_inj' (Complex.ofReal_ne_zero.2 hR0.ne')).1 h0)
  -- the picture lies in the disc
  have hXR : ∀ e, ‖X e‖ < R := fun e => by
    simp only [X, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) (x e))]
    exact (hR e).2.1
  have hQR : ∀ e, (∀ v, e ∉ W.star v) → ‖Q e‖ = R := fun e he => by
    have h1 := (hR e).2.1
    have h2 : (0 : ℝ) ≤ x e := Nat.cast_nonneg _
    rw [hQfree e he, Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by nlinarith),
      add_sub_cancel, Real.sqrt_sq hR0.le]
  have hQR' : ∀ e, ¬ (∀ v, e ∉ W.star v) → ‖Q e‖ < R := fun e he => by
    rw [hQstar e he]
    exact (hR e).1
  have hconv : ∀ (a b : ℂ) (t : ℝ), t ∈ Ioc (0 : ℝ) 1 → ‖a‖ ≤ R → ‖b‖ < R →
      ‖a + t * (b - a)‖ < R := by
    intro a b t ht ha hb
    have h1 : a + t * (b - a) = ((1 - t : ℝ) : ℂ) * a + t * b := by
      push_cast
      ring
    rw [h1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1.le]
    nlinarith [ht.1, ht.2]
  have hηR : ∀ e, ∀ r ∈ Ioc (0 : ℝ) 1, ‖η e r‖ < 1 := by
    intro e r hr
    simp only [η, norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    rw [div_lt_one hR0]
    rcases le_or_gt r (1 / 2) with h1 | h1
    · rw [half_of_le h1]
      refine hconv _ _ _ ⟨by linarith [hr.1], by linarith⟩ ?_ (hXR e)
      by_cases he : ∀ v, e ∉ W.star v
      · exact (hQR e he).le
      · exact (hQR' e he).le
    · rw [half_of_ge h1.le]
      exact hconv _ _ _ ⟨by linarith, by linarith [hr.2]⟩ (hXR e).le (hR e).2.2
  have hfrom : ∀ e, W.fromEnd (joinHalves η) e 0 = Q e / R := fun e => by
    rw [fromEnd_joinHalves hη1 e (by norm_num), mul_zero, hη0]
  have hQeq : ∀ e e', W.fromEnd (joinHalves η) e' 0 = W.fromEnd (joinHalves η) e 0 ↔
      Q e' = Q e := fun e e' => by
    rw [hfrom, hfrom, div_left_inj' (Complex.ofReal_ne_zero.2 hR0.ne')]
  have hnorm : ∀ e, ‖W.fromEnd (joinHalves η) e 0‖ = ‖Q e‖ / R := fun e => by
    rw [hfrom, norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le]
  -- the angles
  choose φ hφ hφmono hφπ using fun q : {q : ℂ // 0 < q.im} => exists_angle q.2
  have hk : ∀ e : W.End, ∃ k : ℕ, ∀ v, e ∈ W.star v → ∀ f l, W.star v = f :: l → k = x f := by
    intro e
    by_cases he : ∃ v, e ∈ W.star v
    · obtain ⟨v, hv⟩ := he
      obtain ⟨f, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hv)
      refine ⟨x f, fun v' hv' f' l' hl' => ?_⟩
      obtain rfl := W.eq_of_mem_star hv hv'
      rw [hl, List.cons.injEq] at hl'
      rw [hl'.1]
    · exact ⟨0, fun v hv => absurd ⟨v, hv⟩ he⟩
  choose k hk using hk
  have hηR' : η = half (fun e => Q e / R) (fun e => X e / R) fun e => m e / R := by
    funext e t
    exact half_div _
  refine ⟨fun e => Q e / R, fun e => X e / R, fun e => m e / R,
    fun e => φ ⟨p e, hp0 e⟩ (x e) + if x e < k e then 2 * Real.pi else 0,
    fun e => congrArg (· / (R : ℂ)) (hmflip e), ?_⟩
  rw [← hηR']
  refine ⟨continuousOn_joinHalves hη1 fun e => (continuous_half.div_const _).continuousOn,
    fun s t ht => ?_, fun s s' t ht t' ht' => eq_of_joinHalves_eq hηeq ht ht', fun v e he => ?_,
    fun e he => ?_, fun v e he => ?_, fun v => ?_⟩
  · obtain ⟨b, r, hr, h1, h2, -⟩ := exists_joinHalves_eq (η := η) s t (Ioo_subset_Icc_self ht)
    rw [h1]
    exact hηR _ r ⟨h2 ht, hr.2⟩
  · have he' : ¬ ∀ v, e ∉ W.star v := fun h => h v he
    refine ⟨by rw [hnorm, div_lt_one hR0]; exact hQR' e he', fun e' => ?_⟩
    rw [hQeq]
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · by_contra h2
      by_cases h3 : ∀ v, e' ∉ W.star v
      · exact (hQR' e he').ne (h1 ▸ hQR e' h3)
      · rw [hQstar e he', hQstar e' h3] at h1
        have h4 := hpd e e' fun h => h2 ((W.sameCycle_iff_mem_star hσ he).1 h)
        exact Set.disjoint_left.1 h4 (left_mem_segment ℝ _ _) (h1 ▸ left_mem_segment ℝ _ _)
    · rw [hQstar e he', hQstar e' fun h => h v h1]
      exact hpc e e' ((W.sameCycle_iff_mem_star hσ he).2 h1)
  · refine ⟨by rw [hnorm, hQR e he, div_self hR0.ne'], fun e' h1 => ?_⟩
    rw [hQeq] at h1
    have h2 : ∀ v, e' ∉ W.star v := by
      by_contra h2
      exact (hQR' e' h2).ne (h1 ▸ hQR e he)
    rw [hQfree e he, hQfree e' h2] at h1
    exact hx (Nat.cast_injective (congrArg Complex.re h1))
  · have he' : ¬ ∀ v, e ∉ W.star v := fun h => h v he
    have h1 : Complex.exp ((φ ⟨p e, hp0 e⟩ (x e) + if x e < k e then 2 * Real.pi else 0 : ℝ) *
        Complex.I) = (X e - Q e) / ‖X e - Q e‖ := by
      rw [hQstar e he']
      refine Eq.trans ?_ (hφ ⟨p e, hp0 e⟩ (x e))
      split_ifs
      · push_cast
        rw [add_mul, Complex.exp_periodic]
      · rw [add_zero]
    rw [h1]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
    have h2 : W.fromEnd (joinHalves η) e t - W.fromEnd (joinHalves η) e 0 =
        ((2 * (2 * t) / R : ℝ) : ℂ) * (X e - Q e) := by
      rw [fromEnd_joinHalves hη1 e (by linarith [ht.2]), hfrom]
      simp only [η]
      rw [half_of_le (by linarith [ht.2])]
      push_cast
      ring
    have h3 : 0 < 2 * (2 * t) / R := div_pos (by linarith [ht.1]) hR0
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg h3.le, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 h3.ne')]
  · rcases hv : W.star v with _ | ⟨f, l⟩
    · exact List.Pairwise.nil
    rw [← hv]
    refine (pairwise_isEarlier hσ hx hxσ hv).imp_of_mem fun {e e'} he he' h1 => ?_
    have h2 : (⟨p e', hp0 e'⟩ : {q : ℂ // 0 < q.im}) = ⟨p e, hp0 e⟩ :=
      Subtype.ext (hpc e e' ((W.sameCycle_iff_mem_star hσ he).2 he'))
    have h3 := hφπ ⟨p e, hp0 e⟩ (x e) (x e')
    have h4 := hφπ ⟨p e, hp0 e⟩ (x e') (x e)
    have h5 : ∀ i j : ℕ, i < j → φ ⟨p e, hp0 e⟩ i < φ ⟨p e, hp0 e⟩ j := fun i j hij =>
      hφmono _ (Nat.cast_lt.2 hij)
    have h6 := Real.pi_pos
    simp only [h2, hk e v he f l hv, hk e' v he' f l hv]
    rcases h1 with ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩
    · rw [if_neg (by omega), if_neg (by omega)]
      constructor <;> linarith [h5 _ _ h8]
    · rw [if_neg (by omega), if_pos h8]
      constructor <;> linarith [h5 _ _ (h8.trans_le h7)]
    · rw [if_pos (by omega), if_pos h7]
      constructor <;> linarith [h5 _ _ h8]

/-- **A web in the disc has a drawing.** -/
theorem IsPlane.exists_isDrawing (h : W.IsPlane) : ∃ γ θ, W.IsDrawing γ θ :=
  let ⟨_, _, _, θ, _, h'⟩ := h.exists_isDrawing_half
  ⟨_, θ, h'⟩

/-- **The webs in the disc are the drawn webs.** The orders at the vertices of a web embed it in a
disc, its boundary segments ending on the edge, exactly when it is drawn in the disc without
crossings in such a way that the ends at every vertex turn around it anticlockwise in their
order. -/
theorem isPlane_iff_exists_isDrawing : W.IsPlane ↔ ∃ γ θ, W.IsDrawing γ θ :=
  ⟨IsPlane.exists_isDrawing, fun ⟨_, _, h⟩ => h.isPlane⟩

end FoamCat.MarkedWeb
