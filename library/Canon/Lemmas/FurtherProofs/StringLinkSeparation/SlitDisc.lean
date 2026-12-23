/-
Loops that cross the real axis on the two sides of a puncture.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.GroupCocycle
import Canon.Lemmas.FundamentalGroup.CocycleSeg
import Canon.Lemmas.LinkHomotopy.Plane.Meridian
import Mathlib.Analysis.Convex.Contractible

/-!
# Loops through the gaps next to a puncture

The closed unit disc, cut along the real axis outside of one interval, is contractible.  So in a
set that contains two such cut discs, for the intervals on the two sides of a real point `c`, any
two loops that cross the real axis downwards on the left and upwards on the right of `c` are
homotopic.  The meridian around `c` along an arc from the upper half plane is such a loop.

## Main results

* `FurtherProofs.StringLinkSeparation.contractibleSpace_slitDisc`.
* `FurtherProofs.StringLinkSeparation.meridianPath_homotopicIn_trans`.
-/

open Set Metric unitInterval VanKampen

noncomputable section

namespace FurtherProofs.StringLinkSeparation

/-- The closed unit disc cut along the real axis outside of the interval from `l` to `r`. -/
def slitDisc (l r : ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ (z.im = 0 → z.re ∈ Ioo l r)}

variable {l c r : ℝ}

/-- A cut disc is contractible: it is a star around the points of the interval. -/
theorem contractibleSpace_slitDisc (hl : -1 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    ContractibleSpace (slitDisc l r) := by
  have hm : (((l + r) / 2 : ℝ) : ℂ) ∈ slitDisc l r := by
    refine ⟨?_, fun _ => ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [Complex.ofReal_re]
      constructor <;> linarith
  refine StarConvex.contractibleSpace (x := (((l + r) / 2 : ℝ) : ℂ))
    (fun z hz s t hs ht hst => ⟨?_, fun h => ?_⟩) ⟨_, hm⟩
  · have h := (convex_closedBall (0 : ℂ) 1) (mem_closedBall_zero_iff.2 hm.1)
      (mem_closedBall_zero_iff.2 hz.1) hs ht hst
    exact mem_closedBall_zero_iff.1 h
  · have him : t * z.im = 0 := by simpa using h
    rcases mul_eq_zero.1 him with h0 | h0
    · have h1 : s = 1 := by linarith
      simp only [h0, h1, zero_smul, add_zero, one_smul]
      exact hm.2 (Complex.ofReal_im _)
    · have h := (convex_Ioo l r) (hm.2 (Complex.ofReal_im _)) (hz.2 h0) hs ht hst
      simpa using h

variable {G : Type*} [Group G] {S : Set ℂ} {Φ : ∀ a b : ℂ, Path a b → G}

/-- On a cut disc inside its set a cocycle has a potential. -/
theorem exists_potential_slitDisc (hΦ : IsCocycleOn S Φ) (hl : -1 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hS : slitDisc l r ⊆ S) :
    ∃ u : ℂ → G, ∀ {a b : ℂ} (γ : Path a b), (∀ t, γ t ∈ slitDisc l r) →
      Φ _ _ γ = (u a)⁻¹ * u b := by
  have := contractibleSpace_slitDisc hl hlr hr
  refine (hΦ.mono hS).exists_potential_of_loops fun {a} γ hγ => ?_
  have ha : a ∈ slitDisc l r := by simpa using hγ 0
  exact ((hΦ.mono hS).map_eq (⟨Subtype.val, continuous_subtype_val⟩ : C(slitDisc l r, ℂ))
    (fun z => z.2) (γ.subtypeMk hγ) (Path.refl (⟨a, ha⟩ : slitDisc l r))).trans
      ((hΦ.mono hS).of_forall_eq_const ha _ fun _ => rfl)

/-- The value of a cocycle on the loops that cross the real axis downwards between `l` and `c`
and upwards between `c` and `r`. -/
theorem exists_gap_value (hΦ : IsCocycleOn S Φ) (hl : -1 ≤ l) (hlc : l < c) (hcr : c < r)
    (hr : r ≤ 1) (hL : slitDisc l c ⊆ S) (hR : slitDisc c r ⊆ S) (b : ℂ) :
    ∃ g : G, ∀ (z : ℂ) (α : Path b z) (β : Path z b), z.im < 0 → (∀ t, α t ∈ slitDisc l c) →
      (∀ t, β t ∈ slitDisc c r) → Φ _ _ α * Φ _ _ β = g := by
  obtain ⟨u, hu⟩ := exists_potential_slitDisc hΦ hl hlc (hcr.le.trans hr) hL
  obtain ⟨w, hw⟩ := exists_potential_slitDisc hΦ (hl.trans hlc.le) hcr hr hR
  refine ⟨(u b)⁻¹ * (u (-Complex.I) * (w (-Complex.I))⁻¹) * w b, fun z α β hz hα hβ => ?_⟩
  have hz1 : ‖z‖ ≤ 1 := by simpa using (hα 1).1
  have hlow : ∀ t, ‖Path.segment z (-Complex.I) t‖ ≤ 1 ∧
      (Path.segment z (-Complex.I) t).im < 0 := by
    have hK : Convex ℝ (closedBall (0 : ℂ) 1 ∩ {z | z.im < 0}) :=
      (convex_closedBall _ _).inter (convex_halfSpace_im_lt 0)
    intro t
    have h := Path.segment_mem_of_convex hK (u := z) (v := -Complex.I)
      ⟨mem_closedBall_zero_iff.2 hz1, hz⟩ ⟨by simp, by simp⟩ t
    exact ⟨mem_closedBall_zero_iff.1 h.1, h.2⟩
  have h1 := hu (Path.segment z (-Complex.I)) fun t => ⟨(hlow t).1, fun h => absurd h (hlow t).2.ne⟩
  have h2 := hw (Path.segment z (-Complex.I)) fun t => ⟨(hlow t).1, fun h => absurd h (hlow t).2.ne⟩
  have h3 : u z * (w z)⁻¹ = u (-Complex.I) * (w (-Complex.I))⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul.1 (h1.symm.trans h2)]
    group
  rw [hu α hα, hw β hβ, ← h3]
  group

/-- A point of the upper half plane turned around the origin onto the real axis lands on the side
opposite to the sense of the turn. -/
theorem re_mul_im_of_im_eq_zero {v : ℂ} (e : Circle) (h : (v * e).im = 0) :
    (v * e).re * (e : ℂ).im = -v.im := by
  have h1 := Circle.normSq_coe e
  rw [Complex.normSq_apply] at h1
  rw [Complex.mul_im] at h
  rw [Complex.mul_re]
  linear_combination (e : ℂ).re * h - v.im * h1

open LinkHomotopy.Plane (meridianPath)
open DiscStringLink (meridianCurve)

/-- The meridian around `c` along an arc that comes from the upper half plane crosses the real axis
downwards between `l` and `c` and upwards between `c` and `r`. -/
theorem exists_split_meridianPath (hl : -1 ≤ l) (hr : r ≤ 1) {b : ℂ} {a : C(I, ℂ)} (ha : a 0 = b)
    {τ : I} (hτ : ∀ s ≤ τ, 0 < (a s).im) (hn : ∀ s ≤ τ, ‖a s‖ ≤ 1) (h1 : ‖a τ - c‖ < c - l)
    (h2 : ‖a τ - c‖ < r - c) :
    ∃ m : I, (meridianPath a c τ ha m).im < 0 ∧
      (∀ s ≤ m, meridianPath a c τ ha s ∈ slitDisc l c) ∧
      ∀ s, m ≤ s → meridianPath a c τ ha s ∈ slitDisc c r := by
  set v : ℂ := a τ - c with hv
  have hvim : 0 < v.im := by simpa [hv] using hτ τ le_rfl
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → projIcc (0 : ℝ) 1 zero_le_one (x * τ) ≤ τ := by
    intro x hx0 hx1
    rw [projIcc_of_mem _ ⟨mul_nonneg hx0 τ.2.1, mul_le_one₀ hx1 τ.2.1 τ.2.2⟩]
    exact Subtype.coe_le_coe.1 (mul_le_of_le_one_left τ.2.1 hx1)
  have harc : ∀ s ≤ τ, ∀ l' r' : ℝ, a s ∈ slitDisc l' r' := fun s hs l' r' =>
    ⟨hn s hs, fun h => absurd h (hτ s hs).ne'⟩
  have hcirc : ∀ e : Circle, ‖(c : ℂ) + v * e‖ ≤ 1 := fun e => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have : |c| ≤ 1 - ‖v‖ := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hside : ∀ e : Circle, ((c : ℂ) + v * e).im = 0 →
      |((c : ℂ) + v * e).re - c| = ‖v‖ ∧ (((c : ℂ) + v * e).re - c) * (e : ℂ).im < 0 := by
    intro e h
    have h' : (v * (e : ℂ)).im = 0 := by simpa using h
    have h3 : ((c : ℂ) + v * e).re - c = (v * e).re := by simp
    rw [h3, re_mul_im_of_im_eq_zero e h']
    refine ⟨?_, by linarith⟩
    exact (Complex.abs_re_eq_norm.2 h').trans (by rw [norm_mul, Circle.norm_coe, mul_one])
  have hexp : ∀ x : ℝ, ((Circle.exp x : Circle) : ℂ).im = Real.sin x := fun x => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have h : meridianCurve a c τ (1 / 2) = c + v * Circle.exp Real.pi := by
      rw [meridianCurve, if_neg (by norm_num), if_pos (by norm_num)]
      congr 4
      ring
    change (meridianCurve a c τ (1 / 2)).im < 0
    rw [h, Circle.coe_exp, Complex.exp_pi_mul_I]
    simpa using hvim
  · have hs' : (s : ℝ) ≤ 1 / 2 := hs
    change meridianCurve a c τ s ∈ _
    rw [meridianCurve]
    split_ifs with h3 h4
    · exact harc _ (key _ (by linarith [s.2.1]) (by linarith)) _ _
    · refine ⟨hcirc _, fun him => ?_⟩
      obtain ⟨h5, h6⟩ := hside _ him
      have h7 : 0 ≤ Real.sin (2 * Real.pi * (3 * (s : ℝ) - 1)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg (by positivity) (by linarith)) (by nlinarith [Real.pi_pos])
      rw [hexp] at h6
      have h8 := neg_of_mul_neg_left h6 h7
      rw [abs_of_neg h8] at h5
      constructor <;> linarith
    · linarith
  · have hs' : 1 / 2 ≤ (s : ℝ) := hs
    change meridianCurve a c τ s ∈ _
    rw [meridianCurve, if_neg (by linarith)]
    split_ifs with h4
    · refine ⟨hcirc _, fun him => ?_⟩
      obtain ⟨h5, h6⟩ := hside _ him
      have h7 : Real.sin (2 * Real.pi * (3 * (s : ℝ) - 1)) ≤ 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      rw [hexp] at h6
      have h8 : 0 < ((c : ℂ) + v * Circle.exp (2 * Real.pi * (3 * (s : ℝ) - 1))).re - c := by
        by_contra hle
        exact h6.not_ge (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hle) h7)
      rw [abs_of_pos h8] at h5
      constructor <;> linarith
    · exact harc _ (key _ (by linarith [s.2.2]) (by linarith)) _ _

/-- **The meridian crosses the gaps on the two sides of the puncture.**  In a path connected set
that contains the two cut discs next to `c`, the meridian around `c` along an arc from the upper
half plane is homotopic to every loop that crosses the real axis downwards between `l` and `c` and
upwards between `c` and `r`. -/
theorem meridianPath_homotopicIn_trans {S : Set ℂ} (hS : IsPathConnected S) (hL : slitDisc l c ⊆ S)
    (hR : slitDisc c r ⊆ S) (hl : -1 ≤ l) (hr : r ≤ 1) {b : ℂ} {a : C(I, ℂ)} (ha : a 0 = b)
    {τ : I} (hτ : ∀ s ≤ τ, 0 < (a s).im) (hn : ∀ s ≤ τ, ‖a s‖ ≤ 1) (h1 : ‖a τ - c‖ < c - l)
    (h2 : ‖a τ - c‖ < r - c) {z : ℂ} {α : Path b z} {β : Path z b} (hz : z.im < 0)
    (hα : ∀ t, α t ∈ slitDisc l c) (hβ : ∀ t, β t ∈ slitDisc c r) :
    (meridianPath a c τ ha).HomotopicIn S (α.trans β) := by
  obtain ⟨m, hm, hm1, hm2⟩ := exists_split_meridianPath hl hr ha hτ hn h1 h2
  set γ := meridianPath a c τ ha
  have hγ : ∀ t, γ t ∈ S := fun t =>
    (le_total t m).elim (fun h => hL (hm1 t h)) fun h => hR (hm2 t h)
  have hbS : b ∈ S := by simpa using hγ 0
  obtain ⟨Φ, hΦ, -, -, hinj⟩ :=
    FarFloer.FibredDetection.exists_isCocycleOn_fundamentalGroup hS hbS
  have hαS : ∀ t, α t ∈ S := fun t => hL (hα t)
  have hβS : ∀ t, β t ∈ S := fun t => hR (hβ t)
  refine hinj _ _ hγ (Path.trans_mem hαS hβS) ?_
  have hc : 0 < ‖a τ - c‖ := by
    rw [norm_pos_iff]
    intro h
    have := congrArg Complex.im h
    have h' := hτ τ le_rfl
    simp at this
    linarith
  obtain ⟨g, hg⟩ := exists_gap_value hΦ hl (by linarith) (by linarith) hr hL hR b
  rw [hΦ.1 _ _ hαS hβS, hg z α β hz hα hβ, ← hg (γ m)
    ((γ.subpath 0 m).cast γ.source.symm rfl) ((γ.subpath m 1).cast rfl γ.target.symm) hm
    (fun t => subpath_mem_of_le γ nonneg' (fun x hx => hm1 x hx.2) t)
    (fun t => subpath_mem_of_le γ le_one' (fun x hx => hm2 x hx.1) t)]
  rw [congr_of_forall_eq Φ ((γ.subpath 0 m).cast γ.source.symm rfl) (γ.subpath 0 m) fun _ => rfl,
    congr_of_forall_eq Φ ((γ.subpath m 1).cast rfl γ.target.symm) (γ.subpath m 1) fun _ => rfl,
    ← hΦ.subpath_mul γ nonneg' le_one' fun x _ => hγ x]
  exact congr_of_forall_eq Φ _ _ fun t => by simp

end FurtherProofs.StringLinkSeparation
