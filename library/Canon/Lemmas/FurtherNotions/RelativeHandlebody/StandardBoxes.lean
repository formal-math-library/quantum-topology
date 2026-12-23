/-
The box and the directions of the framed tangle of a relative 2-handlebody in standard form.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Heights
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardImage
import Canon.Lemmas.StatementNotions.RelativeCobordism.Orientation
import Canon.Lemmas.Tangle.Ribbon.WordReverse
import Canon.Lemmas.Tangle.WidenBox

/-!
# The box of the framed tangle

In the standard form of a relative 2-handlebody the box of the framed tangle may be made wider and
higher, and the directions of the components of the tangle do not matter.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom.exists_larger`
* `FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom.exists_reverse`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom

variable {s t m a c : ℕ} {k : ℕ → ℕ} {S : FramedTangleB a c} {W : Handlebody s t}

/-- The directions of the components of the framed tangle do not matter. -/
theorem exists_reverse (h : W.IsBuiltFrom m k S) (σ : Fin a → Bool) (τ : Fin c → Bool) :
    ∃ W' : Handlebody s t, W.TwoEquivalent W' ∧ W'.IsBuiltFrom m k (S.reverse σ τ) := by
  have hS := h.isPlaced
  have hc : (S.reverse σ τ).carrier = S.carrier := S.toTangleB.carrier_reverse σ τ
  have hS' : IsPlaced s t m k (S.reverse σ τ) := by
    refine ⟨hS.hasVerticalEnds.reverse σ τ, hS.hasBlackboardEnds.reverse σ τ, ?_, ?_⟩
    · rw [hc]
      exact hS.bottom
    · rw [hc]
      exact hS.top
  have hF : IsFaceIsotopy s t (S.height + 2) ((S.reverse σ τ).height + 2) fun _ => id :=
    ⟨contDiff_snd, rfl, fun _ => ⟨id, contDiff_id, fun _ => rfl, fun _ => rfl⟩, fun _ _ _ => rfl,
      fun _ => 0, (sub_self _).symm, fun _ _ _ => by rw [raise_zero]⟩
  refine h.exists_image_above hS' hF (fun _ _ => rfl) (fun p _ => ?_)
    (.of_forall fun ε => ?_)
  · rw [show (S.reverse σ τ).height - S.height = 0 from sub_self _, raise_zero]
  · rw [image_id, ribbon, ribbon, show (S.reverse σ τ).framing = S.framing from S.pairs_reverse σ τ]

/-- **Larger boxes.** -/
theorem exists_larger (h : W.IsBuiltFrom m k S) {w g : ℝ} (hw : S.width ≤ w) (hg : S.height ≤ g) :
    ∃ (S' : FramedTangleB a c) (W' : Handlebody s t), S.FreeEndIsotopic S' ∧ S'.width = w ∧
      S'.height = g ∧ W.TwoEquivalent W' ∧ W'.IsBuiltFrom m k S' := by
  have hS := h.isPlaced
  obtain ⟨ρ₀, hρ₀, hfr⟩ := hS.hasBlackboardEnds.exists_pos_forall_mem_framing
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ρ ≤ S.height :=
    ⟨min ρ₀ S.height, lt_min hρ₀ S.height_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ, hδ, hδw, hm⟩ := S.toTangleB.exists_margin
  obtain ⟨f, hf, hf0, hfw⟩ := TangleB.exists_isIncrDiffeo_apply_eq (c := S.width - δ / 2)
    (p := S.width) (q := w) (by linarith) (by linarith)
  obtain ⟨σ, hσ, hσ0, hσ1⟩ := TangleB.IsIncrDiffeo.exists_glue TangleB.isIncrDiffeo_id
    (TangleB.isIncrDiffeo_add_const (g - S.height)) (a := ρ / 3) (b := 2 * ρ / 3) (by linarith)
    (by linarith)
  have hf00 : f 0 = 0 := hf0 0 (by linarith)
  have hσ00 : σ 0 = 0 := hσ0 0 (by linarith)
  have hσh : σ S.height = g := by
    rw [hσ1 _ (by linarith)]
    ring
  obtain ⟨S', hS'⟩ : ∃ S', S' = S.rescale f σ hf hσ hf00 hσ00 := ⟨_, rfl⟩
  have hh' : S'.height = g := by rw [hS']; exact hσh
  have hx : ∀ {x z z' : ℝ}, σ z = z' → ((x, 0, z') ∈ S'.carrier ↔ (x, 0, z) ∈ S.carrier) := by
    intro x z z' hz
    rw [hS', show (S.rescale f σ hf hσ hf00 hσ00).carrier = _ from
      S.toTangleB.image_carrier_rescale hf hσ hf00 hσ00]
    constructor
    · rintro ⟨p, hp, e⟩
      rw [Prod.mk.injEq, Prod.mk.injEq, hf0 _ (by linarith [(hm p hp).2]), ← hz] at e
      obtain ⟨rfl, e1, e2⟩ := e
      rwa [← e1, ← hσ.strictMono.injective e2]
    · intro hp
      have h1 : x ≤ S.width - δ := (hm _ hp).2
      exact ⟨_, hp, by
        show (f x, 0, σ z) = (x, 0, z')
        rw [hf0 x (by linarith), hz]⟩
  have hP : IsPlaced s t m k S' := by
    refine ⟨?_, ?_, fun x => (hx hσ00).trans (hS.bottom x), fun x => ?_⟩
    · rw [hS']
      exact hS.hasVerticalEnds.rescale hf hσ hf00 hσ00
    · rw [hS']
      exact hS.hasBlackboardEnds.rescale hf hσ hf00 hσ00
    · have e1 : (!₂[x, 0, g + 1] : Space) = raise (g - S.height) !₂[x, 0, S.height + 1] := by
        ext j
        fin_cases j
        · simp [raise]
        · simp [raise]
        · simp [raise]
          ring
      have e2 := image_raise_upperLegs (t := t) (S.height + 2) (g - S.height) 1
      rw [show S.height + 2 + (g - S.height) = g + 2 by ring] at e2
      rw [hh', hx hσh, hS.top x, ← e2, e1, (injective_raise _).mem_set_image]
  obtain ⟨F, hF, hF1⟩ := exists_isFaceIsotopy_stretch s t (h := S.height + 2)
    (h' := S'.height + 2) (σ := fun z => σ (z - 1) + 1) (m := fun _ => 1)
    ((hσ.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const)
    (fun z => by
      rw [deriv_add_const, deriv_comp_sub_const]
      exact hσ.deriv_pos _)
    (fun z hz => by
      rw [hσ0 _ (by linarith), sub_add_cancel])
    (fun z hz => by
      rw [hσ1 _ (by linarith), hh']
      ring) contDiff_const (fun _ => one_pos) fun _ _ => rfl
  obtain ⟨M, hM⟩ := S.isCompact_framing.exists_bound_of_continuousOn
    (f := fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.2.2.2) (by fun_prop)
  have hM0 : 0 < |M| + 1 := by positivity
  have himage : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F 1 '' (raise 1 '' ribbon ε S) = raise 1 '' ribbon ε S' := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < ρ / (3 * (|M| + 1)) by positivity)] with ε hε
    have hε2 : ε * (|M| + 1) ≤ ρ / 3 := by
      have := hε.2.le
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have key : ∀ q ∈ S.framing, ∀ r, |r| ≤ ε → ((f q.1.1, q.1.2.1, σ q.1.2.2) +
        r • (deriv f q.1.1 * q.2.1, q.2.2.1, deriv σ q.1.2.2 * q.2.2.2) : ℝ × ℝ × ℝ) =
          ((q.1 + r • q.2).1, (q.1 + r • q.2).2.1, σ (q.1 + r • q.2).2.2) := by
      intro q hq r hr
      have hqS : q.1 ∈ S.carrier := by
        obtain ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩ := hq
        · exact S.toTangleB.arc_mem_carrier i ht
        · exact S.toTangleB.circle_mem_carrier j t
      have h1 : q.1.1 < S.width - δ / 2 := by linarith [(hm _ hqS).2]
      have h2 : deriv f q.1.1 = 1 := by
        rw [EventuallyEq.deriv_eq (f := id) ((eventually_lt_nhds h1).mono fun x hx => hf0 x hx.le),
          deriv_id]
      rw [hf0 _ h1.le, h2, one_mul]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show σ q.1.2.2 + r * (deriv σ q.1.2.2 * q.2.2.2) = σ (q.1.2.2 + r * q.2.2.2)
      rcases lt_or_ge q.1.2.2 ρ with hz | hz
      · rw [hfr q hq (Or.inl (hz.trans_le hρ1))]
        simp
      · have h3 : deriv σ q.1.2.2 = 1 := by
          rw [EventuallyEq.deriv_eq (f := fun z => z + (g - S.height)) ((eventually_gt_nhds
            (show 2 * ρ / 3 < q.1.2.2 by linarith)).mono fun z hz => hσ1 z hz.le),
            deriv_add_const, deriv_id'']
        have h4 : |r * q.2.2.2| ≤ ρ / 3 := by
          rw [abs_mul]
          have h5 : |q.2.2.2| ≤ |M| + 1 := (hM q hq).trans (by linarith [le_abs_self M])
          exact (mul_le_mul hr h5 (abs_nonneg _) hε.1.le).trans hε2
        have h5 := (abs_le.1 h4).1
        rw [h3, one_mul, hσ1 _ (by linarith), hσ1 _ (by linarith)]
        ring
    have hFp : ∀ p : Space, F 1 (raise 1 p) = raise 1 !₂[p 0, p 1, σ (p 2)] := fun p => by
      rw [hF1]
      ext j
      fin_cases j <;> simp [raise]
    ext p
    constructor
    · rintro ⟨_, ⟨p, ⟨q, hq, r, hr, e⟩, rfl⟩, rfl⟩
      rw [hFp]
      have h1 := mem_image_of_mem (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        ((f q.1.1, q.1.2.1, σ q.1.2.2), (deriv f q.1.1 * q.2.1, q.2.2.1,
          deriv σ q.1.2.2 * q.2.2.2))) hq
      rw [← FramedTangleB.framing_rescale S hf hσ hf00 hσ00, ← hS'] at h1
      exact mem_image_of_mem _ ⟨_, h1, r, hr, by rw [key q hq r hr, ← e]; rfl⟩
    · rintro ⟨p, ⟨q, hq, r, hr, e⟩, rfl⟩
      rw [hS', FramedTangleB.framing_rescale] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      rw [key q hq r hr] at e
      refine ⟨_, mem_image_of_mem _ (x := !₂[(q.1 + r • q.2).1, (q.1 + r • q.2).2.1,
        (q.1 + r • q.2).2.2]) ⟨q, hq, r, hr, rfl⟩, ?_⟩
      rw [hFp]
      congr 1
      ext j
      fin_cases j
      · exact (congrArg Prod.fst e).symm
      · exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e).symm
      · exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e).symm
  obtain ⟨W', h1, h2⟩ := h.exists_image_above hP hF (fun p hp => by
      rw [hF1, hσ0 _ (by linarith)]
      ext j
      fin_cases j <;> simp) (fun p hp => by
      rw [hF1, hσ1 _ (by linarith), hh']
      ext j
      fin_cases j
      · simp
      · simp
      · show p 2 - 1 + (g - S.height) + 1 = raise (g - S.height) p 2
        rw [raise_apply_two]
        ring) himage
  refine ⟨S', W', ?_, ?_, hh', h1, h2⟩
  · rw [hS']
    exact (S.isRescaling_rescale hf hσ hf00 hσ00).isotopic.freeEndIsotopic
  · rw [hS']
    exact hfw

end FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom

end
