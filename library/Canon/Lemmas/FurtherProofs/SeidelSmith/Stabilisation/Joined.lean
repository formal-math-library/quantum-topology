import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Composition
import Canon.Lemmas.FurtherProofs.SeidelSmith.MotionClasses
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Linked

/-!
# Submanifolds joined over homotopy classes of paths

Over which motion in a homotopy class of paths of configurations graded exact Lagrangian
submanifolds are joined does not matter, and classes over which they are joined can be composed and
reversed.

## Main results

* `SeidelSmith.JoinedAlong.areJoined`: the motion may be changed in its class.
* `SeidelSmith.JoinedAlong.trans`, `SeidelSmith.JoinedAlong.symm`
-/

open Set Function SymplecticKhovanov UnorderedConfigurationSpace FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov SeidelSmith.Transport
open Real (smoothTransition)
open scoped ContDiff unitInterval

namespace SeidelSmith

section Motions

variable {m : ℕ} {x y : UnorderedConfigurationSpace (Fin m) ℂ} {c c' : ℝ → Fin m → ℂ}

/-- The composite of two motions has the composite trace, at another speed. -/
theorem exists_hasTrace_concat {z : UnorderedConfigurationSpace (Fin m) ℂ} {p : Path x y}
    {q : Path y z} (hp : HasTrace c p) (hq : HasTrace c' q) (h : c 1 = c' 0) :
    ∃ q', HasTrace (concat c c') q' ∧ q'.Homotopic (p.trans q) := by
  let f : I → I := fun r => ⟨(smoothTransition (2 * r) + smoothTransition (2 * r - 1)) / 2, by
    have h1 := smoothTransition_mem (2 * r)
    have h2 := smoothTransition_mem (2 * r - 1)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]⟩
  have hf : Continuous f := by
    have := smoothTransition.continuous
    fun_prop
  have hf0 : f 0 = 0 := Subtype.ext (by
    simp [f, smoothTransition.zero_of_nonpos (x := -1) (by norm_num)])
  have hf1 : f 1 = 1 := Subtype.ext (by
    simp [f, smoothTransition.one_of_one_le (x := 2) (by norm_num),
      smoothTransition.one_of_one_le (x := 2 - 1) (by norm_num)])
  have hp' : ∀ {u : I} {t : ℝ}, (u : ℝ) = t → IsConfigurationOf (c t) (p u) := by
    rintro u _ rfl
    exact hp u
  have hq' : ∀ {u : I} {t : ℝ}, (u : ℝ) = t → IsConfigurationOf (c' t) (q u) := by
    rintro u _ rfl
    exact hq u
  refine ⟨(p.trans q).reparam f hf hf0 hf1, fun r => ?_,
    ⟨(Path.Homotopy.reparam _ f hf hf0 hf1).symm⟩⟩
  have h0 := smoothTransition_mem (2 * r)
  have h1 := smoothTransition_mem (2 * r - 1)
  rw [Path.coe_reparam, comp_apply, Path.trans_apply]
  rcases le_total (r : ℝ) (1 / 2) with hr | hr
  · have h2 : (f r : ℝ) = smoothTransition (2 * r) / 2 := by
      simp [f, smoothTransition.zero_of_nonpos (x := 2 * (r : ℝ) - 1) (by linarith)]
    rw [dif_pos (by linarith [h0.2]), concat_of_le hr]
    exact hp' (by dsimp only; linarith)
  · have h2 : (f r : ℝ) = (1 + smoothTransition (2 * r - 1)) / 2 := by
      simp [f, smoothTransition.one_of_one_le (x := 2 * (r : ℝ)) (by linarith)]
    rw [concat_of_ge h hr]
    split_ifs with h3
    · have h4 : smoothTransition (2 * r - 1) = 0 := by linarith [h1.1]
      rw [h4, ← h]
      exact hp' (by dsimp only; linarith)
    · exact hq' (by dsimp only; linarith)

end Motions

variable {m : ℕ} {x y z : UnorderedConfigurationSpace (Fin (2 * m)) ℂ} {L L' L'' : Set (Slice m)}
  {a a' a'' : Slice m → ℝ}

/-- Only the class of the path matters. -/
theorem JoinedAlong.of_homotopic {p q : Path x y} (h : JoinedAlong p L a L' a')
    (H : p.Homotopic q) : JoinedAlong q L a L' a' := by
  obtain ⟨c, p', hc, hp', H', h⟩ := h
  exact ⟨c, p', hc, hp', H'.trans H, h⟩

/-- **The motion may be changed in its class.** -/
theorem JoinedAlong.areJoined (hm : 1 ≤ m) {p : Path x y} (h : JoinedAlong p L a L' a')
    {c : ℝ → Fin (2 * m) → ℂ} (hc : ContDiff ℝ ∞ c) {q : Path x y} (hq : HasTrace c q)
    (H : q.Homotopic p) : AreJoined (fibreVolume m) (fun r => fibre m (c r)) L a L' a' := by
  obtain ⟨c₀, q₀, hc₀, hq₀, H₀, h⟩ := h
  obtain ⟨e, b, hb, hi, hb0, hb1, hbe⟩ := exists_deformation hc₀ hc hq₀ hq (H₀.trans H.symm)
  have h1 : ∀ μ : Fin (2 * m) → ℂ, fibre m (centre μ) = fibre m μ := fun μ => by
    rw [← fibre_centred hm μ]
    congr 1
    funext k
    simp [centre_apply, centred]
  refine (AreJoined.of_square (isTameFamily_fibreEquation hm) (isVolumeFamily_fibreEquation hm) hb
    hi (fun s _ => (hbe s).1) (fun s _ => (hbe s).2) (h.congr fun r _ => ?_)).congr fun r hr => ?_
  · rw [level_fibreEquation hm, hb0, h1]
  · have h2 := (hq ⟨r, hr⟩).1
    rw [level_fibreEquation hm, hb1, h1]
    exact fibre_eq_of_range_eq h2 (h2.comp e.injective) (EquivLike.range_comp _ e)

/-- **Classes of paths over which submanifolds are joined can be composed.** -/
theorem JoinedAlong.trans {p : Path x y} {q : Path y z} (h : JoinedAlong p L a L' a')
    (h' : JoinedAlong q L' a' L'' a'') : JoinedAlong (p.trans q) L a L'' a'' := by
  obtain ⟨c, p', hc, hp', H, h⟩ := h
  obtain ⟨c', q', hc', hq', H', h'⟩ := h'
  have h0 := hp' 1
  have h0' := hq' 0
  rw [Path.target, Icc.coe_one] at h0
  rw [Path.source, Icc.coe_zero] at h0'
  obtain ⟨e, he⟩ := exists_perm_of_isConfigurationOf h0 h0'
  obtain ⟨q₁, hq₁, H₁⟩ := exists_hasTrace_concat hp' (hasTrace_comp_perm hq' e) he
  have hce : ContDiff ℝ ∞ fun s => c' s ∘ e := contDiff_pi.2 fun k => contDiff_pi.1 hc' (e k)
  have hcc : ContDiff ℝ ∞ (concat c fun s => c' s ∘ e) := by
    have h1 : ContDiff ℝ ∞ fun r : ℝ => smoothTransition (2 * r) :=
      smoothTransition.contDiff.comp (by fun_prop)
    have h2 : ContDiff ℝ ∞ fun r : ℝ => smoothTransition (2 * r - 1) :=
      smoothTransition.contDiff.comp (by fun_prop)
    exact (hc.comp h1).add ((hce.comp h2).sub contDiff_const)
  refine ⟨_, q₁, hcc, hq₁, H₁.trans (H.hcomp H'), h.trans h' (fun r hr => ?_) fun r hr => ?_⟩
  · rw [concat_of_le hr.2]
  · have h1 := (hq' ⟨_, smoothTransition_mem (2 * r - 1)⟩).1
    rw [concat_of_ge he hr.1]
    exact (fibre_eq_of_range_eq h1 (h1.comp e.injective) (EquivLike.range_comp _ e)).symm

/-- **They can be reversed.** -/
theorem JoinedAlong.symm {p : Path x y} (h : JoinedAlong p L a L' a') :
    JoinedAlong p.symm L' a' L a := by
  obtain ⟨c, p', hc, hp', H, h⟩ := h
  exact ⟨fun r => c (1 - r), p'.symm, hc.comp (by fun_prop), fun r => hp' (unitInterval.symm r),
    H.symm₂, h.symm⟩

end SeidelSmith
