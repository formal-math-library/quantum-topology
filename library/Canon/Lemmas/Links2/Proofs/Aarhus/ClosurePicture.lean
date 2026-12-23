import Canon.Lemmas.Aarhus.Closure.Picture
import Canon.Published2.StringLinkClosure

/-!
# Closure pictures

The proofs give a closure of a string link by curves in coordinates, with the times at which each of
them runs through the box.

## Main results

* `Published2.Links.Aarhus.isClosurePicture_iff`: curves with given times form such a picture
  exactly if they are a closure of a string link and pass the end points of the box at these times.
-/

open Aarhus.Closure Set Function
open scoped Manifold Real

namespace Published2.Links.Aarhus

variable {n : ℕ} {p : Fin n → ℝ} {h : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ} {a b : Fin n → ℝ}

/-- The curves of a closure picture form a closure of the tangle that the box cuts out. -/
theorem isClosure_of_isClosurePicture (hP : IsClosurePicture p h γ a b) :
    StringLinkClosure.IsClosure p hP.tangle hP.isLink.link := by
  refine ⟨⟨rfl, fun i => ⟨hP.tangle_arc_zero i, hP.tangle_arc_one i⟩⟩, fun i =>
    ⟨IsClosurePicture.time a b i, ?_, fun s _ t _ hst => ?_, fun s _ => rfl, fun t ht => ?_⟩⟩
  · unfold IsClosurePicture.time
    fun_prop
  · have := hP.a_lt_b i
    unfold IsClosurePicture.time
    nlinarith
  · have h0 : IsClosurePicture.time a b i 0 = a i := by simp [IsClosurePicture.time]
    have h1 : IsClosurePicture.time a b i 1 = b i := by simp [IsClosurePicture.time]
    rw [h0, h1] at ht
    exact hP.outside i t ht

/-- **Curves have times with which they are a closure picture exactly if they are a closure of a
string link** with the same end points and in a box of the same height. -/
theorem exists_isClosurePicture_iff (p : Fin n → ℝ) (h : ℝ) (γ : Fin n → ℝ → ℝ × ℝ × ℝ) :
    (∃ a b, IsClosurePicture p h γ a b) ↔
      ∃ (T : TangleB n 0) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), T.height = h ∧
        (∀ i t, K i t = TangleB.toSpace (γ i t)) ∧ StringLinkClosure.IsClosure p T K := by
  constructor
  · rintro ⟨a, b, hP⟩
    exact ⟨hP.tangle, hP.isLink.link, rfl, fun i t => rfl, isClosure_of_isClosurePicture hP⟩
  · rintro ⟨T, K, rfl, hγ, hp, hK⟩
    choose f hfc hfm hfe hfo using hK
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hγ' : γ = fun i t => TangleB.spaceEquiv.symm (K i t) := by
      funext i t
      rw [hγ]
      exact (TangleB.spaceEquiv.symm_apply_apply (γ i t)).symm
    have hγf (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : γ i (f i s) = T.arc i s :=
      TangleB.spaceEquiv.injective ((hγ i _).symm.trans (hfe i s hs))
    have hlink : IsLinkCurves γ := hγ' ▸ isLinkCurves_coords K
    refine ⟨fun i => f i 0, fun i => f i 1, hlink, T.height_pos, fun i j he => ?_, fun i => ?_,
      fun i => hfm i m0 m1 one_pos, fun i => ?_, fun i => (hγf i m0).trans (hp.2 i).1,
      fun i => (hγf i m1).trans (hp.2 i).2, fun i t ht => ?_, fun i t ht => ?_⟩
    · exact (T.arc_injective i j 0 m0 0 m0 (by rw [(hp.2 i).1, (hp.2 j).1, he])).1
    · have h0 := T.arc_zero_mem i
      rw [(hp.2 i).1, hp.1] at h0
      exact ⟨h0.1, h0.2.1⟩
    · by_contra! hlt
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one (hfc i)
        ⟨by linarith [Real.pi_pos], hlt⟩
      have h0 : T.arc i s = T.arc i 0 := by
        rw [← hγf i hs, ← hγf i m0, hfs, hlink.periodic i]
      obtain rfl := (T.arc_injective i i s hs 0 m0 h0).2
      linarith [Real.pi_pos]
    · obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo zero_le_one (hfc i) ht
      rw [hγf i (Ioo_subset_Icc_self hs), ← hp.1]
      exact T.arc_mem_openBox i s hs
    · have h0 := hfo i t ht
      rw [hγ, hp.1] at h0
      exact h0

/-- The times of a closure picture are determined by the end points of the box: two times at which
the curves pass the same end points, the second within one period after the first, give a closure
picture too. -/
theorem isClosurePicture_of_times {a' b' : Fin n → ℝ} (hP : IsClosurePicture p h γ a' b')
    (hab : ∀ i, a i < b i ∧ b i < a i + 2 * π) (ha : ∀ i, γ i (a i) = (p i, 0, h))
    (hb : ∀ i, γ i (b i) = (p i, 0, 0)) : IsClosurePicture p h γ a b := by
  have key (i : Fin n) : ∃ k : ℤ, a i = a' i + k * (2 * π) ∧ b i = b' i + k * (2 * π) := by
    obtain ⟨-, k, hk⟩ := hP.isLink.injective i i _ _ ((ha i).trans (hP.top i).symm)
    obtain ⟨-, l, hl⟩ := hP.isLink.injective i i _ _ ((hb i).trans (hP.bottom i).symm)
    have h1 := hab i
    have h2 := hP.a_lt_b i
    have h3 := hP.b_lt i
    have h4 : ((l - k : ℤ) : ℝ) * (2 * π) < 1 * (2 * π) := by push_cast; linarith
    have h5 : -1 * (2 * π) < ((l - k : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
    have h6 : l - k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h4 Real.two_pi_pos.le
    have h7 : -1 < l - k := by exact_mod_cast lt_of_mul_lt_mul_right h5 Real.two_pi_pos.le
    obtain rfl : l = k := by omega
    exact ⟨l, by linarith, by linarith⟩
  have hγ (i : Fin n) (k : ℤ) (t : ℝ) : γ i (t - k * (2 * π)) = γ i t :=
    (hP.isLink.periodic i).sub_int_mul_eq k
  refine ⟨hP.isLink, hP.height_pos, hP.inj, hP.mem, fun i => (hab i).1, fun i => (hab i).2, ha, hb,
    fun i t ht => ?_, fun i t ht => ?_⟩ <;> obtain ⟨k, hk, hl⟩ := key i <;> rw [← hγ i k t]
  · exact hP.inside i _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact hP.outside i _ ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- **Closure pictures.** Curves with two times for each of them form a closure picture exactly if
the curves are a closure of a string link with the same end points and in a box of the same height,
and the times are those of the upper and the lower end points, the second within one period after
the first. -/
theorem isClosurePicture_iff (p : Fin n → ℝ) (h : ℝ) (γ : Fin n → ℝ → ℝ × ℝ × ℝ)
    (a b : Fin n → ℝ) :
    IsClosurePicture p h γ a b ↔
      (∃ (T : TangleB n 0) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), T.height = h ∧
        (∀ i t, K i t = TangleB.toSpace (γ i t)) ∧ StringLinkClosure.IsClosure p T K) ∧
      ∀ i, γ i (a i) = (p i, 0, h) ∧ γ i (b i) = (p i, 0, 0) ∧ a i < b i ∧ b i < a i + 2 * π := by
  refine ⟨fun hP => ⟨(exists_isClosurePicture_iff p h γ).1 ⟨a, b, hP⟩, fun i =>
    ⟨hP.top i, hP.bottom i, hP.a_lt_b i, hP.b_lt i⟩⟩, fun ⟨hT, hab⟩ => ?_⟩
  obtain ⟨a', b', hP⟩ := (exists_isClosurePicture_iff p h γ).2 hT
  exact isClosurePicture_of_times hP (fun i => (hab i).2.2) (fun i => (hab i).1)
    fun i => (hab i).2.1

end Published2.Links.Aarhus
