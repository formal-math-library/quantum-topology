import Canon.Lemmas.LieSuper.Kac.OspModelFrame
import Canon.Lemmas.Links2.Proofs.LieSuper.HyperbolicFrame

/-!
# The standard hyperbolic frame of `osp(M|2n)`

The proofs on the orthosymplectic Lie superalgebra `osp(M|2n)` use one frame of its standard form.
It is an official hyperbolic frame, the one with the usual odd basis vectors and the isotropic
combinations of the pairs of even basis vectors.

## Main results

* `Published2.Links.Orthosymplectic.ofHypFrame_ospFrame_eq_iff`: which official frame it is.
-/

open Matrix LieSuper LieSuperalgebraB Published2.Orthosymplectic Published2.SuperLinear

namespace Published2.Links.Orthosymplectic

variable {K : Type*} [Field K] {ι : Type*} {ε : ι → ZMod 2} [Fintype ι] [DecidableEq ι]
  {G : Matrix ι ι K} {r : ℕ}

/-- An official hyperbolic frame of a coordinate space is determined by its vectors. -/
theorem hyperbolicFrame_ext {H H' : HyperbolicFrame (coordinateSpace K ε) (Matrix.toBilin' G) r}
    (hp : ∀ l, H.p l = H'.p l) (hq : ∀ l, H.q l = H'.q l) : H = H' := by
  have hd : H.degree = H'.degree := by
    funext l
    by_contra h
    have h0 : H.p l = 0 := funext fun a => by
      by_cases ha : ε a = H.degree l
      · rw [hp]
        exact H'.p_mem l a (ha ▸ h)
      · exact H.p_mem l a ha
    have h1 := H.form_q_p l l
    rw [h0, map_zero, if_pos rfl] at h1
    exact zero_ne_one h1
  obtain ⟨d, p, q, _⟩ := H
  obtain ⟨d', p', q', _⟩ := H'
  obtain rfl : d = d' := hd
  obtain rfl : p = p' := funext hp
  obtain rfl : q = q' := funext hq
  rfl

/-- **The standard frame.**  Let `I * I = -1` in a field in which `2` is not zero.  The frame of the
standard form of `osp(M|2n)` that the proofs use is the official hyperbolic frame of rank `n + m`
(for `2 m ≤ M`) whose first `n` pairs are the odd basis vectors `e_l` and `e_(n + l)` and whose last
`m` pairs are the even vectors `e_(2j) + I e_(2j+1)` and `(e_(2j) - I e_(2j+1)) / 2`. -/
theorem ofHypFrame_ospFrame_eq_iff [NeZero (2 : K)] {I : K} (hI : I * I = -1) {M m n : ℕ}
    (hm : 2 * m ≤ M)
    (H : HyperbolicFrame (coordinateSpace K (blockParity (Fin M) (Fin n ⊕ Fin n)))
      (Matrix.toBilin' (ospForm K M n)) (n + m)) :
    ofHypFrame (ospFrame I M m n hI hm) = H ↔
      (∀ l : Fin n, H.p (Fin.castAdd m l) = Pi.single (Sum.inr (Sum.inl l)) 1 ∧
        H.q (Fin.castAdd m l) = Pi.single (Sum.inr (Sum.inr l)) 1) ∧
      ∀ (j : Fin m) (a b : Fin M), a.val = 2 * j → b.val = 2 * j + 1 →
        H.p (Fin.natAdd n j) = Pi.single (Sum.inl a) 1 + I • Pi.single (Sum.inl b) 1 ∧
        H.q (Fin.natAdd n j) =
          (2 : K)⁻¹ • (Pi.single (Sum.inl a) 1 - I • Pi.single (Sum.inl b) 1) := by
  have hp1 (l : Fin n) : (ofHypFrame (ospFrame I M m n hI hm)).p (Fin.castAdd m l) =
      Pi.single (Sum.inr (Sum.inl l)) 1 := by
    simp [ofHypFrame, ospFrame, ospFrameP, oddP]
  have hq1 (l : Fin n) : (ofHypFrame (ospFrame I M m n hI hm)).q (Fin.castAdd m l) =
      Pi.single (Sum.inr (Sum.inr l)) 1 := by
    simp [ofHypFrame, ospFrame, ospFrameQ, oddQ]
  have hp2 (j : Fin m) (a b : Fin M) (ha : a.val = 2 * j) (hb : b.val = 2 * j + 1) :
      (ofHypFrame (ospFrame I M m n hI hm)).p (Fin.natAdd n j) =
        Pi.single (Sum.inl a) 1 + I • Pi.single (Sum.inl b) 1 := by
    obtain ⟨a, _⟩ := a
    obtain ⟨b, h⟩ := b
    subst ha hb
    simp [ofHypFrame, ospFrame, ospFrameP, evenP, h]
  have hq2 (j : Fin m) (a b : Fin M) (ha : a.val = 2 * j) (hb : b.val = 2 * j + 1) :
      (ofHypFrame (ospFrame I M m n hI hm)).q (Fin.natAdd n j) =
        (2 : K)⁻¹ • (Pi.single (Sum.inl a) 1 - I • Pi.single (Sum.inl b) 1) := by
    obtain ⟨a, _⟩ := a
    obtain ⟨b, h⟩ := b
    subst ha hb
    simp [ofHypFrame, ospFrame, ospFrameQ, evenQ, h]
  constructor
  · rintro rfl
    exact ⟨fun l => ⟨hp1 l, hq1 l⟩, fun j a b ha hb => ⟨hp2 j a b ha hb, hq2 j a b ha hb⟩⟩
  · rintro ⟨h1, h2⟩
    refine hyperbolicFrame_ext (fun l => ?_) fun l => ?_
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) l
      · rw [hp1, (h1 l).1]
      · have ha : 2 * j.val < M := by omega
        have hb : 2 * j.val + 1 < M := by omega
        rw [hp2 j ⟨_, ha⟩ ⟨_, hb⟩ rfl rfl, (h2 j ⟨_, ha⟩ ⟨_, hb⟩ rfl rfl).1]
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) l
      · rw [hq1, (h1 l).2]
      · have ha : 2 * j.val < M := by omega
        have hb : 2 * j.val + 1 < M := by omega
        rw [hq2 j ⟨_, ha⟩ ⟨_, hb⟩ rfl rfl, (h2 j ⟨_, ha⟩ ⟨_, hb⟩ rfl rfl).2]

end Published2.Links.Orthosymplectic
