/-
Lemmas only: the tangent of a rim next to a straight line where the signs change.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Weighted
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SignDirection

/-!
# Rims next to a straight line

At a vertex with a free axis `C` let a face normal to `B` have the sign `-a`.  A point is followed
against the direction of the sector to the plane of that face, and `rimCoord` is the distance of
the landing point from the vertex along `A`, into the face.  Where it is not negative the face is
weighted on both sides, where it is not positive one of the other sign is.  So `-a` times it has
the signs of the faces, and every function with these signs changes along the level in the same
sense.

## Main definitions

* `FloerLinks.Lattice.rimCoord`

## Main results

* `FloerLinks.Lattice.IsPlanarAt.weighted_of_rimCoord`
* `FloerLinks.Lattice.IsPlanarAt.fderiv_rim_neg`
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

/-- The coordinate along `A`, into the face of `o'` normal to `B`, of the landing point on the plane
of that face of a point followed against the direction `d`. -/
def rimCoord (v : Vertex) (o' : Octant) (A B : Plane) (d : Plane → ℤ) (q : ℝ × ℝ × ℝ) : ℝ :=
  sideSgn (o'.side A) * (pointCoord A q - normalCoord A v -
    (d A : ℝ) * d B * (pointCoord B q - normalCoord B v))

/-- The opposite side has the opposite sign. -/
theorem sideSgn_not (u : Bool) : sideSgn (!u) = -sideSgn u := by cases u <;> norm_num [sideSgn]

variable {sheets : Set Square} {neg : Square → Bool} {v : Vertex} {o o' : Octant} {A B C : Plane}
  {d : Plane → ℤ} {a : ℝ} {q W : ℝ × ℝ × ℝ} {G : ℝ × ℝ × ℝ → ℝ}

/-- The landing coordinate has a constant differential. -/
theorem hasFDerivAt_rimCoord (q : ℝ × ℝ × ℝ) : ∃ T : ℝ × ℝ × ℝ →L[ℝ] ℝ,
    HasFDerivAt (rimCoord v o' A B d) T q ∧ ∀ w,
      T w = sideSgn (o'.side A) * (pointCoord A w - (d A : ℝ) * d B * pointCoord B w) := by
  let P : Plane → ℝ × ℝ × ℝ →L[ℝ] ℝ := fun r => match r with
    | .yz => ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    | .xz => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    | .xy => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hP : ∀ r, ⇑(P r) = pointCoord r := fun r => by cases r <;> rfl
  refine ⟨sideSgn (o'.side A) • (P A - ((d A : ℝ) * d B) • P B), ?_, fun w => by simp [hP]⟩
  have h := (((P A).hasFDerivAt (x := q)).sub_const (normalCoord A v : ℝ)).sub
    ((((P B).hasFDerivAt (x := q)).sub_const (normalCoord B v : ℝ)).const_mul ((d A : ℝ) * d B))
  simp only [hP] at h
  exact h.const_mul (sideSgn (o'.side A))

/-- **The faces near a point by the side of its landing point.** -/
theorem IsPlanarAt.weighted_of_rimCoord (h : IsPlanarAt sheets neg v o A B C)
    (hac : IsAcuteAt sheets v) (hd : IsDirection sheets v o d) (ho' : SameSector sheets v o o')
    (he : IsExposed sheets v o' B) (hunit : faceUnit sheets neg v o' B = -a)
    (hex : ∃ b r, SameSector sheets v o b ∧ IsExposed sheets v b r ∧
      faceUnit sheets neg v b r = a)
    (ha : a ≠ 0) (h₀ : 0 < sectorFun sheets v o q) (h₁ : sectorFun sheets v o q < 1) :
    (0 ≤ rimCoord v o' A B d q → ¬IsShareOfSign sheets neg v o q a) ∧
      (rimCoord v o' A B d q ≤ 0 → ¬IsShareOfSign sheets neg v o q (-a)) := by
  classical
  have hall : ∀ r : Plane, r = A ∨ r = B ∨ r = C := fun r => by
    have := h.ne; have := h.neA; have := h.neB
    cases r <;> cases A <;> cases B <;> cases C <;> simp_all
  have hne : a ≠ -a := fun e => ha (by linarith)
  -- octants are given by their sides on the three axes
  have hext : ∀ {b c : Octant}, b.side A = c.side A → b.side B = c.side B →
      b.side C = c.side C → b = c := fun hA hB hC => Octant.ext_side fun r => by
    rcases hall r with rfl | rfl | rfl
    exacts [hA, hB, hC]
  have hflipA : ∀ b : Octant, (b.flip A).side A = !b.side A ∧ (b.flip A).side B = b.side B ∧
      (b.flip A).side C = b.side C := fun b => ⟨Octant.side_flip_self _ _,
    Octant.side_flip_of_ne _ h.ne.symm, Octant.side_flip_of_ne _ h.neA.symm⟩
  have hflipB : ∀ b : Octant, (b.flip B).side A = b.side A ∧ (b.flip B).side B = !b.side B ∧
      (b.flip B).side C = b.side C := fun b => ⟨Octant.side_flip_of_ne _ h.ne,
    Octant.side_flip_self _ _, Octant.side_flip_of_ne _ h.neB.symm⟩
  set x := o'.side A
  set y := o'.side B
  set Q := (o'.flip A).flip B
  have hexit : ∀ {b r}, SameSector sheets v o b → ¬SameSector sheets v o (b.flip r) →
      IsExposed sheets v b r := fun hb hn =>
    by_contra fun he => hn (hb.trans (SameSector.flip he))
  have hout : ∀ {b r}, SameSector sheets v o b → IsExposed sheets v b r →
      ¬SameSector sheets v o (b.flip r) := fun hb he hs =>
    (hac.sameSector_flip_iff.1 (hb.symm.trans hs)) he
  -- membership does not see the free axis
  have hfree : ∀ {b c : Octant}, b.side A = c.side A → b.side B = c.side B →
      (SameSector sheets v o b ↔ SameSector sheets v o c) := fun {b c} hA hB => by
    by_cases hC : b.side C = c.side C
    · rw [hext hA hB hC]
    have hc : c = b.flip C := hext
      (by rw [Octant.side_flip_of_ne _ h.neA]; exact hA.symm)
      (by rw [Octant.side_flip_of_ne _ h.neB]; exact hB.symm)
      (by rw [Octant.side_flip_self]; revert hC; cases b.side C <;> cases c.side C <;> simp)
    subst hc
    exact ⟨fun hs => h.sameSector_flip hs, fun hs => by simpa using h.sameSector_flip hs⟩
  have hmem : ∀ b : Octant, SameSector sheets v o b ↔
      if b.side B = y then (b.side A = x ∨ SameSector sheets v o (o'.flip A))
      else (b.side A ≠ x ∧ SameSector sheets v o Q) := by
    intro b
    by_cases hB : b.side B = y
    · rw [if_pos hB]
      by_cases hA : b.side A = x
      · exact iff_of_true ((hfree hA hB).2 ho') (.inl hA)
      · rw [hfree (c := o'.flip A) (by
          rw [(hflipA o').1]; exact Bool.eq_not.2 hA)
          (by rw [(hflipA o').2.1]; exact hB)]
        simp [hA]
    · rw [if_neg hB]
      have hB' : b.side B = !y := Bool.eq_not.2 hB
      by_cases hA : b.side A = x
      · refine iff_of_false (fun hs => hout ho' he ?_) fun hc => hc.1 hA
        exact (hfree (hA.trans (hflipB o').1.symm) (hB'.trans (hflipB o').2.1.symm)).1 hs
      · rw [hfree (c := Q) (by
          rw [(hflipB _).1, (hflipA o').1]
          exact Bool.eq_not.2 hA)
          (by rw [(hflipB _).2.1, (hflipA o').2.1]; exact hB')]
        simp [hA]
  have hQ : SameSector sheets v o Q → SameSector sheets v o (o'.flip A) := fun hs => by
    by_contra hn
    have := hac Q o' B (hs.symm.trans ho') (hexit hs (by rwa [Octant.flip_flip])) he
    rw [(hflipB _).2.1, (hflipA o').2.1] at this
    simp at this
  -- a weighted face has one side in the sector with a weight and one off it
  have hw : ∀ {c : Octant}, 0 < octantWeight v c q ↔
      ∀ r, -1 / 4 < sideSgn (c.side r) * (pointCoord r q - normalCoord r v) := fun {c} => by
    simp only [octantWeight_pos_iff, sideWeight_pos_iff]
  obtain ⟨b₀, hb₀, hwb₀⟩ : ∃ b, SameSector sheets v o b ∧ 0 < octantWeight v b q := by
    obtain ⟨b, hb, hne⟩ := exists_ne_zero_of_sum_ne_zero (h₀.ne' : sectorFun sheets v o q ≠ 0)
    exact ⟨b, mem_sector.1 hb, (octantWeight_nonneg v b q).lt_of_ne' hne⟩
  obtain ⟨b₁, hb₁, hwb₁⟩ : ∃ b, ¬SameSector sheets v o b ∧ 0 < octantWeight v b q := by
    have hs := sum_octantWeight v q
    rw [← sum_add_sum_compl (sector sheets v o), ← sectorFun] at hs
    obtain ⟨b, hb, hne⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ b ∈ (sector sheets v o)ᶜ, octantWeight v b q ≠ 0 by linarith)
    exact ⟨b, fun hs' => by simp [mem_sector, hs'] at hb,
      (octantWeight_nonneg v b q).lt_of_ne' hne⟩
  rw [hw] at hwb₀ hwb₁
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, sideSgn x * (pointCoord A q - normalCoord A v) = ξ := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, sideSgn y * (pointCoord B q - normalCoord B v) = ζ := ⟨_, rfl⟩
  have hside : ∀ (c : Octant) r, sideSgn (c.side r) * (pointCoord r q - normalCoord r v) =
      if r = A then (if c.side A = x then ξ else -ξ)
      else if r = B then (if c.side B = y then ζ else -ζ)
      else sideSgn (c.side C) * (pointCoord C q - normalCoord C v) := by
    intro c r
    rcases hall r with rfl | rfl | rfl
    · rw [if_pos rfl]
      split_ifs with hc
      · rw [hc, hξ]
      · rw [Bool.eq_not.2 hc, sideSgn_not, neg_mul, hξ]
    · rw [if_neg h.ne.symm, if_pos rfl]
      split_ifs with hc
      · rw [hc, hζ]
      · rw [Bool.eq_not.2 hc, sideSgn_not, neg_mul, hζ]
    · rw [if_neg h.neA.symm, if_neg h.neB.symm]
  -- the sides of the weighted octants on the free axis
  obtain ⟨o₁, hoA, hoB, hoC⟩ : ∃ o₁ : Octant, o₁.side A = x ∧ o₁.side B = y ∧
      -1 / 4 < sideSgn (o₁.side C) * (pointCoord C q - normalCoord C v) := by
    by_cases hC : b₀.side C = o'.side C
    · exact ⟨o', rfl, rfl, hC ▸ hwb₀ C⟩
    · refine ⟨o'.flip C, Octant.side_flip_of_ne _ h.neA, Octant.side_flip_of_ne _ h.neB, ?_⟩
      have hC' : b₀.side C = (o'.flip C).side C := by
        rw [Octant.side_flip_self]; exact Bool.eq_not.2 hC
      exact hC' ▸ hwb₀ C
  have ho₁ : SameSector sheets v o o₁ := (hfree hoA hoB).2 ho'
  -- weights of the octants around the axis
  have hpos : ∀ c : Octant, c.side C = o₁.side C →
      -1 / 4 < (if c.side A = x then ξ else -ξ) → -1 / 4 < (if c.side B = y then ζ else -ζ) →
      0 < octantWeight v c q := fun c hc hA hB => hw.2 fun r => by
    rcases hall r with rfl | rfl | rfl
    · rw [hside c, if_pos rfl]; exact hA
    · rw [hside c, if_neg h.ne.symm, if_pos rfl]; exact hB
    · rw [hc]; exact hoC
  have hxy : ∀ c : Octant, (∀ r, -1 / 4 < sideSgn (c.side r) *
      (pointCoord r q - normalCoord r v)) →
      -1 / 4 < (if c.side A = x then ξ else -ξ) ∧ -1 / 4 < (if c.side B = y then ζ else -ζ) := by
    intro c hc
    have h₁ := hc A
    have h₂ := hc B
    rw [hside, if_pos rfl] at h₁
    rw [hside, if_neg h.ne.symm, if_pos rfl] at h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨hb₀A, hb₀B⟩ := hxy b₀ hwb₀
  obtain ⟨hb₁A, hb₁B⟩ := hxy b₁ hwb₁
  rw [hmem] at hb₀ hb₁
  -- the signs of the two kinds of faces
  have hu : ∀ {b c : Octant} {r : Plane}, SameSector sheets v o b → IsExposed sheets v b r →
      b.side A = c.side A → b.side B = c.side B → SameSector sheets v o c →
      IsExposed sheets v c r → faceUnit sheets neg v b r = faceUnit sheets neg v c r := by
    intro b c r hb hbe hA hB hc hce
    by_cases hC : b.side C = c.side C
    · rw [hext hA hB hC]
    have hcb : c = b.flip C := hext (by rw [Octant.side_flip_of_ne _ h.neA]; exact hA.symm)
      (by rw [Octant.side_flip_of_ne _ h.neB]; exact hB.symm)
      (by rw [Octant.side_flip_self]; revert hC; cases b.side C <;> cases c.side C <;> simp)
    subst hcb
    simp only [faceUnit, h.sign b r hb hbe]
  have he₁ : IsExposed sheets v o₁ B := hexit ho₁ fun hs => by
    rw [hmem, (hflipB o₁).2.1, (hflipB o₁).1, hoA, hoB, if_neg (Bool.not_ne_self _)]
      at hs
    exact hs.1 rfl
  have hopp : -1 / 4 < ξ → -1 / 4 < ζ → ζ < 1 / 4 → ¬IsShareOfSign sheets neg v o q a := by
    intro h₁ h₂ h₃ hS
    have := hS o₁ B ho₁ he₁ (hpos _ rfl (by rwa [if_pos hoA]) (by rwa [if_pos hoB]))
      (hpos _ (hflipB o₁).2.2 (by rwa [(hflipB o₁).1, if_pos hoA]) (by
        rw [(hflipB o₁).2.1, hoB, if_neg (Bool.not_ne_self _)]; linarith))
    rw [hu ho₁ he₁ hoA hoB ho' he, hunit] at this
    exact hne this.symm
  have hd2 : ∀ {b r}, SameSector sheets v o b → IsExposed sheets v b r →
      (d r : ℝ) = -sideSgn (b.side r) := fun {b r} hb hbe => by
    rw [hd.2 b r hb hbe]
    cases b.side r <;> simp [sideSgn]
  have hdB : (d B : ℝ) = -sideSgn y := hd2 ho' he
  have hL : rimCoord v o' A B d q = ξ + sideSgn x * (d A : ℝ) * ζ := by
    rw [rimCoord, hdB, ← hξ, ← hζ]
    ring
  obtain ⟨bx, rx, hbx, hbxe, hbxu⟩ := hex
  rw [hL]
  by_cases hP : SameSector sheets v o (o'.flip A)
  · simp only [hP, or_true] at hb₀ hb₁
    by_cases hQm : SameSector sheets v o Q
    · -- three quarters
      simp only [hQm, and_true] at hb₀ hb₁
      have hB1 : ¬b₁.side B = y := fun e => hb₁ (by rw [if_pos e]; trivial)
      rw [if_neg hB1, not_not] at hb₁
      rw [if_pos hb₁] at hb₁A
      rw [if_neg hB1] at hb₁B
      have h0 : ξ < 1 / 4 ∨ -1 / 4 < ζ := by
        by_cases e : b₀.side B = y
        · exact .inr (by rwa [if_pos e] at hb₀B)
        · rw [if_neg e] at hb₀
          rw [if_neg hb₀] at hb₀A
          exact .inl (by linarith)
      have hQe : IsExposed sheets v Q A := hexit hQm fun hs => hout ho' he (by
        refine (hfree ?_ ?_).1 hs
        · rw [(hflipA Q).1, (hflipB _).1, (hflipA o').1, (hflipB o').1]; simp
        · rw [(hflipA Q).2.1, (hflipB _).2.1, (hflipA o').2.1, (hflipB o').2.1])
      have hdA : (d A : ℝ) = sideSgn x := by
        rw [hd2 hQm hQe, (hflipB _).1, (hflipA o').1, sideSgn_not, neg_neg]
      rw [hdA, sideSgn_mul_self, one_mul]
      refine ⟨fun hl => hopp hb₁A (h0.elim (fun e => by linarith) id) (by linarith),
        fun hl hS => ?_⟩
      have hξ₁ : ξ < 1 / 4 := h0.elim id fun e => by linarith
      obtain ⟨o₂, hA₂, hB₂, hC₂⟩ : ∃ o₂ : Octant, o₂.side A = (!x) ∧ o₂.side B = (!y) ∧
          o₂.side C = o₁.side C :=
        ⟨(o₁.flip A).flip B, by rw [(hflipB _).1, (hflipA _).1, hoA],
          by rw [(hflipB _).2.1, (hflipA _).2.1, hoB], by rw [(hflipB _).2.2, (hflipA _).2.2]⟩
      have hm₂ : SameSector sheets v o o₂ := (hfree (by rw [hA₂, (hflipB _).1, (hflipA o').1])
        (by rw [hB₂, (hflipB _).2.1, (hflipA o').2.1])).2 hQm
      have he₂ : IsExposed sheets v o₂ A := hexit hm₂ fun hs => hout ho' he (by
        refine (hfree ?_ ?_).1 hs
        · rw [(hflipA o₂).1, hA₂, (hflipB o').1]; simp [x]
        · rw [(hflipA o₂).2.1, hB₂, (hflipB o').2.1])
      have hx' : (!x) ≠ x := Bool.not_ne_self x
      have hy' : (!y) ≠ y := Bool.not_ne_self y
      have hval := hS o₂ A hm₂ he₂
        (hpos _ hC₂ (by rw [hA₂, if_neg hx']; linarith) (by rw [hB₂, if_neg hy']; linarith))
        (hpos _ ((hflipA o₂).2.2.trans hC₂)
          (by rw [(hflipA o₂).1, hA₂, Bool.not_not, if_pos rfl]; exact hb₁A)
          (by rw [(hflipA o₂).2.1, hB₂, if_neg hy']; linarith))
      -- a face of the sign `a` is of this kind
      have hb := hbx
      rw [hmem] at hb
      rcases hall rx with rfl | rfl | rfl
      · have hs : bx.side rx = Q.side rx := by
          have := hac bx Q rx (hbx.symm.trans hQm) hbxe hQe
          exact this
        have hsB : bx.side B = Q.side B := by
          rw [(hflipB _).2.1, (hflipA o').2.1]
          refine Bool.eq_not.2 fun e => hout hbx hbxe ?_
          rw [hmem, (hflipA bx).2.1, e, if_pos rfl]
          exact .inr hP
        rw [hu hm₂ he₂ (hA₂.trans (by rw [(hflipB _).1, (hflipA o').1]))
          (hB₂.trans (by rw [(hflipB _).2.1, (hflipA o').2.1])) hQm hQe,
          ← hu hbx hbxe hs hsB hQm hQe, hbxu] at hval
        exact hne hval
      · have hs : bx.side rx = y := hac bx o' rx (hbx.symm.trans ho') hbxe he
        have hsA : bx.side A = x := by
          by_contra e
          refine hout hbx hbxe ?_
          rw [hmem, (hflipB bx).2.1, hs, (hflipB bx).1, if_neg hy']
          exact ⟨e, hQm⟩
        rw [hu hbx hbxe hsA hs ho' he, hunit] at hbxu
        exact hne hbxu.symm
      · exact h.free bx hbx hbxe
    · -- a half
      simp only [hQm, and_false] at hb₀ hb₁
      have hB0 : b₀.side B = y := by_contra fun e => by rw [if_neg e] at hb₀; exact hb₀
      have hB1 : ¬b₁.side B = y := fun e => hb₁ (by rw [if_pos e]; trivial)
      rw [if_pos hB0] at hb₀B
      rw [if_neg hB1] at hb₁B
      have hdA : d A = 0 := (hd.1 A).2 fun b hb hbe => hout hb hbe (by
        rw [hmem] at hb ⊢
        rw [(hflipA b).2.1]
        split_ifs at hb ⊢ with e
        · exact .inr hP
        · exact absurd hb.2 hQm)
      rw [hdA, Int.cast_zero, mul_zero, zero_mul, add_zero]
      refine ⟨fun hl => hopp (by linarith) hb₀B (by linarith), fun hl hS => ?_⟩
      obtain ⟨o₂, hA₂, hB₂, hC₂⟩ : ∃ o₂ : Octant, o₂.side A = (!x) ∧ o₂.side B = y ∧
          o₂.side C = o₁.side C :=
        ⟨o₁.flip A, by rw [(hflipA _).1, hoA], by rw [(hflipA _).2.1, hoB], (hflipA _).2.2⟩
      have hm₂ : SameSector sheets v o o₂ :=
        (hfree (hA₂.trans (hflipA o').1.symm) (hB₂.trans (hflipA o').2.1.symm)).2 hP
      have hy' : (!y) ≠ y := Bool.not_ne_self y
      have hx' : (!x) ≠ x := Bool.not_ne_self x
      have he₂ : IsExposed sheets v o₂ B := hexit hm₂ fun hs => by
        rw [hmem, (hflipB o₂).2.1, hB₂, if_neg hy'] at hs
        exact hQm hs.2
      have hval := hS o₂ B hm₂ he₂
        (hpos _ hC₂ (by rw [hA₂, if_neg hx']; linarith) (by rw [hB₂, if_pos rfl]; exact hb₀B))
        (hpos _ ((hflipB o₂).2.2.trans hC₂)
          (by rw [(hflipB o₂).1, hA₂, if_neg hx']; linarith)
          (by rw [(hflipB o₂).2.1, hB₂, if_neg hy']; linarith))
      rcases hall rx with rfl | rfl | rfl
      · exact ((hd.1 rx).1 hdA bx hbx) hbxe
      · have hs : bx.side rx = y := hac bx o' rx (hbx.symm.trans ho') hbxe he
        by_cases hsA : bx.side A = x
        · rw [hu hbx hbxe hsA hs ho' he, hunit] at hbxu
          exact hne hbxu.symm
        · rw [hu hm₂ he₂ (hA₂.trans (Bool.eq_not.2 hsA).symm) (hB₂.trans hs.symm) hbx hbxe,
            hbxu] at hval
          exact hne hval
      · exact h.free bx hbx hbxe
  · -- a quarter
    have hQm : ¬SameSector sheets v o Q := fun e => hP (hQ e)
    simp only [hP, or_false, hQm, and_false] at hb₀ hb₁
    have hB0 : b₀.side B = y ∧ b₀.side A = x := by
      by_cases e : b₀.side B = y
      · exact ⟨e, by rwa [if_pos e] at hb₀⟩
      · rw [if_neg e] at hb₀; exact hb₀.elim
    rw [if_pos hB0.2] at hb₀A
    rw [if_pos hB0.1] at hb₀B
    have h1 : ξ < 1 / 4 ∨ ζ < 1 / 4 := by
      by_cases e : b₁.side B = y
      · rw [if_pos e] at hb₁
        rw [if_neg hb₁] at hb₁A
        exact .inl (by linarith)
      · rw [if_neg e] at hb₁B
        exact .inr (by linarith)
    have hAe : IsExposed sheets v o' A := hexit ho' hP
    have hdA : (d A : ℝ) = -sideSgn x := hd2 ho' hAe
    rw [hdA, mul_neg, sideSgn_mul_self, neg_one_mul]
    refine ⟨fun hl => hopp hb₀A hb₀B (h1.elim (fun e => by linarith) id), fun hl hS => ?_⟩
    have hξ₁ : ξ < 1 / 4 := h1.elim id fun e => by linarith
    have hx' : (!x) ≠ x := Bool.not_ne_self x
    have he₂ : IsExposed sheets v o₁ A := hexit ho₁ fun hs => hP
      ((hfree (by rw [(hflipA o₁).1, (hflipA o').1, hoA])
        (by rw [(hflipA o₁).2.1, (hflipA o').2.1, hoB])).1 hs)
    have hval := hS o₁ A ho₁ he₂ (hpos _ rfl (by rwa [if_pos hoA]) (by rwa [if_pos hoB]))
      (hpos _ (hflipA o₁).2.2 (by rw [(hflipA o₁).1, hoA, if_neg hx']; linarith)
        (by rwa [(hflipA o₁).2.1, if_pos hoB]))
    have hb := hbx
    rw [hmem] at hb
    simp only [hP, or_false, hQm, and_false] at hb
    have hbs : bx.side B = y ∧ bx.side A = x := by
      by_cases e : bx.side B = y
      · exact ⟨e, by rwa [if_pos e] at hb⟩
      · rw [if_neg e] at hb; exact hb.elim
    rcases hall rx with rfl | rfl | rfl
    · rw [hu ho₁ he₂ (hoA.trans hbs.2.symm) (hoB.trans hbs.1.symm) hbx hbxe, hbxu] at hval
      exact hne hval
    · rw [hu hbx hbxe hbs.2 hbs.1 ho' he, hunit] at hbxu
      exact hne hbxu.symm
    · exact h.free bx hbx hbxe

/-- **Every function with the signs of the faces falls into a face of the other sign.**  The
tangent `W` of the level is a step into the face along `A` corrected along the direction. -/
theorem IsPlanarAt.fderiv_rim_neg (h : IsPlanarAt sheets neg v o A B C)
    (hac : IsAcuteAt sheets v) (hd : IsDirection sheets v o d) (ho' : SameSector sheets v o o')
    (he : IsExposed sheets v o' B) (ha : a = 1 ∨ a = -1)
    (hunit : faceUnit sheets neg v o' B = -a) (hG : HasFaceSigns sheets neg v o A B C q G)
    (hF : sectorFun sheets v o q = 15 / 16) (hneg : ¬IsShareOfSign sheets neg v o q (-1))
    (hpos : ¬IsShareOfSign sheets neg v o q 1) (hA : |pointCoord A q - normalCoord A v| < 1 / 4)
    (hB : |pointCoord B q - normalCoord B v| < 1 / 4) (hWC : pointCoord C W = 0)
    (hlevel : fderiv ℝ (sectorFun sheets v o) q W = 0) {c : ℝ}
    (hWA : pointCoord A W = sideSgn (o'.side A) - c * d A)
    (hWB : pointCoord B W = -(c * d B)) :
    a * fderiv ℝ G q W < 0 := by
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  have hex : ∃ b r, SameSector sheets v o b ∧ IsExposed sheets v b r ∧
      faceUnit sheets neg v b r = a := by
    have hns : ¬IsShareOfSign sheets neg v o q (-a) := by
      rcases ha with rfl | rfl
      · exact hneg
      · rwa [neg_neg]
    unfold IsShareOfSign at hns
    push Not at hns
    obtain ⟨b, r, hb, hbe, -, -, hne⟩ := hns
    refine ⟨b, r, hb, hbe, ?_⟩
    rcases faceUnit_unit (sheets := sheets) (neg := neg) (v := v) b r with e | e <;>
      rcases ha with rfl | rfl <;> simp [e] at hne ⊢
  have hdB : (d B : ℝ) * d B = 1 := by
    rw [hd.2 o' B ho' he]
    cases o'.side B <;> simp
  have hσ := sideSgn_mul_self (o'.side A)
  set L := fun z => -a * rimCoord v o' A B d z
  have hLd : ∀ z w, fderiv ℝ L z w =
      -a * (sideSgn (o'.side A) * (pointCoord A w - (d A : ℝ) * d B * pointCoord B w)) :=
    fun z w => by
    obtain ⟨T, hT, hTw⟩ := hasFDerivAt_rimCoord (v := v) (o' := o') (A := A) (B := B) (d := d) z
    rw [show fderiv ℝ L z = (-a) • T from (hT.const_mul (-a)).fderiv, smul_apply, hTw, smul_eq_mul]
  have hLs : HasFaceSigns sheets neg v o A B C q L := by
    have hweighted := fun {z : ℝ × ℝ × ℝ} (hz : sectorFun sheets v o z = 15 / 16) =>
      h.weighted_of_rimCoord hac hd ho' he hunit hex ha0 (q := z) (by rw [hz]; norm_num)
        (by rw [hz]; norm_num)
    refine ⟨fun z _ => ?_, fun z _ hz hs => ?_, fun z _ hz hs => ?_, fun z _ hz _ _ w hw h0 => ?_⟩
    · obtain ⟨T, hT, -⟩ := hasFDerivAt_rimCoord (v := v) (o' := o') (A := A) (B := B) (d := d) z
      exact (hT.const_mul (-a)).differentiableAt
    · rcases ha with rfl | rfl
      · have := not_le.1 fun hl => (hweighted hz).2 hl hs
        simp only [L]; linarith
      · have := not_le.1 fun hl => (hweighted hz).1 hl hs
        simp only [L]; linarith
    · rcases ha with rfl | rfl
      · have := not_le.1 fun hl => (hweighted hz).1 hl hs
        simp only [L]; linarith
      · have := not_le.1 fun hl => (hweighted hz).2 hl (by rwa [neg_neg])
        simp only [L]; linarith
    · obtain ⟨hwC, hw0, hwl, -, -⟩ := hw
      rw [hLd, mul_eq_zero, mul_eq_zero] at h0
      have hk : pointCoord A w = (d A : ℝ) * d B * pointCoord B w := by
        rcases h0 with h0 | h0 | h0
        · exact absurd (neg_eq_zero.1 h0) ha0
        · simp [h0] at hσ
        · linarith
      -- such a vector is a multiple of the direction
      have hwd : w = (d B * pointCoord B w) • directionVec d := ext_axes h.ne h.neA h.neB
        (by cases A <;> simp [pointCoord, directionVec] at hk ⊢ <;> linarith)
        (by
          rw [show pointCoord B ((d B * pointCoord B w) • directionVec d) =
            d B * pointCoord B w * d B by cases B <;> simp [pointCoord, directionVec]]
          linear_combination -(pointCoord B w) * hdB)
        (by
          rw [hwC, show pointCoord C ((d B * pointCoord B w) • directionVec d) =
            d B * pointCoord B w * d C by cases C <;> simp [pointCoord, directionVec],
            (hd.1 C).2 fun b hb => h.free b hb, Int.cast_zero, mul_zero])
      have hslope := fderiv_sectorFun_neg hd (p := z) (by rw [hz]; norm_num) (by rw [hz]; norm_num)
      rw [hwd, map_smul, smul_eq_mul, mul_eq_zero] at hwl
      rcases hwl with e | e
      · exact hw0 (by rw [hwd, e, zero_smul])
      · exact hslope.ne e
  have hLW : fderiv ℝ L q W = -a := by
    rw [hLd, hWA, hWB]
    linear_combination (-a) * hσ - a * sideSgn (o'.side A) * c * (d A : ℝ) * hdB
  rcases ha with rfl | rfl
  · have hneg' : ∀ T : ℝ × ℝ × ℝ →L[ℝ] ℝ, T (-W) = -T W := fun T => map_neg T W
    have hWC' : pointCoord C (-W) = 0 := by cases C <;> simp [pointCoord] at hWC ⊢ <;> linarith
    have hl' : fderiv ℝ (sectorFun sheets v o) q (-W) = 0 := by rw [hneg', hlevel, neg_zero]
    have hpos' : 0 < fderiv ℝ L q (-W) := by rw [hneg', hLW]; norm_num
    have := (h.fderiv_pos_iff_signShare_pos hac hG hF hneg hpos hA hB hWC' hl').2
      ((h.fderiv_pos_iff_signShare_pos hac hLs hF hneg hpos hA hB hWC' hl').1 hpos')
    rw [hneg'] at this
    linarith
  · have := (h.fderiv_pos_iff_signShare_pos hac hG hF hneg hpos hA hB hWC hlevel).2
      ((h.fderiv_pos_iff_signShare_pos hac hLs hF hneg hpos hA hB hWC hlevel).1
        (by rw [hLW]; norm_num))
    linarith

end FloerLinks.Lattice
