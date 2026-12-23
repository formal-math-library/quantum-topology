/-
A dot passes over a seam.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Graphs

/-!
# A dot passes over a seam

* `FoamCat.SpaceFoam.areIsotopic_slideDot`: a dot moves to the other side of a seam which does not
  bound its facet.
-/

open Set
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {N : ℕ} {O : Finset ℕ} {c k : ℕ} {s t : ℝ} {z : ℂ}

/-- A vertical seam without the sign of its gap, and a dot which moves over it. -/
noncomputable def slidingLine (c : ℕ) (s : ℝ) : SpaceFoam Unit :=
  graphs {c} (fun _ _ => 0) fun _ => ⟨1 / 2 - s, 1 / 2⟩

/-- A vertical seam and a dot which moves over it. -/
noncomputable def slidingDot (N : ℕ) (O : Finset ℕ) (c : ℕ) (s : ℝ) : SpaceFoam Unit :=
  (slidingLine c s).scale fun k _ => sign N O k

theorem gap_slidingDot :
    (slidingDot N O c s).gap k z = sign N O k * if k = c then z.re else 1 := by
  simp [slidingDot, slidingLine, scale, graphs]

theorem gap_slidingDot_eq_zero (h : (slidingDot N O c s).gap k z = 0) : k = c ∧ z.re = 0 := by
  rw [gap_slidingDot, mul_eq_zero_iff_left (sign_ne_zero k)] at h
  by_cases hk : k = c
  · exact ⟨hk, by rwa [if_pos hk] at h⟩
  · rw [if_neg hk] at h
    exact absurd h one_ne_zero

theorem contDiff_slidingLine : ContDiff ℝ ∞ ((slidingLine c s).gap k) :=
  (contDiff_graphs (E := ℝ) (f := fun _ _ _ => 0) (fun s _ => ⟨1 / 2 - s, 1 / 2⟩)
    contDiff_const).comp (contDiff_const (c := s).prodMk contDiff_id)

theorem isSlice_slidingDot {I : Set ℝ} {w : List ℕ} (h : (slidingLine c s).IsSlice I t w) :
    (slidingDot N O c s).IsSlice I t w :=
  h.scale (fun _ => differentiable_const _) (fun _ => contDiff_slidingLine.differentiable (by simp))
    fun _ _ k => sign_ne_zero k

/-- The other slices carry the seam only. -/
theorem isSlice_slidingDot_of_ne (ht : t ≠ 1 / 2) : (slidingDot N O c s).IsSlice univ t [c] :=
  isSlice_slidingDot (isSlice_graphs (fun _ => contDiff_const) (by simp) (by simp)
    fun _ h => absurd h.symm ht)

theorem isNodeAt_slidingDot {b a j : ℕ} {x : ℝ} (h : 1 / 2 - s = x) (hx : x ≠ 0) :
    (slidingDot N O c s).IsNodeAt (fun _ => (b, a, j)) ⟨x, 1 / 2⟩ (.dot b a j) :=
  ⟨fun _ hk => hx (gap_slidingDot_eq_zero hk).2, (), congrArg (fun x : ℝ => (⟨x, 1 / 2⟩ : ℂ)) h,
    rfl, fun _ _ => rfl⟩

theorem isRow_slidingDot (hc : 0 < c ∧ c < N) :
    IsRow N O [c] fun k a => (slidingDot N O c s).gap k ⟨a, t⟩ := by
  refine IsPositiveRow.isRow (h := fun k a => if k = c then a else 1) ⟨[0], rfl, by simp, by simp,
    fun k => ⟨fun _ => 1, contDiff_const, fun _ => one_pos, fun a => ?_⟩⟩
    (fun k hk a => if_neg (by omega)) fun k a => gap_slidingDot
  by_cases hk : k = c
  · simp [rowProd, hk]
  · simp [rowProd, hk, Ne.symm hk]

/-- **A dot passes over a seam** which does not bound its facet by an isotopy. -/
theorem areIsotopic_slideDot {b a j : ℕ} (hc : 0 < c ∧ c < N) (hd : (Node.dot b a j).Fits N O)
    (h : c < b ∨ b + a < c) :
    AreIsotopic N O [c] [c] [([c], .dot b a j, [])] [([], .dot b a j, [c])] := by
  have hl : ∀ {s k l z}, k < l → (slidingDot N O c s).gap k z = 0 →
      (slidingDot N O c s).gap l z ≠ 0 := fun hkl hk hl =>
    hkl.ne ((gap_slidingDot_eq_zero hk).1.trans (gap_slidingDot_eq_zero hl).1.symm)
  refine IsModel.areIsotopic (κ := fun _ => (b, a, j)) (F := slidingDot N O c)
    ⟨fun k => contDiff_const.mul ((contDiff_slidingLine (s := 0)).comp contDiff_snd),
      fun i => Complex.equivRealProdCLM.symm.contDiff.comp
        ((contDiff_const.sub contDiff_id).prodMk contDiff_const), fun s k hk z => ?_,
      ⟨isRow_slidingDot hc, fun _ _ _ _ => rfl⟩, ⟨isRow_slidingDot hc, fun _ _ _ _ => rfl⟩,
      fun s _ k z _ _ hz h => ?_, fun s _ k z _ _ hz => .inl ?_,
      fun s _ k l z _ _ hkl h h' => (hl hkl h h').elim,
      fun s _ k l m z _ _ hkl _ h h' => (hl hkl h h').elim, fun s hs i b' a' j' hi => ?_⟩ ?_ ?_
  · rw [gap_slidingDot, sign, if_pos (by tauto), if_neg (by omega), one_mul]
  · rw [(gap_slidingDot_eq_zero h).2] at hz
    norm_num at hz
  · obtain ⟨rfl, -⟩ := gap_slidingDot_eq_zero hz
    change dx (fun z => sign N O k * (slidingLine k s).gap k z) z ≠ 0
    rw [dx_mul (differentiableAt_const _) (contDiff_slidingLine.differentiable (by simp) z),
      slidingLine, dx_graphs (Finset.mem_singleton_self k) contDiff_const]
    simpa [dx] using sign_ne_zero k
  · obtain ⟨rfl, rfl, rfl⟩ : b = b' ∧ a = a' ∧ j = j' := by simpa using hi
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hd
    refine ⟨h₁, h₂, abs_lt.2 ⟨?_, ?_⟩, rfl, ?_, ?_, fun k hk hk' => ?_⟩
    · change -1 < 1 / 2 - s
      linarith [hs.2]
    · change 1 / 2 - s < 1
      linarith [hs.1]
    · rw [gap_slidingDot, if_neg (by omega), sign, if_pos (h₃.imp_right .inr), one_mul]
      exact one_pos
    · rw [gap_slidingDot, if_neg (by omega), sign, if_pos (.inr (h₄.imp_left Eq.ge)), one_mul]
      exact one_pos
    · rw [gap_slidingDot, if_neg (by omega), sign, if_neg, mul_one]
      · norm_num
      · rintro (h | h | h)
        · omega
        · omega
        · exact h₅ k hk hk' h
  · exact .cons (u := [c]) (v := []) (g := .dot b a j) (t := 1 / 2) (t' := 1) (by norm_num)
      (by norm_num) (fun t ht => isSlice_slidingDot_of_ne ht.2.ne)
      ⟨1 / 2, isNodeAt_slidingDot (by norm_num) (by norm_num),
        isSlice_slidingDot (isSlice_graphs (fun _ => contDiff_const) (by simp) (by simp) (by simp)),
        isSlice_slidingDot (isSlice_graphs (fun _ => contDiff_const) (by simp) (by simp) (by simp))⟩
      (fun t ht => isSlice_slidingDot_of_ne ht.1.ne')
      (.nil le_rfl fun t ht => isSlice_slidingDot_of_ne (by linarith [ht.1]))
  · exact .cons (u := []) (v := [c]) (g := .dot b a j) (t := 1 / 2) (t' := 1) (by norm_num)
      (by norm_num) (fun t ht => isSlice_slidingDot_of_ne ht.2.ne)
      ⟨-1 / 2, isNodeAt_slidingDot (by norm_num) (by norm_num),
        isSlice_slidingDot (isSlice_graphs (fun _ => contDiff_const) (by simp) (by norm_num)
          (by norm_num)),
        isSlice_slidingDot (isSlice_graphs (fun _ => contDiff_const) (by simp) (by norm_num)
          (by norm_num))⟩
      (fun t ht => isSlice_slidingDot_of_ne ht.1.ne')
      (.nil le_rfl fun t ht => isSlice_slidingDot_of_ne (by linarith [ht.1]))

end FoamCat.SpaceFoam
