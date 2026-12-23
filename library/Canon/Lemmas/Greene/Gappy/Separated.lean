/-
A gappy vector needs a disconnected graph below it.
-/
import Canon.Lemmas.Greene.IntersectionGraph.Separated
import Canon.Lemmas.Greene.IntersectionGraph.Cycle

/-!
# Gappy vectors in a separated set

The part of Lemma 7.1 of Greene's paper on the lens space realisation problem that Section 8 uses:
in a separated set of standard vectors, which may contain a tight one, the first index whose
support has a gap cannot have a connected graph below it.

## Main statements

* `Greene.LinearModel.Separated.succ_mem_maxSet_of_connects`: no gap over a connected segment.
-/

open Finset

namespace Greene

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- A set without gaps below `top` contains everything between a member and `top`. -/
theorem mem_of_succ_mem {S : Finset (Fin (n + 1))} {top x : Fin (n + 1)}
    (hgap : ∀ a b : Fin (n + 1), a ∈ S → (a : ℕ) + 1 = b → (b : ℕ) ≤ top → b ∈ S) (hx : x ∈ S) :
    ∀ y : Fin (n + 1), (x : ℕ) ≤ y → (y : ℕ) ≤ top → y ∈ S := by
  suffices key : ∀ d, ∀ y : Fin (n + 1), (y : ℕ) = (x : ℕ) + d → (y : ℕ) ≤ top → y ∈ S from
    fun y h1 h2 => key ((y : ℕ) - x) y (by omega) h2
  intro d
  induction d with
  | zero => intro y hy _; rwa [show y = x from Fin.ext (by omega)]
  | succ d ih =>
    intro y hy hyt
    exact hgap ⟨(x : ℕ) + d, by omega⟩ y (ih _ rfl (by simp; omega)) (by simp; omega) hyt

/-- At a least gap `k` of `v_g`, with `l = k + 1`, the support of `v_g` starts at `k ≠ 0` and pairs
to `1` with `v_l`. -/
theorem IsChangemaker.gap_pairing (h : IsChangemaker σ) {g : Idx n} (hgt : ¬ IsTightAt σ g)
    {k l : Fin (n + 1)} (hl0 : l ≠ 0)
    (hkl : (k : ℕ) + 1 = l) (hlg : l < (g : Fin (n + 1))) (hkm : k ∈ maxSet σ g)
    (hlm : l ∉ maxSet σ g) (hl3 : 3 ≤ standardVector σ l ⬝ᵥ standardVector σ l)
    (hrun : ∀ x ∈ maxSet σ g, (x : ℕ) < k →
      ∀ y : Fin (n + 1), (x : ℕ) ≤ y → (y : ℕ) ≤ k → y ∈ maxSet σ g)
    (hjr : ¬ IsTightAt σ l →
      ∀ a b : Fin (n + 1), a ∈ maxSet σ l → (a : ℕ) + 1 = b → b < l → b ∈ maxSet σ l)
    (hle : |standardVector σ l ⬝ᵥ standardVector σ g| ≤ 1) :
    k ≠ 0 ∧ (∀ x ∈ maxSet σ g, (k : ℕ) ≤ x) ∧
      standardVector σ l ⬝ᵥ standardVector σ g = 1 ∧
      (¬ IsTightAt σ l → ∃ x ∈ maxSet σ l, (x : ℕ) < k) := by
  have hlg' : (l : ℕ) < ((g : Fin (n + 1)) : ℕ) := hlg
  have hval : ∀ x : Fin (n + 1), (x : ℕ) ≤ l →
      standardVector σ g x = if x ∈ maxSet σ g then 1 else 0 := fun x hx => by
    rw [standardVector_of_not_isTightAt hgt, if_neg (by rw [Fin.ext_iff]; omega)]
  rw [abs_le] at hle
  by_cases htl : IsTightAt σ l
  · have e := IsChangemaker.dotProduct_standardVector_of_isTightAt hl0 htl (standardVector σ g)
    rw [hval l le_rfl, if_neg hlm, hval 0 (Nat.zero_le _),
      sum_congr rfl fun i hi => hval i (Fin.le_def.1 (mem_Iio.1 hi).le), sum_boole] at e
    have hkI : k ∈ (Iio l).filter fun i => i ∈ maxSet σ g :=
      mem_filter.2 ⟨mem_Iio.2 (Fin.lt_def.2 (by omega)), hkm⟩
    have hpos := card_pos.2 ⟨k, hkI⟩
    have h0 : (0 : Fin (n + 1)) ∉ maxSet σ g := fun h0 => by
      rw [if_pos h0] at e
      omega
    rw [if_neg h0] at e
    refine ⟨fun e0 => h0 (e0 ▸ hkm), fun x hx => ?_, by omega, fun hn => absurd htl hn⟩
    by_contra hlt
    have := card_le_one.1 (show ((Iio l).filter fun i => i ∈ maxSet σ g).card ≤ 1 by omega) k hkI x
      (mem_filter.2 ⟨mem_Iio.2 (Fin.lt_def.2 (by omega)), hx⟩)
    rw [this] at hlt
    omega
  · have hkl' := h.mem_maxSet_of_succ hkl htl
    have hcard : 2 ≤ (maxSet σ l).card := by
      have := IsChangemaker.dotProduct_self_of_not_isTightAt htl
      omega
    obtain ⟨x, hx, hxk⟩ := exists_mem_ne hcard k
    have hxl : (x : ℕ) < l := lt_of_mem_maxSet hx
    have hxk' : (x : ℕ) < k := by
      rw [Ne, Fin.ext_iff] at hxk
      omega
    have e : standardVector σ l ⬝ᵥ standardVector σ g =
        (maxSet σ l ∩ maxSet σ g).card := by
      rw [IsChangemaker.dotProduct_standardVector_eq_card htl hgt hlg, if_neg hlm, sub_zero]
    have hk' : k ∈ maxSet σ l ∩ maxSet σ g := mem_inter.2 ⟨hkl', hkm⟩
    have hpos := card_pos.2 ⟨k, hk'⟩
    refine ⟨fun e0 => by simp [e0] at hxk', fun y hy => ?_, by omega, fun _ => ⟨x, hx, hxk'⟩⟩
    by_contra hlt
    let p : Fin (n + 1) := ⟨(k : ℕ) - 1, by omega⟩
    have hpl : p ∈ maxSet σ l := mem_of_succ_mem (top := k) (fun a b ha hab hbk =>
      hjr htl a b ha hab (Fin.lt_def.2 (by simp; omega))) hx p
        (by simp [p]; omega) (by simp [p])
    have hpg : p ∈ maxSet σ g := hrun y hy (by omega) p (by simp [p]; omega) (by simp [p])
    have := card_le_one.1 (show (maxSet σ l ∩ maxSet σ g).card ≤ 1 by omega) k hk' p
      (mem_inter.2 ⟨hpl, hpg⟩)
    simp [p, Fin.ext_iff] at this
    omega

variable {M : LinearModel σ} {h : IsChangemaker σ} {P : Idx n → Prop}

namespace LinearModel.Separated

/-- **No gap over a connected segment** (Greene, Lemma 7.1): if the indices up to `g` form a
separated set, those below `g` that are not tight have supports without gaps, and any two of them
are joined away from `g`, then the support of `v_g` has no gap. -/
theorem succ_mem_maxSet_of_connects (hP : M.Separated h P) {g : Idx n} (hgt : ¬ IsTightAt σ g)
    (hPg : P g) (hbelow : ∀ x : Idx n, (x : Fin (n + 1)) < g → P x)
    (hjr : ∀ x : Idx n, (x : Fin (n + 1)) < g → ¬ IsTightAt σ x →
      ∀ a b : Fin (n + 1), a ∈ maxSet σ x → (a : ℕ) + 1 = b → b < x → b ∈ maxSet σ x)
    (hconn : ∀ a b : Idx n, (a : Fin (n + 1)) < g → (b : Fin (n + 1)) < g →
      M.Connects h (fun z => z ≠ g) a b) :
    ∀ a b : Fin (n + 1), a ∈ maxSet σ g → (a : ℕ) + 1 = b → b < g → b ∈ maxSet σ g := by
  classical
  by_contra hcon
  obtain ⟨k, hk, hmin⟩ := exists_min_image
    ((maxSet σ g).filter fun a : Fin (n + 1) =>
      ∃ b : Fin (n + 1), (a : ℕ) + 1 = b ∧ b < g ∧ b ∉ maxSet σ g)
    (fun a : Fin (n + 1) => (a : ℕ)) (by
      push Not at hcon
      obtain ⟨a, b, ha, hab, hbg, hb⟩ := hcon
      exact ⟨a, mem_filter.2 ⟨ha, b, hab, hbg, hb⟩⟩)
  obtain ⟨hkm, l, hkl, hlg, hlm⟩ := mem_filter.1 hk
  have hlg' : (l : ℕ) < ((g : Fin (n + 1)) : ℕ) := hlg
  have hl0 : l ≠ 0 := fun e => by simp [e] at hkl
  -- below `k` the support of `v_g` has no gap
  have hrun : ∀ x ∈ maxSet σ g, (x : ℕ) < k →
      ∀ y : Fin (n + 1), (x : ℕ) ≤ y → (y : ℕ) ≤ k → y ∈ maxSet σ g := fun x hx _ =>
    mem_of_succ_mem (fun a b ha hab hbk => by
      by_contra hb
      have := hmin a (mem_filter.2 ⟨ha, b, hab, Fin.lt_def.2 (by omega), hb⟩)
      omega) hx
  have hl3 := h.three_le_dotProduct_self_of_gappy hgt hkm hkl hlg hlm
  have hg3 : 3 ≤ standardVector σ g ⬝ᵥ standardVector σ g := by
    obtain ⟨p, hp⟩ := IsChangemaker.exists_pred g.2
    have : 2 ≤ (maxSet σ g).card := one_lt_card.2
      ⟨k, hkm, p, h.mem_maxSet_of_succ hp hgt, fun e => by simp [e] at hkl; omega⟩
    rw [IsChangemaker.dotProduct_self_of_not_isTightAt hgt]
    omega
  have hlne : (⟨l, hl0⟩ : Idx n) ≠ g := fun e => hlg.ne (congrArg Subtype.val e)
  have hle := (hP.adj_iff (hbelow ⟨l, hl0⟩ hlg) hPg hlne).2
  change |standardVector σ l ⬝ᵥ standardVector σ g| ≤ 1 at hle
  have hval : ∀ x : Fin (n + 1), (x : ℕ) ≤ l →
      standardVector σ g x = if x ∈ maxSet σ g then 1 else 0 := fun x hx => by
    rw [standardVector_of_not_isTightAt hgt, if_neg (by rw [Fin.ext_iff]; omega)]
  obtain ⟨hk0, hkmin, hlg1, hlx⟩ := h.gap_pairing hgt hl0 hkl hlg hkm hlm hl3 hrun
    (fun ht => hjr ⟨l, hl0⟩ hlg ht) hle
  have hkg : (k : Fin (n + 1)) < g := Fin.lt_def.2 (by omega)
  -- the pairing with `v_k`
  have hkg1 : standardVector σ k ⬝ᵥ standardVector σ g = -1 := by
    have hk1 : standardVector σ g k = 1 := by rw [hval k (by omega), if_pos hkm]
    have hz : ∀ x : Fin (n + 1), (x : ℕ) < k → standardVector σ g x = 0 := fun x hx => by
      rw [hval x (by omega), if_neg fun hx' => by have := hkmin x hx'; omega]
    by_cases htk : IsTightAt σ k
    · rw [IsChangemaker.dotProduct_standardVector_of_isTightAt hk0 htk, hk1,
        hz 0 (Fin.pos_iff_ne_zero.2 hk0),
        sum_eq_zero fun i hi => hz i (Fin.lt_def.1 (mem_Iio.1 hi))]
      norm_num
    · rw [IsChangemaker.dotProduct_standardVector_of_not_isTightAt htk, hk1,
        sum_eq_zero fun i hi => hz i (lt_of_mem_maxSet hi)]
      norm_num
  let kI : Idx n := ⟨k, hk0⟩
  let lI : Idx n := ⟨l, hl0⟩
  have hkne : kI ≠ g := fun e => hkg.ne (congrArg Subtype.val e)
  have hklne : kI ≠ lI := fun e => by
    simp [kI, lI, Fin.ext_iff] at e
    omega
  have hak : (M.graph h).Adj g kI :=
    ((hP.adj_iff (hbelow kI hkg) hPg hkne).1.2 (by rw [show (kI : Fin (n + 1)) = k from rfl, hkg1]
                                                   norm_num)).symm
  have hal : (M.graph h).Adj g lI :=
    ((hP.adj_iff (hbelow lI hlg) hPg hlne).1.2 (by rw [show (lI : Fin (n + 1)) = l from rfl, hlg1]
                                                   norm_num)).symm
  have hadj : (M.graph h).Adj kI lI :=
    M.adj_of_connects h (fun _ hx => hx) hak hal hklne (hconn kI lI hkg hlg)
  rcases (h.two_le_dotProduct_self hk0).eq_or_lt with hk2 | hk3
  swap
  · exact hP.not_heavy_triangle (hbelow kI hkg) (hbelow lI hlg) hPg hk3 hl3 hg3 hadj hak.symm
      hal.symm
  have hkl1 := (hP.adj_iff (hbelow kI hkg) (hbelow lI hlg) hklne).1.1 hadj
  obtain ⟨p, hp⟩ := IsChangemaker.exists_pred hk0
  have e := h.dotProduct_of_norm_eq_two hp hk2.symm (standardVector σ l)
  have hkl' : k ≠ l := fun e => by simp [e] at hkl
  by_cases htl : IsTightAt σ l
  · rw [standardVector_of_isTightAt htl, standardVector_of_isTightAt htl,
      if_neg (by rw [Fin.ext_iff]; omega), if_neg hkl', if_neg hk0,
      if_pos (Fin.lt_def.2 (by omega) : k < l)] at e
    by_cases hp0 : p = 0
    · rw [if_pos hp0] at e
      have := hP.sign_of_triangle (hbelow lI hlg) hPg hl3 hg3 hal.symm hadj.symm hak
      rw [show (lI : Fin (n + 1)) = l from rfl, show (kI : Fin (n + 1)) = k from rfl, hlg1, e,
        dotProduct_comm, hkg1] at this
      norm_num at this
    · rw [if_neg hp0, if_pos (Fin.lt_def.2 (by omega))] at e
      exact hkl1 (by simpa using e)
  · obtain ⟨x, hx, hxk⟩ := hlx htl
    have hmem : ∀ y : Fin (n + 1), (x : ℕ) ≤ y → (y : ℕ) ≤ k → y ∈ maxSet σ l :=
      mem_of_succ_mem (fun a b ha hab hbk =>
        hjr lI hlg htl a b ha hab (Fin.lt_def.2 (by simp [lI]; omega))) hx
    rw [IsChangemaker.standardVector_of_mem_maxSet htl (hmem p (by omega) (by omega)),
      IsChangemaker.standardVector_of_mem_maxSet htl (hmem k (by omega) le_rfl)] at e
    exact hkl1 (by simpa using e)

end LinearModel.Separated

end Greene
