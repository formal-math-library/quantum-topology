/-
The degrees of the foams from a trivial ladder to itself.
-/
import Canon.Lemmas.FoamCategories.Sl2.EndBottom
import Canon.Lemmas.FoamCategories.Sl2.StateSpace
import Mathlib.Tactic

/-!
# Degrees of endomorphisms of trivial ladders

A trivial ladder has no endomorphisms of negative degree: they are combinations of products of
dots and parameters. Over labels without `1` and with vanishing parameter only those of degree
zero are left.

* `FoamCat.Sl2.mem_foamIdeal_of_degree_neg`: no negative degrees.
* `FoamCat.Sl2.exists_smul_one_of_degree_zero`: in degree zero the multiples of the identity.
* `FoamCat.Sl2.mem_zeroIdeal_of_degree_ne`: over `0` and `2` only the degree zero.
-/

noncomputable section

namespace FoamCat.Sl2

open PresentedBicategory

variable {m : ℕ} {x : Option (Labels m)} {c d : Cell m}

/-- The combinations of diagrams that are a multiple of `1` up to parts of positive degree. -/
def scalarParts (m : ℕ) : Submodule ℤ (Cell m) :=
  Submodule.span ℤ {1} ⊔ ⨆ n : ℕ, degreePart ((n + 1 : ℕ) : ℤ)

/-- The parts of positive degree are such combinations. -/
theorem mem_scalarParts_of_pos {n : ℤ} (hn : 0 < n) (hc : c ∈ degreePart n) :
    c ∈ scalarParts m :=
  Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (n - 1).toNat
    (mem_homogeneousPart_of_eq hc (by omega)))

/-- Products of such combinations are such combinations. -/
theorem mul_mem_scalarParts (hc : c ∈ scalarParts m) (hd : d ∈ scalarParts m) :
    c * d ∈ scalarParts m := by
  obtain ⟨_, hr, p, hp, rfl⟩ := Submodule.mem_sup.1 hc
  obtain ⟨_, hs, q, hq, rfl⟩ := Submodule.mem_sup.1 hd
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hr
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hs
  clear hc hd hr hs
  have hpq : p * q ∈ ⨆ n : ℕ, degreePart ((n + 1 : ℕ) : ℤ) := by
    induction hp using Submodule.iSup_induction' with
    | mem n c hc =>
      induction hq using Submodule.iSup_induction' with
      | mem n' d hd =>
        exact Submodule.mem_iSup_of_mem (n + n' + 1) (mem_homogeneousPart_of_eq
          (mul_mem_homogeneousPart hc hd) (by push_cast; ring))
      | zero => simp
      | add a b _ _ ha hb =>
        rw [mul_add]
        exact add_mem ha hb
    | zero => simp
    | add a b _ _ ha hb =>
      rw [add_mul]
      exact add_mem ha hb
  rw [show (r • 1 + p) * (s • 1 + q) = (r * s) • (1 : Cell m) + (r • q + (s • p + p * q)) by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module]
  exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)))
    (Submodule.mem_sup_right (add_mem (Submodule.smul_mem _ r hq)
      (add_mem (Submodule.smul_mem _ s hp) hpq)))

/-- What decorations generate is, up to relations, a multiple of `1` and positive degrees. -/
theorem exists_scalarParts {u v : List (Rung m)} (h : Generated (BottomAtom x) x u v c) :
    ∃ p ∈ scalarParts m, p ∈ foamCells x u v ∧ c - p ∈ foamIdeal x u v := by
  induction h with
  | ideal h => exact ⟨0, zero_mem _, zero_mem _, by simpa using h⟩
  | one u =>
    exact ⟨1, Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1), one_mem_cells _ _,
      by simp⟩
  | add _ _ ih ih' =>
    obtain ⟨p, hp, hpc, e⟩ := ih
    obtain ⟨q, hq, hqc, e'⟩ := ih'
    exact ⟨p + q, add_mem hp hq, add_mem hpc hqc, by simpa [add_sub_add_comm] using add_mem e e'⟩
  | smul r _ ih =>
    obtain ⟨p, hp, hpc, e⟩ := ih
    exact ⟨r • p, Submodule.smul_mem _ r hp, Submodule.smul_mem _ r hpc,
      by rw [← smul_sub]; exact Submodule.smul_mem _ r e⟩
  | @mul u v w a b ha hb ih ih' =>
    obtain ⟨p, hp, hpc, e⟩ := ih
    obtain ⟨q, hq, hqc, e'⟩ := ih'
    refine ⟨p * q, mul_mem_scalarParts hp hq, mul_mem_cells hpc hqc, ?_⟩
    rw [show a * b - p * q = (a - p) * b + p * (b - q) by noncomm_ring]
    have hbc : b ∈ foamCells x v w := by
      have := add_mem (ideal_le_cells _ _ _ e') hqc
      rwa [sub_add_cancel] at this
    exact add_mem (mul_mem_ideal_of_mem_cells e hbc) (mul_mem_ideal_of_mem_cells' hpc e')
  | atom h =>
    obtain ⟨p, hp⟩ := h
    refine ⟨foamCell x [] p [], ?_,
      foamCell_mem_of_eq (by cases hp <;> rfl) (by cases hp <;> rfl), by simp⟩
    cases hp with
    | dot j => exact mem_scalarParts_of_pos (by norm_num) dot_mem
    | param => exact mem_scalarParts_of_pos (by norm_num) param_mem

/-- The part of such a combination of a degree that is not positive is a multiple of `1`, and is
`0` in negative degree. -/
theorem exists_proj_scalarParts (hc : c ∈ scalarParts m) {n : ℤ} (hn : n ≤ 0) :
    ∃ r : ℤ, PresentedBicategory.proj ℤ Gen.degree n c = r • 1 ∧ (n < 0 → r = 0) := by
  obtain ⟨_, hr, p, hp, rfl⟩ := Submodule.mem_sup.1 hc
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hr
  clear hc hr
  have hp0 : PresentedBicategory.proj ℤ Gen.degree n p = 0 := by
    induction hp using Submodule.iSup_induction' with
    | mem j p hp => rw [proj_of_mem hp, if_neg (by omega)]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  refine ⟨if n = 0 then r else 0, ?_, fun h => if_neg h.ne⟩
  rw [map_add, hp0, add_zero, proj_of_mem (smul_one_mem r)]
  split_ifs <;> simp_all

/-- **No endomorphisms of negative degree.** -/
theorem mem_foamIdeal_of_degree_neg {n : ℤ} (hn : n < 0) (hc : c ∈ foamCells x [] [])
    (hd : c ∈ degreePart n) : c ∈ foamIdeal x [] [] := by
  obtain ⟨p, hp, -, e⟩ := exists_scalarParts (bottom_of_mem_foamCells hc)
  obtain ⟨r, hr, hr0⟩ := exists_proj_scalarParts hp hn.le
  have h := proj_mem_ideal Gen.degree (fun a u v ρ hρ _ => relations_homogeneous a u v ρ hρ) e n
  rwa [map_sub, proj_of_mem hd, if_pos rfl, hr, hr0 hn, zero_smul, sub_zero] at h

/-- **The endomorphisms of degree zero are the multiples of the identity.** -/
theorem exists_smul_one_of_degree_zero (hc : c ∈ foamCells x [] []) (hd : c ∈ degreePart 0) :
    ∃ r : ℤ, c - r • 1 ∈ foamIdeal x [] [] := by
  obtain ⟨p, hp, -, e⟩ := exists_scalarParts (bottom_of_mem_foamCells hc)
  obtain ⟨r, hr, -⟩ := exists_proj_scalarParts hp le_rfl
  have h := proj_mem_ideal Gen.degree (fun a u v ρ hρ _ => relations_homogeneous a u v ρ hρ) e 0
  rw [map_sub, proj_of_mem hd, if_pos rfl, hr] at h
  exact ⟨r, h⟩

/-- **Over labels `0` and `2` only degree zero is left with vanishing parameter.** -/
theorem mem_zeroIdeal_of_degree_ne {ℓ : Labels m} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {n : ℤ}
    (hn : n ≠ 0) (hc : c ∈ foamCells (some ℓ) [] []) (hd : c ∈ degreePart n) :
    c ∈ zeroIdeal (some ℓ) [] [] := by
  obtain ⟨k, hk⟩ := exists_smul_one h02 hc
  have h := proj_mem_ideal Gen.degree (fun a u v ρ hρ _ => relationsZero_homogeneous a u v ρ hρ)
    hk n
  rwa [map_sub, proj_of_mem hd, if_pos rfl, proj_of_mem (smul_one_mem k), if_neg hn,
    sub_zero] at h

end FoamCat.Sl2

end
