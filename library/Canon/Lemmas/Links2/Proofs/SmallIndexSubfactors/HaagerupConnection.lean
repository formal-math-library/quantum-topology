/-
The values of the biunitary connection of the Haagerup subfactor.
-/
import Canon.Lemmas.Links2.Haagerup.Connection
import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.HaagerupSquare

/-!
# The connection of the Haagerup subfactor

The proof that the Haagerup pair determines its subfactor brings a biunitary connection to a normal
form, a table of values that depends on one number, `SmallIndexSubfactors.haagerupValues`. The
official connection has this normal form after a gauge, for one of the two numbers that the
conditions of the proof allow; the other one is its complex conjugate.

## Main results

* `Published2.Links.HaagerupConnection.mem_haagerupValues_iff`: the table is that of the official
  connection.
* `Published2.Links.HaagerupConnection.eq_parameter_iff`: the numbers that the proof allows.
-/

open SmallIndexSubfactors Published2.Haagerup Published2.Links.Haagerup
open scoped ComplexConjugate

noncomputable section

namespace Published2.Links.HaagerupConnection

/-- A value of the official connection that has absolute value one. -/
def tau : Circle :=
  ⟨cellValue 7 3 3 5, mem_sphere_zero_iff_norm.2 (by
    have h := cell_sums.2.1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    have h' : ‖cellValue 7 3 3 5‖ ^ 2 = 1 := by exact_mod_cast h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h')⟩

/-- The phases of the edges that bring the official connection to the normal form. -/
def phases : Edge (Fin 6) (Fin 4) (Fin 4) (Fin 4) → Circle
  | .inl (.inl (4, 1)) => tau
  | .inl (.inl (5, 1)) => tau⁻¹
  | .inr (.inl (4, 2)) => tau⁻¹
  | .inr (.inl (5, 3)) => tau
  | _ => 1

/-- The number on which the table of the official connection depends. -/
def parameter : ℂ := tau / (√(index - 1) : ℝ)

/-- A relation between two values of the connection and the index. -/
theorem conj_mul_tau : conj (cellValue 7 3 3 2) * cellValue 7 3 3 5 =
    -(index * (cellValue 7 3 3 5 / (√(index - 1) : ℝ)) + (index - 2)) := by
  obtain ⟨-, -, -, -, -, -, ⟨x1, x2⟩, -, -⟩ := cells
  obtain ⟨-, -, ht2, hg, het, hfg⟩ := sqrt_facts
  have hx : (index : ℂ) ^ 2 = 5 * index - 3 := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) index_facts.1
  have ht : (√(index - 1) : ℂ)⁻¹ = √(index - 4) := (eq_inv_of_mul_eq_one_left het).symm
  have hI := Complex.I_sq
  rw [x1, x2, div_eq_mul_inv _ (√(index - 1) : ℂ), ht]
  simp only [map_div₀, map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  generalize (√(index - 4) : ℂ) = e at *
  generalize (√(8 - index) : ℂ) = f at *
  generalize (√(index - 1) : ℂ) = t at *
  generalize (√(5 - index) : ℂ) = g at *
  generalize (index : ℂ) = D at *
  have hf : f = (D - 2) * g := by
    linear_combination (f / 3 + 2 * g / 3) * hx - D * f / 3 * hg + D * g / 3 * hfg
  subst hf
  linear_combination (1 / 4 - D / 2) * het + (D - 2) * g ^ 2 / 4 * hI - (D - 2) / 4 * hg + hx / 4 +
    g * Complex.I / 4 * ((D - 2) * (e * ht2 - t * het) + e * hx)

/-- The official values times the phases are those of the table. -/
theorem phase_mul_cellValue : ∀ p ∈ haagerupValues parameter,
    phase phases p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 *
      cellValue (principalVertex (.inl p.1.1)) (principalVertex (.inr p.1.2.2.2))
        (dualVertex (.inl p.1.2.2.1)) (dualVertex (.inr p.1.2.1)) = p.2 := by
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7⟩, ⟨p1, p2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩, ⟨r3, r4⟩, ⟨s1, s2, s3, s4⟩,
    -, x3, x4⟩ := cells
  have h4 := index_facts.2.1
  have hA : haagerupA = √index * √(index - 2) / (index - 1) := by
    rw [haagerupA, haagerupD_eq, Real.sqrt_mul (by linarith)]
  have hN : haagerupN = √(index - 2) / √(index - 1) := by
    rw [haagerupN, haagerupD_eq, Real.sqrt_div (by linarith)]
  have key := conj_mul_tau
  have key' : cellValue 7 3 3 2 * conj (cellValue 7 3 3 5) =
      -(index * (conj (cellValue 7 3 3 5) / (√(index - 1) : ℝ)) + (index - 2)) := by
    simpa [map_ofNat] using congrArg conj key
  have ht : (tau : ℂ) = cellValue 7 3 3 5 := rfl
  have ht' : (cellValue 7 3 3 5)⁻¹ = conj (cellValue 7 3 3 5) :=
    (Circle.coe_inv tau).symm.trans (Circle.coe_inv_eq_conj tau)
  have h1 := cell_sums.2.1
  simp only [haagerupValues, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, phase, phases, principalVertex, dualVertex, Equiv.coe_fn_mk,
    Sum.elim_inl, Sum.elim_inr, haagerupD_eq, hA, hN, parameter]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
    simp [o1, o2, o3, o4, o5, o6, o7, p1, p2, q1, q2, r1, r2, r3, r4, s1, s2, s3, s4, x3, x4]
  all_goals clear o1 o2 o3 o4 o5 o6 o7 p1 p2 q1 q2 r1 r2 r3 r4 s1 s2 s3 s4 x3 x4 hA hN
  all_goals
    simp only [ht, ht']
    first
    | ring1
    | linear_combination key
    | linear_combination key'
    | linear_combination h1

/-- The cells of the square are those in the table. -/
theorem mem_iff (α : ℂ) (x : Fin 6) (u z y : Fin 4) :
    (∃ c, ((x, u, z, y), c) ∈ haagerupValues α) ↔ haagerupGraded.IsCell x u z y := by
  have h : (x, u, z, y) ∈ (haagerupValues 0).map Prod.fst ↔ haagerupGraded.IsCell x u z y := by
    revert x u z y
    decide +kernel
  have h' : (haagerupValues 0).map Prod.fst = (haagerupValues α).map Prod.fst := rfl
  rw [← h, h']
  simp

/-- **The normal form of the connection.** The entries of the table are the cells of the official
4-partite graph, with the values of the official connection times the phases of their edges. -/
theorem mem_haagerupValues_iff (x : Fin 6) (u z y : Fin 4) (c : ℂ) :
    ((x, u, z, y), c) ∈ haagerupValues parameter ↔ ∃ k m n l, phase phases x u z y *
      connection (a := principalVertex (.inl x)) (b := principalVertex (.inr y))
        (c := dualVertex (.inl z)) (d := dualVertex (.inr u)) k m n l = c := by
  have hs : ∀ x : Fin 6, ![false, true, false, true, false, true, false, false, true, false]
      (principalVertex (.inl x)) = false := by decide
  have hv (x u z y k m n l) : connection (a := principalVertex (.inl x))
      (b := principalVertex (.inr y)) (c := dualVertex (.inl z)) (d := dualVertex (.inr u))
      k m n l = cellValue (principalVertex (.inl x)) (principalVertex (.inr y))
        (dualVertex (.inl z)) (dualVertex (.inr u)) :=
    if_pos ((side_eq _).trans (hs x))
  have hp {x u z y c} (h : ((x, u, z, y), c) ∈ haagerupValues parameter) :
      phase phases x u z y * cellValue (principalVertex (.inl x)) (principalVertex (.inr y))
        (dualVertex (.inl z)) (dualVertex (.inr u)) = c :=
    phase_mul_cellValue ((x, u, z, y), c) h
  have hc := fun x u z y => (mem_iff parameter x u z y).trans
    (isFourPartiteGraph_haagerupGraded.isCell_iff x u z y)
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨⟨k⟩, ⟨m⟩, ⟨n⟩, ⟨l⟩⟩ := (hc x u z y).1 ⟨c, h⟩
    exact ⟨k, m, n, l, by rw [hv, hp h]⟩
  · rintro ⟨k, m, n, l, rfl⟩
    obtain ⟨c, h⟩ := (hc x u z y).2 ⟨⟨k⟩, ⟨m⟩, ⟨n⟩, ⟨l⟩⟩
    rwa [hv, hp h]

/-- **The number in the normal form.** The two conditions that the proof finds for the number hold
for that of the official connection and for its complex conjugate, and for no other one. -/
theorem eq_parameter_iff (α : ℂ) : (‖α‖ ^ 2 = 1 / (haagerupD - 1) ∧
    ‖(haagerupD : ℂ) * α + ((haagerupD : ℂ) - 2)‖ = 1) ↔ α = parameter ∨ α = conj parameter := by
  have h4 := index_facts.2.1
  have hp : ‖parameter‖ ^ 2 = 1 / (haagerupD - 1) ∧
      ‖(haagerupD : ℂ) * parameter + ((haagerupD : ℂ) - 2)‖ = 1 := by
    constructor
    · rw [parameter, norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs, div_pow,
        sq_abs, Real.sq_sqrt (by linarith), one_pow, haagerupD_eq]
    · rw [haagerupD_eq, ← norm_neg]
      change ‖-(index * (cellValue 7 3 3 5 / (√(index - 1) : ℝ)) + (index - 2))‖ = 1
      have h1 := cell_sums.1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
      have h1' : ‖cellValue 7 3 3 2‖ ^ 2 = 1 := by exact_mod_cast h1
      rw [← conj_mul_tau, norm_mul, RCLike.norm_conj,
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1', one_mul]
      exact Circle.norm_coe tau
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := h1.trans hp.1.symm
    have h2' := congrArg (· ^ 2) (h2.trans hp.2.symm)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, haagerupD_eq]
      at h1' h2'
    have hre : α.re = parameter.re := by
      refine mul_left_cancel₀ (a := index * (index - 2)) (by nlinarith) ?_
      linear_combination h2' / 2 - index ^ 2 / 2 * h1'
    have him : α.im ^ 2 = parameter.im ^ 2 := by
      rw [hre] at h1'
      linear_combination h1'
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 him with h | h
    · exact .inl (Complex.ext hre h)
    · exact .inr (Complex.ext hre h)
  · rintro (rfl | rfl)
    · exact hp
    · have h := RCLike.norm_conj ((haagerupD : ℂ) * parameter + ((haagerupD : ℂ) - 2))
      simp only [map_add, map_mul, map_sub, Complex.conj_ofReal, map_ofNat] at h
      exact ⟨(congrArg (· ^ 2) (RCLike.norm_conj _)).trans hp.1, h.trans hp.2⟩

end Published2.Links.HaagerupConnection
