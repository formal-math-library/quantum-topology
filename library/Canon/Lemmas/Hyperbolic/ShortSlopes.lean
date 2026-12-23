/-
Finiteness of the short elements of a lattice in the complex plane.
-/
import Canon.Lemmas.Hyperbolic.GlideReflection

/-!
# Short slopes

Two complex numbers `a`, `b` that are linearly independent over `ℝ` span a lattice, the lattice
of the translations of a cusp of a hyperbolic 3-manifold; the slope `(p, q)` of the cusp torus
has length `‖p a + q b‖` on the horotorus. Only finitely many pairs of integers `(p, q)` give a
combination of norm at most a given bound: all but finitely many slopes are long.

* `Hyperbolic.finite_setOf_norm_intCast_mul_add_le`: the set of these pairs is finite.
* `Hyperbolic.exists_finset_forall_lt_norm`: a finite set of pairs outside of which the norm is
  larger than the bound.
-/

namespace Hyperbolic

/-- Only finitely many pairs of integers `(p, q)` give a combination `p a + q b` of norm at most
`L`, when the complex numbers `a` and `b` are linearly independent over `ℝ`. -/
theorem finite_setOf_norm_intCast_mul_add_le {a b : ℂ} (h : LinearIndependent ℝ ![a, b])
    (L : ℝ) : {d : ℤ × ℤ | ‖(d.1 : ℂ) * a + (d.2 : ℂ) * b‖ ≤ L}.Finite := by
  obtain ⟨C, hC⟩ := exists_forall_abs_le_mul_norm h
  refine ((Set.finite_Icc (-⌈|C| * L⌉) ⌈|C| * L⌉).prod
    (Set.finite_Icc (-⌈|C| * L⌉) ⌈|C| * L⌉)).subset ?_
  rintro ⟨p, q⟩ hd
  have hd' : ‖(p : ℂ) * a + (q : ℂ) * b‖ ≤ L := hd
  obtain ⟨h1, h2⟩ := hC p q
  push_cast at h1 h2
  have hb : C * ‖(p : ℂ) * a + (q : ℂ) * b‖ ≤ |C| * L :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hd' (abs_nonneg C))
  have key : ∀ n : ℤ, |(n : ℝ)| ≤ |C| * L → n ∈ Set.Icc (-⌈|C| * L⌉) ⌈|C| * L⌉ := fun n hn => by
    have h3 := abs_le.1 (hn.trans (Int.le_ceil _))
    constructor
    · exact_mod_cast h3.1
    · exact_mod_cast h3.2
  exact ⟨key p (h1.trans hb), key q (h2.trans hb)⟩

/-- There is a finite set of pairs of integers outside of which every combination `p a + q b` of
two complex numbers `a`, `b` that are linearly independent over `ℝ` has norm larger than `L`. -/
theorem exists_finset_forall_lt_norm {a b : ℂ} (h : LinearIndependent ℝ ![a, b]) (L : ℝ) :
    ∃ F : Finset (ℤ × ℤ), ∀ d : ℤ × ℤ, d ∉ F → L < ‖(d.1 : ℂ) * a + (d.2 : ℂ) * b‖ :=
  ⟨(finite_setOf_norm_intCast_mul_add_le h L).toFinset, fun _ hd =>
    not_le.1 fun hle => hd ((Set.Finite.mem_toFinset _).2 hle)⟩

end Hyperbolic
