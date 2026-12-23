/-
Examples of fusion theories: the trivial theory, the semions, the Ising anyons and the Fibonacci
anyons.
-/
import Canon.FusionTheory.Basic
import Canon.Lemmas.Anyon.MultiplicityFree
import Canon.Lemmas.Anyon.Fibonacci

/-!
# Examples of fusion theories

Fusion data without multiplicities (fusion rules `N` and F-symbols in the labels, as in
`Canon.Anyon.Basic`) give a fusion theory whose splitting spaces have at most one basis vector.
This file builds four fusion theories in this way or directly: the trivial theory with the
vacuum as its only label, the semions (the group of order two with its nontrivial 3-cocycle),
the Ising anyons in Kitaev's gauge with `κ = 1`, and the Fibonacci anyons, with the labels
`false` for the vacuum and `true` for the particle `τ`, where `τ × τ = 1 + τ`. Three labels of
the Fibonacci theory may meet at a vertex exactly when the number of labels `τ` among them is
not one.
-/

namespace FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The fusion theory of fusion data without multiplicities: fusion rules `N`, F-symbols `F` in
the labels, a vacuum and antiparticles. The splitting space of `c` into `a b` has the one basis
vector `PLift.up _` when `N a b c` holds, and no basis vector otherwise. -/
def ofMultiplicityFree (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
    (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M) (hunitL : ∀ a, N a one a)
    (hunitR : ∀ a, N one a a) (hcup : ∀ a, N a (dual a) one) (hcupRev : ∀ a, N (dual a) a one)
    (hright : ∀ a b, N a one b → a = b) (hleft : ∀ a b, N one a b → a = b)
    (hrow : ∀ a b c u e e', N a b e → N e c u → N a b e' → N e' c u →
      (∑ f, if N a f u ∧ N b c f then F a b c u e f * star (F a b c u e' f) else 0) =
        if e = e' then 1 else 0)
    (hcol : ∀ a b c u f f', N a f u → N b c f → N a f' u → N b c f' →
      (∑ e, if N a b e ∧ N e c u then star (F a b c u e f) * F a b c u e f' else 0) =
        if f = f' then 1 else 0)
    (htri : ∀ x w u, N x w u → F x one w u x w = 1) (hpent : Anyon.Pentagon N F)
    (hdual : ∀ a, F a (dual a) a a one one ≠ 0) : FusionTheory M where
  V a b c := PLift (N a b c)
  one := one
  dual := dual
  F a b c u l r := F a b c u l.1 r.1
  unitL a := ⟨hunitL a⟩
  unitR a := ⟨hunitR a⟩
  cup a := ⟨hcup a⟩
  cupRev a := ⟨hcupRev a⟩
  unitL_unique _ _ := Subsingleton.elim _ _
  unitR_unique _ _ := Subsingleton.elim _ _
  vacuum_right a b x := hright a b x.down
  vacuum_left a b x := hleft a b x.down
  F_mul_star a b c u l l' := by
    rw [Anyon.F_mul_star_of_labels N F hrow]
    exact if_congr (Anyon.sigma_plift_ext_iff l l').symm rfl rfl
  star_F_mul a b c u r r' := by
    rw [Anyon.star_F_mul_of_labels N F hcol]
    exact if_congr (Anyon.sigma_plift_ext_iff r r').symm rfl rfl
  triangle x w u ψ := htri x w u ψ.down
  pentagon x y z w u p q s t a b c a' b' c' :=
    Anyon.pentagon_of_labels N F hpent x y z w u p q s t a b c a' b' c'
  duality a := hdual a

/-- The trivial fusion theory: the vacuum is the only label, and every F-symbol is `1`. -/
def trivial : FusionTheory Unit where
  V _ _ _ := Unit
  one := ()
  dual _ := ()
  F _ _ _ _ _ _ := 1
  unitL _ := ()
  unitR _ := ()
  cup _ := ()
  cupRev _ := ()
  unitL_unique _ _ := rfl
  unitR_unique _ _ := rfl
  vacuum_right _ _ _ := rfl
  vacuum_left _ _ _ := rfl
  F_mul_star _ _ _ _ l l' := by
    obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := l
    obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := l'
    simp
  star_F_mul _ _ _ _ r r' := by
    obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := r
    obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := r'
    simp
  triangle _ _ _ _ := rfl
  pentagon _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by simp
  duality _ := one_ne_zero

/-- The trivial theory has quantum dimension one. -/
theorem qdim_trivial (a : Unit) : trivial.qdim a = 1 := by
  simp [qdim, trivial]

/-- The 3-cocycle of the semions on the group `ℤˣ = {1, -1}`: `-1` on the triple of the
nontrivial element, and `1` elsewhere. -/
def semionCocycle (a b c : ℤˣ) : ℂ :=
  if a = -1 ∧ b = -1 ∧ c = -1 then -1 else 1

/-- The semion cocycle has modulus one. -/
theorem norm_semionCocycle (a b c : ℤˣ) : ‖semionCocycle a b c‖ = 1 := by
  unfold semionCocycle
  split_ifs <;> simp

/-- The semion theory: the group of order two with its nontrivial 3-cocycle. -/
noncomputable def semion : FusionTheory ℤˣ :=
  ofMultiplicityFree (fun a b c => a * b = c) (fun a b c _ _ _ => semionCocycle a b c) 1
    (fun a => a⁻¹) (fun a => mul_one a) (fun a => one_mul a) (fun a => mul_inv_cancel a)
    (fun a => inv_mul_cancel a) (fun a b h => (mul_one a).symm.trans h)
    (fun a b h => (one_mul a).symm.trans h)
    (fun a b c u e e' => Anyon.F_mul_star_group semionCocycle norm_semionCocycle a b c u e e')
    (fun a b c u f f' => Anyon.star_F_mul_group semionCocycle norm_semionCocycle a b c u f f')
    (fun x w u _ => by simp [semionCocycle])
    ((Anyon.pentagon_group_iff semionCocycle).2 fun x y z w => by
      unfold semionCocycle
      rcases Int.units_eq_one_or x with rfl | rfl <;>
        rcases Int.units_eq_one_or y with rfl | rfl <;>
        rcases Int.units_eq_one_or z with rfl | rfl <;>
        rcases Int.units_eq_one_or w with rfl | rfl <;> norm_num [Units.ext_iff])
    (fun a => by unfold semionCocycle; split_ifs <;> simp)

/-- Semions have quantum dimension one. -/
theorem qdim_semion (a : ℤˣ) : semion.qdim a = 1 := by
  change ‖semionCocycle a a⁻¹ a‖⁻¹ = 1
  rw [norm_semionCocycle, inv_one]

/-- The Ising theory: the sectors `1`, `ε`, `σ` with the associativity relations of Kitaev's
gauge for the sign `κ = 1`. -/
noncomputable def ising : FusionTheory Anyon.Ising :=
  ofMultiplicityFree Anyon.Ising.fusion (Anyon.Ising.kitaevF 1) Anyon.Ising.one id
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Anyon.Ising.F_mul_star_kitaevF (one_pow 2)) (Anyon.Ising.star_F_mul_kitaevF (one_pow 2))
    (Anyon.Ising.kitaevF_one_middle 1) (Anyon.Ising.pentagon_kitaevF (one_pow 2))
    (fun a => by cases a <;> simp [Anyon.Ising.kitaevF, Anyon.Ising.fusion])

/-- The quantum dimensions of the Ising theory: `1` for the vacuum and the fermion, `√2` for the
vortex. -/
theorem qdim_ising (a : Anyon.Ising) :
    ising.qdim a = if a = Anyon.Ising.σ then √2 else 1 := by
  change ‖Anyon.Ising.kitaevF 1 a a a a Anyon.Ising.one Anyon.Ising.one‖⁻¹ = _
  cases a <;> simp [Anyon.Ising.kitaevF, Anyon.Ising.fusion]

/-- The Fibonacci theory: the vacuum `false` and the particle `true` with `τ × τ = 1 + τ`, and
the F-symbols `Anyon.fibF`, whose only nontrivial matrix is
`[[φ⁻¹, φ^{-1/2}], [φ^{-1/2}, -φ⁻¹]]` for the golden ratio `φ`. -/
noncomputable def fibonacci : FusionTheory Bool :=
  ofMultiplicityFree Anyon.fibN Anyon.fibF false id (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun a b c u e e' h1 h2 h3 h4 => by
      by_cases he : e = e'
      · subst he
        rw [if_pos rfl]
        exact Anyon.unitary_fibF.1 a b c u e h1 h2
      · rw [if_neg he]
        exact Anyon.unitary_fibF.2.1 a b c u e e' he h1 h2 h3 h4)
    (fun a b c u f f' h1 h2 h3 h4 => by
      by_cases hf : f = f'
      · subst hf
        rw [if_pos rfl]
        exact Anyon.unitary_fibF.2.2.1 a b c u f h1 h2
      · rw [if_neg hf]
        exact Anyon.unitary_fibF.2.2.2 a b c u f f' hf h1 h2 h3 h4)
    (fun x w u h => (Anyon.fibF_triangle x w u h).1) Anyon.pentagon_fibF
    (fun a => (Anyon.fibF_duality.2 a).2.2.2.2)

/-- The Fibonacci theory has no fusion multiplicities. -/
instance subsingleton_V_fibonacci (a b c : Bool) : Subsingleton (fibonacci.V a b c) :=
  inferInstanceAs (Subsingleton (PLift (Anyon.fibN a b c)))

/-- In the Fibonacci theory `c` splits into `a` and `b` exactly when the fusion rules allow
it. -/
theorem nonempty_V_fibonacci_iff (a b c : Bool) :
    Nonempty (fibonacci.V a b c) ↔ Anyon.fibN a b c :=
  ⟨fun ⟨h⟩ => h.down, fun h => ⟨⟨h⟩⟩⟩

/-- Both labels of the Fibonacci theory are their own antiparticles. -/
theorem dual_fibonacci (a : Bool) : fibonacci.dual a = a :=
  rfl

/-- The Fibonacci fusion rules in terms of the number of particles `τ`: three labels may meet
exactly when the number of labels `τ` among them is not one. The rule is symmetric in the three
labels. -/
theorem fibN_iff_toNat (a b c : Bool) :
    Anyon.fibN a b c ↔ a.toNat + b.toNat + c.toNat ≠ 1 := by
  cases a <;> cases b <;> cases c <;> simp [Anyon.fibN]

/-- The quantum dimensions of the Fibonacci theory: `1` for the vacuum and the golden ratio for
the particle `τ`. -/
theorem qdim_fibonacci (a : Bool) : fibonacci.qdim a = if a then Real.goldenRatio else 1 := by
  change ‖Anyon.fibF a a a a false false‖⁻¹ = _
  cases a
  · simp [Anyon.fibF, Anyon.fibN]
  · rw [Anyon.fibF_amplitude, norm_inv, inv_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.goldenRatio_pos]
    rfl

end FusionTheory
