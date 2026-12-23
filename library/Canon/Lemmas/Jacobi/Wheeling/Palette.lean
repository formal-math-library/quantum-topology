import Canon.Lemmas.Jacobi.Wheeling.FuseSum
import Canon.Lemmas.Jacobi.Wheeling.Strut
import Mathlib.Algebra.FreeAlgebra

/-!
# The colours and the rims of the calculus of wheels

The wheels with legs of two colours are studied through open rims. A `Jacobi.TangleSpace.Palette`
fixes, among the plain colours of a space of Jacobi diagrams, the two colours of the variables
and four auxiliary colours: `e`, the colour of the marked spoke of a wheel; `ρ`, the colour of
the open end of a rim; `t`, the colour of the free end of a tooth; and `r`, the colour of the
roots of the trees. A *tooth* is a strut from `t` to the colour of a variable, the *seed* is the
strut from `ρ` to `e`, and attaching a tooth merges its free end into the open end of a rim. The
noncommutative polynomials in two variables act on the space of diagrams, the variable `j`
attaching minus a tooth of its colour, and the *rim* of a polynomial is its value on the seed:
for a word, up to sign, the path from the open end to the marked leg that carries the letters of
the word as teeth.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type}

/-- The colours of the calculus of wheels in a space of Jacobi diagrams: the colours `a 0`, `a 1`
of the two variables, the colour `e` of the marked spoke, the colour `ρ` of the open end of a
rim, the colour `t` of the free end of a tooth and the colour `r` of the roots; all are plain
colours and they are pairwise distinct. -/
structure Palette (κ : S → SiteKind) where
  /-- The colours of the two variables. -/
  a : Fin 2 → S
  /-- The colour of the marked spoke. -/
  e : S
  /-- The colour of the open end of a rim. -/
  ρ : S
  /-- The colour of the free end of a tooth. -/
  t : S
  /-- The colour of the roots. -/
  r : S
  /-- The colours of the variables are plain. -/
  ha : ∀ j, κ (a j) = SiteKind.asterisk
  /-- The colour of the marked spoke is plain. -/
  he : κ e = SiteKind.asterisk
  /-- The colour of the open end is plain. -/
  hρ : κ ρ = SiteKind.asterisk
  /-- The colour of the free end of a tooth is plain. -/
  ht : κ t = SiteKind.asterisk
  /-- The colour of the roots is plain. -/
  hr : κ r = SiteKind.asterisk
  /-- The six colours are pairwise distinct. -/
  nodup : [a 0, a 1, e, ρ, t, r].Nodup

namespace Palette

variable {κ : S → SiteKind} (p : Palette κ)

/-- The six colours of a palette are pairwise distinct. -/
theorem ne_all : p.a 0 ≠ p.a 1 ∧ (∀ j, p.a j ≠ p.e) ∧ (∀ j, p.a j ≠ p.ρ) ∧ (∀ j, p.a j ≠ p.t) ∧
    (∀ j, p.a j ≠ p.r) ∧ p.e ≠ p.ρ ∧ p.e ≠ p.t ∧ p.e ≠ p.r ∧ p.ρ ≠ p.t ∧ p.ρ ≠ p.r ∧
    p.t ≠ p.r := by
  have h := p.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h
  obtain ⟨⟨h01, h0e, h0ρ, h0t, h0r⟩, ⟨h1e, h1ρ, h1t, h1r⟩, ⟨heρ, het, her⟩, ⟨hρt, hρr⟩, htr⟩ := h
  refine ⟨h01, ?_, ?_, ?_, ?_, heρ, het, her, hρt, hρr, htr⟩ <;>
    · intro j
      fin_cases j <;> assumption

/-- The colour of a variable is not the colour of the marked spoke. -/
theorem a_ne_e (j : Fin 2) : p.a j ≠ p.e := p.ne_all.2.1 j

/-- The colour of a variable is not the colour of the open end. -/
theorem a_ne_ρ (j : Fin 2) : p.a j ≠ p.ρ := p.ne_all.2.2.1 j

/-- The colour of a variable is not the colour of the free end of a tooth. -/
theorem a_ne_t (j : Fin 2) : p.a j ≠ p.t := p.ne_all.2.2.2.1 j

/-- The colour of a variable is not the colour of the roots. -/
theorem a_ne_r (j : Fin 2) : p.a j ≠ p.r := p.ne_all.2.2.2.2.1 j

/-- The colour of the marked spoke is not the colour of the open end. -/
theorem e_ne_ρ : p.e ≠ p.ρ := p.ne_all.2.2.2.2.2.1

/-- The colour of the marked spoke is not the colour of the free end of a tooth. -/
theorem e_ne_t : p.e ≠ p.t := p.ne_all.2.2.2.2.2.2.1

/-- The colour of the marked spoke is not the colour of the roots. -/
theorem e_ne_r : p.e ≠ p.r := p.ne_all.2.2.2.2.2.2.2.1

/-- The colour of the open end is not the colour of the free end of a tooth. -/
theorem ρ_ne_t : p.ρ ≠ p.t := p.ne_all.2.2.2.2.2.2.2.2.1

/-- The colour of the open end is not the colour of the roots. -/
theorem ρ_ne_r : p.ρ ≠ p.r := p.ne_all.2.2.2.2.2.2.2.2.2.1

/-- The colour of the free end of a tooth is not the colour of the roots. -/
theorem t_ne_r : p.t ≠ p.r := p.ne_all.2.2.2.2.2.2.2.2.2.2

/-- The two variables have distinct colours. -/
theorem a_injective : Function.Injective p.a := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd h p.ne_all.1 | exact absurd h.symm p.ne_all.1

end Palette

variable {κ : S → SiteKind}
  [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)] [DecidableEq S]
  (p : Palette κ)

/-- A tooth: the class of the strut from the colour `t` to the colour of the variable `j`. -/
def tooth (j : Fin 2) : TangleSpace k κ := of k κ (struts p.t (p.a j) (p.a_ne_t j).symm 1)

/-- The seed of the rims: the class of the strut from the colour `ρ` to the colour `e`. -/
def seed : TangleSpace k κ := of k κ (struts p.ρ p.e p.e_ne_ρ.symm 1)

/-- The rooted strut of the variable `i`: the class of the strut from the colour of the roots to
the colour of the variable. -/
def rootStrut (i : Fin 2) : TangleSpace k κ := of k κ (struts p.r (p.a i) (p.a_ne_r i).symm 1)

/-- Attaching a tooth of the variable `j` at the open ends: the free end of the tooth is merged
into the legs of colour `ρ`. -/
def app (j : Fin 2) : Module.End k (TangleSpace k κ) :=
  fuseSum κ p.ρ p.t p.hρ p.ht ∘ₗ LinearMap.mulLeft k (tooth p j)

/-- Attaching a tooth is the merging of its free end into the open ends, on the product. -/
theorem app_apply (j : Fin 2) (Y : TangleSpace k κ) :
    app p j Y = fuseSum κ p.ρ p.t p.hρ p.ht (tooth p j * Y) := rfl

/-- The bracket of a rooted element with the variable `j`: the free end of a tooth is merged
into the roots. -/
def next (T : TangleSpace k κ) (j : Fin 2) : TangleSpace k κ :=
  fuseSum κ p.r p.t p.hr p.ht (T * tooth p j)

/-- The action of the noncommutative polynomials in two variables on the space of diagrams: the
variable `j` attaches minus a tooth of its colour at the open ends. -/
def rimRep : FreeAlgebra k (Fin 2) →ₐ[k] Module.End k (TangleSpace k κ) :=
  FreeAlgebra.lift k fun j => - app p j

/-- The variable `j` acts by attaching minus a tooth. -/
theorem rimRep_ι (j : Fin 2) : rimRep p (FreeAlgebra.ι k j) = - app (k := k) p j :=
  FreeAlgebra.lift_ι_apply _ _

/-- The rim of a noncommutative polynomial: its value on the seed. -/
def rim (a : FreeAlgebra k (Fin 2)) : TangleSpace k κ := rimRep p a (seed p)

/-- The rim of the constant polynomial `1` is the seed. -/
theorem rim_one : rim (k := k) p 1 = seed p := by
  rw [rim, map_one, Module.End.one_apply]

/-- The rim of the zero polynomial vanishes. -/
theorem rim_zero : rim (k := k) p 0 = 0 := by
  rw [rim, map_zero, LinearMap.zero_apply]

/-- The rim of a product is the action of the first factor on the rim of the second. -/
theorem rim_mul (a b : FreeAlgebra k (Fin 2)) : rim p (a * b) = rimRep p a (rim p b) := by
  rw [rim, map_mul, Module.End.mul_apply, rim]

/-- Multiplying a polynomial by a variable on the left attaches minus a tooth to its rim. -/
theorem rim_ι_mul (j : Fin 2) (a : FreeAlgebra k (Fin 2)) :
    rim p (FreeAlgebra.ι k j * a) = - app p j (rim p a) := by
  rw [rim_mul, rimRep_ι, LinearMap.neg_apply]

/-- The rim is additive. -/
theorem rim_sub (a b : FreeAlgebra k (Fin 2)) : rim p (a - b) = rim p a - rim p b := by
  rw [rim, map_sub, LinearMap.sub_apply, rim, rim]

end TangleSpace

end Jacobi

end
