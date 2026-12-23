import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.Homology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.WordModel
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The chain of genus three

Seven automorphisms of the free group on `a i`, `b i`, `i < 3`, that fix the surface word: the
twists along the chain `a₀, b₀, q₀, b₁, q₁, b₂` and along `a₁`, with `q = b₀ a₀⁻¹ b₀⁻¹ a₁` and
the twist along it `b₀ ↦ q⁻¹ b₀`, `a₁ ↦ q⁻¹ a₁ q`, `b₁ ↦ b₁ q`.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.chain`: the seven elements, `0` being
  the twist along `a₁`.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.chain_data`: their matrices and
  crossed vectors. -/

open scoped commutatorElement

open Matrix

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

variable {g : ℕ}

/-- A letter as a word. -/
def letter (x : Fin g ⊕ Fin g) : List ((Fin g ⊕ Fin g) × Bool) := [(x, true)]

/-- The table of the twist `b i ↦ b i a i` (`e` true) or of its inverse. -/
def tableA (i : Fin g) (e : Bool) : WordTable (Fin g ⊕ Fin g) := fun x =>
  if x = .inr i then [(.inr i, true), (.inl i, e)] else letter x

/-- The table of the twist `a i ↦ a i (b i)⁻¹` (`e` true) or of its inverse. -/
def tableB (i : Fin g) (e : Bool) : WordTable (Fin g ⊕ Fin g) := fun x =>
  if x = .inl i then [(.inl i, true), (.inr i, !e)] else letter x

/-- The word `q = b i (a i)⁻¹ (b i)⁻¹ a j`, or its inverse. -/
def bridgeWord (i j : Fin g) (e : Bool) : List ((Fin g ⊕ Fin g) × Bool) :=
  let q := [(.inr i, true), (.inl i, false), (.inr i, false), (.inl j, true)]
  if e then q else FreeGroup.invRev q

/-- The table of the twist along `q` joining the handles `i`, `j` (`e` true) or of its
inverse. -/
def tableQ (i j : Fin g) (e : Bool) : WordTable (Fin g ⊕ Fin g) := fun x =>
  if x = .inr i then bridgeWord i j (!e) ++ letter (.inr i)
  else if x = .inl j then bridgeWord i j (!e) ++ letter (.inl j) ++ bridgeWord i j e
  else if x = .inr j then letter (.inr j) ++ bridgeWord i j e
  else letter x

/-- The tables of the chain. -/
def chainTable : Fin 7 → Bool → WordTable (Fin 3 ⊕ Fin 3) :=
  ![tableA 1, tableA 0, tableB 0, tableQ 0 1, tableB 1, tableQ 1 2, tableB 2]

/-- The automorphism with the tables of the chain. -/
def chainAut (i : Fin 7) : Aut 3 :=
  Surface.Johnson.autOfImages (fun x => FreeGroup.mk (chainTable i true x))
    (fun x => FreeGroup.mk (chainTable i false x))
    (fun x => by revert x; revert i; decide +kernel)
    (fun x => by revert x; revert i; decide +kernel)

/-- The tables of the chain represent it. -/
theorem represents_chainAut (i : Fin 7) : Represents (chainAut i) (chainTable i true) :=
  fun x => Surface.Johnson.autOfImages_of x

/-- The tables of the inverses. -/
theorem represents_chainAut_inv (i : Fin 7) : Represents (chainAut i)⁻¹ (chainTable i false) :=
  fun x => by
    change (chainAut i).symm (FreeGroup.of x) = _
    rw [MulEquiv.symm_apply_eq, (represents_chainAut i).apply_mk, ← FreeGroup.reduce.self]
    revert x; revert i; decide +kernel

/-- A letter in the chain or its inverse. -/
def chainLetter (p : Fin 7 × Bool) : Aut 3 := cond p.2 (chainAut p.1) (chainAut p.1)⁻¹

/-- The tables of the letters. -/
theorem represents_chainLetter (p : Fin 7 × Bool) :
    Represents (chainLetter p) (chainTable p.1 p.2) := by
  obtain ⟨i, e⟩ := p
  cases e
  · exact represents_chainAut_inv i
  · exact represents_chainAut i

/-- Two products of letters with the same tables are equal. -/
theorem prod_chainLetter_eq {l r : List (Fin 7 × Bool)}
    (h : ∀ a, FreeGroup.reduce
        ((l.map fun p => chainTable p.1 p.2).foldl WordTable.comp WordTable.id a) =
      FreeGroup.reduce
        ((r.map fun p => chainTable p.1 p.2).foldl WordTable.comp WordTable.id a)) :
    (l.map chainLetter).prod = (r.map chainLetter).prod :=
  (represents_prod _ _ represents_chainLetter l).ext (represents_prod _ _ represents_chainLetter r) h

/-- The chain fixes the surface word. -/
theorem chainAut_mem (i : Fin 7) : chainAut i ∈ wordStabilizer 3 := by
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
  revert i
  decide +kernel

/-- **The chain**, indexed by `0, …, 6` and the unit beyond. -/
def chain (n : ℕ) : wordStabilizer 3 :=
  if h : n < 7 then ⟨chainAut ⟨n, h⟩, chainAut_mem _⟩ else 1

/-- The classes of the curves of the chain. -/
def chainClass : Fin 6 → Vec 3 :=
  let e := fun x : Fin 3 ⊕ Fin 3 => (Pi.single x 1 : Vec 3)
  ![e (.inl 0), e (.inr 0), e (.inl 1) - e (.inl 0), e (.inr 1), e (.inl 2) - e (.inl 1),
    e (.inr 2)]

/-- The classes have the intersection numbers of a chain. -/
theorem omega_chainClass : ∀ i j : Fin 6, omega (chainClass i) (chainClass j) =
    if i.val + 1 = j.val then 1 else if j.val + 1 = i.val then -1 else 0 := by
  decide +kernel

/-- The classes of the seven curves. -/
def chainCurve : Fin 7 → Vec 3 :=
  ![chainClass 0 + chainClass 2, chainClass 0, chainClass 1, chainClass 2, chainClass 3,
    chainClass 4, chainClass 5]

/-- The crossed vectors of the chain. -/
def chainVector : Fin 7 → Vec 3 :=
  let e := fun x : Fin 3 ⊕ Fin 3 => (Pi.single x 1 : Vec 3)
  ![-e (.inl 1), -e (.inl 0), e (.inr 0), e (.inl 1) - e (.inl 0), e (.inr 1),
    e (.inl 2) - e (.inl 1), e (.inr 2)]

/-- **The matrices and the crossed vectors of the chain.**  Each acts as the transvection
`x ↦ x - ω(x, v) v` along its class. -/
theorem chain_data : ∀ i : Fin 7, crossed (chainAut i) = chainVector i ∧
    ∀ x : Fin 3 ⊕ Fin 3, classMatrix (chainAut i) *ᵥ Pi.single x 1 =
      Pi.single x 1 - omega (Pi.single x 1) (chainCurve i) • chainCurve i := by
  decide +kernel

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
