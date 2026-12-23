/-
Locality of the complexes of wirings with one type of variables: a part of a wiring whose inner
variables occur nowhere else may be replaced by a part with an equivalent complex.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.LocalWiring

/-!
# Replacing a part of a wiring

Locality of the complexes of wirings is the statement that two wirings made of one common outside
part and of local parts with equivalent complexes over the interface have equivalent complexes.
Its general form compares wirings over two types of variables, each a pushout of the variables of
its local part and of the outside part over the interface.

This file takes that statement as a hypothesis, `KhovanovRozansky.WiringLocality n`, and derives
the form in which the moves on diagrams use it: both wirings have the same variables `ι`, the
local parts are lists over a type `ν` with a map `iν : ν → ι`, the interface is a map
`j : μ → ν`, and the outside part is any list over `ι` that meets the local variables in the
interface only.

* `KhovanovRozansky.WiringLocality n`: locality holds for the wirings of `sl(n)`.
* `KhovanovRozansky.WiringLocality.inner`: a local part may be replaced inside a wiring.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {ι ν μ κ : Type} {n : ℕ}

/-- Locality of the complexes of the wirings for `sl(n)`.  Two wirings are made of one common
outside part `l₀`, over variables `lam`, and of local parts `l₁`, `l₁'` over variables `ν`, `ν'`;
the local parts meet the outside in the interface variables `μ` only, and the variables of the
wirings are exactly those of the two parts.  If the complexes of the local parts over the
interface are equivalent up to `s` shifts of the parity, so are the complexes of the two wirings
over any boundary among the outside variables. -/
def WiringLocality (n : ℕ) : Prop :=
  ∀ {ι ι' κ ν ν' μ lam : Type} (jν : μ → ν) (jν' : μ → ν') (iν : ν → ι) (iν' : ν' → ι')
    (g : lam → ι) (g' : lam → ι') (k : μ → lam) (f₀ : κ → lam),
    Function.Injective iν → Function.Injective iν' → Function.Injective g →
    Function.Injective g' → Function.Injective k → Function.Injective f₀ →
    (∀ x, iν (jν x) = g (k x)) → (∀ x, iν' (jν' x) = g' (k x)) →
    (∀ x, x ∈ Set.range iν ∨ x ∈ Set.range g) →
    (∀ x, x ∈ Set.range iν' ∨ x ∈ Set.range g') →
    (∀ x y, iν x = g y → x ∈ Set.range jν) →
    (∀ x y, iν' x = g' y → x ∈ Set.range jν') →
    ∀ (l₁ : List (PieceCode ν)) (l₁' : List (PieceCode ν')) (l₀ : List (PieceCode lam))
      (w₁ : MvPolynomial μ ℚ) (w : MvPolynomial κ ℚ) (s : ℕ),
    (wiringPiece n l₁).1 = MvPolynomial.rename jν w₁ →
    (wiringPiece n l₁').1 = MvPolynomial.rename jν' w₁ →
    (wiringPiece n (l₁.map (PieceCode.map iν) ++ l₀.map (PieceCode.map g))).1 =
      MvPolynomial.rename (g ∘ f₀) w →
    ComplexEquiv (wiringComplex n l₁ jν w₁) (shiftIter s (wiringComplex n l₁' jν' w₁)) →
    ComplexEquiv
      (wiringComplex n (l₁.map (PieceCode.map iν) ++ l₀.map (PieceCode.map g)) (g ∘ f₀) w)
      (shiftIter s
        (wiringComplex n (l₁'.map (PieceCode.map iν') ++ l₀.map (PieceCode.map g')) (g' ∘ f₀) w))

/-- **A local part of a wiring may be replaced.**  Let a wiring over the variables `ι` consist of
a local part `l₁`, a list of codes over `ν` placed by an injective map `iν : ν → ι`, and of any
other codes `rest`, such that the other codes and the boundary `f` meet the local variables only
in the interface `j : μ → ν`.  If the complex of `l₁` over the interface is equivalent, up to `s`
shifts of the parity, to that of another list `l₁'` over `ν`, then the complex of the wiring is
equivalent, up to `s` shifts, to that of the wiring with `l₁'` in the place of `l₁`. -/
theorem WiringLocality.inner (H : WiringLocality n) (iν : ν → ι) (hiν : Function.Injective iν)
    (j : μ → ν) (hj : Function.Injective j) (l₁ l₁' : List (PieceCode ν))
    (rest : List (PieceCode ι)) (f : κ → ι) (hf : Function.Injective f)
    (hrest : ∀ p ∈ rest, ∀ d ∈ p.vars, ∀ v, d = iν v → v ∈ Set.range j)
    (hfb : ∀ x v, f x = iν v → v ∈ Set.range j)
    (w₁ : MvPolynomial μ ℚ) (w : MvPolynomial κ ℚ) (s : ℕ)
    (hw₁ : (wiringPiece n l₁).1 = MvPolynomial.rename j w₁)
    (hw₁' : (wiringPiece n l₁').1 = MvPolynomial.rename j w₁)
    (hw : (wiringPiece n (l₁.map (PieceCode.map iν) ++ rest)).1 = MvPolynomial.rename f w)
    (hloc : ComplexEquiv (wiringComplex n l₁ j w₁) (shiftIter s (wiringComplex n l₁' j w₁))) :
    ComplexEquiv (wiringComplex n (l₁.map (PieceCode.map iν) ++ rest) f w)
      (shiftIter s (wiringComplex n (l₁'.map (PieceCode.map iν) ++ rest) f w)) := by
  -- the outside variables: those that are no inner variable of the local part
  let P : ι → Prop := fun d => ∀ v, d = iν v → v ∈ Set.range j
  let k : μ → {d : ι // P d} := fun x =>
    ⟨iν (j x), fun v hv => ⟨x, hiν hv⟩⟩
  let f₀ : κ → {d : ι // P d} := fun x => ⟨f x, hfb x⟩
  let l₀ : List (PieceCode {d : ι // P d}) :=
    rest.pmap (fun p hp => p.restrict P hp) hrest
  have hl₀ : l₀.map (PieceCode.map Subtype.val) = rest := map_val_pmap_restrict P rest hrest
  have hk : Function.Injective k := fun x y hxy =>
    hj (hiν (congrArg Subtype.val hxy))
  have hf₀ : Function.Injective f₀ := fun x y hxy => hf (congrArg Subtype.val hxy)
  have hcov : ∀ x : ι, x ∈ Set.range iν ∨ x ∈ Set.range (Subtype.val : {d : ι // P d} → ι) := by
    intro x
    by_cases hx : P x
    · exact Or.inr ⟨⟨x, hx⟩, rfl⟩
    · have hx' : ∃ v, x = iν v ∧ v ∉ Set.range j := by
        by_contra hcon
        exact hx fun v hv => by
          by_contra hv'
          exact hcon ⟨v, hv, hv'⟩
      obtain ⟨v, hv, -⟩ := hx'
      exact Or.inl ⟨v, hv.symm⟩
  have hint : ∀ (x : ν) (y : {d : ι // P d}), iν x = y.1 → x ∈ Set.range j :=
    fun x y hxy => y.2 x hxy.symm
  have key := H j j iν iν (Subtype.val : {d : ι // P d} → ι) Subtype.val k f₀ hiν hiν
    Subtype.val_injective Subtype.val_injective hk hf₀ (fun _ => rfl) (fun _ => rfl) hcov hcov
    hint hint l₁ l₁' l₀ w₁ w s hw₁ hw₁' (by rw [hl₀]; exact hw) hloc
  rw [hl₀] at key
  exact key

end KhovanovRozansky
