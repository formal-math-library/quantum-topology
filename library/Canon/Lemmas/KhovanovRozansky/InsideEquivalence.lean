import Canon.KhovanovRozansky.CobordismMap

/-!
# Isomorphisms in the homotopy category inside a disc

For two marked link diagrams with a common outside of a disc, an isomorphism of the parts inside,
in the homotopy category of complexes over the homotopy category of graded factorizations, gives an
isomorphism of the two complexes that is linear over the outside together with its inverse and the
homotopies.  Forgetting this leaves the isomorphisms of the two complexes, and with everything
inside the disc nothing is forgotten.

## Main definitions

* `KhovanovRozansky.DiscMatching.IsNullHomotopic`: maps that are null homotopic over the outside.
* `KhovanovRozansky.DiscMatching.IsLocalEquivalence`: isomorphisms that are linear over the outside,
  with an inverse and homotopies that are linear over the outside too.
* `KhovanovRozansky.DiscMatching.IsLocallyAssignedMap`: the maps assigned to a change in the disc
  that are isomorphisms of this kind if the change has no critical point.

## Main results

* `KhovanovRozansky.DiscMatching.IsLocalEquivalence.isHomotopyEquivalence`: these are isomorphisms
  of the two complexes in the homotopy category.
* `KhovanovRozansky.DiscMatching.isLocalEquivalence_iff_of_allInside`: with everything inside the
  disc they are all of these isomorphisms.
-/

namespace KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation}

namespace DiscMatching

section Definitions

variable (L : DiscMatching X Y) (n : ℕ)

/-- The matching of the first diagram with itself with the same outside. -/
def source : DiscMatching X X :=
  ⟨L.marking, L.marking, L.positions.trans L.positions.symm, L.marks.trans L.marks.symm⟩

/-- The map has parity `p`, cohomological degree `h` and internal degree `q`. -/
def IsHomogeneous (p : ZMod 2) (h q : ℤ) (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) :
    Prop :=
  ∀ ε i j v, L.marking.HasTridegree n ε i j v →
    L.marking'.HasTridegree n (ε + p) (i + h) (j + q) (f v)

/-- The map is zero up to homotopy in complexes over the homotopy category of graded factorizations,
with homotopies that are linear over the outside: it is `dη + ηd` for a map `η` of factorizations of
cohomological degree `-1`, up to a homotopy `K` of factorizations. -/
def IsNullHomotopic (p : ZMod 2) (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) : Prop :=
  ∃ η K, L.IsOutsideLinear n p 1 η ∧ L.IsHomogeneous n p (-1) 0 η ∧
    (∀ v, L.marking'.factorDifferential n (η v) =
      MatrixFactorization.paritySign p • η (L.marking.factorDifferential n v)) ∧
    L.IsOutsideLinear n (p + 1) 0 K ∧ L.IsHomogeneous n (p + 1) 0 (-(n + 1 : ℤ)) K ∧
    ∀ v, f v = L.marking'.edgeDifferential n (η v) + η (L.marking.edgeDifferential n v) +
      (L.marking'.factorDifferential n (K v) +
        MatrixFactorization.paritySign p • K (L.marking.factorDifferential n v))

/-- The map is an isomorphism of the complexes of the two marked diagrams in the homotopy category,
the second shifted by the parity `p`, all of which is linear over the outside: the map, an inverse
up to homotopy and the homotopies. -/
def IsLocalEquivalence (p : ZMod 2) (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) : Prop :=
  L.IsInsideMap n p 0 0 f ∧ ∃ g, L.symm.IsInsideMap n p 0 0 g ∧
    L.source.IsNullHomotopic n 0 (g ∘ₗ f - LinearMap.id) ∧
    L.symm.source.IsNullHomotopic n 0 (f ∘ₗ g - LinearMap.id)

/-- The map is assigned to a change of kind `k` in the disc: for an isotopy of the plane or a
Reidemeister move an isomorphism that is linear over the outside with an inverse and homotopies, for
a birth, a death or a saddle `ι`, `ε` or `η`. -/
def IsLocallyAssignedMap (k : Knot.MoveKind) (g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) :
    Prop :=
  match k with
  | .isotopy | .reidemeister => L.IsLocalEquivalence n (stepParity X Y k) g
  | .birth | .death | .saddle => L.IsMorseMap n k g

end Definitions

variable {L : DiscMatching X Y} {n : ℕ}

/-- In the signs outside only the height of a map modulo two matters. -/
theorem isOutsideLinear_congr {p : ZMod 2} {h h' : ℤ} (hh : Even (h - h'))
    {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hf : L.IsOutsideLinear n p h f) :
    L.IsOutsideLinear n p h' f := by
  refine ⟨hf.1, fun r r' hr e a b v => ?_⟩
  have hs : ∀ z : ℤ, (h * z).negOnePow = (h' * z).negOnePow := fun z => by
    rw [Int.negOnePow_eq_iff, ← sub_mul]
    exact hh.mul_right z
  rw [hf.2 r r' hr e a b v, hs]

/-- A map of a marked diagram to itself that is null homotopic inside a disc is null homotopic. -/
theorem IsNullHomotopic.isNullHomotopic {m : LinkMarking X} {P : m.Position ≃. m.Position}
    {M : m.MarkVar ≃. m.MarkVar} {f : m.Chain n →ₗ[ℚ] m.Chain n}
    (hf : IsNullHomotopic (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 f) : m.IsNullHomotopic n f := by
  obtain ⟨η, K, -, h₁, h₂, -, h₃, h₄⟩ := hf
  have h1 : MatrixFactorization.paritySign 0 = 1 := rfl
  simp only [h1, one_smul] at h₂ h₄
  refine ⟨η, K, fun ε i j v hv => ?_, h₂, fun ε i j v hv => ?_, h₄⟩
  · have h := h₁ ε i j v hv
    rwa [add_zero, add_zero] at h
  · have h := h₃ ε i j v hv
    rwa [add_zero, zero_add] at h

/-- With all of a marked diagram inside the disc, null homotopic inside the disc means null
homotopic. -/
theorem isNullHomotopic_iff_of_allInside {m : LinkMarking X} {P : m.Position ≃. m.Position}
    {M : m.MarkVar ≃. m.MarkVar} (hP : ∀ r, P r = none) (hM : ∀ x, M x = none)
    {f : m.Chain n →ₗ[ℚ] m.Chain n} :
    IsNullHomotopic (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 f ↔ m.IsNullHomotopic n f := by
  refine ⟨IsNullHomotopic.isNullHomotopic, fun ⟨η, K, h₁, h₂, h₃, h₄⟩ => ?_⟩
  have hl : ∀ (p : ZMod 2) (h : ℤ) (g : m.Chain n →ₗ[ℚ] m.Chain n),
      IsOutsideLinear (X := X) (Y := X) ⟨m, m, P, M⟩ n p h g := fun p h g =>
    ⟨fun x _ hx => absurd ((hM x).symm.trans hx) (Option.some_ne_none _).symm,
      fun r _ hr => absurd ((hP r).symm.trans hr) (Option.some_ne_none _).symm⟩
  have h1 : MatrixFactorization.paritySign 0 = 1 := rfl
  refine ⟨η, K, hl _ _ _, fun ε i j v hv => ?_, fun v => ?_, hl _ _ _, fun ε i j v hv => ?_,
    fun v => ?_⟩
  · rw [add_zero, add_zero]
    exact h₁ ε i j v hv
  · rw [h1, one_smul]
    exact h₂ v
  · rw [add_zero, zero_add]
    exact h₃ ε i j v hv
  · rw [h1, one_smul]
    exact h₄ v

/-- An isomorphism linear over the outside is an isomorphism of the complexes of the two marked
diagrams in the homotopy category. -/
theorem IsLocalEquivalence.isHomotopyEquivalence {p : ZMod 2}
    {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hf : L.IsLocalEquivalence n p f) :
    L.marking.IsHomotopyEquivalence n L.marking' p f :=
  have ⟨⟨_, K, _, hK⟩, g, ⟨_, J, _, hJ⟩, h₁, h₂⟩ := hf
  ⟨⟨K, hK⟩, g, ⟨J, hJ⟩, h₁.isNullHomotopic, h₂.isNullHomotopic⟩

/-- With both marked diagrams inside the disc, the isomorphisms linear over the outside are all
isomorphisms of the two complexes in the homotopy category. -/
theorem isLocalEquivalence_iff_of_allInside (hP : ∀ r, L.positions r = none)
    (hM : ∀ x, L.marks x = none) {p : ZMod 2} {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} :
    L.IsLocalEquivalence n p f ↔ L.marking.IsHomotopyEquivalence n L.marking' p f := by
  have hP' : ∀ r, L.positions.symm r = none := fun r => Option.eq_none_iff_forall_ne_some.2
    fun r' h => absurd ((hP r').symm.trans (L.positions.mem_iff_mem.1 h))
      (Option.some_ne_none _).symm
  have hM' : ∀ x, L.marks.symm x = none := fun x => Option.eq_none_iff_forall_ne_some.2
    fun x' h => absurd ((hM x').symm.trans (L.marks.mem_iff_mem.1 h)) (Option.some_ne_none _).symm
  have hl : ∀ (p : ZMod 2) (h : ℤ) (g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n),
      L.IsOutsideLinear n p h g := fun p h g =>
    ⟨fun x _ hx => absurd ((hM x).symm.trans hx) (Option.some_ne_none _).symm,
      fun r _ hr => absurd ((hP r).symm.trans hr) (Option.some_ne_none _).symm⟩
  have hl' : ∀ (p : ZMod 2) (h : ℤ) (g : L.symm.marking.Chain n →ₗ[ℚ] L.symm.marking'.Chain n),
      L.symm.IsOutsideLinear n p h g := fun p h g =>
    ⟨fun x _ hx => absurd ((hM' x).symm.trans hx) (Option.some_ne_none _).symm,
      fun r _ hr => absurd ((hP' r).symm.trans hr) (Option.some_ne_none _).symm⟩
  have none_trans : ∀ {α β : Type} (Q : α ≃. β), (∀ a, Q a = none) → ∀ a,
      (Q.trans Q.symm) a = none := fun Q hQ a => by
    show (Q a).bind Q.symm = none
    rw [hQ a]
    rfl
  refine ⟨IsLocalEquivalence.isHomotopyEquivalence, fun ⟨⟨K, hK⟩, g, ⟨J, hJ⟩, h₁, h₂⟩ =>
    ⟨⟨hl _ _ _, K, hl _ _ _, hK⟩, g, ⟨hl' _ _ _, J, hl' _ _ _, hJ⟩, ?_, ?_⟩⟩
  · exact (isNullHomotopic_iff_of_allInside (none_trans _ hP) (none_trans _ hM)).2 h₁
  · exact (isNullHomotopic_iff_of_allInside (none_trans _ hP') (none_trans _ hM')).2 h₂

end DiscMatching

end KhovanovRozansky
