import Canon.Jacobi.StringLinkAlgebra
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.Jacobi.LegCount
import Canon.Lemmas.Jacobi.StrandChords

/-!
# The algebra of closed Jacobi diagrams for string links: laws and small diagrams

The product of the algebra of closed Jacobi diagrams for string links on `n` strands places one
diagram above the other; it adds the degrees, and two diagrams with no strand in common commute.
A linear map out of the algebra is the same as a function on diagrams that respects the
identification of diagrams and the relations AS, IHX and STU. Without strands the algebra
consists of the multiples of the empty diagram. On three strands the chords between the first
two and between the last two strands do not commute: their commutator is a tripod. The algebra
is the ring `Jacobi.TangleSpace.strandRing` of diagrams on the strands `Fin n`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram SmallDiagram

namespace stringLinkAlgebra

variable (k : Type*) [CommRing k] (n : ℕ)

theorem one_def :
    (1 : stringLinkAlgebra k n) = of k (stringLinkKinds n) (empty (StringLinkStrand n)) :=
  rfl

/-- The class of a diagram on `n` strands, as an element of the algebra of closed Jacobi
diagrams for string links. -/
def cls (D : TangleDiagram (StringLinkStrand n)) : stringLinkAlgebra k n :=
  of k (stringLinkKinds n) D

/-- The product of the classes of two diagrams is the class of the first placed above the
second. -/
theorem of_mul_of (D E : TangleDiagram (StringLinkStrand n)) :
    (of k (stringLinkKinds n) D : stringLinkAlgebra k n) * of k (stringLinkKinds n) E =
      of k (stringLinkKinds n) (D.stack E) :=
  stack_of_of k _ _ D E

/-- The classes of two diagrams that have no strand in common commute. -/
theorem of_mul_of_comm_of_disjoint (D E : TangleDiagram (StringLinkStrand n))
    (h : ∀ s, D.legs s = [] ∨ E.legs s = []) :
    (of k (stringLinkKinds n) D : stringLinkAlgebra k n) * of k (stringLinkKinds n) E =
      of k (stringLinkKinds n) E * of k (stringLinkKinds n) D :=
  stack_of_of_comm_of_disjoint k _ _ D E h

/-- The degrees of two factors add up. -/
theorem mul_mem_degreePart {i j : ℕ} {a b : stringLinkAlgebra k n}
    (ha : a ∈ degreePart k (stringLinkKinds n) i) (hb : b ∈ degreePart k (stringLinkKinds n) j) :
    a * b ∈ degreePart k (stringLinkKinds n) (i + j) :=
  stack_mem_degreePart k _ _ ha hb

variable {n}

/-- STU for two legs that follow each other on a strand. -/
theorem of_fuse (D : TangleDiagram (StringLinkStrand n)) {s : StringLinkStrand n}
    {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q) (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    of k (stringLinkKinds n) (D.fuse p q hpq) =
      of k (stringLinkKinds n) D - of k (stringLinkKinds n) (D.permLegs (Equiv.swap p q)) :=
  of_stu D hpq (Or.inl rfl) hl

/-- Bijections of the trivalent vertices and of the legs that carry the edges and the cyclic
orders of a diagram to those of another one, and the list of legs on every strand to the list of
legs on the same strand, identify the two diagrams. -/
theorem iso_of_equiv {D E : TangleDiagram (StringLinkStrand n)} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (hpair : ∀ x, E.graph.pair (halfEdgeEquiv f g x) = halfEdgeEquiv f g (D.graph.pair x))
    (hlegs : ∀ s, E.legs s = (D.legs s).map g) :
    Iso (stringLinkKinds n) D E :=
  Iso.of_pair f g hpair fun s => SiteKind.SameLegs.of_eq _ (hlegs s)

variable (n)

/-- A function on diagrams on `n` strands that takes equal values on identified diagrams and
respects the relations AS, IHX and STU extends to exactly one linear map on the algebra: the
space has no further relations. -/
theorem existsUnique_linearMap {M : Type*} [AddCommGroup M] [Module k M]
    (f : TangleDiagram (StringLinkStrand n) → M)
    (hiso : ∀ D E, TangleDiagram.Iso (stringLinkKinds n) D E → f E = f D)
    (has : ∀ (D : TangleDiagram (StringLinkStrand n)) (v : D.V) (i j : Fin 3), i ≠ j →
      f (D.swapSlots v i j) = - f D)
    (hihx : ∀ (D : TangleDiagram (StringLinkStrand n)) (v w : D.V)
      (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w →
      f D = f (D.ihxSwap v w 1 hD (by decide)) + f (D.ihxSwap v w 2 hD (by decide)))
    (hstu : ∀ (D : TangleDiagram (StringLinkStrand n)) (s : StringLinkStrand n)
      (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q), D.legs s = l₁ ++ p :: q :: l₂ →
      f (D.fuse p q hpq) = f D - f (D.permLegs (Equiv.swap p q))) :
    ∃! F : stringLinkAlgebra k n →ₗ[k] M, ∀ D, F (of k (stringLinkKinds n) D) = f D := by
  have hne : ∀ s : StringLinkStrand n, stringLinkKinds n s = SiteKind.interval := fun _ => rfl
  refine ⟨lift f hiso has hihx (fun D s l₁ l₂ p q hpq _ hl => hstu D s l₁ l₂ p q hpq hl)
    (fun D s _ hs _ => absurd hs (by rw [hne]; decide)), fun D => lift_of _ _ _ _ _ _ D,
    fun G hG => hom_ext fun D => ?_⟩
  rw [hG]
  exact (lift_of _ _ _ _ _ _ D).symm

/-- The scalars embed into the algebra: the multiples of the empty diagram are told apart by the
functional that reads off the coefficient of the diagram without vertices. -/
theorem algebraMap_injective : Function.Injective (algebraMap k (stringLinkAlgebra k n)) := by
  intro c d h
  have h' := congrArg (vertexFree k (stringLinkKinds n) 0) h
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
    one_def, vertexFree_of, if_pos ⟨rfl, rfl⟩, smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h'
  exact h'

/-- Without strands there is only the empty diagram: the algebra consists of the multiples of
the unit. -/
theorem eq_smul_one (x : stringLinkAlgebra k 0) : ∃ c : k, x = c • 1 := by
  induction x using induction_on with
  | h0 => exact ⟨0, (zero_smul k _).symm⟩
  | hof D =>
    have : IsEmpty D.L := ⟨fun l => (D.legs_cover l).choose.elim0⟩
    have : IsEmpty D.V := ⟨fun v => isEmptyElim (D.linked_leg v).choose⟩
    exact ⟨1, by rw [one_smul, one_def, of_iso (iso_empty_of_isEmpty D)]⟩
  | hadd x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, (add_smul c d _).symm⟩
  | hsmul r x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨r * c, (mul_smul r c _).symm⟩

/-- Over a nontrivial ring a chord is not a multiple of the empty diagram: the functional that
reads off the coefficient of the diagrams without trivalent vertices that have the numbers of
legs of the chord on the strands is `1` on the chord and `0` on the unit. -/
theorem of_strandChord_ne_smul_one [Nontrivial k] (a b : StringLinkStrand n) (c : k) :
    of k (stringLinkKinds n) (strandChord a b) ≠ c • (1 : stringLinkAlgebra k n) := by
  classical
  intro h
  have h1 := congrArg (legCount k (stringLinkKinds n)
    fun m : StringLinkStrand n → ℕ => if m = (strandChord a b).numLegs then (1 : k) else 0) h
  have hne : (empty (StringLinkStrand n)).numLegs ≠ (strandChord a b).numLegs := fun e => by
    have ha := congrFun e a
    have h2 : (strandChord a b).numLegs a = 1 + (if a = b then 1 else 0) := by
      change ((if a = a then [(0 : Fin 2)] else []) ++ (if a = b then [1] else [])).length = _
      rw [if_pos rfl]
      split_ifs <;> rfl
    have h0 : (empty (StringLinkStrand n)).numLegs a = 0 := rfl
    omega
  have hV : Fintype.card (strandChord a b).V = 0 := rfl
  have hV' : Fintype.card (empty (StringLinkStrand n)).V = 0 := rfl
  rw [one_def, map_smul, legCount_of, legCount_of, if_pos hV, if_pos hV', if_pos rfl, if_neg hne,
    smul_zero] at h1
  exact one_ne_zero h1

/-- The algebra for string links on `n` strands is the ring of Jacobi diagrams on the strands
`Fin n` with the stacking product: the two have the same elements, product and unit. -/
def toStrandSpace :
    stringLinkAlgebra k n ≃ₐ[k] TangleSpace k (fun _ : Fin n => SiteKind.interval) :=
  AlgEquiv.ofLinearEquiv (LinearEquiv.refl k (TangleSpace k (fun _ : Fin n => SiteKind.interval)))
    rfl (fun _ _ => rfl)

theorem toStrandSpace_of (D : TangleDiagram (StringLinkStrand n)) :
    toStrandSpace k n (of k (stringLinkKinds n) D) = of k (fun _ : Fin n => SiteKind.interval) D :=
  rfl

/-! ### Chords on three strands -/

/-- Over a nontrivial ring, on three strands the chord between the first two strands and the
chord between the last two do not commute. -/
theorem of_strandChord_mul_of_strandChord_ne [Nontrivial k] :
    (of k (stringLinkKinds 3) (strandChord (0 : StringLinkStrand 3) 1) : stringLinkAlgebra k 3) *
        of k (stringLinkKinds 3) (strandChord (1 : StringLinkStrand 3) 2) ≠
      of k (stringLinkKinds 3) (strandChord (1 : StringLinkStrand 3) 2) *
        of k (stringLinkKinds 3) (strandChord (0 : StringLinkStrand 3) 1) := by
  rw [of_mul_of, of_mul_of]
  exact of_stack_chord01_chord12_ne k

/-- On three strands the commutator of the chord between the first two strands and the chord
between the last two is the class of a tripod with one leg on each strand. -/
theorem of_strandChord_mul_of_strandChord_sub :
    (of k (stringLinkKinds 3) (strandChord (0 : StringLinkStrand 3) 1) : stringLinkAlgebra k 3) *
        of k (stringLinkKinds 3) (strandChord (1 : StringLinkStrand 3) 2) -
      of k (stringLinkKinds 3) (strandChord (1 : StringLinkStrand 3) 2) *
        of k (stringLinkKinds 3) (strandChord (0 : StringLinkStrand 3) 1) =
      of k (stringLinkKinds 3) (strandTripod (1 : StringLinkStrand 3) 2 0) := by
  rw [of_mul_of, of_mul_of]
  exact of_stack_chord_sub_of_stack_chord k

end stringLinkAlgebra

end Jacobi

end
