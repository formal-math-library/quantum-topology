import Canon.Lemmas.KhovanovRozansky.BoundaryMarks
import Canon.Lemmas.KhovanovRozansky.InsideEquivalence
import Canon.Lemmas.FurtherTheorems.TangleCobordism.GradedParts
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OutsideEdges

/-!
# Isomorphisms inside a disc without the marks outside

A map that is linear over the outside of a disc may have matched marks in its coefficients that no
factor inside the disc has at an end.  The part of the map that keeps the degrees in these marks has
none of them, so that it is the identity outside tensored with a map inside.  If the map is an
isomorphism in the homotopy category, so is this part, and its inverse and the homotopies can be
taken to be the identity outside tensored with maps inside too.

## Main definitions

* `Supplements.IsOutsideIdentity`: the maps of the form `1 ⊗ F`.
* `Supplements.IsInsideEquivalence`: the isomorphisms in the homotopy category that have this form
  together with an inverse and the homotopies.
* `FurtherTheorems.TangleCobordism.markPart`: the part of a map that keeps the degrees in some marks.

## Main results

* `Supplements.exists_isInsideEquivalence`: if some isomorphism is linear over the outside, there
  is one of this form.
* `KhovanovRozansky.DiscMatching.IsLocallyAssignedMap.exists_isAssignedMap`: then there is a map
  assigned to the change in the disc.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking MvPolynomial

namespace Supplements

variable {X Y : Σ P : Diagram.PD, P.Orientation} (L : DiscMatching X Y) (n : ℕ)

/-- Two matched marks lie outside the disc and not on its boundary: they are at no end of a factor
inside. -/
def AreOutside (x : L.marking.MarkVar) (x' : L.marking'.MarkVar) : Prop :=
  x' ∈ L.marks x ∧ (∀ r, L.positions r = none → x ∉ L.marking.ends r) ∧
    ∀ r', L.positions.symm r' = none → x' ∉ L.marking'.ends r'

/-- The map has the form `1 ⊗ F` of the identity of the outside tensored with a map `F` of the parts
inside, of parity `p` and cohomological degree `h`: it is linear over the outside and brings in no
mark outside, so that such a mark occurs in the image of a chain only if it occurs in the chain. -/
def IsOutsideIdentity (p : ZMod 2) (h : ℤ) (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) :
    Prop :=
  L.IsOutsideLinear n p h f ∧
    ∀ x x', AreOutside L x x' → ∀ v, (∀ γ, x ∉ (v γ).vars) → ∀ γ, x' ∉ (f v γ).vars

/-- The map is a morphism of the complexes of the two marked diagrams of the form `1 ⊗ F`, and so is
the homotopy that goes with it. -/
def IsInsideMorphism (p : ZMod 2) (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) : Prop :=
  IsOutsideIdentity L n p 0 f ∧
    ∃ K, IsOutsideIdentity L n (p + 1) 1 K ∧ L.marking.IsChainMapWith n L.marking' p 0 0 f K

/-- The map is zero up to homotopies of the form `1 ⊗ F`. -/
def IsNullInside (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) : Prop :=
  ∃ η K, IsOutsideIdentity L n 0 (-1) η ∧ L.IsHomogeneous n 0 (-1) 0 η ∧
    (∀ v, L.marking'.factorDifferential n (η v) = η (L.marking.factorDifferential n v)) ∧
    IsOutsideIdentity L n 1 0 K ∧ L.IsHomogeneous n 1 0 (-(n + 1 : ℤ)) K ∧
    ∀ v, f v = L.marking'.edgeDifferential n (η v) + η (L.marking.edgeDifferential n v) +
      (L.marking'.factorDifferential n (K v) + K (L.marking.factorDifferential n v))

/-- The map is an isomorphism in the homotopy category of the form `1 ⊗ F`, with an inverse and
homotopies of this form. -/
def IsInsideEquivalence (p : ZMod 2) (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) : Prop :=
  IsInsideMorphism L n p f ∧ ∃ g, IsInsideMorphism L.symm n p g ∧
    IsNullInside L.source n (g ∘ₗ f - LinearMap.id) ∧
    IsNullInside L.symm.source n (f ∘ₗ g - LinearMap.id)

end Supplements

namespace FurtherTheorems.TangleCobordism

open Supplements (AreOutside IsOutsideIdentity IsNullInside)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {I : Type}

/-- The monomials at the choices, a basis of the chains over the rational numbers. -/
def linkBasis (m : LinkMarking X) (n : ℕ) :
    Module.Basis (Σ _ : m.Index n, m.MarkVar →₀ ℕ) ℚ (m.Chain n) :=
  Finsupp.basis fun _ => basisMonomials m.MarkVar ℚ

/-- The chain has the degrees `s` in the marks `u`. -/
def HasMarkDegree {m : LinkMarking X} (u : I → m.MarkVar) (s : I → ℤ) (v : m.Chain n) : Prop :=
  HasDegreeIn (linkBasis m n) (fun x i => (x.2 (u i) : ℤ)) s v

/-- The part of a map of chains that keeps the degrees, those in the marks `u` becoming those in the
marks `u'`. -/
def markPart {m : LinkMarking X} {m' : LinkMarking Y} (u : I → m.MarkVar) (u' : I → m'.MarkVar)
    (f : m.Chain n →ₗ[ℚ] m'.Chain n) : m.Chain n →ₗ[ℚ] m'.Chain n :=
  mapPart (linkBasis m n) (fun x i => (x.2 (u i) : ℤ)) (linkBasis m' n)
    (fun x i => (x.2 (u' i) : ℤ)) 0 f

section parts

variable {m : LinkMarking X} {m' : LinkMarking Y} {u : I → m.MarkVar} {u' : I → m'.MarkVar}
  {s e : I → ℤ} {v : m.Chain n} {f : m.Chain n →ₗ[ℚ] m'.Chain n}

theorem linkBasis_apply (γ : m.Index n) (w : m.MarkVar →₀ ℕ) :
    linkBasis m n ⟨γ, w⟩ = Finsupp.single γ (monomial w 1) := by
  rw [linkBasis, Finsupp.coe_basis, coe_basisMonomials]

theorem mem_support_iff_repr {γ : m.Index n} {w : m.MarkVar →₀ ℕ} :
    w ∈ (v γ).support ↔ (linkBasis m n).repr v ⟨γ, w⟩ ≠ 0 :=
  mem_support_iff.trans Iff.rfl

theorem hasMarkDegree_iff :
    HasMarkDegree u s v ↔ ∀ γ, ∀ w ∈ (v γ).support, ∀ i, (w (u i) : ℤ) = s i :=
  ⟨fun h γ w hw => congrFun (h ⟨γ, w⟩ (mem_support_iff_repr.1 hw)),
    fun h x hx => funext (h x.1 x.2 (mem_support_iff_repr.2 hx))⟩

theorem HasMarkDegree.sum {ι : Type} {t : Finset ι} {v : ι → m.Chain n}
    (hv : ∀ j ∈ t, HasMarkDegree u s (v j)) : HasMarkDegree u s (∑ j ∈ t, v j) :=
  Finset.sum_induction _ (HasMarkDegree u s) (fun _ _ => HasDegreeIn.add)
    (fun x hx => absurd (by simp) hx) hv

/-- Multiplication by a polynomial of the degrees `e`. -/
theorem HasMarkDegree.smul {P : MvPolynomial m.MarkVar ℚ} (hv : HasMarkDegree u s v)
    (hP : ∀ w ∈ P.support, ∀ i, (w (u i) : ℤ) = e i) : HasMarkDegree u (s + e) (P • v) := by
  classical
  refine hasMarkDegree_iff.2 fun γ w hw i => ?_
  rw [Finsupp.smul_apply, smul_eq_mul] at hw
  obtain ⟨w₁, h₁, w₂, h₂, rfl⟩ := Finset.mem_add.1 (support_mul P (v γ) hw)
  rw [Finsupp.add_apply, Nat.cast_add, hP w₁ h₁ i, hasMarkDegree_iff.1 hv γ w₂ h₂ i, add_comm,
    Pi.add_apply]

/-- An exchange of basis elements keeps the degrees. -/
theorem HasMarkDegree.replaceGen (hv : HasMarkDegree u s v) (r : m.Position)
    (a b : FactorGen n (m.kind r)) : HasMarkDegree u s (m.replaceGen n r a b v) := by
  classical
  refine hasMarkDegree_iff.2 fun γ w hw => ?_
  rw [replaceGen_apply] at hw
  split_ifs at hw with h
  · exact hasMarkDegree_iff.1 hv _ w (Finsupp.support_smul hw)
  · simp at hw

/-- The matrices of a factor keep the degrees in marks that are not at its ends. -/
theorem HasMarkDegree.matrixMap {Φ : KindMatrix n} {δ : ZMod 2 × ZMod 2} (hΦ : IsNatural Φ δ)
    {r : m.Position} (hr : ∀ i, u i ∉ m.ends r) (hv : HasMarkDegree u s v) :
    HasMarkDegree u s (matrixMap Φ m r v) := by
  rw [matrixMap_apply]
  refine .sum fun y _ => .sum fun x _ => ?_
  rw [← add_zero s]
  refine (hv.replaceGen r x y).smul fun w hw i => ?_
  rw [← (m.ends r).attach_map_subtype_val, hΦ.apply_endValues_map] at hw
  obtain ⟨d, rfl, -⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 hw)
  rw [Finsupp.mapDomain_of_notMem_range, Nat.cast_zero, Pi.zero_apply]
  rintro ⟨z, hz⟩
  exact hr i (hz ▸ z.2)

/-- The part of a map passes maps of equal degrees that the map passes. -/
theorem markPart_map {g : m.Chain n →ₗ[ℚ] m.Chain n} {g' : m'.Chain n →ₗ[ℚ] m'.Chain n}
    (hg : ∀ s v, HasMarkDegree u s v → HasMarkDegree u (s + e) (g v))
    (hg' : ∀ s v, HasMarkDegree u' s v → HasMarkDegree u' (s + e) (g' v)) {c : ℤ}
    (h : ∀ v, f (g v) = c • g' (f v)) (v : m.Chain n) :
    markPart u u' f (g v) = c • g' (markPart u u' f v) := by
  have h₁ := mapPart_comp_right (γ := linkBasis m' n) (c := fun x i => (x.2 (u' i) : ℤ)) (t := 0)
    hg f
  have h₂ := mapPart_comp_left (α := linkBasis m n) (a := fun x i => (x.2 (u i) : ℤ)) (t := 0)
    hg' f
  rw [show f ∘ₗ g = c • (g' ∘ₗ f) from LinearMap.ext h, mapPart_smul, add_zero, ← zero_add e,
    h₂] at h₁
  exact (LinearMap.congr_fun h₁ v).symm

/-- The part of the composite with a map that keeps the degrees on the left. -/
theorem markPart_comp_left {g : m'.Chain n →ₗ[ℚ] m'.Chain n}
    (hg : ∀ s v, HasMarkDegree u' s v → HasMarkDegree u' s (g v)) :
    markPart u u' (g ∘ₗ f) = g ∘ₗ markPart u u' f := by
  have hg' : ∀ s v, HasMarkDegree u' s v → HasMarkDegree u' (s + 0) (g v) := fun s v hv =>
    (add_zero s).symm ▸ hg s v hv
  have h := mapPart_comp_left (α := linkBasis m n) (a := fun x i => (x.2 (u i) : ℤ)) (t := 0) hg' f
  rwa [add_zero] at h

/-- The part of the composite with a map that keeps the degrees on the right. -/
theorem markPart_comp_right {g : m.Chain n →ₗ[ℚ] m.Chain n}
    (hg : ∀ s v, HasMarkDegree u s v → HasMarkDegree u s (g v)) :
    markPart u u' (f ∘ₗ g) = markPart u u' f ∘ₗ g := by
  have hg' : ∀ s v, HasMarkDegree u s v → HasMarkDegree u (s + 0) (g v) := fun s v hv =>
    (add_zero s).symm ▸ hg s v hv
  have h := mapPart_comp_right (γ := linkBasis m' n) (c := fun x i => (x.2 (u' i) : ℤ)) (t := 0)
    hg' f
  rwa [add_zero] at h

/-- A monomial in the image of a chain under the part of a map comes from one of the same degrees in
the chain. -/
theorem exists_of_mem_support_markPart {γ' : m'.Index n} {w' : m'.MarkVar →₀ ℕ}
    (h : w' ∈ (markPart u u' f v γ').support) :
    ∃ γ, ∃ w ∈ (v γ).support, (∀ i, w' (u' i) = w (u i)) ∧
      w' ∈ (f (Finsupp.single γ (monomial w 1)) γ').support := by
  obtain ⟨⟨γ, w⟩, h₁, h₂, h₃⟩ := exists_of_repr_mapPart_ne_zero (mem_support_iff_repr.1 h)
  rw [linkBasis_apply] at h₃
  refine ⟨γ, w, mem_support_iff_repr.2 h₁, fun i => ?_, mem_support_iff_repr.2 h₃⟩
  have := congrFun h₂ i
  rw [add_zero] at this
  exact_mod_cast this

/-- The part of a map has the parity and the two degrees of the map. -/
theorem hasTridegree_markPart {ε ε' : ZMod 2} {i j i' j' : ℤ}
    (hf : ∀ v, m.HasTridegree n ε i j v → m'.HasTridegree n ε' i' j' (f v))
    (hv : m.HasTridegree n ε i j v) : m'.HasTridegree n ε' i' j' (markPart u u' f v) := by
  classical
  intro γ' w' hw
  obtain ⟨γ, w, h₁, -, h₂⟩ := exists_of_mem_support_markPart hw
  refine hf _ (fun γ₁ w₁ h₃ => ?_) γ' w' h₂
  rw [Finsupp.single_apply] at h₃
  split_ifs at h₃ with h
  · subst h
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset h₃)
    exact hv _ _ h₁
  · simp at h₃

end parts

/-- The commutator of a map of parity `p` with the differentials of the factorizations. -/
def factorCommutator {m : LinkMarking X} {m' : LinkMarking Y} (p : ZMod 2)
    (f : m.Chain n →ₗ[ℚ] m'.Chain n) : m.Chain n →ₗ[ℚ] m'.Chain n :=
  (m'.factorDifferential n).restrictScalars ℚ ∘ₗ f -
    paritySign p • f ∘ₗ (m.factorDifferential n).restrictScalars ℚ

/-- The commutator of a map of cohomological degree `h` with the differentials of the complexes. -/
def edgeCommutator {m : LinkMarking X} {m' : LinkMarking Y} (h : ℤ)
    (f : m.Chain n →ₗ[ℚ] m'.Chain n) : m.Chain n →ₗ[ℚ] m'.Chain n :=
  (m'.edgeDifferential n).restrictScalars ℚ ∘ₗ f -
    (h.negOnePow : ℤ) • f ∘ₗ (m.edgeDifferential n).restrictScalars ℚ

section matching

variable {L : DiscMatching X Y} {u : I → L.marking.MarkVar} {u' : I → L.marking'.MarkVar}
  {p : ZMod 2} {h q : ℤ} {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}

/-- The part of a map that is linear over the outside is so too. -/
theorem isOutsideLinear_markPart (hu : ∀ i, u' i ∈ L.marks (u i)) (hf : L.IsOutsideLinear n p h f) :
    L.IsOutsideLinear n p h (markPart u u' f) := by
  classical
  constructor
  · intro x x' hx v
    refine (markPart_map (u := u) (u' := u') (e := fun i => (Finsupp.single x 1 (u i) : ℕ))
      (g := Algebra.lsmul ℚ ℚ _ (MvPolynomial.X x : MvPolynomial L.marking.MarkVar ℚ))
      (g' := Algebra.lsmul ℚ ℚ _ (MvPolynomial.X x' : MvPolynomial L.marking'.MarkVar ℚ))
      (fun s v hv => hv.smul fun w hw i => ?_) (fun s v hv => hv.smul fun w hw i => ?_) (c := 1)
      (fun v => (hf.1 x x' hx v).trans (one_smul ℤ _).symm) v).trans (one_smul ℤ _)
    · rw [support_X, Finset.mem_singleton] at hw
      rw [hw]
    · rw [support_X, Finset.mem_singleton] at hw
      rw [hw, Finsupp.single_apply, Finsupp.single_apply]
      refine congrArg _ (if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl)
      · exact L.marks.inj hx (e ▸ hu i)
      · exact Option.mem_unique hx (e ▸ hu i)
  · intro r r' hr e a b v
    exact markPart_map (g := (L.marking.replaceGen n r a b).restrictScalars ℚ) (e := 0)
      (g' := (L.marking'.replaceGen n r' (e ▸ a) (e ▸ b)).restrictScalars ℚ)
      (fun s v hv => (add_zero s).symm ▸ hv.replaceGen r a b)
      (fun s v hv => (add_zero s).symm ▸ hv.replaceGen r' _ _) (hf.2 r r' hr e a b) v

/-- The power of a matched mark in a monomial comes out of a map linear over the outside. -/
theorem map_linkBasis (hu : ∀ i, u' i ∈ L.marks (u i)) (hf : L.IsOutsideLinear n p h f)
    (x : Σ _ : L.marking.Index n, L.marking.MarkVar →₀ ℕ) (i : I) :
    f (linkBasis L.marking n x) = (monomial (Finsupp.single (u' i) (x.2 (u i))) (1 : ℚ)) •
      f (Finsupp.single x.1 (monomial (x.2.erase (u i)) 1)) := by
  have e : linkBasis L.marking n x = rename u (MvPolynomial.X i ^ x.2 (u i) : MvPolynomial I ℚ) •
      Finsupp.single x.1 (monomial (x.2.erase (u i)) 1) := by
    rw [map_pow, rename_X, X_pow_eq_monomial, Finsupp.smul_single, smul_eq_mul, monomial_mul,
      one_mul, Finsupp.single_add_erase]
    exact linkBasis_apply _ _
  rw [e, map_rename_smul (fun i v => hf.1 _ _ (hu i) v), map_pow, rename_X, X_pow_eq_monomial]

/-- A map that is linear over matched marks does not lower the degrees in them. -/
theorem le_of_repr_ne_zero (hu : ∀ i, u' i ∈ L.marks (u i)) (hf : L.IsOutsideLinear n p h f)
    (x : Σ _ : L.marking.Index n, L.marking.MarkVar →₀ ℕ)
    (y : Σ _ : L.marking'.Index n, L.marking'.MarkVar →₀ ℕ)
    (hy : (linkBasis L.marking' n).repr (f (linkBasis L.marking n x)) y ≠ 0) :
    (fun i => (x.2 (u i) : ℤ)) ≤ fun i => (y.2 (u' i) : ℤ) := by
  intro i
  rw [map_linkBasis hu hf x i] at hy
  have hy' : coeff y.2 (monomial (Finsupp.single (u' i) (x.2 (u i))) 1 *
    f (Finsupp.single x.1 (monomial (x.2.erase (u i)) 1)) y.1) ≠ 0 := hy
  rw [coeff_monomial_mul'] at hy'
  split_ifs at hy' with h
  · exact Nat.cast_le.2 (Finsupp.single_le_iff.1 h)
  · exact absurd rfl hy'

theorem areOutside_symm {x : L.marking.MarkVar} {x' : L.marking'.MarkVar}
    (h : AreOutside L x x') : AreOutside L.symm x' x :=
  ⟨L.marks.mem_iff_mem.2 h.1, h.2.2, h.2.1⟩

theorem source_positions_eq_none_iff {r : L.marking.Position} :
    L.source.positions r = none ↔ L.positions r = none := by
  refine ⟨fun h => by_contra fun h' => ?_, fun h => by
    show (L.positions r).bind _ = none
    rw [h]
    rfl⟩
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h'
  exact Option.some_ne_none _ (((PEquiv.mem_trans _ _ _ _).2
    ⟨s, hs, L.positions.mem_iff_mem.2 hs⟩ : r ∈ L.source.positions r).symm.trans h)

/-- Marks outside for the matching with the same outside. -/
theorem areOutside_source_iff {x x₁ : L.marking.MarkVar} :
    AreOutside L.source x x₁ ↔
      x₁ = x ∧ L.marks x ≠ none ∧ ∀ r, L.positions r = none → x ∉ L.marking.ends r := by
  have hs : L.source.positions.symm = L.source.positions := by
    show (L.positions.trans L.positions.symm).symm = L.positions.trans L.positions.symm
    rw [PEquiv.symm_trans_rev, PEquiv.symm_symm]
  constructor
  · rintro ⟨h, h₁, -⟩
    obtain ⟨y, hy, hy'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    exact ⟨L.marks.inj (L.marks.mem_iff_mem.1 hy') hy,
      fun e => Option.some_ne_none _ (hy.symm.trans e),
      fun r hr => h₁ r (source_positions_eq_none_iff.2 hr)⟩
  · rintro ⟨rfl, h, h₁⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨(PEquiv.mem_trans _ _ _ _).2 ⟨y, hy, L.marks.mem_iff_mem.2 hy⟩,
      fun r hr => h₁ r (source_positions_eq_none_iff.1 hr),
      fun r hr => h₁ r (source_positions_eq_none_iff.1 (hs ▸ hr))⟩

variable (hL : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
  List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r'))

include hL

theorem matched_symm (r : L.marking'.Position) (r' : L.marking.Position)
    (hr : r' ∈ L.positions.symm r) : L.marking'.kind r = L.marking.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.marks.symm x) (L.marking'.ends r) (L.marking.ends r') :=
  have h := hL r' r (L.positions.mem_iff_mem.1 hr)
  ⟨h.1.symm, (h.2.imp fun _ _ => L.marks.mem_iff_mem.2).flip⟩

theorem matched_source (r r' : L.marking.Position) (hr : r' ∈ L.source.positions r) :
    L.marking.kind r = L.marking.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.source.marks x) (L.marking.ends r) (L.marking.ends r') := by
  obtain ⟨s, hs, hs'⟩ := (PEquiv.mem_trans _ _ _ _).1 hr
  obtain rfl := L.positions.inj hs (L.positions.mem_iff_mem.1 hs')
  obtain ⟨l, hl, -⟩ := exists_list_pairs (hL _ _ hs).2
  refine ⟨rfl, List.forall₂_same.2 fun x hx => ?_⟩
  rw [hl] at hx
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨z.1.2, z.2, L.marks.mem_iff_mem.2 z.2⟩

variable (hu : ∀ i, AreOutside L (u i) (u' i))

include hu

/-- Taking the part of a map passes its commutator with matrices of the factors. -/
theorem markPart_comp_sub_comp {Φ : KindMatrix n} {δ : ZMod 2 × ZMod 2} (hΦ : IsNatural Φ δ)
    (hf : L.IsOutsideLinear n p h f) :
    markPart u u' ((∑ r', matrixMap Φ L.marking' r') ∘ₗ f -
        paritySign (koszul δ (p, h)) • f ∘ₗ ∑ r, matrixMap Φ L.marking r) =
      (∑ r', matrixMap Φ L.marking' r') ∘ₗ markPart u u' f -
        paritySign (koszul δ (p, h)) • markPart u u' f ∘ₗ ∑ r, matrixMap Φ L.marking r := by
  classical
  rw [hΦ.comp_sub_comp hf hL,
    hΦ.comp_sub_comp (isOutsideLinear_markPart (fun i => (hu i).1) hf) hL, ← markPart_comp_left,
    ← markPart_comp_right]
  · exact (mapPart_sub _ _ _).trans (congrArg _ (mapPart_smul _ _ _))
  · intro s v hv
    rw [LinearMap.sum_apply]
    exact .sum fun r hr => .matrixMap hΦ (fun i => (hu i).2.1 r (Finset.mem_filter.1 hr).2) hv
  · intro s v hv
    rw [LinearMap.sum_apply]
    exact .sum fun r hr => .matrixMap hΦ (fun i => (hu i).2.2 r (Finset.mem_filter.1 hr).2) hv

theorem markPart_factorCommutator (hf : L.IsOutsideLinear n p h f) :
    markPart u u' (factorCommutator p f) = factorCommutator p (markPart u u' f) := by
  have e := markPart_comp_sub_comp hL hu isNatural_factorMatrix hf
  rwa [← factorDifferential_eq_sum_matrixMap, ← factorDifferential_eq_sum_matrixMap,
    show koszul (1, 0) (p, (h : ZMod 2)) = p by simp [koszul]] at e

theorem markPart_edgeCommutator (hf : L.IsOutsideLinear n p h f) :
    markPart u u' (edgeCommutator h f) = edgeCommutator h (markPart u u' f) := by
  have e := markPart_comp_sub_comp hL hu isNatural_edgeMatrix hf
  rwa [← edgeDifferential_eq_sum_matrixMap, ← edgeDifferential_eq_sum_matrixMap,
    show koszul (0, 1) (p, (h : ZMod 2)) = h by simp [koszul], paritySign_intCast] at e

/-- The part of a map that passes the differentials of the factorizations. -/
theorem markPart_map_factorDifferential (hf : L.IsOutsideLinear n p h f)
    (h₀ : ∀ v, L.marking'.factorDifferential n (f v) =
      paritySign p • f (L.marking.factorDifferential n v)) (v : L.marking.Chain n) :
    L.marking'.factorDifferential n (markPart u u' f v) =
      paritySign p • markPart u u' f (L.marking.factorDifferential n v) := by
  have e := markPart_factorCommutator hL hu hf
  rw [show factorCommutator p f = (0 : ℤ) • f from
    LinearMap.ext fun v => (sub_eq_zero.2 (h₀ v)).trans (zero_smul ℤ _).symm] at e
  exact sub_eq_zero.1 ((LinearMap.congr_fun (e.symm.trans (mapPart_smul _ _ _)) v).trans
    (zero_smul ℤ _))

/-- The part of a morphism linear over the outside is one. -/
theorem isChainMapWith_markPart {K : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    (h₁ : L.IsOutsideLinear n p h f) (h₂ : L.IsOutsideLinear n (p + 1) (h + 1) K)
    (hf : L.marking.IsChainMapWith n L.marking' p h q f K) :
    L.marking.IsChainMapWith n L.marking' p h q (markPart u u' f) (markPart u u' K) := by
  obtain ⟨h₃, h₄, h₅, h₆⟩ := hf
  refine ⟨fun ε i j v => hasTridegree_markPart (h₃ ε i j),
    fun ε i j v => hasTridegree_markPart (h₄ ε i j),
    markPart_map_factorDifferential hL hu h₁ h₅, fun v => ?_⟩
  have e := markPart_edgeCommutator hL hu h₁
  rw [show edgeCommutator h f = factorCommutator (p + 1) K from LinearMap.ext fun v =>
    (h₆ v).trans (by simp [factorCommutator, paritySign_add_one]),
    markPart_factorCommutator hL hu h₂] at e
  exact (LinearMap.congr_fun e v).symm.trans (by simp [factorCommutator, paritySign_add_one])

omit hL hu in
/-- The part of a map linear over the outside that keeps the degrees in all marks outside has the
form `1 ⊗ F`. -/
theorem isOutsideIdentity_markPart (hu : ∀ i, u' i ∈ L.marks (u i))
    (hI : ∀ x x', AreOutside L x x' → ∃ i, u i = x ∧ u' i = x') (hf : L.IsOutsideLinear n p h f) :
    IsOutsideIdentity L n p h (markPart u u' f) := by
  refine ⟨isOutsideLinear_markPart hu hf, fun x x' hx v hv γ' h => ?_⟩
  obtain ⟨i, rfl, rfl⟩ := hI x x' hx
  obtain ⟨w', hw', h'⟩ := (mem_vars_iff_mem_support _).1 h
  obtain ⟨γ, w, hw, e, -⟩ := exists_of_mem_support_markPart hw'
  exact hv γ ((mem_vars_iff_mem_support _).2
    ⟨w, hw, Finsupp.mem_support_iff.2 (e i ▸ Finsupp.mem_support_iff.1 h')⟩)

/-- The part of a map that is zero up to homotopies linear over the outside is so up to homotopies
inside the disc. -/
theorem isNullInside_markPart (hI : ∀ x x', AreOutside L x x' → ∃ i, u i = x ∧ u' i = x')
    (hf : L.IsNullHomotopic n 0 f) : IsNullInside L n (markPart u u' f) := by
  obtain ⟨η, K, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hf
  have h1 : paritySign 0 = 1 := rfl
  have h2 : paritySign 1 = -1 := rfl
  refine ⟨markPart u u' η, markPart u u' K, isOutsideIdentity_markPart (fun i => (hu i).1) hI
      (DiscMatching.isOutsideLinear_congr (by decide) h₁),
    fun ε i j v => hasTridegree_markPart (h₂ ε i j), fun v => ?_,
    isOutsideIdentity_markPart (fun i => (hu i).1) hI h₄,
    fun ε i j v => hasTridegree_markPart (h₅ ε i j), fun v => ?_⟩
  · have e := markPart_map_factorDifferential hL hu h₁ h₃ v
    rwa [h1, one_smul] at e
  have e : markPart u u' f = _ := (congrArg (markPart u u')
    (show f = edgeCommutator 1 η + factorCommutator (0 + 1) K from LinearMap.ext fun v =>
      (h₆ v).trans (by simp [edgeCommutator, factorCommutator, h1, h2]))).trans
    (mapPart_add _ _ _)
  refine (LinearMap.congr_fun (e.trans (congrArg₂ (· + ·) (markPart_edgeCommutator hL hu h₁)
    (markPart_factorCommutator hL hu h₄))) v).trans ?_
  simp [edgeCommutator, factorCommutator, h2]

end matching

end FurtherTheorems.TangleCobordism

namespace Supplements

open FurtherTheorems.TangleCobordism

variable {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y} {n : ℕ} {p : ZMod 2}
  {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}

theorem IsNullInside.isNullHomotopic (hf : IsNullInside L n f) : L.IsNullHomotopic n 0 f := by
  obtain ⟨η, K, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hf
  have h1 : paritySign 0 = 1 := rfl
  exact ⟨η, K, DiscMatching.isOutsideLinear_congr (by decide) h₁.1, h₂,
    fun v => (h₃ v).trans (by rw [h1, one_smul]), h₄.1, h₅,
    fun v => (h₆ v).trans (by rw [h1, one_smul])⟩

theorem IsInsideEquivalence.isLocalEquivalence (hf : IsInsideEquivalence L n p f) :
    L.IsLocalEquivalence n p f :=
  have ⟨⟨h₁, K, h₂, h₃⟩, g, ⟨h₄, J, h₅, h₆⟩, h₇, h₈⟩ := hf
  ⟨⟨h₁.1, K, h₂.1, h₃⟩, g, ⟨h₄.1, J, h₅.1, h₆⟩, h₇.isNullHomotopic, h₈.isNullHomotopic⟩

variable (hL : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
    List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r'))

include hL

/-- The part without the marks outside of a morphism linear over the outside is a morphism of the
form `1 ⊗ F`. -/
theorem isInsideMorphism_markPart (hf : L.IsInsideMap n p 0 0 f) {I : Type}
    {u : I → L.marking.MarkVar} {u' : I → L.marking'.MarkVar} (hu : ∀ i, AreOutside L (u i) (u' i))
    (hI : ∀ x x', AreOutside L x x' → ∃ i, u i = x ∧ u' i = x') :
    IsInsideMorphism L n p (markPart u u' f) :=
  have ⟨h₁, K, h₂, h₃⟩ := hf
  ⟨isOutsideIdentity_markPart (fun i => (hu i).1) hI h₁, markPart u u' K,
    isOutsideIdentity_markPart (fun i => (hu i).1) hI h₂, isChainMapWith_markPart hL hu h₁ h₂ h₃⟩

variable (hd : L.HasDistinctBoundary) (hd' : L.symm.HasDistinctBoundary)

include hd hd'

/-- The parts without the marks outside of maps inverse to each other up to homotopies linear over
the outside are so up to homotopies of the form `1 ⊗ F`. -/
theorem isNullInside_comp_markPart {g : L.marking'.Chain n →ₗ[ℚ] L.marking.Chain n} {h : ℤ}
    (hf : L.IsOutsideLinear n p h f) (hg : L.symm.IsOutsideLinear n p h g)
    (hgf : L.source.IsNullHomotopic n 0 (g ∘ₗ f - LinearMap.id)) {I : Type}
    {u : I → L.marking.MarkVar} {u' : I → L.marking'.MarkVar} (hu : ∀ i, AreOutside L (u i) (u' i))
    (hI : ∀ x x', AreOutside L x x' → ∃ i, u i = x ∧ u' i = x') :
    IsNullInside L.source n (markPart u' u g ∘ₗ markPart u u' f - LinearMap.id) := by
  have e₁ : markPart u u (g ∘ₗ f) = markPart u' u g ∘ₗ markPart u u' f :=
    mapPart_comp (le_of_repr_ne_zero (fun i => (hu i).1) hf)
      (le_of_repr_ne_zero (L := L.symm) (fun i => (areOutside_symm (hu i)).1) hg)
  have e₂ : markPart u u (LinearMap.id : L.marking.Chain n →ₗ[ℚ] _) = LinearMap.id :=
    mapPart_eq_self fun s _ hv => (add_zero s).symm ▸ hv
  have e : markPart u u (g ∘ₗ f - LinearMap.id) =
      markPart u' u g ∘ₗ markPart u u' f - LinearMap.id :=
    (mapPart_sub _ _ _).trans (congrArg₂ (· - ·) e₁ e₂)
  refine e ▸ isNullInside_markPart (L := L.source) (u := u) (u' := u)
    (f := g ∘ₗ f - LinearMap.id) (matched_source hL) (fun i => areOutside_source_iff.2
      ⟨rfl, fun h => Option.some_ne_none _ ((hu i).1.symm.trans h), (hu i).2.1⟩)
    (fun x x₁ hx => ?_) hgf
  obtain ⟨rfl, h₁, h₂⟩ := areOutside_source_iff.1 hx
  obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 h₁
  have h₃ := DiscMatching.exists_end_inside_iff hL hd hd' hx'
  obtain ⟨i, hi, -⟩ := hI x₁ x' ⟨hx', h₂, fun r' hr' hr₁ =>
    have ⟨r, hr, hr₂⟩ := h₃.2 ⟨r', hr', hr₁⟩
    h₂ r hr hr₂⟩
  exact ⟨i, hi, hi⟩

/-- The part without the marks outside of an isomorphism linear over the outside is an isomorphism
of the form `1 ⊗ F`, with an inverse and homotopies of this form. -/
theorem isInsideEquivalence_markPart (hf : L.IsLocalEquivalence n p f) {I : Type}
    {u : I → L.marking.MarkVar} {u' : I → L.marking'.MarkVar} (hu : ∀ i, AreOutside L (u i) (u' i))
    (hI : ∀ x x', AreOutside L x x' → ∃ i, u i = x ∧ u' i = x') :
    IsInsideEquivalence L n p (markPart u u' f) := by
  obtain ⟨h₁, g, h₂, h₃, h₄⟩ := hf
  have hu' : ∀ i, AreOutside L.symm (u' i) (u i) := fun i => areOutside_symm (hu i)
  have hI' : ∀ x x', AreOutside L.symm x x' → ∃ i, u' i = x ∧ u i = x' := fun x x' h =>
    have ⟨i, hi, hi'⟩ := hI x' x ⟨L.marks.mem_iff_mem.1 h.1, h.2.2, h.2.1⟩
    ⟨i, hi', hi⟩
  exact ⟨isInsideMorphism_markPart hL h₁ hu hI, markPart u' u g,
    isInsideMorphism_markPart (L := L.symm) (matched_symm hL) h₂ hu' hI',
    isNullInside_comp_markPart hL hd hd' h₁.1 h₂.1 h₃ hu hI,
    isNullInside_comp_markPart (L := L.symm) (matched_symm hL) hd' hd h₂.1 h₁.1 h₄ hu' hI'⟩

/-- If some isomorphism in the homotopy category is linear over the outside, there is one of the
form `1 ⊗ F`, with an inverse and homotopies of this form. -/
theorem exists_isInsideEquivalence (hf : L.IsLocalEquivalence n p f) :
    ∃ f₀, IsInsideEquivalence L n p f₀ :=
  ⟨_, isInsideEquivalence_markPart hL hd hd' hf
    (I := {z : L.marking.MarkVar × L.marking'.MarkVar // AreOutside L z.1 z.2})
    (u := fun i => i.1.1) (u' := fun i => i.1.2) (fun i => i.2)
    fun x x' h => ⟨⟨(x, x'), h⟩, rfl, rfl⟩⟩

end Supplements

/-- If some isomorphism is linear over the outside with an inverse and homotopies, there is an
assigned map: a morphism of the form `1 ⊗ F` that is an isomorphism in the homotopy category. -/
theorem KhovanovRozansky.DiscMatching.IsLocallyAssignedMap.exists_isAssignedMap
    {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y} {n : ℕ} (hL : L.MatchesOutside)
    {k : Knot.MoveKind} {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    (hg : L.IsLocallyAssignedMap n k g) : ∃ f, L.IsAssignedMap n k f := by
  obtain ⟨-, -, hE, hd, hd'⟩ := hL
  have h : ∀ {p : ZMod 2}, L.IsLocalEquivalence n p g → ∃ f, L.IsLocalMorphism n p 0 0 f ∧
      L.marking.IsHomotopyEquivalence n L.marking' p f := fun hg =>
    have ⟨f, hf⟩ := Supplements.exists_isInsideEquivalence hE hd hd' hg
    ⟨f, ⟨hE, hd, hd', hf.isLocalEquivalence.1, fun x x' hx h h' => hf.1.1.2 x x' ⟨hx, h, h'⟩⟩,
      hf.isLocalEquivalence.isHomotopyEquivalence⟩
  cases k
  case isotopy | reidemeister => exact h hg
  all_goals exact ⟨g, hg⟩
