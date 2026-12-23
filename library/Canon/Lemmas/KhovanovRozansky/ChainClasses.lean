import Canon.KhovanovRozansky.CobordismMap
import Canon.Lemmas.KhovanovRozansky.FactorCoordinates
import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# Classes of link homology represented by chains

A chain of the minimally marked diagram, written in the basis of tensor factors, has rational
coordinates in each cohomological degree.  These turn the two differentials of chains into the
differentials of the complex from which link homology is computed, so that in each parity the
classes are those of the chains that are cycles for both, up to the sums of an image of each.

## Main definitions

* `KhovanovRozansky.LinkMarking.IsCycle`: a cycle for both differentials, in given degrees.

## Main results

* `KhovanovRozansky.exists_represents`: a cycle represents a class.
* `KhovanovRozansky.Represents.eq`: it represents one class.
* `KhovanovRozansky.exists_isCycle_represents`: every class of a parity is represented.
* `KhovanovRozansky.represents_zero_of_eq`: a sum of boundaries represents zero.
-/

open CategoryTheory MatrixFactorization

namespace MatrixFactorization

variable {ι : Type} {M N : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] [AddCommGroup N]
  [Module (MvPolynomial ι ℚ) N] {G H : Type}

/-- Reduction modulo the variables commutes with taking coordinates modulo the variables. -/
theorem reduce_mapRange_repr (b : Module.Basis G (MvPolynomial ι ℚ) M)
    (c : Module.Basis H (MvPolynomial ι ℚ) N) (f : M →ₗ[MvPolynomial ι ℚ] N) (x : M) :
    reduce b c f ((b.repr x).mapRange MvPolynomial.constantCoeff (map_zero _)) =
      (c.repr (f x)).mapRange MvPolynomial.constantCoeff (map_zero _) := by
  obtain ⟨y, rfl⟩ := b.repr.symm.surjective x
  rw [b.repr.apply_symm_apply]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [Finsupp.mapRange_add (map_add _), map_add, map_add, map_add, map_add, hu, hv,
      Finsupp.mapRange_add (map_add _)]
  | single g p =>
    rw [Finsupp.mapRange_single, b.repr_symm_single, map_smul, map_smul, reduce,
      Finsupp.linearCombination_single]
    ext h
    simp

end MatrixFactorization

namespace KhovanovRozansky

namespace LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

/-- A chain that is a cycle of the factorizations, with an image under the differential of the
complex that is a boundary of factorizations, in parity `ε` and degrees `i` and `j`. -/
def IsCycle (ε : ZMod 2) (i j : ℤ) (v : m.Chain n) : Prop :=
  m.HasTridegree n ε i j v ∧ m.factorDifferential n v = 0 ∧
    m.edgeDifferential n v ∈ LinearMap.range (m.factorDifferential n)

theorem repr_element (i : ℤ) (v : m.Chain n) (g : ((m.tensorProduct n).2.X i).Gen) :
    ((m.tensorProduct n).2.X i).basis.repr (m.element n i v) g =
      v ((m.indexEquiv n).symm ⟨i, g⟩) := by
  rw [element, Module.Basis.repr_symm_apply, Module.Basis.repr_linearCombination]
  rfl

theorem element_add (i : ℤ) (v w : m.Chain n) :
    m.element n i (v + w) = m.element n i v + m.element n i w :=
  ((m.tensorProduct n).2.X i).basis.repr.injective (Finsupp.ext fun g => by
    simp [repr_element])

theorem element_smul (i : ℤ) (a : MvPolynomial m.MarkVar ℚ) (v : m.Chain n) :
    m.element n i (a • v) = a • m.element n i v :=
  ((m.tensorProduct n).2.X i).basis.repr.injective (Finsupp.ext fun g => by
    simp [repr_element])

theorem element_zero (i : ℤ) : m.element n i 0 = 0 :=
  ((m.tensorProduct n).2.X i).basis.repr.injective (Finsupp.ext fun g => by
    simp [repr_element])

/-- The element of a chain put into one degree has its coefficients. -/
theorem element_mapDomain (i : ℤ)
    (l : ((m.tensorProduct n).2.X i).Gen →₀ MvPolynomial m.MarkVar ℚ) :
    m.element n i (Finsupp.mapDomain (fun g => (m.indexEquiv n).symm ⟨i, g⟩) l) =
      ((m.tensorProduct n).2.X i).basis.repr.symm l := by
  refine ((m.tensorProduct n).2.X i).basis.repr.injective (Finsupp.ext fun g => ?_)
  rw [repr_element, LinearEquiv.apply_symm_apply]
  exact Finsupp.mapDomain_apply (f := fun g => (m.indexEquiv n).symm ⟨i, g⟩)
    (fun a b e => eq_of_heq (Sigma.mk.inj ((m.indexEquiv n).symm.injective e)).2) l g

/-- The element of a chain put into another degree is zero. -/
theorem element_mapDomain_of_ne {i k : ℤ} (h : k ≠ i)
    (l : ((m.tensorProduct n).2.X k).Gen →₀ MvPolynomial m.MarkVar ℚ) :
    m.element n i (Finsupp.mapDomain (fun g => (m.indexEquiv n).symm ⟨k, g⟩) l) = 0 := by
  refine ((m.tensorProduct n).2.X i).basis.repr.injective (Finsupp.ext fun g => ?_)
  rw [repr_element, map_zero, Finsupp.mapDomain_of_notMem_range _ _ fun ⟨g', e⟩ =>
    h (congrArg Sigma.fst ((m.indexEquiv n).symm.injective e))]
  rfl

theorem element_single (i : ℤ) (g : ((m.tensorProduct n).2.X i).Gen) :
    m.element n i (Finsupp.single ((m.indexEquiv n).symm ⟨i, g⟩) 1) =
      ((m.tensorProduct n).2.X i).basis g := by
  rw [← Finsupp.mapDomain_single (f := fun g => (m.indexEquiv n).symm ⟨i, g⟩), element_mapDomain,
    Module.Basis.repr_symm_single, one_smul]

theorem element_single_of_ne {i k : ℤ} (h : k ≠ i) (g : ((m.tensorProduct n).2.X k).Gen) :
    m.element n i (Finsupp.single ((m.indexEquiv n).symm ⟨k, g⟩) 1) = 0 := by
  rw [← Finsupp.mapDomain_single (f := fun g => (m.indexEquiv n).symm ⟨k, g⟩),
    element_mapDomain_of_ne m n h]

/-- The differential of the factorizations of a basis element, in its degree. -/
theorem factorDifferential_symm_single (x : Σ i, ((m.tensorProduct n).2.X i).Gen) :
    m.factorDifferential n (Finsupp.single ((m.indexEquiv n).symm x) 1) =
      Finsupp.mapDomain (fun g => (m.indexEquiv n).symm ⟨x.1, g⟩)
        (((m.tensorProduct n).2.X x.1).basis.repr
          (((m.tensorProduct n).2.X x.1).d (((m.tensorProduct n).2.X x.1).basis x.2))) := by
  rw [factorDifferential, Finsupp.linearCombination_single, one_smul]
  generalize hy : m.indexEquiv n ((m.indexEquiv n).symm x) = y
  obtain rfl : x = y := ((m.indexEquiv n).apply_symm_apply x).symm.trans hy
  rfl

/-- The differential of the complex of a basis element, in the degree after it. -/
theorem edgeDifferential_symm_single (x : Σ i, ((m.tensorProduct n).2.X i).Gen) :
    m.edgeDifferential n (Finsupp.single ((m.indexEquiv n).symm x) 1) =
      Finsupp.mapDomain (fun g => (m.indexEquiv n).symm ⟨x.1 + 1, g⟩)
        (((m.tensorProduct n).2.X (x.1 + 1)).basis.repr
          (((m.tensorProduct n).2.d x.1 (x.1 + 1)).1
            (((m.tensorProduct n).2.X x.1).basis x.2))) := by
  rw [edgeDifferential, Finsupp.linearCombination_single, one_smul]
  generalize hy : m.indexEquiv n ((m.indexEquiv n).symm x) = y
  obtain rfl : x = y := ((m.indexEquiv n).apply_symm_apply x).symm.trans hy
  rfl

/-- In each degree the differential of the factorizations of chains is that of the term. -/
theorem element_factorDifferential (i : ℤ) (v : m.Chain n) :
    m.element n i (m.factorDifferential n v) =
      ((m.tensorProduct n).2.X i).d (m.element n i v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [element_zero]
  | add u v hu hv => simp only [map_add, element_add, hu, hv]
  | single γ a =>
    obtain ⟨⟨k, g⟩, rfl⟩ := (m.indexEquiv n).symm.surjective γ
    rw [← Finsupp.smul_single_one, map_smul, element_smul, element_smul, map_smul,
      factorDifferential_symm_single]
    congr 1
    by_cases hk : k = i
    · subst hk
      rw [element_mapDomain, element_single]
      exact ((m.tensorProduct n).2.X k).basis.repr.symm_apply_apply _
    · rw [element_single_of_ne m n hk, map_zero]
      exact element_mapDomain_of_ne m n (i := i) hk _

/-- In each degree the differential of the complex of chains is that from the term before. -/
theorem element_edgeDifferential (i : ℤ) (v : m.Chain n) :
    m.element n (i + 1) (m.edgeDifferential n v) =
      ((m.tensorProduct n).2.d i (i + 1)).1 (m.element n i v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [element_zero]
  | add u v hu hv => simp only [map_add, element_add, hu, hv]
  | single γ a =>
    obtain ⟨⟨k, g⟩, rfl⟩ := (m.indexEquiv n).symm.surjective γ
    rw [← Finsupp.smul_single_one, map_smul, element_smul, element_smul, map_smul,
      edgeDifferential_symm_single]
    congr 1
    by_cases hk : k = i
    · subst hk
      rw [element_mapDomain, element_single]
      exact ((m.tensorProduct n).2.X (k + 1)).basis.repr.symm_apply_apply _
    · rw [element_single_of_ne m n hk, map_zero]
      exact element_mapDomain_of_ne m n (i := i + 1) (fun e => hk (add_right_cancel e)) _

/-- The chain lies in the degree `i`. -/
def IsInDegree (i : ℤ) (v : m.Chain n) : Prop :=
  ∀ γ, v γ ≠ 0 → (m.indexEquiv n γ).1 = i

theorem HasTridegree.isInDegree {ε : ZMod 2} {i j : ℤ} {v : m.Chain n}
    (h : m.HasTridegree n ε i j v) : m.IsInDegree n i v := fun γ hγ => by
  obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.2 hγ
  exact (h γ a ha).2.1

/-- A chain in a degree has no element in another. -/
theorem IsInDegree.element_eq_zero {i k : ℤ} {v : m.Chain n} (h : m.IsInDegree n i v)
    (hk : k ≠ i) : m.element n k v = 0 := by
  refine ((m.tensorProduct n).2.X k).basis.repr.injective (Finsupp.ext fun g => ?_)
  rw [repr_element, map_zero]
  by_contra hv
  exact hk ((congrArg Sigma.fst ((m.indexEquiv n).apply_symm_apply ⟨k, g⟩)).symm.trans (h _ hv))

/-- The differential of the factorizations keeps the degree. -/
theorem IsInDegree.factorDifferential {i : ℤ} {v : m.Chain n} (h : m.IsInDegree n i v) :
    m.IsInDegree n i (m.factorDifferential n v) := by
  intro γ hγ
  obtain ⟨⟨k, g⟩, rfl⟩ := (m.indexEquiv n).symm.surjective γ
  by_contra hne
  rw [Equiv.apply_symm_apply] at hne
  refine hγ ?_
  rw [← repr_element, element_factorDifferential, h.element_eq_zero m n hne, map_zero, map_zero]
  rfl

/-- The differential of the complex raises the degree by one. -/
theorem IsInDegree.edgeDifferential {i : ℤ} {v : m.Chain n} (h : m.IsInDegree n i v) :
    m.IsInDegree n (i + 1) (m.edgeDifferential n v) := by
  intro γ hγ
  obtain ⟨⟨k, g⟩, rfl⟩ := (m.indexEquiv n).symm.surjective γ
  by_contra hne
  rw [Equiv.apply_symm_apply] at hne
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by ring⟩
  refine hγ ?_
  rw [← repr_element, element_edgeDifferential,
    h.element_eq_zero m n (fun e => hne (congrArg (· + 1) e)), map_zero, map_zero]
  rfl

/-- A chain in a degree is determined by its element there. -/
theorem IsInDegree.eq_of_element_eq {i : ℤ} {v w : m.Chain n} (hv : m.IsInDegree n i v)
    (hw : m.IsInDegree n i w) (h : m.element n i v = m.element n i w) : v = w := by
  refine Finsupp.ext fun γ => ?_
  obtain ⟨⟨k, g⟩, rfl⟩ := (m.indexEquiv n).symm.surjective γ
  rw [← repr_element, ← repr_element]
  by_cases hk : k = i
  · subst hk
    rw [h]
  · rw [hv.element_eq_zero m n hk, hw.element_eq_zero m n hk]

/-- Every element of a term is that of a chain in its degree. -/
theorem exists_element_eq (i : ℤ) (x : ((m.tensorProduct n).2.X i).carrier) :
    ∃ v, m.IsInDegree n i v ∧ m.element n i v = x := by
  refine ⟨Finsupp.mapDomain (fun g => (m.indexEquiv n).symm ⟨i, g⟩)
    (((m.tensorProduct n).2.X i).basis.repr x), fun γ hγ => ?_,
    (element_mapDomain m n i _).trans (LinearEquiv.symm_apply_apply _ _)⟩
  by_contra hne
  refine hγ (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨g, e⟩ => hne ?_)
  rw [← e, Equiv.apply_symm_apply]

end LinkMarking

section Coordinates

variable (n : ℕ) (X : Σ P : Diagram.PD, P.Orientation)

/-- The term in degree `i` of the complex of a minimally marked link diagram. -/
noncomputable abbrev linkTerm (i : ℤ) :=
  ((complex n (TangleB.PD.ofLinkCode X.1) (linkOrientation X.1 X.2) (minimalMarking X)
    (fun _ => false) (fun p => p.elim (fun i => i.elim0) fun i => i.elim0)).X i).as

/-- The differential between two terms before passing to homotopy classes. -/
noncomputable abbrev linkTermMap (i : ℤ) :=
  (complex.strict n (TangleB.PD.ofLinkCode X.1) (linkOrientation X.1 X.2) (minimalMarking X)
    (fun _ => false) (fun p => p.elim (fun i => i.elim0) fun i => i.elim0)).d i (i + 1)

theorem linkCoordinates_add (i : ℤ) (v w : (minimalMarking X).Chain n) :
    linkCoordinates n X i (v + w) = linkCoordinates n X i v + linkCoordinates n X i w := by
  unfold linkCoordinates
  rw [LinkMarking.element_add]
  exact (congrArg (Finsupp.mapRange MvPolynomial.constantCoeff (map_zero _))
    ((linkTerm n X i).basis.repr.map_add _ _)).trans (Finsupp.mapRange_add (map_add _) _ _)

theorem linkCoordinates_factorDifferential (i : ℤ) (v : (minimalMarking X).Chain n) :
    linkCoordinates n X i ((minimalMarking X).factorDifferential n v) =
      (linkTerm n X i).dBar (linkCoordinates n X i v) := by
  unfold linkCoordinates GradedFactorization.dBar
  refine Eq.trans ?_ (reduce_mapRange_repr _ _ _ _).symm
  rw [LinkMarking.element_factorDifferential]
  rfl

theorem linkCoordinates_edgeDifferential (i : ℤ) (v : (minimalMarking X).Chain n) :
    linkCoordinates n X (i + 1) ((minimalMarking X).edgeDifferential n v) =
      reduce (linkTerm n X i).basis (linkTerm n X (i + 1)).basis (linkTermMap n X i).1
        (linkCoordinates n X i v) := by
  unfold linkCoordinates
  refine Eq.trans ?_ (reduce_mapRange_repr _ _ _ _).symm
  rw [LinkMarking.element_edgeDifferential]
  rfl

/-- The variables of the term are none. -/
theorem constantCoeff_bijective :
    Function.Bijective (MvPolynomial.constantCoeff : MvPolynomial (Fin 0 ⊕ Fin 0) ℚ →+* ℚ) := by
  refine ⟨fun p q h => ?_, fun r => ⟨MvPolynomial.C r, MvPolynomial.constantCoeff_C _ r⟩⟩
  rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eq_C_of_isEmpty q] at h ⊢
  simpa using h

theorem linkCoordinates_bijOn (i : ℤ) :
    Set.BijOn (linkCoordinates n X i) {v | (minimalMarking X).IsInDegree n i v} Set.univ := by
  refine ⟨fun _ _ => trivial, fun v hv w hw h => LinkMarking.IsInDegree.eq_of_element_eq _ _ hv hw
    ((linkTerm n X i).basis.repr.injective
      (Finsupp.mapRange_injective _ (map_zero _) constantCoeff_bijective.1 h)), fun y _ => ?_⟩
  obtain ⟨x, hx⟩ := Finsupp.mapRange_surjective MvPolynomial.constantCoeff (map_zero _)
    constantCoeff_bijective.2 y
  obtain ⟨v, hv, he⟩ := (minimalMarking X).exists_element_eq n i
    ((linkTerm n X i).basis.repr.symm x)
  refine ⟨v, hv, ?_⟩
  unfold linkCoordinates
  rw [he]
  exact (congrArg (Finsupp.mapRange MvPolynomial.constantCoeff (map_zero _))
    ((linkTerm n X i).basis.repr.apply_symm_apply x)).trans hx

theorem linkCoordinates_apply (i : ℤ) (v : (minimalMarking X).Chain n)
    (x : (linkTerm n X i).Gen) :
    linkCoordinates n X i v x =
      MvPolynomial.coeff (x.2.mapDomain Subtype.val)
        (v (((minimalMarking X).indexEquiv n).symm ⟨i, x.1⟩)) := by
  unfold linkCoordinates
  rw [Finsupp.mapRange_apply, MvPolynomial.constantCoeff_eq]
  refine (congrArg (MvPolynomial.coeff 0) (restrictBasis_repr _ _ _ x.1 x.2)).trans
    ((coeff_splitVariables _ _ _ _ _).trans ?_)
  rw [Finsupp.mapDomain_zero, add_zero]
  exact congrArg (MvPolynomial.coeff _) (LinkMarking.repr_element _ n i v x.1)

theorem linkCoordinates_smul (i : ℤ) (r : ℚ) (v : (minimalMarking X).Chain n) :
    linkCoordinates n X i (r • v) = r • linkCoordinates n X i v :=
  Finsupp.ext fun x => by
    rw [Finsupp.smul_apply, linkCoordinates_apply, linkCoordinates_apply, Finsupp.smul_apply,
      MvPolynomial.coeff_smul]

theorem linkCoordinates_zero (i : ℤ) : linkCoordinates n X i 0 = 0 :=
  Finsupp.ext fun x => by
    rw [linkCoordinates_apply]
    simp

variable {n X}

/-- The coordinates of a chain of a tridegree lie in its parity and degree. -/
theorem linkCoordinates_mem_homogeneousPart {ε : ZMod 2} {i j : ℤ}
    {v : (minimalMarking X).Chain n} (h : (minimalMarking X).HasTridegree n ε i j v) :
    linkCoordinates n X i v ∈ (linkTerm n X i).homogeneousPart ε j := by
  refine (Finsupp.mem_supported ℚ _).2 fun x hx => ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff, linkCoordinates_apply] at hx
  obtain ⟨h₁, -, h₃⟩ := h _ _ (MvPolynomial.mem_support_iff.2 hx)
  rw [Equiv.apply_symm_apply] at h₁ h₃
  refine ⟨h₁, ?_⟩
  rwa [Finsupp.degree_mapDomain] at h₃

/-- A chain in a degree whose coordinates lie in a parity and degree has that tridegree. -/
theorem hasTridegree_of_linkCoordinates {ε : ZMod 2} {i j : ℤ}
    {v : (minimalMarking X).Chain n} (hv : (minimalMarking X).IsInDegree n i v)
    (h : linkCoordinates n X i v ∈ (linkTerm n X i).homogeneousPart ε j) :
    (minimalMarking X).HasTridegree n ε i j v := by
  intro γ a ha
  obtain ⟨⟨k, g⟩, rfl⟩ := ((minimalMarking X).indexEquiv n).symm.surjective γ
  rw [MvPolynomial.mem_support_iff] at ha
  obtain rfl : k = i := by
    have := hv _ fun e => ha (by rw [e, MvPolynomial.coeff_zero])
    rwa [Equiv.apply_symm_apply] at this
  have hval : ((a.comapDomain Subtype.val Subtype.val_injective.injOn :
      {x // x ∉ Set.range ((minimalMarking X).boundaryMark (linkOrientation X.1 X.2))} →₀
        ℕ).mapDomain
        Subtype.val) = a :=
    Finsupp.mapDomain_comapDomain _ Subtype.val_injective a fun y _ =>
      ⟨⟨y, fun h => h.elim fun q _ => isEmptyElim q⟩, rfl⟩
  have hne : linkCoordinates n X k v
      ((g, a.comapDomain Subtype.val Subtype.val_injective.injOn) : (linkTerm n X k).Gen) ≠ 0 := by
    refine fun e => ha ((Eq.trans ?_ (linkCoordinates_apply n X k v _).symm).trans e)
    exact congrArg (fun b => MvPolynomial.coeff b _) hval.symm
  have := (Finsupp.mem_supported ℚ _).1 h (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hne))
  rw [Equiv.apply_symm_apply]
  refine ⟨this.1, rfl, ?_⟩
  rw [← hval, Finsupp.degree_mapDomain]
  exact this.2

/-- The differential of the complex of cohomology spaces on a class. -/
theorem linkComplex_d_cohomologyClass (ε : ZMod 2) (i j : ℤ)
    (x : ↥(LinearMap.ker (linkTerm n X i).dBar ⊓ (linkTerm n X i).homogeneousPart ε j)) :
    ((linkComplex n X.1 X.2 ε j).d i (i + 1)).hom ((linkTerm n X i).cohomologyClass ε j x) =
      (linkTerm n X (i + 1)).cohomologyClass ε j
        ⟨reduce (linkTerm n X i).basis (linkTerm n X (i + 1)).basis (linkTermMap n X i).1 x,
          GradedFactorization.reduce_mem_cocycles (linkTermMap n X i) ε j x.1 x.2⟩ :=
  rfl

/-- A cycle represents a class. -/
theorem exists_represents {ε : ZMod 2} {i j : ℤ} {v : (minimalMarking X).Chain n}
    (h : (minimalMarking X).IsCycle n ε i j v) : ∃ z, Represents n X ε i j v z := by
  obtain ⟨htri, hd, u, hu⟩ := h
  have hx : linkCoordinates n X i v ∈
      LinearMap.ker (linkTerm n X i).dBar ⊓ (linkTerm n X i).homogeneousPart ε j :=
    ⟨LinearMap.mem_ker.2 (by rw [← linkCoordinates_factorDifferential, hd, linkCoordinates_zero]),
      linkCoordinates_mem_homogeneousPart htri⟩
  have h0 : ((linkComplex n X.1 X.2 ε j).d i (i + 1)).hom
      ((linkTerm n X i).cohomologyClass ε j ⟨_, hx⟩) = 0 := by
    refine (linkComplex_d_cohomologyClass ε i j ⟨_, hx⟩).trans
      ((GradedFactorization.cohomologyClass_eq_zero_iff _ _ _ _).2
        ⟨linkCoordinates n X (i + 1) u, ?_⟩)
    rw [← linkCoordinates_factorDifferential, hu]
    exact linkCoordinates_edgeDifferential n X i v
  let g : ModuleCat.of ℚ ℚ ⟶ (linkComplex n X.1 X.2 ε j).X i :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ ((linkTerm n X i).cohomologyClass ε j ⟨_, hx⟩))
  have hg : g ≫ (linkComplex n X.1 X.2 ε j).d i (i + 1) = 0 :=
    ModuleCat.hom_ext (LinearMap.ext_ring
      ((congrArg ((linkComplex n X.1 X.2 ε j).d i (i + 1)).hom (one_smul ℚ _)).trans h0))
  refine ⟨_, hx, ((linkComplex n X.1 X.2 ε j).liftCycles g (i + 1) (by simp) hg).hom 1, ?_, rfl⟩
  exact (congrArg (fun f => f.hom (1 : ℚ))
    ((linkComplex n X.1 X.2 ε j).liftCycles_i g (i + 1) (by simp) hg)).trans
      (one_smul ℚ _)

/-- A chain represents one class only. -/
theorem Represents.eq {ε : ZMod 2} {i j : ℤ} {v : (minimalMarking X).Chain n}
    {z z' : linkHomology n X.1 X.2 i j} (h : Represents n X ε i j v z)
    (h' : Represents n X ε i j v z') : z = z' := by
  obtain ⟨hx, c, hc, rfl⟩ := h
  obtain ⟨hx', c', hc', rfl⟩ := h'
  rw [(ModuleCat.mono_iff_injective ((linkComplex n X.1 X.2 ε j).iCycles i)).1 inferInstance
    (hc.trans hc'.symm)]

/-- Sums represent sums. -/
theorem Represents.add {ε : ZMod 2} {i j : ℤ} {v v' : (minimalMarking X).Chain n}
    {z z' : linkHomology n X.1 X.2 i j} (h : Represents n X ε i j v z)
    (h' : Represents n X ε i j v' z') : Represents n X ε i j (v + v') (z + z') := by
  obtain ⟨hx, c, hc, rfl⟩ := h
  obtain ⟨hx', c', hc', rfl⟩ := h'
  refine ⟨linkCoordinates_add n X i v v' ▸ add_mem hx hx', c + c', ?_, by rw [map_add, map_add]⟩
  rw [map_add, hc, hc']
  exact (map_add _ _ _).symm.trans (congrArg _ (Subtype.ext (linkCoordinates_add n X i v v').symm))

/-- Multiples represent multiples. -/
theorem Represents.smul {ε : ZMod 2} {i j : ℤ} {v : (minimalMarking X).Chain n}
    {z : linkHomology n X.1 X.2 i j} (h : Represents n X ε i j v z) (r : ℚ) :
    Represents n X ε i j (r • v) (r • z) := by
  obtain ⟨hx, c, hc, rfl⟩ := h
  refine ⟨linkCoordinates_smul n X i r v ▸ Submodule.smul_mem _ r hx, r • c, ?_,
    by rw [map_smul, map_smul]⟩
  rw [map_smul, hc]
  exact (map_smul _ r _).symm.trans
    (congrArg _ (Subtype.ext (linkCoordinates_smul n X i r v).symm))

/-- Every class of a parity is represented by a cycle. -/
theorem exists_isCycle_represents {ε : ZMod 2} {i j : ℤ}
    (y : (linkComplex n X.1 X.2 ε j).homology i) :
    ∃ v, (minimalMarking X).IsCycle n ε i j v ∧
      Represents n X ε i j v (parityInclusion n X i j ε y) := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((linkComplex n X.1 X.2 ε j).homologyπ i)).1 inferInstance y
  obtain ⟨x, hx⟩ := (linkTerm n X i).cohomologyClass_surjective ε j
    (((linkComplex n X.1 X.2 ε j).iCycles i).hom c)
  obtain ⟨v, hv, hvx⟩ := (linkCoordinates_bijOn n X i).2.2 (Set.mem_univ (x : _ →₀ ℚ))
  have hd : (minimalMarking X).factorDifferential n v = 0 := by
    refine (linkCoordinates_bijOn n X i).2.1 (hv.factorDifferential _ _)
      (fun γ hγ => absurd rfl hγ) ?_
    rw [linkCoordinates_factorDifferential, hvx, linkCoordinates_zero]
    exact x.2.1
  have h0 := congrArg (fun f => f.hom c) ((linkComplex n X.1 X.2 ε j).iCycles_d i (i + 1))
  have h1 : (linkTerm n X (i + 1)).cohomologyClass ε j
      ⟨_, GradedFactorization.reduce_mem_cocycles (linkTermMap n X i) ε j x.1 x.2⟩ = 0 := by
    refine (linkComplex_d_cohomologyClass ε i j x).symm.trans ?_
    rw [hx]
    exact h0
  obtain ⟨y', hy'⟩ := (GradedFactorization.cohomologyClass_eq_zero_iff _ _ _ _).1 h1
  obtain ⟨u, hu, huy⟩ := (linkCoordinates_bijOn n X (i + 1)).2.2 (Set.mem_univ y')
  refine ⟨v, ⟨hasTridegree_of_linkCoordinates hv (hvx.symm ▸ x.2.2), hd, u,
    (linkCoordinates_bijOn n X (i + 1)).2.1 (hu.factorDifferential _ _) (hv.edgeDifferential _ _)
      ?_⟩, hvx.symm ▸ x.2, c, ?_, rfl⟩
  · rw [linkCoordinates_factorDifferential, huy, linkCoordinates_edgeDifferential, hvx]
    exact hy'
  · rw [← hx]
    exact congrArg _ (Subtype.ext hvx.symm)

/-- A sum of a boundary and of the image of a cycle of the factorizations represents zero. -/
theorem represents_zero_of_eq {ε : ZMod 2} {i j : ℤ} {v x z : (minimalMarking X).Chain n}
    (hv : (minimalMarking X).HasTridegree n ε i j v)
    (hd : (minimalMarking X).factorDifferential n v = 0)
    (hz : (minimalMarking X).HasTridegree n ε (i - 1) j z)
    (hzd : (minimalMarking X).factorDifferential n z = 0)
    (h : v = (minimalMarking X).factorDifferential n x + (minimalMarking X).edgeDifferential n z) :
    Represents n X ε i j v 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by ring⟩
  rw [add_sub_cancel_right] at hz
  have hxv : linkCoordinates n X (k + 1) v ∈
      LinearMap.ker (linkTerm n X (k + 1)).dBar ⊓ (linkTerm n X (k + 1)).homogeneousPart ε j :=
    ⟨LinearMap.mem_ker.2 (by rw [← linkCoordinates_factorDifferential, hd, linkCoordinates_zero]),
      linkCoordinates_mem_homogeneousPart hv⟩
  have hxz : linkCoordinates n X k z ∈
      LinearMap.ker (linkTerm n X k).dBar ⊓ (linkTerm n X k).homogeneousPart ε j :=
    ⟨LinearMap.mem_ker.2 (by rw [← linkCoordinates_factorDifferential, hzd, linkCoordinates_zero]),
      linkCoordinates_mem_homogeneousPart hz⟩
  refine ⟨hxv, ((linkComplex n X.1 X.2 ε j).toCycles k (k + 1)).hom
    ((linkTerm n X k).cohomologyClass ε j ⟨_, hxz⟩), ?_, ?_⟩
  · refine (congrArg (fun f => f.hom ((linkTerm n X k).cohomologyClass ε j ⟨_, hxz⟩))
      ((linkComplex n X.1 X.2 ε j).toCycles_i k (k + 1))).trans ?_
    refine (linkComplex_d_cohomologyClass ε k j ⟨_, hxz⟩).trans ?_
    refine (Submodule.Quotient.eq _).2 ⟨linkCoordinates n X (k + 1) (-x), ?_⟩
    rw [← linkCoordinates_factorDifferential, map_neg]
    refine eq_sub_iff_add_eq.2 ?_
    refine ((linkCoordinates_add n X _ _ _).symm.trans ?_).trans
      (linkCoordinates_edgeDifferential n X k z)
    rw [h, neg_add_cancel_left]
  · have h0 := congrArg (fun f => f.hom ((linkTerm n X k).cohomologyClass ε j ⟨_, hxz⟩))
      ((linkComplex n X.1 X.2 ε j).toCycles_comp_homologyπ k (k + 1))
    exact (congrArg (parityInclusion n X (k + 1) j ε) h0).trans (map_zero _)

end Coordinates

end KhovanovRozansky
