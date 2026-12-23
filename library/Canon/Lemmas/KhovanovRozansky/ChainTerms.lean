/-
Maps of the chains of marked link diagrams and maps of the terms of their complexes.
-/
import Canon.Lemmas.KhovanovRozansky.ChainClasses
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Classes

/-!
# The terms of maps of chains of marked link diagrams

The chains of a marked link diagram are the elements of all terms of its complex together.  So a
homogeneous map of chains is the same as a graded map of each term.

## Main definitions

* `KhovanovRozansky.LinkMarking.ofTerm`: an element of a term as a chain.
* `KhovanovRozansky.LinkMarking.HasShifts`: the homogeneous maps of chains.
* `KhovanovRozansky.LinkMarking.termMap`: such a map from one term to another.

## Main results

* `KhovanovRozansky.LinkMarking.isGradedMap_termMap`: the maps of terms are graded.
* `KhovanovRozansky.LinkMarking.exists_ofTerm_eq`: maps of all terms give a map of chains.
-/

noncomputable section

open CategoryTheory MatrixFactorization FurtherTheorems.TangleCobordism

namespace MatrixFactorization

variable {κ ι G A : Type} {f : κ → ι} (hf : Function.Injective f) [AddCommGroup A]
  [Module (MvPolynomial ι ℚ) A] {b : Module.Basis G (MvPolynomial ι ℚ) A} {pb : G → ZMod 2}
  {db : G → ℤ} {e : ZMod 2} {j : ℤ} {x : A}

/-- A polynomial is homogeneous when its coefficients in fewer variables are. -/
theorem hasDegree_of_coeff_splitVariables {p : MvPolynomial ι ℚ} {k : ℤ}
    (h : ∀ m, HasDegree (MvPolynomial.coeff m (splitVariables f hf p))
      (k - 2 * ((Finsupp.degree m : ℕ) : ℤ))) : HasDegree p k := by
  refine (hasDegree_iff p k).2 fun d hd => ?_
  obtain ⟨⟨m, a⟩, hma⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective
    (d.mapDomain (complSumEquiv f hf).symm)
  have e : d = m.mapDomain Subtype.val + a.mapDomain f := by
    have h₁ : d = (m.sumElim a).mapDomain (complSumEquiv f hf) := by
      rw [← Finsupp.sumFinsuppAddEquivProdFinsupp_symm_apply (m, a), hma, ← Finsupp.mapDomain_comp]
      simp
    rw [h₁, Finsupp.sumElim_eq_add, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp]
    rfl
  rw [e, ← coeff_splitVariables f hf] at hd
  have := (hasDegree_iff _ _).1 (h m) a hd
  rw [e, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]
  push_cast
  linarith

/-- Elements of one degree over fewer variables. -/
theorem isElementOfDegree_restrictBasis_iff :
    IsElementOfDegree (A := RestrictVariables f A) (restrictBasis hf b) (fun x => pb x.1)
      (fun x => db x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)) e j x ↔
        IsElementOfDegree b pb db e j x := by
  constructor
  · refine fun h g => ⟨fun hg => ?_, hasDegree_of_coeff_splitVariables hf fun m => ?_⟩
    · refine (splitVariables f hf).injective (MvPolynomial.ext _ _ fun m => ?_)
      rw [map_zero, MvPolynomial.coeff_zero]
      exact (h (g, m)).1 hg
    · have := (h (g, m)).2
      rwa [← sub_sub] at this
  · refine fun h ⟨g, m⟩ => ⟨fun hg => ?_, ?_⟩
    · refine (restrictBasis_repr hf b x g m).trans ?_
      rw [(h g).1 hg, map_zero, MvPolynomial.coeff_zero]
    · have := (h g).2.coeff_splitVariables f hf m
      rwa [sub_sub] at this

end MatrixFactorization

namespace KhovanovRozansky.LinkMarking

variable {X Y : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

/-- An element of a term of the complex as a chain. -/
def ofTerm (i : ℤ) :
    ((m.tensorProduct n).2.X i).carrier →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n :=
  Finsupp.lmapDomain _ _ (fun g => (m.indexEquiv n).symm ⟨i, g⟩) ∘ₗ
    ((m.tensorProduct n).2.X i).basis.repr.toLinearMap

theorem element_ofTerm (i : ℤ) (x : ((m.tensorProduct n).2.X i).carrier) :
    m.element n i (m.ofTerm n i x) = x :=
  (element_mapDomain m n i _).trans (LinearEquiv.symm_apply_apply _ _)

theorem element_ofTerm_of_ne {i k : ℤ} (h : i ≠ k) (x : ((m.tensorProduct n).2.X i).carrier) :
    m.element n k (m.ofTerm n i x) = 0 :=
  element_mapDomain_of_ne m n h _

theorem ofTerm_basis (i : ℤ) (g : ((m.tensorProduct n).2.X i).Gen) :
    m.ofTerm n i (((m.tensorProduct n).2.X i).basis g) =
      Finsupp.single ((m.indexEquiv n).symm ⟨i, g⟩) 1 := by
  rw [ofTerm, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

variable {m n}

/-- A chain is determined by its elements in all terms. -/
theorem ext_element {v w : m.Chain n} (h : ∀ i, m.element n i v = m.element n i w) : v = w := by
  refine Finsupp.ext fun γ => ?_
  obtain ⟨⟨k, g⟩, rfl⟩ := (m.indexEquiv n).symm.surjective γ
  rw [← repr_element, ← repr_element, h]

/-- The elements of the terms generate all chains. -/
theorem addHom_ext {A : Type} [AddCommGroup A] {f g : m.Chain n →+ A}
    (h : ∀ i x, f (m.ofTerm n i x) = g (m.ofTerm n i x)) : f = g :=
  Finsupp.addHom_ext fun γ a => by
    obtain ⟨⟨i, x⟩, rfl⟩ := (m.indexEquiv n).symm.surjective γ
    have := h i (a • ((m.tensorProduct n).2.X i).basis x)
    rwa [map_smul, ofTerm_basis, Finsupp.smul_single_one] at this

/-- Additive maps on all terms give one on the chains. -/
theorem exists_addHom {A : Type} [AddCommGroup A]
    (h : ∀ i, ((m.tensorProduct n).2.X i).carrier →+ A) :
    ∃ f : m.Chain n →+ A, ∀ i x, f (m.ofTerm n i x) = h i x := by
  let f : m.Chain n →+ A := Finsupp.liftAddHom fun γ =>
    (h (m.indexEquiv n γ).1).comp
      ((smulAddHom _ _).flip (((m.tensorProduct n).2.X _).basis (m.indexEquiv n γ).2))
  have hf : ∀ i g a, f (Finsupp.single ((m.indexEquiv n).symm ⟨i, g⟩) a) =
      h i (a • ((m.tensorProduct n).2.X i).basis g) := fun i g a => by
    refine (Finsupp.liftAddHom_apply_single _ _ _).trans ?_
    generalize hy : m.indexEquiv n ((m.indexEquiv n).symm ⟨i, g⟩) = y
    obtain rfl : ⟨i, g⟩ = y := ((m.indexEquiv n).apply_symm_apply _).symm.trans hy
    rfl
  refine ⟨f, fun i x => ?_⟩
  obtain ⟨l, rfl⟩ := ((m.tensorProduct n).2.X i).basis.repr.symm.surjective x
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single g a =>
    rw [Module.Basis.repr_symm_single, map_smul, ofTerm_basis, Finsupp.smul_single_one, hf]

theorem factorDifferential_ofTerm (i : ℤ) (x : ((m.tensorProduct n).2.X i).carrier) :
    m.factorDifferential n (m.ofTerm n i x) = m.ofTerm n i (((m.tensorProduct n).2.X i).d x) :=
  ext_element fun k => by
    rw [element_factorDifferential]
    by_cases hk : i = k
    · subst hk
      rw [element_ofTerm, element_ofTerm]
    · rw [element_ofTerm_of_ne m n hk, element_ofTerm_of_ne m n hk, map_zero]

theorem edgeDifferential_ofTerm (i : ℤ) (x : ((m.tensorProduct n).2.X i).carrier) :
    m.edgeDifferential n (m.ofTerm n i x) =
      m.ofTerm n (i + 1) (((m.tensorProduct n).2.d i (i + 1)).1 x) :=
  ext_element fun k => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by ring⟩
    rw [element_edgeDifferential]
    by_cases hk : i = k
    · subst hk
      rw [element_ofTerm, element_ofTerm]
    · rw [element_ofTerm_of_ne m n hk, element_ofTerm_of_ne m n fun h => hk (add_right_cancel h),
        map_zero]

/-- A chain in one cohomological degree is an element of the term there. -/
theorem hasTridegree_iff_exists {p : ZMod 2} {i j : ℤ} {v : m.Chain n} :
    m.HasTridegree n p i j v ↔ ∃ x, IsElementOfDegree ((m.tensorProduct n).2.X i).basis
      ((m.tensorProduct n).2.X i).parity ((m.tensorProduct n).2.X i).deg p j x ∧
        m.ofTerm n i x = v := by
  constructor
  · intro h
    have h' : ∀ k g, ∀ u ∈ (v ((m.indexEquiv n).symm ⟨k, g⟩)).support,
        ((m.tensorProduct n).2.X k).parity g = p ∧ k = i ∧
          ((m.tensorProduct n).2.X k).deg g + 2 * (u.degree : ℕ) = j := fun k g u hu => by
      have := h _ u hu
      rwa [Equiv.apply_symm_apply] at this
    refine ⟨m.element n i v, fun g => ?_, ext_element fun k => ?_⟩
    · rw [repr_element]
      refine ⟨fun hne => ?_, (hasDegree_iff _ _).2 fun u hu => ?_⟩
      · by_contra h₀
        obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.2 h₀
        exact hne (h' i g u hu).1
      · have := (h' i g u (MvPolynomial.mem_support_iff.2 hu)).2.2
        linarith
    · by_cases hk : i = k
      · subst hk
        rw [element_ofTerm]
      · rw [element_ofTerm_of_ne m n hk, (HasTridegree.isInDegree m n h).element_eq_zero m n (Ne.symm hk)]
  · rintro ⟨x, hx, rfl⟩ γ u hu
    obtain ⟨⟨k, g⟩, rfl⟩ := (m.indexEquiv n).symm.surjective γ
    rw [← repr_element] at hu
    rw [Equiv.apply_symm_apply]
    by_cases hk : i = k
    · subst hk
      rw [element_ofTerm] at hu
      have h₀ : ((m.tensorProduct n).2.X i).basis.repr x g ≠ 0 := fun h => by
        rw [h] at hu
        exact absurd hu (by simp)
      refine ⟨by_contra fun h => h₀ ((hx g).1 h), rfl, ?_⟩
      have := (hasDegree_iff _ _).1 (hx g).2 u (MvPolynomial.mem_support_iff.1 hu)
      dsimp only
      linarith
    · rw [element_ofTerm_of_ne m n hk, map_zero] at hu
      exact absurd hu (by simp)

variable {m' : LinkMarking Y} {p : ZMod 2} {h q : ℤ}

/-- The map has parity `p`, cohomological degree `h` and internal degree `q`. -/
def HasShifts (p : ZMod 2) (h q : ℤ) (f : m.Chain n →ₗ[ℚ] m'.Chain n) : Prop :=
  ∀ ε i j v, m.HasTridegree n ε i j v → m'.HasTridegree n (ε + p) (i + h) (j + q) (f v)

/-- A homogeneous map takes the elements of a term to elements of a term. -/
theorem HasShifts.exists_ofTerm_eq {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : HasShifts p h q f)
    (i : ℤ) (x : ((m.tensorProduct n).2.X i).carrier) :
    ∃ y, m'.ofTerm n (i + h) y = f (m.ofTerm n i x) := by
  obtain ⟨l, rfl⟩ := ((m.tensorProduct n).2.X i).basis.repr.symm.surjective x
  induction l using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add u v hu hv =>
    obtain ⟨y, hy⟩ := hu
    obtain ⟨z, hz⟩ := hv
    exact ⟨y + z, by simp only [map_add, hy, hz]⟩
  | single g a =>
    induction a using MvPolynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨y, hy⟩ := ha
      obtain ⟨z, hz⟩ := hb
      exact ⟨y + z, by simp only [Finsupp.single_add, map_add, hy, hz]⟩
    | monomial d c =>
      have hd : m.HasTridegree n (((m.tensorProduct n).2.X i).parity g) i
          (((m.tensorProduct n).2.X i).deg g + 2 * (d.degree : ℕ)) (m.ofTerm n i
            (((m.tensorProduct n).2.X i).basis.repr.symm
              (Finsupp.single g (MvPolynomial.monomial d c)))) := by
        rw [Module.Basis.repr_symm_single, map_smul, ofTerm_basis, Finsupp.smul_single_one]
        intro γ u hu
        classical
        rw [Finsupp.single_apply] at hu
        split_ifs at hu with hγ
        · subst hγ
          rw [Equiv.apply_symm_apply]
          obtain rfl := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hu)
          exact ⟨rfl, rfl, rfl⟩
        · simp at hu
      obtain ⟨y, -, hy⟩ := hasTridegree_iff_exists.1 (hf _ _ _ _ hd)
      exact ⟨y, hy⟩

theorem HasShifts.ofTerm_element {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : HasShifts p h q f)
    {i k : ℤ} (hk : i + h = k) (x : ((m.tensorProduct n).2.X i).carrier) :
    m'.ofTerm n k (m'.element n k (f (m.ofTerm n i x))) = f (m.ofTerm n i x) := by
  subst hk
  obtain ⟨y, hy⟩ := hf.exists_ofTerm_eq i x
  rw [← hy, element_ofTerm]

/-- Additive maps between terms give a map of chains. -/
theorem exists_ofTerm_eq {a b : ℤ → ℤ} (ha : Function.Bijective a)
    (w : ∀ i, ((m.tensorProduct n).2.X (a i)).carrier →+
      ((m'.tensorProduct n).2.X (b i)).carrier) :
    ∃ f : m.Chain n →ₗ[ℚ] m'.Chain n, ∀ i x,
      f (m.ofTerm n (a i) x) = m'.ofTerm n (b i) (w i x) := by
  have hφ : ∀ j, ∃ φ : ((m.tensorProduct n).2.X j).carrier →+ m'.Chain n, ∀ i (hi : a i = j) x,
      φ (hi ▸ x) = m'.ofTerm n (b i) (w i x) := fun j => by
    obtain ⟨i₀, rfl⟩ := ha.surjective j
    refine ⟨(m'.ofTerm n (b i₀)).toAddMonoidHom.comp (w i₀), fun i hi x => ?_⟩
    obtain rfl := ha.injective hi
    rfl
  choose φ hφ using hφ
  obtain ⟨f, hf⟩ := exists_addHom φ
  exact ⟨f.toRatLinearMap, fun i x => (hf _ _).trans (hφ _ i rfl x)⟩

/-- The map of chains is homogeneous when its terms are. -/
theorem hasShifts_of_ofTerm {a b : ℤ → ℤ} (ha : Function.Surjective a) (hb : ∀ i, a i + h = b i)
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} {w : ∀ i, ((m.tensorProduct n).2.X (a i)).carrier →
      ((m'.tensorProduct n).2.X (b i)).carrier}
    (hf : ∀ i x, f (m.ofTerm n (a i) x) = m'.ofTerm n (b i) (w i x))
    (hw : ∀ i e j x, IsElementOfDegree ((m.tensorProduct n).2.X (a i)).basis
      ((m.tensorProduct n).2.X (a i)).parity ((m.tensorProduct n).2.X (a i)).deg e j x →
        IsElementOfDegree ((m'.tensorProduct n).2.X (b i)).basis
          ((m'.tensorProduct n).2.X (b i)).parity ((m'.tensorProduct n).2.X (b i)).deg
          (e + p) (j + q) (w i x)) : HasShifts p h q f := fun e i j v hv => by
  obtain ⟨i, rfl⟩ := ha i
  obtain ⟨x, hx, rfl⟩ := hasTridegree_iff_exists.1 hv
  rw [hb, hf]
  exact hasTridegree_iff_exists.2 ⟨_, hw i e j x hx, rfl⟩

variable (m n) in
/-- The complex `C(D)` of a marked link diagram before it is read in the homotopy category. -/
abbrev strictComplex : CochainComplex
    (GradedFactorization (Fin 0 ⊕ Fin 0) n (boundaryPotential n fun _ => false)) ℤ :=
  complex.strict n (TangleB.PD.ofLinkCode X.1) (linkOrientation X.1 X.2) m (fun _ => false)
    fun p => p.elim (fun i => i.elim0) fun i => i.elim0

/-- A map of chains between two terms. -/
def termMap (f : m.Chain n →ₗ[ℚ] m'.Chain n) (i k : ℤ) :
    ((m.strictComplex n).X i).carrier →ₗ[MvPolynomial (Fin 0 ⊕ Fin 0) ℚ]
      ((m'.strictComplex n).X k).carrier where
  toFun x := m'.element n k (f (m.ofTerm n i x))
  map_add' x y := by
    refine (congrArg (fun v => m'.element n k (f v)) (map_add (m.ofTerm n i) x y)).trans ?_
    rw [map_add, element_add]
    rfl
  map_smul' r x := by
    obtain ⟨r, rfl⟩ : ∃ c : ℚ, r = MvPolynomial.C c := ⟨_, MvPolynomial.eq_C_of_isEmpty r⟩
    let y : ((m.tensorProduct n).2.X i).carrier := x
    have h₁ : m.ofTerm n i ((MvPolynomial.C r : MvPolynomial m.MarkVar ℚ) • y) =
        r • m.ofTerm n i y := by
      rw [map_smul, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
    have h₂ : m'.element n k (f (r • m.ofTerm n i y)) =
        (MvPolynomial.C r : MvPolynomial m'.MarkVar ℚ) • m'.element n k (f (m.ofTerm n i y)) := by
      rw [map_smul, ← element_smul, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
    refine (congrArg (fun a : MvPolynomial m.MarkVar ℚ => m'.element n k (f (m.ofTerm n i (a • y))))
      (MvPolynomial.rename_C (m.boundaryMark (linkOrientation X.1 X.2)) r)).trans ?_
    refine (congrArg (fun v => m'.element n k (f v)) h₁).trans (h₂.trans ?_)
    exact congrArg (fun a : MvPolynomial m'.MarkVar ℚ => a • m'.element n k (f (m.ofTerm n i y)))
      (MvPolynomial.rename_C (m'.boundaryMark (linkOrientation Y.1 Y.2)) r).symm

theorem isGradedMap_termMap {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : HasShifts p h q f) {i k : ℤ}
    (hk : i + h = k) :
    IsGradedMap ((m.strictComplex n).X i).basis ((m.strictComplex n).X i).parity
      ((m.strictComplex n).X i).deg ((m'.strictComplex n).X k).basis
      ((m'.strictComplex n).X k).parity ((m'.strictComplex n).X k).deg (termMap f i k) p q := by
  subst hk
  refine isGradedMap_restrict (m.boundaryMark_injective (linkOrientation X.1 X.2))
    (m'.boundaryMark_injective (linkOrientation Y.1 Y.2)) fun e j x hx => ?_
  obtain ⟨y, hy, e⟩ := hasTridegree_iff_exists.1
    (hf _ _ _ _ (hasTridegree_iff_exists.2 ⟨x, hx, rfl⟩))
  refine (congrArg _ ?_).mpr hy
  exact (congrArg (m'.element n (i + h)) e.symm).trans (element_ofTerm m' n _ y)

end KhovanovRozansky.LinkMarking

end
