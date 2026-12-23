import Canon.Lemmas.FurtherTheorems.TangleCobordism.CodeElements

/-!
# The terms of a map of chains

A map of the chains of two marked tangle diagrams, linear over the end points, gives homomorphisms
of the terms of their complexes over the polynomials in the end points.

## Main definitions

* `FurtherTheorems.TangleCobordism.termMap`: the map from one term to another.
-/

noncomputable section

open CategoryTheory MatrixFactorization KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

section restrict

variable {κ ι : Type} {f : κ → ι} (hf : Function.Injective f)

theorem splitVariables_symm_monomial (m : {i // i ∉ Set.range f} →₀ ℕ) :
    (splitVariables f hf).symm (MvPolynomial.monomial m 1) =
      MvPolynomial.rename Subtype.val (MvPolynomial.monomial m (1 : ℚ)) := by
  have h : ((splitVariables f hf).toAlgHom.comp (MvPolynomial.rename Subtype.val)).toRingHom =
      (MvPolynomial.map MvPolynomial.C : MvPolynomial {i // i ∉ Set.range f} ℚ →+* _) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp [splitVariables]
    · have hi : (complSumEquiv f hf).symm i.1 = Sum.inl i :=
        (complSumEquiv f hf).symm_apply_eq.mpr rfl
      simp [splitVariables, hi]
  rw [AlgEquiv.symm_apply_eq]
  refine Eq.trans ?_ (RingHom.congr_fun h _).symm
  rw [MvPolynomial.map_monomial, MvPolynomial.C_1]

variable {ι' A B G H : Type} {f' : κ → ι'} (hf' : Function.Injective f') [AddCommGroup A]
  [Module (MvPolynomial ι ℚ) A] [AddCommGroup B] [Module (MvPolynomial ι' ℚ) B]
  {b : Module.Basis G (MvPolynomial ι ℚ) A} {pb : G → ZMod 2} {db : G → ℤ}
  {c : Module.Basis H (MvPolynomial ι' ℚ) B} {pc : H → ZMod 2} {dc : H → ℤ}

/-- A map over fewer variables is graded when it takes elements of one degree to such elements. -/
theorem isGradedMap_restrict
    {u : RestrictVariables f A →ₗ[MvPolynomial κ ℚ] RestrictVariables f' B} {p : ZMod 2} {q : ℤ}
    (hu : ∀ e j (x : A), IsElementOfDegree b pb db e j x →
      IsElementOfDegree c pc dc (e + p) (j + q) (u x : B)) :
    IsGradedMap (restrictBasis hf b) (fun x => pb x.1)
      (fun x => db x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)) (restrictBasis hf' c) (fun x => pc x.1)
      (fun x => dc x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)) u p q := by
  classical
  rintro ⟨g, m⟩ ⟨g', m'⟩
  have hx : IsElementOfDegree b pb db (pb g) (db g + 2 * ((Finsupp.degree m : ℕ) : ℤ))
      (restrictBasis hf b (g, m) : A) := by
    intro h
    have e : b.repr (restrictBasis hf b (g, m) : A) h = if g = h then
        MvPolynomial.monomial (m.mapDomain Subtype.val) 1 else 0 := by
      refine (congrArg (fun x : A => b.repr x h) (restrictBasis_apply hf b g m)).trans ?_
      rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        splitVariables_symm_monomial, MvPolynomial.rename_monomial]
      split_ifs <;> simp
    rw [e]
    by_cases hg : g = h
    · subst hg
      rw [if_pos rfl]
      refine ⟨fun h => absurd rfl h, (hasDegree_iff _ _).2 fun d hd => ?_⟩
      rw [MvPolynomial.coeff_monomial] at hd
      rw [← (ite_ne_right_iff.1 hd).1, Finsupp.degree_mapDomain]
      ring
    · rw [if_neg hg]
      exact ⟨fun _ => rfl, HasDegree.zero _⟩
  obtain ⟨h₁, h₂⟩ := hu _ _ _ hx g'
  refine ⟨fun hne => ?_, ?_⟩
  · refine (restrictBasis_repr hf' c _ g' m').trans
      ((congrArg (fun r => MvPolynomial.coeff m' (splitVariables f' hf' r)) (h₁ hne)).trans ?_)
    simp
  · have := h₂.coeff_splitVariables f' hf' m'
    rw [sub_sub] at this
    exact this

end restrict

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} (M N : MarkedCode ε) (n : ℕ)

/-- The element of a chain in one term, as a linear map. -/
def elementMap (i : ℤ) :
    M.Chain n →ₗ[MvPolynomial M.Mark ℚ] ((M.tensorProduct n).2.X i).carrier where
  toFun := M.element n i
  map_add' v w := by
    refine ((M.tensorProduct n).2.X i).basis.repr.injective (Finsupp.ext fun g => ?_)
    rw [map_add, Finsupp.add_apply, MarkedCode.element, MarkedCode.element, MarkedCode.element,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl
  map_smul' p v := by
    refine ((M.tensorProduct n).2.X i).basis.repr.injective (Finsupp.ext fun g => ?_)
    rw [map_smul, Finsupp.smul_apply, MarkedCode.element, MarkedCode.element,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl

theorem elementMap_apply (i : ℤ) (v : M.Chain n) : elementMap M n i v = M.element n i v := rfl

theorem repr_elementMap (i : ℤ) (v : M.Chain n) (g : ((M.tensorProduct n).2.X i).Gen) :
    ((M.tensorProduct n).2.X i).basis.repr (elementMap M n i v) g =
      v ((M.indexEquiv n).symm ⟨i, g⟩) := by
  rw [elementMap_apply, MarkedCode.element, LinearEquiv.apply_symm_apply]
  rfl

theorem elementMap_ofElement (i : ℤ) (x : ((M.tensorProduct n).2.X i).carrier) :
    elementMap M n i (ofElement M n i x) = x :=
  ((M.tensorProduct n).2.X i).basis.repr.injective (Finsupp.ext fun g => by
    rw [repr_elementMap, ofElement_apply])

theorem elementMap_ofElement_of_ne {i k : ℤ} (h : k ≠ i)
    (x : ((M.tensorProduct n).2.X i).carrier) : elementMap M n k (ofElement M n i x) = 0 :=
  ((M.tensorProduct n).2.X k).basis.repr.injective (Finsupp.ext fun g => by
    rw [repr_elementMap, ofElement_apply_of_ne h, map_zero, Finsupp.zero_apply])

theorem elementMap_factorDifferential (i : ℤ) (v : M.Chain n) :
    elementMap M n i (M.factorDifferential n v) =
      ((M.tensorProduct n).2.X i).d (elementMap M n i v) := by
  suffices e : elementMap M n i ∘ₗ M.factorDifferential n =
      ((M.tensorProduct n).2.X i).d ∘ₗ elementMap M n i from LinearMap.congr_fun e v
  refine ext_ofElement M n fun k x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, factorDifferential_ofElement]
  by_cases hk : i = k
  · subst hk
    rw [elementMap_ofElement, elementMap_ofElement]
  · rw [elementMap_ofElement_of_ne _ _ hk, elementMap_ofElement_of_ne _ _ hk, map_zero]

theorem elementMap_edgeDifferential (i : ℤ) (v : M.Chain n) :
    elementMap M n (i + 1) (M.edgeDifferential n v) =
      ((M.tensorProduct n).2.d i (i + 1)).1 (elementMap M n i v) := by
  suffices e : elementMap M n (i + 1) ∘ₗ M.edgeDifferential n =
      ((M.tensorProduct n).2.d i (i + 1)).1 ∘ₗ elementMap M n i from LinearMap.congr_fun e v
  refine ext_ofElement M n fun k x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, edgeDifferential_ofElement]
  by_cases hk : i = k
  · subst hk
    rw [elementMap_ofElement, elementMap_ofElement]
  · rw [elementMap_ofElement_of_ne _ _ hk, elementMap_ofElement_of_ne _ _ fun h =>
      hk (add_right_cancel h), map_zero]

/-- The complex of factorizations of a marked tangle diagram over the end points. -/
abbrev strictComplex :
    CochainComplex (GradedFactorization (Fin a ⊕ Fin b) n (boundaryPotential n ε)) ℤ :=
  complex.strict n M.code M.orientation M.marking ε M.out_eq

variable {M N n}

/-- A map of chains that is linear over the end points, between two terms. -/
def termMap {f : M.Chain n →ₗ[ℚ] N.Chain n} (hf : IsEndLinear f) (i k : ℤ) :
    ((strictComplex M n).X i).carrier →ₗ[MvPolynomial (Fin a ⊕ Fin b) ℚ]
      ((strictComplex N n).X k).carrier where
  toFun x := elementMap N n k (f (ofElement M n i x))
  map_add' x y := by
    refine (congrArg (fun v => elementMap N n k (f v)) (map_add (ofElement M n i) x y)).trans ?_
    rw [map_add, map_add]
    rfl
  map_smul' p x := by
    let y : ((M.tensorProduct n).2.X i).carrier := x
    refine (congrArg (fun v => elementMap N n k (f v)) (map_smul (ofElement M n i)
      (MvPolynomial.rename (M.marking.boundaryMark M.orientation) p : MvPolynomial M.Mark ℚ)
        y)).trans ?_
    rw [hf.map_rename_smul, map_smul]
    rfl

theorem termMap_apply {f : M.Chain n →ₗ[ℚ] N.Chain n} (hf : IsEndLinear f) (i k : ℤ)
    (x : ((M.tensorProduct n).2.X i).carrier) :
    termMap hf i k x = elementMap N n k (f (ofElement M n i x)) := rfl

theorem IsElementOfDegree.termMap {f : M.Chain n →ₗ[ℚ] N.Chain n} (hf : IsEndLinear f)
    {p : ZMod 2} {h q : ℤ} (hh : IsHomogeneous n p h q f) {i k : ℤ} (hk : i + h = k) {e : ZMod 2}
    {j : ℤ} {x : ((M.tensorProduct n).2.X i).carrier}
    (hx : IsElementOfDegree ((M.tensorProduct n).2.X i).basis ((M.tensorProduct n).2.X i).parity
      ((M.tensorProduct n).2.X i).deg e j x) :
    IsElementOfDegree ((N.tensorProduct n).2.X k).basis ((N.tensorProduct n).2.X k).parity
      ((N.tensorProduct n).2.X k).deg (e + p) (j + q) (termMap hf i k x) := by
  subst hk
  obtain ⟨y, hy, e⟩ := hasTridegree_iff_exists.1
    (hh _ _ _ _ (hasTridegree_iff_exists.2 ⟨x, hx, rfl⟩))
  rw [termMap_apply, ← e]
  exact (elementMap_ofElement N n (i + h) y).symm ▸ hy

/-- A map between terms of one degree is graded over the end points. -/
theorem isGradedMap_termMap {f : M.Chain n →ₗ[ℚ] N.Chain n} (hf : IsEndLinear f)
    {p : ZMod 2} {h q : ℤ} (hh : IsHomogeneous n p h q f) {i k : ℤ} (hk : i + h = k) :
    IsGradedMap ((strictComplex M n).X i).basis ((strictComplex M n).X i).parity
      ((strictComplex M n).X i).deg ((strictComplex N n).X k).basis
      ((strictComplex N n).X k).parity ((strictComplex N n).X k).deg (termMap hf i k) p q :=
  isGradedMap_restrict (M.marking.boundaryMark_injective M.orientation)
    (N.marking.boundaryMark_injective N.orientation) fun _ _ _ hx => hx.termMap hf hh hk

end FurtherTheorems.TangleCobordism
