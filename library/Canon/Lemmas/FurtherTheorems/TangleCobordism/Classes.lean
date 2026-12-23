import Canon.Lemmas.FurtherTheorems.TangleCobordism.HmfComplex
import Canon.Lemmas.FurtherTheorems.TangleCobordism.TermMaps
import Canon.Lemmas.FurtherTheorems.TangleCobordism.GradedChains

/-!
# The classes of maps of chains in the category `K_w`

The morphisms of the category `K_w` between the complexes of two marked tangle diagrams, with all
shifts of parity and degree, are the classes of maps of chains.

## Main definitions

* `FurtherTheorems.TangleCobordism.crossedComplex`: the complex of a marked diagram, with its shifts,
  before it is read in the homotopy category.

## Main results

* `FurtherTheorems.TangleCobordism.IsMorphism.exists_isClass`: every morphism on chains has a class.
* `FurtherTheorems.TangleCobordism.smul_eq_smul_of_isClass`: maps whose multiples are homotopic have
  equal multiples of their classes.
-/

noncomputable section

open CategoryTheory MatrixFactorization KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

section graded

variable {ι A B G H : Type} [AddCommGroup A] [Module (MvPolynomial ι ℚ) A] [AddCommGroup B]
  [Module (MvPolynomial ι ℚ) B] {b : Module.Basis G (MvPolynomial ι ℚ) A} {pb : G → ZMod 2}
  {db : G → ℤ} {c : Module.Basis H (MvPolynomial ι ℚ) B} {pc : H → ZMod 2} {dc : H → ℤ}
  {f : A →ₗ[MvPolynomial ι ℚ] B} {e : ZMod 2} {k : ℤ}

/-- The degree of a map whose arguments have shifted degrees. -/
theorem isGradedMap_shift_left (s : ZMod 2 × ℤ)
    (hf : IsGradedMap b pb db c pc dc f (e + s.1) (k + s.2)) :
    IsGradedMap b (fun g => pb g + s.1) (fun g => db g + s.2) c pc dc f e k := fun g h => by
  refine ⟨fun hne => (hf g h).1 fun he => hne (by rw [he, add_comm e, add_assoc]), ?_⟩
  have := (hf g h).2
  rwa [add_comm k, ← add_assoc] at this

/-- The degree of a map whose values have shifted degrees. -/
theorem isGradedMap_shift_right (s : ZMod 2 × ℤ)
    (hf : IsGradedMap b pb db c pc dc f (e + s.1) (k - s.2)) :
    IsGradedMap b pb db c (fun h => pc h + s.1) (fun h => dc h + s.2) f e k := fun g h => by
  refine ⟨fun hne => (hf g h).1 fun he => hne ?_, ?_⟩
  · beta_reduce
    rw [he, add_assoc, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · have := (hf g h).2
    rwa [← add_sub_assoc, sub_sub, add_comm s.2] at this

end graded

section shift

variable {κ : Type} {n : ℕ} {w : MvPolynomial κ ℚ}

/-- A complex of factorizations with all terms shifted. -/
def shiftComplex (s : ZMod 2 × ℤ) (A : CochainComplex (GradedFactorization κ n w) ℤ) :
    CochainComplex (GradedFactorization κ n w) ℤ where
  X i := Kw.shiftFactorization s (A.X i)
  d i j := (Kw.factorizationShift κ n w s).map (A.d i j)
  shape i j h := by
    rw [A.shape i j h]
    rfl
  d_comp_d' i j k _ _ := ((Kw.factorizationShift κ n w s).map_comp _ _).symm.trans (by
    rw [A.d_comp_d]
    rfl)

end shift

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool}

/-- The complex of a marked diagram with a shift `⟨1⟩` for every crossing. -/
abbrev crossedComplex (M : MarkedCode ε) (n : ℕ) :
    CochainComplex (GradedFactorization (Fin a ⊕ Fin b) n (boundaryPotential n ε)) ℤ :=
  shiftComplex (M.code.numCrossings, 0) (strictComplex M n)

/-- The shifted complex of a marked diagram over the homotopy category of factorizations. -/
abbrev shiftedComplex (s : ZMod 2 × ℤ) (M : MarkedCode ε) (n : ℕ) :
    CochainComplex (hmfAll (Fin a ⊕ Fin b) n (boundaryPotential n ε)) ℤ :=
  ((Kw.termShift _ n _ s).mapHomologicalComplex _).obj (hmfComplex (crossedComplex M n))

/-- The parity on chains of a morphism to a shifted complex. -/
abbrev chainParity (M N : MarkedCode ε) (s : ZMod 2 × ℤ) : ZMod 2 :=
  s.1 + M.code.numCrossings + N.code.numCrossings

variable {n : ℕ} {M N : MarkedCode ε} {s : ZMod 2 × ℤ}

/-- The degrees of a map between two terms, with the shifts of the complexes. -/
theorem isGradedMap_crossed {i k : ℤ} {e e' : ZMod 2} {d d' : ℤ}
    {u : ((strictComplex M n).X i).carrier →ₗ[MvPolynomial (Fin a ⊕ Fin b) ℚ]
      ((strictComplex N n).X k).carrier}
    (hu : IsGradedMap ((strictComplex M n).X i).basis ((strictComplex M n).X i).parity
      ((strictComplex M n).X i).deg ((strictComplex N n).X k).basis
      ((strictComplex N n).X k).parity ((strictComplex N n).X k).deg u e' d')
    (he : e' = chainParity M N s + e) (hd : d' = -s.2 + d) :
    IsGradedMap ((crossedComplex M n).X i).basis ((crossedComplex M n).X i).parity
      ((crossedComplex M n).X i).deg ((shiftComplex s (crossedComplex N n)).X k).basis
      ((shiftComplex s (crossedComplex N n)).X k).parity
      ((shiftComplex s (crossedComplex N n)).X k).deg u e d := by
  refine isGradedMap_shift_left (M.code.numCrossings, 0) (isGradedMap_shift_right s
    (isGradedMap_shift_right (N.code.numCrossings, 0) ?_))
  rw [show e + (M.code.numCrossings : ZMod 2) + s.1 + N.code.numCrossings = e' by rw [he]; ring,
    show d + 0 - s.2 - 0 = d' by rw [hd]; ring]
  exact hu

theorem termMap_d {f : M.Chain n →ₗ[ℚ] N.Chain n} (hf : IsEndLinear f) {p : ZMod 2}
    (hd : ∀ v, N.factorDifferential n (f v) = paritySign p • f (M.factorDifferential n v)) (i k : ℤ)
    (x : ((M.tensorProduct n).2.X i).carrier) :
    termMap hf i k (((M.tensorProduct n).2.X i).d x) =
      paritySign p • ((N.tensorProduct n).2.X k).d (termMap hf i k x) := by
  rw [termMap_apply, termMap_apply, ← factorDifferential_ofElement, ← elementMap_factorDifferential,
    hd, map_zsmul, smul_smul, paritySign_mul_self, one_smul]

/-- A map of height zero takes the part in one term to that part. -/
theorem elementMap_ofElement_elementMap {f : M.Chain n →ₗ[ℚ] N.Chain n} {p : ZMod 2} {q : ℤ}
    (hf : IsHomogeneous n p 0 q f) (i : ℤ) (v : M.Chain n) :
    elementMap N n i (f (ofElement M n i (elementMap M n i v))) = elementMap N n i (f v) := by
  let P := (ofElement N n i ∘ₗ elementMap N n i).restrictScalars ℚ
  suffices e : P ∘ₗ f ∘ₗ (ofElement M n i ∘ₗ elementMap M n i).restrictScalars ℚ = P ∘ₗ f by
    have := congrArg (elementMap N n i) (LinearMap.congr_fun e v)
    exact (elementMap_ofElement N n i _).symm.trans (this.trans (elementMap_ofElement N n i _))
  refine chain_hom_ext fun e k l w hw => ?_
  obtain ⟨x, hx, rfl⟩ := hasTridegree_iff_exists.1 hw
  obtain ⟨y, -, hy⟩ := hasTridegree_iff_exists.1 (hf _ _ _ _ hw)
  by_cases hk : i = k
  · subst hk
    show P (f (ofElement M n i (elementMap M n i (ofElement M n i x)))) = P (f (ofElement M n i x))
    rw [elementMap_ofElement]
  · show P (f (ofElement M n i (elementMap M n i (ofElement M n k x)))) = P (f (ofElement M n k x))
    rw [elementMap_ofElement_of_ne _ _ hk, map_zero, map_zero, map_zero, ← hy]
    show 0 = ofElement N n i (elementMap N n i (ofElement N n (k + 0) y))
    rw [elementMap_ofElement_of_ne _ _ (by rwa [add_zero]), map_zero]

/-- A map between terms as a homomorphism of factorizations. -/
def termHom {f : M.Chain n →ₗ[ℚ] N.Chain n} (hf : IsEndLinear f) {h : ℤ}
    (hh : IsHomogeneous n (chainParity M N s) h (-s.2) f)
    (hd : ∀ v, N.factorDifferential n (f v) =
      paritySign (chainParity M N s) • f (M.factorDifferential n v))
    (i k : ℤ) (hk : i + h = k) :
    (crossedComplex M n).X i ⟶ (shiftComplex s (crossedComplex N n)).X k :=
  ⟨termMap hf i k, isGradedMap_crossed (isGradedMap_termMap hf hh hk) (add_zero _).symm
    (add_zero _).symm, LinearMap.ext fun x => by
      have h : ∀ p c c' : ZMod 2, paritySign c * paritySign (p + c + c') =
        paritySign p * paritySign c' := by decide
      refine (map_zsmul (termMap hf i k) (paritySign M.code.numCrossings) _).trans ?_
      refine (congrArg (_ • ·) (termMap_d hf hd i k x)).trans ?_
      refine (smul_smul _ _ _).trans ((congrArg (· • _) (h _ _ _)).trans ?_)
      exact (smul_smul _ _ _).symm⟩

/-- Homomorphisms of the terms that differ by a homotopy on chains are homotopic. -/
theorem homotopic_of_chain {K : M.Chain n →ₗ[ℚ] N.Chain n} (hK : IsEndLinear K) {h : ℤ}
    (hh : IsHomogeneous n (chainParity M N s + 1) h (-s.2 - (n + 1)) K) {i k : ℤ} (hk : i + h = k)
    {u v : (crossedComplex M n).X i ⟶ (shiftComplex s (crossedComplex N n)).X k}
    (huv : ∀ x : ((M.tensorProduct n).2.X i).carrier, u.1 x - v.1 x = elementMap N n k
      (N.factorDifferential n (K (ofElement M n i x)) + paritySign (chainParity M N s) •
        K (M.factorDifferential n (ofElement M n i x)))) :
    GradedFactorization.Homotopic u v := by
  have h₁ : ∀ p c c' : ZMod 2, paritySign (p + c + c') = paritySign (p + c') * paritySign c := by
    decide
  have h₂ : ∀ p c : ZMod 2, 1 = paritySign p * (paritySign c * paritySign (p + c)) := by decide
  have e : ∀ x : ((M.tensorProduct n).2.X i).carrier, elementMap N n k
      (N.factorDifferential n (K (ofElement M n i x)) + paritySign (chainParity M N s) •
        K (M.factorDifferential n (ofElement M n i x))) =
      paritySign (s.1 + N.code.numCrossings) • elementMap N n k (K (ofElement M n i
        (paritySign M.code.numCrossings • ((M.tensorProduct n).2.X i).d x))) +
      paritySign s.1 • paritySign N.code.numCrossings • ((N.tensorProduct n).2.X k).d
        (paritySign (s.1 + N.code.numCrossings) •
          elementMap N n k (K (ofElement M n i x))) := fun x => by
    rw [map_add, elementMap_factorDifferential, factorDifferential_ofElement, map_zsmul, add_comm]
    simp only [map_zsmul, smul_smul, ← h₁, ← h₂, one_smul]
  exact ⟨paritySign (s.1 + N.code.numCrossings) • termMap hK i k, Kw.isGradedMap_smul
    (isGradedMap_crossed (isGradedMap_termMap hK hh hk) rfl (sub_eq_add_neg _ _)) _,
    LinearMap.ext fun x => (huv x).trans (e x)⟩

/-- The terms of the map of complexes are the classes of homomorphisms with the values of the map of
chains. -/
def HasValues (ψ : hmfComplex (crossedComplex M n) ⟶ shiftedComplex s N n)
    (f : M.Chain n →ₗ[ℚ] N.Chain n) : Prop :=
  ∀ i, ∃ u : ((hmfComplex (crossedComplex M n)).X i).as ⟶ ((shiftedComplex s N n).X i).as,
    ψ.f i = (toHmfAll _ n _).map u ∧ ∀ v, u.1 (M.element n i v) = N.element n i (f v)

/-- A morphism on chains gives a map of complexes over the homotopy category. -/
theorem IsMorphism.exists_hasValues {f : M.Chain n →ₗ[ℚ] N.Chain n}
    (hf : IsMorphism (chainParity M N s) (-s.2) f) :
    ∃ ψ : hmfComplex (crossedComplex M n) ⟶ shiftedComplex s N n, HasValues ψ f := by
  obtain ⟨K, hK, hK', h⟩ := hf.edge
  obtain ⟨ψ, hψ⟩ := exists_hom_of_homotopic (A := crossedComplex M n)
    (B := shiftComplex s (crossedComplex N n))
    (fun i => termHom hf.linear hf.homogeneous hf.factor i i (add_zero i))
    fun i => homotopic_of_chain hK hK' rfl fun x => by
      rw [← h, map_sub, elementMap_edgeDifferential, edgeDifferential_ofElement]
      rfl
  exact ⟨ψ, fun i => ⟨_, hψ i, fun v => elementMap_ofElement_elementMap hf.homogeneous i v⟩⟩

/-- A morphism that is zero on chains is zero. -/
theorem HasValues.quotient_map_eq_zero
    {ψ : hmfComplex (crossedComplex M n) ⟶ shiftedComplex s N n}
    {f : M.Chain n →ₗ[ℚ] N.Chain n} (hψ : HasValues ψ f)
    (hf : IsNullMorphism (chainParity M N s) (-s.2) f) :
    (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map ψ = 0 := by
  obtain ⟨η, K, hη, hη', h₁, hK, hK', h₂⟩ := hf
  choose u hu hv using hψ
  refine TangleCobordism.quotient_map_eq_zero hu
    (fun i => termHom hη hη' h₁ (i + 1) i (add_neg_cancel_right i 1)) fun i =>
      homotopic_of_chain hK hK' (add_zero (i + 1)) fun x => ?_
  have e₁ : (u (i + 1)).1 x = elementMap N n (i + 1) (f (ofElement M n (i + 1) x)) :=
    (congrArg (u (i + 1)).1 (elementMap_ofElement M n (i + 1) x).symm).trans (hv (i + 1) _)
  have e₂ : elementMap N n (i + 1) (f (ofElement M n (i + 1) x)) = elementMap N n (i + 1)
      (N.factorDifferential n (K (ofElement M n (i + 1) x)) + paritySign (chainParity M N s) •
        K (M.factorDifferential n (ofElement M n (i + 1) x))) +
      (elementMap N n (i + 1) (η (ofElement M n (i + 1 + 1)
        (((M.tensorProduct n).2.d (i + 1) (i + 1 + 1)).1 x))) +
      ((N.tensorProduct n).2.d i (i + 1)).1 (elementMap N n i (η (ofElement M n (i + 1) x)))) := by
    rw [h₂, map_add, map_add, edgeDifferential_ofElement, elementMap_edgeDifferential]
    exact (add_comm _ _).trans (congrArg _ (add_comm _ _))
  exact sub_eq_iff_eq_add.2 (e₁.trans e₂)

/-- A combination of maps with given values has the values of the combination. -/
theorem HasValues.sub {ψ ψ' : hmfComplex (crossedComplex M n) ⟶ shiftedComplex s N n}
    {f f' : M.Chain n →ₗ[ℚ] N.Chain n} (hψ : HasValues ψ f) (hψ' : HasValues ψ' f') (k l : ℤ) :
    HasValues (k • ψ - l • ψ') (k • f - l • f') := fun i => by
  obtain ⟨u, hu, hv⟩ := hψ i
  obtain ⟨u', hu', hv'⟩ := hψ' i
  refine ⟨k • u - l • u', ?_, fun v => ?_⟩
  · rw [HomologicalComplex.sub_f_apply, HomologicalComplex.smul_f_apply,
      HomologicalComplex.smul_f_apply, hu, hu', Functor.map_sub, Functor.map_zsmul,
      Functor.map_zsmul]
    rfl
  · have e : elementMap N n i ((k • f - l • f') v) =
        k • elementMap N n i (f v) - l • elementMap N n i (f' v) := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_sub, map_zsmul,
        map_zsmul]
    exact Eq.trans (congrArg₂ (fun x y : ((N.tensorProduct n).2.X i).carrier => k • x - l • y)
      (hv v) (hv' v)) e.symm

/-- **Classes.**  Every morphism on chains has a class in `K_w`. -/
theorem IsMorphism.exists_isClass {f : M.Chain n →ₗ[ℚ] N.Chain n}
    (hf : IsMorphism (chainParity M N s) (-s.2) f) :
    ∃ φ : ShiftedHom (M.complex n) (N.complex n) s, IsClass φ f := by
  obtain ⟨ψ, hψ⟩ := hf.exists_hasValues
  exact ⟨_, ψ, rfl, hψ⟩

instance : (Kw.ofComplex n ε).Additive :=
  inferInstanceAs (HomotopyCategory.quotient _ _).Additive

/-- Maps of complexes that are proportional up to homotopy have proportional classes. -/
theorem smul_eq_smul_of_map {A B : Kw n ε} {φ φ' : A ⟶ B} {ψ ψ' : A.as ⟶ B.as}
    (h : φ = (Kw.ofComplex n ε).map ψ) (h' : φ' = (Kw.ofComplex n ε).map ψ') {k l : ℤ}
    (e : (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (k • ψ - l • ψ') = 0) :
    k • φ = l • φ' := by
  rw [Functor.map_sub, sub_eq_zero] at e
  subst h h'
  exact (Functor.map_zsmul _).symm.trans (e.trans (Functor.map_zsmul _))

/-- Classes of morphisms that are proportional up to homotopy are proportional. -/
theorem smul_eq_smul_of_isClass {f f' : M.Chain n →ₗ[ℚ] N.Chain n}
    {φ φ' : ShiftedHom (M.complex n) (N.complex n) s} (h : IsClass φ f) (h' : IsClass φ' f')
    {k l : ℤ} (hn : IsNullMorphism (chainParity M N s) (-s.2) (k • f - l • f')) :
    k • φ = l • φ' := by
  obtain ⟨ψ, hφ, hψ⟩ := h
  obtain ⟨ψ', hφ', hψ'⟩ := h'
  exact smul_eq_smul_of_map hφ hφ'
    (HasValues.quotient_map_eq_zero (HasValues.sub hψ hψ' k l) hn)

end FurtherTheorems.TangleCobordism
