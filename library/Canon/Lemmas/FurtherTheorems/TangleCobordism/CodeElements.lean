import Canon.Lemmas.FurtherTheorems.TangleCobordism.Morphism
import Canon.Lemmas.KhovanovRozansky.ComplexNullHomotopy

/-!
# The terms of the complex of a marked tangle diagram inside its chains

The chains of a marked tangle diagram are the elements of all terms of its complex together.

## Main definitions

* `FurtherTheorems.TangleCobordism.ofElement`: an element of a term as a chain.

## Main results

* `FurtherTheorems.TangleCobordism.factorDifferential_factorDifferential`,
  `FurtherTheorems.TangleCobordism.edgeDifferential_factorDifferential`: the two differentials.
* `FurtherTheorems.TangleCobordism.exists_homotopy_X`: a power of an inner variable is null-homotopic.
* `FurtherTheorems.TangleCobordism.hasTridegree_iff_exists`: the chains of one cohomological degree.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} (M : MarkedCode ε) (n : ℕ)

/-- An element of a term of the complex as a chain. -/
def ofElement (i : ℤ) :
    ((M.tensorProduct n).2.X i).carrier →ₗ[MvPolynomial M.Mark ℚ] M.Chain n :=
  Finsupp.lmapDomain _ _ (fun g => (M.indexEquiv n).symm ⟨i, g⟩) ∘ₗ
    ((M.tensorProduct n).2.X i).basis.repr.toLinearMap

theorem ofElement_basis (i : ℤ) (g : ((M.tensorProduct n).2.X i).Gen) :
    ofElement M n i (((M.tensorProduct n).2.X i).basis g) =
      Finsupp.single ((M.indexEquiv n).symm ⟨i, g⟩) 1 := by
  rw [ofElement, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The elements of the terms generate all chains. -/
theorem ext_ofElement {A : Type} [AddCommGroup A] [Module (MvPolynomial M.Mark ℚ) A]
    {f g : M.Chain n →ₗ[MvPolynomial M.Mark ℚ] A}
    (h : ∀ i x, f (ofElement M n i x) = g (ofElement M n i x)) : f = g :=
  Finsupp.lhom_ext' fun γ => LinearMap.ext_ring <| by
    obtain ⟨⟨i, x⟩, rfl⟩ := (M.indexEquiv n).symm.surjective γ
    have := h i (((M.tensorProduct n).2.X i).basis x)
    rw [ofElement_basis] at this
    exact this

/-- Linear maps on all terms give one on the chains. -/
theorem exists_map_ofElement {A : Type} [AddCommGroup A] [Module (MvPolynomial M.Mark ℚ) A]
    (h : ∀ i, ((M.tensorProduct n).2.X i).carrier →ₗ[MvPolynomial M.Mark ℚ] A) :
    ∃ f : M.Chain n →ₗ[MvPolynomial M.Mark ℚ] A, ∀ i x, f (ofElement M n i x) = h i x := by
  let f : M.Chain n →ₗ[MvPolynomial M.Mark ℚ] A := Finsupp.linearCombination _ fun γ =>
    h (M.indexEquiv n γ).1 (((M.tensorProduct n).2.X _).basis (M.indexEquiv n γ).2)
  refine ⟨f, fun i x => ?_⟩
  suffices e : f ∘ₗ ofElement M n i = h i from LinearMap.congr_fun e x
  refine ((M.tensorProduct n).2.X i).basis.ext fun g => ?_
  rw [LinearMap.comp_apply, ofElement_basis]
  refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
  rw [Equiv.apply_symm_apply]

/-- The differential of the factorizations is that of the terms. -/
theorem factorDifferential_ofElement (i : ℤ) (x : ((M.tensorProduct n).2.X i).carrier) :
    M.factorDifferential n (ofElement M n i x) =
      ofElement M n i (((M.tensorProduct n).2.X i).d x) := by
  suffices e : M.factorDifferential n ∘ₗ ofElement M n i =
      ofElement M n i ∘ₗ ((M.tensorProduct n).2.X i).d from LinearMap.congr_fun e x
  refine ((M.tensorProduct n).2.X i).basis.ext fun g => ?_
  rw [LinearMap.comp_apply, ofElement_basis]
  refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
  rw [Equiv.apply_symm_apply]
  rfl

/-- The differential of the complex is that of the terms. -/
theorem edgeDifferential_ofElement (i : ℤ) (x : ((M.tensorProduct n).2.X i).carrier) :
    M.edgeDifferential n (ofElement M n i x) =
      ofElement M n (i + 1) (((M.tensorProduct n).2.d i (i + 1)).1 x) := by
  suffices e : M.edgeDifferential n ∘ₗ ofElement M n i =
      ofElement M n (i + 1) ∘ₗ ((M.tensorProduct n).2.d i (i + 1)).1 from LinearMap.congr_fun e x
  refine ((M.tensorProduct n).2.X i).basis.ext fun g => ?_
  rw [LinearMap.comp_apply, ofElement_basis]
  refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
  rw [Equiv.apply_symm_apply]
  rfl

/-- The square of the differential of the factorizations is the potential of the end points. -/
theorem factorDifferential_factorDifferential (v : M.Chain n) :
    M.factorDifferential n (M.factorDifferential n v) =
      (MvPolynomial.rename (M.marking.boundaryMark M.orientation) (boundaryPotential n ε) :
        MvPolynomial M.Mark ℚ) • v := by
  suffices e : M.factorDifferential n ∘ₗ M.factorDifferential n =
      (MvPolynomial.rename (M.marking.boundaryMark M.orientation) (boundaryPotential n ε) :
        MvPolynomial M.Mark ℚ) • LinearMap.id from LinearMap.congr_fun e v
  refine ext_ofElement M n fun i x => ?_
  rw [LinearMap.comp_apply, factorDifferential_ofElement, factorDifferential_ofElement,
    ((M.tensorProduct n).2.X i).d_sq, map_smul]
  exact congrArg (· • ofElement M n i x)
    (complex.tensorList_pieces_fst n M.code M.orientation M.marking ε M.out_eq)

/-- The two differentials commute. -/
theorem edgeDifferential_factorDifferential (v : M.Chain n) :
    M.edgeDifferential n (M.factorDifferential n v) =
      M.factorDifferential n (M.edgeDifferential n v) := by
  suffices e : M.edgeDifferential n ∘ₗ M.factorDifferential n =
      M.factorDifferential n ∘ₗ M.edgeDifferential n from LinearMap.congr_fun e v
  refine ext_ofElement M n fun i x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, factorDifferential_ofElement,
    edgeDifferential_ofElement, edgeDifferential_ofElement, factorDifferential_ofElement]
  exact congrArg _ (LinearMap.congr_fun ((M.tensorProduct n).2.d i (i + 1)).2.2 x)

/-- A power of the variable of a mark that is not an end point is null-homotopic. -/
theorem exists_homotopy_X (x : M.Mark) (hx : x ∉ Set.range (M.marking.boundaryMark M.orientation)) :
    ∃ H : M.Chain n →ₗ[MvPolynomial M.Mark ℚ] M.Chain n, ∀ v,
      M.factorDifferential n (H v) + H (M.factorDifferential n v) =
        (MvPolynomial.X x : MvPolynomial M.Mark ℚ) ^ (n + 1) • v := by
  choose h hh using fun i =>
    (complex.isNullHomotopic_tensorList_pieces_X n M.code M.orientation M.marking x hx i).mul_left
      (MvPolynomial.X x)
  obtain ⟨H, hH⟩ := exists_map_ofElement M n fun i => ofElement M n i ∘ₗ h i
  refine ⟨H, fun v => ?_⟩
  suffices e : M.factorDifferential n ∘ₗ H + H ∘ₗ M.factorDifferential n =
      (MvPolynomial.X x : MvPolynomial M.Mark ℚ) ^ (n + 1) • LinearMap.id from
    LinearMap.congr_fun e v
  refine ext_ofElement M n fun i y => ?_
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hH,
    factorDifferential_ofElement, hH, LinearMap.comp_apply, factorDifferential_ofElement,
    LinearMap.comp_apply, ← map_add, pow_succ']
  exact (congrArg _ (hh i y)).trans (map_smul _ _ _)

section graded

variable {ι A B G H : Type} [AddCommGroup A] [Module (MvPolynomial ι ℚ) A] [AddCommGroup B]
  [Module (MvPolynomial ι ℚ) B] {b : Module.Basis G (MvPolynomial ι ℚ) A} {pb : G → ZMod 2}
  {db : G → ℤ} {c : Module.Basis H (MvPolynomial ι ℚ) B} {pc : H → ZMod 2} {dc : H → ℤ}

variable (b pb db) in
/-- An element of a graded module of one parity and one degree. -/
def IsElementOfDegree (p : ZMod 2) (j : ℤ) (x : A) : Prop :=
  ∀ g, (pb g ≠ p → b.repr x g = 0) ∧ HasDegree (b.repr x g) (j - db g)

/-- Graded maps take elements of one degree to such elements. -/
theorem IsElementOfDegree.map {f : A →ₗ[MvPolynomial ι ℚ] B} {e : ZMod 2} {k : ℤ}
    (hf : IsGradedMap b pb db c pc dc f e k) {p : ZMod 2} {j : ℤ} {x : A}
    (hx : IsElementOfDegree b pb db p j x) : IsElementOfDegree c pc dc (p + e) (j + k) (f x) := by
  intro h
  have key : c.repr (f x) h = (b.repr x).sum fun g r => r * c.repr (f (b g)) h := by
    conv_lhs => rw [← b.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum, Finsupp.sum_apply]
    simp
  rw [key]
  refine ⟨fun hne => Finset.sum_eq_zero fun g _ => ?_, HasDegree.finsupp_sum _ _ _ fun g _ => ?_⟩
  · dsimp only
    by_cases hg : pb g = p
    · rw [(hf g h).1 (by rwa [hg]), mul_zero]
    · rw [(hx g).1 hg, zero_mul]
  · have := (hx g).2.mul (hf g h).2
    rwa [show j - db g + (db g + k - dc h) = j + k - dc h by ring] at this

end graded

section chains

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {M : MarkedCode ε} {n : ℕ}

theorem ofElement_apply (i : ℤ) (x : ((M.tensorProduct n).2.X i).carrier)
    (g : ((M.tensorProduct n).2.X i).Gen) :
    ofElement M n i x ((M.indexEquiv n).symm ⟨i, g⟩) = ((M.tensorProduct n).2.X i).basis.repr x g :=
  Finsupp.mapDomain_apply (f := fun g => (M.indexEquiv n).symm ⟨i, g⟩)
    (fun _ _ e => eq_of_heq (Sigma.mk.inj ((M.indexEquiv n).symm.injective e)).2) _ g

theorem ofElement_apply_of_ne {i k : ℤ} (h : k ≠ i) (x : ((M.tensorProduct n).2.X i).carrier)
    (g : ((M.tensorProduct n).2.X k).Gen) :
    ofElement M n i x ((M.indexEquiv n).symm ⟨k, g⟩) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, e⟩ =>
    h (congrArg Sigma.fst ((M.indexEquiv n).symm.injective e)).symm

/-- A chain in one cohomological degree is an element of the term there. -/
theorem hasTridegree_iff_exists {p : ZMod 2} {i j : ℤ} {v : M.Chain n} :
    M.HasTridegree n p i j v ↔ ∃ x, IsElementOfDegree ((M.tensorProduct n).2.X i).basis
      ((M.tensorProduct n).2.X i).parity ((M.tensorProduct n).2.X i).deg p j x ∧
        ofElement M n i x = v := by
  constructor
  · intro h
    have h' : ∀ k g, ∀ u ∈ (v ((M.indexEquiv n).symm ⟨k, g⟩)).support,
        ((M.tensorProduct n).2.X k).parity g = p ∧ k = i ∧
          ((M.tensorProduct n).2.X k).deg g + 2 * (u.degree : ℕ) = j := fun k g u hu => by
      have := h _ u hu
      rwa [Equiv.apply_symm_apply] at this
    have e : ∀ g, ((M.tensorProduct n).2.X i).basis.repr (M.element n i v) g =
        v ((M.indexEquiv n).symm ⟨i, g⟩) := fun g => by
      rw [MarkedCode.element, LinearEquiv.apply_symm_apply]
      rfl
    refine ⟨M.element n i v, fun g => ?_, Finsupp.ext fun γ => ?_⟩
    · rw [e]
      refine ⟨fun hne => ?_, (hasDegree_iff _ _).2 fun u hu => ?_⟩
      · by_contra h₀
        obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.2 h₀
        exact hne (h' i g u hu).1
      · have := (h' i g u (MvPolynomial.mem_support_iff.2 hu)).2.2
        linarith
    · obtain ⟨⟨k, g⟩, rfl⟩ := (M.indexEquiv n).symm.surjective γ
      by_cases hk : k = i
      · subst hk
        rw [ofElement_apply, e]
      · rw [ofElement_apply_of_ne hk]
        by_contra h₀
        obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.2 (Ne.symm h₀)
        exact hk (h' k g u hu).2.1
  · rintro ⟨x, hx, rfl⟩ γ u hu
    obtain ⟨⟨k, g⟩, rfl⟩ := (M.indexEquiv n).symm.surjective γ
    rw [Equiv.apply_symm_apply]
    by_cases hk : k = i
    · subst hk
      rw [ofElement_apply] at hu
      have h₀ : ((M.tensorProduct n).2.X k).basis.repr x g ≠ 0 := fun h => by
        rw [h] at hu
        exact absurd hu (by simp)
      refine ⟨by_contra fun h => h₀ ((hx g).1 h), rfl, ?_⟩
      have := (hasDegree_iff _ _).1 (hx g).2 u (MvPolynomial.mem_support_iff.1 hu)
      dsimp only
      linarith
    · rw [ofElement_apply_of_ne hk] at hu
      exact absurd hu (by simp)

theorem hasTridegree_factorDifferential {p : ZMod 2} {i j : ℤ} {v : M.Chain n}
    (h : M.HasTridegree n p i j v) :
    M.HasTridegree n (p + 1) i (j + (n + 1)) (M.factorDifferential n v) := by
  obtain ⟨x, hx, rfl⟩ := hasTridegree_iff_exists.1 h
  exact hasTridegree_iff_exists.2 ⟨_, hx.map ((M.tensorProduct n).2.X i).d_graded,
    (factorDifferential_ofElement M n i x).symm⟩

theorem hasTridegree_edgeDifferential {p : ZMod 2} {i j : ℤ} {v : M.Chain n}
    (h : M.HasTridegree n p i j v) :
    M.HasTridegree n p (i + 1) j (M.edgeDifferential n v) := by
  obtain ⟨x, hx, rfl⟩ := hasTridegree_iff_exists.1 h
  have := hx.map ((M.tensorProduct n).2.d i (i + 1)).2.1
  rw [add_zero, add_zero] at this
  exact hasTridegree_iff_exists.2 ⟨_, this, (edgeDifferential_ofElement M n i x).symm⟩

end chains

end FurtherTheorems.TangleCobordism
