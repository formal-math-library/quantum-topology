import Canon.Lemmas.KhovanovRozansky.CrossinglessMarking
import Canon.Lemmas.KhovanovRozansky.InducedMap

/-!
# The homology of a marked diagram without crossings

Without crossings the complex of the diagram with one variable on each circle has no
differentials, so a class is one chain, and erasing marks reads the coefficient of the set of the
closing arcs, with the marks of each circle made one variable.

## Main results

* `KhovanovRozansky.LinkMarking.forget_apply_crossingless`: erasing marks;
* `KhovanovRozansky.LinkMarking.eq_zero_of_represents_zero_crossingless`: classes are chains.
-/

noncomputable section

open MvPolynomial
open MatrixFactorization (paritySign)

namespace KhovanovRozansky.LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} [IsEmpty X.1.Crossing] {n : ℕ}

/-- Without crossings the minimal marking has only circles as factors. -/
theorem exists_eq_circle_minimal (r : (minimalMarking X).Position) : ∃ q, r = .inr (.inr q) := by
  rcases r with c | a | q
  · exact isEmptyElim c
  · exact isEmptyElim a
  · exact ⟨q, rfl⟩

/-- A choice on the circles is told by its exponents. -/
theorem loopExponent_injective :
    Function.Injective (loopExponent n : (minimalMarking X).Index n → _) := by
  intro μ μ' h
  funext r
  obtain ⟨q, rfl⟩ := exists_eq_circle_minimal r
  have := DFunLike.congr_fun h ((minimalMarking X).marklessLoops.get q)
  rw [loopExponent_get, loopExponent_get] at this
  exact Fin.ext this

/-- Every tuple of exponents below `n` is that of a choice. -/
theorem exists_loopExponent_eq (e : Fin X.1.loops →₀ ℕ) (he : ∀ l, e l < n) :
    ∃ μ : (minimalMarking X).Index n, loopExponent n μ = e := by
  refine ⟨fun r => match r with
    | .inl c => isEmptyElim c
    | .inr (.inl a) => isEmptyElim a
    | .inr (.inr q) => ⟨e ((minimalMarking X).marklessLoops.get q), he _⟩, Finsupp.ext fun l => ?_⟩
  obtain ⟨q, rfl⟩ := get_marklessLoops_bijective.2 l
  rw [loopExponent_get]

/-- The degrees of a choice on the circles. -/
theorem degrees_minimal_crossingless (μ : (minimalMarking X).Index n) :
    pieceParity ((minimalMarking X).tensorProduct n) ((minimalMarking X).indexEquiv n μ) =
        (X.1.loops : ZMod 2) ∧
      ((minimalMarking X).indexEquiv n μ).1 = 0 ∧
      pieceDeg ((minimalMarking X).tensorProduct n) ((minimalMarking X).indexEquiv n μ) =
        X.1.loops * (1 - (n : ℤ)) + 2 * ((loopExponent n μ).degree : ℕ) := by
  obtain ⟨hp, hh, hd⟩ := (minimalMarking X).degrees_indexEquiv n μ
  have hsum : ∀ {A : Type} [AddCommMonoid A] (F : (minimalMarking X).Position → A),
      (∑ r, F r) = ∑ q, F (.inr (.inr q)) := fun F => by
    simp [Fintype.sum_sum_type]
  have hlen : (minimalMarking X).marklessLoops.length = X.1.loops :=
    Marking.length_marklessLoops_minimal _
  rw [hsum] at hp hh hd
  refine ⟨hp.trans ?_, hh.trans (Finset.sum_eq_zero fun q _ => rfl), hd.trans ?_⟩
  · simp [genParity, hlen]
  · have hk : (loopExponent n μ).degree = ∑ q, ((show Fin n from μ (.inr (.inr q))) : ℕ) := by
      simp [loopExponent]
    simp only [genDeg, hk, Nat.cast_sum, Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hlen, mul_one]
    ring

/-- The coefficient of a chain of circles is a number. -/
instance isEmpty_markVar_minimal : IsEmpty (minimalMarking X).MarkVar := by
  refine ⟨fun x => ?_⟩
  obtain ⟨l, r, -⟩ := (minimalMarking X).exists_eq_loopMark x
  exact r.elim0

/-- A multiple of a basis element has its tridegree. -/
theorem HasTridegree.single_of_ne_zero {ε : ZMod 2} {i j : ℤ} {h : (minimalMarking X).Chain n}
    (ht : (minimalMarking X).HasTridegree n ε i j h) {μ : (minimalMarking X).Index n}
    (hμ : h μ ≠ 0) : (minimalMarking X).HasTridegree n ε i j (Finsupp.single μ 1) := by
  classical
  intro γ a ha
  rw [Finsupp.single_apply] at ha
  split_ifs at ha with e
  · subst e
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hμ
    rw [Subsingleton.elim a d]
    exact ht μ d (mem_support_iff.2 hd)
  · simp at ha

/-- The tridegree of a basis element of circles. -/
theorem hasTridegree_single_crossingless (μ : (minimalMarking X).Index n) :
    (minimalMarking X).HasTridegree n (X.1.loops : ZMod 2) 0
      (X.1.loops * (1 - (n : ℤ)) + 2 * ((loopExponent n μ).degree : ℕ))
      (Finsupp.single μ 1) := by
  classical
  intro γ a ha
  rw [Finsupp.single_apply] at ha
  split_ifs at ha with e
  · subst e
    obtain ⟨hp, hh, hd⟩ := degrees_minimal_crossingless μ
    obtain rfl : a = 0 := Subsingleton.elim _ _
    exact ⟨hp, hh, by rw [map_zero, Nat.cast_zero, mul_zero, add_zero]; exact hd⟩
  · simp at ha

/-- Circles have no differential of the factorizations. -/
theorem factorDifferential_minimal_crossingless (h : (minimalMarking X).Chain n) :
    (minimalMarking X).factorDifferential n h = 0 := by
  classical
  refine Finsupp.ext fun γ => ?_
  rw [factorDifferential_apply, Finsupp.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  obtain ⟨q, rfl⟩ := exists_eq_circle_minimal r
  simp [dEntry]

/-- Without crossings there is no differential of the complex. -/
theorem edgeDifferential_of_isEmpty (m : LinkMarking X) (v : m.Chain n) :
    m.edgeDifferential n v = 0 := by
  classical
  refine Finsupp.ext fun γ => ?_
  rw [edgeDifferential_apply, Finsupp.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rcases r with c | r
  · exact isEmptyElim c
  · simp [eEntry]

/-- A basis element of circles is a cycle. -/
theorem isCycle_single {ε : ZMod 2} {i j : ℤ} {μ : (minimalMarking X).Index n}
    (ht : (minimalMarking X).HasTridegree n ε i j (Finsupp.single μ 1)) :
    (minimalMarking X).IsCycle n ε i j (Finsupp.single μ 1) :=
  ⟨ht, factorDifferential_minimal_crossingless _,
    by rw [edgeDifferential_of_isEmpty]; exact zero_mem _⟩

/-- A chain of circles of zero class is zero. -/
theorem eq_zero_of_represents_zero_crossingless {ε : ZMod 2} {j : ℤ}
    {h : (minimalMarking X).Chain n} (hr : Represents n X ε 0 j h 0) : h = 0 := by
  have hdeg : ∀ v : (minimalMarking X).Chain n, (minimalMarking X).IsInDegree n 0 v :=
    fun v γ _ => (degrees_minimal_crossingless γ).2.1
  obtain ⟨hx, c, hc, hc'⟩ := hr
  have hneg : ∀ y : (linkTerm n X (-1)).Gen →₀ ℚ, y = 0 := fun y => by
    obtain ⟨u, hu, rfl⟩ := (linkCoordinates_bijOn n X (-1)).2.2 (Set.mem_univ y)
    have e : (minimalMarking X).element n (-1) u = (minimalMarking X).element n (-1) 0 := by
      rw [(hdeg u).element_eq_zero _ _ (by decide), element_zero]
    refine Eq.trans ?_ (linkCoordinates_zero n X (-1))
    unfold linkCoordinates
    rw [e]
  have hK : (linkComplex n X.1 X.2 ε j).d (-1) 0 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    obtain ⟨x, rfl⟩ := (linkTerm n X (-1)).cohomologyClass_surjective ε j a
    obtain rfl : x = 0 := Subtype.ext (hneg x.1)
    exact (congrArg ((linkComplex n X.1 X.2 ε j).d (-1) 0).hom (map_zero _)).trans (map_zero _)
  have := (linkComplex n X.1 X.2 ε j).isIso_homologyπ (-1) 0 (by simp) hK
  have hc0 : c = 0 := (ModuleCat.mono_iff_injective _).1
    (inferInstanceAs (CategoryTheory.Mono ((linkComplex n X.1 X.2 ε j).homologyπ 0)))
    ((DiscMatching.parityInclusion_injective ε 0 j (hc'.trans (map_zero _).symm)).trans
      (map_zero _).symm)
  rw [hc0, map_zero] at hc
  obtain ⟨y, hy⟩ :=
    (MatrixFactorization.GradedFactorization.cohomologyClass_eq_zero_iff _ _ _ _).1 hc.symm
  obtain ⟨u, -, rfl⟩ := (linkCoordinates_bijOn n X 0).2.2 (Set.mem_univ y)
  refine (linkCoordinates_bijOn n X 0).2.1 (hdeg h) (hdeg 0) ?_
  exact hy.symm.trans ((linkCoordinates_factorDifferential (n := n) (X := X) 0 u).symm.trans
    (congrArg (linkCoordinates n X 0) (factorDifferential_minimal_crossingless u)))

variable (m : LinkMarking X) (hm : ∀ l, 0 < m.loopMarks l)

open Classical in
/-- The arcs that close the circles. -/
def closingArcs : Finset (Fin m.linkArcs.length) :=
  Finset.univ.filter m.IsClosingArc

omit [IsEmpty X.1.Crossing] in
open Classical in
include hm in
/-- One arc closes each circle. -/
theorem card_closingArcs : m.closingArcs.card = X.1.loops :=
  card_isClosingArc hm

/-- Two closing arcs of one circle are one. -/
theorem eq_of_mem_closingArcs {a b : Fin m.linkArcs.length} (ha : a ∈ m.closingArcs)
    (hb : b ∈ m.closingArcs) (h : m.arcLoop a = m.arcLoop b) : a = b := by
  simp only [closingArcs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  obtain ⟨l, f, z, -, hz, e⟩ := ha
  obtain ⟨l', f', z', -, hz', e'⟩ := hb
  have hl : m.arcLoop a = l := congrArg (fun p : m.MarkVar × m.MarkVar => m.markLoop p.1) e
  have hl' : m.arcLoop b = l' := congrArg (fun p : m.MarkVar × m.MarkVar => m.markLoop p.1) e'
  obtain rfl : l = l' := hl.symm.trans (h.trans hl')
  obtain rfl : z = z' := Fin.ext (by omega)
  exact m.get_fst_injective ((congrArg Prod.fst e).trans (congrArg Prod.fst e').symm)

/-- The coefficients of a chain with the marks erased. -/
theorem forget_apply_crossingless (v : m.Chain n) (μ : (minimalMarking X).Index n) :
    m.forget n v μ = MvPolynomial.C
      (MvPolynomial.coeff (loopExponent n μ)
        (rename m.markLoop (v (m.onesIndex hm m.closingArcs)))) := by
  classical
  have hs : m.survivor n hm μ = m.onesIndex hm m.closingArcs := funext fun r => by
    rcases r with c | a | q
    · exact isEmptyElim c
    · show (if m.IsClosingArc a then 1 else 0 : Fin 2) = if _ then 1 else 0
      simp [closingArcs]
    · exact (isEmpty_marklessLoops hm).elim q
  have hc : (m.collapse : MvPolynomial m.MarkVar ℚ →ₐ[ℚ] _) =
      (mapAlgHom (Algebra.ofId ℚ (MvPolynomial (minimalMarking X).MarkVar ℚ))).comp
        (rename m.markLoop) := MvPolynomial.algHom_ext fun x => by
    obtain ⟨l, r, rfl⟩ := m.exists_eq_loopMark x
    simp [collapse, Marking.loopMark]
    rfl
  rw [forget_apply hm, hs, hc, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  rfl

/-- Without crossings a cycle of the factorizations is a cycle. -/
theorem isCycle_of_isEmpty {ε : ZMod 2} {i j : ℤ} {v : m.Chain n}
    (ht : m.HasTridegree n ε i j v) (hd : m.factorDifferential n v = 0) :
    m.IsCycle n ε i j v :=
  ⟨ht, hd, by rw [edgeDifferential_of_isEmpty]; exact zero_mem _⟩

omit [IsEmpty X.1.Crossing] in
/-- A multiple by a power of a mark. -/
theorem HasTridegree.pow_smul {ε : ZMod 2} {i j : ℤ} {v : m.Chain n}
    (hv : m.HasTridegree n ε i j v) (x : m.MarkVar) (k : ℕ) :
    m.HasTridegree n ε i (j + 2 * (k : ℤ))
      ((MvPolynomial.X x ^ k : MvPolynomial m.MarkVar ℚ) • v) := by
  classical
  intro γ a ha
  rw [Finsupp.smul_apply, smul_eq_mul, X_pow_eq_monomial] at ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ ha)
  obtain rfl : b = Finsupp.single x k := Finset.mem_singleton.1 (support_monomial_subset hb)
  obtain ⟨h₁, h₂, h₃⟩ := hv γ c hc
  refine ⟨h₁, h₂, ?_⟩
  rw [map_add, Finsupp.degree_single, Nat.cast_add, mul_add]
  linarith

end KhovanovRozansky.LinkMarking

end
