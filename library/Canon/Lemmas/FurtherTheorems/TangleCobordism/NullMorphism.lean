import Canon.Lemmas.FurtherTheorems.TangleCobordism.Degrees
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Duality
import Canon.Lemmas.FurtherTheorems.TangleCobordism.GradedChains
import Canon.Lemmas.KhovanovRozansky.InducedMap

/-!
# Morphisms that vanish on the homology of closed diagrams

A morphism between the complexes of two marked tangle diagrams extends to the diagrams closed by the
mirror image of the first one.  If the extension is zero on link homology, the morphism is zero in
the homotopy category.

## Main results

* `FurtherTheorems.TangleCobordism.IsMorphism.isNullMorphism`.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {D D₀ D₁ D₂ : MarkedCode ε}

theorem isHomogeneous_iff {p : ZMod 2} {h q : ℤ} {f : D₀.Chain n →ₗ[ℚ] D₁.Chain n} :
    IsHomogeneous n p h q f ↔ ∀ s v, HasDegreeIn (monomialBasis D₀ n) (monomialDegree D₀ n) s v →
      HasDegreeIn (monomialBasis D₁ n) (monomialDegree D₁ n) (s + (p, h, q)) (f v) :=
  ⟨fun H _ v hv => hasTridegree_iff_hasDegreeIn.1 (H _ _ _ v (hasTridegree_iff_hasDegreeIn.2 hv)),
    fun H _ _ _ v hv => hasTridegree_iff_hasDegreeIn.2 (H _ v (hasTridegree_iff_hasDegreeIn.1 hv))⟩

theorem gradingChain_map {p : ZMod 2} {h q : ℤ} {f : D₀.Chain n →ₗ[ℚ] D₁.Chain n}
    (hf : IsHomogeneous n p h q f) (ρ : ZMod 2 × ZMod 2) (v : D₀.Chain n) :
    gradingChain ρ (f v) = paritySign (koszul ρ (p, h)) • f (gradingChain ρ v) := by
  rw [map_gradingChain hf, smul_smul, paritySign_mul_self, one_smul]

theorem isHomogeneous_factorDifferential :
    IsHomogeneous n 1 0 (n + 1) ((D.factorDifferential n).restrictScalars ℚ) := fun e i j v hv => by
  rw [add_zero]
  exact hasTridegree_factorDifferential hv

theorem isHomogeneous_edgeDifferential :
    IsHomogeneous n 0 1 0 ((D.edgeDifferential n).restrictScalars ℚ) := fun e i j v hv => by
  rw [add_zero, add_zero]
  exact hasTridegree_edgeDifferential hv

/-- The product with a variable. -/
def mulVariable (n : ℕ) (D : MarkedCode ε) (x : D.Mark) : D.Chain n →ₗ[ℚ] D.Chain n :=
  (LinearMap.lsmul (MvPolynomial D.Mark ℚ) (D.Chain n) (MvPolynomial.X x)).restrictScalars ℚ

theorem isHomogeneous_mulVariable (x : D.Mark) : IsHomogeneous n 0 0 2 (mulVariable n D x) :=
  fun e i j v hv => by
    rw [add_zero, add_zero]
    intro γ u hu
    classical
    have hu' : u ∈ ((MvPolynomial.X x : MvPolynomial D.Mark ℚ) * v γ).support := hu
    rw [mul_comm, MvPolynomial.support_mul_X, Finset.mem_map] at hu'
    obtain ⟨w, hw, rfl⟩ := hu'
    obtain ⟨h₁, h₂, h₃⟩ := hv γ w hw
    refine ⟨h₁, h₂, ?_⟩
    rw [addRightEmbedding_apply, map_add, Finsupp.degree_single]
    push_cast
    linarith

/-- The part of a map of chains in one degree. -/
def chainPart (p : ZMod 2) (h q : ℤ) (f : D₀.Chain n →ₗ[ℚ] D₁.Chain n) :
    D₀.Chain n →ₗ[ℚ] D₁.Chain n :=
  mapPart (monomialBasis D₀ n) (monomialDegree D₀ n) (monomialBasis D₁ n) (monomialDegree D₁ n)
    (p, h, q) f

variable {p p' r : ZMod 2} {h q h' q' s t : ℤ}

theorem isHomogeneous_chainPart (f : D₀.Chain n →ₗ[ℚ] D₁.Chain n) :
    IsHomogeneous n p h q (chainPart p h q f) :=
  isHomogeneous_iff.2 fun _ _ hv => hv.mapPart _ _

theorem chainPart_eq_self {f : D₀.Chain n →ₗ[ℚ] D₁.Chain n} (hf : IsHomogeneous n p h q f) :
    chainPart p h q f = f := mapPart_eq_self (isHomogeneous_iff.1 hf)

theorem chainPart_comp_left {g : D₁.Chain n →ₗ[ℚ] D₂.Chain n} (hg : IsHomogeneous n p' h' q' g)
    (f : D₀.Chain n →ₗ[ℚ] D₁.Chain n) (hp : p + p' = r) (hh : h + h' = s) (hq : q + q' = t) :
    chainPart r s t (g ∘ₗ f) = g ∘ₗ chainPart p h q f := by
  subst hp hh hq
  exact mapPart_comp_left (t := (p, h, q)) (isHomogeneous_iff.1 hg) f

theorem chainPart_comp_right {g : D₀.Chain n →ₗ[ℚ] D₁.Chain n} (hg : IsHomogeneous n p' h' q' g)
    (f : D₁.Chain n →ₗ[ℚ] D₂.Chain n) (hp : p' + p = r) (hh : h' + h = s) (hq : q' + q = t) :
    chainPart r s t (f ∘ₗ g) = chainPart p h q f ∘ₗ g := by
  subst hp hh hq
  exact mapPart_comp_right (t := (p, h, q)) (isHomogeneous_iff.1 hg) f

theorem IsEndLinear.chainPart {f : D₀.Chain n →ₗ[ℚ] D₁.Chain n} (hf : IsEndLinear f) :
    IsEndLinear (chainPart p h q f) := fun i v => by
  have e : f ∘ₗ mulVariable n D₀ (D₀.marking.boundaryMark D₀.orientation i) =
      mulVariable n D₁ (D₁.marking.boundaryMark D₁.orientation i) ∘ₗ f := LinearMap.ext (hf i)
  have := (chainPart_comp_right (isHomogeneous_mulVariable _) f (add_comm _ _) (add_comm _ _)
    (add_comm _ _)).symm.trans
      ((congrArg (TangleCobordism.chainPart (p + 0) (h + 0) (q + 2)) e).trans
        (chainPart_comp_left (isHomogeneous_mulVariable _) f rfl rfl rfl))
  exact LinearMap.congr_fun this v

theorem chainPart_add (f g : D₀.Chain n →ₗ[ℚ] D₁.Chain n) :
    chainPart p h q (f + g) = chainPart p h q f + chainPart p h q g := mapPart_add _ f g

theorem chainPart_smul (r : ℤ) (f : D₀.Chain n →ₗ[ℚ] D₁.Chain n) :
    chainPart p h q (r • f) = r • chainPart p h q f := mapPart_smul _ r f

/-- A null-homotopy of a map of one degree may be taken in one degree. -/
theorem isNullMorphism_of_exists {f : D₀.Chain n →ₗ[ℚ] D₁.Chain n} (hf : IsHomogeneous n p 0 q f)
    {η K : D₀.Chain n →ₗ[ℚ] D₁.Chain n} (hη : IsEndLinear η) (hK : IsEndLinear K)
    (h₁ : ∀ v, D₁.factorDifferential n (η v) = paritySign p • η (D₀.factorDifferential n v))
    (h₂ : ∀ v, f v = D₁.edgeDifferential n (η v) + η (D₀.edgeDifferential n v) +
      (D₁.factorDifferential n (K v) + paritySign p • K (D₀.factorDifferential n v))) :
    IsNullMorphism p q f := by
  let d₀ := (D₀.factorDifferential n).restrictScalars ℚ
  let d₁ := (D₁.factorDifferential n).restrictScalars ℚ
  let δ₀ := (D₀.edgeDifferential n).restrictScalars ℚ
  let δ₁ := (D₁.edgeDifferential n).restrictScalars ℚ
  have two : p + 1 + 1 = p := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  refine ⟨chainPart p (-1) q η, chainPart (p + 1) 0 (q - (n + 1)) K, hη.chainPart,
    isHomogeneous_chainPart _, fun v => ?_, hK.chainPart, isHomogeneous_chainPart _, fun v => ?_⟩
  · have e : d₁ ∘ₗ η = paritySign p • η ∘ₗ d₀ := LinearMap.ext h₁
    have e₁ := chainPart_comp_left (p := p) (h := -1) (q := q) isHomogeneous_factorDifferential η
      rfl rfl rfl
    have e₂ := chainPart_comp_right (p := p) (h := -1) (q := q) isHomogeneous_factorDifferential η
      (add_comm _ _) (add_comm _ _) (add_comm _ _)
    have e₃ := congrArg (chainPart (p + 1) (-1 + 0) (q + (n + 1))) e
    rw [chainPart_smul] at e₃
    exact LinearMap.congr_fun (e₁.symm.trans (e₃.trans (congrArg (paritySign p • ·) e₂))) v
  · have e : f = δ₁ ∘ₗ η + η ∘ₗ δ₀ + (d₁ ∘ₗ K + paritySign p • K ∘ₗ d₀) := LinearMap.ext h₂
    have e₁ := chainPart_comp_left (p := p) (h := -1) (q := q) isHomogeneous_edgeDifferential η
      (add_zero p) (neg_add_cancel 1) (add_zero q)
    have e₂ := chainPart_comp_right (p := p) (h := -1) (q := q) isHomogeneous_edgeDifferential η
      (zero_add p) (add_neg_cancel 1) (zero_add q)
    have e₃ := chainPart_comp_left (p := p + 1) (h := 0) (q := q - (n + 1))
      isHomogeneous_factorDifferential K two (add_zero 0) (sub_add_cancel q _)
    have e₄ := chainPart_comp_right (p := p + 1) (h := 0) (q := q - (n + 1))
      isHomogeneous_factorDifferential K ((add_comm _ _).trans two) (add_zero 0)
      (add_sub_cancel _ q)
    have e₅ := (chainPart_eq_self hf).symm.trans (congrArg (chainPart p 0 q) e)
    rw [chainPart_add, chainPart_add, chainPart_add, chainPart_smul] at e₅
    refine (LinearMap.congr_fun e₅ v).trans ?_
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (LinearMap.congr_fun e₁ v)
      (LinearMap.congr_fun e₂ v)) (congrArg₂ (· + ·) (LinearMap.congr_fun e₃ v)
        (congrArg (paritySign p • ·) (LinearMap.congr_fun e₄ v)))

section cycles

variable {X : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}

/-- The parts of a cycle are cycles. -/
theorem isCycle_tridegreePart {v : m.Chain n} (h₁ : m.factorDifferential n v = 0)
    (h₂ : m.edgeDifferential n v ∈ LinearMap.range (m.factorDifferential n)) (e : ZMod 2)
    (i j : ℤ) :
    m.IsCycle n e i j (m.tridegreePart n (e, i, j) v) := by
  obtain ⟨y, hy⟩ := h₂
  refine ⟨hasTridegree_tridegreePart e i j v, ?_,
    m.tridegreePart n (e - 1, i + 1, j - (n + 1)) y, ?_⟩
  · rw [LinkMarking.factorDifferential_tridegreePart, h₁, map_zero]
  · have h := tridegreePart_map ((m.edgeDifferential n).restrictScalars ℚ) 0 1 0
      (fun ε i j v h => by rw [add_zero, add_zero]; exact h.edgeDifferential) (e, i, j) v
    rw [LinkMarking.factorDifferential_tridegreePart, hy]
    refine Eq.trans ?_ h
    refine congrArg (fun t => m.tridegreePart n t (m.edgeDifferential n v)) ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (sub_add_cancel e 1).trans (add_zero e).symm
    · exact add_zero (i + 1)
    · exact (sub_add_cancel j _).trans (add_zero j).symm

end cycles

section closures

variable {X X' : Σ P : Diagram.PD, P.Orientation} {m₀ : LinkMarking X} {m₁ : LinkMarking X'}

/-- **Duality.**  A morphism of the complexes of two marked tangle diagrams is zero in the homotopy
category when it induces zero on the homology of the links that arise from the two diagrams by the
mirror image of the first one outside. -/
theorem IsMorphism.isNullMorphism {c₀ : ClosureDatum D₀ D₀ m₀} {c₁ : ClosureDatum D₀ D₁ m₁}
    (hm : ∀ l, 0 < m₁.loopMarks l) {f : D₀.Chain n →ₗ[ℚ] D₁.Chain n} (hf : IsMorphism p q f)
    {F : m₀.Chain n →ₗ[ℚ] m₁.Chain n} (h : c₀.Extends c₁ f F) (hF : m₀.IsChainMap n m₁ p 0 q F)
    (H : ∀ e i j v, m₀.IsCycle n e i j v →
      Represents n X' (e + p) i (j + q) (m₁.forget n (F v)) 0) : IsNullMorphism p q f := by
  have H' : ∀ v, m₀.factorDifferential n v = 0 →
      m₀.edgeDifferential n v ∈ LinearMap.range (m₀.factorDifferential n) →
      ∃ x z, m₁.factorDifferential n z = 0 ∧
        F v = m₁.factorDifferential n x + m₁.edgeDifferential n z := fun v h₁ h₂ => by
    obtain ⟨T, hT⟩ := exists_sum_tridegreePart v
    choose x z _ hz hxz using fun t : ZMod 2 × ℤ × ℤ =>
      exists_eq_of_represents_zero hm (DiscMatching.isCycle_map (L := ⟨m₀, m₁, ⊥, ⊥⟩) hF
        (isCycle_tridegreePart h₁ h₂ t.1 t.2.1 t.2.2))
        (H _ _ _ _ (isCycle_tridegreePart h₁ h₂ _ _ _))
    refine ⟨∑ t ∈ T, x t, ∑ t ∈ T, z t, ?_, ?_⟩
    · rw [map_sum]
      exact Finset.sum_eq_zero fun t _ => hz t
    · conv_lhs => rw [← hT]
      rw [map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => hxz t
  have hτ : paritySign p * paritySign p = 1 := paritySign_mul_self p
  let S := MvPolynomial (Fin a ⊕ Fin b) ℚ
  let : Algebra S (MvPolynomial D₀.Mark ℚ) :=
    (MvPolynomial.rename (D₀.marking.boundaryMark D₀.orientation) :
      S →ₐ[ℚ] MvPolynomial D₀.Mark ℚ).toRingHom.toAlgebra
  let : Algebra S (MvPolynomial D₁.Mark ℚ) :=
    (MvPolynomial.rename (D₁.marking.boundaryMark D₁.orientation) :
      S →ₐ[ℚ] MvPolynomial D₁.Mark ℚ).toRingHom.toAlgebra
  have e₀ : ∀ (p : S) (v : D₀.Chain n),
      p • v = (MvPolynomial.rename (D₀.marking.boundaryMark D₀.orientation) p :
        MvPolynomial D₀.Mark ℚ) • v := fun p v =>
    (algebraMap_smul (MvPolynomial D₀.Mark ℚ) p v).symm
  have e₁ : ∀ (p : S) (v : D₁.Chain n),
      p • v = (MvPolynomial.rename (D₁.marking.boundaryMark D₁.orientation) p :
        MvPolynomial D₁.Mark ℚ) • v := fun p v =>
    (algebraMap_smul (MvPolynomial D₁.Mark ℚ) p v).symm
  let f' : D₀.Chain n →ₗ[S] D₁.Chain n :=
    { toFun := f, map_add' := map_add f, map_smul' := fun p v => by
        rw [e₀, e₁, RingHom.id_apply, hf.linear.map_rename_smul] }
  obtain ⟨η, K, h₁, h₂⟩ := exists_nullHomotopy_of_algebra (f' := f') (fun _ => rfl) (fun _ => rfl)
    hτ (fun _ => rfl) (fun v => by
      show f (D₀.factorDifferential n v) = paritySign p • D₁.factorDifferential n (f v)
      rw [hf.factor, smul_smul, hτ, one_smul]) (fun v => by
      refine (gradingChain_map hf.homogeneous (1, 0) v).trans ?_
      rw [show koszul (1, 0) (p, ((0 : ℤ) : ZMod 2)) = p by simp [koszul]]
      rfl) (fun v => by
      refine (gradingChain_map hf.homogeneous (0, 1) v).trans ?_
      rw [show koszul (0, 1) (p, ((0 : ℤ) : ZMod 2)) = 0 by simp [koszul]]
      exact one_smul ℤ _) h H'
  have lin : ∀ g : D₀.Chain n →ₗ[S] D₁.Chain n, IsEndLinear g.toAddMonoidHom.toRatLinearMap :=
    fun g i v => by
      have := map_smul g (MvPolynomial.X i : S) v
      rw [e₀, e₁, MvPolynomial.rename_X, MvPolynomial.rename_X] at this
      exact this
  refine isNullMorphism_of_exists hf.homogeneous (lin η) (lin K) (fun v => ?_) h₂
  have := h₁ v
  show D₁.factorDifferential n (η v) = paritySign p • η (D₀.factorDifferential n v)
  rw [this, smul_smul, hτ, one_smul]

end closures

end FurtherTheorems.TangleCobordism
