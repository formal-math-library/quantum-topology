/-
Roots of a product of two copies of `gl₂` and forms with a different weight on each factor.
-/
import Canon.Lemmas.Lie.RootModels
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# A Lie algebra with two simple ideals: `gl₂ × gl₂`

The product of two copies of the rational two by two matrices, with the commutator as bracket,
has the pairs of diagonal matrices as a splitting Cartan subalgebra.  Its roots are the
differences of the diagonal entries of either factor and their negatives, and the pairs `(0, x)`
with `x` of trace zero are a simple ideal with the two roots of the second factor.  The form
`tr (x₁ y₁) + c tr (x₂ y₂)` is symmetric and invariant, and pairs the diagonal pairs
`(diag (1, -1), 0)` and `(0, c⁻¹ diag (1, -1))` to the two positive roots.
-/

namespace LieSubalgebra

attribute [local instance] LieRing.ofAssociativeRing

/-- The pairs of diagonal matrices in the product of two copies of `gl₂`. -/
def diagGl2Sq : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {x | (x.1 0 1 = 0 ∧ x.1 1 0 = 0) ∧ (x.2 0 1 = 0 ∧ x.2 1 0 = 0)}
  add_mem' := by
    rintro x y ⟨⟨h1, h2⟩, h3, h4⟩ ⟨⟨k1, k2⟩, k3, k4⟩
    exact ⟨⟨by simp [h1, k1], by simp [h2, k2]⟩, by simp [h3, k3], by simp [h4, k4]⟩
  zero_mem' := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  smul_mem' := by
    rintro c x ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by simp [h1], by simp [h2]⟩, by simp [h3], by simp [h4]⟩
  lie_mem' := by
    rintro x y ⟨⟨h1, h2⟩, h3, h4⟩ ⟨⟨k1, k2⟩, k3, k4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4, k1, k2, k3, k4]

/-- The form `tr (x₁ y₁) + c tr (x₂ y₂)` on the product of two copies of `gl₂`. -/
def weightedTraceGl2Sq (c : ℚ) :
    LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) :=
  ((LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)).compr₂
      (Matrix.traceLinearMap (Fin 2) ℚ ℚ)).compl₁₂ (LinearMap.fst ℚ _ _) (LinearMap.fst ℚ _ _) +
    c • ((LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)).compr₂
      (Matrix.traceLinearMap (Fin 2) ℚ ℚ)).compl₁₂ (LinearMap.snd ℚ _ _) (LinearMap.snd ℚ _ _)

/-- The root `h ↦ h₁ 0 0 - h₁ 1 1` of the first factor. -/
def rootFstGl2Sq : Module.Dual ℚ diagGl2Sq :=
  (Matrix.entryLinearMap ℚ ℚ 0 0 - Matrix.entryLinearMap ℚ ℚ 1 1) ∘ₗ
    LinearMap.fst ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ) ∘ₗ
      diagGl2Sq.toSubmodule.subtype

/-- The root `h ↦ h₂ 0 0 - h₂ 1 1` of the second factor. -/
def rootSndGl2Sq : Module.Dual ℚ diagGl2Sq :=
  (Matrix.entryLinearMap ℚ ℚ 0 0 - Matrix.entryLinearMap ℚ ℚ 1 1) ∘ₗ
    LinearMap.snd ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ) ∘ₗ
      diagGl2Sq.toSubmodule.subtype

theorem rootFstGl2Sq_apply (h : diagGl2Sq) : rootFstGl2Sq h = h.1.1 0 0 - h.1.1 1 1 :=
  rfl

theorem rootSndGl2Sq_apply (h : diagGl2Sq) : rootSndGl2Sq h = h.1.2 0 0 - h.1.2 1 1 :=
  rfl

theorem lie_fst (x y : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) :
    ⁅x, y⁆.1 = ⁅x.1, y.1⁆ :=
  rfl

theorem lie_snd (x y : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) :
    ⁅x, y⁆.2 = ⁅x.2, y.2⁆ :=
  rfl

theorem weightedTraceGl2Sq_apply (c : ℚ)
    (x y : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) :
    weightedTraceGl2Sq c x y =
      Matrix.trace (x.1 * y.1) + c * Matrix.trace (x.2 * y.2) :=
  rfl

theorem trace_mul_two (x y : Matrix (Fin 2) (Fin 2) ℚ) :
    Matrix.trace (x * y) =
      x 0 0 * y 0 0 + x 0 1 * y 1 0 + (x 1 0 * y 0 1 + x 1 1 * y 1 1) := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

theorem isSymm_weightedTraceGl2Sq (c : ℚ) : (weightedTraceGl2Sq c).IsSymm :=
  ⟨fun x y => by
    rw [weightedTraceGl2Sq_apply, weightedTraceGl2Sq_apply, Matrix.trace_mul_comm x.1,
      Matrix.trace_mul_comm x.2]⟩

theorem lieInvariant_weightedTraceGl2Sq (c : ℚ) :
    (weightedTraceGl2Sq c).lieInvariant
      (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) := by
  intro x y z
  rw [weightedTraceGl2Sq_apply, weightedTraceGl2Sq_apply]
  simp [Ring.lie_def, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The pairs of diagonal matrices are a Cartan subalgebra. -/
theorem isCartanSubalgebra_diagGl2Sq : diagGl2Sq.IsCartanSubalgebra := by
  have hab : IsLieAbelian diagGl2Sq := ⟨fun h k => by
    apply Subtype.ext
    change ⁅h.1, k.1⁆ = 0
    refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2,
        k.2.1.1, k.2.1.2, k.2.2.1, k.2.2.2] <;>
      ring⟩
  refine ⟨inferInstance, le_antisymm (fun x hx => ?_) diagGl2Sq.le_normalizer⟩
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  have h1 := hx (!![1, 0; 0, 0], !![1, 0; 0, 0]) (by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp)
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := h1
  rw [lie_fst, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two] at e1 e2
  rw [lie_snd, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two] at e3 e4
  simp at e1 e2 e3 e4
  exact ⟨⟨e1, e2⟩, e3, e4⟩

/-- The pairs of diagonal matrices act by diagonalisable endomorphisms. -/
theorem isTriangularizable_diagGl2Sq : LieModule.IsTriangularizable ℚ diagGl2Sq
    (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨fun h => ?_⟩
  have key : ∀ (φ : ℚ) (v : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ),
      ⁅h.1, v⁆ = φ • v → v ∈ ⨆ φ, (LieModule.toEnd ℚ diagGl2Sq
        (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) h).maxGenEigenspace φ := by
    intro φ v hv
    refine Submodule.mem_iSup_of_mem φ ?_
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      LieModule.toEnd_apply_apply, sub_eq_zero]
    exact hv
  have hlie : ∀ (g : Matrix (Fin 2) (Fin 2) ℚ), (g 0 1 = 0 ∧ g 1 0 = 0) → ∀ i j : Fin 2,
      ∀ t : ℚ, ⁅g, Matrix.single i j t⁆ = (g i i - g j j) • Matrix.single i j t := by
    intro g hg i j t
    ext a b
    rw [lie_apply_of_diag (apply_eq_zero_of_ne_two hg), Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    split_ifs with hab
    · rw [hab.1, hab.2]
    · rw [mul_zero, mul_zero]
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  have e : (a, b) = LinearMap.inl ℚ _ (Matrix (Fin 2) (Fin 2) ℚ) a +
      LinearMap.inr ℚ (Matrix (Fin 2) (Fin 2) ℚ) _ b := by
    simp
  rw [e, Matrix.matrix_eq_sum_single a, Matrix.matrix_eq_sum_single b]
  simp only [map_sum]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_)
    (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_)
  · refine key (h.1.1 i i - h.1.1 j j) _ (Prod.ext ?_ ?_)
    · exact hlie _ h.2.1 i j _
    · change ⁅h.1.2, (0 : Matrix (Fin 2) (Fin 2) ℚ)⁆ = (h.1.1 i i - h.1.1 j j) • 0
      rw [lie_zero, smul_zero]
  · refine key (h.1.2 i i - h.1.2 j j) _ (Prod.ext ?_ ?_)
    · change ⁅h.1.1, (0 : Matrix (Fin 2) (Fin 2) ℚ)⁆ = (h.1.2 i i - h.1.2 j j) • 0
      rw [lie_zero, smul_zero]
    · exact hlie _ h.2.2 i j _

/-- A root of an ideal of `gl₂ × gl₂` is, up to sign, the root of the second factor, or it is
that of the first factor and the ideal has a member whose first component is not zero. -/
theorem eq_or_eq_of_isRootOf_gl2Sq
    (I : LieIdeal ℚ (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ))
    {β : Module.Dual ℚ diagGl2Sq} (hβ : diagGl2Sq.IsRootOf I β) :
    ((β = rootFstGl2Sq ∨ β = -rootFstGl2Sq) ∧ ∃ x ∈ I, x.1 ≠ 0) ∨
      (β = rootSndGl2Sq ∨ β = -rootSndGl2Sq) := by
  obtain ⟨hβ0, x, hxI, hx0, hr⟩ := hβ
  have keyFst : ∀ i j, x.1 i j ≠ 0 → β = rootFstGl2Sq ∨ β = -rootFstGl2Sq := by
    intro i j hij
    have e : ∀ h : diagGl2Sq, β h = h.1.1 i i - h.1.1 j j := fun h => by
      have e := congrFun (congrFun (congrArg Prod.fst (hr h)) i) j
      rw [lie_fst, lie_apply_of_diag (apply_eq_zero_of_ne_two h.2.1)] at e
      exact (mul_right_cancel₀ hij e).symm
    fin_cases i <;> fin_cases j
    · exact absurd (LinearMap.ext fun h => by simp [e h]) hβ0
    · exact Or.inl (LinearMap.ext fun h => by rw [e h, rootFstGl2Sq_apply]; rfl)
    · exact Or.inr (LinearMap.ext fun h => by
        rw [e h, LinearMap.neg_apply, rootFstGl2Sq_apply, neg_sub]
        rfl)
    · exact absurd (LinearMap.ext fun h => by simp [e h]) hβ0
  have keySnd : ∀ i j, x.2 i j ≠ 0 → β = rootSndGl2Sq ∨ β = -rootSndGl2Sq := by
    intro i j hij
    have e : ∀ h : diagGl2Sq, β h = h.1.2 i i - h.1.2 j j := fun h => by
      have e := congrFun (congrFun (congrArg Prod.snd (hr h)) i) j
      rw [lie_snd, lie_apply_of_diag (apply_eq_zero_of_ne_two h.2.2)] at e
      exact (mul_right_cancel₀ hij e).symm
    fin_cases i <;> fin_cases j
    · exact absurd (LinearMap.ext fun h => by simp [e h]) hβ0
    · exact Or.inl (LinearMap.ext fun h => by rw [e h, rootSndGl2Sq_apply]; rfl)
    · exact Or.inr (LinearMap.ext fun h => by
        rw [e h, LinearMap.neg_apply, rootSndGl2Sq_apply, neg_sub]
        rfl)
    · exact absurd (LinearMap.ext fun h => by simp [e h]) hβ0
  by_cases h1 : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun h2 => hx0 (Prod.ext h1 h2)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h2
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
    exact Or.inr (keySnd i j hj)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
    exact Or.inl ⟨keyFst i j hj, x, hxI, h1⟩

/-- The difference of the diagonal entries of the first factor is a root of `gl₂ × gl₂`. -/
theorem isRootOf_top_rootFstGl2Sq : diagGl2Sq.IsRootOf ⊤ rootFstGl2Sq := by
  refine ⟨fun h0 => ?_, (Matrix.single 0 1 1, 0), LieSubmodule.mem_top _, fun h0 => ?_,
    fun h => Prod.ext ?_ ?_⟩
  · have e := LinearMap.congr_fun h0 ⟨(!![1, 0; 0, 0], 0), ⟨rfl, rfl⟩, rfl, rfl⟩
    simp [rootFstGl2Sq_apply] at e
  · have e := congrFun (congrFun (congrArg Prod.fst h0) 0) 1
    simp at e
  · rw [lie_fst, rootFstGl2Sq_apply]
    ext i j
    rw [lie_apply_of_diag (apply_eq_zero_of_ne_two h.2.1), Prod.smul_fst, Matrix.smul_apply,
      smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
  · change ⁅h.1.2, (0 : Matrix (Fin 2) (Fin 2) ℚ)⁆ = rootFstGl2Sq h • 0
    rw [lie_zero, smul_zero]

/-- The pairs `(0, x)` with `x` of trace zero are a simple ideal, with the root of the second
factor. -/
theorem exists_isSimple_ideal_gl2Sq :
    ∃ I : LieIdeal ℚ (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ),
      LieAlgebra.IsSimple ℚ I ∧ diagGl2Sq.IsRootOf I rootSndGl2Sq ∧ ∀ x ∈ I, x.1 = 0 := by
  obtain ⟨I₀, hI₀, hs⟩ := exists_isSimple_ideal_gl2
  let I : LieIdeal ℚ (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) :=
    { carrier := {x | x.1 = 0 ∧ x.2 ∈ I₀}
      add_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], I₀.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨rfl, I₀.zero_mem⟩
      smul_mem' := fun c a ha => ⟨by simp [ha.1], I₀.smul_mem c ha.2⟩
      lie_mem := fun {x m} hm => ⟨by rw [lie_fst, hm.1, lie_zero], I₀.lie_mem hm.2⟩ }
  let emb : I₀ → I := fun y => ⟨(0, y.1), rfl, y.2⟩
  have hsurj : ∀ z : I, emb ⟨z.1.2, z.2.2⟩ = z := fun z =>
    Subtype.ext (Prod.ext z.2.1.symm rfl)
  have hbr : ∀ y y' : I₀, emb ⁅y, y'⁆ = ⁅emb y, emb y'⁆ := fun y y' =>
    Subtype.ext (Prod.ext (by
      change (0 : Matrix (Fin 2) (Fin 2) ℚ) = ⁅(0 : Matrix (Fin 2) (Fin 2) ℚ), 0⁆
      rw [lie_zero]) rfl)
  have hz : emb 0 = 0 := rfl
  refine ⟨I, ⟨fun J => ?_, fun hab => ?_⟩, ?_, fun x hx => hx.1⟩
  · let J₀ : LieIdeal ℚ I₀ :=
      { carrier := {y | emb y ∈ J}
        add_mem' := fun {a b} ha hb => by
          have e : emb (a + b) = emb a + emb b :=
            Subtype.ext (Prod.ext (zero_add _).symm rfl)
          change emb (a + b) ∈ J
          rw [e]
          exact J.add_mem ha hb
        zero_mem' := by
          change emb 0 ∈ J
          rw [hz]
          exact J.zero_mem
        smul_mem' := fun c a ha => by
          have e : emb (c • a) = c • emb a := Subtype.ext (Prod.ext (smul_zero c).symm rfl)
          change emb (c • a) ∈ J
          rw [e]
          exact J.smul_mem c ha
        lie_mem := fun {x m} hm => by
          change emb ⁅x, m⁆ ∈ J
          rw [hbr]
          exact J.lie_mem hm }
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top J₀ with hJ | hJ
    · refine Or.inl ((LieSubmodule.eq_bot_iff J).2 fun z hz' => ?_)
      have hm : (⟨z.1.2, z.2.2⟩ : I₀) ∈ J₀ := by
        change emb _ ∈ J
        rwa [hsurj]
      rw [hJ, LieSubmodule.mem_bot] at hm
      rw [← hsurj z, hm, hz]
    · refine Or.inr (LieSubmodule.ext_iff.2 fun z => ⟨fun _ => LieSubmodule.mem_top z, fun _ => ?_⟩)
      have hm : (⟨z.1.2, z.2.2⟩ : I₀) ∈ J₀ := hJ ▸ LieSubmodule.mem_top _
      rw [← hsurj z]
      exact hm
  · refine LieAlgebra.IsSimple.non_abelian ℚ (L := I₀) ⟨fun y y' => ?_⟩
    have e := congrArg (fun z : I => z.1.2) ((hbr y y').trans (hab.trivial _ _))
    exact Subtype.ext e
  · refine ⟨fun h0 => ?_, (0, Matrix.single 0 1 1), ⟨rfl, (hI₀ _).2
      (Matrix.trace_single_eq_of_ne 0 1 1 (by decide))⟩, fun h0 => ?_, fun h => Prod.ext ?_ ?_⟩
    · have e := LinearMap.congr_fun h0 ⟨(0, !![1, 0; 0, 0]), ⟨rfl, rfl⟩, rfl, rfl⟩
      simp [rootSndGl2Sq_apply] at e
    · have e := congrFun (congrFun (congrArg Prod.snd h0) 0) 1
      simp at e
    · change ⁅h.1.1, (0 : Matrix (Fin 2) (Fin 2) ℚ)⁆ = rootSndGl2Sq h • 0
      rw [lie_zero, smul_zero]
    · rw [lie_snd, rootSndGl2Sq_apply]
      ext i j
      rw [lie_apply_of_diag (apply_eq_zero_of_ne_two h.2.2), Prod.smul_snd, Matrix.smul_apply,
        smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp

/-- The form `tr (x₁ y₁) + c tr (x₂ y₂)` identifies the pairs of diagonal matrices with their
dual when `c` is not zero. -/
theorem bijective_weightedTraceGl2Sq {c : ℚ} (hc : c ≠ 0) :
    Function.Bijective ((weightedTraceGl2Sq c).compl₁₂
      (diagGl2Sq.incl : diagGl2Sq →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ)
      (diagGl2Sq.incl : diagGl2Sq →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ)) := by
  have hinj : Function.Injective ((weightedTraceGl2Sq c).compl₁₂
      (diagGl2Sq.incl : diagGl2Sq →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ)
      (diagGl2Sq.incl :
        diagGl2Sq →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e : ∀ p q r s : ℚ,
        weightedTraceGl2Sq c x.1 (!![p, 0; 0, q], !![r, 0; 0, s]) = 0 := fun p q r s =>
      LinearMap.congr_fun hx ⟨(!![p, 0; 0, q], !![r, 0; 0, s]),
        ⟨rfl, rfl⟩, rfl, rfl⟩
    have e1 := e 1 0 0 0
    have e2 := e 0 1 0 0
    have e3 := e 0 0 1 0
    have e4 := e 0 0 0 1
    simp [weightedTraceGl2Sq_apply, trace_mul_two, hc]
      at e1 e2 e3 e4
    apply Subtype.ext
    refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j
    all_goals first
      | exact e1 | exact e2 | exact e3 | exact e4
      | exact x.2.1.1 | exact x.2.1.2 | exact x.2.2.1 | exact x.2.2.2
  have hfin : Module.Finite ℚ diagGl2Sq :=
    Module.Finite.of_injective diagGl2Sq.toSubmodule.subtype Subtype.val_injective
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj⟩

/-- The diagonal pair `(diag (1, -1), 0)`. -/
def corootFstGl2Sq : diagGl2Sq :=
  ⟨(!![1, 0; 0, -1], 0), ⟨rfl, rfl⟩, rfl, rfl⟩

/-- The diagonal pair `(0, diag (1, -1))`. -/
def corootSndGl2Sq : diagGl2Sq :=
  ⟨(0, !![1, 0; 0, -1]), ⟨rfl, rfl⟩, rfl, rfl⟩

theorem weightedTraceGl2Sq_corootFst_apply (c : ℚ) (h : diagGl2Sq) :
    weightedTraceGl2Sq c corootFstGl2Sq.1 h.1 = rootFstGl2Sq h := by
  rw [weightedTraceGl2Sq_apply, rootFstGl2Sq_apply, trace_mul_two, trace_mul_two]
  simp [corootFstGl2Sq]
  ring

theorem weightedTraceGl2Sq_corootSnd_apply {c : ℚ} (hc : c ≠ 0) (h : diagGl2Sq) :
    weightedTraceGl2Sq c (c⁻¹ • corootSndGl2Sq).1 h.1 = rootSndGl2Sq h := by
  change weightedTraceGl2Sq c (c⁻¹ • corootSndGl2Sq.1) h.1 = _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, weightedTraceGl2Sq_apply, rootSndGl2Sq_apply,
    trace_mul_two, trace_mul_two]
  simp [corootSndGl2Sq]
  field_simp
  ring

theorem weightedTraceGl2Sq_corootFst_self (c : ℚ) :
    weightedTraceGl2Sq c corootFstGl2Sq.1 corootFstGl2Sq.1 = 2 := by
  rw [weightedTraceGl2Sq_apply, trace_mul_two, trace_mul_two]
  simp [corootFstGl2Sq]
  norm_num

theorem weightedTraceGl2Sq_corootSnd_self {c : ℚ} (hc : c ≠ 0) :
    weightedTraceGl2Sq c (c⁻¹ • corootSndGl2Sq).1 (c⁻¹ • corootSndGl2Sq).1 = 2 / c := by
  change weightedTraceGl2Sq c (c⁻¹ • corootSndGl2Sq.1) (c⁻¹ • corootSndGl2Sq.1) = _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [weightedTraceGl2Sq_apply, trace_mul_two, trace_mul_two]
  simp [corootSndGl2Sq]
  field_simp
  norm_num

end LieSubalgebra
