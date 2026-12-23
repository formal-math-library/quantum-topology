import Canon.Lemmas.BandInsulator.ChernBand
import Canon.Lemmas.BandInsulator.TwistedIso
import Canon.Lemmas.KTheory.AlgebraTwist

/-!
# A graded bundle whose fibres have odd automorphisms

Over the torus the sum of an even line bundle without a continuous section and an odd trivial line
has odd automorphisms on all fibres, but no continuous one.

## Main definitions

* `KTheory.BandFrame.ofProj`: the bundle of a field of projections, for the group with one element.

## Main results

* `KTheory.exists_odd_not_hasOddInvolution`: there is no continuous odd automorphism.
-/

noncomputable section

open Matrix Bundle FreeFermion

namespace KTheory

section OfSpace

variable {X : Type} [TopologicalSpace X] {n : Type} [Fintype n] [DecidableEq n]

/-- The one element acts linearly. -/
theorem antiFlag_ofSpace (e : Circle) : (EquivariantTwist.ofSpace X).antiFlag e = false := by
  simp [EquivariantTwist.antiFlag]

/-- A field of projections as a band for the group with one element. -/
def BandFrame.ofProj (P : C(X, Matrix n n ℂ)) (hh : ∀ x, (P x).IsHermitian)
    (hi : ∀ x, P x * P x = P x) : BandFrame (.ofSpace X) n where
  P := P
  U (e : Circle) := (e : ℂ) • P
  herm := hh
  idem := hi
  proj_mul (e : Circle) x := by
    change P x * ((e : ℂ) • P x) = (e : ℂ) • P x
    rw [Matrix.mul_smul, hi]
  mul_proj (e : Circle) x := by
    rw [antiFlag_ofSpace, cj_false]
    change (e : ℂ) • P x * P x = (e : ℂ) • P x
    rw [Matrix.smul_mul, hi]
  isometry (e : Circle) x := by
    rw [antiFlag_ofSpace, cj_false]
    change ((e : ℂ) • P x)ᴴ * ((e : ℂ) • P x) = P x
    rw [conjTranspose_smul, (hh x).eq, Matrix.smul_mul, Matrix.mul_smul, hi, smul_smul]
    simp [← Complex.normSq_eq_conj_mul_self]
  mul (e e' : Circle) x := by
    rw [antiFlag_ofSpace, cj_false]
    change ((e * e' : Circle) : ℂ) • P x = (e : ℂ) • P x * ((e' : ℂ) • P x)
    rw [Matrix.smul_mul, Matrix.mul_smul, hi, smul_smul, Circle.coe_mul]
  inl _ _ := rfl
  lift _ _ := rfl

/-- Every continuous field supported on the band is odd, since there are no odd elements. -/
theorem BandFrame.isOddField_ofProj {P : C(X, Matrix n n ℂ)} {hh : ∀ x, (P x).IsHermitian}
    {hi : ∀ x, P x * P x = P x} {A : X → Matrix n n ℂ} (hA : Continuous A)
    (hl : ∀ x, P x * A x = A x) (hr : ∀ x, A x * P x = A x) :
    (BandFrame.ofProj P hh hi).IsOddField A where
  continuous := hA
  proj_mul := hl
  mul_proj := hr
  equiv (e : Circle) x := by
    rw [antiFlag_ofSpace, cj_false]
    change (e : ℂ) • P x * A x = sgn 1 • (A x * ((e : ℂ) • P x))
    rw [Matrix.smul_mul, Matrix.mul_smul, hl, hr]
    simp [sgn]

end OfSpace

/-! ### A line bundle without a section -/

namespace ChernLine

/-- The line over the torus as a band. -/
abbrev lineBand : BandFrame (.ofSpace (Circle × Circle)) (Fin 2) :=
  .ofProj ⟨ChernBand.proj, ChernBand.continuous_proj⟩ ChernBand.proj_herm ChernBand.proj_idem

/-- The trivial line as a band. -/
abbrev trivialBand : BandFrame (.ofSpace (Circle × Circle)) (Fin 1) :=
  .ofProj 1 (fun _ => isHermitian_one) fun _ => Matrix.one_mul 1

/-- The even line without a section and the odd trivial line. -/
def graded : GradedTwistedBundle (.ofSpace (Circle × Circle)) (.trivial _) :=
  (lineBand.sum trivialBand).graded
    (BandFrame.IsOddField.sum
      (BandFrame.isOddField_ofProj ChernBand.continuous_proj ChernBand.proj_idem
        ChernBand.proj_idem)
      (BandFrame.isOddField_ofProj (A := fun _ => -1) continuous_const
        (fun _ => Matrix.one_mul _) fun _ => Matrix.mul_one _))
    fun x => (fromBlocks_multiply ..).trans (by
      change _ = fromBlocks (ChernBand.proj x) 0 0 1
      simp [ChernBand.proj_idem])

/-- A vector of the trivial line. -/
def oddVector (x : Circle × Circle) : graded.toTwistedBundle.bundle.E x :=
  ⟨Sum.elim 0 1, (mem_range_mulVecLin_iff ((lineBand.sum trivialBand).idem x)).2 (by
    change fromBlocks (ChernBand.proj x) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ _ = _
    simp [fromBlocks_mulVec])⟩

/-- The gradation changes the sign on the trivial line. -/
theorem grading_apply (x : Circle × Circle) (v : graded.toTwistedBundle.bundle.E x) :
    (graded.grading.toFun x v).1 = Sum.elim (v.1 ∘ Sum.inl) (-(v.1 ∘ Sum.inr)) := by
  have hv : fromBlocks (ChernBand.proj x) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ v.1 = v.1 :=
    (mem_range_mulVecLin_iff ((lineBand.sum trivialBand).idem x)).1 v.2
  change fromBlocks (ChernBand.proj x) 0 0 (-1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ v.1 = _
  rw [fromBlocks_mulVec] at hv ⊢
  refine congrArg₂ Sum.elim (funext fun i => ?_) (by simp [neg_mulVec])
  have := congrFun hv (Sum.inl i)
  simpa using this

/-- The rank of an idempotent matrix is its trace. -/
theorem finrank_range {n : Type} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ} (h : P * P = P) :
    (Module.finrank ℂ (LinearMap.range P.mulVecLin) : ℂ) = P.trace := by
  have hi : IsIdempotentElem P.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, h]
  rw [← (LinearMap.IsIdempotentElem.isProj_range _ hi).trace, ← Matrix.trace_toLin'_eq,
    Matrix.toLin'_apply']

/-- The fibres of the two lines are isomorphic. -/
theorem nonempty_equiv (x : Circle × Circle) :
    Nonempty (lineBand.twisted.bundle.E x ≃ₗ[ℂ] trivialBand.twisted.bundle.E x) := by
  have h₁ := (finrank_range (ChernBand.proj_idem x)).trans (ChernBand.proj_trace x)
  have h₂ : (Module.finrank ℂ
      (LinearMap.range (1 : Matrix (Fin 1) (Fin 1) ℂ).mulVecLin) : ℂ) = 1 :=
    (finrank_range (Matrix.one_mul 1)).trans (by simp)
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (R := ℂ)
    (M := LinearMap.range (ChernBand.proj x).mulVecLin)
    (M' := LinearMap.range (1 : Matrix (Fin 1) (Fin 1) ℂ).mulVecLin)
    (Nat.cast_injective (R := ℂ) (h₁.trans h₂.symm))

/-- All fibres have odd involutions. -/
theorem exists_odd :
    ∃ q : ∀ x, graded.toTwistedBundle.bundle.E x →ₗ[ℂ] graded.toTwistedBundle.bundle.E x,
      (∀ x v, q x (q x v) = v) ∧
      (∀ x v, q x (graded.grading.toFun x v) = -graded.grading.toFun x (q x v)) ∧
      ∀ (e : Circle) {x y : Circle × Circle} (h : y = x) v,
        graded.toTwistedBundle.op e h (q x v) = q y (graded.toTwistedBundle.op e h v) := by
  let t := fun x => (nonempty_equiv x).some
  let s := fun x => rangeSumEquiv (hc := lineBand.P.continuous) (hP := lineBand.idem)
    (hc' := trivialBand.P.continuous) (hQ := trivialBand.idem)
    (hc'' := (lineBand.sum trivialBand).P.continuous) (hPQ := (lineBand.sum trivialBand).idem) x
  have hs : ∀ x v, s x (graded.grading.toFun x v) = ((s x v).1, -(s x v).2) := fun x v =>
    Prod.ext (Subtype.ext (congrArg (· ∘ Sum.inl) (grading_apply x v)))
      (Subtype.ext (congrArg (· ∘ Sum.inr) (grading_apply x v)))
  let q := fun x => (s x).trans (((LinearEquiv.prodComm ℂ _ _).trans
    ((t x).symm.prodCongr (t x))).trans (s x).symm)
  have hq : ∀ x v, s x (q x v) = ((t x).symm (s x v).2, t x (s x v).1) := fun x v =>
    (s x).apply_symm_apply _
  refine ⟨fun x => (q x).toLinearMap, fun x v => (s x).injective ((hq x _).trans ?_),
    fun x v => (s x).injective ((hq x _).trans ?_), fun e {x y} h v => ?_⟩
  · refine (congrArg (fun p => ((t x).symm p.2, t x p.1)) (hq x v)).trans ?_
    exact Prod.ext ((t x).symm_apply_apply _) ((t x).apply_symm_apply _)
  · refine Eq.trans ?_ (((s x).map_neg _).trans (congrArg Neg.neg ((hs x _).trans
      (congrArg (fun p => (p.1, -p.2)) (hq x v))))).symm
    refine (congrArg (fun p => ((t x).symm p.2, t x p.1)) (hs x v)).trans ?_
    exact Prod.ext ((t x).symm.map_neg _) (neg_neg _).symm
  · subst h
    exact (graded.toTwistedBundle.op_inl e (x := y) rfl _).trans (((q y).map_smul _ _).symm.trans
      (congrArg (q y) (graded.toTwistedBundle.op_inl e (x := y) rfl v).symm))

/-- None is continuous: it would map the trivial line onto the other one. -/
theorem not_hasOddInvolution : ¬ graded.HasOddInvolution := by
  rintro ⟨q, hq, -, -, hg, -⟩
  have hd := rangeBundle_isInducing (P := (lineBand.sum trivialBand).P)
    (hc := (lineBand.sum trivialBand).P.continuous) (hP := (lineBand.sum trivialBand).idem)
  have ho : Continuous fun x => (⟨x, oddVector x⟩ : TotalSpace ℂ graded.toTwistedBundle.bundle.E) :=
    hd.continuous_iff.2 (continuous_id.prodMk continuous_const)
  let w : Circle × Circle → Fin 2 ⊕ Fin 1 → ℂ := fun x => (q x (oddVector x)).1
  have hw : Continuous w := continuous_snd.comp (hd.continuous.comp (hq.comp ho))
  have hneg : ∀ x, graded.grading.toFun x (oddVector x) = -oddVector x := fun x =>
    Subtype.ext ((grading_apply x _).trans (funext fun i => by
      rcases i with i | i
      exacts [neg_zero.symm, rfl]))
  have hr : ∀ x, w x ∘ Sum.inr = 0 := fun x => by
    have h := hg x (oddVector x)
    rw [hneg, map_neg, neg_inj] at h
    have h' := congrArg (fun v => v.1 ∘ Sum.inr) h
    simp only [grading_apply, Sum.elim_comp_inr] at h'
    exact self_eq_neg.1 h'
  let u : Circle × Circle → Fin 2 → ℂ := fun x => w x ∘ Sum.inl
  have hu : Continuous u := continuous_pi fun i => (continuous_apply (Sum.inl i)).comp hw
  have hp : ∀ x, ChernBand.proj x *ᵥ u x = u x := fun x => by
    have h : fromBlocks (ChernBand.proj x) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ w x = w x :=
      (mem_range_mulVecLin_iff ((lineBand.sum trivialBand).idem x)).1 (q x (oddVector x)).2
    rw [fromBlocks_mulVec] at h
    have h' : ∀ i, (ChernBand.proj x *ᵥ w x ∘ Sum.inl) i = w x (Sum.inl i) := fun i => by
      simpa using congrFun h (Sum.inl i)
    exact funext h'
  have h0 : ∀ x, u x ≠ 0 := fun x hx => by
    have h : q x (oddVector x) = 0 := Subtype.ext ((Sum.elim_comp_inl_inr (w x)).symm.trans (by
      rw [hr, show w x ∘ Sum.inl = 0 from hx]
      exact Sum.elim_zero_zero))
    exact one_ne_zero (congrArg (fun v => v.1 (Sum.inr 0)) ((q x).map_eq_zero_iff.1 h))
  let r : Circle × Circle → ℝ := fun x => √(∑ i, ‖u x i‖ ^ 2)
  have hr0 : ∀ x, r x ≠ 0 := fun x => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 x)
    exact (Real.sqrt_pos.2 (Finset.sum_pos' (fun _ _ => by positivity)
      ⟨i, Finset.mem_univ i, by positivity⟩)).ne'
  refine ChernBand.not_exists_unit_section ⟨fun x => ((r x)⁻¹ : ℂ) • u x, ?_, fun x => ⟨?_, ?_⟩⟩
  · exact ((Complex.continuous_ofReal.comp (by fun_prop)).inv₀ fun x =>
      Complex.ofReal_ne_zero.2 (hr0 x)).smul hu
  · rw [mulVec_smul, hp]
  · have h : star (u x) ⬝ᵥ u x = ((r x ^ 2 : ℝ) : ℂ) := by
      rw [Real.sq_sqrt (by positivity), Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [star_smul, smul_dotProduct, dotProduct_smul, h, smul_smul, ← Complex.ofReal_inv,
      Complex.star_def, Complex.conj_ofReal, smul_eq_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    field_simp [hr0 x]

end ChernLine

/-- **A graded bundle which is zero over every point and not zero over the torus**: there are odd
involutions of the fibres which meet the action as they should, but no continuous one. -/
theorem exists_odd_not_hasOddInvolution :
    ∃ (τ : EquivariantTwist) (P : GradedTwistedBundle τ (.trivial τ))
      (q : ∀ x, P.toTwistedBundle.bundle.E x →ₗ[ℂ] P.toTwistedBundle.bundle.E x),
      (∀ x v, q x (q x v) = v) ∧ (∀ x v, q x (P.grading.toFun x v) = -P.grading.toFun x (q x v)) ∧
      (∀ (e : τ.extension.carrier) {x y : τ.space}
        (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : P.toTwistedBundle.bundle.E x),
        P.toTwistedBundle.op e h (q x v) =
          ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
            q y (P.toTwistedBundle.op e h v)) ∧ ¬ P.HasOddInvolution := by
  obtain ⟨q, hqq, hq, ho⟩ := ChernLine.exists_odd
  have h1 : (1 : ℂ) = (((1 : ℤˣ) : ℤ) : ℂ) := by simp
  exact ⟨_, ChernLine.graded, q, hqq, hq, fun e {x y} h v => (ho e h v).trans
    ((one_smul ℂ _).symm.trans (congrArg (· • _) h1)), ChernLine.not_hasOddInvolution⟩

end KTheory

end
