/-
Ellipticity of the rolled-up symbol.
-/
import Canon.Lemmas.FurtherTheory.BVFields.Symbol
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The rolled-up symbol of a complex

For a complex of differential operators the symbols are exact at a covector exactly when the sum
`σ + σᵀ` of the total symbol and its adjoint is injective on the fibre: this is the ellipticity of
the rolled-up operator.

## Main results

* `FurtherTheory.BV.isEllipticComplex_iff_injective_rolledSymbol`
-/

open scoped Manifold ContDiff Matrix
open BVTheory

noncomputable section

namespace FurtherTheory.BV

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : BVTheory.FieldBundle n M} {Q : FieldOp E} {r : ℤ → ℕ} {f : M → ℝ}

/-- The total symbol of the parts of the degrees, as a matrix. -/
def rolledSymbol (Q : FieldOp E) (r : ℤ → ℕ) (f : M → ℝ) (x : M) :
    Matrix (Fin E.size) (Fin E.size) ℝ :=
  Matrix.of fun a b => ∑ p ∈ Finset.univ.image E.degree,
    (Q.onDegree p).symbol (r p) f x (Pi.single b 1) a

/-- The part of one degree of a vector. -/
def degreePart (E : BVTheory.FieldBundle n M) (p : ℤ) (v : Fin E.size → ℝ) : Fin E.size → ℝ :=
  fun a => if E.degree a = p then v a else 0

/-- The part of one degree is smooth. -/
theorem contMDiff_degreePart (p : ℤ) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun y => degreePart E p (u y) :=
  contMDiff_pi_space.2 fun a => by
    by_cases ha : E.degree a = p
    · simpa [degreePart, ha] using contMDiff_pi_space.1 hu a
    · simpa [degreePart, ha] using contMDiff_const

/-- The projector keeps the degree. -/
theorem proj_mulVec_degreePart (x : M) (p : ℤ) (v : Fin E.size → ℝ) :
    E.proj x *ᵥ degreePart E p v = degreePart E p (E.proj x *ᵥ v) := by
  funext a
  show ∑ c, E.proj x a c * (if E.degree c = p then v c else 0) =
    if E.degree a = p then ∑ c, E.proj x a c * v c else 0
  split_ifs with ha
  · refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : E.degree a = E.degree c
    · rw [if_pos (hc ▸ ha)]
    · rw [E.proj_eq_zero x a c hc, zero_mul, zero_mul]
  · refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : E.degree a = E.degree c
    · rw [if_neg (hc ▸ ha), mul_zero]
    · rw [E.proj_eq_zero x a c hc, zero_mul]

/-- The commutators of the part of one degree. -/
theorem iteratedCommutator_onDegree (Q : FieldOp E) (p : ℤ) :
    ∀ (fs : List (M → ℝ)) (u : M → Fin E.size → ℝ), iteratedCommutator fs (Q.onDegree p) u =
      iteratedCommutator fs Q fun y => degreePart E p (u y) := by
  intro fs
  induction fs with
  | nil => exact fun u => rfl
  | cons g fs ih =>
    intro u
    show iteratedCommutator fs (Q.onDegree p) (g • u) -
      g • iteratedCommutator fs (Q.onDegree p) u = _
    rw [ih, ih]
    have e : (fun y => degreePart E p ((g • u) y)) = g • fun y => degreePart E p (u y) := by
      funext y a
      simp [degreePart]
    rw [e]
    rfl

variable (hQ : IsFieldOperator 1 Q) (hQQ : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
  Q (Q u) = 0) (hr : ∀ p, IsDiffOpOfOrder (𝓡 n) (r p) (Q.onDegree p))
  (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)

/-- The symbol of one degree sees that degree alone. -/
theorem symbol_degreePart (p : ℤ) (x : M) (v : Fin E.size → ℝ) :
    (Q.onDegree p).symbol (r p) f x (degreePart E p v) = (Q.onDegree p).symbol (r p) f x v := by
  show iteratedCommutator _ (Q.onDegree p) _ x = iteratedCommutator _ (Q.onDegree p) _ x
  rw [iteratedCommutator_onDegree, iteratedCommutator_onDegree]
  congr 2
  funext y a
  simp only [degreePart]
  split_ifs <;> rfl

include hQ in
/-- The values of the part of degree `p` lie in degree `p + 1`. -/
theorem onDegree_apply_eq_zero (p : ℤ) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (y : M) {a : Fin E.size}
    (ha : E.degree a ≠ p + 1) : Q.onDegree p u y a = 0 :=
  hQ.apply_eq_zero _ (contMDiff_degreePart p hu) a y fun z c hc => if_neg (by omega)

include hQ hf in
/-- The symbol of degree `p` lands in degree `p + 1` and in the fibre. -/
theorem symbol_mem (p : ℤ) (x : M) (v : Fin E.size → ℝ) :
    E.proj x *ᵥ (Q.onDegree p).symbol (r p) f x v = (Q.onDegree p).symbol (r p) f x v ∧
      ∀ a, E.degree a ≠ p + 1 → (Q.onDegree p).symbol (r p) f x v a = 0 := by
  have hfs : ∀ g ∈ List.replicate (r p) f, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g := fun g hg =>
    List.eq_of_mem_replicate hg ▸ hf
  refine ⟨congrFun (projectField_iteratedCommutator
    (fun u hu => hQ.projectField_apply _ (contMDiff_degreePart p hu)) _ hfs _ contMDiff_const) x,
    fun a ha => ?_⟩
  have h : ∀ fs : List (M → ℝ), (∀ g ∈ fs, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) →
      ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
        iteratedCommutator fs (Q.onDegree p) u x a = 0 := by
    intro fs
    induction fs with
    | nil => exact fun _ u hu => onDegree_apply_eq_zero hQ p hu x ha
    | cons g fs ih =>
      intro hg u hu
      have ih' := ih fun k hk => hg k (List.mem_cons_of_mem _ hk)
      show (iteratedCommutator fs (Q.onDegree p) (g • u) -
        g • iteratedCommutator fs (Q.onDegree p) u) x a = 0
      simp [ih' _ ((hg g List.mem_cons_self).smul hu), ih' u hu]
  exact h _ hfs _ contMDiff_const

include hr hf in
/-- The symbol of the zero vector. -/
theorem symbol_zero (p : ℤ) (x : M) : (Q.onDegree p).symbol (r p) f x 0 = 0 := by
  simpa using symbol_smul (hr p) hf x 0 (0 : Fin E.size → ℝ)

include hQ hQQ hr hf in
/-- **Two symbols in a row compose to zero.** -/
theorem symbol_symbol (p : ℤ) (x : M) (v : Fin E.size → ℝ) :
    (Q.onDegree p).symbol (r p) f x ((Q.onDegree (p - 1)).symbol (r (p - 1)) f x v) = 0 := by
  have hfs : ∀ g ∈ List.replicate (r p + r (p - 1)) f, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g :=
    fun g hg => List.eq_of_mem_replicate hg ▸ hf
  have h0 : iteratedCommutator (List.replicate (r p + r (p - 1)) f)
      (fun u => Q.onDegree p (Q.onDegree (p - 1) u)) (fun _ => v) = 0 := by
    rw [iteratedCommutator_congr (B := fun _ => 0) (fun u hu => ?_) _ hfs _ contMDiff_const,
      iteratedCommutator_zero_op]
    have e : (fun y => degreePart E p (Q.onDegree (p - 1) u y)) = Q.onDegree (p - 1) u := by
      funext y a
      simp only [degreePart]
      split_ifs with ha
      · rfl
      · exact (onDegree_apply_eq_zero hQ (p - 1) hu y (by omega)).symm
    exact (congrArg Q e).trans (hQQ _ (contMDiff_degreePart (p - 1) hu))
  have h := symbol_comp (hr p) (hr (p - 1)) hf x v
  rw [show FieldOp.symbol (E := E) (fun u => Q.onDegree p (Q.onDegree (p - 1) u))
    (r p + r (p - 1)) f x v = 0 from congrFun h0 x] at h
  exact (smul_eq_zero.1 h.symm).resolve_left
    (Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne')

include hr hf in
/-- The matrix applied to a vector is the sum of the symbols. -/
theorem rolledSymbol_mulVec (x : M) (v : Fin E.size → ℝ) :
    rolledSymbol Q r f x *ᵥ v =
      ∑ p ∈ Finset.univ.image E.degree, (Q.onDegree p).symbol (r p) f x v := by
  let L : ℤ → (Fin E.size → ℝ) →ₗ[ℝ] Fin E.size → ℝ := fun p =>
    { toFun := (Q.onDegree p).symbol (r p) f x
      map_add' := symbol_add (hr p) hf x
      map_smul' := symbol_smul (hr p) hf x }
  calc rolledSymbol Q r f x *ᵥ v
      = (∑ p ∈ Finset.univ.image E.degree, LinearMap.toMatrix' (L p)) *ᵥ v := by
        congr 1
        ext a b
        simp only [rolledSymbol, Matrix.of_apply, Matrix.sum_apply]
        exact Finset.sum_congr rfl fun p _ => by simp [L, LinearMap.toMatrix'_apply]
    _ = _ := by
        rw [Matrix.sum_mulVec]
        exact Finset.sum_congr rfl fun p _ => LinearMap.toMatrix'_mulVec (L p) v

include hr hf in
/-- A vector of one degree has the symbol of that degree as its total symbol. -/
theorem rolledSymbol_mulVec_of_degree (p : ℤ) (x : M) {v : Fin E.size → ℝ}
    (hv : ∀ a, E.degree a ≠ p → v a = 0) :
    rolledSymbol Q r f x *ᵥ v = (Q.onDegree p).symbol (r p) f x v := by
  have hz : ∀ q ≠ p, (Q.onDegree q).symbol (r q) f x v = 0 := fun q hq => by
    have e : degreePart E q v = 0 := funext fun a => by
      simp only [degreePart, Pi.zero_apply]
      split_ifs with ha
      · exact hv a (ha ▸ hq)
      · rfl
    rw [← symbol_degreePart q x v, e, symbol_zero hr hf]
  rw [rolledSymbol_mulVec hr hf]
  refine Finset.sum_eq_single p (fun q _ hq => hz q hq) fun hp => ?_
  have e : v = 0 := funext fun a => hv a fun ha =>
    hp (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩)
  rw [e, symbol_zero hr hf]

include hQ hr hf in
/-- The component in degree `q + 1` of the total symbol. -/
theorem rolledSymbol_mulVec_apply (x : M) (v : Fin E.size → ℝ) (q : ℤ) :
    degreePart E (q + 1) (rolledSymbol Q r f x *ᵥ v) = (Q.onDegree q).symbol (r q) f x v := by
  have hmem := fun p => (symbol_mem (r := r) hQ hf p x v).2
  rw [rolledSymbol_mulVec hr hf]
  funext a
  simp only [degreePart, Finset.sum_apply]
  split_ifs with ha
  · refine Finset.sum_eq_single q (fun p _ hp => hmem p a (by omega)) fun hq => ?_
    have e : degreePart E q v = 0 := funext fun c =>
      if_neg fun hc => hq (Finset.mem_image.2 ⟨c, Finset.mem_univ c, hc⟩)
    rw [← symbol_degreePart q x v, e, symbol_zero hr hf, Pi.zero_apply]
  · exact (hmem q a ha).symm

include hQ hr hf in
/-- The total symbol lands in the fibre. -/
theorem proj_mulVec_rolledSymbol (x : M) (v : Fin E.size → ℝ) :
    E.proj x *ᵥ (rolledSymbol Q r f x *ᵥ v) = rolledSymbol Q r f x *ᵥ v := by
  rw [rolledSymbol_mulVec hr hf, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun p _ => (symbol_mem hQ hf p x v).1

include hQ hQQ hr hf in
/-- The total symbol squares to zero. -/
theorem rolledSymbol_mul_self (x : M) :
    rolledSymbol Q r f x * rolledSymbol Q r f x = 0 := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec, rolledSymbol_mulVec hr hf x v, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [rolledSymbol_mulVec_of_degree hr hf (p + 1) x (symbol_mem hQ hf p x v).2]
  simpa using symbol_symbol hQ hQQ hr hf (p + 1) x v

include hQ hQQ hr in
/-- **Exactness of the symbols is injectivity of `σ + σᵀ` on the fibres.** -/
theorem exact_iff_injective_rolledSymbol (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    (∀ (p : ℤ) (v : Fin E.size → ℝ), E.proj x *ᵥ v = v → (∀ a, E.degree a ≠ p → v a = 0) →
        (Q.onDegree p).symbol (r p) f x v = 0 →
          ∃ w, (Q.onDegree (p - 1)).symbol (r (p - 1)) f x w = v) ↔
      ∀ v, E.proj x *ᵥ v = v →
        (rolledSymbol Q r f x + (rolledSymbol Q r f x)ᵀ) *ᵥ v = 0 → v = 0 := by
  set S := rolledSymbol Q r f x with hS
  obtain ⟨P, hP⟩ : ∃ P, P = E.proj x := ⟨_, rfl⟩
  have hP2 : P * P = P := hP ▸ E.proj_mul_proj x
  have hPt : Pᵀ = P := hP ▸ E.proj_transpose x
  rw [← hP]
  have hSS : S * S = 0 := rolledSymbol_mul_self hQ hQQ hr hf x
  have hPS : ∀ v, P *ᵥ (S *ᵥ v) = S *ᵥ v := hP ▸ proj_mulVec_rolledSymbol hQ hr hf x
  have horth : ∀ a b : Fin E.size → ℝ, dotProduct (S *ᵥ a) (Sᵀ *ᵥ b) = 0 := fun a b => by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hSS,
      Matrix.zero_mulVec, zero_dotProduct]
  constructor
  · intro hex v hv h0
    have h1 : S *ᵥ v = 0 := dotProduct_self_eq_zero.1 (by
      have := congrArg (dotProduct (S *ᵥ v)) h0
      rwa [dotProduct_zero, Matrix.add_mulVec, dotProduct_add, horth, add_zero] at this)
    have h2 : Sᵀ *ᵥ v = 0 := by simpa [Matrix.add_mulVec, h1] using h0
    funext a
    obtain ⟨w, hw⟩ := hex (E.degree a) (degreePart E (E.degree a) v)
      (by rw [hP, proj_mulVec_degreePart, ← hP, hv]) (fun c hc => if_neg hc) (by
        rw [symbol_degreePart, ← rolledSymbol_mulVec_apply hQ hr hf, ← hS, h1]
        funext c
        simp [degreePart])
    have e : S *ᵥ degreePart E (E.degree a - 1) w = degreePart E (E.degree a) v := by
      rw [hS, rolledSymbol_mulVec_of_degree hr hf (E.degree a - 1) x
        (v := degreePart E _ w) (fun c hc => if_neg hc), symbol_degreePart, hw]
    have h3 : dotProduct (degreePart E (E.degree a) v) v = 0 := by
      rw [← e, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h2,
        zero_dotProduct]
    have h4 : dotProduct (degreePart E (E.degree a) v) (degreePart E (E.degree a) v) = 0 := by
      rw [← h3]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [degreePart]
      split_ifs <;> simp
    simpa [degreePart] using congrFun (dotProduct_self_eq_zero.1 h4) a
  · intro hinj p v hv hdeg h0
    let L : (Fin E.size → ℝ) →ₗ[ℝ] Fin E.size → ℝ :=
      ((S + Sᵀ) * P + (1 - P)).mulVecLin
    have hPSt : ∀ w, Sᵀ *ᵥ (P *ᵥ w) = Sᵀ *ᵥ w := fun w => by
      have h : P * S = S := Matrix.ext_iff_mulVec.2 fun u => by
        rw [← Matrix.mulVec_mulVec, hPS]
      rw [Matrix.mulVec_mulVec, ← hPt, ← Matrix.transpose_mul, h]
    have hSP : ∀ w, S *ᵥ (P *ᵥ w) = S *ᵥ w := fun w => by
      rw [hP, rolledSymbol_mulVec hr hf, rolledSymbol_mulVec hr hf]
      exact Finset.sum_congr rfl fun q _ => symbol_mulVec (hr q) (fun u hu => by
        refine (congrArg Q (funext fun y => (proj_mulVec_degreePart y q (u y)).symm)).trans ?_
        exact hQ.apply_projectField _ (contMDiff_degreePart q hu)) hf x w
    have hPSt' : ∀ w, P *ᵥ (Sᵀ *ᵥ w) = Sᵀ *ᵥ w := fun w => by
      have h : S * P = S := Matrix.ext_iff_mulVec.2 fun u => by
        rw [← Matrix.mulVec_mulVec, hSP]
      rw [Matrix.mulVec_mulVec, ← hPt, ← Matrix.transpose_mul, h]
    have hPP : ∀ w, P *ᵥ (P *ᵥ w) = P *ᵥ w := fun w => by rw [Matrix.mulVec_mulVec, hP2]
    have hLu : ∀ w, L w = (S + Sᵀ) *ᵥ (P *ᵥ w) + (w - P *ᵥ w) := fun w => by
      show ((S + Sᵀ) * P + (1 - P)) *ᵥ w = _
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hL : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      have hu' : (S + Sᵀ) *ᵥ (P *ᵥ u) + (u - P *ᵥ u) = 0 := (hLu u).symm.trans hu
      have hc : u - P *ᵥ u = 0 := by
        have h := congrArg (fun z => z - P *ᵥ z) hu'
        simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_zero,
          Matrix.add_mulVec, hPS, hPSt', hPP, sub_self] at h
        simpa using h
      rw [hc, add_zero] at hu'
      rw [sub_eq_zero.1 hc]
      exact hinj _ (hPP u) hu'
    obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hL v
    have hu' : (S + Sᵀ) *ᵥ (P *ᵥ u) + (u - P *ᵥ u) = v := (hLu u).symm.trans hu
    have hv' : (S + Sᵀ) *ᵥ u = v := by
      have h := congrArg (fun z => P *ᵥ z) hu'
      simp only [hv, Matrix.mulVec_add, Matrix.mulVec_sub, hPP, sub_self, add_zero,
        Matrix.add_mulVec, hPS, hPSt', hSP, hPSt] at h
      rw [Matrix.add_mulVec, h]
    have h5 : Sᵀ *ᵥ u = 0 := by
      have hSv : S *ᵥ v = 0 := (rolledSymbol_mulVec_of_degree hr hf p x hdeg).trans h0
      refine dotProduct_self_eq_zero.1 ?_
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [← hv', Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec u S S, hSS,
        Matrix.zero_mulVec, zero_add] at hSv
      rw [hSv, zero_dotProduct]
    refine ⟨u, ?_⟩
    rw [← rolledSymbol_mulVec_apply hQ hr hf x u (p - 1), sub_add_cancel, ← hS]
    rw [show S *ᵥ u = v by rw [← hv', Matrix.add_mulVec, h5, add_zero]]
    funext a
    simp only [degreePart]
    split_ifs with ha
    · rfl
    · exact (hdeg a ha).symm

/-- **Elliptic complexes are those whose rolled-up symbol is injective on the fibres.** -/
theorem isEllipticComplex_iff_injective_rolledSymbol :
    IsEllipticComplex Q ↔ IsFieldOperator 1 Q ∧
      (∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0) ∧
      ∃ r : ℤ → ℕ, (∀ p, IsDiffOpOfOrder (𝓡 n) (r p) (Q.onDegree p)) ∧
        ∀ (x : M) (f : M → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
          mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 → ∀ v, E.proj x *ᵥ v = v →
            (rolledSymbol Q r f x + (rolledSymbol Q r f x)ᵀ) *ᵥ v = 0 → v = 0 := by
  constructor
  · rintro ⟨hQ, hQQ, r, hr, hex⟩
    exact ⟨hQ, hQQ, r, hr, fun x f hf hne =>
      (exact_iff_injective_rolledSymbol hQ hQQ hr hf x).1 (hex x f hf hne)⟩
  · rintro ⟨hQ, hQQ, r, hr, hinj⟩
    exact ⟨hQ, hQQ, r, hr, fun x f hf hne =>
      (exact_iff_injective_rolledSymbol hQ hQQ hr hf x).2 (hinj x f hf hne)⟩

end FurtherTheory.BV
