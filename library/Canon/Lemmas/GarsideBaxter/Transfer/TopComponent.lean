/-
The component of the R-matrix series next to a pair of highest weight vectors.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.Evaluation
import Canon.Lemmas.GarsideBaxter.Transfer.SeriesIntertwiner

/-!
# The component next to the top

Let `v ⊗ w` be an eigenvector of the series `L(z)`, with eigenvalue `F(z)`, and let `D(z)` be the
coordinate at `v' ⊗ w` of `L(z)(v' ⊗ w)`.  If on `v ⊗ w` the two coproducts of the elements `x_k`
have the coordinates of the lowering currents, a linear relation between the `x_k` on `w` gives a
linear equation between `D` and `F`.

## Main statements

* `GarsideBaxter.Transfer.coord_thetaMode_eq`: only the imaginary degree contributes to a
  coordinate between equal weights.
* `GarsideBaxter.Transfer.transferCoefficient_apply_eq`: transfer coefficients on lines.
* `GarsideBaxter.Transfer.component_equation`.
* `GarsideBaxter.Transfer.reflect_identity`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Transfer

section coordinate

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

/-- The product of two coordinates, as a form on the tensor product. -/
noncomputable def pairCoord (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ) : A ⊗[ℂ] B →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map φ ψ

/-- The pairing of coordinates on a pure tensor. -/
@[simp]
theorem pairCoord_tmul (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ) (a : A) (b : B) :
    pairCoord φ ψ (a ⊗ₜ b) = φ a * ψ b := by
  simp [pairCoord]

/-- An independent spanning family has a coordinate at each of its lines. -/
theorem exists_coord {ι : Type*} {p : ι → Submodule ℂ A} (hind : iSupIndep p) (htop : ⨆ i, p i = ⊤)
    {i : ι} {u : A} (hu : p i = ℂ ∙ u) (hu0 : u ≠ 0) :
    ∃ φ : A →ₗ[ℂ] ℂ, φ u = 1 ∧ ∀ j ≠ i, ∀ a ∈ p j, φ a = 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hu0
  refine ⟨(f u)⁻¹ • f ∘ₗ (p i).subtype ∘ₗ componentProjection p i, ?_, fun j hj a ha => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      componentProjection_apply_of_mem hind htop (hu ▸ Submodule.mem_span_singleton_self u),
      smul_eq_mul, inv_mul_cancel₀ hf]
  · simp [componentProjection_apply_of_ne hind htop hj ha]

/-- Polynomials with coefficients in endomorphisms are determined on a vector by their values at
the nonzero numbers. -/
theorem coeff_apply_eq {ι : Type*} (s : Finset ι) (e : ι → ℕ) (c : ι → A)
    {p : Polynomial (End ℂ A)} {ξ : A}
    (h : ∀ a : ℂˣ, evalCentral (a : ℂ) p ξ = ∑ i ∈ s, (a : ℂ) ^ e i • c i) (k : ℕ) :
    p.coeff k ξ = ∑ i ∈ s with e i = k, c i := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun f => ?_)
  rw [map_sub, sub_eq_zero]
  set P₁ : Polynomial ℂ := ∑ n ∈ p.support, Polynomial.monomial n (f (p.coeff n ξ)) with hP₁
  set P₂ : Polynomial ℂ := ∑ i ∈ s, Polynomial.monomial (e i) (f (c i)) with hP₂
  have hP : P₁ = P₂ := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun a ha => ?_)
    have ha' := congrArg f (h (Units.mk0 a ha))
    simp only [evalCentral, Polynomial.eval₂RingHom', RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk] at ha'
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum] at ha'
    simp only [RingHom.id_apply, LinearMap.sum_apply, map_sum, ← map_pow,
      ← Algebra.commutes, ← Algebra.smul_def, LinearMap.smul_apply, map_smul, smul_eq_mul] at ha'
    change P₁.eval a = P₂.eval a
    simpa [hP₁, hP₂, Polynomial.eval_finsetSum, mul_comm] using! ha'
  have hk := congrArg (fun P => P.coeff k) hP
  simp only [hP₁, hP₂, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hk
  rw [map_sum, Finset.sum_filter, ← hk, Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hn]
    simp

end coordinate

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

section lines

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] {W : TypeOneModule C q} {y z : I → ℤ}
  {φ : V →ₗ[ℂ] ℂ} {ψ : W →ₗ[ℂ] ℂ}

/-- The weights of the two factors move by opposite multiples of the degree. -/
theorem pairEnd_tmul_mem (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {S : Submodule ℂ (V ⊗[ℂ] W)}
    {v : V}
    (hv : v ∈ QuantumAffine.Borel.weightSpace C q V (QuantumAffine.Borel.weightCharacter C q y))
    {w : W} (hw : w ∈ QuantumAffine.weightSpace C q W z) (β : Option I → ℕ)
    (h : ∀ a ∈ QuantumAffine.Borel.weightSpace C q V
        (QuantumAffine.Borel.weightCharacter C q (y + C.toWeight (degreeRoot C β))),
      ∀ b ∈ QuantumAffine.weightSpace C q W (z - C.toWeight (degreeRoot C β)), a ⊗ₜ b ∈ S) :
    pairEnd V W (Θ β) (v ⊗ₜ w) ∈ S := by
  refine (Submodule.span_le (p := Submodule.comap
    ((LinearMap.applyₗ (v ⊗ₜ[ℂ] w)).comp (pairEnd V W).toLinearMap) S)).2 ?_ (rMatrix_mem_span hΘ β)
  rintro _ ⟨l, l', hl, hl', rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
    AlgHom.toLinearMap_apply, pairEnd_tmul]
  have hb := loopEnd_mem_weightSpace
    (mem_adWeight_of_mem_loweringSpan (rMatrix_nodePair hΘ)
      (Submodule.subset_span ⟨l', hl', rfl⟩)) hw
  rw [C.toWeight_neg, ← sub_eq_add_neg] at hb
  exact h _ (smul_mem_weightSpace_add
    (mem_adWeight_of_mem_raisingSpan (rMatrix_nodePair hΘ)
      (Submodule.subset_span ⟨l, hl, rfl⟩)) hv) _ hb

/-- **A coordinate between equal weights sees only the imaginary degree.** -/
theorem coord_thetaMode_eq (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (hψ : ∀ z' ≠ z, ∀ b ∈ QuantumAffine.weightSpace C q W z', ψ b = 0) {v : V}
    (hv : v ∈ QuantumAffine.Borel.weightSpace C q V (QuantumAffine.Borel.weightCharacter C q y))
    {w : W} (hw : w ∈ QuantumAffine.weightSpace C q W z) (m : ℕ) :
    pairCoord φ ψ (thetaMode V W Θ m (v ⊗ₜ w)) =
      pairCoord φ ψ (pairEnd V W (Θ (imaginaryDegree C m)) (v ⊗ₜ w)) := by
  refine ((((pairCoord φ ψ).comp (LinearMap.applyₗ (v ⊗ₜ[ℂ] w))).toAddMonoidHom).map_finsum_mem'
    (finite_pairEnd_ne_zero (V := V) (W := W) hC hq hΘ m)).trans ?_
  rw [finsum_mem_def, finsum_eq_single _ (imaginaryDegree C m) fun β hβ => ?_,
    Set.indicator_of_mem (show imaginaryDegree C m ∈ {β : Option I → ℕ | β none = m} from rfl)]
  · rfl
  by_cases hm : β none = m
  · rw [Set.indicator_of_mem (show β ∈ {β : Option I → ℕ | β none = m} from hm)]
    change pairEnd V W (Θ β) (v ⊗ₜ w) ∈ LinearMap.ker (pairCoord φ ψ)
    refine pairEnd_tmul_mem hΘ hv hw β fun a _ b hb => ?_
    rw [LinearMap.mem_ker, pairCoord_tmul, hψ _ (fun hz => hβ ?_) b hb, mul_zero]
    have h0 : degreeRoot C β = 0 := hC.toWeight_injective (by
      rw [C.toWeight_zero]
      exact sub_eq_self.1 hz)
    exact degreeRoot_injOn C m hm rfl (h0.trans (degreeRoot_imaginaryDegree C m).symm)
  · exact Set.indicator_of_notMem (s := {β : Option I → ℕ | β none = m}) hm _

/-- A pair of weight vectors is an eigenvector of the modes when no weights move. -/
theorem thetaMode_tmul_eq_smul (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {v : V} (hφv : φ v = 1)
    (hVy : QuantumAffine.Borel.weightSpace C q V (QuantumAffine.Borel.weightCharacter C q y) =
      ℂ ∙ v)
    {w : W} (hψw : ψ w = 1) (hWz : QuantumAffine.weightSpace C q W z = ℂ ∙ w)
    (hline : ∀ γ : I → ℤ,
      QuantumAffine.Borel.weightSpace C q V
        (QuantumAffine.Borel.weightCharacter C q (y + C.toWeight γ)) ≠ ⊥ →
      QuantumAffine.weightSpace C q W (z - C.toWeight γ) ≠ ⊥ → γ = 0) (m : ℕ) :
    thetaMode V W Θ m (v ⊗ₜ w) = pairCoord φ ψ (thetaMode V W Θ m (v ⊗ₜ w)) • (v ⊗ₜ w) := by
  have hmem : thetaMode V W Θ m (v ⊗ₜ w) ∈ ℂ ∙ (v ⊗ₜ[ℂ] w) := by
    rw [thetaMode, finsum_mem_eq_sum _ (finite_pairEnd_ne_zero (V := V) (W := W) hC hq hΘ m),
      LinearMap.sum_apply]
    refine sum_mem fun β _ => pairEnd_tmul_mem hΘ (hVy ▸ Submodule.mem_span_singleton_self v)
      (hWz ▸ Submodule.mem_span_singleton_self w) β fun a ha b hb => ?_
    by_cases ha0 : a = 0
    · simp [ha0]
    by_cases hb0 : b = 0
    · simp [hb0]
    have h0 := hline _ (Submodule.ne_bot_iff _ |>.2 ⟨a, ha, ha0⟩)
      (Submodule.ne_bot_iff _ |>.2 ⟨b, hb, hb0⟩)
    rw [h0, C.toWeight_zero, add_zero, hVy, Submodule.mem_span_singleton] at ha
    rw [h0, C.toWeight_zero, sub_zero, hWz, Submodule.mem_span_singleton] at hb
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨d, rfl⟩ := hb
    exact Submodule.mem_span_singleton.2 ⟨c * d, by rw [TensorProduct.smul_tmul_smul]⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  rw [← hc, map_smul, pairCoord_tmul, hφv, hψw, mul_one, smul_eq_mul, mul_one]

end lines

/-- **Transfer coefficients on lines.** On a line of `W` the trace over a line of `V` is the
coordinate of the mode. -/
theorem transferCoefficient_apply_eq (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ) {V : ModuleCat.{0} (borel C q)}
    (hind : iSupIndep (QuantumAffine.Borel.weightSpace C q V))
    (htop : ⨆ ω, QuantumAffine.Borel.weightSpace C q V ω = ⊤) {y : I → ℤ} {u : V}
    (hu : QuantumAffine.Borel.weightSpace C q V (QuantumAffine.Borel.weightCharacter C q y) = ℂ ∙ u)
    {φ : V →ₗ[ℂ] ℂ} (hφu : φ u = 1)
    (hφ : ∀ ω ≠ QuantumAffine.Borel.weightCharacter C q y,
      ∀ a ∈ QuantumAffine.Borel.weightSpace C q V ω, φ a = 0)
    {W : TypeOneModule C q} {z : I → ℤ} {w : W} (hw : QuantumAffine.weightSpace C q W z = ℂ ∙ w)
    {ψ : W →ₗ[ℂ] ℂ} (hψw : ψ w = 1)
    (hψ : ∀ z' ≠ z, ∀ b ∈ QuantumAffine.weightSpace C q W z', ψ b = 0) (m : ℕ) :
    twistedTrace C q Θ h V W m y w =
      (Complex.exp (-h * (weightPairing C y z : ℂ)) *
        pairCoord φ ψ (thetaMode V W Θ m (u ⊗ₜ w))) • w := by
  have hu' := hu.symm ▸ Submodule.mem_span_singleton_self u
  have hw' : w ∈ QuantumAffine.weightSpace C q W z := hw ▸ Submodule.mem_span_singleton_self w
  -- the projection to the line of `u`
  set ω := QuantumAffine.Borel.weightCharacter C q y
  have hproj : (QuantumAffine.Borel.weightSpace C q V ω).subtype ∘ₗ
      componentProjection (QuantumAffine.Borel.weightSpace C q V) ω = φ.smulRight u := by
    refine ext_of_iSup_eq_top htop fun ω' a ha => ?_
    rw [LinearMap.comp_apply, LinearMap.smulRight_apply]
    rcases eq_or_ne ω' ω with rfl | hne
    · rw [Submodule.subtype_apply, componentProjection_apply_of_mem hind htop ha]
      rw [hu, Submodule.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      simp [hφu]
    · rw [componentProjection_apply_of_ne hind htop hne ha, map_zero, hφ _ hne a ha, zero_smul]
  have htr : ∀ x : borel C q, weightTrace C q V y x = φ (x • u) := fun x => by
    have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hφu
    change LinearMap.trace ℂ _ (componentProjection (QuantumAffine.Borel.weightSpace C q V) ω ∘ₗ
      Algebra.lsmul ℂ ℂ V x ∘ₗ (QuantumAffine.Borel.weightSpace C q V ω).subtype) = _
    rw [show componentProjection (QuantumAffine.Borel.weightSpace C q V) ω ∘ₗ
        Algebra.lsmul ℂ ℂ V x ∘ₗ (QuantumAffine.Borel.weightSpace C q V ω).subtype =
        φ (x • u) • LinearMap.id from ?_]
    · have : Module.Finite ℂ (QuantumAffine.Borel.weightSpace C q V ω) := by rw [hu]; infer_instance
      rw [map_smul, LinearMap.trace_id, hu, finrank_span_singleton hu0, Nat.cast_one, smul_eq_mul,
        mul_one]
    refine LinearMap.ext fun ⟨a, ha⟩ => Subtype.ext ?_
    have := LinearMap.congr_fun hproj (x • a)
    rw [LinearMap.comp_apply, LinearMap.smulRight_apply, Submodule.subtype_apply] at this
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      Algebra.lsmul_coe, this, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul]
    rw [hu, Submodule.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [smul_comm x c u, map_smul, smul_assoc, smul_comm]
  set T₀ := twistedTrace C q Θ h V W m y
  have hmem := transferCoefficient_mem_weightSpace hq hΘ h V W m y hw'
  rw [hw, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [← hc]
  congr 1
  have hψc : ψ (T₀ w) = c := by rw [← hc, map_smul, hψw, smul_eq_mul, mul_one]
  rw [← hψc, coord_thetaMode_eq hC hq hΘ hψ hu' hw']
  change ψ (twistedTrace C q Θ h V W m y w) = _
  rw [transferCoefficient_def, End.mul_apply, cartanFactor_apply_of_mem hq h y W hw', map_smul,
    map_smul, smul_eq_mul]
  congr 1
  generalize Θ (imaginaryDegree C m) = t
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul b x => simp [htr]

section component

variable {Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] {W : TypeOneModule C q} {T : End ℂ (V ⊗[ℂ] W)}

/-- **The component equation.** If `L(z) p_k = p'_k L(z)` and the values of `p_k`, `p'_k` on the
eigenvector `v ⊗ w` of `L(z)` have the coordinates `Φ` of the lowering currents, a relation `c`
among the vectors `x_k` gives an equation between `D` and `F`. -/
theorem component_equation {Φ : V ⊗[ℂ] W →ₗ[ℂ] ℂ} {v v' : V} {w : W}
    (hΦ : Φ (v' ⊗ₜ w) = 1) {F : PowerSeries ℂ}
    (hF : ∀ m, thetaMode V W Θ m (T (v ⊗ₜ w)) = PowerSeries.coeff m F • (v ⊗ₜ w))
    (x : ℕ → borel C q) (ψ β : ℕ → ℂ) (xw : ℕ → W) (ξ : ℕ → ℕ × ℕ → V ⊗[ℂ] W)
    (hξ : ∀ k i, Φ (ξ k i) = 0)
    (hint : ∀ k, ∃ p p' : Polynomial (End ℂ (V ⊗[ℂ] W)),
      (∀ a : ℂˣ, evalCentral (a : ℂ) p = coproductEnd Δ V W a (x k)) ∧
      (∀ a : ℂˣ, evalCentral (a : ℂ) p' = opCoproductEnd Δ V W a (x k)) ∧
      rSeries V W Θ T * (p : PowerSeries (End ℂ (V ⊗[ℂ] W))) =
        (p' : PowerSeries (End ℂ (V ⊗[ℂ] W))) * rSeries V W Θ T)
    (hco : ∀ (k : ℕ) (a : ℂˣ), coproductEnd Δ V W a (x k) (v ⊗ₜ w) = v ⊗ₜ xw k +
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal k,
        (a : ℂ) ^ (i.2 + 1) • (ψ i.1 * β (i.2 + 1)) • (v' ⊗ₜ w))
    (hop : ∀ (k : ℕ) (a : ℂˣ), opCoproductEnd Δ V W a (x k) (v ⊗ₜ w) =
      (a : ℂ) ^ (k + 1) • β (k + 1) • (v' ⊗ₜ w) +
        ∑ i ∈ Finset.HasAntidiagonal.antidiagonal k, (a : ℂ) ^ i.1 • ξ k i)
    {s : Finset ℕ} {c : ℕ → ℂ} (hc : ∑ k ∈ s, c k • xw k = 0) :
    PowerSeries.mk (fun m => Φ (thetaMode V W Θ m (T (v' ⊗ₜ w)))) *
        ∑ k ∈ s, ∑ i ∈ Finset.HasAntidiagonal.antidiagonal k,
          PowerSeries.monomial (i.2 + 1) (c k * (ψ i.1 * β (i.2 + 1))) =
      F * ∑ k ∈ s, PowerSeries.monomial (k + 1) (c k * β (k + 1)) := by
  classical
  set D := PowerSeries.mk (fun m => Φ (thetaMode V W Θ m (T (v' ⊗ₜ w))))
  set B : W →ₗ[ℂ] PowerSeries ℂ :=
    { toFun := fun u => PowerSeries.mk fun m => Φ (thetaMode V W Θ m (T (v ⊗ₜ u)))
      map_add' := fun a b => by ext m; simp [tmul_add]
      map_smul' := fun r a => by ext m; simp [TensorProduct.tmul_smul] }
  have key : ∀ k, B (xw k) + D * ∑ i ∈ Finset.HasAntidiagonal.antidiagonal k,
      PowerSeries.monomial (i.2 + 1) (ψ i.1 * β (i.2 + 1)) =
        F * PowerSeries.monomial (k + 1) (β (k + 1)) := fun k => by
    obtain ⟨p, p', hp, hp', heq⟩ := hint k
    have hp0 : ∀ n, p.coeff n (v ⊗ₜ w) = (if n = 0 then v ⊗ₜ xw k else 0) +
        ∑ i ∈ Finset.HasAntidiagonal.antidiagonal k with i.2 + 1 = n,
          (ψ i.1 * β (i.2 + 1)) • (v' ⊗ₜ[ℂ] w) := fun n => by
      rw [coeff_apply_eq ((Finset.HasAntidiagonal.antidiagonal k).insertNone)
        (fun o => o.elim 0 fun i => i.2 + 1)
        (fun o => o.elim (v ⊗ₜ xw k) fun i => (ψ i.1 * β (i.2 + 1)) • (v' ⊗ₜ[ℂ] w)) (fun a => by
          rw [hp, hco, Finset.sum_insertNone]; simp) n,
        Finset.sum_filter, Finset.sum_insertNone, Finset.sum_filter]
      simp [eq_comm]
    have hp0' : ∀ n, Φ (p'.coeff n (v ⊗ₜ w)) = if n = k + 1 then β (k + 1) else 0 := fun n => by
      rw [coeff_apply_eq ((Finset.HasAntidiagonal.antidiagonal k).insertNone)
        (fun o => o.elim (k + 1) fun i => i.1)
        (fun o => o.elim (β (k + 1) • (v' ⊗ₜ[ℂ] w)) fun i => ξ k i) (fun a => by
          rw [hp', hop, Finset.sum_insertNone]; simp) n,
        Finset.sum_filter, Finset.sum_insertNone, map_add, map_sum]
      simp [apply_ite Φ, hξ, hΦ, eq_comm]
    ext m
    have h := congrArg (fun S : PowerSeries (End ℂ (V ⊗[ℂ] W)) =>
      Φ ((PowerSeries.coeff m S) (v ⊗ₜ w))) heq
    simp only [PowerSeries.coeff_mul, LinearMap.sum_apply, map_sum, End.mul_apply,
      Polynomial.coeff_coe, rSeries, PowerSeries.coeff_mk, hp0, hF, map_smul, hp0',
      map_add, Finset.sum_add_distrib, apply_ite, map_zero, smul_eq_mul] at h
    rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (h.trans ?_)
    · rw [Finset.sum_eq_single (m, 0) (fun i hi hne => if_neg fun h0 => hne
        (Prod.ext (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hi; omega) h0)) (by simp)]
      simp [B]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PowerSeries.coeff_monomial]
      by_cases hj : j.2 + 1 = i.2
      · simp [D, hj, mul_comm]
      · simp [hj, Ne.symm hj]
    · rw [← Finset.Nat.sum_antidiagonal_swap]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PowerSeries.coeff_monomial]
      simp
  have h := Finset.sum_congr (f := fun k => c k • (B (xw k) +
      D * ∑ i ∈ Finset.HasAntidiagonal.antidiagonal k,
        PowerSeries.monomial (i.2 + 1) (ψ i.1 * β (i.2 + 1))))
    (g := fun k => c k • (F * PowerSeries.monomial (k + 1) (β (k + 1)))) (s₁ := s) rfl
    fun k _ => congrArg (c k • ·) (key k)
  simp only [smul_add, Finset.sum_add_distrib, ← map_smul B, ← map_sum, hc, map_zero,
    zero_add] at h
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans (h.trans (Finset.sum_congr rfl fun k _ => ?_))
  · rw [← mul_smul_comm, Finset.smul_sum]
    simp only [← map_smul, smul_eq_mul]
  · rw [← mul_smul_comm, ← map_smul, smul_eq_mul]

end component

/-- **The relation of a rational series, reflected.** If `P ψ = N` with `deg P, deg N ≤ K`, then
`∑_{k ≤ K} ∑_{n+b=k} P_{K-k} ψ_n Y^{b+1} = Y ∑_{j ≤ K} N_j Y^{K-j}`. -/
theorem reflect_identity {R : Type*} [CommRing R] {P N : Polynomial ℂ} {ψ : PowerSeries ℂ}
    (f : ℂ →+* R) (hPψ : (P : PowerSeries ℂ) * ψ = N) (K : ℕ) (Y : R) :
    ∑ k ∈ Finset.range (K + 1), ∑ i ∈ Finset.HasAntidiagonal.antidiagonal k,
        f (P.coeff (K - k) * PowerSeries.coeff i.1 ψ) * Y ^ (i.2 + 1) =
      Y * ∑ j ∈ Finset.range (K + 1), f (N.coeff j) * Y ^ (K - j) := by
  have hN : ∀ j, N.coeff j = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal j,
      P.coeff i.1 * PowerSeries.coeff i.2 ψ := fun j => by
    rw [← Polynomial.coeff_coe, ← hPψ, PowerSeries.coeff_mul]
    simp
  simp only [hN, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨K - p.2.2, (K - p.1, p.2.1)⟩)
    (fun p => ⟨K - p.2.1, (p.2.2, K - p.1)⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨a, b, c⟩ hp
    simp only [Finset.mem_sigma,
      Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
  · omega
  · omega
  · simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and]; omega
  · simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, and_true]; omega
  · rw [show K - (K - c) = c by omega, pow_succ]
    ring

end GarsideBaxter.Transfer
