/-
The join of the cylinder over slices is the cylinder on the top summands.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.RingValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TubeCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TubeOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TubeValues

/-!
# The values of the join on the top summands

The cylinder over slices and its join are made of the same bordism outside the tubes and of two
bordisms in the tubes.  On the top summands only the top summand of the product of the surface and
the circle counts, which is a line.  So the values of the join and of the cylinder are proportional.

## Main result

* `FurtherProofs.InstantonKnot.SliceCrossing.Join.exists_value_eq`: the values.
-/

open scoped Manifold ContDiff
open Set Function Module Manifold InstantonFloer.Admissible
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Join

namespace SliceCrossing

variable {ι ι' : Type} {N : ι → FloerSlice} {N' : ι' → FloerSlice} {C : SliceCrossing N N'}

/-- Classes which are not zero are seen by forms with their degree. -/
private theorem exists_prod_ne_zero (B : OperatorLaws) [Fintype ι] {x : ∀ i, (N i).homology}
    {p : ι → ZMod 2} (hx : FloerSlice.HasDegree x p) (h0 : ∀ i, x i ≠ 0) :
    ∃ ξ, FloerSlice.HasDualDegree ξ p ∧ ∏ i, ξ i (x i) ≠ 0 := by
  have h1 (i : ι) : ∃ f : Dual ℂ (N i).homology, f (x i) ≠ 0 ∧ (N i).part (p i + 1) ≤ f.ker :=
    Submodule.exists_le_ker_of_notMem fun h => h0 i
      (Submodule.disjoint_def.1 ((N i).isCompl_part (p i)).disjoint _ (hx i) h)
  choose ξ hξ hξ' using h1
  exact ⟨ξ, fun i v hv => hξ' i hv, Finset.prod_ne_zero_iff.2 fun i _ => hξ i⟩

/-- At most one element of a basis lies in a line. -/
private theorem subsingleton_of_finrank_le_one {V β : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (b : Basis β ℂ V) {W : Submodule ℂ V} (hW : finrank ℂ W ≤ 1) {T : Set β}
    (hT : ∀ i ∈ T, b i ∈ W) : T.Subsingleton := fun i hi j hj => by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hW
  obtain ⟨c, hc⟩ := hv ⟨b i, hT i hi⟩
  obtain ⟨c', hc'⟩ := hv ⟨b j, hT j hj⟩
  replace hc : c • (v : V) = b i := congrArg Subtype.val hc
  replace hc' : c' • (v : V) = b j := congrArg Subtype.val hc'
  by_contra hij
  have h1 : c * b.coord j v = 0 := by
    rw [← smul_eq_mul, ← map_smul, hc, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne' hij]
  have h2 : c' * b.coord j v = 1 := by
    rw [← smul_eq_mul, ← map_smul, hc', b.coord_apply, b.repr_self, Finsupp.single_eq_same]
  have h3 : c = 0 := (mul_eq_zero.1 h1).resolve_right (right_ne_zero_of_mul_eq_one h2)
  exact b.ne_zero i (by rw [← hc, h3, zero_smul])

variable {J : C.Join}

/-- The value of the ring on the top summand. -/
theorem TubeCut.value_ring_ne_zero (t : TubeCut J) (F : Values) (B : OperatorLaws)
    {θ : C.product.Space → ℂ} (hθ : C.IsProjection θ) {g : ℤ}
    (hg : finrank ℂ (topEigenspace (C.product.orientation.muOfMap θ)
      C.product.orientation.muPoint g) ≤ 1)
    {L : Bordism noSlice fun _ : Bool => C.product} {a S} (hL : L.IsLined J.frame J.line
      (J.right '' {p | Real.exp (-(4 * Real.pi)) < ‖p.2‖ ∧ ‖p.2‖ < Real.exp (4 * Real.pi)})
      (fun k => k.elim) (fun k => lateEnd ((t.neck k).trans J.left)) a S)
    {φ : Dual ℂ C.product.homology} {d : ZMod 2} (hd : ∀ v ∈ C.product.part (d + 1), φ v = 0)
    (hφ : φ ∈ topEigenspace (C.product.orientation.muOfMap θ).dualMap
      C.product.orientation.muPoint.dualMap g) (h0 : φ ≠ 0) :
    F.value L (fun k => k.elim) (fun _ => φ) ≠ 0 := by
  have h1 (s : C.Surface) (w : ℂ) (hw : Real.exp (-(4 * Real.pi)) < ‖w‖)
      (hw' : ‖w‖ < Real.exp (4 * Real.pi)) : J.line (J.right (s, w)) = C.surfaceLine s := by
    have h2 := (Real.exp_pos _).trans hw
    refine J.line_right s w (norm_pos_iff.1 h2) ((Complex.abs_re_le_norm _).trans ?_)
    have h3 : ‖fold w‖ ≤ (‖w‖ + ‖w‖⁻¹) / 2 := by
      rw [fold, norm_div, Complex.norm_ofNat, ← norm_inv]
      exact div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
    have h4 : ‖w‖⁻¹ < Real.exp (4 * Real.pi) := by
      rw [Real.exp_neg] at hw
      exact inv_lt_of_inv_lt₀ (Real.exp_pos _) hw
    have h5 : Real.exp (4 * Real.pi) ≤ far := Real.exp_le_exp.2 (by linarith [Real.pi_pos])
    linarith
  have h2 (b : Bool) (p : ℝ × C.product.Space) (hp : 1 < p.1) :
      J.left (collarTube C.collar (copy b (C.productEquiv p.2).1,
        fold ((Real.exp (2 * Real.pi * (2 - (1 + p.1)⁻¹)) : ℝ) * (C.productEquiv p.2).2))) =
      lateEnd ((t.neck b).trans J.left) p := by
    have h3 : 0 < (1 + p.1)⁻¹ := inv_pos.2 (by linarith)
    have h4 : (1 + p.1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    refine congrArg J.left (((t.neck_apply b (-(1 + p.1)⁻¹, p.2) ?_).trans ?_).symm)
    · rw [t.isLineCut.isCut.source_eq]
      exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
    · rw [neg_add_eq_sub]
  obtain ⟨σ, c, hσ, hc, hμ, hpt, hval⟩ := J.isCylinderJoin.exists_value_ring F B C.isCrossing
    C.isMappingTorusMap C.productEquiv_apply J.isOriented C.isOfLine_product h1
    (hL.congr_outgoing h2)
  rw [hval (fun _ => φ) (fun _ => d) (fun _ => hd)]
  exact mul_ne_zero (hσ _) (apply_self_ne_zero (B.commute_muPoint _ hθ.1) hc.1
    (hμ hθ.1 hθ.2) hpt hg hφ h0)

/-- Only the top summand of the product counts. -/
private theorem TubeCut.value_eq_zero (t : TubeCut J) (F : Values) (B : OperatorLaws) [Fintype ι]
    [DecidableEq ι] {R : Bordism (Sum.elim N fun _ : Bool => C.product) N} {a S}
    (hR : R.IsLined t.frame (fun p => C.line p.2) t.outer
      (Sum.rec C.early fun k => earlyEnd (t.neck k)) C.late a S) {g : ℤ} {j D x}
    (hx : C.IsTop g j D x) {θ : C.product.Space → ℂ} (hθ : C.IsProjection θ)
    {v : Bool → C.product.homology} {k : Bool}
    (hv : ∀ φ ∈ topEigenspace (C.product.orientation.muOfMap θ).dualMap
      C.product.orientation.muPoint.dualMap g, φ (v k) = 0) (ξ) :
    F.value R (Sum.rec x v) ξ = 0 := by
  let φ : Dual ℂ C.product.homology :=
    { toFun w := F.curry R x (update v k w) ξ
      map_add' w w' := by rw [MultilinearMap.map_update_add]; rfl
      map_smul' c w := by rw [MultilinearMap.map_update_smul]; rfl }
  have h1 : F.curry R x (update v k (v k)) ξ = 0 :=
    hv φ (t.mem_topEigenspace F B hR hx hθ k v ξ fun w => rfl)
  rwa [update_eq_self] at h1

/-- **The join is the cylinder on the top summands**, up to factors that are not zero. -/
theorem Join.exists_value_eq (F : Values) (B : OperatorLaws) [Fintype ι] [DecidableEq ι]
    (J : C.Join) {θ : C.product.Space → ℂ} (hθ : C.IsProjection θ) {g : ℤ}
    (hg : finrank ℂ (topEigenspace (C.product.orientation.muOfMap θ)
      C.product.orientation.muPoint g) ≤ 1)
    (h₀ : ∀ {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × C.Source) 4} {X : Bordism N N} {a S},
      T.IsOriented (realLine.prod C.sourceOrientation) →
      X.IsLined T (fun p => C.line p.2) univ C.early C.late a S →
      ∃ σ : (ι → ZMod 2) → (ι → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧
        ∀ x ξ p q, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
          F.value X x ξ = σ p q * ∏ i, ξ i (x i))
    {X : Bordism N N} {a S} (hX : X.IsLined J.frame J.line univ (fun i p => J.left (C.early i p))
      (fun i p => J.left (C.late i p)) a S) :
    ∃ σ : (ι → ZMod 2) → (ι → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧
      ∀ x ξ p q, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
        ∀ {j D}, C.IsTop g j D x → F.value X x ξ = σ p q * ∏ i, ξ i (x i) := by
  obtain ⟨t⟩ := nonempty_tubeCut J
  obtain ⟨X₀, a₀, S₀, hX₀⟩ := (t.isLineCut.exists_value_cap F).1
  have e1 : (fun i => ⇑(t.incoming (.inr i))) = C.early :=
    funext fun i => funext (t.incoming_apply i)
  have e2 : (fun i => ⇑(t.outgoing (.inr i))) = C.late :=
    funext fun i => funext (t.outgoing_apply i)
  rw [e1, e2] at hX₀
  obtain ⟨σ₁, hσ₁, h1⟩ := h₀ t.isOriented hX₀
  obtain ⟨R, L₀, L, a₁, a₂, S₁, S₂, σ₀, σ, hR, hL, hσ, hval⟩ := t.exists_value_eq F hX₀ hX
  obtain ⟨β, _, b, d, T, hb, hb', hT, -, hT', hT''⟩ := exists_basis_topEigenspace
    (B.commute_muPoint C.product.orientation hθ.1) (C.product.isCompl_part 0)
    (B.mu_mem_parityPart C.product.orientation C.product.isParity hθ.1)
    (B.muPoint_mem_parityPart C.product.orientation C.product.isParity) g
  have hval' := hval b d hb hb'
  have hzero {x} {j D} (hx : C.IsTop g j D x) (ξ) (i : Bool → β) {k} (hk : i k ∉ T) :
      F.value R (Sum.rec x fun k => b (i k)) ξ = 0 :=
    t.value_eq_zero F B hR hx hθ (v := fun k => b (i k)) (fun φ hφ => hT'' φ hφ _ hk) ξ
  obtain rfl | ⟨s, hs⟩ := T.eq_empty_or_nonempty
  · refine ⟨fun _ _ => 1, fun _ _ => one_ne_zero, fun x ξ p q hx hξ j D ht => ?_⟩
    obtain ⟨h2, h3⟩ := hval' x ξ p q hx hξ
    rw [Finset.sum_eq_zero fun i _ => by
      rw [hzero ht ξ i (k := true) (notMem_empty _), mul_zero]] at h2 h3
    rw [h3, one_mul]
    exact ((mul_eq_zero.1 ((h1 x ξ p q hx hξ).symm.trans h2)).resolve_left (hσ₁ p q)).symm
  have hs' (i : Bool → β) (hi : i ≠ fun _ => s) : ∃ k, i k ∉ T := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hi
    exact ⟨k, fun h => hk (subsingleton_of_finrank_le_one b hg hT h hs)⟩
  let l₀ := F.value L₀ (fun k => k.elim) (fun _ => b.coord s)
  let l := F.value L (fun k => k.elim) (fun _ => b.coord s)
  let r (x) (ξ) := F.value R (Sum.rec x fun _ => b s) ξ
  have hval'' {x} {j D} (hx : C.IsTop g j D x) {p} (hxp : FloerSlice.HasDegree x p) {ξ q}
      (hξ : FloerSlice.HasDualDegree ξ q) : F.value X₀ x ξ = σ₀ p q (fun _ => d s) * l₀ * r x ξ ∧
        F.value X x ξ = σ p q (fun _ => d s) * l * r x ξ := by
    obtain ⟨h2, h3⟩ := hval' x ξ p q hxp hξ
    rw [Fintype.sum_eq_single (fun _ => s) fun i hi => by
      obtain ⟨k, hk⟩ := hs' i hi
      rw [hzero hx ξ i hk, mul_zero]] at h2 h3
    exact ⟨h2, h3⟩
  by_cases hl₀ : l₀ = 0
  · refine ⟨fun _ _ => 1, fun _ _ => one_ne_zero, fun x ξ p q hx hξ j D ht => ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, x i = 0 := by
      by_contra! h2
      obtain ⟨ξ', hξ', h3⟩ := exists_prod_ne_zero B hx h2
      refine mul_ne_zero (hσ₁ p p) h3 ((h1 x ξ' p p hx hξ').symm.trans ?_)
      rw [(hval'' ht hx hξ').1, hl₀, mul_zero, zero_mul]
    rw [one_mul, (F.value X).map_coord_zero i hi,
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, map_zero])]
    rfl
  · have hl : l ≠ 0 := t.value_ring_ne_zero F B hθ hg hL (hb' s) (hT' s hs) fun h => one_ne_zero
      (α := ℂ) (by
        have h2 := LinearMap.congr_fun h (b s)
        rwa [b.coord_apply, b.repr_self, Finsupp.single_eq_same] at h2)
    refine ⟨fun p q => σ p q (fun _ => d s) * l * σ₁ p q / (σ₀ p q (fun _ => d s) * l₀),
      fun p q => div_ne_zero (mul_ne_zero (mul_ne_zero (hσ p q _).2 hl) (hσ₁ p q))
        (mul_ne_zero (hσ p q _).1 hl₀), fun x ξ p q hx hξ j D ht => ?_⟩
    obtain ⟨h2, h3⟩ := hval'' ht hx hξ
    have h4 := (hσ p q fun _ => d s).1
    rw [h1 x ξ p q hx hξ] at h2
    rw [h3, div_mul_eq_mul_div, mul_assoc _ (σ₁ p q), h2]
    field_simp

end SliceCrossing

end FurtherProofs.InstantonKnot
