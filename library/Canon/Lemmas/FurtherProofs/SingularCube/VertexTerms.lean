/-
The perturbations of a vertex of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeTerms
import Canon.Lemmas.FurtherProofs.SingularCube.VertexSlice
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.BanachSpace
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.DetectingSpace

/-!
# The perturbations of a vertex

Banach spaces of holonomy perturbations of a link with an arc give spaces of perturbations of its
slice.

## Main definition

* `FurtherProofs.SingularCube.VertexSlice.HasTerms S V F C`: the space `V` is that of the series
  of the cylinder functions `F` with the weights `C`.

## Main results

* `FurtherProofs.SingularCube.VertexSlice.HasTerms.exists_isTermOf`: the gradients.
* `FurtherProofs.SingularCube.VertexSlice.exists_hasTerms`: **finitely many tame perturbations**
  lie in one such space.
-/

open Set SingularInstanton TopologicalSpace
open scoped Manifold NNReal Quaternion
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (formMap growthBelow)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o} {K : FloerSlice}
  {s : P.Crossing → Fin 2}

namespace VertexSlice

/-- **The functions of the perturbations** in the space `V` at a vertex: the elements of the space
are the gradients of the sums of multiples of the official perturbation and of the cylinder
functions `F`, with the weights `C`.  The terms of the space are dense among the gradients of the
cylinder functions over the complement of the link. -/
structure HasTerms (S : VertexSlice X K s) (V : TermSpace K.datum) (F : ℕ → Form → ℝ)
    (C : ℕ → ℝ) : Prop where
  isPerturbationSpace :
    IsPerturbationSpace (X.ball s).arcLink.complement (X.aux s).metric (X.model s) F C
  exists_function_eq (a : ℝ) (x : SumSpace) : ∃ Q : SliceTerm S.bundle, Q.IsSmoothTerm ∧
    (∀ B ∈ configurationSpace (X.ball s).arcLink.complement (X.aux s).metric (X.model s),
      Q.function (toForm (X.ball s).arcLink.complement S.matrix S.point S.bundle (B - X.model s)) =
        a * (X.aux s).perturbation B + ∑' k, x k / C k * F k B) ∧
    ∀ A, S.bundle.IsConnection A → ∀ y, V.value a x (S.isTurn.carry A) y =
      formMap 1 ((S.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Q.toFun A y)
  exists_areDense : ∃ (U : Opens (RegularPart (𝓡 3) K.Space)) (o : Manifold.Orientation (𝓡 3) U)
    (e : OrientedFrame o) (A₀ : InstantonFloer.Closed.Form U) (P : ℕ → SliceTerm S.bundle),
      S.bundle.IsPart e A₀ ∧ SliceTerm.AreDense e A₀ P ∧ ∀ k A y,
        (V.term k).toFun (S.isTurn.carry A) y =
          formMap 1 ((S.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ((P k).toFun A y)

variable {S : VertexSlice X K s}

/-- The gradients of the perturbations. -/
theorem HasTerms.exists_isTermOf {V : TermSpace K.datum} {F : ℕ → Form → ℝ} {C : ℕ → ℝ}
    (h : S.HasTerms V F C) (a : ℝ) (x : SumSpace) :
    ∃ Q : SliceTerm S.bundle, Q.IsSmoothTerm ∧
      IsTermOf (X.ball s).arcLink.complement S.matrix S.point (X.aux s).metric (X.model s)
        (fun B => a * (X.aux s).perturbation B + ∑' k, x k / C k * F k B) Q ∧
      ∀ A, S.bundle.IsConnection A → ∀ y, V.value a x (S.isTurn.carry A) y =
        formMap 1 ((S.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Q.toFun A y) := by
  have := S.compactSpace
  obtain ⟨Q, hQ, hf, h1⟩ := h.exists_function_eq a x
  exact ⟨Q, hQ, S.isCarriedFrom.isSphere.isTermOf hf, h1⟩

end VertexSlice

/-- The coefficients of the elements of a ball in a space of perturbations have bounded sums. -/
private theorem exists_sum_le {C : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hC : ∀ i, c ≤ C i) {d : ℕ → ℝ≥0}
    (hd : d ∈ growthBelow fun i => (C i).toNNReal) (D : ℝ≥0) : ∃ B : ℝ≥0,
      ∀ x : SumSpace, ‖x‖₊ ≤ D → ∀ s : Finset ℕ, ∑ i ∈ s, ‖x i / C i‖₊ * d i ≤ B := by
  obtain ⟨K, hK⟩ := hd 1
  have h0 (i) : 0 < C i := hc.trans_le (hC i)
  refine ⟨K * (c.toNNReal⁻¹ + 1) * D, fun x hx s => ?_⟩
  have h1 (i : ℕ) : ‖x i / C i‖₊ * d i ≤ K * (c.toNNReal⁻¹ + 1) * ‖x i‖₊ := by
    have h2 : (C i).toNNReal⁻¹ * d i ≤ K * (c.toNNReal⁻¹ + 1) := by
      refine (mul_le_mul_right ((pow_one (d i)).symm.trans_le (hK i)) _).trans ?_
      rw [mul_left_comm, mul_add, mul_one, inv_mul_cancel₀ (Real.toNNReal_pos.2 (h0 i)).ne']
      exact mul_le_mul_right (add_le_add_left (inv_anti₀ (Real.toNNReal_pos.2 hc)
        (Real.toNNReal_le_toNNReal (hC i))) _) _
    rw [nnnorm_div, Real.nnnorm_of_nonneg (h0 i).le, div_eq_mul_inv, ← Real.toNNReal_of_nonneg,
      mul_assoc, mul_comm]
    exact mul_le_mul_left h2 _
  have h2 : ∑ i ∈ s, ‖x i‖₊ ≤ ‖x‖₊ := by
    rw [← NNReal.coe_le_coe]
    simpa using lp.sum_rpow_le_norm_rpow (p := 1) (by norm_num) x s
  calc _ ≤ ∑ i ∈ s, K * (c.toNNReal⁻¹ + 1) * ‖x i‖₊ := Finset.sum_le_sum fun i _ => h1 i
    _ = K * (c.toNNReal⁻¹ + 1) * ∑ i ∈ s, ‖x i‖₊ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_right (h2.trans hx) _

/-- **Finitely many tame perturbations** of a vertex lie in one space of perturbations of its
slice. -/
theorem VertexSlice.exists_hasTerms (S : VertexSlice X K s) {ι : Type*} [Finite ι]
    {f : ι → Form → ℝ} (hf : ∀ i, IsTame (X.ball s).arcLink.complement (X.aux s).metric (X.model s)
      (f i)) :
    ∃ (V : TermSpace K.datum) (F : ℕ → Form → ℝ) (C : ℕ → ℝ) (x : ι → SumSpace), S.HasTerms V F C ∧
      ∀ i, ∀ B ∈ configurationSpace (X.ball s).arcLink.complement (X.aux s).metric (X.model s),
        ∑' k, x i k / C k * F k B = f i B := by
  have := S.compactSpace
  have h := S.isCarriedFrom.isSphere
  have hT := S.isTurn
  obtain ⟨-, -, hG, -, -, hA, -⟩ := (X.aux s).isAdmissible
  obtain ⟨U, o, e, hU, he⟩ := h.exists_isPart S.mem_regular
  obtain ⟨F, C, x, hF, hx, hd⟩ := h.exists_isTameSpace_areDense hU he hG hA hf
  obtain ⟨P, hP, hPF, hPC⟩ := h.exists_sliceTerms_of_isTameSpace S.mem_regular hF
  obtain ⟨⟨c, hc, hC⟩, hD⟩ := IsSphere.weights_of_isTameSpace hF
  have h0 (k : ℕ) : 0 < C k := hc.trans_le (hC k)
  obtain ⟨_, hg⟩ := hT.exists_sliceTerm
  choose g hg using hg
  -- the series, with one bound for all elements of a ball
  have hW (D : ℝ≥0) : ∃ M : ℝ≥0, ∀ x : SumSpace, ‖x‖₊ ≤ D → ∃ W : SliceTerm S.bundle,
      W.IsSmoothTerm ∧ W.majorant.bound ≤ M ∧ ∀ A, S.bundle.IsConnection A →
        HasSum (fun k => x k / C k * (P k).function A) (W.function A) ∧
        ∀ y, HasSum (fun k => (x k / (C k).toNNReal) • (g (P k)).toFun (hT.carry A) y)
          (formMap 1 ((S.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (W.toFun A y)) := by
    obtain ⟨M, hM⟩ := SliceTerm.exists_forall_tsum_of_mem hP hD hPC
      (𝓒 := (fun (x : SumSpace) k => x k / C k) '' {x | ‖x‖₊ ≤ D}) fun d hd => by
        obtain ⟨B, hB⟩ := exists_sum_le hc hC hd D
        exact ⟨B, forall_mem_image.2 hB⟩
    refine ⟨M 0, fun x hx => ?_⟩
    obtain ⟨W, h1, h2, -, h3⟩ := hM _ ⟨x, hx, rfl⟩
    refine ⟨W, h1, (h2 0).majorant_bound_le, fun A hA => ⟨(h3 A hA).1, fun y => ?_⟩⟩
    simpa only [(hg _).2.2.2, Real.coe_toNNReal _ (h0 _).le, map_smul] using
      ((h3 A hA).2.1 y).mapL (formMap 1 ((S.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]))
  refine ⟨{ term := fun k => g (P k)
            weight := fun k => (C k).toNNReal
            weight_pos := fun k => Real.toNNReal_pos.2 (h0 k)
            exists_hasSum := fun D => ?_
            detects := ?_ }, F, C, x, ⟨hF.isPerturbationSpace hG hA, fun a x => ?_,
              U, o, e, _, P, he, hd P hPF, fun k => (hg (P k)).2.2.2⟩, hx⟩
  · obtain ⟨M, hM⟩ := hW D
    refine ⟨M, fun x hx => ?_⟩
    obtain ⟨W, -, h1, h2⟩ := hM x hx
    refine ⟨g W, (congrArg _ (hg W).2.1.1).trans_le h1, hT.carry.surjective.forall.2
      fun A hA y => ?_⟩
    rw [(hg W).2.2.2]
    exact (h2 A (hT.isConnection_carry.1 hA)).2 y
  · have h1 := hT.detects_image ((hd P hPF).detects he) fun S => (hg S).2.2.2
    rwa [← range_comp] at h1
  · obtain ⟨M, hM⟩ := hW ‖x‖₊
    obtain ⟨W, hWs, -, hW⟩ := hM x le_rfl
    obtain ⟨Q, hQ, hQf⟩ := h.exists_sliceTerm_of_isTame S.mem_regular (X.isTame s)
    refine ⟨a • Q + W, SliceTerm.isSmoothTerm_ofField
      ((SliceTerm.isSmoothTerm_ofField (hQ.smul a)).add hWs), fun B hB => ?_, fun A hA y => ?_⟩
    · rw [SliceTerm.add_function, SliceTerm.smul_function, hQf B hB,
        ← (hW _ (h.isConnection_toForm hB)).1.tsum_eq]
      simp only [hPF _ B hB]
    · have h1 : S.term.toFun A = Q.toFun A :=
        h.form_eq_of_eqOn (S.term.isConnection hA).1 (Q.isConnection hA).1 fun y hy => by
          have h1 := (S.isCarriedFrom.isTermOf _ (h.add_ofForm_mem hA) y hy).trans
            (h.isTermOf hQf _ (h.add_ofForm_mem hA) y hy).symm
          rwa [add_sub_cancel_left, h.toForm_ofForm hA] at h1
      have h2 := hT.toFun_carry (N := S.datum) (P := K.datum.term) S.isCarriedFrom.function_eq hA y
      change a • K.datum.term.toFun (hT.carry A) y + ∑' k, _ = _
      rw [h2, ((hW A hA).2 y).tsum_eq, ← map_smul, ← map_add, h1]
      rfl

end FurtherProofs.SingularCube
