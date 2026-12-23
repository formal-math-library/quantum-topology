/-
The zeros of the first row are a thin subset of a graded submanifold.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.Collision
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.RootMarks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Basic
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ImageFrames

/-!
# The zeros of the first row

A graded submanifold over a fibre of the slice is half of the tangent spaces of the fibre in every
direction, so a complex hypersurface contains no open part of it.  The points of the fibre where the
first row of the polynomial of matrices vanishes at a root are such a hypersurface.

## Main results

* `SymplecticKhovanov.subset_closure_diff_of_isGrading`: complex hypersurfaces are thin.
* `SymplecticKhovanov.subset_closure_diff_rootValue`: the zeros of the first row are thin.
-/

open EmbeddedKahler Function Module Polynomial FurtherProofs.SeidelSmith SeidelSmith Set Topology
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

/-- The union of finitely many closed thin subsets is thin. -/
theorem subset_closure_diff_iUnion {X ι : Type*} [TopologicalSpace X] [Finite ι] {V : Set X}
    {Z : ι → Set X} (hZ : ∀ i, IsClosed (Z i)) (h : ∀ i, V ⊆ closure (V \ Z i)) :
    V ⊆ closure (V \ ⋃ i, Z i) := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, V ⊆ closure (V \ ⋃ i ∈ s, Z i) by simpa using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using subset_closure
  | insert a s ha ih =>
    have hO : IsOpen (⋃ i ∈ s, Z i)ᶜ := (isClosed_biUnion_finset fun i _ => hZ i).isOpen_compl
    refine ih.trans (closure_minimal (fun p hp => ?_) isClosed_closure)
    refine closure_mono ?_ (hO.inter_closure ⟨hp.2, h a hp.1⟩)
    rintro q ⟨hq, hqV, hqa⟩
    refine ⟨hqV, fun hq' => ?_⟩
    rw [Finset.set_biUnion_insert] at hq'
    exact hq'.elim hqa hq

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {d : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {V : Set E}
  {θ : E → ℝ}

omit [FiniteDimensional ℂ E] in
/-- A holomorphic map that is constant on a part of a subset has no derivative along it. -/
theorem fderiv_eq_zero_of_mem_tangent {u : E → W} {p v : E} (hu : DifferentiableAt ℂ u p)
    (hp : p ∈ V) (hv : v ∈ tangent V p) {O : Set E} (hO : O ∈ 𝓝 p) {w : W}
    (h : ∀ q ∈ V ∩ O, u q = w) : fderiv ℂ u p v = 0 := by
  have h1 := fderiv_apply_eq_of_eqOn_span (X := V ∩ O) ⟨hp, mem_of_mem_nhds hO⟩
    (by rwa [tangentConeAt_inter_nhds hO]) (hu.hasFDerivAt.restrictScalars ℝ).differentiableAt
    (differentiableAt_const w) h
  rw [(hu.hasFDerivAt.restrictScalars ℝ).fderiv] at h1
  simpa using h1

/-- **Complex hypersurfaces are thin** in graded submanifolds. -/
theorem subset_closure_diff_of_isGrading (hθ : IsGrading η V θ) {S : E → Submodule ℂ E}
    (hS : ∀ p ∈ V, finrank ℂ (S p) = d ∧ ∀ v ∈ tangent V p, v ∈ S p) {u : E → W}
    (hu : Differentiable ℂ u) (h : ∀ p ∈ V, u p = 0 → ∃ v ∈ S p, fderiv ℂ u p v ≠ 0) :
    V ⊆ closure (V \ {p | u p = 0}) := by
  intro p hp
  by_contra h1
  rw [mem_closure_iff_nhds] at h1
  push Not at h1
  obtain ⟨O, hO, h1⟩ := h1
  have h2 : ∀ q ∈ V ∩ O, u q = 0 := fun q hq => by
    by_contra h2
    exact h1.subset ⟨hq.2, hq.1, h2⟩
  obtain ⟨v, hv, hv0⟩ := h p hp (h2 p ⟨hp, mem_of_mem_nhds hO⟩)
  obtain ⟨b, hb, -⟩ := hθ.2 p hp
  have h3 : LinearIndependent ℂ fun i => (b i : E) := by
    by_contra h3
    exact hb ((η p).map_linearDependent _ h3)
  have h4 : Submodule.span ℂ (range fun i => (b i : E)) = S p := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact (hS p hp).2 _ (b i).2
    · rw [finrank_span_eq_card h3, (hS p hp).1, Fintype.card_fin]
  have h5 : Submodule.span ℂ (range fun i => (b i : E)) ≤ (fderiv ℂ u p).ker := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact fderiv_eq_zero_of_mem_tangent (hu p) hp (b i).2 hO h2
  exact hv0 (h5 (h4 ▸ hv))

/-- Complex hypersurfaces of the fibres of a submersion are thin in graded submanifolds over the
product with planes. -/
theorem subset_closure_diff_of_submersion {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {A : E → F} (hA : Differentiable ℂ A)
    (hd : finrank ℂ E = d + finrank ℂ F) {V : Set (PlaneSpace E N)}
    {η : PlaneSpace E N → PlaneSpace E N [⋀^Fin (d + N)]→ₗ[ℂ] ℂ} {θ : PlaneSpace E N → ℝ}
    (hθ : IsGrading η V θ) {a : F} (hV : ∀ p ∈ V, A p.fst = a)
    (hs : ∀ p ∈ V, Surjective (fderiv ℂ A p.fst)) {u : E → W} (hu : Differentiable ℂ u)
    (h : ∀ p ∈ V, u p.fst = 0 → ∃ v, fderiv ℂ A p.fst v = 0 ∧ fderiv ℂ u p.fst v ≠ 0) :
    V ⊆ closure (V \ {p | u p.fst = 0}) := by
  let π : PlaneSpace E N →L[ℂ] E := WithLp.fstL 2 ℂ E _
  have hAπ : ∀ p, HasFDerivAt (fun p => A (π p)) ((fderiv ℂ A (π p)).comp π) p := fun p =>
    (hA (π p)).hasFDerivAt.comp p π.hasFDerivAt
  have huπ : ∀ p, HasFDerivAt (fun p => u (π p)) ((fderiv ℂ u (π p)).comp π) p := fun p =>
    (hu (π p)).hasFDerivAt.comp p π.hasFDerivAt
  refine subset_closure_diff_of_isGrading hθ (S := fun p => ((fderiv ℂ A (π p)).comp π).ker)
    (u := fun p => u (π p)) (fun p hp => ⟨?_, fun v hv => ?_⟩) (fun p => (huπ p).differentiableAt)
    fun p hp h0 => ?_
  · have h1 := LinearMap.finrank_range_add_finrank_ker ((fderiv ℂ A (π p)).comp π).toLinearMap
    have h2 : Surjective ((fderiv ℂ A (π p)).comp π) :=
      (hs p hp).comp fun y => ⟨WithLp.toLp 2 (y, 0), rfl⟩
    rw [LinearMap.range_eq_top.2 h2, finrank_top,
      (WithLp.linearEquiv 2 ℂ (E × EuclideanSpace ℂ (Fin N))).finrank_eq, finrank_prod,
      finrank_euclideanSpace_fin, hd] at h1
    change finrank ℂ (LinearMap.ker ((fderiv ℂ A (π p)).comp π).toLinearMap) = _
    omega
  · have h1 := fderiv_eq_zero_of_mem_tangent (hAπ p).differentiableAt hp hv Filter.univ_mem
      fun q hq => hV q hq.1
    rwa [(hAπ p).fderiv] at h1
  · obtain ⟨v, hv, hv0⟩ := h p hp h0
    refine ⟨WithLp.toLp 2 (v, 0), hv, ?_⟩
    rw [(huπ p).fderiv]
    exact hv0

variable {n : ℕ} {c : Fin (2 * n) → ℂ}

/-- Where the first row vanishes at a root, it is changed by a tangent vector of the fibre, the
commutator with a nilpotent matrix. -/
theorem exists_valueEntry_ne_zero (hc : Injective c) {Q : Slice n} (hQ : Q ∈ fibre n c)
    {k : Fin (2 * n)} (h : rootValue c Q k 0 = 0) :
    ∃ v : Slice n, fderiv ℂ (adjointQuotient n) Q v = 0 ∧
      ∃ b, valueEntry (centred c k) 0 b v ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_tail_eq (n := n)
    (T := !![tail Q 1 0, tail Q 1 1 - tail Q 0 0; 0, -tail Q 1 0]) (fun a b => by
      have h1 := degree_tail_lt Q
      fin_cases a <;> fin_cases b
      · exact h1 1 0
      · exact (degree_sub_le _ _).trans_lt (max_lt (h1 1 1) (h1 0 0))
      · simp
      · simpa using h1 1 0) (by simp)
  have h1 : ∀ a b, blockPolynomial Q a b = Matrix.scalar (Fin 2) (X ^ n) a b - tail Q a b :=
    fun a b => rfl
  refine ⟨v, funext fun j => ?_, ?_⟩
  · have h2 : mixedDet (blockPolynomial Q) (tail v) = 0 := by
      simp [mixedDet, h1, hv]
      ring
    rw [fderiv_adjointQuotient_apply, h2]
    simp
  · by_contra! h2
    refine (rootValue_mem hc hQ k).1 ?_
    have h3 : ∀ a b, rootValue c Q k a b = (blockPolynomial Q a b).eval (centred c k) :=
      fun a b => rfl
    have h4 := congrFun h 0
    have h5 := h2 0
    have h6 := h2 1
    rw [h3] at h4
    simp [valueEntry_apply, hv, h1] at h4 h5 h6
    ext a b
    fin_cases a
    · exact congrFun h b
    · fin_cases b
      · simp [h3, h1, h5]
      · simp [h3, h1]
        linear_combination h4 + h6

/-- The values at the roots are affine functions. -/
theorem hasFDerivAt_rootValue (Q : Slice n) (k : Fin (2 * n)) (a : Fin 2) :
    HasFDerivAt (fun Q : Slice n => rootValue c Q k a)
      (ContinuousLinearMap.pi (valueEntry (centred c k) a)) Q := by
  refine hasFDerivAt_pi.2 fun b => ?_
  have h1 : (fun Q : Slice n => rootValue c Q k a b) = fun Q =>
      (Matrix.scalar (Fin 2) (X ^ n) a b).eval (centred c k) + valueEntry (centred c k) a b Q :=
    funext fun Q => (eval_sub _ _ _).trans (sub_eq_add_neg _ _)
  rw [h1]
  exact (valueEntry (centred c k) a b).hasFDerivAt.const_add _

/-- **The zeros of the first row are thin** in the graded submanifolds over the fibre. -/
theorem subset_closure_diff_rootValue (hn : 1 ≤ n) (hc : Injective c) {N : ℕ}
    {V : Set (PlaneSpace (Slice n) N)} {θ : PlaneSpace (Slice n) N → ℝ}
    (hV : V ⊆ overPlanes (fibre n c) N) (hθ : IsGrading (planeVolume N (fibreVolume n)) V θ) :
    V ⊆ closure (V \ {p | ∃ k, rootValue c p.fst k 0 = 0}) := by
  have hu : ∀ k, Differentiable ℂ fun Q : Slice n => rootValue c Q k 0 := fun k Q =>
    (hasFDerivAt_rootValue Q k 0).differentiableAt
  have hA : ∀ p ∈ V, fibreEquation n (c, p.fst) = 0 := fun p hp =>
    (mem_fibre_iff_fibreEquation hn c _).1 (hV hp)
  rw [ofPred_exists]
  refine subset_closure_diff_iUnion (fun k => isClosed_eq ((hu k).continuous.comp
    (WithLp.continuous_fst ..)) continuous_const) fun k => ?_
  refine subset_closure_diff_of_submersion ((contDiff_adjointQuotient n).differentiable (by simp))
    (by rw [finrank_slice, finrank_fin_fun]) hθ
    (a := fun k => (∏ j, (X - C (centred c j))).coeff k) (fun p hp => sub_eq_zero.1 (hA p hp))
    (fun p hp => ?_) (hu k) fun p hp h => ?_
  · have h1 := surjective_fderiv_fibreEquation hn hc (hA p hp)
    rwa [show (fun y => fibreEquation n (c, y)) = fun y => adjointQuotient n y -
      fun k : Fin (2 * n - 1) => (∏ j, (X - C (centred c j))).coeff k from rfl,
      fderiv_sub_const] at h1
  · obtain ⟨v, hv, b, hb⟩ := exists_valueEntry_ne_zero hc (hV hp) h
    refine ⟨v, hv, fun h2 => hb ?_⟩
    rw [(hasFDerivAt_rootValue p.fst k 0).fderiv] at h2
    exact congrFun h2 b

end SymplecticKhovanov
