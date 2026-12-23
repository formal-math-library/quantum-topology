/-
The linearised equations along a family of solutions on a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.NearLinearization
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyVelocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FrameChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SolutionSigns

/-!
# Positive families near a solution

Along a smooth family of solutions on a closed four-manifold the linearised equations, with the
inner products with the derivatives of the family as further conditions, are continuous.  So their
signs are constant near a solution where they are invertible, and through each regular solution
there is a positive family.

## Main results

* `FurtherProofs.InstantonKnot.Family.Signs.eventually_sgn_eq`: the signs along a family.
* `FurtherProofs.InstantonKnot.Family.exists_isPositiveFamily_of_injective`: positive families.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory Module Function Filter Topology
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Operators with further conditions depend continuously on the conditions. -/
private theorem continuous_withVectors {X Y Z Φ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {k : ℕ} :
    Continuous fun p : (X →L[ℝ] Y × Φ) × (X →L[ℝ] Z →L[ℝ] ℝ) × (Fin k → Z) =>
      withVectors p.1 p.2.1 p.2.2 := by
  have h1 (p : (X →L[ℝ] Y × Φ) × (X →L[ℝ] Z →L[ℝ] ℝ) × (Fin k → Z)) :
      withVectors p.1 p.2.1 p.2.2 = (ContinuousLinearEquiv.prodAssoc ℝ Y Φ _).toContinuousLinearMap
        ∘L p.1.prod (∑ i, (p.2.1.flip (p.2.2 i)).smulRight (EuclideanSpace.single i (1 : ℝ))) := by
    refine ContinuousLinearMap.ext fun x => Prod.ext rfl (Prod.ext rfl (PiLp.ext fun i => ?_))
    simp [withVectors, Pi.single_apply]
  simp only [h1]
  refine continuous_const.clm_comp ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
    (continuous_fst.prodMk (continuous_finsetSum _ fun i _ => ?_)))
  have h2 : Continuous fun p : (X →L[ℝ] Y × Φ) × (X →L[ℝ] Z →L[ℝ] ℝ) × (Fin k → Z) =>
      p.2.1.flip (p.2.2 i) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ X Z ℝ).continuous.comp (continuous_fst.comp continuous_snd))
      |>.clm_apply ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  exact ((ContinuousLinearMap.smulRightL ℝ X (EuclideanSpace ℝ (Fin k))).flip
    (EuclideanSpace.single i 1)).continuous.comp h2

private theorem continuousAt_withVectors {S W X Y Z Φ : Type*} [TopologicalSpace S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {k : ℕ} {L : S → X →L[ℝ] Y × Φ}
    {q : S → W →L[ℝ] Z →L[ℝ] ℝ} {b : S → Fin k → Z} {s : S} (hL : ContinuousAt L s)
    (hq : ContinuousAt q s) (j : X →L[ℝ] W) (hb : ContinuousAt b s) :
    ContinuousAt (fun u => withVectors (L u) (q u ∘L j) (b u)) s :=
  continuous_withVectors.continuousAt.comp
    (hL.prodMk ((hq.clm_comp continuousAt_const).prodMk hb))

/-- **Inner products with a basis of the kernel** complete an operator which is onto. -/
private theorem isInvertible_withVectors {U X Y Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
    (e : Basis (Fin k) ℝ U) {L : X →L[ℝ] Y × Unit} (hs : Surjective L)
    (hk : finrank ℝ L.ker = k) (hk0 : k ≠ 0) {j : U →L[ℝ] X} (hj : Injective j)
    (hj0 : ∀ v, L (j v) = 0) {q : X →L[ℝ] Z →L[ℝ] ℝ} {b : Fin k → Z}
    (hq : ∀ v, (∀ i, q (j v) (b i) = 0) → v = 0) : (withVectors L q b).IsInvertible := by
  have hU : finrank ℝ U = k := finrank_eq_card_basis e |>.trans (Fintype.card_fin k)
  have : FiniteDimensional ℝ U := .of_basis e
  have : FiniteDimensional ℝ L.ker := Module.finite_of_finrank_pos (hk ▸ Nat.pos_of_ne_zero hk0)
  have hker (x : X) (hx : L x = 0) : ∃ v, j v = x := by
    have h1 : j.range = L.ker := Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact hj0 v) (by
        rw [hk, ← hU]
        exact LinearMap.finrank_range_of_inj hj)
    exact h1.symm.le (show x ∈ L.ker from hx)
  let A : U →ₗ[ℝ] Fin k → ℝ := LinearMap.pi fun i => (q.flip (b i) ∘L j).toLinearMap
  have hA : Surjective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hU, finrank_fin_fun])).1 ((injective_iff_map_eq_zero A).2 fun v hv =>
      hq v fun i => congrFun hv i)
  have h1 (x : X) :
      withVectors L q b x = ((L x).1, (L x).2, WithLp.toLp 2 fun i => q x (b i)) := rfl
  refine ⟨.ofBijective _ (LinearMap.ker_eq_bot'.2 fun x hx => ?_)
    (LinearMap.range_eq_top.2 fun y => ?_), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  · have h2 : withVectors L q b x = 0 := hx
    rw [h1] at h2
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
    obtain ⟨v, rfl⟩ := hker x (Prod.ext h2 rfl)
    rw [hq v fun i => congrArg (fun z => z.2 i) h3, map_zero]
  · obtain ⟨x, hx⟩ := hs (y.1, ())
    obtain ⟨v, hv⟩ := hA fun i => y.2.2 i - q x (b i)
    refine ⟨x + j v, (h1 _).trans (Prod.ext ?_ (Prod.ext rfl (PiLp.ext fun i => ?_)))⟩
    · rw [map_add, hj0, add_zero, hx]
    · show q (x + j v) (b i) = y.2.2 i
      have h2 : q (j v) (b i) = y.2.2 i - q x (b i) := congrFun hv i
      rw [map_add, add_apply, h2, add_sub_cancel]

/-- The reflection of one coordinate. -/
private theorem exists_reflection {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] {k : ℕ} (e : Basis (Fin k) ℝ U) (i₀ : Fin k) :
    ∃ R : U ≃L[ℝ] U, LinearMap.det R.toLinearMap = -1 ∧
      ∀ v i, e.repr (R v) i = if i = i₀ then -e.repr v i else e.repr v i := by
  let w (i : Fin k) : ℝ := if i = i₀ then -1 else 1
  let D : U →ₗ[ℝ] U := Matrix.toLin e e (Matrix.diagonal w)
  have hD (v : U) (i : Fin k) : e.repr (D v) i = w i * e.repr v i := by
    simp [D, Matrix.toLin_apply, Matrix.mulVec_diagonal, Finsupp.single_apply]
  have hD' : Involutive D := fun v => e.repr.injective (Finsupp.ext fun i => by
    rw [hD, hD]
    by_cases hi : i = i₀ <;> simp [w, hi])
  refine ⟨(LinearEquiv.ofInvolutive D hD').toContinuousLinearEquiv, ?_, fun v i => ?_⟩
  · refine (LinearMap.det_toLin e (Matrix.diagonal w)).trans ?_
    rw [Matrix.det_diagonal]
    simp [w]
  · refine (hD v i).trans ?_
    by_cases hi : i = i₀ <;> simp [w, hi]

/-- The opposite of one vector gives the opposite sign. -/
private theorem signOf_withVectors_eq_neg {Λ X Y Z S : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace S] {D : S → X →L[ℝ] Y}
    (o : Orientation D) {z : S} {k : ℕ} {L : Λ × X →L[ℝ] Y × Unit} {q : Λ × X →L[ℝ] Z →L[ℝ] ℝ}
    {b b' : Fin k → Z} {i₀ : Fin k} (hb : ∀ i, b' i = if i = i₀ then -b i else b i)
    (hz : .fst ℝ Y _ ∘L withVectors L q b ∘L .inr ℝ Λ X = D z)
    (h : (withVectors L q b).IsInvertible) : (withVectors L q b').IsInvertible ∧
      o.signOf z (withVectors L q b') = -o.signOf z (withVectors L q b) := by
  obtain ⟨R, hR, hRi⟩ := exists_reflection (EuclideanSpace.basisFun (Fin k) ℝ).toBasis i₀
  let β := (ContinuousLinearEquiv.refl ℝ Unit).prodCongr R
  have : Module.Free ℝ Unit := .of_subsingleton ℝ Unit
  have hβ : LinearMap.det β.toLinearMap = -1 :=
    (LinearMap.det_prodMap LinearMap.id R.toLinearMap).trans (by rw [hR, LinearMap.det_id, one_mul])
  have h1 : withVectors L q b' = (ContinuousLinearMap.id ℝ Y).prodMap (β : _ →L[ℝ] _) ∘L
      withVectors L q b := by
    refine ContinuousLinearMap.ext fun x => Prod.ext rfl (Prod.ext rfl (PiLp.ext fun i => ?_))
    refine Eq.trans ?_ (hRi (withVectors L q b x).2.2 i).symm
    show q x (b' i) = if i = i₀ then -q x (b i) else q x (b i)
    rw [hb]
    split_ifs
    · rw [map_neg]
    · rfl
  rw [h1, o.signOf_prodMap_comp hz h β, hβ]
  exact ⟨.comp ⟨(ContinuousLinearEquiv.refl ℝ Y).prodCongr β, rfl⟩ h, by simp⟩

/-- Bilinear maps which depend continuously on a parameter. -/
private theorem continuous_add_bilinearComp {S X Y : Type*} [TopologicalSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : X →L[ℝ] X →L[ℝ] ℝ) (B : Y →L[ℝ] Y →L[ℝ] ℝ) {A : S → X →L[ℝ] Y} (hA : Continuous A) :
    Continuous fun l => C + B.bilinearComp (A l) (A l) :=
  continuous_const.add ((ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).continuous.comp
    (((ContinuousLinearMap.flipₗᵢ ℝ X Y ℝ).continuous.comp
      (continuous_const.clm_comp hA)).clm_comp hA))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] {P : Family F Λ} {K : Set (Λ × (M → FormSpace))} {V : Set U}
  {γ : U → (P.problem fun _ _ => ()).SolutionSpace K} {s : U}

namespace Family

omit [T2Space M] in
/-- The inner products depend continuously on the metric. -/
theorem continuous_product (P : Family F Λ) : Continuous P.product := by
  exact continuous_add_bilinearComp _ _ (P.spaces.continuous_embedding.clm_comp continuous_const)

/-- The linearised equations along a smooth family of solutions are continuous. -/
private theorem continuousAt_linearization (hV : IsOpen V)
    (hf : F.forms.IsSmoothFamily V fun u => (γ u).field)
    (hp : ContDiffOn ℝ ∞ (fun u => (γ u).parameter) V) (hs : s ∈ V) :
    ContinuousAt (fun u => (P.problem fun _ _ => ()).linearization ((γ u).parameter, (γ u).field))
      s := by
  have hc := F.theory.isCondition_of_subsingleton fun (_ : Λ) (_ : M → FormSpace) => ()
  have hz := (γ s).isSolution
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨j, hj, h1, h2⟩ := Problem.SolutionSpace.exists_isTranslate hV hf s
  obtain ⟨Ψ, hΨ, hΨ'⟩ := P.exists_isSliceMap hc hz.isField
    (by rw [hz.equation_eq_zero]; exact MemLp.zero) hC
  have h3 := P.isLinearization hz.isField hΨ' (hΨ.differentiable two_ne_zero 0)
  have h4 : Tendsto (fun u => ((γ u).parameter - (γ s).parameter, j u)) (𝓝 s) (𝓝 0) := by
    have h5 : (fun x => imaginaryPart ((γ s).field x - (γ s).field x)) = 0 :=
      funext fun x => by rw [sub_self, map_zero, Pi.zero_apply]
    have h6 : j s = 0 := Subtype.ext ((h5 ▸ h1 s hs).eq .zero)
    have h7 : ContinuousAt (fun u => ((γ u).parameter - (γ s).parameter, j u)) s :=
      ((hp.continuousOn.continuousAt (hV.mem_nhds hs)).sub continuousAt_const).prodMk
        (hj.continuousOn.continuousAt (hV.mem_nhds hs))
    rw [ContinuousAt, sub_self, h6] at h7
    exact h7
  refine (continuousAt_def.2 fun N hN => ?_ : ContinuousAt (fun u =>
    (P.problem fun _ _ => ()).linearization ((γ u).parameter, (γ u).field)) s)
  rw [h3.linearization_eq] at hN
  filter_upwards [h4.eventually (hΨ'.eventually_linearization_mem (hΨ.of_le one_le_two)
    P.isSmoothFamily_metric P.isCompact_core (fun l _ hx => P.metric_eq_one l hx) hz.isField.1.1 hC
      hN), hV.mem_nhds hs] with u h5 hu
  obtain ⟨w, hw, hy⟩ := h2 u hu
  obtain ⟨L, hL⟩ := P.exists_isLinearization hc (γ u).isSolution.isField hC
  rw [mem_preimage, hL.linearization_eq]
  exact h5 w L hw ((congrArg ((P.problem fun _ _ => ()).IsLinearization · L) hy).mp hL)

omit [FiniteDimensional ℝ Λ] in
/-- The derivatives of a smooth family of solutions are continuous. -/
theorem continuousOn_velocity (hV : IsOpen V)
    (hf : F.forms.IsSmoothFamily V fun u => (γ u).field)
    (hp : ContDiffOn ℝ ∞ (fun u => (γ u).parameter) V) :
    ContinuousOn (Problem.SolutionSpace.velocity γ) V := by
  intro s hs
  obtain ⟨j, hj, -, h2⟩ := Problem.SolutionSpace.exists_isTranslate hV hf s
  have h3 : ∀ u ∈ V, Problem.SolutionSpace.velocity γ u =
      (fderiv ℝ (fun u => (γ u).parameter) u).prod
        (F.imaginaryForms.jetValue ∘L fderiv ℝ j u) := fun u hu => by
    have h4 : HasFDerivAt (fun v => ((γ v).parameter,
        F.theory.difference (γ u).field (γ v).field)) ((fderiv ℝ (fun u => (γ u).parameter) u).prod
          (F.imaginaryForms.jetValue ∘L fderiv ℝ j u)) u := by
      refine ((((hp.contDiffAt (hV.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt).prodMk
        (F.imaginaryForms.jetValue.hasFDerivAt.comp u ((((hj.contDiffAt
          (hV.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt).sub_const (j u))))
            |>.congr_of_eventuallyEq ?_
      filter_upwards [hV.mem_nhds hu] with v hv
      exact Prod.ext rfl (Theory.IsTranslate.difference_eq (h2 u hu) (h2 v hv))
    exact h4.fderiv
  have h4 : ContinuousOn (fun u => (fderiv ℝ (fun u => (γ u).parameter) u).prod
      (F.imaginaryForms.jetValue ∘L fderiv ℝ j u)) V :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
      ((hp.continuousOn_fderiv_of_isOpen hV (by simp)).prodMk
        (continuousOn_const.clm_comp (hj.continuousOn_fderiv_of_isOpen hV (by simp))))
  exact (h4 s hs).congr h3 (h3 s hs)

variable [BoundarylessManifold I M] {S : Set (M → FormSpace)} {k : ℕ}

/-- The framed equations along a smooth family of solutions are continuous. -/
private theorem continuousAt_framedOperator (hV : IsOpen V)
    (hf : F.forms.IsSmoothFamily V fun u => (γ u).field)
    (hp : ContDiffOn ℝ ∞ (fun u => (γ u).parameter) V) (hs : s ∈ V) (e : Fin k → U) :
    ContinuousAt (fun u => P.framedOperator ((γ u).parameter, (γ u).field) fun i =>
      Problem.SolutionSpace.velocity γ u (e i)) s := by
  have h1 := continuousAt_linearization hV hf hp hs
  have h2 : ContinuousAt (fun u => P.product (γ u).parameter) s :=
    P.continuous_product.continuousAt.comp (f := fun u => (γ u).parameter)
      (hp.continuousOn.continuousAt (hV.mem_nhds hs))
  have h3 : ContinuousAt (fun u => fun i => Problem.SolutionSpace.velocity γ u (e i)) s :=
    continuousAt_pi.2 fun i => ((continuousOn_velocity hV hf hp).continuousAt
      (hV.mem_nhds hs)).clm_apply continuousAt_const
  exact continuousAt_withVectors h1 h2 _ h3

omit [I.Boundaryless] in
/-- The framed equation in the direction of the fields. -/
private theorem fst_comp_framedOperator (z : (P.problem fun _ _ => ()).SolutionSpace K)
    (b : Fin k → Λ × Lp (ImaginaryForm 4) 2 T.volume) :
    .fst ℝ _ _ ∘L P.framedOperator (z.parameter, z.field) b ∘L .inr ℝ Λ _ =
      (P.problem fun _ _ => ()).fieldOperator (z.parameter, z.field) := by
  obtain ⟨C, hC⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  obtain ⟨L, hL⟩ := P.exists_isLinearization (z := (z.parameter, z.field))
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) z.isSolution.isField
      (F.imaginaryForms.isEmbedded hC)
  have h1 := (fst_comp_withVectors L (P.product z.parameter ∘L
    (ContinuousLinearMap.id ℝ Λ).prodMap F.imaginaryForms.jetValue) b).trans
      (fst_comp_eq_fieldOperator hL z.isSolution.isField)
  rwa [← hL.linearization_eq] at h1

/-- **The signs along a smooth family of solutions** are constant near a solution where the framed
equation is invertible. -/
theorem Signs.eventually_sgn_eq (o : P.Signs S)
    (hS : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, z.field ∈ S) (hV : IsOpen V)
    (hf : F.forms.IsSmoothFamily V fun u => (γ u).field)
    (hp : ContDiffOn ℝ ∞ (fun u => (γ u).parameter) V) (hs : s ∈ V) {e : Fin k → U}
    (h : (P.framedOperator ((γ s).parameter, (γ s).field) fun i =>
      Problem.SolutionSpace.velocity γ s (e i)).IsInvertible) :
    ∀ᶠ u in 𝓝 s, (P.framedOperator ((γ u).parameter, (γ u).field) fun i =>
        Problem.SolutionSpace.velocity γ u (e i)).IsInvertible ∧
      o.sgn ((γ u).parameter, (γ u).field) (P.framedOperator ((γ u).parameter, (γ u).field) fun i =>
        Problem.SolutionSpace.velocity γ u (e i)) = o.sgn ((γ s).parameter, (γ s).field)
          (P.framedOperator ((γ s).parameter, (γ s).field) fun i =>
            Problem.SolutionSpace.velocity γ s (e i)) := by
  let f (z : (P.problem fun _ _ => ()).SolutionSpace K) : T.FieldSpace {z | z.2 ∈ S} :=
    ⟨(z.parameter, z.field), hS z⟩
  have h1 : ContinuousAt (fun u => f (γ u)) s := by
    have h2 : Continuous f := Isometry.continuous fun _ _ => rfl
    exact h2.continuousAt.comp ((Problem.SolutionSpace.locallyLipschitzOn hV hf
      hp).continuousOn.continuousAt (hV.mem_nhds hs))
  have h2 := continuousAt_framedOperator hV hf hp hs e
  have h3 (u : U) (A : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume ×
      (Unit × EuclideanSpace ℝ (Fin k))) : o.sgn ((γ u).parameter, (γ u).field) A =
        o.signOf (f (γ u)) A := dif_pos (hS (γ u))
  filter_upwards [h2.eventually h.eventually_nhds, (h1.prodMk h2).eventually
    (o.eventually_signOf_eq (fst_comp_framedOperator (γ s) _) h)] with u h4 h5
  rw [h3, h3]
  exact ⟨h4, h5 (fst_comp_framedOperator (γ u) _)⟩

omit [I.Boundaryless] [T2Space M] in
/-- The inner products are definite. -/
private theorem eq_zero_of_product_eq_zero {l : Λ} {x : Λ × Lp (ImaginaryForm 4) 2 T.volume}
    (h : P.product l x x = 0) : x = 0 := by
  have h1 : inner ℝ (toEuclidean x.1) (toEuclidean x.1) +
      inner ℝ (P.spaces.embedding l x.2) (P.spaces.embedding l x.2) = 0 := h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    norm_eq_zero, norm_eq_zero] at h1
  exact Prod.ext (toEuclidean.injective (h1.1.trans (map_zero _).symm))
    (P.spaces.injective_embedding l (h1.2.trans (map_zero _).symm))

omit [I.Boundaryless] [FiniteDimensional ℝ U] in
/-- The framed equation at a regular solution, where the derivatives of the family are a basis of
the kernel. -/
private theorem isInvertible_framedOperator (e : Basis (Fin k) ℝ U)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization ((γ s).parameter, (γ s).field) L)
    (hL' : Surjective L) (hk : finrank ℝ L.ker = k) (hk0 : k ≠ 0)
    {j : U →L[ℝ] Λ × F.imaginaryForms.jets} (hj : Injective j) (hj0 : ∀ v, L (j v) = 0)
    (hv : ∀ v, Problem.SolutionSpace.velocity γ s v =
      ((j v).1, F.imaginaryForms.jetValue (j v).2)) :
    (P.framedOperator ((γ s).parameter, (γ s).field) fun i =>
      Problem.SolutionSpace.velocity γ s (e i)).IsInvertible := by
  have h1 : (withVectors L (P.product (γ s).parameter ∘L
      (ContinuousLinearMap.id ℝ Λ).prodMap F.imaginaryForms.jetValue) fun i =>
        Problem.SolutionSpace.velocity γ s (e i)).IsInvertible := by
    refine isInvertible_withVectors e hL' hk hk0 hj hj0 fun v hv0 => ?_
    have h2 : (P.product (γ s).parameter (Problem.SolutionSpace.velocity γ s v) ∘L
        Problem.SolutionSpace.velocity γ s).toLinearMap = 0 := e.ext fun i => by
      show P.product (γ s).parameter (Problem.SolutionSpace.velocity γ s v)
        (Problem.SolutionSpace.velocity γ s (e i)) = 0
      rw [hv v]
      exact hv0 i
    have h3 := eq_zero_of_product_eq_zero (DFunLike.congr_fun h2 v)
    rw [hv, Prod.mk_eq_zero] at h3
    exact hj ((Prod.ext h3.1 (F.imaginaryForms.injective_jetValue
      (h3.2.trans (map_zero _).symm))).trans (map_zero j).symm)
  rw [← hL.linearization_eq] at h1
  exact h1

variable [(P.problem fun _ _ => ()).IsInvariant K]

variable {U' : Type*} [NormedAddCommGroup U'] [NormedSpace ℝ U']

omit [I.Boundaryless] [FiniteDimensional ℝ U] in
/-- Positive families after a change of the parameters. -/
private theorem isPositiveFamily_comp {o : P.Signs S} {e : Basis (Fin k) ℝ U'} {W : Set U}
    (hW : IsOpen W) (hmk : IsOpenEmbedding (W.domRestrict fun s =>
      (OrbitSpace.mk (γ s) : OrbitSpace F.boundedGaugeGroup _)))
    (hf : F.forms.IsSmoothFamily W fun u => (γ u).field)
    (hp : ContDiffOn ℝ ∞ (fun u => (γ u).parameter) W) (R : U' ≃L[ℝ] U)
    (h : ∀ s ∈ W, (P.framedOperator ((γ s).parameter, (γ s).field) fun i =>
      Problem.SolutionSpace.velocity γ s (R (e i))).IsInvertible ∧
        o.sgn ((γ s).parameter, (γ s).field) (P.framedOperator ((γ s).parameter, (γ s).field)
          fun i => Problem.SolutionSpace.velocity γ s (R (e i))) = 1) :
    o.IsPositiveFamily e (R ⁻¹' W) (γ ∘ R) := by
  have h1 (s v : U') : Problem.SolutionSpace.velocity (γ ∘ R) s v =
      Problem.SolutionSpace.velocity γ (R s) (R v) :=
    DFunLike.congr_fun (R.comp_right_fderiv (f := fun u =>
      ((γ u).parameter, F.theory.difference (γ (R s)).field (γ u).field))) v
  exact
  { isOpen := hW.preimage R.continuous
    isOpenEmbedding := hmk.comp (R.toHomeomorph.subtype fun _ => Iff.rfl).isOpenEmbedding
    isSmoothFamily := hf.comp_param R.contDiff.contDiffOn fun _ h => h
    contDiffOn_parameter := hp.comp R.contDiff.contDiffOn fun _ h => h
    isInvertible := fun s hs => by
      simp only [h1]
      exact (h (R s) hs).1
    sgn_eq_one := fun s hs => by
      simp only [h1]
      exact (h (R s) hs).2 }

/-- **Positive families through a regular solution.**  A smooth family of solutions parametrises an
open part of them, and at one solution its derivatives are the kernel of the linearised equation,
which is onto.  Then there is a positive family through this solution, in all coordinates `φ`. -/
theorem exists_isPositiveFamily_of_injective (o : P.Signs S)
    (hS : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, z.field ∈ S) (hV : IsOpen V)
    (hmk : IsOpenEmbedding (V.domRestrict fun s =>
      (OrbitSpace.mk (γ s) : OrbitSpace F.boundedGaugeGroup _)))
    (hf : F.forms.IsSmoothFamily V fun u => (γ u).field)
    (hp : ContDiffOn ℝ ∞ (fun u => (γ u).parameter) V) (hs : s ∈ V) (φ : U' ≃L[ℝ] U)
    (e : Basis (Fin k) ℝ U')
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization ((γ s).parameter, (γ s).field) L)
    (hL' : Surjective L) (hk : finrank ℝ L.ker = k) (hk0 : k ≠ 0)
    {j : U →L[ℝ] Λ × F.imaginaryForms.jets} (hj : Injective j) (hj0 : ∀ v, L (j v) = 0)
    (hv : ∀ v, Problem.SolutionSpace.velocity γ s v =
      ((j v).1, F.imaginaryForms.jetValue (j v).2)) :
    ∃ (W : Set U') (γ' : U' → (P.problem fun _ _ => ()).SolutionSpace K),
      o.IsPositiveFamily e W γ' ∧ ∃ t ∈ W, γ' t = γ s := by
  have h1 := isInvertible_framedOperator (e.map φ.toLinearEquiv) hL hL' hk hk0 hj hj0 hv
  obtain ⟨W, hWV, hW, hsW⟩ := mem_nhds_iff.1
    ((o.eventually_sgn_eq hS hV hf hp hs h1).and (hV.mem_nhds hs))
  have hmk' : IsOpenEmbedding (W.domRestrict fun s =>
      (OrbitSpace.mk (γ s) : OrbitSpace F.boundedGaugeGroup _)) :=
    hmk.comp (.inclusion (fun u hu => (hWV hu).2) (hW.preimage continuous_subtype_val))
  have hf' := hf.mono fun u hu => (hWV hu).2
  have hp' := hp.mono fun u hu => (hWV hu).2
  have h2 (z : (P.problem fun _ _ => ()).SolutionSpace K) (A : Λ × F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Unit × EuclideanSpace ℝ (Fin k))) :
      o.sgn (z.parameter, z.field) A = o.signOf
        (⟨(z.parameter, z.field), hS z⟩ : T.FieldSpace {z | z.2 ∈ S}) A := dif_pos (hS z)
  have h3 := o.sign_eq_one_or (z := (⟨((γ s).parameter, (γ s).field), hS (γ s)⟩ :
    T.FieldSpace {z | z.2 ∈ S})) ((corner_bordered _).trans (fst_comp_framedOperator (γ s) _))
      (isInvertible_bordered h1)
  rcases h3 with h3 | h3
  · refine ⟨_, _, isPositiveFamily_comp hW hmk' hf' hp' φ fun u hu => ?_, φ.symm s, ?_, ?_⟩
    · exact ⟨(hWV hu).1.1, (hWV hu).1.2.trans ((h2 _ _).trans h3)⟩
    · rwa [mem_preimage, φ.apply_symm_apply]
    · exact congrArg γ (φ.apply_symm_apply s)
  · let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
    have := e.finiteDimensional_of_finite
    obtain ⟨R, -, hR⟩ := exists_reflection e i₀
    have hRe (i : Fin k) : R (e i) = if i = i₀ then -e i else e i :=
      e.repr.injective (Finsupp.ext fun m => by
        rw [hR]
        by_cases hi : i = i₀ <;> by_cases hm : m = i₀ <;>
          simp [hi, hm, Finsupp.single_apply, eq_comm])
    refine ⟨_, _, isPositiveFamily_comp hW hmk' hf' hp' (R.trans φ) fun u hu => ?_,
      (R.trans φ).symm s, ?_, ?_⟩
    · obtain ⟨⟨h4, h5⟩, -⟩ := hWV hu
      obtain ⟨h6, h7⟩ := signOf_withVectors_eq_neg o
        (b' := fun i => Problem.SolutionSpace.velocity γ u (φ (R (e i)))) (i₀ := i₀)
        (z := (⟨((γ u).parameter, (γ u).field), hS (γ u)⟩ : T.FieldSpace {z | z.2 ∈ S}))
        (fun i => by
          rw [hRe]
          split_ifs
          · rw [map_neg, map_neg]
            rfl
          · rfl) (fst_comp_framedOperator (γ u) _) h4
      exact ⟨h6, (h2 (γ u) _).trans (h7.trans ((congrArg Neg.neg ((h2 (γ u) _).symm.trans
        (h5.trans ((h2 (γ s) _).trans h3)))).trans (neg_neg 1)))⟩
    · rwa [mem_preimage, (R.trans φ).apply_symm_apply]
    · exact congrArg γ ((R.trans φ).apply_symm_apply s)

end Family

end FurtherProofs.InstantonKnot
