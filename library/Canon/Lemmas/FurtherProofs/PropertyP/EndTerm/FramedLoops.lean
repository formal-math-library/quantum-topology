/-
The holonomies round loops of the slices of a product end in another frame of the slices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.LayerSum
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Spaces
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.FieldMap

/-!
# Loops in another frame of the slices

The loops of a layer are orbits of a field of a frame of the slices of a product end.  This frame
need not be that in which the end is a product.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.IsLoopTerm S L v`: the term given by loops of another frame.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_isEndTerm_loops`: perturbations with this term.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {G : Type*} [Group G] [MulAction G N]
  {q : G → ℍ[ℝ]} {f f' : Fin 3 → (y : N) → TangentSpace J y}

/-- The matrix of two frames of a cylinder with different times. -/
private def timeMatrix (T : N → Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × N) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Fin.cons (Real.exp p.1) 0) fun i => Fin.cons 0 (T p.2 i))

omit [TopologicalSpace N] in
private theorem det_timeMatrix (T : N → Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × N) :
    (timeMatrix T p).det = Real.exp p.1 * (T p.2).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h1 : (timeMatrix T p).submatrix Fin.succ Fin.succ = T p.2 := rfl
  have h2 : ∀ k : Fin 3, timeMatrix T p 0 k.succ = 0 := fun k => rfl
  have h3 : timeMatrix T p 0 0 = Real.exp p.1 := rfl
  simp [h1, h2, h3]

variable [IsManifold J ∞ N]

omit [IsManifold J ∞ N] in
/-- The group acts on the cylinder. -/
private theorem isTwist_cylinderFrame [MulAction G (ℝ × N)]
    (hG : ∀ (g : G) (p : ℝ × N), g • p = (p.1, g • p.2)) (ht : IsTwist f q) :
    IsTwist (cylinderFrame f) q where
  contMDiff_smul g := by
    simp only [hG]
    exact contMDiff_fst.prodMk ((ht.contMDiff_smul g).comp contMDiff_snd)
  eq_one_of_smul_eq g p h := ht.eq_one_of_smul_eq g p.2 (by
    rw [hG] at h
    exact congrArg Prod.snd h)
  mfderiv_smul g i p := by
    have h1 : (fun p : ℝ × N => g • p) = Prod.map id fun y => g • y := funext (hG g)
    refine (congrArg (fun φ : ℝ × N → ℝ × N => (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) φ p :
      ℝ × E' → ℝ × E') (cylinderFrame f i p)) h1).trans ?_
    refine (mfderiv_prodMap_cylinderFrame (hasDerivAt_id p.1)
      ((ht.contMDiff_smul g _).mdifferentiableAt (by simp)) (fun i => ht.mfderiv_smul g i p.2)
        i).trans ?_
    exact congrArg (fun p : ℝ × N => (cylinderFrame f i p : ℝ × E')) (hG g p).symm
  norm_eq_one := ht.norm_eq_one
  mul := ht.mul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The cylinder with the frame `f'` of the slices is a product end in another frame. -/
private theorem IsProductEnd.isFramedMap [MulAction G (ℝ × N)]
    (hG : ∀ (g : G) (p : ℝ × N), g • p = (p.1, g • p.2)) (h : IsProductEnd G f e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hf : IsLocalFrameOn J E' ∞ f univ)
    (ht₁ : IsTwist f q) (hf' : IsLocalFrameOn J E' ∞ f' univ) (ht' : IsTwist f' q) :
    IsFramedMap G (cylinderFrame f') e (fun p => timeMatrix (frameMatrix hf f') p * R p.2)
      fun p => j (Real.exp p.1, p.2) where
  contMDiff p := (h.contMDiffAt (p := (Real.exp p.1, p.2)) (Real.exp_pos _)).comp p
    ((Real.contDiff_exp.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd p)
  injective p p' hpp' := by
    have h1 := j.injOn (h.mem_source (p := (Real.exp p.1, p.2)) (Real.exp_pos _))
      (h.mem_source (p := (Real.exp p'.1, p'.2)) (Real.exp_pos _)) hpp'
    exact Prod.ext (Real.exp_injective (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2
  smul g p := by
    rw [hG]
    exact h.smul g _ _ (Real.exp_pos _)
  contMDiff_matrix i k := by
    have h1 : ∀ i k, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ fun p : ℝ × N =>
        timeMatrix (frameMatrix hf f') p i k := fun i k => by
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
      · exact Real.contDiff_exp.contMDiff.comp contMDiff_fst
      · exact contMDiff_const
      · exact contMDiff_const
      · exact (contMDiff_frameMatrix hf hf' i k).comp contMDiff_snd
    simp_rw [Matrix.mul_apply]
    exact contMDiff_finsetSum fun l _ => (h1 i l).mul ((h.contMDiff_turn l k).comp contMDiff_snd)
  det_ne_zero p := by
    rw [Matrix.det_mul, det_timeMatrix, (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem _)).2,
      mul_one]
    exact mul_ne_zero (Real.exp_ne_zero _) (isUnit_det_frameMatrix hf hf' _).ne_zero
  matrix_smul g p := by
    rw [hG, timeMatrix, timeMatrix, ht₁.frameMatrix_smul ht' hf, h.turn_smul he ht ht₁]
  mfderiv_eq i p := by
    have h1 := ((Real.hasDerivAt_exp p.1).hasFDerivAt.hasMFDerivAt.comp p
      (hasMFDerivAt_fst p)).prodMk (I := 𝓘(ℝ, ℝ).prod J)
        (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := J) p)
    have h2 : (((cylinderFrame f' i p).1 * Real.exp p.1, (cylinderFrame f' i p).2) : ℝ × E') =
        ∑ l, timeMatrix (frameMatrix hf f') p i l •
          (cylinderFrame f l (Real.exp p.1, p.2) : ℝ × E') := by
      refine Eq.trans ?_ (InstantonFloer.sum_smul_cons (E := E') (fun i => f i p.2)
        (timeMatrix (frameMatrix hf f') p i)).symm
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Prod.ext (one_mul _) ?_
        exact (Finset.sum_eq_zero (s := Finset.univ) (f := fun k => (0 : ℝ) • (f k p.2 : E'))
          fun k _ => zero_smul ℝ _).symm
      · refine Prod.ext (zero_mul _) ?_
        exact (sum_frameMatrix_smul hf f' i p.2).symm
    have h3 := ((h.contMDiffAt (p := (Real.exp p.1, p.2)) (Real.exp_pos _)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp p h1
    refine (congrArg (fun T : ℝ × E' →L[ℝ] E => T (cylinderFrame f' i p)) h3.mfderiv).trans
      ((congrArg (mfderiv (𝓘(ℝ, ℝ).prod J) I j (Real.exp p.1, p.2)) h2).trans ?_)
    rw [map_sum]
    simp only [Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine (map_smul (mfderiv (𝓘(ℝ, ℝ).prod J) I j (Real.exp p.1, p.2)) _ _).trans ?_
    rw [h.mfderiv_eq (Real.exp p.1, p.2) l (Real.exp_pos _), Finset.smul_sum]
    simp only [smul_smul]

/-- The components in the frame `f'` of a form on the slices which is given in the frame `f`. -/
private theorem productForm_one_eq (hf : IsLocalFrameOn J E' ∞ f univ) (A : Fin 4 → M → ℍ[ℝ])
    (i : Fin 3) (t : ℝ) (y : N) :
    productForm (fun _ => 1) (OpenPartialHomeomorph.refl (ℝ × N)) (fun i p =>
      ∑ k, (timeMatrix (frameMatrix hf f') p * R p.2) i k • A k (j (Real.exp p.1, p.2))) i.succ
        (t, y) = ∑ m, frameMatrix hf f' y i m • sliceForm R j A (Real.exp t) m y := by
  have h1 : ∀ k, (timeMatrix (frameMatrix hf f') (t, y) * R y) i.succ k =
      ∑ m, frameMatrix hf f' y i m * R y m.succ k := fun k => by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    exact (congrArg (· + _) (zero_mul _)).trans (zero_add _)
  refine (Finset.sum_eq_single i.succ (fun k _ hk => ?_) (by simp)).trans ?_
  · exact (congrArg (· • _) (Matrix.one_apply_ne' hk)).trans (zero_smul ℝ _)
  · refine (congrArg (· • _) (Matrix.one_apply_eq i.succ)).trans ((one_smul ℝ _).trans ?_)
    show ∑ k, (timeMatrix (frameMatrix hf f') (t, y) * R y) i.succ k • A k (j (Real.exp t, y)) = _
    simp only [h1, sliceForm, productForm, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm

/-- A frame with an invariant matrix is invariant. -/
theorem IsTwist.of_frameMatrix (ht : IsTwist f q) {hf : IsLocalFrameOn J E' ∞ f univ}
    (hT : ∀ (g : G) y, frameMatrix hf f' (g • y) = frameMatrix hf f' y) : IsTwist f' q := by
  refine { ht with mfderiv_smul := fun g i y => ?_ }
  rw [← sum_frameMatrix_smul hf f' i y, ← sum_frameMatrix_smul hf f' i (g • y), map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, ht.mfderiv_smul, hT]

/-- The slice term is the product of the functions `v` and the holonomies round the loops of the
layer `L`, which belongs to the frame `f'`. -/
structure SliceTerm.IsLoopTerm [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [MeasurableSpace N] [BorelSpace N] {hf : IsLocalFrameOn J E' ∞ f univ}
    {hf' : IsLocalFrameOn J E' ∞ f' univ} (S : SliceTerm hf q) (L : LoopLayer hf' q)
    (v : Fin 3 → N → ℝ) : Prop where
  contMDiff (i : Fin 3) : ContMDiff J 𝓘(ℝ) ∞ (v i)
  apply_smul (i : Fin 3) (g : G) (y : N) : v i (g • y) = v i y
  toFun_eq (A : Fin 3 → N → ℍ[ℝ]) (i : Fin 3) (y : N) : S.toFun A i y =
    v i y • L.term (fun i y => ∑ m, frameMatrix hf f' y i m • A m y) L.direction y
  deriv_eq (A a : Fin 3 → N → ℍ[ℝ]) (i : Fin 3) (y : N) : S.deriv A a i y =
    v i y • L.termDeriv (fun i y => ∑ m, frameMatrix hf f' y i m • A m y)
      (fun i y => ∑ m, frameMatrix hf f' y i m • a m y) L.direction y

variable [FiniteDimensional ℝ E'] [T2Space N] [BoundarylessManifold J N] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {c : F → N} {D : Set F} {b : Fin 3 → F} {k : Fin 3}
  {r : ℝ}

/-- **The holonomies round loops of the slices** which belong to another frame. -/
theorem IsProductEnd.isHolonomyField (h : IsProductEnd G f e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hf : IsLocalFrameOn J E' ∞ f univ)
    (ht₁ : IsTwist f q) {hf' : IsLocalFrameOn J E' ∞ f' univ} (ht' : IsTwist f' q)
    (hc : IsLoopCoordinates q f' c D b k r) (L : LoopLayer hf' q) (hL0 : L.speed ≠ 0)
    (hLr : L.region = IsLoopCoordinates.region G c D) (hLd : L.direction = k)
    (hLf : ∀ (g : G), ∀ x ∈ D, ∀ s, L.flow s (g • c x) = g • c (x + (L.speed * s) • b k)) :
    IsHolonomyField e q {x | 0 < τ x ∧ (j.symm x).2 ∈ L.region} τ
      (fun A x => L.holonomy
        (fun i y => ∑ m, frameMatrix hf f' y i m • sliceForm R j A (τ x) m y) (j.symm x).2)
      fun A a x => L.holonomyDeriv
        (fun i y => ∑ m, frameMatrix hf f' y i m • sliceForm R j A (τ x) m y)
        (fun i y => ∑ m, frameMatrix hf f' y i m • sliceForm R j a (τ x) m y) (j.symm x).2 := by
  let _ : MulAction G (ℝ × N) :=
    { smul := fun g p => (p.1, g • p.2)
      one_smul := fun p => Prod.ext rfl (one_smul G p.2)
      mul_smul := fun g g' p => Prod.ext rfl (mul_smul g g' p.2) }
  have h1 : IsProductPart G f' (cylinderFrame f') univ Prod.fst (fun _ => 1)
      (OpenPartialHomeomorph.refl (ℝ × N)) :=
    { source_eq := univ_prod_univ.symm
      target_eq := rfl
      contMDiffOn := contMDiff_id.contMDiffOn
      contMDiffOn_symm := contMDiff_id.contMDiffOn
      contMDiff_turn := fun _ _ => contMDiff_const
      turn_mem := fun _ => one_mem _
      mfderiv_eq := fun p i _ => (DFunLike.congr_fun
        (mfderiv_id (I := 𝓘(ℝ, ℝ).prod J)) _).trans (by
          simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
            Finset.mem_univ, if_true]
          rfl)
      height := fun _ _ => rfl
      smul := fun _ _ _ _ => rfl }
  have h2 : ∀ p : ℝ × N, τ (j (Real.exp p.1, p.2)) = Real.exp p.1 ∧
      j.symm (j (Real.exp p.1, p.2)) = (Real.exp p.1, p.2) := fun p =>
    ⟨h.height (Real.exp p.1, p.2) (Real.exp_pos _), j.left_inv (h.mem_source (Real.exp_pos _))⟩
  have h3 := (h1.isHolonomyField (isLocalFrameOn_cylinderFrame hf')
    (isTwist_cylinderFrame (fun _ _ => rfl) ht') ht' hc L hL0 hLr hLd hLf).map
      (h.isFramedMap (fun _ _ => rfl) he ht hf ht₁ hf' ht') (σ := τ)
      (v := fun A x => L.holonomy
        (fun i y => ∑ m, frameMatrix hf f' y i m • sliceForm R j A (τ x) m y) (j.symm x).2)
      (v' := fun A a x => L.holonomyDeriv
        (fun i y => ∑ m, frameMatrix hf f' y i m • sliceForm R j A (τ x) m y)
        (fun i y => ∑ m, frameMatrix hf f' y i m • sliceForm R j a (τ x) m y) (j.symm x).2)
      (fun x y hxy => by rw [(h2 x).1, (h2 y).1, hxy]) (fun A x _ => ?_) fun A a x _ => ?_
  · convert h3 using 1
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · have h4 : x ∈ j.target := h.target_eq.superset hx.1
      refine ⟨(Real.log (τ x), (j.symm x).2), ⟨mem_univ _, hx.2⟩, ?_⟩
      show j (Real.exp (Real.log (τ x)), (j.symm x).2) = x
      rw [Real.exp_log hx.1, ← h.fst_symm hx.1]
      exact j.right_inv h4
    · rintro ⟨p, hp, rfl⟩
      show 0 < τ (j (Real.exp p.1, p.2)) ∧ (j.symm (j (Real.exp p.1, p.2))).2 ∈ L.region
      rw [(h2 p).1, (h2 p).2]
      exact ⟨Real.exp_pos _, hp.2⟩
  · simp only [productForm_one_eq, h2]
    rfl
  · simp only [productForm_one_eq, h2]
    rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [Fintype G] {K : Set F} {W : F → ℝ} {ρ : ℝ → ℝ}

/-- **Loops of another frame of the slices** give perturbations of the four-manifold. -/
theorem IsProductEnd.exists_isEndTerm_loops (h : IsProductEnd G f e τ R j)
    (hτ : IsNeckTimeFunction G e τ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    {hf : IsLocalFrameOn J E' ∞ f univ} (ht₁ : IsTwist f q) {hf' : IsLocalFrameOn J E' ∞ f' univ}
    (ht' : IsTwist f' q) (hc : IsLoopCoordinates q f' c D b k r)
    (hW : IsLoopWeight G c D (b k) K W) {v : Fin 3 → N → ℝ} {S : SliceTerm hf q}
    (hS : S.IsLoopTerm (hc.loopLayer hf' ht' hW) v)
    (hρ : ContDiff ℝ ∞ ρ) (hρ0 : tsupport ρ ⊆ Ioi 0) (hρ1 : ∀ t, 1 ≤ t → ρ t = 1) :
    ∃ P : Perturbation (I := I) e q, P.IsEndTerm S τ R j ρ ∧ P.support ⊆ {x | 0 < τ x} ∧
      ∀ f x, τ x ≤ 0 → P.majorant.toFun f x = 0 := by
  set L := hc.loopLayer hf' ht' hW
  rcases eq_or_ne r 0 with hr | hr
  · have h1 : ∀ (A : Fin 3 → N → ℍ[ℝ]) y, L.along A y = 0 := fun A y =>
      funext fun s => (congrArg (· • _) hr).trans (zero_smul ℝ _)
    have h2 : transportDeriv 0 0 = 0 := by simpa using transportDeriv_smul 0 0 0
    have h3 : ∀ A i y, S.toFun A i y = 0 := fun A i y => by
      rw [hS.toFun_eq, LoopLayer.term, LoopLayer.holonomy, h1, transport_const_zero]
      simp
    have h4 : ∀ A a i y, S.deriv A a i y = 0 := fun A a i y => by
      rw [hS.deriv_eq, LoopLayer.termDeriv, LoopLayer.holonomyDeriv, h1, h1, h2]
      simp
    exact ⟨0, ⟨fun f g x _ => rfl, fun i y _ _ => by simp [h3], fun i y _ _ _ => by simp [h4]⟩,
      empty_subset _, fun f x _ => rfl⟩
  have H := h.isHolonomyField he ht hf ht₁ ht' hc L hr rfl rfl fun g x hx s =>
    hc.loopLayer_flow hf' ht' hW g hx s
  set χ : ℝ → ℝ := fun t => ρ t * halfCut (t - 3)
  have hχ : ContDiff ℝ ∞ χ := hρ.mul (contDiff_halfCut.comp (contDiff_id.sub contDiff_const))
  have hχs : tsupport χ ⊆ Ioi 0 := tsupport_mul_subset_left.trans hρ0
  have hχc : HasCompactSupport χ := .intro (isCompact_Icc (a := 0) (b := 5)) fun t ht => by
    rcases le_or_gt t 0 with h0 | h0
    · exact mul_eq_zero_of_left
        (image_eq_zero_of_notMem_tsupport (f := ρ) fun h => (hρ0 h).not_ge h0) _
    · have h5 : 5 < t := not_le.1 fun h => ht ⟨h0.le, h⟩
      exact mul_eq_zero_of_right _ (halfCut_eq_zero (t := t - 3) (by linarith))
  -- the weights on the product
  set u : Fin 3 → ℝ × N → ℝ := fun i p =>
    (∑ l, selfDualTurn (R p.2) l i * v l p.2) * (χ p.1 * L.weight p.2) with hu
  have hus : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ (u i) := fun i => by
    have h1 : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ fun p : ℝ × N => R p.2 a b := fun a b =>
      (h.contMDiff_turn a b).comp contMDiff_snd
    have h2 : ∀ a b m l, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ fun p : ℝ × N =>
        minor (R p.2 a) (R p.2 b) m l := fun a b m l =>
      ((h1 a m).mul (h1 b l)).sub ((h1 a l).mul (h1 b m))
    exact (contMDiff_finsetSum fun l _ => ((h2 _ _ _ _).add (h2 _ _ _ _)).mul
      ((hS.contMDiff l).comp contMDiff_snd)).mul
        ((hχ.contMDiff.comp contMDiff_fst).mul (L.contMDiff_weight.comp contMDiff_snd))
  have hut : ∀ i, tsupport (u i) ⊆ tsupport χ ×ˢ tsupport L.weight := fun i => by
    refine closure_minimal (fun p hp => ⟨subset_tsupport _ fun h0 => hp ?_,
      subset_tsupport _ fun h0 => hp ?_⟩) ((isClosed_tsupport _).prod (isClosed_tsupport _))
    · simp only [hu, h0, zero_mul, mul_zero]
    · simp only [hu, h0, mul_zero]
  have huc : ∀ i, HasCompactSupport (u i) := fun i =>
    (hχc.isCompact.prod (isClosed_tsupport L.weight).isCompact).of_isClosed_subset
      (isClosed_tsupport _) (hut i)
  choose W' hW' hWc hWt hWv hW0 using fun i => h.isProductPart.exists_extension (hus i) (huc i)
    fun p hp => hχs (hut i hp).1
  have hj : ∀ t, 0 < t → ∀ y, τ (j (t, y)) = t ∧ j.symm (j (t, y)) = (t, y) := fun t ht y =>
    ⟨h.height (t, y) ht, j.left_inv (h.mem_source (p := (t, y)) ht)⟩
  have hWU : ∀ i, tsupport (W' i) ⊆ {x | 0 < τ x ∧ (j.symm x).2 ∈ L.region} := fun i x hx => by
    obtain ⟨p, hp, rfl⟩ := hWt i hx
    have h1 : 0 < p.1 := hχs (hut i hp).1
    show 0 < τ (j (p.1, p.2)) ∧ (j.symm (j (p.1, p.2))).2 ∈ L.region
    rw [(hj _ h1 _).1, (hj _ h1 _).2]
    exact ⟨h1, L.tsupport_weight_subset (hut i hp).2⟩
  have hWg0 : ∀ i (g : G), ∀ t, 0 < t → ∀ y, W' i (g • j (t, y)) = W' i (j (t, y)) :=
    fun i g t ht0 y => by
      rw [← h.smul g t y ht0, hWv i t ht0, hWv i t ht0]
      simp only [hu, h.turn_smul he ht ht₁ g, L.weight_smul, hS.apply_smul]
  have hWg : ∀ i (g : G) x, W' i (g • x) = W' i x := fun i g x => by
    rcases le_or_gt (τ x) 0 with hx | hx
    · rw [hW0 i x hx.not_gt, hW0 i _ fun hg => hx.not_gt ((h.pos_smul_iff g x).1 hg)]
    · obtain ⟨y, hy⟩ := h.exists_eq hx
      rw [← hy]
      exact hWg0 i g _ hx y
  obtain ⟨P, h1, h2, h3, -, h5, h6⟩ := H.exists_perturbation ht he hW' hWc hWU hWg
  have hsum : ∀ t, 0 < t → ∀ i y (z : ℍ[ℝ]), ∑ l, selfDualTurn (R y) i l • W' l (j (t, y)) • z =
      χ t • v i y • L.weight y • z := fun t ht0 i y z => by
    have h7 : ∑ l, selfDualTurn (R y) i l * ∑ m, selfDualTurn (R y) m l * v m y = v i y := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, sum_selfDualTurn_mul (h.turn_mem y), ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [hWv _ t ht0 y, hu, smul_smul, ← mul_assoc, ← Finset.sum_smul, ← Finset.sum_mul, h7]
    congr 1
    ring
  have hP : P.IsEndTerm S τ R j χ := by
    refine ⟨h5.mono fun x y hxy => by rw [hxy], fun {A t} i y hA ht0 => ?_,
      fun {A a t} i y hA ha ht0 => ?_⟩
    · simp only [h1 A _ _ hA, hj t ht0, hsum t ht0, hS.toFun_eq]
      exact congrArg (fun z => χ t • v i y • z) (if_pos rfl).symm
    · simp only [h2 A a _ _ hA ha, hj t ht0, hsum t ht0, hS.deriv_eq]
      exact congrArg (fun z => χ t • v i y • z) (if_pos rfl).symm
  obtain ⟨Q, hQ, hQs, hQ0⟩ := h.exists_isEndTerm hτ ht he hP (by
    rw [h3]
    rintro x ⟨i, hi⟩
    exact (hWU i (subset_tsupport _ hi)).1) (fun f x hx => h6 f x fun hU => hx.not_gt hU.1)
      (fun t ht => (congrArg (ρ t * ·) (halfCut_eq_one (t := t - 3) (by linarith))).trans
        (mul_one _)) hρ1
  exact ⟨Q, hQ, hQs.subset, hQ0⟩

end FurtherProofs.PropertyP
