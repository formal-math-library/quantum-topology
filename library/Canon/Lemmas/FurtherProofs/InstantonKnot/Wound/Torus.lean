/-
The product of a manifold and the torus as a cylinder which is wound round a circle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.SlicedLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Torus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wound.Basic

/-!
# The product with the torus as a wound cylinder

The product of `B` with the torus is the cylinder over `B × S¹`, wound round the second circle.  The
line runs backwards along this circle, which keeps the orientation.  The cylinder is a local
isometry if the metric of the product is stretched along the circle.

## Main definition

* `FurtherProofs.InstantonKnot.aroundTorus`: the map of the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.isLocalDiffeomorph_aroundTorus`
* `FurtherProofs.InstantonKnot.isWinding_aroundTorus`
* `FurtherProofs.InstantonKnot.exists_isIsometry_aroundTorus`: the metrics.
-/

open scoped Manifold ContDiff Real
open Set Manifold Function
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

/-- The product of `B` and the torus as a cylinder over `B × S¹`, wound round the second circle. -/
def aroundTorus (t : AddCircle (1 : ℝ)) (p : ℝ × (B × FlatTorus 1)) : B × FlatTorus 2 :=
  (p.2.1, torusPoint p.2.2 (t - (p.1 : AddCircle (1 : ℝ))))

omit [TopologicalSpace B] in
private theorem aroundTorus_proj (t s : ℝ) (x : B) (y : EuclideanSpace ℝ (Fin 1)) :
    aroundTorus (t : AddCircle (1 : ℝ)) (s, x, FlatTorus.proj y) =
      (x, FlatTorus.proj !₂[y 0, t - s]) := by
  show (x, torusPoint _ ((t : AddCircle (1 : ℝ)) - (s : AddCircle (1 : ℝ)))) = _
  rw [← AddCircle.coe_sub, torusPoint_proj]

/-- The map over the universal covering of the torus. -/
private def cover (t : ℝ) : (ℝ × (B × EuclideanSpace ℝ (Fin 1))) ≃ₘ⟮𝓘(ℝ, ℝ).prod (I.prod (𝓡 1)),
    I.prod (𝓡 2)⟯ (B × EuclideanSpace ℝ (Fin 2)) where
  toFun p := (p.2.1, !₂[p.2.2 0, t - p.1])
  invFun p := (t - p.2 1, p.1, !₂[p.2 0])
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · ext i
      obtain rfl := Subsingleton.elim i 0
      rfl
  right_inv p := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> simp
  contMDiff_toFun := by
    have h : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 1) =>
        (!₂[q.2 0, t - q.1] : EuclideanSpace ℝ (Fin 2)) := contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp <;> fun_prop
    exact (contMDiff_fst.comp contMDiff_snd).prodMk (h.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)))
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) =>
        (!₂[q 0] : EuclideanSpace ℝ (Fin 1)) := contDiff_euclidean.2 fun i => by
      obtain rfl := Subsingleton.elim i 0
      simp
      fun_prop
    have h' : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => t - q 1 := by fun_prop
    exact (h'.contMDiff.comp contMDiff_snd).prodMk
      (contMDiff_fst.prodMk (h.contMDiff.comp contMDiff_snd))

private theorem aroundTorus_comp_proj (t : ℝ) :
    aroundTorus (t : AddCircle (1 : ℝ)) ∘ Prod.map id (Prod.map id FlatTorus.proj) =
      Prod.map id FlatTorus.proj ∘ cover (I := I) (B := B) t :=
  funext fun p => aroundTorus_proj t p.1 p.2.1 p.2.2

variable (I) in
theorem isLocalDiffeomorph_aroundTorus (t : AddCircle (1 : ℝ)) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (I.prod (𝓡 1))) (I.prod (𝓡 2)) ∞ (aroundTorus (B := B) t) := by
  rintro ⟨s, x, q⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective q
  have h1 : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (I.prod (𝓡 1))) (𝓘(ℝ, ℝ).prod (I.prod (𝓡 1))) ∞
      (Prod.map id (Prod.map id FlatTorus.proj) :
        ℝ × (B × EuclideanSpace ℝ (Fin 1)) → ℝ × (B × FlatTorus 1)) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
      (IsLocalDiffeomorph.prodMap (Diffeomorph.refl I B ∞).isLocalDiffeomorph
        (FlatTorus.isLocalDiffeomorph_proj ∞))
  have h2 : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (I.prod (𝓡 1))) (I.prod (𝓡 2)) ∞
      (Prod.map id FlatTorus.proj ∘ cover (I := I) (B := B) t) := fun p =>
    ((cover t).isLocalDiffeomorph p).comp _ _
      (IsLocalDiffeomorph.prodMap (Diffeomorph.refl I B ∞).isLocalDiffeomorph
        (FlatTorus.isLocalDiffeomorph_proj ∞) _)
  refine isLocalDiffeomorphAt_of_comp_right (ψ := aroundTorus (t : AddCircle (1 : ℝ)))
    (j := Prod.map id (Prod.map id FlatTorus.proj)) (h1 (s, x, y)) ?_
  rw [aroundTorus_comp_proj (I := I)]
  exact h2 _

private theorem mfderiv_cover (t : ℝ) (p : ℝ × (B × EuclideanSpace ℝ (Fin 1)))
    (a : ℝ) (v : E) (b : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓘(ℝ, ℝ).prod (I.prod (𝓡 1))) (I.prod (𝓡 2)) (cover (I := I) t) p
      ((a, v, b) : ℝ × (E × EuclideanSpace ℝ (Fin 1))) =
        ((v, !₂[b 0, -a]) : E × EuclideanSpace ℝ (Fin 2)) := by
  let L : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ _ _)).smulRight (EuclideanSpace.single 0 1) -
        (ContinuousLinearMap.fst ℝ _ _).smulRight (EuclideanSpace.single 1 1)
  have hL (q : ℝ × EuclideanSpace ℝ (Fin 1)) : L q = !₂[q.2 0, -q.1] := by
    ext i
    fin_cases i <;> simp [L]
  have h1 (q : ℝ × EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 1) =>
        (!₂[q.2 0, t - q.1] : EuclideanSpace ℝ (Fin 2))) L q := by
    have h2 := (L.hasFDerivAt (x := q)).add_const (EuclideanSpace.single 1 t)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    simp only [hL]
    ext i
    fin_cases i <;> simp [sub_eq_neg_add]
  have h2 := (hasMFDerivAt_fst (I := I) (I' := 𝓡 1) p.2).comp p
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I.prod (𝓡 1)) p)
  have h3 := (hasMFDerivAt_snd (I := I) (I' := 𝓡 1) p.2).comp p
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I.prod (𝓡 1)) p)
  have h4 := hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I.prod (𝓡 1)) p
  have h6 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (I.prod (𝓡 1))) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 1))
      (fun p : ℝ × (B × EuclideanSpace ℝ (Fin 1)) => (p.1, p.2.2)) p _ :=
    ⟨h4.1.prodMk h3.1, h4.2.prodMk h3.2⟩
  have h7 := HasMFDerivAt.comp (f := fun p : ℝ × (B × EuclideanSpace ℝ (Fin 1)) => (p.1, p.2.2)) p
    (h1 (p.1, p.2.2)).hasMFDerivAt h6
  have h5 := (h2.prodMk h7).mfderiv
  refine (congrArg (fun L : ℝ × (E × EuclideanSpace ℝ (Fin 1)) →L[ℝ] E × EuclideanSpace ℝ (Fin 2) =>
    L (a, v, b)) h5).trans ?_
  exact Prod.ext rfl (hL (a, b))

private theorem mfderiv_aroundTorus (t : AddCircle (1 : ℝ)) (p : ℝ × (B × FlatTorus 1))
    (a : ℝ) (v : E) (b : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓘(ℝ, ℝ).prod (I.prod (𝓡 1))) (I.prod (𝓡 2)) (aroundTorus t) p
      ((a, v, b) : ℝ × (E × EuclideanSpace ℝ (Fin 1))) =
        ((v, !₂[b 0, -a]) : E × EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨s, x, q⟩ := p
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective q
  have h0 (d : ℕ) (x : B) (z : EuclideanSpace ℝ (Fin d)) :
      HasMFDerivAt (I.prod (𝓡 d)) (I.prod (𝓡 d))
        (Prod.map id FlatTorus.proj : B × EuclideanSpace ℝ (Fin d) → B × FlatTorus d) (x, z)
        (ContinuousLinearMap.id ℝ (E × EuclideanSpace ℝ (Fin d))) := by
    have h1 := HasMFDerivAt.prodMap (p := (x, z)) (hasMFDerivAt_id (I := I) x)
      ((FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero).hasMFDerivAt
    rw [mfderiv_id, FlatTorus.mfderiv_proj] at h1
    exact h1
  have h1 := HasMFDerivAt.prodMap (p := (s, (x, y))) (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s) (h0 1 x y)
  rw [mfderiv_id, (h0 1 x y).mfderiv] at h1
  have h3 := ((isLocalDiffeomorph_aroundTorus I (B := B)
    (t : AddCircle (1 : ℝ))).contMDiff.mdifferentiableAt
      (x := (s, x, FlatTorus.proj y)) (by simp)).hasMFDerivAt
  have h4 := HasMFDerivAt.comp (f := Prod.map id (Prod.map id FlatTorus.proj)) (s, x, y) h3 h1
  have h6 := HasMFDerivAt.comp (f := cover (I := I) t) (s, x, y) (h0 2 _ _)
    (((cover (I := I) t).contMDiff.mdifferentiableAt (x := (s, x, y)) (by simp)).hasMFDerivAt)
  rw [aroundTorus_comp_proj (I := I)] at h4
  exact (congrArg (fun L : ℝ × (E × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
    E × EuclideanSpace ℝ (Fin 2) => L (a, v, b)) (hasMFDerivAt_unique h4 h6)).trans
      (mfderiv_cover t (s, x, y) a v b)

variable [IsManifold I ∞ B] {T₂ : MetricFrame I B 2} {G : (T₂.prod squareTorus).Stretch} {ℓ : ℝ}

/-- **The product with the torus is a wound cylinder.** -/
theorem exists_isIsometry_aroundTorus (hℓ : 0 < ℓ)
    (hG : ∀ x, G.toFun x = Matrix.diagonal ![1, 1, 1, √π / ℓ]) (t : AddCircle (1 : ℝ))
    (p : ℝ × (B × FlatTorus 1)) :
    ∃ i : OpenPartialHomeomorph (ℝ × (B × FlatTorus 1)) (B × FlatTorus 2), p ∈ i.source ∧
      EqOn (fun p => aroundTorus t (ℓ⁻¹ * p.1, p.2)) i i.source ∧
        (T₂.prod squareCircle).cylinder.IsIsometry ((T₂.prod squareTorus).stretch G) i := by
  have h1 : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (I.prod (𝓡 1))) (𝓘(ℝ, ℝ).prod (I.prod (𝓡 1))) ∞
      (Prod.map (ℓ⁻¹ * ·) id : ℝ × (B × FlatTorus 1) → ℝ × (B × FlatTorus 1)) :=
    IsLocalDiffeomorph.prodMap (ContinuousLinearEquiv.smulLeft
      (Units.mk0 ℓ⁻¹ (inv_ne_zero hℓ.ne')) : ℝ ≃L[ℝ] ℝ).toDiffeomorph.isLocalDiffeomorph
        (Diffeomorph.refl (I.prod (𝓡 1)) _ ∞).isLocalDiffeomorph
  obtain ⟨Φ, hp, hΦ⟩ := IsLocalDiffeomorphAt.comp _ _ (h1 p) (isLocalDiffeomorph_aroundTorus I t _)
  have h2 (x : ℝ × (B × FlatTorus 1)) (hx : x ∈ Φ.source) (a : ℝ) (v : E)
      (b : EuclideanSpace ℝ (Fin 1)) :
      mfderiv (𝓘(ℝ, ℝ).prod (I.prod (𝓡 1))) (I.prod (𝓡 2)) Φ x
        ((a, v, b) : ℝ × (E × EuclideanSpace ℝ (Fin 1))) =
          ((v, !₂[b 0, -(ℓ⁻¹ * a)]) : E × EuclideanSpace ℝ (Fin 2)) := by
    have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ℓ⁻¹ * ·) x.1 _ :=
      ((hasDerivAt_id x.1).const_mul ℓ⁻¹).hasFDerivAt.hasMFDerivAt
    have h3 := HasMFDerivAt.prodMap (f := (ℓ⁻¹ * ·)) (g := id) (p := x) h0
      (hasMFDerivAt_id (I := I.prod (𝓡 1)) x.2)
    rw [mfderiv_id, h0.mfderiv] at h3
    have h4 := (((isLocalDiffeomorph_aroundTorus I (B := B) t).contMDiff.mdifferentiableAt
      (x := (ℓ⁻¹ * x.1, x.2)) (by simp)).hasMFDerivAt)
    have h5 := (HasMFDerivAt.comp (f := Prod.map (ℓ⁻¹ * ·) id) x h4 h3).congr_of_eventuallyEq
      (hΦ.symm.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx))
    refine (congrArg (fun L : ℝ × (E × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      E × EuclideanSpace ℝ (Fin 2) => L (a, v, b)) h5.mfderiv).trans ?_
    have h6 : a * (ℓ⁻¹ * 1) = ℓ⁻¹ * a := by ring
    refine Eq.trans ?_ (mfderiv_aroundTorus (I := I) t (ℓ⁻¹ * x.1, x.2) (ℓ⁻¹ * a) v b)
    rw [← h6]
    rfl
  refine ⟨Φ.toOpenPartialHomeomorph, hp, hΦ, Φ.contMDiffOn_toFun, Φ.contMDiffOn_invFun,
    fun x hx => ⟨!![0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0], ?_, fun i => ?_⟩⟩
  · refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ ℝ).2 ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      norm_num
  · have hx1 : (Φ x).1 = x.2.1 := congrArg Prod.fst (hΦ hx).symm
    obtain ⟨f, hf⟩ : ∃ f : Fin 2 → E, (fun i => T₂.frame i x.2.1) = f := ⟨_, rfl⟩
    have h3 (c : Fin 4 → ℝ) : ∑ j, c j • ((T₂.prod squareTorus).stretch G).frame j (Φ x) =
        ((c 0 • f 0 + c 1 • f 1, !₂[c 2 * (√π)⁻¹, c 3 * ℓ⁻¹]) : E × EuclideanSpace ℝ (Fin 2)) := by
      have h4 (j : Fin 4) : ((T₂.prod squareTorus).stretch G).frame j (Φ x) =
          (![1, 1, 1, √π / ℓ] : Fin 4 → ℝ) j • (T₂.prod squareTorus).frame j (Φ x) := by
        show ∑ l, G.toFun (Φ x) j l • (T₂.prod squareTorus).frame l (Φ x) = _
        rw [hG]
        refine (Fintype.sum_eq_single j fun l hl => ?_).trans ?_
        · rw [Matrix.diagonal_apply_ne' _ hl, zero_smul]
        · rw [Matrix.diagonal_apply_eq]
      simp only [h4, smul_smul]
      refine (sum_smul_productFrame (m := 2) (n := 2) (e := T₂.frame) (e' := squareTorus.frame)
        (fun j => c j * (![1, 1, 1, √π / ℓ] : Fin 4 → ℝ) j) (Φ x)).trans (congrArg₂ Prod.mk ?_ ?_)
      · refine (Fin.sum_univ_two _).trans ?_
        rw [hx1, ← hf]
        show (c 0 * 1) • (T₂.frame 0 x.2.1 : E) + (c 1 * 1) • (T₂.frame 1 x.2.1 : E) = _
        rw [mul_one, mul_one]
        rfl
      · refine (Fin.sum_univ_two _).trans ?_
        show (c 2 * 1) • (√π)⁻¹ • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
          (c 3 * (√π / ℓ)) • (√π)⁻¹ • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) =
            !₂[c 2 * (√π)⁻¹, c 3 * ℓ⁻¹]
        have h5 : c 3 * (√π / ℓ) * (√π)⁻¹ = c 3 * ℓ⁻¹ := by field_simp
        rw [smul_smul, smul_smul, h5]
        ext k
        fin_cases k <;> simp
    have h4 {a : ℝ} {v : E} {b : EuclideanSpace ℝ (Fin 1)} (c : Fin 4 → ℝ)
        (hv : v = c 0 • f 0 + c 1 • f 1)
        (hb : b 0 = c 2 * (√π)⁻¹) (ha : -(ℓ⁻¹ * a) = c 3 * ℓ⁻¹) :
        mfderiv (𝓘(ℝ, ℝ).prod (I.prod (𝓡 1))) (I.prod (𝓡 2)) Φ x
          ((a, v, b) : ℝ × (E × EuclideanSpace ℝ (Fin 1))) =
            ∑ j, c j • ((T₂.prod squareTorus).stretch G).frame j (Φ x) := by
      rw [h2 x hx, h3, hv, hb, ha]
    have h5 : f 0 = (1 : ℝ) • f 0 + (0 : ℝ) • f 1 := by simp
    have h6 : f 1 = (0 : ℝ) • f 0 + (1 : ℝ) • f 1 := by simp
    fin_cases i
    · exact h4 (a := 1) (v := 0) (b := 0) ![0, 0, 0, -1] (by simp) (by simp) (by simp)
    · exact h4 (a := 0) (b := 0) ![1, 0, 0, 0] ((congrFun hf 0).trans h5) (by simp) (by simp)
    · exact h4 (a := 0) (b := 0) ![0, 1, 0, 0] ((congrFun hf 1).trans h6) (by simp) (by simp)
    · exact h4 (a := 0) (v := 0) (b := (√π)⁻¹ • EuclideanSpace.single 0 1) ![0, 0, 1, 0] (by simp)
        ((mul_one _).trans (one_mul _).symm) (by simp)

omit [TopologicalSpace B] in
/-- The cylinder is wound round a circle of length one. -/
theorem isWinding_aroundTorus {Y : Type*} (Ψ : Y ≃ B × FlatTorus 1) (t : AddCircle (1 : ℝ)) :
    IsWinding (fun p : ℝ × Y => aroundTorus t (p.1, Ψ p.2)) 1 where
  surjective x := by
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (t - x.2 1)
    refine ⟨(s, Ψ.symm (x.1, fun _ => x.2 0)), ?_⟩
    have h1 : t - (s : AddCircle (1 : ℝ)) = x.2 1 := by
      rw [show (s : AddCircle (1 : ℝ)) = t - x.2 1 from hs, sub_sub_cancel]
    show aroundTorus t (s, Ψ (Ψ.symm _)) = x
    rw [Equiv.apply_symm_apply]
    refine Prod.ext rfl (funext fun i => ?_)
    show (if i = 1 then t - (s : AddCircle (1 : ℝ)) else x.2 0) = x.2 i
    rw [h1]
    fin_cases i <;> rfl
  exists_eq {p q} h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 : t - (p.1 : AddCircle (1 : ℝ)) = t - (q.1 : AddCircle (1 : ℝ)) := congrFun h2 1
    have h4 : (Ψ p.2).2 0 = (Ψ q.2).2 0 := congrFun h2 0
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := p.1 - q.1)).1 (by
      rw [AddCircle.coe_sub, sub_right_injective h3, sub_self])
    refine ⟨k, Prod.ext ?_ (Ψ.injective (Prod.ext h1 (funext fun i => ?_)))⟩
    · rw [zsmul_eq_mul] at hk
      show p.1 = q.1 + k * 1
      rw [hk]
      ring
    · rwa [Subsingleton.elim i 0]
  apply_add s y := by
    show aroundTorus t (s + 1, _) = _
    rw [aroundTorus, AddCircle.coe_add_period]
    rfl

end FurtherProofs.InstantonKnot
