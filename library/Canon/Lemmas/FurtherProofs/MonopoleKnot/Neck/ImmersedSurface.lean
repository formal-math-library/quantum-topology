/-
The product of an immersed surface and a circle.
-/
import Canon.Lemmas.HeegaardFloer.TorsionChernClass
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.GlobalFrame
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Degree
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.DisjointBallCharts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ParallelFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.SectionZeros

/-!
# The product of an immersed surface and a circle

Let a closed three-manifold be the product of a circle and a surface `S` immersed in space with a
field of unit normals.  Up to the sign of the normals it has a positive frame in which the opposite
normal is a parallel field.  The degree of this field against the projection to the circle is read
off the zeros of a tangent field of the surface: a zero counts with the sign opposite to its index.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsUnitNormal X m`: `X` is an immersion and `m` its unit normal.

## Main results

* `FurtherProofs.MonopoleKnot.IsUnitNormal.exists_positive_frame`: the frame.
* `FurtherProofs.MonopoleKnot.IsUnitNormal.two_mul_degree_eq`: the degree.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix ComplexConjugate
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory SeibergWitten Function
open SeibergWitten.Cylinder (IsPeriodicTube)
open AlgebraicTopology (exists_isWindingHom_of_continuous)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open PropertyP (IsCircleMap)

variable {S Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {η : Y → ℂ} {f : S × ℝ → Y}

/-- The projection of a product with a circle to the surface. -/
theorem exists_projection (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
    (hper : ∀ p t, f (p, t + 1) = f (p, t)) (hbij : BijOn f (univ ×ˢ Ico 0 1) univ) :
    ∃ P : Y → S, ContMDiff (𝓡 3) (𝓡 2) ∞ P ∧ ∀ q, P (f q) = q.1 := by
  choose s hs hfs using fun y => hbij.surjOn (mem_univ y)
  have h : ∀ q, (s (f q)).1 = q.1 := fun q => by
    have h1 : f (q.1, Int.fract q.2) = f q := by
      have h2 : Periodic (fun t => f (q.1, t)) 1 := hper q.1
      have h3 := h2.sub_int_mul_eq ⌊q.2⌋ (x := q.2)
      rwa [mul_one] at h3
    have h2 : s (f q) = (q.1, Int.fract q.2) := hbij.injOn (hs _)
      ⟨mem_univ _, Int.fract_nonneg q.2, Int.fract_lt_one q.2⟩ ((hfs _).trans h1.symm)
    rw [h2]
  exact ⟨fun y => (s y).1, (hf.contMDiff_comp_iff fun y => ⟨s y, hfs y⟩).1
    (contMDiff_fst.congr h), h⟩

/-- The angular form is the differential of the coordinate of the circle. -/
theorem angularForm_mfderiv (hη : IsCircleMap η)
    (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
    (hηf : ∀ p t, η (f (p, t)) = Complex.exp (2 * Real.pi * t * .I)) (q : S × ℝ)
    (w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q) :
    angularForm (𝓡 3) η (f q) (fun _ => mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q w) = w.2 := by
  have h1 : η ∘ f = fun q => Complex.exp (2 * Real.pi * q.2 * .I) := funext fun q => hηf q.1 q.2
  have h2 := angularForm_exp_apply (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (g := Prod.snd) (x := q)
    mdifferentiableAt_snd fun _ => w
  rw [← h1, mfderiv_snd] at h2
  refine Eq.trans ?_ h2
  exact congrArg (fun z : ℂ => (2 * Real.pi)⁻¹ * (starRingEnd ℂ (η (f q)) * z).im)
    (DFunLike.congr_fun (mfderiv_comp q (hη.contMDiff.mdifferentiableAt (by simp))
      ((hf q).mdifferentiableAt (by simp))) w).symm

/-- `X` immerses a surface in space, and `m` is a field of unit normals. -/
structure IsUnitNormal (X m : S → Fin 3 → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ X
  contMDiff_normal : ContMDiff (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ m
  dot_self : ∀ p, m p ⬝ᵥ m p = 1
  dot_mfderiv : ∀ p v, m p ⬝ᵥ (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) X p v : Fin 3 → ℝ) = 0
  injective_mfderiv : ∀ p, Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) X p)

variable {X m : S → Fin 3 → ℝ}

/-- The opposite normals. -/
theorem IsUnitNormal.neg (h : IsUnitNormal X m) : IsUnitNormal X (-m) :=
  ⟨h.contMDiff, h.contMDiff_normal.neg, fun p => by simp [h.dot_self],
    fun p v => (neg_dotProduct (m p) _).trans
      ((congrArg Neg.neg (h.dot_mfderiv p v)).trans neg_zero), h.injective_mfderiv⟩

/-- The differential of a map to space on a disc. -/
theorem fderiv_comp_disc {V : S → Fin 3 → ℝ} (hV : ContMDiff (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ V)
    {ψ : ℂ → S} (hψ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ) (w v : ℂ) :
    fderiv ℝ (V ∘ ψ) w v =
      mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) V (ψ w) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ψ w v) := by
  rw [← mfderiv_eq_fderiv]
  exact DFunLike.congr_fun (mfderiv_comp w (hV.mdifferentiableAt (by simp))
    ((hψ w).mdifferentiableAt (by simp))) v

/-- The area of an immersed disc does not vanish. -/
theorem IsUnitNormal.triple_ne_zero (h : IsUnitNormal X m) {ψ : ℂ → S}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ) (w : ℂ) :
    m (ψ w) ⬝ᵥ (fderiv ℝ (X ∘ ψ) w 1 ⨯₃ fderiv ℝ (X ∘ ψ) w Complex.I) ≠ 0 := fun h0 => by
  have hd := fderiv_comp_disc h.contMDiff hψ w
  have hinj : Injective (fderiv ℝ (X ∘ ψ) w) := fun v v' hv =>
    ((hψ w).mfderivToContinuousLinearEquiv (by simp)).injective
      (h.injective_mfderiv _ ((hd v).symm.trans (hv.trans (hd v'))))
  have hm : ∀ v, m (ψ w) ⬝ᵥ fderiv ℝ (X ∘ ψ) w v = 0 := fun v =>
    (congrArg (m (ψ w) ⬝ᵥ ·) (hd v)).trans (h.dot_mfderiv _ _)
  set a := fderiv ℝ (X ∘ ψ) w 1 with ha
  set b := fderiv ℝ (X ∘ ψ) w Complex.I with hb
  have h1 : a ⨯₃ b = 0 := by
    have h2 : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = 0 := by
      have h3 : m (ψ w) ⨯₃ (a ⨯₃ b) = 0 := by
        rw [cross_cross_eq_smul_sub_smul', hm, dotProduct_comm, hm, zero_smul, zero_smul, sub_zero]
      have h4 := cross_dot_cross (m (ψ w)) (a ⨯₃ b) (m (ψ w)) (a ⨯₃ b)
      rw [h3, zero_dotProduct, h.dot_self, one_mul, h0, zero_mul, sub_zero] at h4
      exact h4.symm
    exact dotProduct_self_eq_zero.1 h2
  have h3 : ((a ⬝ᵥ b : ℝ) : ℂ) - ((a ⬝ᵥ a : ℝ) : ℂ) * Complex.I = 0 := hinj (by
    have h4 := cross_cross_eq_smul_sub_smul' a a b
    rw [h1, map_zero] at h4
    rw [map_zero, map_sub, ← Complex.real_smul, ← mul_one ((a ⬝ᵥ b : ℝ) : ℂ), ← Complex.real_smul,
      map_smul, map_smul, ← ha, ← hb, h4])
  have h4 : a ⬝ᵥ a = 0 := by simpa using congrArg Complex.im h3
  have h5 : (1 : ℂ) = 0 := hinj ((dotProduct_self_eq_zero.1 h4).trans (map_zero _).symm)
  exact one_ne_zero h5

/-- A disc with the given orientation. -/
theorem IsUnitNormal.exists_signed_disc (h : IsUnitNormal X m)
    {φ : EuclideanSpace ℝ (Fin 2) → S} (hφ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ)
    (hi : Injective φ) {c : ℝ} (hc : c ≠ 0) :
    ∃ ψ : ℂ → S, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ ∧ Injective ψ ∧ ψ 0 = φ 0 ∧
      range ψ ⊆ range φ ∧ ∀ w, 0 < c *
        (m (ψ w) ⬝ᵥ (fderiv ℝ (X ∘ ψ) w 1 ⨯₃ fderiv ℝ (X ∘ ψ) w Complex.I)) := by
  have key : ∀ L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (φ ∘ L) := fun L w =>
    (L.toDiffeomorph.isLocalDiffeomorph w).comp _ _ (hφ _)
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let ψ : ℂ → S := φ ∘ L
  let T : ℂ → ℝ := fun w =>
    m (ψ w) ⬝ᵥ (fderiv ℝ (X ∘ ψ) w 1 ⨯₃ fderiv ℝ (X ∘ ψ) w Complex.I)
  have hT0 : ∀ w, T w ≠ 0 := h.triple_ne_zero (key L)
  have hY : ContDiff ℝ ∞ (X ∘ ψ) := (h.contMDiff.comp (key L).contMDiff).contDiff
  have hT : Continuous T := by
    have h1 := h.contMDiff_normal.continuous.comp (key L).contMDiff.continuous
    have h2 : ∀ v, Continuous fun w => fderiv ℝ (X ∘ ψ) w v := fun v =>
      (hY.continuous_fderiv (by simp)).clm_apply continuous_const
    simp only [T, dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val]
    have h3 := fun v => continuous_pi_iff.1 (h2 v)
    have h4 := continuous_pi_iff.1 h1
    exact (((h4 0).mul (((h3 _ _).mul (h3 _ _)).sub ((h3 _ _).mul (h3 _ _)))).add
      ((h4 1).mul (((h3 _ _).mul (h3 _ _)).sub ((h3 _ _).mul (h3 _ _))))).add
      ((h4 2).mul (((h3 _ _).mul (h3 _ _)).sub ((h3 _ _).mul (h3 _ _))))
  have hsign : ∀ w, 0 < T 0 * T w := fun w => by
    by_contra! hw
    obtain ⟨w', hw'⟩ := mem_range_of_exists_le_of_exists_ge (continuous_const.mul hT) ⟨w, hw⟩
      ⟨0, mul_self_nonneg (T 0)⟩
    exact mul_ne_zero (hT0 0) (hT0 w') hw'
  have hsq : 0 < T 0 * T 0 := hsign 0
  rcases lt_or_gt_of_ne (mul_ne_zero hc (hT0 0)) with h0 | h0
  · let L' : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.conjCLE.trans L
    refine ⟨φ ∘ L', key L', hi.comp L'.injective, by simp, range_comp_subset_range _ _, fun w => ?_⟩
    have hd : ∀ v, fderiv ℝ (X ∘ φ ∘ L') w v = fderiv ℝ (X ∘ ψ) (conj w) (conj v) := fun v =>
      DFunLike.congr_fun ((hY.differentiable (by simp) (conj w)).hasFDerivAt.comp w
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).fderiv v
    have h1 : m ((φ ∘ L') w) ⬝ᵥ (fderiv ℝ (X ∘ φ ∘ L') w 1 ⨯₃ fderiv ℝ (X ∘ φ ∘ L') w Complex.I) =
        -T (conj w) := by
      rw [hd, hd, map_one, Complex.conj_I, map_neg, map_neg, dotProduct_neg]
      rfl
    rw [h1]
    have h2 := hsign (conj w)
    by_contra! h3
    nlinarith
  · refine ⟨ψ, key L, hi.comp L.injective, by simp [ψ], range_comp_subset_range _ _, fun w => ?_⟩
    have h2 := hsign w
    by_contra! h3
    change c * T w ≤ 0 at h3
    nlinarith

/-- The tube over a disc. -/
def discTube (f : S × ℝ → Y) (ψ : ℂ → S) (c : ℝ) (p : ℝ × ℂ) : Y := f (ψ p.2, c * p.1)

/-- The differential of the tube. -/
theorem mfderiv_discTube (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f) {ψ : ℂ → S}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ) (c : ℝ) (p w : ℝ × ℂ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (discTube f ψ c) p w =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (ψ p.2, c * p.1)
        ((mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ψ p.2 w.2, c * w.1) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 2) (fun p : ℝ × ℂ => ψ p.2) p
      ((mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ψ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) :=
    ((hψ p.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p hasFDerivAt_snd.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) (fun p : ℝ × ℂ => c * p.1) p
      (c • ContinuousLinearMap.fst ℝ ℝ ℂ) := (hasFDerivAt_fst.const_mul c).hasMFDerivAt
  exact DFunLike.congr_fun (((hf (ψ p.2, c * p.1)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (h1.prodMk h2)).mfderiv w

/-- The tube over a disc is periodic. -/
theorem isPeriodicTube_discTube (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
    (hper : ∀ p t, f (p, t + 1) = f (p, t))
    (hηf : ∀ p t, η (f (p, t)) = Complex.exp (2 * Real.pi * t * .I)) {P : Y → S}
    (hPf : ∀ q, P (f q) = q.1) {ψ : ℂ → S} (hψ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ)
    (hi : Injective ψ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsPeriodicTube (𝓡 3) (discTube f ψ (ε / (2 * Real.pi))) := by
  have hk : ε / (2 * Real.pi) ≠ 0 := by
    have := Real.pi_pos
    rcases hε with rfl | rfl <;> positivity
  refine ⟨hf.contMDiff.comp ((hψ.contMDiff.comp contDiff_snd.contMDiff).prodMk
    (contDiff_const.mul contDiff_fst).contMDiff), fun t w => ?_, fun p => ?_, fun p q hpq => ?_⟩
  · have h1 : ε / (2 * Real.pi) * (t + 2 * Real.pi) = ε / (2 * Real.pi) * t + ε := by
      field_simp
    simp only [discTube, h1]
    rcases hε with rfl | rfl
    · exact hper _ _
    · rw [← hper, neg_add_cancel_right]
  · have hA := ((hψ p.2).mfderivToContinuousLinearEquiv (by simp)).bijective
    have hB := ((hf (ψ p.2, ε / (2 * Real.pi) * p.1)).mfderivToContinuousLinearEquiv
      (by simp)).bijective
    rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (discTube f ψ (ε / (2 * Real.pi))) p) = _ from
      funext (mfderiv_discTube hf hψ _ p)]
    refine hB.comp ⟨fun w w' h => ?_, fun v => ?_⟩
    · exact Prod.ext (mul_left_cancel₀ hk (congrArg Prod.snd h)) (hA.1 (congrArg Prod.fst h))
    · obtain ⟨a, ha⟩ := hA.2 v.1
      exact ⟨(v.2 / (ε / (2 * Real.pi)), a), Prod.ext ha (mul_div_cancel₀ _ hk)⟩
  · refine ⟨hi ((hPf _).symm.trans ((congrArg P hpq).trans (hPf _))), ?_⟩
    have h1 := congrArg η hpq
    simp only [discTube, hηf] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 : ((ε / (2 * Real.pi) * p.1 : ℝ) : ℂ) = (ε / (2 * Real.pi) * q.1 : ℝ) + n :=
      mul_right_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination hn)
    have h3 : ε / (2 * Real.pi) * p.1 = ε / (2 * Real.pi) * q.1 + n := by exact_mod_cast h2
    have := Real.pi_pos
    rcases hε with rfl | rfl
    · refine ⟨n, ?_⟩
      field_simp at h3
      linarith
    · refine ⟨-n, ?_⟩
      field_simp at h3
      push_cast
      linarith

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **The frame of the product of an immersed surface and a circle.** -/
theorem IsUnitNormal.exists_frame (h : IsUnitNormal X m) (hη : IsCircleMap η)
    (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
    (hηf : ∀ p t, η (f (p, t)) = Complex.exp (2 * Real.pi * t * .I)) (hs : Surjective f) {P : Y → S}
    (hP : ContMDiff (𝓡 3) (𝓡 2) ∞ P) (hPf : ∀ q, P (f q) = q.1) :
    ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      IsParallelUnit he (fun x => imQ (-m (P x))) ∧
      (∀ x k, angularForm (𝓡 3) η x (fun _ => e k x) = m (P x) k) ∧
      ∀ q (w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q) k,
        he.coeff k (f q) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q w) =
          (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) X q.1 w.1 : Fin 3 → ℝ) k + w.2 * m q.1 k := by
  have hX : ∀ q (w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q),
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (X ∘ P) (f q) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q w) =
        mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) X q.1 w.1 := fun q w => by
    have h1 : (X ∘ P) ∘ f = X ∘ Prod.fst := funext fun q => congrArg X (hPf q)
    have h2 := mfderiv_comp q ((h.contMDiff.comp hP).mdifferentiableAt (x := f q) (by simp))
      ((hf q).mdifferentiableAt (by simp))
    have h3 := mfderiv_comp (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) q
      (h.contMDiff.mdifferentiableAt (x := q.1) (by simp)) mdifferentiableAt_fst
    rw [h1, h3, mfderiv_fst] at h2
    exact (DFunLike.congr_fun h2 w).symm
  have hsurj : ∀ q v, ∃ w, mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q w = v := fun q =>
    ((hf q).mfderivToContinuousLinearEquiv (by simp)).surjective
  obtain ⟨e, he, h1, h2, h3⟩ := exists_isParallelUnit_of_normal (I := 𝓡 3) (M := Y)
    finrank_euclideanSpace_fin hη.contMDiff hη.norm_eq_one (X := X ∘ P) (m := m ∘ P)
    (h.contMDiff.comp hP) (h.contMDiff_normal.comp hP) (fun x => h.dot_self _)
    (fun x v => by
      obtain ⟨q, rfl⟩ := hs x
      obtain ⟨w, rfl⟩ := hsurj q v
      rw [hX, comp_apply, hPf]
      exact h.dot_mfderiv _ _)
    fun x v hv h0 => by
      obtain ⟨q, rfl⟩ := hs x
      obtain ⟨w, rfl⟩ := hsurj q v
      rw [hX] at hv
      rw [angularForm_mfderiv hη hf hηf] at h0
      have h4 : w.1 = 0 := h.injective_mfderiv _ (hv.trans (map_zero _).symm)
      rw [show w = 0 from Prod.ext h4 h0, map_zero]
  refine ⟨e, he, h1, h2, fun q w k => ?_⟩
  rw [h3, hX, angularForm_mfderiv hη hf hηf, comp_apply, hPf]

/-- **A positive frame.** -/
theorem IsUnitNormal.exists_positive_frame [PreconnectedSpace Y] (h : IsUnitNormal X m)
    (o : Manifold.Orientation (𝓡 3) Y) (hη : IsCircleMap η)
    (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
    (hηf : ∀ p t, η (f (p, t)) = Complex.exp (2 * Real.pi * t * .I)) (hs : Surjective f) {P : Y → S}
    (hP : ContMDiff (𝓡 3) (𝓡 2) ∞ P) (hPf : ∀ q, P (f q) = q.1) :
    ∃ m' : S → Fin 3 → ℝ, (m' = m ∨ m' = -m) ∧ ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
      IsParallelUnit he (fun x => imQ (-m' (P x))) ∧
      (∀ x k, angularForm (𝓡 3) η x (fun _ => e k x) = m' (P x) k) ∧
      ∀ q (w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q) k,
        he.coeff k (f q) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q w) =
          (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) X q.1 w.1 : Fin 3 → ℝ) k + w.2 * m' q.1 k := by
  obtain ⟨e, he, h1, h2, h3⟩ := h.exists_frame hη hf hηf hs hP hPf
  obtain ⟨e', he', h1', h2', h3'⟩ := h.neg.exists_frame hη hf hηf hs hP hPf
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y⟩⟩
  · exact ⟨m, Or.inl rfl, e, he, fun x => (hY.false x).elim, h1, h2, h3⟩
  obtain ⟨q, rfl⟩ := hs y
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  set b := (he.toBasisAt (mem_univ (f q))).reindex (finCongr hE.symm) with hbdef
  set b' := (he'.toBasisAt (mem_univ (f q))).reindex (finCongr hE.symm) with hbdef'
  rcases b.orientation_eq_or_eq_neg (o.toFun (f q)) with hb | hb
  · exact ⟨m, Or.inl rfl, e, he, orientation_toBasisAt_eq_of_exists he hE o hb.symm, h1, h2, h3⟩
  rcases b'.orientation_eq_or_eq_neg (o.toFun (f q)) with hb' | hb'
  · exact ⟨-m, Or.inr rfl, e', he', orientation_toBasisAt_eq_of_exists he' hE o hb'.symm,
      h1', h2', h3'⟩
  -- the two frames are reflections of each other
  exfalso
  have hd : 0 < b.det b' := (b.orientation_eq_iff_det_pos b').1 (neg_injective (hb.symm.trans hb'))
  have hent : ∀ i j, he.coeff i (f q) (e' j (f q)) =
      (if i = j then 1 else 0) - 2 * m q.1 i * m q.1 j := fun i j => by
    obtain ⟨w, hw⟩ := ((hf q).mfderivToContinuousLinearEquiv (by simp)).surjective (e' j (f q))
    have hw' : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q w = e' j (f q) := hw
    have k1 := h3 q w i
    have k2 := h3' q w i
    have k3 := angularForm_mfderiv hη hf hηf q w
    rw [hw'] at k1 k2 k3
    rw [h2', hPf] at k3
    rw [he'.coeff_self (mem_univ _)] at k2
    simp only [Pi.neg_apply, eq_comm (a := i)] at k2 k3 ⊢
    linear_combination k1 - k2 - 2 * m q.1 i * k3
  have hdet : b.det b' = -1 := by
    have hf' : (b' : Fin _ → TangentSpace (𝓡 3) (f q)) ∘ finCongr hE.symm =
        fun j => e' j (f q) := funext fun j => by simp [hbdef']
    rw [hbdef, Module.Basis.det_reindex, hf', Module.Basis.det_apply, Matrix.det_fin_three]
    have hm := h.dot_self q.1
    have hrepr : ∀ i j, (he.toBasisAt (mem_univ (f q))).toMatrix (fun j => e' j (f q)) i j =
        he.coeff i (f q) (e' j (f q)) := fun i j => by
      rw [Module.Basis.toMatrix_apply]
      exact (he.coeff_apply_of_mem (mem_univ _) (fun _ => e' j (f q)) i).symm
    simp only [hrepr, hent, dotProduct, Fin.sum_univ_three] at hm ⊢
    simp
    linear_combination -2 * hm
  rw [hdet] at hd
  linarith

omit [T2Space Y] [CompactSpace Y] in
/-- The determinant of the differential of a tube is the area of the disc. -/
theorem IsUnitNormal.det_discTube (h : IsUnitNormal X m)
    (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (hcoeff : ∀ q (w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q) k,
        he.coeff k (f q) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q w) =
          (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) X q.1 w.1 : Fin 3 → ℝ) k + w.2 * m q.1 k)
    {ψ : ℂ → S} (hψ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ) (c : ℝ) (p : ℝ × ℂ) :
    (he.toBasisAt (mem_univ (discTube f ψ c p))).det (fun j =>
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (discTube f ψ c) p (Manifold3.realComplexBasis j)) =
      c * (m (ψ p.2) ⬝ᵥ (fderiv ℝ (X ∘ ψ) p.2 1 ⨯₃ fderiv ℝ (X ∘ ψ) p.2 Complex.I)) := by
  have h1 : ∀ k j, (he.toBasisAt (mem_univ (discTube f ψ c p))).toMatrix (fun j =>
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (discTube f ψ c) p (Manifold3.realComplexBasis j)) k j =
      fderiv ℝ (X ∘ ψ) p.2 (Manifold3.realComplexBasis j).2 k +
        c * (Manifold3.realComplexBasis j).1 * m (ψ p.2) k := fun k j => by
    rw [Module.Basis.toMatrix_apply, mfderiv_discTube hf hψ, fderiv_comp_disc h.contMDiff hψ]
    refine Eq.trans ?_ (hcoeff (ψ p.2, c * p.1)
      ((mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ψ p.2 (Manifold3.realComplexBasis j).2,
        c * (Manifold3.realComplexBasis j).1) : EuclideanSpace ℝ (Fin 2) × ℝ) k)
    exact (he.coeff_apply_of_mem (mem_univ _)
      (fun _ => mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f _ _) k).symm
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [h1, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, map_zero, dotProduct, Fin.sum_univ_three, cross_apply,
    Matrix.cons_val, Pi.zero_apply]
  ring

/-- **The degree from the zeros of a tangent field.** -/
theorem IsUnitNormal.two_mul_degree_eq [IsManifold (𝓡 2) ∞ S] [T2Space S] (h : IsUnitNormal X m)
    {o : Manifold.Orientation (𝓡 3) Y} (hη : IsCircleMap η)
    (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
    (hper : ∀ p t, f (p, t + 1) = f (p, t))
    (hηf : ∀ p t, η (f (p, t)) = Complex.exp (2 * Real.pi * t * .I)) (hs : Surjective f)
    {P : Y → S} (hP : ContMDiff (𝓡 3) (𝓡 2) ∞ P) (hPf : ∀ q, P (f q) = q.1)
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hN : IsParallelUnit he (fun x => imQ (-m (P x))))
    (hcoeff : ∀ q (w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q) k,
        he.coeff k (f q) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q w) =
          (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) X q.1 w.1 : Fin 3 → ℝ) k + w.2 * m q.1 k)
    {V : S → Fin 3 → ℝ} (hV : ContMDiff (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ V) (hVm : ∀ p, m p ⬝ᵥ V p = 0)
    {ι : Type*} [Fintype ι] {z : ι → S} (hz : Injective z) (hV0 : ∀ p, V p = 0 ↔ p ∈ range z)
    {c : ι → ℝ} (hc : ∀ i, c i ≠ 0)
    (hdV : ∀ i a b, crossProduct (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) V (z i) a : Fin 3 → ℝ)
        (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) V (z i) b) =
      -c i • crossProduct (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) X (z i) a : Fin 3 → ℝ)
        (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) X (z i) b)) :
    2 * IsTuraevClass.degree o he η (fieldOf e fun x => imQ (-m (P x))) =
      ∑ i, ((SignType.sign (c i) : SignType) : ℝ) := by
  borelize Y
  obtain ⟨φ, hφ, hφi, hφ0, hφd⟩ := exists_disjoint_ballCharts (E := EuclideanSpace ℝ (Fin 2)) hz
  choose ψ hψ hψi hψ0 hψr hψs using fun i => h.exists_signed_disc (hφ i) (hφi i) (hc i)
  set ε : ι → ℝ := fun i => ((SignType.sign (c i) : SignType) : ℝ) with hεdef
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => by
    rcases lt_or_gt_of_ne (hc i) with h0 | h0
    · exact Or.inr (by simp [hεdef, sign_neg h0])
    · exact Or.inl (by simp [hεdef, sign_pos h0])
  obtain ⟨α, hα⟩ := exists_isWindingHom_of_continuous hη.contMDiff.continuous hη.norm_eq_one
  have hτ := fun i => isPeriodicTube_discTube hf hper hηf hPf (hψ i) (hψi i) (hε i)
  have hPτ : ∀ i c p, P (discTube f (ψ i) c p) = ψ i p.2 := fun i c p => hPf _
  let γ : ι → C(stdSimplex ℝ (Fin 2), Y) := fun i =>
    ⟨fun s => discTube f (ψ i) (ε i / (2 * Real.pi)) (2 * Real.pi * s.1 1, 0),
      (hτ i).contMDiff.continuous.comp ((continuous_const.mul
        ((continuous_apply 1).comp continuous_subtype_val)).prodMk continuous_const)⟩
  have hdir : ∀ x, direction he (fieldOf e fun x => imQ (-m (P x))) x = -m (P x) := fun x => by
    funext k
    have h1 := congrArg (imCoord k) (hN.imQ_direction x)
    fin_cases k <;> simpa [imCoord_apply, imQ_imI, imQ_imJ, imQ_imK] using h1
  rw [SeibergWitten.Cylinder.two_mul_degree_eq_sum_of_zeros o he ho hN.contMDiff_fieldOf
    hN.fieldOf_ne_zero isCompact_univ (fun x hx => (hx (mem_univ x)).elim) (hV.comp hP) one_pos
    (fun x hx => (hx (mem_univ x)).elim) hτ ?_ ?_ ?_ ?_ ?_
    (γ := γ) (fun i s => rfl) hη.contMDiff hα]
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine (hα.2.2 (γ i) ⟨fun s => ε i * s.1 1, continuous_const.mul
      ((continuous_apply 1).comp continuous_subtype_val)⟩ ?_ fun s => ?_).trans ?_
    · have h1 := (hτ i).periodic 0 0
      show discTube f (ψ i) _ (2 * Real.pi * (Pi.single 0 1 : Fin 2 → ℝ) 1, 0) =
        discTube f (ψ i) _ (2 * Real.pi * (Pi.single 1 1 : Fin 2 → ℝ) 1, 0)
      simpa using h1.symm
    · show η (f (ψ i 0, ε i / (2 * Real.pi) * (2 * Real.pi * s.1 1))) =
        Complex.exp (2 * Real.pi * (ε i * s.1 1 : ℝ) * Complex.I)
      rw [hηf, show ε i / (2 * Real.pi) * (2 * Real.pi * s.1 1) = ε i * s.1 1 by field_simp]
    · show ε i * (Pi.single 1 1 : Fin 2 → ℝ) 1 - ε i * (Pi.single 0 1 : Fin 2 → ℝ) 1 = ε i
      simp
  · refine fun i j hij => disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h1 := congrArg P hq
    rw [hPτ, hPτ] at h1
    exact disjoint_left.1 (hφd hij) (hψr i (mem_range_self _)) (h1 ▸ hψr j (mem_range_self _))
  · intro i p
    rw [h.det_discTube hf hcoeff (hψ i), div_mul_eq_mul_div]
    refine div_pos ?_ Real.two_pi_pos
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos (hψs i p.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [hεdef, sign_pos h1] using h2
    · simpa [hεdef, sign_neg h1] using h2
  · intro i t
    rw [comp_apply, hPτ, hV0, hψ0, hφ0]
    exact mem_range_self i
  · intro x hx h0
    obtain ⟨q, rfl⟩ := hs x
    have h1 : V q.1 = 0 := by
      have h2 : m q.1 ⨯₃ V q.1 = 0 := by
        rwa [hdir, comp_apply, hPf, map_neg, LinearMap.neg_apply, neg_eq_zero] at h0
      have h3 := cross_cross_eq_smul_sub_smul' (m q.1) (m q.1) (V q.1)
      rw [h2, map_zero, hVm, h.dot_self, zero_smul, one_smul, zero_sub] at h3
      exact neg_eq_zero.1 h3.symm
    obtain ⟨i, hi⟩ := (hV0 _).1 h1
    have hk : ε i / (2 * Real.pi) ≠ 0 :=
      div_ne_zero (by rcases hε i with h2 | h2 <;> simp [h2]) Real.two_pi_pos.ne'
    refine hx i (q.2 / (ε i / (2 * Real.pi))) ?_
    rw [discTube, mul_div_cancel₀ _ hk, hψ0, hφ0, hi]
  · intro i t
    have h1 : (V ∘ P) ∘ discTube f (ψ i) (ε i / (2 * Real.pi)) = (V ∘ ψ i) ∘ Prod.snd :=
      funext fun p => congrArg V (hPτ i _ p)
    have h2 : ∀ v : ℂ, fderiv ℝ ((V ∘ ψ i) ∘ Prod.snd) (t, (0 : ℂ)) (0, v) =
        fderiv ℝ (V ∘ ψ i) 0 v := fun v => by
      have h3 : HasFDerivAt (V ∘ ψ i) (fderiv ℝ (V ∘ ψ i) 0) ((t, (0 : ℂ)) : ℝ × ℂ).2 :=
        ((hV.comp (hψ i).contMDiff).contDiff.differentiable (by simp) (0 : ℂ)).hasFDerivAt
      rw [(h3.comp (t, (0 : ℂ)) hasFDerivAt_snd).fderiv]
      rfl
    have h3 : ∀ p, p = z i → ∀ a b, crossProduct (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) V p a : Fin 3 → ℝ)
        (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) V p b) =
        -c i • crossProduct (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) X p a : Fin 3 → ℝ)
          (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) X p b) := by
      rintro p rfl
      exact hdV i
    have h4 : fderiv ℝ (V ∘ ψ i) 0 1 ⨯₃ fderiv ℝ (V ∘ ψ i) 0 Complex.I =
        -c i • (fderiv ℝ (X ∘ ψ i) 0 1 ⨯₃ fderiv ℝ (X ∘ ψ i) 0 Complex.I) := by
      rw [fderiv_comp_disc hV (hψ i), fderiv_comp_disc hV (hψ i),
        fderiv_comp_disc h.contMDiff (hψ i), fderiv_comp_disc h.contMDiff (hψ i)]
      exact h3 _ ((hψ0 i).trans (hφ0 i)) _ _
    rw [h1, h2, h2, h4, hdir, hPτ, neg_dotProduct, neg_smul, dotProduct_neg, neg_neg,
      dotProduct_smul, smul_eq_mul]
    exact hψs i 0

end FurtherProofs.MonopoleKnot
