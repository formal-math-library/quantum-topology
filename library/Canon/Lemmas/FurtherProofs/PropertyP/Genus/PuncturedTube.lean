/-
Products of a torus and the plane without a point.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusPart

/-!
# Products of a torus and the plane without a point

An embedding of framed surfaces which preserves the frames up to a factor gives an embedding of
their products with a torus.  So the product of a torus and the plane without a point is a part of
the product of the torus and the plane, with the same neck.

## Main definitions

* `FurtherProofs.PropertyP.PuncturedPlane.punctured`: the plane without the origin.

## Main results

* `FurtherProofs.PropertyP.exists_isPart_torusPiece_map`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

section Map

variable {P P' : Type} [TopologicalSpace P] [ChartedSpace ℂ P] [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P]
  [SigmaCompactSpace P] [TopologicalSpace P'] [ChartedSpace ℂ P'] [IsManifold 𝓘(ℝ, ℂ) ∞ P']
  [T2Space P'] [SigmaCompactSpace P'] {v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p}
  {v' : Fin 2 → (p : P') → TangentSpace 𝓘(ℝ, ℂ) p}

/-- **An embedding of surfaces** which preserves the frames up to a factor gives an embedding of
their products with a torus. -/
theorem exists_isPart_torusPiece_map (n : Fin 2 → ℤ) (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ)
    (hv' : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v' univ) {a : P' → P}
    (ha : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a) (hai : Function.Injective a) {c : P' → ℝ}
    (hc : ∀ p, 0 < c p)
    (hac : ∀ i p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) a p (v' i p) : ℂ) = c p • v i (a p)) :
    ∃ τ : torusPiece n hv' → torusPiece n hv, Piece.IsPart τ ∧
      (∀ p s, τ (torusPiece.mk n hv' (p, s)) = torusPiece.mk n hv (a p, s)) ∧
      (∀ i x, ∃ p, mfderiv (𝓡 4) (𝓡 4) τ x ((torusPiece n hv').frame i x) =
        (![c p, c p, 1, 1] : Fin 4 → ℝ) i • (torusPiece n hv).frame i (τ x)) ∧
      ∀ x, ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
        (∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + t • M).det ≠ 0) ∧
        ∀ i, mfderiv (𝓡 4) (𝓡 4) τ x ((torusPiece n hv').frame i x) =
          ∑ j, M i j • (torusPiece n hv).frame j (τ x) := by
  have hl' := torusPiece.isLocalDiffeomorph_mk n hv'
  have hl := torusPiece.isLocalDiffeomorph_mk n hv
  let b (p : P' × EuclideanSpace ℝ (Fin 2)) : P × EuclideanSpace ℝ (Fin 2) := (a p.1, p.2)
  have hb : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ b :=
    (ha.comp contMDiff_fst).prodMk contMDiff_snd
  have key (p p') : torusPiece.mk n hv (b p) = torusPiece.mk n hv (b p') ↔
      torusPiece.mk n hv' p = torusPiece.mk n hv' p' := by
    rw [torusPiece.mk_eq_iff, torusPiece.mk_eq_iff]
    exact and_congr_left' hai.eq_iff
  choose r hr using torusPiece.exists_mk_eq n hv'
  obtain ⟨τ, hτ, -, hτs⟩ := exists_descend isOpen_univ (fun p _ => hl' p)
    (hl.contMDiff.comp hb).contMDiffOn (fun p _ p' _ hp => (key p p').2 hp)
      fun x => torusPiece.mk n hv (b (r x))
  have hτ1 (p) : τ (torusPiece.mk n hv' p) = torusPiece.mk n hv (b p) := hτ p trivial
  have hd (p) (i) : mfderiv (𝓡 4) (𝓡 4) τ (torusPiece.mk n hv' p)
      ((torusPiece n hv').frame i (torusPiece.mk n hv' p)) =
        (![c p.1, c p.1, 1, 1] : Fin 4 → ℝ) i •
          (torusPiece n hv).frame i (τ (torusPiece.mk n hv' p)) := by
    have h1 : HasMFDerivAt (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) b p
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) a p.1).prodMap (.id ℝ (EuclideanSpace ℝ (Fin 2)))) := by
      have h := HasMFDerivAt.prodMap (p := p) ((ha p.1).mdifferentiableAt (by simp)).hasMFDerivAt
        (hasMFDerivAt_id (I := 𝓡 2) p.2)
      rwa [mfderiv_id] at h
    rw [← torusPiece.mfderiv_mk, hτ1]
    refine (mfderiv_comp_apply p ((hτs p trivial).mdifferentiableAt (by simp))
      ((hl' p).contMDiffAt.mdifferentiableAt (by simp)) _).symm.trans ?_
    rw [show τ ∘ torusPiece.mk n hv' = torusPiece.mk n hv ∘ b from funext hτ1]
    refine (mfderiv_comp_apply p ((hl _).contMDiffAt.mdifferentiableAt (by simp))
      h1.mdifferentiableAt _).trans ?_
    rw [h1.mfderiv, ← torusPiece.mfderiv_mk]
    refine Eq.trans (congrArg _ ?_) (map_smul _ _ _)
    refine Fin.cases (Prod.ext (hac 0 p.1) ?_) (fun i => ?_) i
    · exact (smul_zero (c p.1)).symm
    · have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) a p.1
          (torusNormal i (FlatTorus.proj p.2) • v' 1 p.1) : ℂ) =
            torusNormal i (FlatTorus.proj p.2) • c p.1 • v 1 (a p.1) :=
        (map_smul _ _ _).trans (congrArg _ (hac 1 p.1))
      have h3 : (torusTangent n 0 (FlatTorus.proj p.2) : EuclideanSpace ℝ (Fin 2)) = 0 :=
        PiLp.ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      refine Prod.ext (h2.trans ?_) ?_ <;> fin_cases i
      · exact smul_comm _ _ _
      · exact (zero_smul ℝ _).trans ((one_smul ℝ _).trans (zero_smul ℝ _)).symm
      · exact (zero_smul ℝ _).trans ((one_smul ℝ _).trans (zero_smul ℝ _)).symm
      · exact h3.trans ((congrArg (c p.1 • ·) h3).trans (smul_zero _)).symm
      · exact (one_smul ℝ _).symm
      · exact (one_smul ℝ _).symm
  have hd0 (p) (i) : 0 < (![c p, c p, 1, 1] : Fin 4 → ℝ) i := by
    fin_cases i
    exacts [hc p, hc p, one_pos, one_pos]
  have hd1 (x) (i) : mfderiv (𝓡 4) (𝓡 4) τ x ((torusPiece n hv').frame i x) =
      ∑ j, Matrix.diagonal ![c (r x).1, c (r x).1, 1, 1] i j • (torusPiece n hv).frame j (τ x) := by
    have h := hd (r x) i
    rw [hr] at h
    simpa [Matrix.diagonal_apply] using h
  refine ⟨τ, ⟨fun x y hxy => ?_, fun x => ?_, fun g x => ?_, fun x => ⟨_, ?_, hd1 x⟩⟩,
    fun p s => hτ1 (p, s), fun i x => ⟨(r x).1, ?_⟩, fun x => ⟨_, fun t ht => ?_, hd1 x⟩⟩
  · rw [← hr x, ← hr y, hτ1, hτ1] at hxy
    rw [← hr x, ← hr y]
    exact (key _ _).1 hxy
  · rw [← hr x]
    exact hτs _ trivial
  · obtain ⟨⟨p, s⟩, rfl⟩ := torusPiece.exists_mk_eq n hv' x
    rw [torusPiece.smul_mk n hv' g p (s' := WithLp.toLp 2 fun i => s i + if g i = 1 then 0 else 1)
      fun i => rfl, hτ1, hτ1]
    exact (torusPiece.smul_mk n hv g (a p) fun i => rfl).symm
  · rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => hd0 _ i
  · have h := hd (r x) i
    rwa [hr] at h
  · rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
      Matrix.diagonal_add, Matrix.det_diagonal]
    refine (Finset.prod_pos fun i _ => ?_).ne'
    have h1 := hd0 (r x).1 i
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    rcases ht.1.eq_or_lt with rfl | h2
    · norm_num
    · nlinarith [ht.2, mul_pos h2 h1]

end Map

/-- The plane without the origin. -/
@[simps toFun card]
def PuncturedPlane.punctured : PuncturedPlane 1 where
  toFun := ⟨fun z => 2 * z, by fun_prop⟩
  outerRoot := ⟨fun z => 2 * z, by fun_prop⟩
  card := 1
  zero _ := 0
  scale _ := 1 / 2
  branch _ := RingHom.id ℂ
  radius := 1 / 2
  contDiff_toFun := contDiff_const.mul contDiff_id
  outerRoot_pow _ _ := pow_one _
  one_le_norm_outerRoot z hz := by
    rw [ContinuousMap.coe_mk, norm_mul, Complex.norm_ofNat]
    linarith
  radius_pos := by norm_num
  radius_lt_one := by norm_num
  norm_scale _ := by norm_num
  branch_eq _ := .inl rfl
  norm_le _ z hz := by
    rw [zero_add, norm_mul]
    norm_num
    linarith
  apply_eq _ z _ := by
    rw [ContinuousMap.coe_mk, RingHom.id_apply]
    ring
  exists_eq z hz := ⟨0, 2 * z, hz, by ring⟩
  eq_of_eq _ _ _ _ _ _ _ := Subsingleton.elim _ _

/-- The points of the space of first roots are the points at which the function is not zero. -/
theorem RootSpace.ext_proj {W : Type*} [TopologicalSpace W] {F : C(W, ℂ)} {p p' : RootSpace 1 F}
    (h : p.proj = p'.proj) : p = p' := by
  refine RootSpace.ext h ?_
  rw [← pow_one p.root, ← pow_one p'.root, p.root_pow, p'.root_pow, h]

/-- **The product of a torus and the plane without points** is a part of the product of the torus
and the plane, with the same neck. -/
theorem exists_isPart_torusHalf_whole (Z : PuncturedPlane 1) (n : Fin 2 → ℤ) :
    ∃ g : (torusHalf Z n).toPiece → (torusHalf (.whole 1) n).toPiece, Piece.IsPart g ∧
      (∀ x, (torusHalf (.whole 1) n).neckTime (g x) = (torusHalf Z n).neckTime x) ∧
      (∀ t y, 0 < t → g ((torusHalf Z n).neck (t, y)) = (torusHalf (.whole 1) n).neck (t, y)) ∧
      (∀ x, ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
        (∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + t • M).det ≠ 0) ∧
        ∀ i, mfderiv (𝓡 4) (𝓡 4) g x ((torusHalf Z n).toPiece.frame i x) =
          ∑ j, M i j • (torusHalf (.whole 1) n).toPiece.frame j (g x)) ∧
      (∀ ζ p, sheetCoordinates n ζ p ∈ range g ↔ Z.toFun p.2 ≠ 0) ∧
      ∃ C : ℝ, ∀ i x, ∃ t, |t| ≤ C ∧ mfderiv (𝓡 4) (𝓡 4) g x ((torusHalf Z n).toPiece.frame i x) =
        t • (torusHalf (.whole 1) n).toPiece.frame i (g x) := by
  let a (p : RootSpace 1 Z.toFun) : RootSpace 1 (PuncturedPlane.whole 1).toFun :=
    sheetPoint 1 p.proj
  have hai : Function.Injective a := fun p p' hp => RootSpace.ext_proj
    (congrArg (RootSpace.proj (F := (PuncturedPlane.whole 1).toFun)) hp)
  have hw (p : RootSpace 1 Z.toFun) : 0 < (PuncturedPlane.whole 1).factor p.proj :=
    PuncturedPlane.factor_pos _ one_ne_zero
  obtain ⟨g, hg, hg1, hg2, hg3⟩ := exists_isPart_torusPiece_map n
    (PuncturedPlane.whole 1).isLocalFrameOn_frame Z.isLocalFrameOn_frame (a := a)
    ((isLocalDiffeomorph_sheetPoint 1).contMDiff.comp RootSpace.contMDiff_proj) hai
    (c := fun p => Z.factor p.proj / (PuncturedPlane.whole 1).factor p.proj)
    (fun p => div_pos (Z.factor_pos (Z.toFun_proj_ne_zero p)) (hw p)) fun i p => by
      have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (sheetPoint (k := 1) 1) p.proj :=
        (isLocalDiffeomorph_sheetPoint 1 p.proj).contMDiffAt.mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) RootSpace.proj p :=
        (RootSpace.contMDiff_proj p).mdifferentiableAt (n := ∞) (by simp)
      refine (mfderiv_comp_apply p h1 h2 _).trans ?_
      rw [Z.mfderiv_proj_frame, ← mfderiv_sheetPoint]
      refine Eq.trans (congrArg _ ?_) (map_smul _ _ _)
      refine ((smul_smul _ _ (![1, Complex.I] i : ℂ)).trans ?_).symm
      rw [div_mul_cancel₀ _ (hw p).ne']
  refine ⟨g, hg, fun x => ?_, fun t y ht => ?_, hg3, fun ζ p => ⟨?_, fun hp => ?_⟩, ?_⟩
  · obtain ⟨p, rfl⟩ := torusPiece.exists_mk_eq n Z.isLocalFrameOn_frame x
    show PuncturedPlane.outerTime (torusBase n _ (g (torusPiece.mk n _ p))).1.proj =
      PuncturedPlane.outerTime (torusBase n _ (torusPiece.mk n _ p)).1.proj
    rw [hg1, torusPiece.base_mk, torusPiece.base_mk]
    rfl
  · obtain ⟨ζ, x, rfl⟩ := isTorusUnion_slicePoint.exists_eq y
    obtain rfl : ζ = 1 := Subsingleton.elim _ _
    refine (congrArg g (torusHalf_neck Z n 1 ht x)).trans ?_
    refine Eq.trans ?_ (torusHalf_neck (.whole 1) n 1 ht x).symm
    refine (hg1 _ _).trans (congrArg (fun p => torusPiece.mk n _ (p, endTorus (t, x)))
      (RootSpace.ext_proj ?_))
    exact (Z.proj_outerEnd (s := endPlane (t, x)) ht 1).trans
      (PuncturedPlane.proj_outerEnd (.whole 1) (s := endPlane (t, x)) ht 1).symm
  · rintro ⟨x, hx⟩
    obtain ⟨p', rfl⟩ := torusPiece.exists_mk_eq n Z.isLocalFrameOn_frame x
    have h1 := ((torusPiece.mk_eq_iff n _ _ _).1 ((hg1 _ _).symm.trans hx)).1
    rw [show p.2 = p'.1.proj from (congrArg RootSpace.proj h1).symm]
    exact Z.toFun_proj_ne_zero _
  · refine ⟨torusPiece.mk n _ (RootSpace.mk p.2 (Z.toFun p.2) hp (pow_one _).symm,
      WithLp.toLp 2 p.1), (hg1 _ _).trans ?_⟩
    exact congrArg (fun q => torusPiece.mk n _ (q, WithLp.toLp 2 p.1)) (RootSpace.ext_proj rfl)
  · have h1 (Z : PuncturedPlane 1) : Continuous Z.factor := by
      unfold PuncturedPlane.factor
      fun_prop
    have hF := (h1 Z).div (h1 (.whole 1)) fun z => (PuncturedPlane.factor_pos _ one_ne_zero).ne'
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn hF.continuousOn
    have h2 (z : ℂ) : |Z.factor z / (PuncturedPlane.whole 1).factor z| ≤ max C 1 := by
      by_cases hz : z ∈ Metric.closedBall 0 3
      · exact (hC z hz).trans (le_max_left _ _)
      · have hz' : 3 ≤ ‖z‖ := by
          rw [mem_closedBall_zero_iff] at hz
          exact (not_le.1 hz).le
        rw [Z.factor_of_ge hz', PuncturedPlane.factor_of_ge _ hz', div_self, abs_one]
        · exact le_max_right _ _
        · have : 0 < ‖z‖ := by linarith
          positivity
    refine ⟨max C 1, fun i x => ?_⟩
    obtain ⟨p, hp⟩ := hg2 i x
    refine ⟨_, ?_, hp⟩
    fin_cases i
    exacts [h2 _, h2 _, abs_one.trans_le (le_max_right _ _), abs_one.trans_le (le_max_right _ _)]

end FurtherProofs.PropertyP
