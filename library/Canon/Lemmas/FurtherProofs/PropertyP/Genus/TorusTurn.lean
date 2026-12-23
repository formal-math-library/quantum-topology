/-
Products of a torus and a surface with frames which turn differently are isometric.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusMotion
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Regular
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PullbackFrame

/-!
# Products of a torus and a surface with different frames

The frame of a torus may turn along it.  The products of the torus and a framed surface are then
isometric to that for a frame which does not turn.

## Main definitions

* `FurtherProofs.PropertyP.torusPieceMap n hv`: the diffeomorphism.
* `FurtherProofs.PropertyP.steadyFrame n hv`: the frame which does not turn along the torus.

## Main results

* `FurtherProofs.PropertyP.isIsometry_torusPieceMap`
* `FurtherProofs.PropertyP.frameMatrix_steadyFrame`: the rotation between the two frames.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open Manifold.FlatTorus (torusPhase)

noncomputable section

namespace FurtherProofs.PropertyP

section Twist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {e' : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}
  {φ : M ≃ₘ^∞⟮I, I⟯ N} {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}

/-- The frame which a diffeomorphism carries to a twisted frame is twisted. -/
theorem IsFrameDiffeo.isTwist (h : IsFrameDiffeo G e' f φ) (ht : IsTwist f q) : IsTwist e' q := by
  have h0 : ∀ g : G, ContMDiff I I ∞ fun x : M => g • x := fun g =>
    (φ.symm.contMDiff.comp ((ht.contMDiff_smul g).comp φ.contMDiff)).congr fun x => by
      rw [Function.comp_apply, Function.comp_apply, ← h.map_smul, φ.symm_apply_apply]
  refine ⟨h0, fun g x hx => ht.eq_one_of_smul_eq g (φ x) (by rw [← h.map_smul, hx]),
    fun g i x => ?_, ht.norm_eq_one, ht.mul⟩
  have hφ : ∀ x, MDifferentiableAt I I φ x := fun x => φ.contMDiff.mdifferentiable (by simp) x
  have h1 := (hφ (g • x)).hasMFDerivAt.comp x ((h0 g x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((ht.contMDiff_smul g (φ x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    (hφ x).hasMFDerivAt
  rw [show (fun y : N => g • y) ∘ φ = φ ∘ fun x => g • x from
    funext fun x => (h.map_smul g x).symm] at h2
  refine ((φ.isLocalDiffeomorph (g • x)).mfderivToContinuousLinearEquiv (by simp)).injective ?_
  exact (DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (e' i x)).trans
    ((congrArg (mfderiv I I (fun y : N => g • y) (φ x)) (h.mfderiv_eq x i)).trans
      ((ht.mfderiv_smul g i (φ x)).trans ((congrArg (fun y => (f i y : E))
        (h.map_smul g x).symm).trans (h.mfderiv_eq (g • x) i).symm)))

end Twist

variable {P : Type} [TopologicalSpace P] [ChartedSpace ℂ P]
  {v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p} [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P]
  [SigmaCompactSpace P] (n : Fin 2 → ℤ) (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ)

/-- The products with frames of the torus which turn differently are diffeomorphic. -/
def torusPieceMap : torusPiece n hv ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ torusPiece 0 hv :=
  ((torusRoots P).toPiece finrank_complex_prod
    (isLocalFrameOn_stableFrame hv (isStableFrame_torusTangent n))).symm.trans
      ((torusRoots P).toPiece finrank_complex_prod
        (isLocalFrameOn_stableFrame hv (isStableFrame_torusTangent 0)))

theorem torusBase_torusPieceMap (x : torusPiece n hv) :
    torusBase 0 hv (torusPieceMap n hv x) = torusBase n hv x :=
  RootData.base_toPiece _

theorem torusPieceMap_smul (g : Fin 2 → ℤˣ) (x : torusPiece n hv) :
    torusPieceMap n hv (g • x) = g • torusPieceMap n hv x :=
  (congrArg _ (RootData.toPiece_symm_smul g x)).trans ((torusRoots P).toPiece_smul _ _ g _)

/-- The frame of the product which does not turn along the torus. -/
def steadyFrame (i : Fin 4) (x : torusPiece n hv) : TangentSpace (𝓡 4) x :=
  VectorField.mpullback (𝓡 4) (𝓡 4) (torusPieceMap n hv) ((torusPiece 0 hv).frame i) x

theorem isFrameDiffeo_torusPieceMap : IsFrameDiffeo (Fin 2 → ℤˣ) (steadyFrame n hv)
    (torusPiece 0 hv).frame (torusPieceMap n hv) where
  map_smul := torusPieceMap_smul n hv
  mfderiv_eq x _ := mfderiv_mpullback (torusPieceMap n hv).isLocalDiffeomorph _ x

theorem isLocalFrameOn_steadyFrame :
    IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ (steadyFrame n hv) univ :=
  isLocalFrameOn_mpullback (torusPieceMap n hv).isLocalDiffeomorph (torusPiece 0 hv).isLocalFrameOn

/-- The rotation by `a` of the last two coordinates. -/
def lastTurn (a : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, a.re, -a.im; 0, 0, a.im, a.re]

theorem lastTurn_mem {a : ℂ} (ha : a.re ^ 2 + a.im ^ 2 = 1) :
    lastTurn a ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lastTurn, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
  · simp [lastTurn, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    linarith

omit [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P] [SigmaCompactSpace P] in
/-- A frame of the torus which does not turn, in one which turns. -/
theorem stableFrame_torusTangent_eq (i : Fin 4) (w : P × FlatTorus 2) :
    (stableFrame v torusNormal (torusTangent 0) i w : ℂ × EuclideanSpace ℝ (Fin 2)) =
      ∑ j, lastTurn (torusPhase n w.2) i j • stableFrame v torusNormal (torusTangent n) j w := by
  have h1 : ∀ (a x y : ℂ) (i : Fin 4), (Fin.cons x fun k => (![1, 0, 0] : Fin 3 → ℝ) k • y :
      Fin 4 → ℂ) i = lastTurn a i 0 • x + lastTurn a i 1 • y := fun a x y i => by
    refine Fin.cases (by simp [lastTurn]) (fun k => ?_) i
    rw [Fin.cons_succ]
    fin_cases k <;> simp [lastTurn]
  have h2 : ∀ a : ℂ, a.re ^ 2 + a.im ^ 2 = 1 → ∀ i : Fin 4,
      (Fin.cons 0 (Fin.cons 0 fun k => .single k 2) : Fin 4 → EuclideanSpace ℝ (Fin 2)) i =
        !₂[2 * (lastTurn a i 2 * a.re - lastTurn a i 3 * a.im),
          2 * (lastTurn a i 2 * a.im + lastTurn a i 3 * a.re)] := fun a h i => by
    refine PiLp.ext fun j => ?_
    refine Fin.cases ?_ (Fin.cases ?_ fun k => ?_) i
    · fin_cases j <;> simp [lastTurn]
    · fin_cases j <;> simp [lastTurn]
    · rw [Fin.cons_succ, Fin.cons_succ]
      fin_cases k <;> fin_cases j <;> simp [lastTurn] <;> linarith
  refine Eq.trans (Prod.ext ?_ ?_) (sum_smul_stableFrame_torusTangent n _ w).symm
  · refine Eq.trans ?_ (h1 _ (v 0 w.1) (v 1 w.1) i)
    exact Fin.cases rfl (fun i => rfl) i
  · refine Eq.trans ?_ (h2 _ (re_sq_add_im_sq_torusPhase n w.2) i)
    exact Fin.cases rfl (fun i => torusTangent_zero i w.2) i

theorem mfderiv_torusBase_steadyFrame (i : Fin 4) (x : torusPiece n hv) :
    mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) (torusBase n hv) x (steadyFrame n hv i x) =
      stableFrame v torusNormal (torusTangent 0) i (torusBase n hv x) := by
  have h1 : ∀ b : torusPiece n hv → P × FlatTorus 2, torusBase 0 hv ∘ torusPieceMap n hv = b →
      mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) b x (steadyFrame n hv i x) =
        stableFrame v torusNormal (torusTangent 0) i (b x) := by
    rintro _ rfl
    refine (mfderiv_comp_apply x
      ((isLocalDiffeomorph_torusBase 0 hv).contMDiff.mdifferentiable (by simp) _)
        ((torusPieceMap n hv).contMDiff.mdifferentiable (by simp) x) _).trans ?_
    rw [(isFrameDiffeo_torusPieceMap n hv).mfderiv_eq, mfderiv_torusBase_frame]
    rfl
  exact h1 _ (funext (torusBase_torusPieceMap n hv))

theorem frameMatrix_steadyFrame (x : torusPiece n hv) :
    frameMatrix (torusPiece n hv).isLocalFrameOn (steadyFrame n hv) x =
      lastTurn (torusPhase n (torusBase n hv x).2) := by
  refine frameMatrix_eq _ fun i => ?_
  refine ((isLocalDiffeomorph_torusBase n hv x).mfderivToContinuousLinearEquiv
    (by simp)).injective ((mfderiv_torusBase_steadyFrame n hv i x).trans
      ((stableFrame_torusTangent_eq n i _).trans ?_))
  refine Eq.trans ?_ (map_sum (mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) (torusBase n hv) x) _ _).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, mfderiv_torusBase_frame]

/-- The products are isometric. -/
theorem isIsometry_torusPieceMap : IsIsometry (Fin 2 → ℤˣ) (torusPiece n hv).isLocalFrameOn
    (steadyFrame n hv) (torusPiece 0 hv).frame (torusPieceMap n hv) where
  toIsFrameDiffeo := isFrameDiffeo_torusPieceMap n hv
  mem x := by
    rw [frameMatrix_steadyFrame]
    exact lastTurn_mem (re_sq_add_im_sq_torusPhase n _)

/-- Functions of the torus are bounded with all derivatives. -/
theorem isBoundedFunction_torusBase {g : FlatTorus 2 → ℝ} (hg : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ g) :
    IsBoundedFunction (torusPiece n hv).frame fun x => g (torusBase n hv x).2 := by
  have h1 : ContMDiff (𝓡 4) (𝓡 2) ∞ fun x => (torusBase n hv x).2 :=
    contMDiff_snd.comp (isLocalDiffeomorph_torusBase n hv).contMDiff
  have h2 : ∀ l : List (Fin 4), ∃ g' : FlatTorus 2 → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ g' ∧
      l.foldr (frameDeriv (torusPiece n hv).frame) (fun x => g (torusBase n hv x).2) =
        fun x => g' (torusBase n hv x).2 := fun l => by
    induction l with
    | nil => exact ⟨g, hg, rfl⟩
    | cons i l ih =>
      obtain ⟨g', hg', h⟩ := ih
      refine ⟨(Fin.cons 0 fun i => frameDeriv (torusTangent n) i g' : Fin 4 → FlatTorus 2 → ℝ) i,
        ?_, ?_⟩
      · exact Fin.cases contMDiff_const (fun i => contMDiff_frameDeriv
          ((isStableFrame_torusTangent n).contMDiff_tangent i) hg') i
      · rw [List.foldr_cons, h]
        funext x
        refine (frameDeriv_eq_of_mfderiv (f := fun w : P × FlatTorus 2 => g' w.2)
          ((isLocalDiffeomorph_torusBase n hv).contMDiff.mdifferentiable (by simp) x)
          (mfderiv_torusBase_frame n hv i x) ((hg'.comp contMDiff_snd).mdifferentiable (by simp)
            _)).trans ?_
        rw [frameDeriv_stableFrame_comp_snd (hg'.mdifferentiable (by simp) _)]
        exact Fin.cases rfl (fun i => rfl) i
  refine ⟨hg.comp h1, fun l => ?_⟩
  obtain ⟨g', hg', h⟩ := h2 l
  obtain ⟨C, hC⟩ := (isCompact_range hg'.continuous).isBounded.exists_norm_le
  refine ⟨C.toNNReal, fun x => ?_⟩
  rw [h, ← norm_toNNReal]
  exact Real.toNNReal_le_toNNReal (hC _ (mem_range_self _))

end FurtherProofs.PropertyP
