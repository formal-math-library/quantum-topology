/-
Flat connections on the ends of products of a torus and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.FlatProduct
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SignedTurn

/-!
# Parallel frames on the ends of products with a torus

A twisted flat connection on the product of a torus and a surface has a twisted parallel frame in
the coordinates of each end of the surface.  Along the end the frame changes by a sign.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceEnd.logEnd`: the coordinates of an end of the product.
* `FurtherProofs.PropertyP.SurfaceEnd.IsEndFrame`: parallel frames on an end.

## Main results

* `FurtherProofs.PropertyP.SurfaceEnd.exists_isEndFrame`: flat connections have parallel frames.
* `FurtherProofs.PropertyP.SurfaceEnd.IsEndFrame.eq_or_eq_neg`: they are unique up to sign.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The pull-back of a form at a vector whose image is a combination of the fields of the frame. -/
theorem formPullback_apply_of_mfderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
    {e : ι → (x : M) → TangentSpace I x} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {he : IsLocalFrameOn I E ∞ e univ} {p : F → M} {x v : F} {c : ι → ℝ}
    (h : mfderiv 𝓘(ℝ, F) I p x v = ∑ i, c i • e i (p x)) (A : ι → M → ℍ[ℝ]) :
    formPullback he p A x v = ∑ i, c i • A i (p x) :=
  (congrArg (Manifold.ofFrameMap he A (p x)) h).trans <|
    (map_sum (Manifold.ofFrameMap he A (p x)) (fun i => (c i • e i (p x) : E)) _).trans <|
      Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans
        (congrArg _ (Manifold.ofFrame_apply_frame he A i _))

namespace SurfaceEnd

variable {P : Type} [TopologicalSpace P] [ChartedSpace ℂ P]
  {v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p} [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P]
  [SigmaCompactSpace P] (E : SurfaceEnd v) (n : Fin 2 → ℤ) (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ)

/-- The coordinates of an end of the product, with the logarithm of the time. -/
def logEnd (y : ℝ × (Fin 3 → ℝ)) : torusPiece n hv :=
  (E.torusEnd n hv).toFun (Real.exp y.1, y.2)

/-- It is an odd map. -/
theorem isOddMap_logEnd : IsOddMap (𝓡 4) pairTwist (E.logEnd n hv)
    (fun k => (0, halfShift (Pi.mulSingle k (-1)))) fun k => Pi.mulSingle k (-1) := by
  have h1 : ContDiff ℝ ∞ fun y : ℝ × (Fin 3 → ℝ) => (Real.exp y.1, y.2) :=
    (Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd
  refine isOddMap_productPoint (F := ℝ × (Fin 3 → ℝ))
    (f := fun y => E.toFun (endPlane (Real.exp y.1, y.2)))
    (l := fun y => endTorus (Real.exp y.1, y.2)) (fun y => ?_) (endTorus.contDiff.comp h1)
    fun k y => ⟨?_, PiLp.ext fun i => ?_⟩
  · have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ E.toFun (endPlane (Real.exp y.1, y.2)) :=
      E.contMDiffOn_toFun.contMDiffAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (Real.exp_pos _))
    exact h2.comp y (endPlane.contDiff.comp h1).contMDiff.contMDiffAt
  · simp [endPlane_apply, halfShift, Matrix.vecHead, Matrix.vecTail]
  · fin_cases k <;> fin_cases i <;>
      simp [endTorus_apply, halfShift, Matrix.vecHead, Matrix.vecTail, mul_add]

/-- The end closes up. -/
theorem logEnd_add_single (y : ℝ × (Fin 3 → ℝ)) :
    E.logEnd n hv (y + (0, Pi.single 2 1)) = E.logEnd n hv y :=
  ((E.torusEnd n hv).toFun_eq_iff _ _ _ _ (Real.exp_pos _) (Real.exp_pos _)).2
    ⟨by simp, Pi.single 2 1, fun i => by fin_cases i <;> simp⟩

variable {n hv} in
/-- The function `a` is a twisted parallel frame of the connection `A` in the coordinates of the
end.  Along the end of the surface it changes its sign as `σ` says. -/
structure IsEndFrame (A : Fin 4 → torusPiece n hv → ℍ[ℝ]) (σ : ℤˣ) (a : ℝ × (Fin 3 → ℝ) → ℍ[ℝ]) :
    Prop where
  isFrameAlong : IsFrameAlong (.id ℝ (ℝ × (Fin 3 → ℝ)))
    (formPullback (torusPiece n hv).isLocalFrameOn (E.logEnd n hv) A) univ a
  isSignedTurn (r : ℝ) : IsSignedTurn σ fun x => a (r, x)

variable {E n hv} {A : Fin 4 → torusPiece n hv → ℍ[ℝ]} {w : torusPiece n hv → ℍ[ℝ]}

/-- The pull-back of a connection to a vector space. -/
private theorem isConnectionOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hA : IsConnection (𝓡 4) pairTwist A) {p : F → torusPiece n hv}
    (hp : ContMDiff 𝓘(ℝ, F) (𝓡 4) ∞ p) :
    IsConnectionOn (formPullback (torusPiece n hv).isLocalFrameOn p A) univ :=
  ⟨contDiffOn_formPullback isOpen_univ hp.contMDiffOn fun i => (hA i).1,
    fun _ v _ => re_formPullback (fun i => (hA i).2.1) v⟩

variable (E) in
/-- **Flat connections have parallel frames** on the ends. -/
theorem exists_isEndFrame (hA : IsConnection (𝓡 4) pairTwist A)
    (hF : ∀ i j x, curvature (torusPiece n hv).isLocalFrameOn A i j x = 0) :
    ∃ σ a, E.IsEndFrame A σ a := by
  have ht := (torusPiece n hv).isTwist
  have h1 := E.isOddMap_logEnd n hv
  obtain ⟨a, ha, has⟩ := h1.exists_isFrameAlong ht hA hF
  have h2 : E.logEnd n hv ∘ (fun y => y + (0, Pi.single 2 1)) = E.logEnd n hv :=
    funext (E.logEnd_add_single n hv)
  have h3 : IsFrameAlong (.id ℝ _) (formPullback (torusPiece n hv).isLocalFrameOn (E.logEnd n hv) A)
      univ (a ∘ fun y => y + (0, Pi.single 2 1)) :=
    ha.comp isOpen_univ isOpen_univ (contDiff_id.add contDiff_const).contDiffOn (mapsTo_univ _ _)
      fun y _ => by
        have h3 := formPullback_comp (he := (torusPiece n hv).isLocalFrameOn) (A := A)
          (p := E.logEnd n hv) (φ := fun y => y + (0, Pi.single 2 1)) (y := y)
          ((h1.contMDiff _).mdifferentiableAt (by simp)) (differentiableAt_id.add_const _)
        rwa [h2] at h3
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, ∀ y, a (y + (0, Pi.single 2 1)) = (σ : ℤ) • a y := by
    rcases ha.eq_or_eq_neg (isConnectionOn hA h1.contMDiff) h3 isUnitPair_pairTwist has
      fun k y => by
        show a (y + (0, halfShift _) + (0, Pi.single 2 1)) * _ = _
        rw [add_right_comm]
        exact has k _ with h4 | h4
    · exact ⟨1, fun x => by simpa using congrFun h4 x⟩
    · exact ⟨-1, fun x => by simpa using congrFun h4 x⟩
  refine ⟨σ, a, ha, fun r => ⟨(contDiffOn_univ.1 ha.contDiffOn).comp
    (contDiff_const.prodMk contDiff_id), fun x => ha.norm_eq_one _ (mem_univ _), fun g x =>
      h1.mul_eq_of_apply_add ht has ((E.torusEnd n hv).smul_toFun g _ x (Real.exp_pos r)).symm
        ⟨fun j => if g j = 1 then 0 else 1, ?_⟩, fun x => ?_⟩⟩
  · by_cases h1 : g 0 = 1 <;> by_cases h2 : g 1 = 1 <;>
      refine Prod.ext (by simp [h1, h2, Fin.sum_univ_two]) (funext fun i => ?_) <;> fin_cases i <;>
      simp [halfShift, h1, h2, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
  · simpa using hσ (r, x)

/-- **Parallel frames on the ends** are unique up to sign. -/
theorem IsEndFrame.eq_or_eq_neg {σ : ℤˣ} {a : ℝ × (Fin 3 → ℝ) → ℍ[ℝ]} (h : E.IsEndFrame A σ a)
    (hA : IsConnection (𝓡 4) pairTwist A) (hw : IsTwisted pairTwist w)
    (hw' : ∀ p, IsFrameAlong (.id ℝ (EuclideanSpace ℝ (Fin 2))) (formPullback
      (torusPiece n hv).isLocalFrameOn (fun s => productPoint n hv (p, s)) A) univ
        fun s => w (productPoint n hv (p, s))) (y : ℝ × (Fin 3 → ℝ)) :
    w (E.logEnd n hv y) = a y ∨ w (E.logEnd n hv y) = -a y := by
  let φ (s : EuclideanSpace ℝ (Fin 2)) : ℝ × (Fin 3 → ℝ) := (y.1, ![s 0 / 2, s 1 / 2, y.2 2])
  set p := E.toFun (endPlane (Real.exp y.1, y.2)) with hp
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.prodMk (contDiff_pi.2 fun i => by
    fin_cases i
    exacts [((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const 2),
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const 2), contDiff_const])
  have h1 : E.logEnd n hv ∘ φ = fun s => productPoint n hv (p, s) := funext fun s => by
    have h1 : endTorus (Real.exp y.1, (φ s).2) = s := PiLp.ext fun i => by
      fin_cases i <;> simp [endTorus_apply, φ] <;> ring
    exact congrArg (fun s => productPoint n hv (p, s)) h1
  have h2 : ContMDiff (𝓡 2) (𝓡 4) ∞ fun s => productPoint n hv (p, s) :=
    (isLocalDiffeomorph_productPoint n hv).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have h3 : φ (endTorus (Real.exp y.1, y.2)) = y := Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [endTorus_apply, φ])
  have h4 : IsFrameAlong (.id ℝ _) (formPullback (torusPiece n hv).isLocalFrameOn
      (fun s => productPoint n hv (p, s)) A) univ (a ∘ φ) :=
    h.isFrameAlong.comp isOpen_univ isOpen_univ hφ.contDiffOn (mapsTo_univ _ _) fun s _ => by
      rw [← h1]
      exact formPullback_comp (((E.isOddMap_logEnd n hv).contMDiff _).mdifferentiableAt (by simp))
        (hφ.differentiable (by simp) s)
  have h5 (k : Fin 2) (s : EuclideanSpace ℝ (Fin 2)) :
      φ (s + EuclideanSpace.single k 1) =
        (y.1, fun i => (φ s).2 i + halfShift (Pi.mulSingle k (-1)) i) :=
    Prod.ext rfl (funext fun i => by
      fin_cases k <;> fin_cases i <;> simp [φ, halfShift] <;> ring)
  have h6 := h4.eq_or_eq_neg (s := fun k => EuclideanSpace.single k 1) (isConnectionOn hA h2)
    (hw' p) isUnitPair_pairTwist (fun k s => ?_) fun k s => ?_
  · have h7 : productPoint n hv (p, endTorus (Real.exp y.1, y.2)) = E.logEnd n hv y := rfl
    rw [← h7]
    exact h6.imp (fun h6 => (congrFun h6 (endTorus (Real.exp y.1, y.2))).trans (congrArg a h3))
      fun h6 => (congrFun h6 (endTorus (Real.exp y.1, y.2))).trans (congrArg (fun y => -a y) h3)
  · rw [Function.comp_apply, h5]
    exact (h.isSignedTurn y.1).add_halfShift _ _
  · have h7 := smul_productPoint n hv (Pi.mulSingle k (-1)) p (s := s)
      (s' := s + EuclideanSpace.single k 1) fun i => by by_cases h : i = k <;> simp [h]
    rw [← h7, hw, inv_mul_cancel_right₀ ((torusPiece n hv).isTwist.ne_zero _)]

end SurfaceEnd

end FurtherProofs.PropertyP
