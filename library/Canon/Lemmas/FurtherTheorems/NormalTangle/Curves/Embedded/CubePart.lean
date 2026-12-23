/-
The part in the cube of a framed tangle.
-/
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Embedded.Basic
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Heights
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts

/-!
# The part in the cube of a framed tangle

## Main results

* `FurtherTheorems.FramedCurves.exists_isCubeTangle`: the part in the cube of a `FramedCurves` is a
  framed tangle of the closed cube.
-/

open Set Function Filter Topology HigherBord
open scoped ContDiff Manifold RealInnerProductSpace

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {a b : List Bool}

/-- At the bottom and at the top the curves are vertical. -/
private theorem up_mem_tangentSpace (N : FramedCurves k a b)
    {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : x ∈ N.carrier) (h : x height = 0 ∨ x height = 1) :
    up k ∈ tangentSpace N.carrier x := by
  obtain ⟨T, hT, hu, hd⟩ : ∃ T : Set ℝ, x height ∈ T ∧ N.framing.IsUpright T ∧
      UniqueDiffWithinAt ℝ T (x height) := by
    rcases h with h | h
    · exact ⟨Iic 0, h.le, N.isUpright_bottom, uniqueDiffOn_Iic 0 _ h.le⟩
    · exact ⟨Ici 1, h.ge, N.isUpright_top, uniqueDiffOn_Ici 1 _ h.ge⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun s => x + (s - x height) • up k
  have hγ0 : γ (x height) = x := by simp [γ]
  have hγ : HasDerivAt γ (up k) (x height) := by
    simpa [γ] using
      (((hasDerivAt_id (x height)).sub_const (x height)).smul_const (up k)).const_add x
  have hγT : ∀ s ∈ T, γ s ∈ N.carrier := fun s hs => by
    obtain ⟨h', -⟩ := hu ⟨x, hx⟩ hT s hs
    convert h' using 1
    refine PiLp.ext fun i => ?_
    rcases eq_or_ne i height with rfl | hi
    · simp [γ, up, mapCoord_self]
    · simp [γ, up, mapCoord_of_ne hi, hi]
  refine mem_tangentSpace_iff.2 fun c F hF => ?_
  have h1 : HasDerivAt (fun s => F (γ s)) (fderiv ℝ F x (up k)) (x height) := by
    have := (hF.1.differentiable (by simp) (γ (x height))).hasFDerivAt.comp_hasDerivAt _ hγ
    rwa [hγ0] at this
  obtain ⟨-, -, U, hU, hxU, hMU⟩ := hF
  have h2 : ∀ᶠ s in 𝓝 (x height), γ s ∈ U :=
    hγ.continuousAt.eventually (hU.mem_nhds (by rwa [hγ0]))
  have h3 : ∀ s, γ s ∈ N.carrier → γ s ∈ U → F (γ s) = 0 := fun s hs hs' =>
    (hMU.le ⟨hs, hs'⟩).1
  exact hd.eq_deriv _ h1.hasDerivWithinAt
    ((hasDerivWithinAt_const (x height) T (0 : Fin c → ℝ)).congr_of_eventuallyEq
      ((h2.filter_mono nhdsWithin_le_nhds).mp (eventually_nhdsWithin_of_forall fun s hs hs' =>
        h3 s (hγT s hs) hs'))
      (h3 _ (hγ0.symm ▸ hx) (hγ0.symm ▸ hxU)))

/-- **The part in the cube of a framed tangle** is a compact curve, embedded in the closed cube with
its boundary in the bottom and the top, with a trivialisation of its normal bundle. -/
theorem exists_isCubeTangle (N : FramedCurves k a b) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 1) W)
      (f : W → EuclideanSpace ℝ (Fin (k + 2)))
      (e : W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))),
      IsManifold (𝓡∂ 1) ∞ W ∧ CompactSpace W ∧ IsCubeTangle f e ∧
        range f = N.carrier ∩ {x | x height ∈ Icc 0 1} ∧
          ∀ w (hw : f w ∈ N.carrier), N.framing.frame ⟨f w, hw⟩ = e w := by
  let ι : N.carrier → EuclideanSpace ℝ (Fin (k + 2)) := Subtype.val
  have hι : range ι = N.carrier := Subtype.range_coe
  obtain ⟨_, _, hs, hd, ht, -⟩ := exists_chartedSpace_of_isSubmanifold (X := N.carrier) (d := 1)
    (ι := ι) .subtypeVal (by
      rw [hι]
      intro x hx
      obtain ⟨F, hF⟩ := N.framing.isSubmanifold x hx
      exact ⟨k + 1, F, by simp, hF⟩)
  let g : EuclideanSpace ℝ (Fin (k + 2)) → ℝ := fun y => y height * (1 - y height)
  have hg : ContDiff ℝ ∞ g := by fun_prop
  have hg' : ∀ y, fderiv ℝ g y (up k) = 1 - 2 * y height := fun y => by
    let p : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ := EuclideanSpace.proj height
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + 2)) => y height) p y :=
      p.hasFDerivAt
    rw [show fderiv ℝ g y = _ from (h1.mul (h1.const_sub 1)).fderiv]
    simp [up, p]
    ring
  have hg0 : ∀ y : EuclideanSpace ℝ (Fin (k + 2)), g y = 0 ↔ y height = 0 ∨ y height = 1 :=
    fun y => by rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  let K : Set N.carrier := {y | y.1 height ∈ Icc 0 1}
  obtain ⟨cs, hm, hK, hKd, hKb, -⟩ := Manifold.exists_manifold_superlevel (M := N.carrier)
    (H := fun y => g y) (K := K) (hg.contMDiff.comp hs) (fun y => by
      refine ⟨fun h => mul_nonneg h.1 (sub_nonneg.2 h.2), fun h0 => ?_⟩
      by_contra hy
      rcases not_and_or.1 hy with hy | hy
      · exact h0.not_gt (mul_neg_of_neg_of_pos (by linarith) (by linarith))
      · exact h0.not_gt (mul_neg_of_pos_of_neg (by linarith) (by linarith))) fun y hy => by
      have hy' := (hg0 _).1 hy
      obtain ⟨w, hw⟩ := (ht y (up k)).1 (by
        rw [hι]
        exact N.up_mem_tangentSpace y.2 hy')
      have hdw : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun y : N.carrier => g y) y w =
          (1 - 2 * y.1 height : ℝ) := by
        have h1 := mfderiv_comp y (g := g) (f := ι) (hg.contMDiff.mdifferentiableAt (by simp))
          (hs.mdifferentiableAt (by simp))
        refine (DFunLike.congr_fun h1 w).trans ?_
        refine (congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) 𝓘(ℝ, ℝ) g y) hw).trans ?_
        rw [mfderiv_eq_fderiv]
        exact hg' y
      have hne : 1 - 2 * y.1 height ≠ 0 := by
        rcases hy' with h | h <;> rw [h] <;> norm_num
      exact fun s : ℝ => ⟨(s / (1 - 2 * y.1 height)) • w, (map_smul _ _ _).trans
        ((congrArg _ hdw).trans (div_mul_cancel₀ (G₀ := ℝ) s hne))⟩
  let f : K → EuclideanSpace ℝ (Fin (k + 2)) := fun y => y.1.1
  have hf : ∀ y, mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f y =
      (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) ι y.1).comp
        (mfderiv (𝓡∂ 1) (𝓡 1) (Subtype.val : K → N.carrier) y) := fun y =>
    mfderiv_comp y (hs.mdifferentiableAt (by simp)) (hK.mdifferentiableAt (by simp))
  have hr : range f = N.carrier ∩ {x | x height ∈ Icc 0 1} := by
    refine Set.ext fun x => ⟨?_, fun ⟨hx, hx'⟩ => ⟨⟨⟨x, hx⟩, hx'⟩, rfl⟩⟩
    rintro ⟨y, rfl⟩
    exact ⟨y.1.2, y.2⟩
  have hI : ∀ y i, f y i ∈ Icc (0 : ℝ) 1 := fun y i => by
    refine Fin.lastCases y.2 (fun i => ?_) i
    exact Ioo_subset_Icc_self (N.mem_Ioo _ y.1.2 i)
  refine ⟨K, inferInstance, cs, f, fun y => N.framing.frame y.1, hm, ⟨?_⟩, ⟨hs.comp hK,
    Subtype.val_injective.comp Subtype.val_injective, fun y => ?_, hI, fun y hy => ?_,
    N.framing.continuous_frame.comp continuous_subtype_val,
    fun y => N.framing.linearIndependent_frame _, fun y v j => ?_⟩, hr, fun _ _ => rfl⟩
  · have hfe : IsInducing f := IsInducing.subtypeVal.comp IsInducing.subtypeVal
    rw [hfe.isCompact_iff, image_univ]
    refine ((isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
      (PiLp.continuous_toLp 2 fun _ : Fin (k + 2) => ℝ)).of_isClosed_subset (t := range f) ?_ ?_
    · rw [hr]
      exact N.isClosed_carrier.inter (isClosed_Icc.preimage (by fun_prop))
    · rintro _ ⟨y, rfl⟩
      exact ⟨(f y).ofLp, fun i _ => hI y i, rfl⟩
  · rw [hf]
    exact (hd _).comp (hKd y).1
  · exact (hg0 _).1 (hKb.le hy)
  · have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f y v ∈
        tangentSpace N.carrier y.1.1 := by
      have h0 : tangentSpace (range ι) (ι y.1) = tangentSpace N.carrier y.1.1 := by rw [hι]
      exact h0.le ((ht y.1 _).2 ⟨_, (DFunLike.congr_fun (hf y) v).symm⟩)
    exact Submodule.inner_left_of_mem_orthogonal h1
      ((N.framing.span_frame y.1).le (Submodule.subset_span (mem_range_self j)))

end FurtherTheorems.FramedCurves
