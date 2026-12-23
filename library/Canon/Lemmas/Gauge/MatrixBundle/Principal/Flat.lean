/-
The curvature of a connection by local forms.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.GaugeFormula
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Forms
import Canon.Lemmas.Gauge.CompactSimpleGroup
import Canon.Lemmas.Gauge.MatrixBundle.Principal.Connection
import Canon.Lemmas.Gauge.MaurerCartanFlat
import Canon.Lemmas.Manifold.DifferentialForm.Local

/-!
# Curvature of a bundle by transition functions

Let the connection `A` by local forms come from the connection `Θ` on the principal bundle.  The
local curvature of `A` is the curvature of `Θ`, pulled back by the sections, and `A` is flat exactly
when `Θ` is.

## Main results

* `Gauge.MatrixBundle.Connection.Reads.curvature_apply`: the curvature.
* `Gauge.MatrixBundle.Connection.Reads.isFlat_iff`: flatness.
-/

open Bundle MulOpposite Set Filter Function LieGroup
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace Gauge.MatrixBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type} [TopologicalSpace K] [ChartedSpace F K] [Group K] [LieGroup 𝓘(ℝ, F) ∞ K]
  [CompactSpace K] [T2Space K]
  {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {ι : K →* 𝔸} {P : MatrixBundle.{w} I M (MonoidHom.mrange ι)}
  {B : PrincipalBundle.{0} K M} [ChartedSpace H' B.E] [IsManifold I' ∞ B.E] {s : P.ι → M → B.E}
  {hB : B.IsSmooth I 𝓘(ℝ, F) I'} {Θ : ∀ p : B.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}
  {A : P.Connection} {i : P.ι} {x : M}

/-- **The local curvature** is the curvature of the connection on the principal bundle, pulled back
by the section and read in the representation. -/
theorem Connection.Reads.curvature_apply (hι : Continuous ι) (hs : P.Presents I' ι B s)
    (hΘ : B.IsConnection 𝓘(ℝ, F) I' hB Θ) (hA : A.Reads I' s Θ) (hx : x ∈ P.baseSet i)
    (v w : TangentSpace I x) :
    A.curvature i x ![v, w] = repDeriv (E := F) ι (curvatureForm 𝓘(ℝ, F) I' Θ (s i x)
      (mfderiv I I' (s i) x v) (mfderiv I I' (s i) x w)) := by
  have ho := (P.isOpen_baseSet i).mem_nhds hx
  let a (y : M) : TangentSpace I y →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K :=
    Θ (s i y) ∘L mfderiv I I' (s i) y
  let L : F →L[ℝ] 𝔸 := repDeriv (E := F) ι
  have h1 : curvatureForm 𝓘(ℝ, F) I a x v w = curvatureForm 𝓘(ℝ, F) I' Θ (s i x)
      (mfderiv I I' (s i) x v) (mfderiv I I' (s i) x w) := by
    refine curvatureForm_comp_mfderiv_of_eventually ?_
      (differentiableWithinAt_formInChart hΘ.contMDiff (s i x)) v w
    filter_upwards [ho] with y hy
    exact (hs.contMDiffOn i).contMDiffAt ((P.isOpen_baseSet i).mem_nhds hy)
  let η : (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] F := oneForm (I := 𝓘(ℝ, F)) (J := I) a
  have h2 : @id F (curvatureForm 𝓘(ℝ, F) I a x v w) = Manifold.extDeriv I η x ![v, w] +
      lieBracketCLM 𝓘(ℝ, F) K (a x v) (a x w) :=
    ChernSimons.Universal.curvatureForm_eq_extDeriv a x v w
  have h3 : ∀ᶠ y in 𝓝 x, A.form i y = L.compContinuousAlternatingMap (η y) := by
    filter_upwards [ho] with y hy
    ext u
    have e : u = ![u 0] := funext fun k => by fin_cases k; rfl
    rw [e, hA i y hy]
    rfl
  have h4 : DifferentiableWithinAt ℝ (Manifold.formInChartB I x η) (range I)
      (extChartAt I x x) := by
    have h5 := (hs.contMDiffOn i).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
      (P.isOpen_baseSet i).uniqueMDiffOn
    have h6 := (Manifold.contMDiffOn_tangentBundle_iff (P.isOpen_baseSet i) η).1
      ((hΘ.contMDiff.comp_contMDiffOn h5).congr fun v hv => ?_) x
    · have hm : extChartAt I x x ∈ (extChartAt I x).target ∩
          (extChartAt I x).symm ⁻¹' P.baseSet i := ⟨mem_extChartAt_target x, by simpa using hx⟩
      refine ((h6 _ hm).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin ?_
      refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
      exact nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
        ((P.isOpen_baseSet i).mem_nhds (by simpa using hx)))
    · exact (congrArg (fun L : E →L[ℝ] E' => Θ (s i v.1) (L v.2))
        (mfderivWithin_of_isOpen (P.isOpen_baseSet i) hv)).symm
  have h5 := Manifold.extDeriv_comp_apply L h4
  have h6 : Manifold.extDeriv I (A.form i) x ![v, w] = L (Manifold.extDeriv I η x ![v, w]) := by
    rw [Manifold.extDeriv_congr_of_eventuallyEq h3, h5]
    rfl
  have h7 : Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸) (A.form i) (A.form i) x ![v, w] =
      L (lieBracketCLM 𝓘(ℝ, F) K (a x v) (a x w)) := by
    have h8 : L (lieBracketCLM 𝓘(ℝ, F) K (a x v) (a x w)) = L (a x v) * L (a x w) -
        L (a x w) * L (a x v) :=
      (congrArg L (lieBracketCLM_apply (a x v) (a x w))).trans (repDeriv_lie hι (a x v) (a x w))
    rw [Manifold.wedgeOne_apply_one, h8, hA i x hx, hA i x hx]
    rfl
  rw [← h1]
  refine (congrArg₂ (· + ·) h6 h7).trans ((map_add L _ _).symm.trans (congrArg L h2.symm))

/-- **Flatness:** a connection by local forms is flat exactly when the connection on the principal
bundle is. -/
theorem Connection.Reads.isFlat_iff (hι : Continuous ι) (hinj : Injective ι)
    (hs : P.Presents I' ι B s) (hΘ : B.IsConnection 𝓘(ℝ, F) I' hB Θ) (hA : A.Reads I' s Θ) :
    A.IsFlat ↔ Θ ∈ B.flatConnections 𝓘(ℝ, F) I' hB := by
  have hri : Injective (repDeriv (E := F) ι) := repDeriv_injective hι hinj
  refine ⟨fun h => ⟨hΘ, fun p v w => ?_⟩, fun h i x hx => ?_⟩
  · obtain ⟨i, hi⟩ := P.exists_mem (B.proj p)
    have hpo := ((P.isOpen_baseSet i).preimage B.continuous_proj).mem_nhds hi
    obtain ⟨τ, hτ, hτs⟩ := PrincipalBundle.exists_contMDiffOn_coord hB (P.isOpen_baseSet i)
      (hs.contMDiffOn i) (hs.proj_eq i)
    have hπ : MDifferentiableAt I' I B.proj p := hB.contMDiff_proj.mdifferentiableAt (by simp)
    have hsi : MDifferentiableAt I I' (s i) (B.proj p) :=
      ((hs.contMDiffOn i).contMDiffAt ((P.isOpen_baseSet i).mem_nhds hi)).mdifferentiableAt
        (by simp)
    have h1 := hΘ.curvatureForm_mfderiv_smul (hsi.comp p hπ)
      ((hτ.contMDiffAt hpo).mdifferentiableAt (by simp)) v w
    have h2 : (fun q => op (τ q) • (s i ∘ B.proj) q) =ᶠ[𝓝 p] id := by
      filter_upwards [hpo] with q hq
      exact (hτs q hq _).2 rfl
    have h3 (v : TangentSpace I' p) :
        mfderiv I' I' (fun q => op (τ q) • (s i ∘ B.proj) q) p v = (v : E') := by
      rw [h2.mfderiv_eq, mfderiv_id]
      rfl
    have h4 : curvatureForm 𝓘(ℝ, F) I' Θ ((s i ∘ B.proj) p) (mfderiv I' I' (s i ∘ B.proj) p v)
        (mfderiv I' I' (s i ∘ B.proj) p w) = 0 := by
      refine hri ((congrArg (repDeriv (E := F) ι) ?_).trans ((hA.curvature_apply hι hs hΘ hi
        (mfderiv I' I B.proj p v) (mfderiv I' I B.proj p w)).symm.trans ?_))
      · exact congrArg₂ (fun a b : E' => curvatureForm 𝓘(ℝ, F) I' Θ (s i (B.proj p)) a b)
          (mfderiv_comp_apply p hsi hπ v) (mfderiv_comp_apply p hsi hπ w)
      · rw [h i _ hi]
        exact (map_zero (repDeriv (E := F) ι)).symm
    have h5 (q : B.E) (hq : p = q) (a b : E') :
        curvatureForm 𝓘(ℝ, F) I' Θ p a b = curvatureForm 𝓘(ℝ, F) I' Θ q a b := by
      subst hq
      rfl
    refine (h5 _ h2.self_of_nhds.symm v w).trans ((congrArg₂ (fun a b : E' =>
      curvatureForm 𝓘(ℝ, F) I' Θ (op (τ p) • (s i ∘ B.proj) p) a b) (h3 v).symm
        (h3 w).symm).trans (h1.trans ?_))
    rw [h4, map_zero]
  · ext u
    have e : u = ![u 0, u 1] := funext fun k => by fin_cases k <;> rfl
    rw [e, hA.curvature_apply hι hs hΘ hx, h.2]
    exact map_zero (repDeriv (E := F) ι)

end Gauge.MatrixBundle
