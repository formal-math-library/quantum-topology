/-
The variations of families of flat connections are tangent to the flat connections.
-/
import Canon.Lemmas.ChernSimons.Variations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Variations of families of flat connections

The derivative of the curvature along a smooth family of connections is the covariant exterior
derivative of the variation, since the derivatives in the parameter and along the total space
commute; so the variation of a family of flat connections lies in the formal tangent space.

## Main results

* `FurtherTheory.ChernSimons.mem_flatTangentSpace_of_hasVariation`
* `FurtherTheory.ChernSimons.sub_mem_flatTangentSpace`: closed variations form a group.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.ChernSimons

open _root_.ChernSimons

/-- The derivative in a real parameter commutes with a derivative within a set accumulated by its
interior. -/
theorem hasDerivAt_fderivWithin_comm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ × X → F} {T : Set X} {y : X}
    (hT : UniqueDiffOn ℝ T) (hy : y ∈ T) (hcl : y ∈ closure (interior T))
    (hg : ContDiffOn ℝ ∞ g (univ ×ˢ T)) {g' : X → F}
    (hg' : ∀ z ∈ T, HasDerivAt (fun t => g (t, z)) (g' z) 0) (w : X) :
    HasDerivAt (fun t => fderivWithin ℝ (fun z => g (t, z)) T y w) (fderivWithin ℝ g' T y w) 0 := by
  set S : Set (ℝ × X) := univ ×ˢ T with hSdef
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hT
  set D := fderivWithin ℝ g S with hD
  have hd : ∀ z ∈ S, HasFDerivWithinAt g (D z) S z := fun z hz =>
    ((hg z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hD1 : ContDiffOn ℝ ∞ D S := hg.fderivWithin hS (by simp)
  set D2 := fderivWithin ℝ D S with hD2def
  have hd2 : ∀ z ∈ S, HasFDerivWithinAt D (D2 z) S z := fun z hz =>
    ((hD1 z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hline : ∀ t : ℝ, MapsTo (fun z : X => (t, z)) T S := fun t z hz => ⟨mem_univ _, hz⟩
  have htime : ∀ z ∈ T, MapsTo (fun t : ℝ => (t, z)) univ S := fun z hz t _ => ⟨mem_univ _, hz⟩
  have hin : ∀ z : X, HasDerivAt (fun t : ℝ => (t, z)) ((1 : ℝ), (0 : X)) 0 := fun z =>
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
  have hT' : ∀ z ∈ T, g' z = D (0, z) ((1 : ℝ), (0 : X)) := fun z hz => by
    have h := (hd (0, z) ⟨mem_univ _, hz⟩).comp_hasDerivWithinAt (x := (0 : ℝ))
      ((hin z).hasDerivWithinAt (s := univ)) (htime z hz)
    exact (hg' z hz).unique (hasDerivWithinAt_univ.1 h)
  have hX : ∀ t : ℝ, fderivWithin ℝ (fun z => g (t, z)) T y =
      (D (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ X) := fun t =>
    ((hd (t, y) (hline t hy)).comp y ((hasFDerivAt_prodMk_right t y).hasFDerivWithinAt)
      (hline t)).fderivWithin (hT y hy)
  have hR : fderivWithin ℝ g' T y w = D2 (0, y) ((0 : ℝ), w) ((1 : ℝ), (0 : X)) := by
    have h := ((hd2 (0, y) (hline 0 hy)).comp y
      ((hasFDerivAt_prodMk_right (0 : ℝ) y).hasFDerivWithinAt (s := T)) (hline 0)).clm_apply
        (hasFDerivWithinAt_const ((1 : ℝ), (0 : X)) y T)
    rw [(h.congr hT' (hT' y hy)).fderivWithin (hT y hy)]
    simp
  have hL : HasDerivAt (fun t => fderivWithin ℝ (fun z => g (t, z)) T y w)
      (D2 (0, y) ((1 : ℝ), (0 : X)) ((0 : ℝ), w)) 0 := by
    have h := ((hd2 (0, y) (hline 0 hy)).comp_hasDerivWithinAt (x := (0 : ℝ))
      ((hin y).hasDerivWithinAt (s := univ)) (htime y hy))
    have h' := (hasDerivWithinAt_univ.1 h).clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), w))
    simp only [map_zero, add_zero] at h'
    refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    show fderivWithin ℝ (fun z => g (t, z)) T y w = D (t, y) ((0 : ℝ), w)
    rw [hX t]
    simp
  have hsymm : IsSymmSndFDerivWithinAt ℝ g S (0, y) := by
    refine (hg (0, y) (hline 0 hy)).isSymmSndFDerivWithinAt (n := ∞) ?_ hS ?_ (hline 0 hy)
    · rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out
    · rw [hSdef, interior_prod_eq, interior_univ, closure_prod_eq, closure_univ]
      exact ⟨mem_univ _, hcl⟩
  rw [hR, ← hsymm ((1 : ℝ), (0 : X)) ((0 : ℝ), w)]
  exact hL

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

open LieGroup in
omit [IsTopologicalGroup G] in
/-- **The variation of a smooth family of flat connections** lies in the formal tangent space of
the flat connections. -/
theorem mem_flatTangentSpace_of_hasVariation {γ : V → P.Connection}
    (hγ : P.IsSmoothFamily γ)
    (hflat : ∀ v, (γ v).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) {v u : V}
    {a : P.Variation} (h : P.HasVariation γ v u a) :
    a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth (γ v).1 := by
  refine ⟨a.2, fun p x y => ?_⟩
  set e := extChartAt P.IQ p with he
  set Θ : ℝ → ∀ q : P.bundle.E, TangentSpace P.IQ q →L[ℝ] GroupLieAlgebra I G :=
    fun t => (γ (v + t • u)).1 with hΘ
  have hcurv : ∀ t : ℝ, @id E (curvatureForm I P.IQ (Θ t) p x y) = 0 :=
    fun t => (hflat (v + t • u)).2 p x y
  have hp : e p ∈ e.target := mem_extChartAt_target p
  have hu : UniqueDiffOn ℝ e.target := uniqueDiffOn_extChartAt_target p
  have hcl : e p ∈ closure (interior e.target) := by
    have h1 : e p ∈ closure (interior (range P.IQ)) :=
      P.IQ.range_subset_closure_interior (mem_range_self _)
    rw [he, extChartAt_target, interior_inter]
    have hU : IsOpen (P.IQ.symm ⁻¹' (chartAt P.HQ p).target) :=
      (chartAt P.HQ p).open_target.preimage P.IQ.continuous_symm
    rw [hU.interior_eq]
    exact hU.inter_closure ⟨by simp, h1⟩
  have heq : e.target =ᶠ[𝓝 (e p)] range P.IQ := extChartAt_target_eventuallyEq_of_mem hp
  have hloc : ∀ (f : P.EQ → E), fderivWithin ℝ f (range P.IQ) (e p) =
      fderivWithin ℝ f e.target (e p) := fun f => fderivWithin_congr_set heq.symm
  have htm : ContMDiffOn 𝓘(ℝ, P.EQ).tangent P.IQ.tangent ∞
      (tangentMapWithin 𝓘(ℝ, P.EQ) P.IQ e.symm e.target)
      (TotalSpace.proj ⁻¹' e.target) :=
    (contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      (uniqueMDiffOn_iff_uniqueDiffOn.2 hu)
  have hg : ∀ b : P.EQ, ContDiffOn ℝ ∞
      (fun z : ℝ × P.EQ => @id E (formInChart I P.IQ (Θ z.1) p z.2 ![b]))
      (univ ×ˢ e.target) := fun b => by
    have hmk : ContMDiff 𝓘(ℝ, ℝ × P.EQ) 𝓘(ℝ, P.EQ).tangent ∞
        (fun z : ℝ × P.EQ => (⟨z.2, b⟩ : TangentBundle 𝓘(ℝ, P.EQ) P.EQ)) :=
      Manifold.contMDiff_tangentBundle_mk (I := 𝓘(ℝ, P.EQ)) (M := P.EQ) (fun _ _ ↦ rfl)
        contDiff_snd.contMDiff contMDiff_const
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × P.EQ) (𝓘(ℝ, V).prod P.IQ.tangent) ∞
        (fun z : ℝ × P.EQ => (v + z.1 • u,
          tangentMapWithin 𝓘(ℝ, P.EQ) P.IQ e.symm e.target ⟨z.2, b⟩)) (univ ×ˢ e.target) :=
      ((contDiff_const.add (contDiff_fst.smul contDiff_const)).contMDiff.contMDiffOn).prodMk
        (htm.comp hmk.contMDiffOn fun z hz => hz.2)
    refine (contMDiffOn_iff_contDiffOn.1 (ContMDiff.comp_contMDiffOn hγ h1)).congr fun z hz => ?_
    have e1 : mfderivWithin 𝓘(ℝ, P.EQ) P.IQ e.symm e.target z.2 =
        mfderivWithin 𝓘(ℝ, P.EQ) P.IQ e.symm (range P.IQ) z.2 :=
      mfderivWithin_congr_set (extChartAt_target_eventuallyEq_of_mem hz.2)
    show @id E (formInChart I P.IQ (Θ z.1) p z.2 ![b]) = @id E (Θ z.1 (e.symm z.2)
      (mfderivWithin 𝓘(ℝ, P.EQ) P.IQ e.symm e.target z.2 b))
    rw [e1]
    rfl
  have hd : ∀ b c : P.EQ, HasDerivAt
      (fun t => fderivWithin ℝ (fun z => @id E (formInChart I P.IQ (Θ t) p z ![b])) (range P.IQ)
        (e p) c)
      (fderivWithin ℝ (fun z => @id E (formInChart I P.IQ a.1 p z ![b])) (range P.IQ) (e p) c)
      0 := fun b c => by
    simp only [hloc]
    exact hasDerivAt_fderivWithin_comm hu hp hcl (hg b)
      (fun z _ => h (e.symm z) (mfderivWithin 𝓘(ℝ, P.EQ) P.IQ e.symm (range P.IQ) z b)) c
  have hext : ∀ (η : ∀ q : P.bundle.E, TangentSpace P.IQ q →L[ℝ] GroupLieAlgebra I G),
      DifferentiableWithinAt ℝ (formInChart I P.IQ η p) (range P.IQ) (e p) → ∀ b c : P.EQ,
      @id E (extDerivWithin (formInChart I P.IQ η p) (range P.IQ) (e p) ![b, c]) =
        fderivWithin ℝ (fun z => @id E (formInChart I P.IQ η p z ![c])) (range P.IQ) (e p) b -
        fderivWithin ℝ (fun z => @id E (formInChart I P.IQ η p z ![b])) (range P.IQ) (e p) c := by
    intro η hη b c
    show extDerivWithin (formInChart I P.IQ η p) (range P.IQ) (e p) ![b, c] = _
    rw [extDerivWithin_apply hη (P.IQ.uniqueDiffOn _ (mem_range_self _)), Fin.sum_univ_two]
    have h0 : Fin.removeNth (0 : Fin 2) ![b, c] = ![c] := by
      funext j
      fin_cases j
      rfl
    have h1 : Fin.removeNth (1 : Fin 2) ![b, c] = ![b] := by
      funext j
      fin_cases j
      rfl
    rw [h0, h1]
    simp [sub_eq_add_neg]
  let L : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G :=
    LinearMap.mk₂ ℝ (fun X Y => ⁅X, Y⁆) add_lie smul_lie lie_add lie_smul
  let β : E →L[ℝ] E →L[ℝ] E := LinearMap.toContinuousBilinearMap
    (show E →ₗ[ℝ] E →ₗ[ℝ] E from L)
  have hb : HasDerivAt (fun t => β (@id E (Θ t p x)) (@id E (Θ t p y)))
      (β (@id E ((γ v).1 p x)) (@id E (a.1 p y)) + β (@id E (a.1 p x)) (@id E ((γ v).1 p y)))
      0 := by
    have h2 := β.hasFDerivWithinAt_of_bilinear (s := univ)
      ((h p x).hasFDerivAt.hasFDerivWithinAt) ((h p y).hasFDerivAt.hasFDerivWithinAt)
    have h3 := (hasFDerivWithinAt_univ.1 h2).hasDerivAt
    simpa [hΘ, ContinuousLinearMap.precompR, ContinuousLinearMap.precompL] using h3
  have hΩ : HasDerivAt (fun t => @id E (curvatureForm I P.IQ (Θ t) p x y))
      (@id E (PrincipalBundle.covariantExtDerivOneForm I P.IQ (γ v).1 a.1 p x y)) 0 := by
    have h1 : ∀ t : ℝ, @id E (curvatureForm I P.IQ (Θ t) p x y) =
        (fderivWithin ℝ (fun z => @id E (formInChart I P.IQ (Θ t) p z ![y])) (range P.IQ)
            (e p) x -
          fderivWithin ℝ (fun z => @id E (formInChart I P.IQ (Θ t) p z ![x])) (range P.IQ)
            (e p) y) + β (@id E (Θ t p x)) (@id E (Θ t p y)) := fun t => by
      rw [← hext (Θ t) (PrincipalBundle.differentiableWithinAt_formInChart_of_mem_connections
        (γ (v + t • u)).2 p) x y]
      rfl
    have hv : @id E (PrincipalBundle.covariantExtDerivOneForm I P.IQ (γ v).1 a.1 p x y) =
        (fderivWithin ℝ (fun z => @id E (formInChart I P.IQ a.1 p z ![y])) (range P.IQ) (e p) x -
          fderivWithin ℝ (fun z => @id E (formInChart I P.IQ a.1 p z ![x])) (range P.IQ) (e p) y) +
          (β (@id E ((γ v).1 p x)) (@id E (a.1 p y)) +
            β (@id E (a.1 p x)) (@id E ((γ v).1 p y))) := by
      rw [← hext a.1
        (PrincipalBundle.differentiableWithinAt_formInChart_of_mem_direction a.2 p) x y]
      show _ + (⁅(γ v).1 p x, a.1 p y⁆ - ⁅(γ v).1 p y, a.1 p x⁆ : GroupLieAlgebra I G) =
        _ + (⁅(γ v).1 p x, a.1 p y⁆ + ⁅a.1 p x, (γ v).1 p y⁆ : GroupLieAlgebra I G)
      rw [← lie_skew ((γ v).1 p y) (a.1 p x), sub_neg_eq_add]
      rfl
    rw [hv, funext h1]
    exact ((hd y x).sub (hd x y)).add hb
  have h0 : HasDerivAt (fun t => @id E (curvatureForm I P.IQ (Θ t) p x y)) (0 : E) 0 := by
    simp only [hcurv]
    exact hasDerivAt_const 0 0
  exact hΩ.unique h0

open LieGroup in
omit [IsTopologicalGroup G] in
/-- The difference of two closed variations is closed. -/
theorem sub_mem_flatTangentSpace
    {Θ : ∀ p : P.bundle.E, TangentSpace P.IQ p →L[ℝ] GroupLieAlgebra I G} {a b : P.Variation}
    (ha : a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth Θ)
    (hb : b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth Θ) :
    (a - b).1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth Θ := by
  refine ⟨(a - b).2, fun p v u => ?_⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hu : UniqueDiffWithinAt ℝ (range P.IQ) (extChartAt P.IQ p p) :=
    P.IQ.uniqueDiffOn _ (mem_range_self _)
  have h1 := PrincipalBundle.differentiableWithinAt_formInChart_of_mem_direction a.2 p
  have h2 := PrincipalBundle.differentiableWithinAt_formInChart_of_mem_direction b.2 p
  have h3 : @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I P.IQ (a.1 - b.1) p)
        (range P.IQ) (extChartAt P.IQ p p) ![v, u]) =
      @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I P.IQ a.1 p) (range P.IQ)
        (extChartAt P.IQ p p) ![v, u]) -
      @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I P.IQ b.1 p) (range P.IQ)
        (extChartAt P.IQ p p) ![v, u]) := by
    have hs : extDerivWithin (formInChart I P.IQ (a.1 - b.1) p) (range P.IQ)
        (extChartAt P.IQ p p) = extDerivWithin (formInChart I P.IQ a.1 p) (range P.IQ)
          (extChartAt P.IQ p p) - extDerivWithin (formInChart I P.IQ b.1 p) (range P.IQ)
          (extChartAt P.IQ p p) := by
      rw [formInChart_sub, sub_eq_add_neg, ← neg_one_smul ℝ, extDerivWithin_add hu h1
        (h2.const_smul (-1 : ℝ)), extDerivWithin_smul (-1 : ℝ) _ hu, neg_one_smul, sub_eq_add_neg]
    rw [hs]
    rfl
  have ea := ha.2 p v u
  have eb := hb.2 p v u
  unfold PrincipalBundle.covariantExtDerivOneForm at ea eb ⊢
  rw [show (a - b).1 = a.1 - b.1 from rfl, h3,
    show (a.1 - b.1) p v = a.1 p v - b.1 p v from rfl,
    show (a.1 - b.1) p u = a.1 p u - b.1 p u from rfl, lie_sub, lie_sub]
  linear_combination (norm := abel) ea - eb

end FurtherTheory.ChernSimons
