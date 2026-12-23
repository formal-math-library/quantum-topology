/-
Forms with values in an adjoint bundle, read in arbitrary smooth local sections.
-/
import Canon.Lemmas.Gauge.AdjointDeriv
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Extension
import Canon.Lemmas.Gauge.AxelrodSinger.ParallelSection
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth forms with values in an adjoint bundle

Smoothness along the parallel local sections of a flat connection is smoothness along all smooth
local sections: a section differs from a parallel one by a smooth function with values in the
group, and the adjoint action is smooth.  So the smooth forms with values in `ad P` do not depend
on the connection.

The twisted derivative, taken along the parallel sections, is in an arbitrary smooth section `s`
the covariant exterior derivative `d_A η = dη + [A ∧ η]` of the connection form `A = s^* Θ`.  So
over a trivialised bundle the acyclic connections are those for which the complex of the smooth
forms on `M` with values in the Lie algebra, with the derivative `d_A`, has no cohomology.

## Main definitions

* `Gauge.sectionDeriv Θ s β`: the covariant exterior derivative `dβ + [A ∧ β]` for `A = s^* Θ`.

## Main results

* `Gauge.isAdjointForm_iff_forall_section`.
* `Gauge.isTwistedDeriv_iff_forall_section`: the twisted derivative is `d_A` in every section.
* `Gauge.isAcyclic_iff_of_section`: acyclic connections on a trivialised bundle.
-/

open MulOpposite Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP) {k : ℕ}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- Near a common point two smooth sections differ by a smooth function with values in the
group. -/
private theorem exists_smooth_smul_eq (hP : P.IsSmooth (𝓡 3) I I') {U W : Set M} {s t : M → P.E}
    (hU : IsOpen U) (hW : IsOpen W) (hs : ContMDiffOn (𝓡 3) I' ∞ s U)
    (ht : ContMDiffOn (𝓡 3) I' ∞ t W) (hs' : ∀ y ∈ U, P.proj (s y) = y)
    (ht' : ∀ y ∈ W, P.proj (t y) = y) {x : M} (hxU : x ∈ U) (hxW : x ∈ W) :
    ∃ (N : Set M) (g : M → G), IsOpen N ∧ x ∈ N ∧ N ⊆ U ∩ W ∧ ContMDiffOn (𝓡 3) I ∞ g N ∧
      ∀ y ∈ N, s y = op (g y) • t y := by
  obtain ⟨e, hxe, he, hes, -⟩ := hP.exists_trivialization x
  have hsrc : ∀ y ∈ U ∩ W ∩ e.baseSet, s y ∈ e.source ∧ t y ∈ e.source := fun y hy =>
    ⟨e.mem_source.2 ((hs' y hy.1.1).symm ▸ hy.2), e.mem_source.2 ((ht' y hy.1.2).symm ▸ hy.2)⟩
  refine ⟨U ∩ W ∩ e.baseSet, fun y => (e (t y)).2⁻¹ * (e (s y)).2,
    (hU.inter hW).inter e.open_baseSet, ⟨⟨hxU, hxW⟩, hxe⟩, inter_subset_left, ?_, fun y hy => ?_⟩
  · exact (contMDiff_snd.comp_contMDiffOn (hes.comp (ht.mono fun y hy => hy.1.2)
      fun y hy => (hsrc y hy).2)).inv.mul
      (contMDiff_snd.comp_contMDiffOn (hes.comp (hs.mono fun y hy => hy.1.1)
        fun y hy => (hsrc y hy).1))
  · obtain ⟨b, hb⟩ := P.exists_smul_eq ((ht' y hy.1.2).trans (hs' y hy.1.1).symm)
    rw [← hb]
    congr 2
    show b = (e (t y)).2⁻¹ * (e (s y)).2
    rw [← hb, he _ (hsrc y hy).2 b, inv_mul_cancel_left]

omit [T2Space G] [CompactSpace G] in
/-- An equivariant family that is smooth in one smooth section through a point is smooth there in
every smooth section. -/
private theorem contDiffWithinAt_sectionForm (hP : P.IsSmooth (𝓡 3) I I')
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (hη : ∀ (a : G) (p : P.E) (v : Fin k → EuclideanSpace ℝ (Fin 3)),
      η (op a • p) v = LieGroup.adjoint I G a⁻¹ (η p v))
    {U W : Set M} {s t : M → P.E} (hU : IsOpen U) (hW : IsOpen W)
    (hs : ContMDiffOn (𝓡 3) I' ∞ s U) (ht : ContMDiffOn (𝓡 3) I' ∞ t W)
    (hs' : ∀ y ∈ U, P.proj (s y) = y) (ht' : ∀ y ∈ W, P.proj (t y) = y)
    (h : ∀ x₀ : M, ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 3) x₀ (sectionForm η t))
      ((extChartAt (𝓡 3) x₀).target ∩ (extChartAt (𝓡 3) x₀).symm ⁻¹' W))
    {x : M} (hxU : x ∈ U) (hxW : x ∈ W) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 3) x (sectionForm η s)) (range (𝓡 3))
      (extChartAt (𝓡 3) x x) := by
  obtain ⟨N, g, hN, hxN, hNU, hg, hst⟩ := exists_smooth_smul_eq hP hU hW hs ht hs' ht' hxU hxW
  set c := extChartAt (𝓡 3) x
  set O := c.target ∩ c.symm ⁻¹' N with hO
  have hOo : IsOpen O := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hN
  have hxO : c x ∈ O := ⟨mem_extChartAt_target x, by
    show c.symm (c x) ∈ N
    rwa [extChartAt_to_inv]⟩
  have hA : ContDiffOn ℝ ∞ (fun z => AxelrodSinger.adjointMap I (g (c.symm z))⁻¹) O :=
    contDiffOn_clm_apply.2 fun v => contMDiffOn_iff_contDiffOn.1
      ((LieGroup.contMDiff_adjoint_apply I).comp_contMDiffOn
        ((hg.comp ((contMDiffOn_extChartAt_symm x).mono inter_subset_left)
          fun y hy => hy.2).inv.prodMk contMDiffOn_const))
  have hT : ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 3) x (sectionForm η t)) O :=
    (h x).mono fun y hy => ⟨hy.1, (hNU hy.2).2⟩
  have hS : ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 3) x (sectionForm η s)) O := by
    refine (((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (EuclideanSpace ℝ (Fin 3))
      E E (Fin k)).contDiff.comp_contDiffOn hA).clm_apply hT).congr fun y hy => ?_
    ext v
    show η (s (c.symm y)) _ = _
    rw [hst _ hy.2]
    exact hη _ _ _
  exact (hS.contDiffAt (hOo.mem_nhds hxO)).contDiffWithinAt

/-- **Smoothness along parallel sections is smoothness along all smooth sections.**  A family of
alternating maps over the points of `P` is a smooth form with values in `ad P` exactly when it
changes by the adjoint action and its reading in every smooth local section of `P` is smooth; the
flat connection plays no part. -/
theorem isAdjointForm_iff_forall_section
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} :
    IsAdjointForm Θ η ↔
      (∀ (a : G) (p : P.E) (v : Fin k → EuclideanSpace ℝ (Fin 3)),
        η (op a • p) v = LieGroup.adjoint I G a⁻¹ (η p v)) ∧
      ∀ (U : Set M) (s : M → P.E), IsOpen U → ContMDiffOn (𝓡 3) I' ∞ s U →
        (∀ x ∈ U, P.proj (s x) = x) → ∀ x₀ : M,
          ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 3) x₀ (sectionForm η s))
            ((extChartAt (𝓡 3) x₀).target ∩ (extChartAt (𝓡 3) x₀).symm ⁻¹' U) := by
  refine ⟨fun h => ⟨h.1, fun U s hU hs hs' x₀ z hz => ?_⟩, fun h => ⟨h.1, fun U s hs =>
    h.2 U s hs.1 hs.2.1 fun x hx => (hs.2.2 x hx).1⟩⟩
  have hxU : (extChartAt (𝓡 3) x₀).symm z ∈ U := hz.2
  obtain ⟨W, t, -, hxW, ht, -⟩ := AxelrodSinger.exists_isParallelSection Θ
    (s ((extChartAt (𝓡 3) x₀).symm z)) hU ((hs' _ hxU).symm ▸ hxU)
  rw [hs' _ hxU] at hxW
  exact (Manifold.contDiffWithinAt_formInChart x₀ hz.1
    (contDiffWithinAt_sectionForm hP h.1 hU ht.1 hs ht.2.1 hs' (fun y hy => (ht.2.2 y hy).1)
      (h.2 W t ht) hxU hxW)).mono (inter_subset_left.trans (extChartAt_target_subset_range x₀))

omit [T2Space G] [CompactSpace G] in
/-- Near a point where `g` is the unit, `y ↦ Ad (g y)⁻¹` is differentiable, with the derivative
`e ↦ -⁅dg u, e⁆` along `u`. -/
theorem mfderiv_adjointMap_inv {N : Set M} {g : M → G} {x : M} (hN : IsOpen N)
    (hg : ContMDiffOn (𝓡 3) I ∞ g N) (hx : x ∈ N) (hg1 : g x = 1) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, E →L[ℝ] E) (fun y => AxelrodSinger.adjointMap I (g y)⁻¹) x ∧
      ∀ (u : EuclideanSpace ℝ (Fin 3)) (e : E),
        (show E →L[ℝ] E from mfderiv (𝓡 3) 𝓘(ℝ, E →L[ℝ] E)
          (fun y => AxelrodSinger.adjointMap I (g y)⁻¹) x u) e =
        @id E (-⁅@id (GroupLieAlgebra I G) (mfderiv (𝓡 3) I g x u : E),
          @id (GroupLieAlgebra I G) e⁆ : GroupLieAlgebra I G) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set c := extChartAt (𝓡 3) x
  have hO : IsOpen (c.target ∩ c.symm ⁻¹' N) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hN
  have hxO : c x ∈ c.target ∩ c.symm ⁻¹' N := ⟨mem_extChartAt_target x, by
    show c.symm (c x) ∈ N
    rwa [extChartAt_to_inv]⟩
  have hA : DifferentiableAt ℝ (fun z => AxelrodSinger.adjointMap I (g (c.symm z))⁻¹) (c x) :=
    ((contDiffOn_clm_apply.2 fun v => contMDiffOn_iff_contDiffOn.1
      ((LieGroup.contMDiff_adjoint_apply I).comp_contMDiffOn
        ((hg.comp ((contMDiffOn_extChartAt_symm x).mono inter_subset_left)
          fun y hy => hy.2).inv.prodMk contMDiffOn_const))).contDiffAt
            (hO.mem_nhds hxO)).differentiableAt (by simp)
  have hL : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E →L[ℝ] E)
      (fun y => AxelrodSinger.adjointMap I (g y)⁻¹) x :=
    (hA.mdifferentiableAt.comp x (mdifferentiableAt_extChartAt (mem_chart_source _ x))
      ).congr_of_eventuallyEq (eventually_of_mem (extChartAt_source_mem_nhds x) fun y hy => by
        show _ = AxelrodSinger.adjointMap I (g (c.symm (c y)))⁻¹
        rw [c.left_inv hy])
  refine ⟨hL, fun u e => ?_⟩
  have hAe : ContMDiff I 𝓘(ℝ, E) ∞ fun a : G => AxelrodSinger.adjointMap I a⁻¹ e :=
    (LieGroup.contMDiff_adjoint_apply I).comp ((contMDiff_id.inv).prodMk contMDiff_const)
  have h := mfderiv_comp_apply_of_eq (g := fun a : G => AxelrodSinger.adjointMap I a⁻¹ e)
    (f := g) x (hAe.mdifferentiableAt (by simp))
    ((hg.contMDiffAt (hN.mem_nhds hx)).mdifferentiableAt (by simp)) hg1 u
  have h' := mfderiv_comp_apply x
    (g := fun T : E →L[ℝ] E => ContinuousLinearMap.apply ℝ E e T)
    (ContinuousLinearMap.apply ℝ E e).mdifferentiableAt hL u
  rw [ContinuousLinearMap.mfderiv_eq] at h'
  exact h'.symm.trans (h.trans (LieGroup.mfderiv_adjoint_inv_apply I _ _))

/-- The **covariant exterior derivative** `dβ + [A ∧ β]` at the point `x`, on the vectors `v`, of a
form `β` on the base with values in the Lie algebra, `A = s^* Θ` being the connection form in the
section `s`. -/
def sectionDeriv (s : M → P.E) (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] E) (x : M)
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin 3)) : E :=
  Manifold.extDeriv (𝓡 3) β x v +
    ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • @id E
      (⁅Θ.1 (s x) (mfderiv (𝓡 3) I' s x (v i)),
        @id (GroupLieAlgebra I G) (β x (i.removeNth v))⁆ : GroupLieAlgebra I G)

omit [T2Space G] [CompactSpace G] in
/-- The exterior derivative of the reading of a form in a parallel section through `s x` is the
covariant derivative of its reading in the section `s`. -/
theorem extDeriv_sectionForm_parallel {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (hη : IsAdjointForm Θ η) {U W : Set M} {s t : M → P.E} (hU : IsOpen U)
    (hs : ContMDiffOn (𝓡 3) I' ∞ s U) (hs' : ∀ y ∈ U, P.proj (s y) = y)
    (ht : IsParallelSection Θ W t) {x : M} (hxU : x ∈ U) (hxW : x ∈ W) (hst : t x = s x)
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin 3)) :
    Manifold.extDeriv (𝓡 3) (sectionForm η t) x v = sectionDeriv Θ s (sectionForm η s) x v := by
  obtain ⟨N, g, hN, hxN, hNU, hg, hgs⟩ := exists_smooth_smul_eq hP hU ht.1 hs ht.2.1 hs'
    (fun y hy => (ht.2.2 y hy).1) hxU hxW
  have hg1 : g x = 1 := P.eq_one_of_smul_eq (p := t x) ((hgs x hxN).symm.trans hst.symm)
  obtain ⟨hL, hLe⟩ := mfderiv_adjointMap_inv hN hg hxN hg1
  have hev : ∀ᶠ y in 𝓝 x, sectionForm η s y =
      (AxelrodSinger.adjointMap I (g y)⁻¹).compContinuousAlternatingMap (sectionForm η t y) :=
    eventually_of_mem (hN.mem_nhds hxN) fun y hy => ContinuousAlternatingMap.ext fun w => by
      show η (s y) w = _
      rw [hgs y hy]
      exact hη.1 _ _ _
  have hd := Manifold.extDeriv_clm_comp_apply hL
    ((AxelrodSinger.isSmoothFormOn_sectionForm hη ht x hxW).differentiableWithinAt (by simp)) v
  rw [← Manifold.extDeriv_congr_of_eventuallyEq hev] at hd
  have hΘ : ∀ u : EuclideanSpace ℝ (Fin 3), @id E (Θ.1 (s x) (mfderiv (𝓡 3) I' s x u)) =
      (mfderiv (𝓡 3) I g x u : E) := fun u => by
    have h := Θ.2.1.apply_mfderiv_smul (r := t) (h := g) (y := x)
      ((ht.2.1.contMDiffAt (ht.1.mem_nhds hxW)).mdifferentiableAt (by simp))
      ((hg.contMDiffAt (hN.mem_nhds hxN)).mdifferentiableAt (by simp)) u
    have hse : (fun z => op (g z) • t z) =ᶠ[𝓝 x] s :=
      eventually_of_mem (hN.mem_nhds hxN) fun y hy => (hgs y hy).symm
    have h1 : @id E (Θ.1 (op (g x) • t x) (mfderiv (𝓡 3) I' (fun z => op (g z) • t z) x u)) =
        @id E (Θ.1 (s x) (mfderiv (𝓡 3) I' s x u)) := by
      refine (LieGroup.form_apply_foot_congr _ (hgs x hxN).symm _).trans ?_
      exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] E' => @id E (Θ.1 (s x) (T u)))
        hse.mfderiv_eq
    have h3 : ∀ a : G, a = 1 → ∀ w : E, @id E (mfderiv I I (fun z : G => a⁻¹ * z) a w) = w := by
      rintro _ rfl w
      rw [show (fun z : G => (1 : G)⁻¹ * z) = id from funext fun z => by simp, mfderiv_id]
      rfl
    refine h1.symm.trans (h.trans ((congrArg₂ (fun a b : E => a + b)
      ((congrArg (LieGroup.adjoint I G (g x)⁻¹) ((ht.2.2 x hxW).2 u)).trans (map_zero _))
      (h3 _ hg1 _)).trans (zero_add _)))
  show _ = Manifold.extDeriv (𝓡 3) (sectionForm η s) x v +
    ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • @id E
      (⁅Θ.1 (s x) (mfderiv (𝓡 3) I' s x (v i)),
        @id (GroupLieAlgebra I G) (η (s x) (i.removeNth v))⁆ : GroupLieAlgebra I G)
  refine Eq.trans ?_ (congrArg (fun e : E => e + _) hd.symm)
  have h4 : ∀ i : Fin (k + 1), (show E →L[ℝ] E from mfderiv (𝓡 3) 𝓘(ℝ, E →L[ℝ] E)
      (fun y => AxelrodSinger.adjointMap I (g y)⁻¹) x (v i)) (sectionForm η t x (i.removeNth v)) =
      -@id E (⁅Θ.1 (s x) (mfderiv (𝓡 3) I' s x (v i)),
        @id (GroupLieAlgebra I G) (η (s x) (i.removeNth v))⁆ : GroupLieAlgebra I G) := fun i => by
    refine (hLe (v i) _).trans (congrArg (fun a : E => -a) ?_)
    exact congrArg₂ (fun a b : GroupLieAlgebra I G => @id E (⁅a, b⁆ : GroupLieAlgebra I G))
      (hΘ (v i)).symm (congrArg (fun p => η p (i.removeNth v)) hst)
  have h5 : AxelrodSinger.adjointMap I (g x)⁻¹ (Manifold.extDeriv (𝓡 3) (sectionForm η t) x v) =
      Manifold.extDeriv (𝓡 3) (sectionForm η t) x v := by
    rw [hg1, inv_one, AxelrodSinger.adjointMap_one_apply]
  refine Eq.trans ?_ (congrArg (fun e : E => e + _) (congrArg₂ (fun a b : E => a + b)
    (Finset.sum_congr rfl fun (i : Fin (k + 1)) _ =>
      congrArg (fun e : E => (-1 : ℤ) ^ (i : ℕ) • e) (h4 i))
    h5).symm)
  simp only [smul_neg, Finset.sum_neg_distrib]
  abel

/-- **The twisted derivative is the covariant exterior derivative.**  The form `ζ` is the twisted
derivative of the smooth form `η` with values in `ad P` exactly when in every smooth local section
`s` of `P`, parallel or not, it is `d_A η = dη + [A ∧ η]`, where `A = s^* Θ` is the connection form
in the section. -/
theorem isTwistedDeriv_iff_forall_section
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hη : IsAdjointForm Θ η)
    {ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E} :
    IsTwistedDeriv Θ η ζ ↔
      ∀ (U : Set M) (s : M → P.E), IsOpen U → ContMDiffOn (𝓡 3) I' ∞ s U →
        (∀ x ∈ U, P.proj (s x) = x) → ∀ x ∈ U, ∀ v : Fin (k + 1) → EuclideanSpace ℝ (Fin 3),
          ζ (s x) v = sectionDeriv Θ s (sectionForm η s) x v := by
  refine ⟨fun h U s hU hs hs' x hx v => ?_, fun h U s hs x hx => ?_⟩
  · obtain ⟨W, t, -, hxW, ht, htx⟩ := AxelrodSinger.exists_isParallelSection Θ (s x) hU
      ((hs' x hx).symm ▸ hx)
    rw [hs' x hx] at hxW htx
    refine Eq.trans ?_ (extDeriv_sectionForm_parallel Θ hη hU hs hs' ht hx hxW htx v)
    rw [← htx]
    exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E => T v) (h W t ht x hxW)
  · refine ContinuousAlternatingMap.ext fun v => ?_
    refine (h U s hs.1 hs.2.1 (fun x hx => (hs.2.2 x hx).1) x hx v).trans
      ((congrArg (fun e : E => _ + e) (Finset.sum_eq_zero fun (i : Fin (k + 1)) _ => ?_)).trans
        (add_zero _))
    refine Eq.trans (congrArg (fun a : GroupLieAlgebra I G => (-1 : ℤ) ^ (i : ℕ) • @id E
      (⁅a, @id (GroupLieAlgebra I G) (η (s x) (i.removeNth v))⁆ : GroupLieAlgebra I G))
        ((hs.2.2 x hx).2 (v i))) ?_
    exact (congrArg (fun e : E => (-1 : ℤ) ^ (i : ℕ) • e)
      (zero_lie (@id (GroupLieAlgebra I G) (η (s x) (i.removeNth v))))).trans
        (smul_zero ((-1 : ℤ) ^ (i : ℕ)) : (-1 : ℤ) ^ (i : ℕ) • (0 : E) = 0)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E]
  [T2Space G] [CompactSpace G] [IsManifold I' ∞ P.E] in
/-- Two equivariant families with the same reading in a global section are equal. -/
private theorem eq_of_sectionForm {η ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (hη : AxelrodSinger.IsEquivariantFamily I η) (hζ : AxelrodSinger.IsEquivariantFamily I ζ)
    {s : M → P.E} (hs' : ∀ x, P.proj (s x) = x) (h : ∀ x, η (s x) = ζ (s x)) : η = ζ := by
  refine funext fun p => ?_
  obtain ⟨a, ha⟩ := P.exists_smul_eq (hs' (P.proj p))
  rw [← ha]
  refine ContinuousAlternatingMap.ext fun v => (hη a _ v).trans ?_
  rw [h]
  exact (hζ a _ v).symm

omit [T2Space G] [CompactSpace G] in
/-- A smooth form on the base with values in the Lie algebra is the reading, in a given global
section, of a smooth form with values in `ad P`. -/
private theorem exists_isAdjointForm_of_section {s : M → P.E} (hs : ContMDiff (𝓡 3) I' ∞ s)
    (hs' : ∀ x, P.proj (s x) = x) {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] E}
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) :
    ∃ η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E,
      IsAdjointForm Θ η ∧ sectionForm η s = β := by
  have hsmul : ∀ x (a : G), AxelrodSinger.sectionExtension I univ s β (op a • s x) =
      (AxelrodSinger.adjointMap I a⁻¹).compContinuousAlternatingMap
        (AxelrodSinger.baseValue β x) := fun x a =>
    AxelrodSinger.sectionExtension_smul (hs' x) (mem_univ x) a
  have he : sectionForm (AxelrodSinger.sectionExtension I univ s β) s = β := funext fun x => by
    have h := hsmul x 1
    rw [op_one, one_smul, inv_one] at h
    refine ContinuousAlternatingMap.ext fun v => ?_
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E => T v) h).trans
      (AxelrodSinger.adjointMap_one_apply I (β x v))
  have hq : AxelrodSinger.IsEquivariantFamily I (AxelrodSinger.sectionExtension I univ s β) :=
    fun a p v => by
      obtain ⟨b, hb⟩ := P.exists_smul_eq (hs' (P.proj p))
      have h := hsmul (P.proj p) (b * a)
      have h' := hsmul (P.proj p) b
      rw [op_mul, mul_smul, hb] at h
      rw [hb] at h'
      rw [h, h', mul_inv_rev]
      exact LieGroup.adjoint_mul_apply I a⁻¹ b⁻¹ _
  refine ⟨_, ⟨hq, fun U t ht x₀ z hz => ?_⟩, he⟩
  exact (Manifold.contDiffWithinAt_formInChart x₀ hz.1
    (contDiffWithinAt_sectionForm hP hq ht.1 isOpen_univ ht.2.1 hs.contMDiffOn
      (fun y hy => (ht.2.2 y hy).1) (fun y _ => hs' y)
      (fun x₁ => by rw [he]; exact (hβ x₁).mono inter_subset_left) hz.2 (mem_univ _))).mono
    (inter_subset_left.trans (extChartAt_target_subset_range x₀))

/-- The twisted derivative of a form with values in `ad P` is determined by its reading in one
global section, where it is the covariant exterior derivative. -/
private theorem isTwistedDeriv_iff_of_section {s : M → P.E} (hs : ContMDiff (𝓡 3) I' ∞ s)
    (hs' : ∀ x, P.proj (s x) = x) {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (hη : IsAdjointForm Θ η) {ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    (hζ : AxelrodSinger.IsEquivariantFamily I ζ) :
    IsTwistedDeriv Θ η ζ ↔ ∀ x v, ζ (s x) v = sectionDeriv Θ s (sectionForm η s) x v := by
  refine ⟨fun h x v => (isTwistedDeriv_iff_forall_section Θ hη).1 h univ s isOpen_univ
    hs.contMDiffOn (fun y _ => hs' y) x (mem_univ x) v, fun h => ?_⟩
  have hd := AxelrodSinger.isTwistedDeriv_twistedDeriv hη
  rw [eq_of_sectionForm hζ (AxelrodSinger.isAdjointForm_twistedDeriv hη).1 hs' fun x =>
    ContinuousAlternatingMap.ext fun v => (h x v).trans
      ((isTwistedDeriv_iff_forall_section Θ hη).1 hd univ s isOpen_univ hs.contMDiffOn
        (fun y _ => hs' y) x (mem_univ x) v).symm]
  exact hd

/-- **Acyclic connections on a trivialised bundle.**  Let `s` be a global smooth section of `P` and
`A = s^* Θ` the connection form on `M`.  The connection is acyclic exactly when the complex of the
smooth forms on `M` with values in the Lie algebra, with the derivative `d_A β = dβ + [A ∧ β]`,
has no cohomology in any degree. -/
theorem isAcyclic_iff_of_section {s : M → P.E} (hs : ContMDiff (𝓡 3) I' ∞ s)
    (hs' : ∀ x, P.proj (s x) = x) :
    IsAcyclic Θ ↔
      (∀ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] E, Manifold.IsSmoothForm (𝓡 3) β →
        (∀ x v, sectionDeriv Θ s β x v = 0) → β = 0) ∧
      ∀ (k : ℕ) (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin (k + 1)]→L[ℝ] E),
        Manifold.IsSmoothForm (𝓡 3) β → (∀ x v, sectionDeriv Θ s β x v = 0) →
          ∃ γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] E,
            Manifold.IsSmoothForm (𝓡 3) γ ∧ ∀ x v, β x v = sectionDeriv Θ s γ x v := by
  have hsm : ∀ {k : ℕ} {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E},
      IsAdjointForm Θ η → Manifold.IsSmoothForm (𝓡 3) (sectionForm η s) := fun hη x₀ =>
    (((isAdjointForm_iff_forall_section Θ).1 hη).2 univ s isOpen_univ hs.contMDiffOn
      (fun y _ => hs' y) x₀).mono fun z hz => ⟨hz, mem_univ _⟩
  have hz : ∀ {k : ℕ}, AxelrodSinger.IsEquivariantFamily I
      (0 : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) := fun a _ _ =>
    (map_zero (LieGroup.adjoint I G a⁻¹)).symm
  refine ⟨fun h => ⟨fun β hβ h0 => ?_, fun k β hβ h0 => ?_⟩,
    fun h => ⟨fun η hη h0 => ?_, fun k η hη h0 => ?_⟩⟩
  · obtain ⟨η, hη, rfl⟩ := exists_isAdjointForm_of_section Θ hs hs' hβ
    rw [h.1 η hη ((isTwistedDeriv_iff_of_section Θ hs hs' hη hz).2 fun x v => (h0 x v).symm)]
    rfl
  · obtain ⟨η, hη, rfl⟩ := exists_isAdjointForm_of_section Θ hs hs' hβ
    obtain ⟨ζ, hζ, hd⟩ := h.2 k η hη
      ((isTwistedDeriv_iff_of_section Θ hs hs' hη hz).2 fun x v => (h0 x v).symm)
    exact ⟨_, hsm hζ, (isTwistedDeriv_iff_of_section Θ hs hs' hζ hη.1).1 hd⟩
  · refine eq_of_sectionForm hη.1 hz hs' fun x => ?_
    exact congrFun (h.1 _ (hsm hη) fun x v =>
      ((isTwistedDeriv_iff_of_section Θ hs hs' hη hz).1 h0 x v).symm) x
  · obtain ⟨γ, hγ, hd⟩ := h.2 k _ (hsm hη) fun x v =>
      ((isTwistedDeriv_iff_of_section Θ hs hs' hη hz).1 h0 x v).symm
    obtain ⟨ζ, hζ, rfl⟩ := exists_isAdjointForm_of_section Θ hs hs' hγ
    exact ⟨ζ, hζ, (isTwistedDeriv_iff_of_section Θ hs hs' hζ hη.1).2 hd⟩

end Gauge

end
