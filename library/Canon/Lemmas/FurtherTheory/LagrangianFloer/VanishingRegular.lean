/-
Vanishing cycles at regular zeros.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.ConeClasses
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingStalk
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Complex.Convex

/-!
# Vanishing cycles at regular zeros

Where the derivative of a holomorphic function is not zero, its logarithms near a zero form a
contractible space, so that the vanishing cycles have no cohomology there.

## Main results

* `FurtherTheory.LagrangianFloer.isZero_homology_stalk_of_contractible`: the stalk where the
  logarithms form contractible spaces.
* `FurtherTheory.LagrangianFloer.isZero_stalk_of_mfderiv_ne_zero`: the stalk at a regular zero.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal Topology
  FarTopology.CochainSheaf FarTopology.SkeinFloer

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {k : Type} [CommRing k]

/-- If the fibres near `x` are contractible, then the cone has no cohomology. -/
theorem isZero_homology_constantsCone_of_contractible {X Y : TopCat.{0}} {g : Y ⟶ X} {x : X}
    [T2Space Y] (hY : ∀ V : Opens Y, ParacompactSpace V) (H : ∀ W : Opens X, x ∈ W →
      ∃ W' ≤ W, x ∈ W' ∧ ContractibleSpace ((Opens.map g).obj W')) (i : ℤ) :
    IsZero ((constantsCone k g x).homology i) := by
  rcases lt_or_ge i 0 with h | h
  · refine isZero_homology_constantsCone_of_neg hY (fun W hW => ?_) h
    obtain ⟨W', h, -, hc⟩ := H W hW
    obtain ⟨y⟩ : Nonempty ((Opens.map g).obj W') := inferInstance
    exact ⟨⟨y.1, h y.2⟩⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    refine @ModuleCat.isZero_of_subsingleton k _ _ (subsingleton_of_forall_eq 0 fun a => ?_)
    obtain ⟨W, hW, c, rfl⟩ := exists_coneClass_eq hY a
    obtain ⟨W', h, hx, hc⟩ := H W hW
    rw [← coneClass_res hW h hx]
    refine coneClass_eq_zero_of_mem hx ?_
    rw [pointClasses_eq_top_of_contractibleSpace]
    trivial

section Stalk

variable {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U} [MetrizableSpace U]
  {f : U → ℂ} (hf : Continuous f) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hU : ∀ x : U, ∃ e : OpenPartialHomeomorph U E, x ∈ e.source) (hp : IsDoubleCovering p)
  {P : TopCat.{0}} (i : P ⟶ TopCat.of U) (x : P)

/-- The logarithms over an open subset do not change when the space gets smaller. -/
def coverPartHomeomorph {V W : Opens (TopCat.of U)} (h : W ≤ V) :
    (Opens.map (expProjection (U := TopCat.of U) f)).obj W ≃ₜ
      (Opens.map (expProjection (U := TopCat.of V) fun v => f v)).obj
        (W.comap ⟨Subtype.val, continuous_subtype_val⟩) where
  toFun y := ⟨⟨(⟨y.1.1.1, h y.2⟩, y.1.1.2), y.1.2⟩, y.2⟩
  invFun y := ⟨⟨(y.1.1.1.1, y.1.1.2), y.1.2⟩, y.2⟩

omit [MetrizableSpace U] in
/-- Where a function is a coordinate, its logarithms over small boxes form contractible spaces. -/
theorem exists_contractible_logarithms {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {e : OpenPartialHomeomorph U (ℂ × Y)} {x : U} (hx : x ∈ e.source) (h0 : f x = 0)
    (he : ∀ u ∈ e.source, (e u).1 = f u) (W : Opens (TopCat.of U)) (hW : x ∈ W) :
    ∃ W' ≤ W, x ∈ W' ∧
      ContractibleSpace ((Opens.map (expProjection (U := TopCat.of U) f)).obj W') := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 ((e.isOpen_image_source_inter W.isOpen).mem_nhds
    ⟨x, ⟨hx, hW⟩, rfl⟩)
  have hx' : e x = (0, (e x).2) := Prod.ext ((he x hx).trans h0) rfl
  rw [hx', ← ball_prod_same] at h
  let B := Metric.ball (0 : ℂ) δ ×ˢ Metric.ball (e x).2 δ
  let W' : Opens (TopCat.of U) := ⟨_, e.isOpen_inter_preimage (Metric.isOpen_ball.prod
    Metric.isOpen_ball : IsOpen B)⟩
  have hB : B ⊆ e.target := fun b hb => by
    obtain ⟨u, hu, rfl⟩ := h hb
    exact e.map_source hu.1
  refine ⟨W', fun u hu => ?_, ⟨hx, ?_⟩, ?_⟩
  · obtain ⟨v, hv, hvu⟩ := h hu.2
    exact e.injOn hv.1 hu.1 hvu ▸ hv.2
  · rw [Set.mem_preimage, hx']
    exact ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩
  let S : Set (ℂ × Y) := {w | w.re < Real.log δ} ×ˢ Metric.ball (e x).2 δ
  have hS (w : ℂ) : Complex.exp w ∈ Metric.ball 0 δ ↔ w.re < Real.log δ := by
    rw [mem_ball_zero_iff, Complex.norm_exp, Real.lt_log_iff_exp_lt hδ]
  have : ContractibleSpace S :=
    ((convex_halfSpace_re_lt _).prod (convex_ball _ _)).contractibleSpace
      ⟨(((Real.log δ - 1 : ℝ) : ℂ), (e x).2), by simp, Metric.mem_ball_self hδ⟩
  have hy (y : (Opens.map (expProjection (U := TopCat.of U) f)).obj W') :
      (e y.1.1.1).1 = Complex.exp y.1.1.2 := (he _ y.2.1).trans y.1.2.symm
  have hb (w : S) : (Complex.exp w.1.1, w.1.2) ∈ B := ⟨(hS _).2 w.2.1, w.2.2⟩
  have ht (w : S) : e (e.symm (Complex.exp w.1.1, w.1.2)) = (Complex.exp w.1.1, w.1.2) :=
    e.right_inv (hB (hb w))
  have hu (w : S) : e.symm (Complex.exp w.1.1, w.1.2) ∈ W' :=
    ⟨e.map_target (hB (hb w)), by rw [Set.mem_preimage, ht]; exact hb w⟩
  let φ : (Opens.map (expProjection (U := TopCat.of U) f)).obj W' ≃ₜ S :=
    { toFun y := ⟨(y.1.1.2, (e y.1.1.1).2), (hS _).1 (hy y ▸ y.2.2.1), y.2.2.2⟩
      invFun w := ⟨⟨(e.symm (Complex.exp w.1.1, w.1.2), w.1.1),
        (congrArg Prod.fst (ht w)).symm.trans (he _ (hu w).1)⟩, hu w⟩
      left_inv y := by
        refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
        change e.symm (Complex.exp y.1.1.2, (e y.1.1.1).2) = y.1.1.1
        rw [← hy y]
        exact e.left_inv y.2.1
      right_inv w := by
        refine Subtype.ext (Prod.ext rfl ?_)
        change (e (e.symm (Complex.exp w.1.1, w.1.2))).2 = w.1.2
        rw [ht]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ (continuous_snd.comp
          (e.continuousOn.comp_continuous ?_ fun y => y.2.1))) _
        · exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
        · exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk
          (e.symm.continuousOn.comp_continuous ?_ fun w => hB (hb w)) ?_) _) _
        · fun_prop
        · fun_prop }
  exact φ.contractibleSpace

include hf hU in
/-- **The vanishing cycles of the local system of a double cover have no cohomology where the
logarithms form contractible spaces.** -/
theorem isZero_homology_stalk_of_contractible (H : ∀ W : Opens (TopCat.of U), i x ∈ W → ∃ W' ≤ W,
      i x ∈ W' ∧ ContractibleSpace ((Opens.map (expProjection (U := TopCat.of U) f)).obj W'))
    (j : ℤ) : IsZero (((stalkFunctor k x).obj ((vanishingCycleFunctor k (U := TopCat.of U) f i).obj
      (localSystem k hp))).homology j) := by
  obtain ⟨V, s, hV, hs⟩ := exists_localSection hp (i x)
  obtain ⟨θ⟩ := exists_homology_stalk_equiv k (f := f) hp i x hV
  have : MetrizableSpace V := IsEmbedding.subtypeVal.metrizableSpace
  have : MetrizableSpace (expCover (U := TopCat.of V) fun v => f v) :=
    IsEmbedding.subtypeVal.metrizableSpace (Y := V × ℂ)
  let ι := V.openPartialHomeomorphSubtypeCoe ⟨⟨i x, hV⟩⟩
  let α := homologyEquiv (stalkTrivialIso k (f := fun v : V => f v) (hf.comp continuous_subtype_val)
    (fun v => (hU v).imp' (fun e => ι.trans e) fun e hv => ⟨trivial, hv⟩)
    (isDoubleCovering_restrictPreimage hp (V : Set U)) hs
    (TopCat.ofHom (.const Unit ⟨i x, hV⟩)) ()) j
  have h : IsZero ((constantsCone k (expProjection (U := TopCat.of V) fun v => f v)
      ⟨i x, hV⟩).homology j) := by
    refine isZero_homology_constantsCone_of_contractible paracompactSpace_opens (fun W hW => ?_) j
    obtain ⟨W', h, hx, hc⟩ := H ⟨_, V.isOpen.isOpenMap_subtype_val _ W.isOpen⟩ ⟨_, hW, rfl⟩
    refine ⟨W'.comap ⟨Subtype.val, continuous_subtype_val⟩, fun v hv => ?_, hx, ?_⟩
    · obtain ⟨v', hv', e⟩ := h hv
      exact Subtype.ext e ▸ hv'
    · have h' : W' ≤ V := fun u hu => by
        obtain ⟨v, -, rfl⟩ := h hu
        exact v.2
      exact (coverPartHomeomorph (f := f) h').symm.contractibleSpace
  exact @ModuleCat.isZero_of_subsingleton _ _ _ (@Equiv.subsingleton _ _
    ((θ j).trans α).toEquiv (ModuleCat.subsingleton_of_isZero h))

end Stalk

section Manifold

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U Q : Type} [TopologicalSpace U]
  [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ω U] {f : C^ω⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯}

omit [IsManifold 𝓘(ℂ, E) ω U] in
/-- A holomorphic function is a coordinate near a regular point. -/
theorem exists_regular_coordinate [CompleteSpace E] {x : U}
    (hx : mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f x ≠ 0) : ∃ (K : Submodule ℂ E)
      (e : OpenPartialHomeomorph U (ℂ × K)), x ∈ e.source ∧ ∀ u ∈ e.source, (e u).1 = f u := by
  let φ := chartAt E x
  have hd := (f.contMDiff.mdifferentiable (by simp) x).mfderiv
  obtain ⟨-, hc⟩ := contMDiffAt_iff.1 (f.contMDiff x)
  simp only [mfld_simps, fderivWithin_univ, contDiffWithinAt_univ] at hd hc
  have hs := hc.hasStrictFDerivAt (by simp)
  rw [hd] at hx
  let ψ := hs.implicitToOpenPartialHomeomorph _ _ (LinearMap.range_eq_top.2
    (LinearMap.surjective fun h => hx (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v)))
  exact ⟨_, φ.trans ψ, ⟨mem_chart_source E x, hs.mem_implicitToOpenPartialHomeomorph_source _⟩,
    fun u hu => congrArg f (φ.left_inv hu.1)⟩

variable [MetrizableSpace U] [CompleteSpace E] [TopologicalSpace Q] {p : Q → U}
  (hp : IsDoubleCovering p) {X : Set U} (hX : ∀ x ∈ X, f x = 0)

/-- **The vanishing cycles are supported on the critical points**: they have no cohomology at the
zeros where the derivative is not zero. -/
theorem isZero_stalk_of_mfderiv_ne_zero (x : X) (hx : mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f x ≠ 0) (j : ℤ) :
    IsZero (((stalkFunctor k (U := TopCat.of X) x).obj
      (vanishingCycles k f hp hX)).homology j) := by
  obtain ⟨K, e, he, h⟩ := exists_regular_coordinate hx
  exact isZero_homology_stalk_of_contractible (U := U) f.contMDiff.continuous
    (fun x => ⟨chartAt E x, mem_chart_source E x⟩) hp
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of X ⟶ TopCat.of U) x
    (exists_contractible_logarithms he (hX x x.2) h) j

end Manifold

end FurtherTheory.LagrangianFloer

end
