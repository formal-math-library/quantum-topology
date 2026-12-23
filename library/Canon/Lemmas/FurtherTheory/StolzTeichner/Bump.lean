import Canon.Lemmas.FurtherTheory.StolzTeichner.Coordinates
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Bump functions on supermanifolds with complex functions

## Main results

* `FurtherTheory.CSManifold.exists_bump`: functions with values `1` near a point and `0` outside a
  neighbourhood.
* `FurtherTheory.CSManifold.exists_restrict_eq`: a function near a point extends to the
  supermanifold.
* `FurtherTheory.CSManifold.Hom.ext_onGlobal`: the pullback of global functions determines a
  morphism.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open Supermanifold (chartPreimage chartPreimage_mono)

namespace CSManifold

/-- Functions on two open sets which agree on the intersection are restrictions of one function. -/
theorem exists_glue_two (M : CSManifold.{u}) {U V : Opens M.space} (h : U ⊔ V = ⊤)
    {a : M.functions U} {b : M.functions V}
    (hab : M.restrict inf_le_left a = M.restrict inf_le_right b) :
    ∃ c : M.functions ⊤, M.restrict le_top c = a ∧ M.restrict le_top c = b := by
  let W : ULift.{u} Bool → Opens M.space := fun i => cond i.down U V
  have hW : iSup W = ⊤ := top_le_iff.1 (h ▸ sup_le (le_iSup W ⟨true⟩) (le_iSup W ⟨false⟩))
  have hba : M.restrict (inf_le_left : V ⊓ U ≤ V) b = M.restrict inf_le_right a := by
    have := congrArg (M.restrict (le_inf inf_le_right inf_le_left : V ⊓ U ≤ U ⊓ V)) hab
    rw [M.restrict_restrict, M.restrict_restrict] at this
    exact this.symm
  obtain ⟨c, hc, -⟩ := M.glue W (fun i => match i with | ⟨true⟩ => a | ⟨false⟩ => b) fun i j => by
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩
    exacts [rfl, hba, hab, rfl]
  exact ⟨M.restrict hW.ge c, (M.restrict_restrict _ _ _).trans (hc ⟨true⟩),
    (M.restrict_restrict _ _ _).trans (hc ⟨false⟩)⟩

/-- For every point of an open set `U` there is a function with values `r ≥ 0` which is `1` near the
point and `0` on an open set that covers the supermanifold together with `U`. -/
theorem exists_nonneg_bump (M : CSManifold.{u}) {U : Opens M.space} {x : M.space} (hx : x ∈ U) :
    ∃ (a : M.functions ⊤) (V W : Opens M.space), x ∈ V ∧ V ≤ U ∧ U ⊔ W = ⊤ ∧
      M.restrict (le_top : V ≤ ⊤) a = 1 ∧ M.restrict (le_top : W ≤ ⊤) a = 0 ∧
        ∀ y, ∃ r : ℝ, 0 ≤ r ∧ M.HasValue a y r := by
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  let x' := t.point ht hx
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((t.coords U).2.mem_nhds x'.2)
  let f : ContDiffBump x'.1 := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let F : smoothFunctions (t.coords U) := ⟨fun y => (f y.1 : ℝ), by
    exact (Complex.ofRealCLM.contDiff.comp f.contDiff).contMDiff.comp contMDiff_subtype_val⟩
  let s := (t.triv _ (t.coords_le U)).symm (ofSmooth _ F)
  have key : ∀ (Q : Opens _) (hQ : Q ≤ t.coords U) (c : ℝ), (∀ y ∈ Q, f y = c) →
      M.restrict (chartPreimage_mono t.chart hQ) s = algebraMap ℂ _ (c : ℂ) := fun Q hQ c hc => by
    refine (t.triv Q (hQ.trans (t.coords_le U))).injective (Subtype.ext (funext fun y => ?_))
    rw [t.triv_restrict _ _ hQ (t.coords_le U), AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
    exact congrArg (fun r : ℝ => algebraMap ℂ (ExteriorAlgebra ℂ (Fin M.oddDim → ℂ)) r) (hc y y.2)
  let K : Set M.space := (fun y => (t.chart.symm y).1) '' (Subtype.val ⁻¹' Metric.closedBall x'.1 r)
  have hK : IsClosed K := by
    refine (IsCompact.image ?_ (continuous_subtype_val.comp t.chart.symm.continuous)).isClosed
    exact Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall _ _)
      (by rw [Subtype.range_coe]; exact hrU.trans (t.coords_le U))
  let W : Opens M.space := ⟨Kᶜ, hK.isOpen_compl⟩
  have hD : chartPreimage t.chart (t.coords U) ⊔ W = ⊤ := top_le_iff.1 fun z _ => by
    by_cases hz : z ∈ K
    · obtain ⟨y, hy, rfl⟩ := hz
      exact Or.inl ⟨t.chart.symm y, by simpa using hrU hy, rfl⟩
    · exact Or.inr hz
  obtain ⟨a, ha, ha'⟩ := M.exists_glue_two hD (a := s) (b := 0) (by
    let Q : Opens (EuclideanSpace ℝ (Fin M.evenDim)) :=
      t.coords U ⊓ ⟨(Metric.closedBall x'.1 r)ᶜ, Metric.isClosed_closedBall.isOpen_compl⟩
    have hQ : chartPreimage t.chart (t.coords U) ⊓ W ≤ chartPreimage t.chart Q := by
      rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
      exact ⟨z, ⟨hz, fun h => hz' ⟨t.chart z, h, by simp⟩⟩, rfl⟩
    have := key Q inf_le_left 0 fun y hy => f.zero_of_le_dist (by
      simpa using (not_le.1 (mt Metric.mem_closedBall.2 hy.2)).le)
    rw [← M.restrict_restrict hQ (chartPreimage_mono t.chart inf_le_left), this, map_zero,
      Complex.ofReal_zero, map_zero, map_zero])
  let Q : Opens (EuclideanSpace ℝ (Fin M.evenDim)) :=
    t.coords U ⊓ ⟨Metric.ball x'.1 (r / 2), Metric.isOpen_ball⟩
  refine ⟨a, chartPreimage t.chart Q, W, ⟨⟨x, ht⟩, ⟨x'.2, Metric.mem_ball_self (half_pos hr)⟩, rfl⟩,
    (chartPreimage_mono t.chart inf_le_left).trans (t.preimage_coords_le U),
    top_le_iff.1 (hD ▸ sup_le_sup_right (t.preimage_coords_le U) W), ?_, ha', fun y => ?_⟩
  · rw [← M.restrict_restrict (chartPreimage_mono t.chart inf_le_left) le_top, ha,
      key Q inf_le_left 1 fun y hy => f.one_of_mem_closedBall (Metric.ball_subset_closedBall hy.2),
      Complex.ofReal_one, map_one]
  · have h : y ∈ chartPreimage t.chart (t.coords U) ⊔ W := hD.ge trivial
    rcases h with hy | hy
    · obtain ⟨z, hz, rfl⟩ := hy
      have hy : z.1 ∈ chartPreimage t.chart (t.coords U) := ⟨z, hz, rfl⟩
      refine ⟨f (t.chart z), f.nonneg, (hasValue_restrict_iff le_top hy).1 ?_⟩
      rw [ha, hasValue_iff t z.2 hy]
      refine (congrArg ExteriorAlgebra.algebraMapInv ((t.triv_restrict _ _
        (t.coords_mono (t.preimage_coords_le U)) (t.coords_le U) s _).trans ?_)).trans
          (AlgHom.commutes _ _)
      rw [AlgEquiv.apply_symm_apply]
      rfl
    · obtain ⟨φ, hφ⟩ := M.exists_value hy
      exact ⟨0, le_rfl, (hasValue_restrict_iff le_top hy).1 (by rw [ha', hφ]; simp)⟩

/-- For every point of an open set `U` there is a function which is `1` near the point and `0` on an
open set that covers the supermanifold together with `U`. -/
theorem exists_bump (M : CSManifold.{u}) {U : Opens M.space} {x : M.space} (hx : x ∈ U) :
    ∃ (a : M.functions ⊤) (V W : Opens M.space), x ∈ V ∧ V ≤ U ∧ U ⊔ W = ⊤ ∧
      M.restrict (le_top : V ≤ ⊤) a = 1 ∧ M.restrict (le_top : W ≤ ⊤) a = 0 := by
  obtain ⟨a, V, W, hxV, hV, hW, h₁, h₀, -⟩ := M.exists_nonneg_bump hx
  exact ⟨a, V, W, hxV, hV, hW, h₁, h₀⟩

/-- Near a point every function on an open set is the restriction of a function on the whole
supermanifold. -/
theorem exists_restrict_eq (M : CSManifold.{u}) {U : Opens M.space} {x : M.space} (hx : x ∈ U)
    (b : M.functions U) : ∃ (c : M.functions ⊤) (V : Opens M.space) (h : V ≤ U), x ∈ V ∧
      M.restrict le_top c = M.restrict h b := by
  obtain ⟨a, V, W, hxV, hV, hW, h₁, h₀⟩ := M.exists_bump hx
  obtain ⟨c, hc, -⟩ := M.exists_glue_two hW (a := M.restrict le_top a * b) (b := 0) (by
    rw [map_mul, M.restrict_restrict, ← M.restrict_restrict inf_le_right le_top, h₀, map_zero,
      zero_mul])
  refine ⟨c, V, hV, hxV, ?_⟩
  rw [← M.restrict_restrict hV le_top, hc, map_mul, M.restrict_restrict, h₁, one_mul]

/-- Functions separate points. -/
theorem exists_hasValue_ne (M : CSManifold.{u}) {x y : M.space} (h : x ≠ y) :
    ∃ a : M.functions ⊤, M.HasValue a x 1 ∧ M.HasValue a y 0 := by
  obtain ⟨a, V, W, hxV, hV, hW, h₁, h₀⟩ :=
    M.exists_bump (U := ⟨{y}ᶜ, isClosed_singleton.isOpen_compl⟩) h
  have hy : y ∈ W := (hW.ge (trivial : y ∈ (⊤ : Opens M.space))).resolve_left fun h => h rfl
  refine ⟨a, (hasValue_restrict_iff le_top hxV).1 (h₁ ▸ ?_),
    (hasValue_restrict_iff le_top hy).1 (h₀ ▸ ?_)⟩
  · obtain ⟨t, ht⟩ := M.locallyTrivial x
    rw [hasValue_iff t ht hxV, map_one, map_one]
  · obtain ⟨t, ht⟩ := M.locallyTrivial y
    rw [hasValue_iff t ht hy, map_zero, map_zero]

/-- A morphism is determined by the pullback of global functions. -/
theorem Hom.ext_onGlobal {M N : CSManifold.{u}} {f g : Hom M N}
    (h : ∀ a, f.onGlobal a = g.onGlobal a) : f = g := by
  have hv : ∀ (f : Hom M N) (a : N.functions ⊤) x c, N.HasValue a (f x) c →
      M.HasValue (f.onGlobal a) x c := fun f a x c h =>
    (hasValue_restrict_iff (U' := ⊤) _ trivial).2 (h.pullback f)
  have hfg : f.toContinuousMap = g.toContinuousMap := ContinuousMap.ext fun x => by
    by_contra hx
    obtain ⟨a, h₁, h₀⟩ := N.exists_hasValue_ne hx
    exact one_ne_zero ((hv f a x 1 h₁).unique (U := ⊤) trivial (h a ▸ hv g a x 0 h₀))
  obtain ⟨b, P, hP⟩ := f
  obtain ⟨b', P', hP'⟩ := g
  obtain rfl : b = b' := hfg
  refine Hom.ext rfl (heq_of_eq (funext fun V => ComplexSuperalgebra.Hom.ext (funext fun a => ?_)))
  choose c V' hV' hx hc using fun x : Opens.comap b V => N.exists_restrict_eq x.2 a
  let O : Opens.comap b V → Opens M.space := fun x => Opens.comap b (V' x)
  have hO : Opens.comap b V = iSup O := le_antisymm
    (fun x hx' => Opens.mem_iSup.2 (show ∃ i, x ∈ O i from ⟨⟨x, hx'⟩, hx ⟨x, hx'⟩⟩))
    (iSup_le fun x => OrderHomClass.mono (Opens.comap b) (hV' x))
  have key : M.restrict hO.ge (P V a) = M.restrict hO.ge (P' V a) := M.ext_restrict fun x => by
    have e : ∀ (P : ∀ V, ComplexSuperalgebra.Hom (N.functions V) (M.functions (Opens.comap b V)))
        (hP : ∀ {V V' : Opens N.space} (h : V ≤ V') a, P V (N.restrict h a) =
          M.restrict (OrderHomClass.mono (Opens.comap b) h) (P V' a)),
        M.restrict (le_iSup O x) (M.restrict hO.ge (P V a)) =
          M.restrict le_top ((Hom.mk b P hP).onGlobal (c x)) := fun P hP => by
      change _ = M.restrict _ (M.restrict _ (P ⊤ (c x)))
      rw [M.restrict_restrict, M.restrict_restrict]
      exact (hP (hV' x) a).symm.trans ((congrArg (P (V' x)) (hc x).symm).trans (hP le_top (c x)))
    rw [e P hP, e P' hP', h]
  have := congrArg (M.restrict hO.le) key
  rwa [M.restrict_restrict, M.restrict_restrict, M.restrict_refl, M.restrict_refl] at this

end CSManifold

end FurtherTheory
