import Canon.Lemmas.FurtherTheory.StolzTeichner.CirclePairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.CorePairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.FunctionsSheaf

/-!
# The coefficients of spinors on the circle

## Main results

* `FurtherTheory.SuperCylinder.exists_line`: the line that winds around the circle.
* `FurtherTheory.SuperCylinder.exists_coefficients`: the coefficients `f` of spinors `f θ` on the
  circle are smooth and depend linearly and continuously on them.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- The values of a spinor `f θ` in a trivialisation with one odd coordinate. -/
theorem CSManifold.HasCoefficient.eval_eq {M : CSManifold.{0}}
    (t : M.Trivialization M.evenDim M.oddDim) (hq : M.oddDim = 1) {U V : Opens M.space}
    {a : M.functions U} {θ : M.functions V}
    (hθ : (M.functions V).parity θ = -θ) {x : M.space} {f : ℂ} (h : HasCoefficient a θ x f)
    (hx : x ∈ t.domain) (hU : x ∈ U) (hV : x ∈ V) : t.eval hx hU a = f • t.eval hx hV θ := by
  obtain ⟨W, h, h', b, hxW, hb, e⟩ := h
  have hθ' := (t.eval_parity hx hV θ).symm.trans (congrArg (t.eval hx hV) hθ)
  rw [map_neg] at hθ'
  rw [← t.eval_restrict h hx hxW, e, map_mul, t.eval_restrict h' hx hxW,
    mul_eq_smul_of_involute hq _ hθ', (hasValue_iff t hx hxW).1 hb]

namespace SuperCylinder

open CSManifold

/-- The map of the line to the cylinder that winds around the circle of length one. -/
def winding : C((⊤ : Opens (EuclideanSpace ℝ (Fin 1))),
    joinOpens (cylinderOpens (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))) :=
  ⟨fun t => cover (⟨0, trivial⟩, ((t.1 0 : ℝ) : ℂ)), by
    refine continuous_cover.comp (continuous_const.prodMk ?_)
    fun_prop⟩

theorem height_winding (t) : cylinderHeight (winding t) = 0 :=
  (cylinderHeight_cover _).trans (Complex.ofReal_im _)

theorem contMDiff_winding : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
    𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 2))) ∞ fun y => (winding y).1 := by
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 1) =>
      (splitPlane 0).symm ((0 : EuclideanSpace ℝ (Fin 0)), wind ((y 0 : ℝ) : ℂ)) :=
    (splitPlane 0).symm.contDiff.comp (contDiff_const.prodMk (contDiff_wind.comp
      (Complex.ofRealCLM.contDiff.comp (by fun_prop))))
  exact h.contMDiff.comp contMDiff_subtype_val

theorem isAxial_winding :
    (cylinderFamily ⊤ 0).IsAxial (domainMap .id winding contMDiff_winding) := by
  refine (isAxis_circle ⊤ 0).isAxial_of_exists height_winding fun t => ?_
  obtain ⟨a, ha⟩ := exists_branchChart ⊤ 0 (winding t)
  refine ⟨_, mem_range_self a, ha, Subtype.ext (funext fun y => ?_)⟩
  have h (x : Supermanifold.openImage (branchChart ⊤ 0 a).domain)
      (hx : height (splitPlane 0 x.1).2 = 0) :
      ((branchChart ⊤ 0 a).coords.z - (branchChart ⊤ 0 a).coords.zbar).1 x = 0 := by
    refine (branch_sub_conj _ a (mem_openImage x).1.2).trans ?_
    rw [hx, mul_zero, Complex.ofReal_zero, zero_mul, map_zero]
  exact (congrArg (ExteriorAlgebra.map .id) (h ⟨_, _, (mem_openImage y).2, rfl⟩
    (height_winding _))).trans (map_zero _)

/-- The line that winds around the circle of length one. -/
theorem exists_line : ∃ k : Hom (superDomain 1 1 ⊤) (circle ⊤ 0).core,
    (∀ t, k t = circlePoint (t.1 0)) ∧ k.onGlobal circleTheta = oddCoord 0 := by
  obtain ⟨k, hk, -⟩ := (isAxis_circle ⊤ 0).existsUnique_comp_eq height_winding isAxial_winding
  have h1 (t) : (circle ⊤ 0).incl (k t) = winding t := congrArg (fun f => f t) hk
  have h2 (t : ℝ) : (circle ⊤ 0).incl (circlePoint t) = cover (V := ⊤) (⟨0, trivial⟩, (t : ℂ)) :=
    rfl
  refine ⟨k, fun t => (circle ⊤ 0).isEmbedding_incl.1.injective ((h1 t).trans (h2 _).symm),
    (Hom.onGlobal_comp (circle ⊤ 0).incl k _).symm.trans ((congrArg
      (fun f => f.onGlobal (oddCoord (Fin.last 0))) hk).trans (Subtype.ext (funext fun _ => ?_)))⟩
  exact ExteriorAlgebra.map_apply_ι .id _

/-- Each spinor on the circle has a coefficient at every point. -/
theorem exists_hasCoefficient (a : (circle ⊤ 0).core.oddFunctions ⊤) (t : ℝ) :
    ∃ f, HasCoefficient a.1 circleTheta (circlePoint t) f := by
  obtain ⟨_, ⟨α, rfl⟩, hα⟩ := (circle ⊤ 0).exists_chart ((circle ⊤ 0).incl (circlePoint t))
  have hθ : (circle ⊤ 0).core.restrict le_top circleTheta =
      (circle ⊤ 0).incl.pullback (branchChart ⊤ 0 α).domain (branchChart ⊤ 0 α).coords.θ :=
    ((circle ⊤ 0).incl.restrict_pullback_global le_rfl _).symm.trans (restrict_refl _ _ _)
  have h := Collar.exists_hasCoefficient (Y := circle ⊤ 0) isPoint_superDomain a
    (c := branchChart ⊤ 0 α) ⟨α, rfl⟩ hα
  rw [← hθ] at h
  exact h.imp fun _ h => h.of_restrict_right

theorem parity_circleTheta :
    ((circle ⊤ 0).core.functions ⊤).parity circleTheta = -circleTheta :=
  ((circle ⊤ 0).incl.onGlobal.map_parity _).symm.trans
    ((congrArg (circle ⊤ 0).incl.onGlobal.toAlgHom (parity_oddCoord _)).trans (map_neg _ _))

theorem exists_repr_ne_zero : ∃ s, (grassmannBasis 1).repr
    (ExteriorAlgebra.ι ℂ (Pi.single 0 1 : Fin 1 → ℂ)) s ≠ 0 := by
  by_contra! h
  have h' : ExteriorAlgebra.ι ℂ (Pi.single 0 1 : Fin 1 → ℂ) = 0 :=
    (grassmannBasis 1).repr.map_eq_zero_iff.1 (Finsupp.ext h)
  simpa using (ExteriorAlgebra.ι_eq_zero_iff _).1 h'

/-- The coefficients `f` of the spinors `f θ` on the circle are smooth and depend linearly and
continuously on them. -/
theorem exists_coefficients : ∃ c : (circle ⊤ 0).core.functions ⊤ →ₗ[ℂ] C(ℝ, ℂ),
    @Continuous _ _ ((circle ⊤ 0).core.functionsTopology ⊤) _ c ∧ (∀ a, ContDiff ℝ ∞ (c a)) ∧
      ∀ (a : (circle ⊤ 0).core.oddFunctions ⊤) (t : ℝ),
        HasCoefficient a.1 circleTheta (circlePoint t) (c a.1 t) := by
  obtain ⟨k, hk, hθ⟩ := exists_line
  obtain ⟨s, hs⟩ := exists_repr_ne_zero
  let T := domainTrivialization 1 1 ⊤
  let U := Opens.comap k.toContinuousMap ⊤
  let x (r : ℝ) : (superDomain 1 1 ⊤).space := ⟨WithLp.toLp 2 fun _ => r, trivial⟩
  let γ : C(ℝ, T.coords U) := ⟨fun r => T.point (x := x r) trivial trivial,
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)).subtype_mk _⟩
  let J := jet U (T, s, [])
  refine ⟨((grassmannBasis 1).repr (ExteriorAlgebra.ι ℂ (Pi.single 0 1)) s)⁻¹ •
    (ContinuousMap.compRightAlgHom ℂ ℂ γ).toLinearMap ∘ₗ J ∘ₗ (k.pullback ⊤).toAlgHom.toLinearMap,
    ?_, fun a => ?_, fun a t => ?_⟩
  · let _ := (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.functionsTopology ⊤
    let _ := (superDomain 1 1 ⊤).functionsTopology U
    exact ((ContinuousMap.continuous_precomp γ).comp
      ((continuous_jet (T, s, [])).comp (continuous_pullback k ⊤))).const_smul _
  · have h : ContDiff ℝ ∞ fun r => extendZero (T.coeff U s (k.pullback ⊤ a)).1 (γ r) :=
      contDiff_iff_contDiffAt.2 fun r => (contDiffAt_extendZero _ (γ r)).comp r
        (PiLp.contDiff_toLp.comp (contDiff_pi.2 fun _ => contDiff_id)).contDiffAt
    simp only [extendZero_apply] at h
    exact contDiff_const.mul h
  · obtain ⟨f, hf⟩ := exists_hasCoefficient a t
    have hf' : HasCoefficient a.1 circleTheta (k (x t)) f := (hk (x t)).symm ▸ hf
    have hx : x t ∈ T.domain := trivial
    have h1 : T.eval hx (U := U) trivial (k.pullback ⊤ circleTheta) =
        ExteriorAlgebra.ι ℂ (Pi.single 0 1) :=
      (T.eval_restrict (map_top (Opens.comap k.toContinuousMap)).ge hx trivial _).symm.trans
        (congrArg (T.eval (U := ⊤) hx trivial) hθ)
    have h2 : T.eval hx (U := U) trivial (k.pullback ⊤ a.1) =
        f • ExteriorAlgebra.ι ℂ (Pi.single 0 1) :=
      ((hf'.pullback k).eval_eq T rfl (((k.pullback ⊤).map_parity _).symm.trans
        ((congrArg (k.pullback ⊤).toAlgHom parity_circleTheta).trans (map_neg _ _))) hx trivial
          trivial).trans (congrArg (f • ·) h1)
    have h3 : J (k.pullback ⊤ a.1) (γ t) =
        f * (grassmannBasis 1).repr (ExteriorAlgebra.ι ℂ (Pi.single 0 1)) s :=
      (congrArg (fun b => (grassmannBasis 1).repr b s) h2).trans (by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul])
    have h4 : ((grassmannBasis 1).repr (ExteriorAlgebra.ι ℂ (Pi.single 0 1)) s)⁻¹ *
        J (k.pullback ⊤ a.1) (γ t) = f := by
      rw [h3, mul_comm f, inv_mul_cancel_left₀ hs]
    exact (congrArg (HasCoefficient a.1 circleTheta (circlePoint t)) h4).mpr hf

end SuperCylinder

end FurtherTheory

end
