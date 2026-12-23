/-
The linearised Reeb flow in a frame of the contact planes along a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Index.FramedFlow
import Canon.Lemmas.EmbeddedContact.Index.GenericZeros
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.FormAlongMap
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The linearised flow in a frame

The Reeb flow preserves the contact form and its differential.  In a frame `(ψ, J ψ)` of area one
along a closed orbit its differential is a smooth path of maps of the plane with determinant one.

## Main results

* `EmbeddedContact.contMDiff_flowDifferential`, `EmbeddedContact.extDeriv_flowDifferential`: the
  linearised flow is smooth and preserves the area.
* `FarFloer.Taubes.framedFlow_spec`: the linearised flow in a frame.
-/

open Complex EmbeddedContact Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {φ : ℝ → M → M} {x : M}
  {T : ℝ}

/-- The flow moves a vector smoothly. -/
theorem contMDiff_flowDifferential (hφ : IsReebFlow α φ) (x : M) (v : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞
      fun t => (⟨φ t x, flowDifferential φ t x v⟩ : TangentBundle (𝓡 3) M) := by
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent (𝓡 3).tangent ∞
      (tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) fun p : ℝ × M => φ p.1 p.2) :=
    hφ.1.contMDiff_tangentMap (by simp)
  have h0 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (Bundle.zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) :=
    Bundle.contMDiff_zeroSection ℝ _
  have hι := (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓡 3)
    (M' := M)).comp (h0.prodMk (contMDiff_const (c := (⟨x, v⟩ : TangentBundle (𝓡 3) M))))
  refine (hF.comp hι).congr fun t => Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × M => φ p.1 p.2) (t, x) :=
    hφ.1.mdifferentiable (by simp) _
  refine ((mfderiv_prod_eq_add_apply hd (v := ((0 : ℝ), v))).trans ?_).symm
  exact (congrArg (· + _) (map_zero _)).trans (zero_add _)

/-- The flow preserves the differential of the contact form. -/
theorem extDeriv_flowDifferential (hα : IsContactForm o α) (hφ : IsReebFlow α φ) (t : ℝ) (x : M)
    (v w : EuclideanSpace ℝ (Fin 3)) : Manifold.extDeriv (𝓡 3) α (φ t x)
      ![flowDifferential φ t x v, flowDifferential φ t x w] =
        Manifold.extDeriv (𝓡 3) α x ![v, w] := by
  have h1 : Manifold.pullback (𝓡 3) (𝓡 3) (φ t) α = α := funext fun y =>
    ContinuousAlternatingMap.ext fun v => by
      have h2 : v = fun _ => v 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [h2]
      exact apply_flowDifferential hα hφ t y (v 0)
  have h3 : ContMDiff (𝓡 3) (𝓡 3) ∞ (φ t) := hφ.1.comp (contMDiff_const.prodMk contMDiff_id)
  have h2 := congrFun (Manifold.extDeriv_pullback hα.1 h3) x
  rw [h1] at h2
  refine Eq.trans ?_ (DFunLike.congr_fun h2 ![v, w]).symm
  exact congrArg (Manifold.extDeriv (𝓡 3) α (φ t x)) (funext fun i => by fin_cases i <;> rfl)

/-- A frame of area one along a trajectory. -/
theorem isFrameOn_trajectory (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (h1 : ∀ t, Manifold.extDeriv (𝓡 3) α (φ t x) ![ψ (φ t x), J (φ t x) (ψ (φ t x))] = 1) :
    IsFrameOn α ψ (range fun t => φ t x) := by
  rintro _ ⟨t, rfl⟩
  refine ⟨hψα _, fun h => ?_⟩
  have h2 := h1 t
  rw [h] at h2
  let η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α (φ t x)
  exact zero_ne_one ((η.map_coord_zero (m := ![0, J (φ t x) 0]) (0 : Fin 2) rfl).symm.trans h2)

/-- The linearised flow in a smooth frame of area one is smooth. -/
theorem contDiff_framedFlow (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hφ : IsReebFlow α φ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (h1 : ∀ t, Manifold.extDeriv (𝓡 3) α (φ t x) ![ψ (φ t x), J (φ t x) (ψ (φ t x))] = 1) :
    ContDiff ℝ ∞ (framedFlow α J ψ φ x) := by
  refine contDiff_clm_apply_iff.2 fun z => ?_
  have h0 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => φ t x :=
    hφ.1.comp (contMDiff_id.prodMk contMDiff_const)
  have h2 (t : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞
      (fun t => (⟨φ t x, ψ (φ t x)⟩ : TangentBundle (𝓡 3) M)) t :=
    (hψ _).comp t (h0 t)
  have h3 (t : ℝ) := IsSmoothEndomorphism.contMDiffAt_along hJ.1 (h2 t)
  have h4 := contMDiff_flowDifferential hφ x (frameVector J ψ x z)
  have h5 {a b : ℝ → EuclideanSpace ℝ (Fin 3)}
      (ha : ∀ t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞
        (fun t => (⟨φ t x, a t⟩ : TangentBundle (𝓡 3) M)) t)
      (hb : ∀ t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞
        (fun t => (⟨φ t x, b t⟩ : TangentBundle (𝓡 3) M)) t) :
      ContDiff ℝ ∞ fun t => (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ from
        Manifold.extDeriv (𝓡 3) α (φ t x)) ![a t, b t] := contMDiff_iff_contDiff.1 fun t =>
    hα.1.extDeriv.contMDiffAt_along (h0 t) fun i => by
      fin_cases i
      exacts [ha t, hb t]
  have h6 := (ofRealCLM.contDiff.comp (h5 h4 h3)).add
    ((ofRealCLM.contDiff.comp (h5 h2 h4)).mul (contDiff_const (c := I)))
  refine (congrArg (ContDiff ℝ ∞) (funext fun t => ?_)).mp h6
  rw [framedFlow_apply]
  exact (mk_eq_add_mul_I _ _).symm.trans (congrArg₂ Complex.mk
    ((div_one _).symm.trans (congrArg _ (h1 t).symm))
    ((div_one _).symm.trans (congrArg _ (h1 t).symm)))

omit [IsManifold (𝓡 3) ∞ M] in
theorem frameVector_one (y : M) : frameVector J ψ y 1 = ψ y := by
  refine (congrArg₂ (· + ·) (one_smul ℝ (ψ y)) (zero_smul ℝ (J y (ψ y)))).trans (add_zero (ψ y))

omit [IsManifold (𝓡 3) ∞ M] in
theorem frameVector_I (y : M) : frameVector J ψ y I = J y (ψ y) := by
  refine (congrArg₂ (· + ·) (zero_smul ℝ (ψ y)) (one_smul ℝ (J y (ψ y)))).trans
    (zero_add (J y (ψ y)))

/-- The linearised flow in a frame of area one preserves the area. -/
theorem det_framedFlow (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hφ : IsReebFlow α φ) (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (h1 : ∀ t, Manifold.extDeriv (𝓡 3) α (φ t x) ![ψ (φ t x), J (φ t x) (ψ (φ t x))] = 1) (t : ℝ) :
    (framedFlow α J ψ φ x t).det = 1 := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ (φ t x)
  have hψ := isFrameOn_trajectory hψα h1 (φ t x) ⟨t, rfl⟩
  let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := (flowDifferential φ t x).comp (frameVector J ψ x)
  have h2 : framedFlow α J ψ φ x t = (planeCoord (E := EuclideanSpace ℝ (Fin 3))
      (Manifold.extDeriv (𝓡 3) α (φ t x)) (J (φ t x)) (ψ (φ t x))).comp D :=
    ContinuousLinearMap.ext fun z => (framedFlow_apply t z).trans (frameCoord_eq ..)
  have h3 : D 1 = flowDifferential φ t x (ψ x) :=
    congrArg (flowDifferential φ t x) (frameVector_one x)
  have h4 : D I = flowDifferential φ t x (J x (ψ x)) :=
    congrArg (flowDifferential φ t x) (frameVector_I x)
  have h5 := h1 0
  rw [hφ.2.1] at h5
  rw [h2, h.det_planeCoord_comp ((hA _).symm.trans hψ.1) hψ.2, h3, h4]
  exact (congrArg₂ (· / ·) ((extDeriv_flowDifferential hα hφ t x _ _).trans h5) (h1 t)).trans
    (div_one 1)

end EmbeddedContact

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {φ : ℝ → M → M} {x : M}
  {T : ℝ}

/-- **The linearised Reeb flow in a frame** along a closed orbit of a nondegenerate form is a smooth
path of area-preserving maps of the plane that repeats itself after a period; over a period it has
no fixed vectors, and its real eigenvalues are those of the linearised return map. -/
theorem framedFlow_spec [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hφ : IsReebFlow α φ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (h1 : ∀ t, Manifold.extDeriv (𝓡 3) α (φ t x) ![ψ (φ t x), J (φ t x) (ψ (φ t x))] = 1)
    (hT : 0 < T) (hx : φ T x = x) :
    ContDiff ℝ ∞ (framedFlow α J ψ φ x) ∧ framedFlow α J ψ φ x 0 = .id ℝ ℂ ∧
      (∀ t, framedFlow α J ψ φ x (t + T) =
        (framedFlow α J ψ φ x t).comp (framedFlow α J ψ φ x T)) ∧
      (∀ t, (framedFlow α J ψ φ x t).det = 1) ∧
      (∀ v, framedFlow α J ψ φ x T v = v → v = 0) ∧
      ((∃ (v : ℂ) (r : ℝ), v ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 ∧ framedFlow α J ψ φ x T v = r • v) ↔
        ∃ (v : EuclideanSpace ℝ (Fin 3)) (r : ℝ), v ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 ∧ α x (fun _ => v) = 0 ∧
          flowDifferential φ T x v = r • v) := by
  have hF := isFrameOn_trajectory hψα h1
  have hx0 : x ∈ range fun t => φ t x := ⟨0, hφ.2.1 x⟩
  have hc (z : ℂ) : frameCoord α J ψ x (frameVector J ψ x z) = z :=
    frameCoord_frameVector hα hJ hF hx0 z
  have hv (z : ℂ) : frameVector J ψ x (framedFlow α J ψ φ x T z) =
      flowDifferential φ T x (frameVector J ψ x z) := by
    have h2 := frameVector_framedFlow hα hJ hφ hF (t := T) hx0 ⟨T, rfl⟩ z
    rwa [hx] at h2
  have hinj {z : ℂ} (hz : frameVector J ψ x z = 0) : z = 0 := by
    rw [← hc z, hz]
    exact (frameCoord_eq ..).trans (map_zero _)
  refine ⟨contDiff_framedFlow hα hJ hφ hψ h1, ContinuousLinearMap.ext fun z => ?_,
    fun t => ContinuousLinearMap.ext fun z => ?_, det_framedFlow hα hJ hφ hψα h1, fun z hz => ?_,
    ⟨?_, ?_⟩⟩
  · have h2 := frameVector_framedFlow hα hJ hφ hF (t := 0) hx0 ⟨0, rfl⟩ z
    rw [hφ.2.1, flowDifferential, show φ 0 = id from funext hφ.2.1, mfderiv_id] at h2
    exact (hc _).symm.trans ((congrArg (frameCoord α J ψ x) h2).trans (hc z))
  · have h2 := framedFlow_add hα hJ hφ hF (fun t => ⟨t, rfl⟩) t T z
    rwa [hx] at h2
  · obtain ⟨φ', hφ', h⟩ := hn
    obtain rfl : φ' = φ := funext fun t => funext fun x =>
      congrFun (Reeb.trajectory_eq hα hφ' (hφ'.2.2 x) (hφ.2.2 x) (t₀ := 0)
        ((hφ'.2.1 x).trans (hφ.2.1 x).symm)) t
    exact hinj (h x T hT.ne' hx _ (apply_frameVector hα hJ hF hx0 z) (by rw [← hv, hz]))
  · rintro ⟨z, r, hz, hr, hr', h⟩
    exact ⟨frameVector J ψ x z, r, fun h => hz (hinj h), hr, hr', apply_frameVector hα hJ hF hx0 z,
      by rw [← hv, h, map_smul]⟩
  · rintro ⟨w, r, hw, hr, hr', hwα, h⟩
    have h2 := frameVector_frameCoord hα hJ hF hx0 hwα
    refine ⟨frameCoord α J ψ x w, r, fun h0 => hw ?_, hr, hr', ?_⟩
    · rw [← h2, h0, map_zero]
    · rw [← hc (framedFlow α J ψ φ x T _), hv, h2, h, ← h2, ← map_smul, hc, hc]

end FarFloer.Taubes
