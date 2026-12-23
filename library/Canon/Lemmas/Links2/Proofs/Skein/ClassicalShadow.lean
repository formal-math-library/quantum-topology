import Canon.Lemmas.Links2.Proofs.Skein.CurveClass
import Canon.Lemmas.Links2.Proofs.Surface.VelocityLift
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Skein.Spin.SpinExistence
import Canon.Other.Proofs.Skein.ClassicalShadow
import Canon.Skein.ClassicalShadow

/-!
# Classical shadows of representations of the skein algebra

Two versions of the classical shadow of a representation of the Kauffman bracket skein algebra of
an oriented surface are compared.  One speaks of links of `F × (0, 1)` given by curves with vector
fields and of simple closed curves of period one, which may touch the boundary; the other of bands
in `F × ℝ` and of injective regular maps of the circle to the interior.  Under the isomorphism of
the two skein algebras the classical shadows of a representation are the same, on every surface,
with or without boundary and corners.

## Main results

* `Published2.Links.SkeinAlgebra.exists_interior`: curves are pushed into the interior.
* `Published2.Links.SkeinAlgebra.isClassicalShadow_iff`: the classical shadows.
-/

open Function Set Manifold
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.Links.SkeinAlgebra

open Skein SkeinBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The velocity of a curve run through at another speed. -/
theorem mfderiv_comp_mul {f : ℝ → F} (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ f) (a t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => f (a * t)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) I f (a * t) (a : ℝ) := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => a * t) t (a • ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).const_smul a).hasMFDerivAt
  have e := (((hf.mdifferentiableAt (by simp)).hasMFDerivAt (x := a * t)).comp t h).mfderiv
  refine (congrArg (fun L => L (1 : ℝ)) e).trans ?_
  show mfderiv 𝓘(ℝ, ℝ) I f (a * t) (a • (1 : ℝ)) = _
  rw [smul_eq_mul, mul_one]

/-- A regular curve stays regular at another speed. -/
theorem mfderiv_comp_mul_ne_zero {f : ℝ → F} (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ f) {a : ℝ} (ha : a ≠ 0)
    (t : ℝ) (h : mfderiv 𝓘(ℝ, ℝ) I f (a * t) ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => f (a * t)) t (1 : ℝ) ≠ 0 := by
  rw [mfderiv_comp_mul hf]
  have key (L : ℝ →L[ℝ] E) (h0 : L a = 0) : L = 0 := by
    refine ContinuousLinearMap.ext_ring ((smul_eq_zero.1 ?_).resolve_left ha)
    rw [← L.map_smul, smul_eq_mul, mul_one, h0]
  exact fun h0 => h (key _ h0)

/-- The curve of period one that runs once round an injective regular map of the circle. -/
def curveOfCircle (c : C(Circle, F)) (hinj : Injective c)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => c (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => c (Circle.exp t)) t ≠ 0) :
    Canon.SimpleClosedCurve I F where
  toFun t := c (Circle.exp (2 * π * t))
  contMDiff_toFun := hsm.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * π * t).contMDiff
  periodic t := by simp [mul_add, Circle.exp_add]
  injective_mod s t h := by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hinj h)
    refine ⟨-n, ?_⟩
    have := Real.pi_pos
    push_cast
    nlinarith
  immersion t := mfderiv_comp_mul_ne_zero hsm Real.two_pi_pos.ne' t (hreg _)

/-- Every turn of the circle is an angle. -/
theorem exists_exp_eq (z : Circle) : ∃ t : ℝ, Circle.exp (2 * π * t) = z := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  exact ⟨a / (2 * π), congrArg Circle.exp (mul_div_cancel₀ a Real.two_pi_pos.ne')⟩

/-- A simple closed curve as a map of the circle. -/
def circleMap (γ : Canon.SimpleClosedCurve I F) : C(Circle, F) :=
  ⟨Surface.onCircle γ, (Surface.contMDiff_onCircle γ).continuous⟩

/-- The points of a curve in the interior are interior points. -/
theorem isInteriorPoint_circleMap {γ : Canon.SimpleClosedCurve I F}
    (hγ : ∀ t, I.IsInteriorPoint (γ t)) (z : Circle) : I.IsInteriorPoint (circleMap γ z) := by
  obtain ⟨t, rfl⟩ := exists_exp_eq z
  exact (congrArg I.IsInteriorPoint (Surface.onCircle_exp γ t)).mpr (hγ t)

/-- The curve that runs once round a map of the circle is this map. -/
theorem onCircle_curveOfCircle {K : C(Circle, F)} (hinj : Function.Injective K)
    (hK : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => K (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => K (Circle.exp t)) t ≠ 0) :
    Surface.onCircle (curveOfCircle K hinj hK hreg) = K := funext fun z => by
  obtain ⟨t, rfl⟩ := exists_exp_eq z
  exact Surface.onCircle_exp _ t

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F]

/-- Every simple closed curve of a surface can be pushed into the interior.  This keeps its class in
the skein algebra and the elements of the fundamental groups that it and its velocity represent. -/
theorem exists_interior (γ : Canon.SimpleClosedCurve I F) :
    ∃ δ : Canon.SimpleClosedCurve I F, (∀ t, I.IsInteriorPoint (δ t)) ∧
      (∀ (o : Manifold.Orientation I F) (A : ℂˣ),
        curveClass o ℂ A γ.range = curveClass o ℂ A δ.range) ∧
      (∀ {x : F} {g : FundamentalGroup F x}, Canon.LoopRepresents γ g → Canon.LoopRepresents δ g) ∧
      ∀ {v : PuncturedTangentBundle I F} {g : FundamentalGroup (PuncturedTangentBundle I F) v},
        Canon.LoopRepresents γ.velocityLift g → Canon.LoopRepresents δ.velocityLift g := by
  let K := curvesLink (fun _ : Fin 1 => γ) fun i j h => absurd (Subsingleton.elim i j) h
  have hK : K.carrier = γ.range := (carrier_curvesLink _ _).trans (iUnion_const _)
  obtain ⟨Φ, hΦ⟩ := exists_isInwardPush_link K
  have h1 := hΦ.2.2.1 1 (right_mem_Icc.2 zero_le_one)
  let u : ℝ → ℝ := fun s => projIcc (0 : ℝ) 1 zero_le_one s
  have hu : Continuous u := continuous_subtype_val.comp continuous_projIcc
  have u0 : u 0 = 0 := congrArg Subtype.val (projIcc_left _)
  have u1 : u 1 = 1 := congrArg Subtype.val (projIcc_right _)
  refine ⟨γ.map (hΦ.contMDiff_apply 1) h1.1 h1.2.1,
    fun t => hΦ.isInteriorPoint_one (hK ▸ ⟨t, rfl⟩), fun o A => ?_, fun {x g} h => ?_,
    fun {v g} h => ?_⟩
  · rw [Canon.SimpleClosedCurve.range_map, ← hK]
    exact curveClass_eq_curveClass_image o ℂ A K hΦ
  · let G : C(ℝ × ℝ, F) := ⟨fun p => Φ (u p.1) (γ p.2), hΦ.1.continuous.comp
      ((hu.comp continuous_fst).prodMk (γ.contMDiff_toFun.continuous.comp continuous_snd))⟩
    have g0 : (fun t => G (0, t)) = γ := funext fun t => by
      show Φ (u 0) (γ t) = γ t
      rw [u0, hΦ.2.1]
    have g1 : (fun t => G (1, t)) = fun t => Φ 1 (γ t) := funext fun t => by
      show Φ (u 1) (γ t) = Φ 1 (γ t)
      rw [u1]
    rw [← g0] at h
    show Canon.LoopRepresents (fun t => Φ 1 (γ t)) g
    exact g1 ▸ h.of_homotopy fun s t => congrArg (Φ _) (γ.periodic t)
  · obtain ⟨hc, hp⟩ := Canon.Skein.contMDiff_velocityLift γ
    let G : C(ℝ × ℝ, PuncturedTangentBundle I F) :=
      ⟨fun p => ⟨tangentMap I I (Φ (u p.1)) (γ.velocityLift p.2).1, fun h =>
        (γ.velocityLift p.2).2 ((hΦ.2.2.1 (u p.1) (Subtype.mem _)).2.1 _
          (h.trans (map_zero _).symm))⟩,
      ((continuous_tangentMap_family hΦ.1).comp ((hu.comp continuous_fst).prodMk
        (hc.continuous.comp continuous_snd))).subtype_mk _⟩
    have g0 : (fun t => G (0, t)) = γ.velocityLift := funext fun t => Subtype.ext <| by
      show tangentMap I I (Φ (u 0)) (γ.velocityLift t).1 = _
      rw [u0, funext hΦ.2.1]
      exact congrFun tangentMap_id _
    have g1 : (fun t => G (1, t)) =
        (γ.map (hΦ.contMDiff_apply 1) h1.1 h1.2.1).velocityLift := funext fun t => Subtype.ext <| by
      show tangentMap I I (Φ (u 1)) (γ.velocityLift t).1 = _
      rw [u1]
      exact congrArg (Bundle.TotalSpace.mk _) (DFunLike.congr_fun (mfderiv_comp t
        ((hΦ.contMDiff_apply 1).mdifferentiableAt (by simp))
        (γ.contMDiff_toFun.mdifferentiableAt (by simp))) (1 : ℝ)).symm
    rw [← g0] at h
    exact g1 ▸ h.of_homotopy fun s t =>
      Subtype.ext (congrArg (fun v => tangentMap I I (Φ (u s)) v.1) (hp t))

/-- **The two notions of a classical shadow agree.** -/
theorem isClassicalShadow_iff [SecondCountableTopology F] [PathConnectedSpace F]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I F) (A : ℂˣ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V) {x₀ : F}
    (r : CharacterVariety.characterSet (FundamentalGroup F x₀)) :
    Canon.SkeinAlgebra.IsClassicalShadow (ρ.comp (algebraEquiv o hE ℂ A).toAlgHom) r ↔
      Skein.IsClassicalShadow o A ρ r := by
  constructor
  · intro h
    refine ⟨hE, inferInstance, fun c hinj hsm hreg _ g hg => ?_⟩
    have e := h (curveOfCircle c hinj hsm hreg) g
      ((Topology.loopRepresents_iff_representsLoop fun _ => rfl).2 hg)
    rw [← onCircle_curveOfCircle hinj hsm hreg, Surface.range_onCircle,
      ← algebraEquiv_skein o hE ℂ A]
    exact e
  · rintro ⟨-, -, h⟩ γ g hg
    obtain ⟨δ, hint, hclass, hδ, -⟩ := exists_interior γ
    have e := h (circleMap δ) (Surface.injective_onCircle δ) (Surface.contMDiff_onCircle_exp δ)
      (Surface.mfderiv_onCircle_exp_ne_zero δ) (isInteriorPoint_circleMap hint) g
      ((Topology.loopRepresents_iff_representsLoop (Surface.onCircle_exp δ)).1 (hδ hg))
    rw [show range (circleMap δ) = δ.range from Surface.range_onCircle δ, ← hclass,
      ← algebraEquiv_skein o hE ℂ A γ] at e
    exact e

end Published2.Links.SkeinAlgebra

end
