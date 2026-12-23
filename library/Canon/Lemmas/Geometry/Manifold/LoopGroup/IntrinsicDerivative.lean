/-
The logarithmic derivative and the velocity of a Sobolev loop, without coordinates.
-/
import Canon.Geometry.Manifold.LoopGroup.BanachLie
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Dictionary
import Canon.Lemmas.Geometry.Manifold.LoopGroup.LieAction
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.MaurerCartanChart

/-!
# Derivatives of Sobolev loops

The right logarithmic derivative `γ' γ⁻¹` of a loop of class `H^s` is the connection of class
`H^(s-1)` that satisfies the chain rule with every smooth function on the group; the velocity of a
curve of loops at the unit is the function of class `H^s` of the velocities of the values.

## Main definitions

* `LieGroup.rightDifferential`: the differential of a function, moved to the Lie algebra.
* `LieGroup.SobolevLoop.IsRightLogDeriv`: the chain rule.

## Main results

* `LieGroup.contMDiff_rightDifferential`, `LieGroup.contMDiff_adjointMap`: smoothness.
* `LieGroup.SobolevLoop.existsUnique_isRightLogDeriv`: the logarithmic derivative.
* `LieGroup.SobolevLoop.existsUnique_velocity`: the velocity.
-/

open Set Function SobolevCircle LoopGauge
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

set_option maxSynthPendingDepth 3

namespace LieGroup

open ChartCalculus

section Group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]

/-- The differential of `f` at `g`, as a linear map of the Lie algebra through the right
translation by `g`. -/
def rightDifferential {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : G → V) (g : G) :
    E →L[ℝ] V :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (fun h : G => f (h * g)) 1

variable (E) in
/-- The adjoint action as a map to the linear maps of the model space. -/
def adjointMap (g : G) : E →L[ℝ] E :=
  adjointRep 𝓘(ℝ, E) g

variable [LieGroup 𝓘(ℝ, E) ∞ G] [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {φ : G →* A}

/-- The differential at one of a representation. -/
theorem hasMFDerivAt_rep_one (hφ : Continuous φ) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, A) φ 1
      (show TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, A) (φ 1) from
        (repDeriv (E := E) φ : E →L[ℝ] A)) :=
  ⟨hφ.continuousAt, (hasFDerivAt_rep_param hφ).hasFDerivWithinAt⟩

/-- A function through a representation, differentiated along the right translations. -/
theorem rightDifferential_comp_rep (hφ : Continuous φ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : A → V} (hF : ContDiff ℝ ∞ F) (g : G) :
    rightDifferential (E := E) (fun h => F (φ h)) g =
      (fderiv ℝ F (φ g)).comp (((ContinuousLinearMap.mul ℝ A).flip (φ g)).comp
        (repDeriv (E := E) φ)) := by
  have h1 : (fun h : G => F (φ (h * g))) =
      F ∘ ((ContinuousLinearMap.mul ℝ A).flip (φ g)) ∘ φ := funext fun h => by simp
  have hR : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, A) ((ContinuousLinearMap.mul ℝ A).flip (φ g) ∘ φ) 1
      (((ContinuousLinearMap.mul ℝ A).flip (φ g)).comp (repDeriv (E := E) φ)) :=
    ((ContinuousLinearMap.mul ℝ A).flip (φ g)).hasFDerivAt.hasMFDerivAt.comp 1
      (hasMFDerivAt_rep_one hφ)
  have he : ((ContinuousLinearMap.mul ℝ A).flip (φ g) ∘ φ) 1 = φ g := by simp
  have hFd : HasMFDerivAt 𝓘(ℝ, A) 𝓘(ℝ, V) F
      (((ContinuousLinearMap.mul ℝ A).flip (φ g) ∘ φ) 1) (fderiv ℝ F (φ g)) := by
    rw [he]
    exact (hF.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt
  rw [rightDifferential, h1]
  exact (hFd.comp 1 hR).mfderiv

/-- The differential moved to the Lie algebra depends smoothly on the point. -/
theorem contMDiff_rightDifferential {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : G → V} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] V) ∞ (rightDifferential (E := E) f) := by
  obtain ⟨n, ι, -, -, hι, hinj, -, -, hsm, himm, -, -⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  obtain ⟨F, hF, hFf⟩ := Manifold.exists_contDiff_factor hsm (hι.isClosedEmbedding hinj) himm hf
  have hK : ContDiff ℝ ∞ fun x : Matrix (Fin n) (Fin n) ℂ =>
      (fderiv ℝ F x).comp (((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)).flip x).comp
        (repDeriv (E := E) ι)) :=
    (hF.fderiv_right (m := ∞) le_rfl).clm_comp
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)).flip.contDiff.clm_comp
        contDiff_const)
  refine (hK.contMDiff.comp hsm).congr fun g => ?_
  rw [show f = fun h => F (ι h) from funext fun h => (hFf h).symm]
  exact rightDifferential_comp_rep hι hF g

/-- The adjoint action depends smoothly on the element. -/
theorem contMDiff_adjointMap : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ (adjointMap E (G := G)) := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, -, -, hsm, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  have hK : ContDiff ℝ ∞ fun x : Matrix (Fin n) (Fin n) ℂ =>
      ((e.symm : 𝔤 →L[ℝ] E).comp (WittenVolume.proj 𝔤)).comp
        (((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) x).comp
          (((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)).flip (star x)).comp
            (repDeriv (E := E) ι))) :=
    contDiff_const.clm_comp ((ContinuousLinearMap.mul ℝ _).contDiff.clm_comp
      (((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)).flip.contDiff.comp
        (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).contDiff).clm_comp contDiff_const))
  refine (hK.contMDiff.comp hsm).congr fun g => ContinuousLinearMap.ext fun v => ?_
  have hg : (e (adjointMap E g v) : Matrix (Fin n) (Fin n) ℂ) = ι g * e v * star (ι g) := by
    rw [adjointMap, ← chartAd_eq_adjointRep]
    exact hAd g v
  show adjointMap E g v = e.symm (WittenVolume.proj 𝔤
    (ι g * (repDeriv (E := E) ι v * star (ι g))))
  rw [← he, ← mul_assoc, ← hg, WittenVolume.proj_apply, ContinuousLinearEquiv.symm_apply_apply]

end Group

namespace SobolevLoop

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- The connection `η` is the derivative `γ' γ⁻¹` of the loop: for every smooth function `f` with
values in a vector space the derivative of `f ∘ γ` is `η` put into the differential of `f`. -/
def IsRightLogDeriv (γ : SobolevLoop E G s) (η : LoopConnection E s) : Prop :=
  ∀ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (f : G → V) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f),
    Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] V)) hs.out (abs_sub_one_le hs.out)
      (γ.comp (rightDifferential (E := E) f) (contMDiff_rightDifferential hf)) η =
        Vec.deriv (1 : ℝ) (γ.comp f hf)

/-- **The logarithmic derivative.** -/
theorem existsUnique_isRightLogDeriv (γ : SobolevLoop E G s) : ∃! η, IsRightLogDeriv γ η := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, hsm, himm, he, -⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  set h1 := abs_sub_one_le hs.out
  let M := Matrix (Fin n) (Fin n) ℂ
  let eL : E →L[ℝ] M := 𝔤.subtypeL.comp (e : E →L[ℝ] 𝔤)
  let u : Vec M s := γ.comp ι hsm
  have hur : ∀ x : AddCircle (1 : ℝ), Vec.vals hs.out u x ∈ range ι := fun x =>
    ⟨γ x, (vals_comp hs.out γ ι hsm x).symm⟩
  have huu : ∀ x : AddCircle (1 : ℝ), Vec.vals hs.out u x ∈ unitary M := fun x => by
    obtain ⟨g, hg⟩ := hur x
    exact hg ▸ hu g
  let z : Vec M (s - 1) :=
    Vec.bilin (mulMap M).flip hs.out h1 (Vec.map (starMap M) u) (Vec.deriv (1 : ℝ) u)
  let η : LoopConnection E s :=
    Vec.map ((e.symm : 𝔤 →L[ℝ] E).comp (WittenVolume.proj 𝔤)) z
  have hz : Vec.map eL η = z := by
    have h := map_subtype_proj_act hι hinj hu h𝔤 hur (0 : Vec 𝔤 (s - 1))
    have hact : act (1 : ℝ) hs.out u (Vec.map 𝔤.subtypeL 0) = -z := by
      simp [act, z]
    rw [hact, map_neg, map_neg, neg_inj, Vec.map_map] at h
    refine Eq.trans ?_ h
    rw [Vec.map_map]
    refine congrArg (fun L => Vec.map L z) (ContinuousLinearMap.ext fun v => ?_)
    simp [eL]
  -- the chain rule for `f = F ∘ ι`
  have hchain : ∀ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (f : G → V) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f),
      ∃ (F : M → V) (hF : ContDiff ℝ ∞ F),
        Vec.deriv (1 : ℝ) (γ.comp f hf) =
            Vec.bilin (ContinuousLinearMap.id ℝ (M →L[ℝ] V)) hs.out h1
              (Vec.compMap (T := (1 : ℝ)) hs.out
                (show ContDiff ℝ ∞ (fderiv ℝ F) from hF.fderiv_right (m := ∞) le_rfl) u)
              (Vec.deriv (1 : ℝ) u) ∧
          ∀ η' : LoopConnection E s, Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] V)) hs.out h1
              (γ.comp (rightDifferential (E := E) f) (contMDiff_rightDifferential hf)) η' =
            Vec.bilin (ContinuousLinearMap.id ℝ (M →L[ℝ] V)) hs.out h1
              (Vec.compMap (T := (1 : ℝ)) hs.out
                (show ContDiff ℝ ∞ (fderiv ℝ F) from hF.fderiv_right (m := ∞) le_rfl) u)
              (Vec.bilin (mulMap M).flip hs.out h1 u (Vec.map eL η')) := by
    intro V _ _ _ f hf
    obtain ⟨F, hF, hFf⟩ := Manifold.exists_contDiff_factor hsm (hι.isClosedEmbedding hinj) himm hf
    have hcomp : γ.comp f hf = Vec.compMap (T := (1 : ℝ)) hs.out hF u :=
      Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp [u, hFf]
    refine ⟨F, hF, by rw [hcomp, Vec.deriv_compMap hs.out h1 hF], fun η' => ?_⟩
    have hts : s - 1 ≤ s := sub_le_self s zero_le_one
    refine congrFun (Vec.eq_of_forall_incl (ContinuousLinearMap.continuous _)
      (((Vec.bilin (ContinuousLinearMap.id ℝ (M →L[ℝ] V)) hs.out h1 _).continuous.comp
        (Vec.bilin (mulMap M).flip hs.out h1 u).continuous).comp (Vec.map eL).continuous) hts
      fun c => ?_) η'
    simp only [comp_apply]
    rw [← Vec.incl_map, ← Vec.incl_bilin _ hs.out h1 (abs_self_le hs.out) hts,
      ← Vec.incl_bilin _ hs.out h1 (abs_self_le hs.out) hts,
      ← Vec.incl_bilin _ hs.out h1 (abs_self_le hs.out) hts]
    refine congrArg _ (Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => ?_)
    have hd : rightDifferential (E := E) f (γ x) =
        rightDifferential (E := E) (fun h => F (ι h)) (γ x) := by
      rw [show f = fun h => F (ι h) from funext fun h => (hFf h).symm]
    simp [u, eL, hd, rightDifferential_comp_rep hι hF, he]
  refine ⟨η, fun V _ _ _ f hf => ?_, fun η' hη' => ?_⟩
  · obtain ⟨F, hF, hd, hb⟩ := hchain V _ _ _ f hf
    rw [hb η, hd, hz]
    congr 1
    rw [show z = Vec.bilin (mulMap M).flip hs.out h1 (Vec.map (starMap M) u)
      (Vec.deriv (1 : ℝ) u) from rfl, ← mul_right_mul hs.out h1, star_mul_eq_one huu,
      mul_right_one]
  · -- apply the chain rule to `ι` itself
    have hkey : ∀ (f : G → M) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, M) ∞ f), f = ι →
        ∀ η'' : LoopConnection E s, Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] M)) hs.out h1
          (γ.comp (rightDifferential (E := E) f) (contMDiff_rightDifferential hf)) η'' =
            Vec.bilin (mulMap M).flip hs.out h1 u (Vec.map eL η'') := by
      intro f hf hfι η''
      have hts : s - 1 ≤ s := sub_le_self s zero_le_one
      refine congrFun (Vec.eq_of_forall_incl (ContinuousLinearMap.continuous _)
        ((Vec.bilin (mulMap M).flip hs.out h1 u).continuous.comp (Vec.map eL).continuous) hts
        fun c => ?_) η''
      simp only [comp_apply]
      rw [← Vec.incl_map, ← Vec.incl_bilin _ hs.out h1 (abs_self_le hs.out) hts,
        ← Vec.incl_bilin _ hs.out h1 (abs_self_le hs.out) hts]
      refine congrArg _ (Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => ?_)
      have h2 := rightDifferential_comp_rep (E := E) (F := id) hι contDiff_id (γ x)
      simp only [id_eq] at h2
      subst hfι
      simp [u, eL, h2, he]
    have h' := hη' M inferInstance inferInstance inferInstance ι hsm
    rw [hkey ι hsm rfl η'] at h'
    have hstar := congrArg (Vec.bilin (mulMap M).flip hs.out h1 (Vec.map (starMap M) u)) h'
    rw [← mul_right_mul hs.out h1, mul_star_eq_one huu, mul_right_one] at hstar
    have hzz : Vec.map eL η' = Vec.map eL η := hstar.trans hz.symm
    have hleft : ∀ c : LoopConnection E s,
        Vec.map ((e.symm : 𝔤 →L[ℝ] E).comp (WittenVolume.proj 𝔤)) (Vec.map eL c) = c := fun c => by
      rw [Vec.map_map]
      exact Vec.map_eq_self (fun v => by simp [eL, WittenVolume.proj_apply]) c
    rw [← hleft η', hzz, hleft]

/-- Composition with a smooth function is a smooth map of loops. -/
theorem contMDiff_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : G → V} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f) :
    ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, Vec V s) ∞ fun γ : SobolevLoop E G s => γ.comp f hf := by
  have hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin (Module.finrank ℝ V) → ℝ) ∞ (Vec.coordEquiv V ∘ f) :=
    (Vec.coordEquiv V).contDiff.contMDiff.comp hf
  refine ((Vec.map (s := s) ((Vec.coordEquiv V).symm :
      (Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] V)).contMDiff.comp
    (contMDiff_iff_forall_comp.1 contMDiff_id _ _ hf')).congr fun γ => ?_
  exact Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp

/-- Evaluation is smooth. -/
theorem contMDiff_evalHom (x : AddCircle (1 : ℝ)) :
    ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) ∞ (evalHom (E := E) (G := G) (s := s) x) := by
  obtain ⟨c⟩ := nonempty_ambientCoordinates 𝓘(ℝ, E) G
  refine Manifold.contMDiff_of_comp_embedding c.contMDiff_e c.isClosedEmbedding_e.isEmbedding
    c.injective_mfderiv_e ?_
  have h := ((ContinuousMap.evalCLM ℝ x).comp (Vec.vals hs.out)).contMDiff.comp
    (contMDiff_comp (E := E) (G := G) (s := s) c.contMDiff_e)
  exact h.congr fun γ => (vals_comp hs.out γ c.e c.contMDiff_e x).symm

/-- **The velocity** of a curve of loops at the unit. -/
theorem existsUnique_velocity :
    ∃! L : TangentSpace 𝓘(ℝ, LoopAlgebra E s) (1 : SobolevLoop E G s) →L[ℝ] LoopAlgebra E s,
      ∀ X (x : AddCircle (1 : ℝ)), Vec.vals hs.out (L X) x =
        mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (evalHom (E := E) (G := G) x) 1 X := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, -, -, hsm, -, he, -⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  let Q : Matrix (Fin n) (Fin n) ℂ →L[ℝ] E :=
    (e.symm : 𝔤 →L[ℝ] E).comp (WittenVolume.proj 𝔤)
  let p : G → E := fun g => Q (ι g)
  have hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p := Q.contMDiff.comp hsm
  have hp1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) p 1 (ContinuousLinearMap.id ℝ E) := by
    have h := Q.hasFDerivAt.hasMFDerivAt.comp 1 (hasMFDerivAt_rep_one (E := E) hι)
    refine h.congr_mfderiv (ContinuousLinearMap.ext fun v : E => ?_)
    show Q (repDeriv (E := E) ι v) = v
    rw [← he]
    exact (congrArg e.symm (WittenVolume.proj_apply 𝔤 _)).trans (e.symm_apply_apply v)
  let C : SobolevLoop E G s → LoopAlgebra E s := fun γ => γ.comp p hp
  have hC := (contMDiff_comp (s := s) hp (1 : SobolevLoop E G s)).mdifferentiableAt (by simp)
  have key : ∀ X (x : AddCircle (1 : ℝ)),
      Vec.vals hs.out (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) C 1 X) x =
        mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (evalHom (E := E) (G := G) x) 1 X := fun X x => by
    let ev : LoopAlgebra E s →L[ℝ] E :=
      (ContinuousMap.evalCLM ℝ x).comp (Vec.vals hs.out)
    have h1 : HasMFDerivAt 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (ev ∘ C) 1
        (ev.comp (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) C 1)) :=
      ev.hasFDerivAt.hasMFDerivAt.comp 1 hC.hasMFDerivAt
    have he1 : evalHom (E := E) (G := G) (s := s) x 1 = 1 := map_one _
    have hev := (contMDiff_evalHom (E := E) (G := G) (s := s) x 1).mdifferentiableAt (by simp)
    have h2 : HasMFDerivAt 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (p ∘ evalHom (E := E) (G := G) x) 1
        ((ContinuousLinearMap.id ℝ E).comp
          (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (evalHom (E := E) (G := G) x) 1)) :=
      HasMFDerivAt.comp 1 (by rw [he1]; exact hp1) hev.hasMFDerivAt
    have heq : (ev ∘ C) = p ∘ evalHom (E := E) (G := G) (s := s) x := funext fun γ => by
      simp [ev, C]
    rw [heq] at h1
    exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) X
  exact ⟨_, key, fun L hL => ContinuousLinearMap.ext fun X =>
    Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => (hL X x).trans (key X x).symm⟩

end SobolevLoop

end LieGroup
