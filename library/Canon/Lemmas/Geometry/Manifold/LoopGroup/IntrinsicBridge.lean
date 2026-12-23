/-
The intrinsic gauge action read through a representation.
-/
import Canon.Geometry.Manifold.LoopGroup

/-!
# The gauge action through a representation

For a faithful unitary representation `ι` with differential `e` at one, the map of connections
induced by `e` carries the gauge action to the action through `ι`; hence the action is smooth.

## Main results

* `LoopGauge.map_rightLogDeriv`: the logarithmic derivative.
* `LoopGauge.map_gaugeAction`, `LoopGauge.contMDiff_gaugeAction`: the action.
-/

open Filter Function Topology SobolevCircle Set LieGroup LieGroup.ChartCalculus
open scoped ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

set_option maxSynthPendingDepth 3

namespace LoopGauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]
  {n : ℕ} {ι : G →* Matrix (Fin n) (Fin n) ℂ}
  {𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} {e : E ≃L[ℝ] 𝔤}
  (hι : Continuous ι) (hinj : Injective ι)
  (hu : ∀ g, ι g ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
  (he : ∀ v, (e v : Matrix (Fin n) (Fin n) ℂ) = repDeriv (E := E) ι v)

/-- The functions with values in the model space as functions with values in the Lie algebra. -/
def toLieVec (e : E ≃L[ℝ] 𝔤) (r : ℝ) : Vec E r ≃L[ℝ] Vec 𝔤 r :=
  ContinuousLinearEquiv.equivOfInverse (Vec.map (e : E →L[ℝ] 𝔤)) (Vec.map (e.symm : 𝔤 →L[ℝ] E))
    (fun a => by rw [Vec.map_map]; exact Vec.map_eq_self (fun v => by simp) a)
    (fun a => by rw [Vec.map_map]; exact Vec.map_eq_self (fun v => by simp) a)

omit [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] hs in
/-- The values of the identification. -/
@[simp] theorem toLieVec_apply (r : ℝ) (a : Vec E r) :
    toLieVec e r a = Vec.map (e : E →L[ℝ] 𝔤) a := rfl

omit [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] hs in
/-- The action on connections with values in the model space, as a smooth map. -/
theorem exists_actLie_coord (e : E ≃L[ℝ] 𝔤) (h : 1 / 2 < s) :
    ∃ F : Vec (Matrix (Fin n) (Fin n) ℂ) s × LoopConnection E s → LoopConnection E s,
      ContMDiff 𝓘(ℝ, Vec (Matrix (Fin n) (Fin n) ℂ) s × LoopConnection E s)
        𝓘(ℝ, LoopConnection E s) ∞ F ∧
      ∀ p, Vec.map (e : E →L[ℝ] 𝔤) (F p) =
        actLie (1 : ℝ) h p.1 (Vec.map (e : E →L[ℝ] 𝔤) p.2) :=
  ⟨fun p => (toLieVec e _).symm (actLie (1 : ℝ) h p.1 (toLieVec e _ p.2)),
    ((toLieVec e _).symm.contDiff.comp ((contDiff_actLie (T := (1 : ℝ)) h).comp
      (contDiff_fst.prodMk ((toLieVec e _).contDiff.comp contDiff_snd)))).contMDiff,
    fun _ => (toLieVec e _).apply_symm_apply _⟩

include hι hinj hu h𝔤 he

omit hinj h𝔤 in
/-- The derivative of a loop through the representation. -/
theorem map_rightLogDeriv (γ : SobolevLoop E G s) :
    Vec.map 𝔤.subtypeL (Vec.map (e : E →L[ℝ] 𝔤) γ.rightLogDeriv) =
      Vec.bilin (mulMap (Matrix (Fin n) (Fin n) ℂ)).flip hs.out (abs_sub_one_le hs.out)
        (Vec.map (starMap (Matrix (Fin n) (Fin n) ℂ)) (γ.comp ι (contMDiff_rep hι)))
        (Vec.deriv (1 : ℝ) (γ.comp ι (contMDiff_rep hι))) := by
  set M := Matrix (Fin n) (Fin n) ℂ
  set h1 := abs_sub_one_le hs.out
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, M) ∞ ι := contMDiff_rep hι
  set u : Vec M s := γ.comp ι (contMDiff_rep hι)
  have hs' : s - 1 ≤ s := sub_le_self s zero_le_one
  let eL : E →L[ℝ] M := 𝔤.subtypeL.comp (e : E →L[ℝ] 𝔤)
  have huu : ∀ x : AddCircle (1 : ℝ), Vec.vals hs.out u x ∈ unitary M := fun x => by
    rw [SobolevLoop.vals_comp]
    exact hu _
  have hrd : ∀ (g : G) (v : E), rightDifferential (E := E) ι g v = repDeriv (E := E) ι v * ι g :=
    fun g v => by
      have h := rightDifferential_comp_rep (E := E) (F := id) hι contDiff_id g
      simp only [id_eq, fderiv_id, ContinuousLinearMap.id_comp] at h
      rw [h]
      rfl
  have key : ∀ η : LoopConnection E s,
      Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] M)) hs.out h1
        (γ.comp (rightDifferential (E := E) ι) (contMDiff_rightDifferential hsm)) η =
      Vec.bilin (mulMap M).flip hs.out h1 u (Vec.map eL η) := fun η => by
    refine congrFun (Vec.eq_of_forall_incl (ContinuousLinearMap.continuous _)
      ((Vec.bilin (mulMap M).flip hs.out h1 u).continuous.comp (Vec.map eL).continuous) hs'
      fun c => ?_) η
    simp only [comp_apply]
    rw [← Vec.incl_map, ← Vec.incl_bilin _ hs.out h1 (abs_self_le hs.out) hs',
      ← Vec.incl_bilin _ hs.out h1 (abs_self_le hs.out) hs']
    refine congrArg _ (Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => ?_)
    simp [u, eL, hrd, he]
  have h := (SobolevLoop.existsUnique_isRightLogDeriv γ).choose_spec.1 M inferInstance
    inferInstance inferInstance ι hsm
  rw [key] at h
  have hstar := congrArg (Vec.bilin (mulMap M).flip hs.out h1 (Vec.map (starMap M) u)) h
  rw [← mul_right_mul hs.out h1, mul_star_eq_one huu, mul_right_one] at hstar
  rw [Vec.map_map]
  exact hstar

/-- **The gauge action** through the representation. -/
theorem map_gaugeAction (hAd : ∀ g v,
      (e (chartAd 𝓘(ℝ, E) g v) : Matrix (Fin n) (Fin n) ℂ) = ι g * e v * star (ι g))
    (γ : SobolevLoop E G s) (a : LoopConnection E s) :
    Vec.map (e : E →L[ℝ] 𝔤) (γ.gaugeAction a) =
      actLie (1 : ℝ) hs.out (γ.comp ι (contMDiff_rep hι)) (Vec.map (e : E →L[ℝ] 𝔤) a) := by
  set M := Matrix (Fin n) (Fin n) ℂ
  set h1 := abs_sub_one_le hs.out
  have hs' : s - 1 ≤ s := sub_le_self s zero_le_one
  set u : Vec M s := γ.comp ι (contMDiff_rep hι)
  have hr : ∀ x : AddCircle (1 : ℝ), Vec.vals hs.out u x ∈ range ι := fun x =>
    ⟨γ x, (SobolevLoop.vals_comp hs.out γ ι _ x).symm⟩
  let eL : E →L[ℝ] M := 𝔤.subtypeL.comp (e : E →L[ℝ] 𝔤)
  have key : ∀ b : LoopConnection E s, Vec.map eL
      (Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hs.out h1
        (γ.comp (adjointMap E) contMDiff_adjointMap) b) =
      Vec.bilin (mulMap M).flip hs.out h1 (Vec.map (starMap M) u)
        (Vec.bilin (mulMap M) hs.out h1 u (Vec.map eL b)) := fun b => by
    refine congrFun (Vec.eq_of_forall_incl
      ((Vec.map eL).continuous.comp (ContinuousLinearMap.continuous _))
      (((Vec.bilin (mulMap M).flip hs.out h1 (Vec.map (starMap M) u)).continuous.comp
        (Vec.bilin (mulMap M) hs.out h1 u).continuous).comp (Vec.map eL).continuous) hs'
      fun c => ?_) b
    simp only [comp_apply]
    rw [← Vec.incl_bilin _ hs.out h1 (abs_self_le hs.out) hs', ← Vec.incl_map, ← Vec.incl_map,
      ← Vec.incl_bilin _ hs.out h1 (abs_self_le hs.out) hs',
      ← Vec.incl_bilin _ hs.out h1 (abs_self_le hs.out) hs']
    refine congrArg _ (Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => ?_)
    have hA : (e (adjointMap E (γ x) (Vec.vals hs.out c x)) : M) =
        ι (γ x) * e (Vec.vals hs.out c x) * star (ι (γ x)) := by
      rw [adjointMap, ← chartAd_eq_adjointRep]
      exact hAd _ _
    simp [u, eL, hA]
  refine Function.LeftInverse.injective
    (g := Vec.map (WittenVolume.proj 𝔤)) (f := Vec.map (s := s - 1) 𝔤.subtypeL) (fun w => by
      rw [Vec.map_map]
      exact Vec.map_eq_self (fun Y => WittenVolume.proj_apply 𝔤 Y) w) ?_
  rw [map_subtype_actLie hι hinj hu h𝔤 hr]
  show Vec.map 𝔤.subtypeL (Vec.map (e : E →L[ℝ] 𝔤)
    (Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hs.out h1
      (γ.comp (adjointMap E) contMDiff_adjointMap) a - γ.rightLogDeriv)) = _
  rw [map_sub, map_sub, map_rightLogDeriv hι hu he, act, map_sub, Vec.map_map, Vec.map_map]
  exact congrArg (· - _) (key a)

variable (hAd : ∀ g v,
  (e (chartAd 𝓘(ℝ, E) g v) : Matrix (Fin n) (Fin n) ℂ) = ι g * e v * star (ι g))
include hAd

/-- The gauge action is smooth. -/
theorem contMDiff_gaugeAction :
    ContMDiff (𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, LoopConnection E s)) 𝓘(ℝ, LoopConnection E s) ∞
      fun p : SobolevLoop E G s × LoopConnection E s => p.1.gaugeAction p.2 := by
  obtain ⟨F, hF, hFe⟩ := exists_actLie_coord (s := s) (n := n) e hs.out
  obtain ⟨C, hC, hCe⟩ : ∃ C : SobolevLoop E G s → Vec (Matrix (Fin n) (Fin n) ℂ) s,
      ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, Vec (Matrix (Fin n) (Fin n) ℂ) s) ∞ C ∧
        ∀ γ, C γ = γ.comp ι (contMDiff_rep hι) :=
    ⟨_, SobolevLoop.contMDiff_comp (contMDiff_rep hι), fun _ => rfl⟩
  refine (hF.comp ((hC.comp contMDiff_fst).prodMk_space contMDiff_snd)).congr fun p => ?_
  refine (toLieVec e _).injective ?_
  rw [toLieVec_apply, toLieVec_apply, map_gaugeAction hι hinj hu h𝔤 he hAd, ← hCe, comp_apply,
    hFe, comp_apply]

end LoopGauge
