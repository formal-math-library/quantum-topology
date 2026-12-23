/-
Second homology off the core of a tube about a sphere, and across an exchange.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyProducts
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Topology.LowSpheres

/-!
# Second homology and tubes

The classes off the core of a sphere tube are those whose boundary in the tube without its core
vanishes.  Across an
exchange with a circle tube the second homology of the complement maps onto that of the surgered
manifold, with kernel the classes of the pushed core.

## Main definitions

* `HandleCalculus.Wall.classesOff`: the classes carried by the complement of a closed set.

## Main results

* `HandleCalculus.Wall.IsSphereTube.bd_eq_zero_iff`: the classes off the core.
* `HandleCalculus.Wall.IsExchange.exists_homology`: second homology across an exchange.
-/

open Set Function Topology Metric CategoryTheory AlgebraicTopology SingularHomology Manifold
open Manifold.CircleSurgery (circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The coefficient module. -/
private abbrev Zc : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The inclusion of a subset. -/
def inclOf (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The classes carried by the complement of a set. -/
def classesOff (K : Set X) : Submodule ℤ (H₂ X) := LinearMap.range (push₂ (inclOf Kᶜ))

/-- A homeomorphism carries the classes off a set to those off its image. -/
theorem classesOff_image (e : X ≃ₜ Y) (K : Set X) :
    classesOff (e '' K) = (classesOff K).map (push₂ (e : C(X, Y))) := by
  let f : C(↥Kᶜ, ↥(e '' K)ᶜ) :=
    ⟨fun x => ⟨e x, fun h => x.2 ((e.injective.mem_set_image).1 h)⟩, by fun_prop⟩
  let g : C(↥(e '' K)ᶜ, ↥Kᶜ) :=
    ⟨fun y => ⟨e.symm y, fun h => y.2 ⟨_, h, e.apply_symm_apply _⟩⟩, by fun_prop⟩
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨_, ⟨push₂ g u, rfl⟩, ?_⟩
    rw [push₂_comp, push₂_comp]
    exact LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun y => e.apply_symm_apply _)) u
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨push₂ f u, ?_⟩
    rw [push₂_comp, push₂_comp]
    rfl

variable {M Z : ClosedFour} {F : SphereModel → M.carrier} {T : CircleModel → Z.carrier}
  {h : Z.carrier → M.carrier}

/-- A sphere tube is an open embedding. -/
theorem IsSphereTube.isOpenEmbedding (hF : IsSphereTube M F) : IsOpenEmbedding F :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap hF.isLocalDiffeomorph.contMDiff.continuous
    hF.injective hF.isLocalDiffeomorph.isOpenMap

/-- A circle tube is an open embedding. -/
theorem IsCircleTube.isOpenEmbedding (hT : IsCircleTube Z T) : IsOpenEmbedding T :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap hT.isLocalDiffeomorph.contMDiff.continuous
    hT.injective hT.isLocalDiffeomorph.isOpenMap

/-- A parallel of the core of a sphere tube, off the core. -/
def IsSphereTube.parallel (hF : IsSphereTube M F) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    C(S2, ↥(sphereCore F)ᶜ) :=
  ⟨fun s => ⟨F (s, v), fun hc => hv (hF.mem_core_iff.1 hc)⟩,
    (hF.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩

/-- The classes of a sphere tube are classes off its core. -/
theorem IsSphereTube.push₂_range_mem (hF : IsSphereTube M F) (x : H₂ ↥(range F)) :
    push₂ (inclOf (range F)) x ∈ classesOff (sphereCore F) := by
  let e : SphereModel ≃ₜ ↥(range F) := hF.isOpenEmbedding.isEmbedding.toHomeomorph
  let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hw : w ≠ 0 := by simp [w]
  refine ⟨push₂ ((hF.parallel hw).comp ⟨fun b => (e.symm b).1, by fun_prop⟩) x, ?_⟩
  rw [push₂_comp]
  refine LinearMap.congr_fun (push₂_congr (ContinuousMap.Homotopic.symm
    ⟨⟨⟨fun q : unitInterval × ↥(range F) =>
      F ((e.symm q.2).1, (1 - (q.1 : ℝ)) • (e.symm q.2).2 + (q.1 : ℝ) • w),
      hF.isOpenEmbedding.continuous.comp (by fun_prop)⟩, fun b => ?_, fun b => ?_⟩⟩)) x
  · have hb : F (e.symm b) = b := congrArg Subtype.val (e.apply_symm_apply b)
    simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact hb
  · simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    rfl

/-- The complement of the core of a sphere tube and the tube cover the manifold. -/
theorem IsSphereTube.isCoverSquare (hF : IsSphereTube M F) :
    IsCoverSquare ((sphereCore F)ᶜ ∩ range F) (sphereCore F)ᶜ (range F) univ :=
  ⟨hF.isClosed_core.isOpen_compl, hF.isOpenEmbedding.isOpen_range, rfl, eq_univ_of_forall fun y =>
    (em (y ∈ sphereCore F)).symm.imp id fun h => image_subset_range _ _ h⟩

/-- The tube without its core is the product of the sphere with the punctured plane. -/
theorem IsSphereTube.exists_meetHomeomorph (hF : IsSphereTube M F) :
    ∃ eQ : S2 × ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ≃ₜ ↥((sphereCore F)ᶜ ∩ range F),
      ∀ q, (eQ q : M.carrier) = F (q.1, (q.2 : EuclideanSpace ℝ (Fin 2))) := by
  have hr : range (fun q : S2 × ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) =>
      F (q.1, (q.2 : EuclideanSpace ℝ (Fin 2)))) = (sphereCore F)ᶜ ∩ range F := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨fun hc => q.2.2 (hF.mem_core_iff.1 hc), _, rfl⟩
    · rintro ⟨hc, ⟨s, v⟩, rfl⟩
      exact ⟨(s, ⟨v, fun hv => hc (hF.mem_core_iff.2 hv)⟩), rfl⟩
  exact ⟨((hF.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
    ).toHomeomorph).trans (Homeomorph.setCongr hr), fun _ => rfl⟩

/-- The boundary in the tube without its core vanishes exactly on the classes off the core. -/
theorem IsSphereTube.bd_eq_zero_iff (hF : IsSphereTube M F)
    (z : subspaceHomology Zc (univ : Set M.carrier) 2) :
    hF.isCoverSquare.bd Zc 1 z = 0 ↔ univHomologyEquiv Zc 2 z ∈ classesOff (sphereCore F) := by
  rw [hF.isCoverSquare.bd_eq_zero_iff]
  constructor
  · rintro ⟨u, v, huv⟩
    have e := congrArg (univHomologyEquiv Zc 2) huv
    rw [map_sub, univHomologyEquiv_incl, univHomologyEquiv_incl] at e
    rw [← e]
    exact Submodule.sub_mem _ ⟨u, rfl⟩ (hF.push₂_range_mem v)
  · rintro ⟨u, hu⟩
    refine ⟨u, 0, (univHomologyEquiv Zc 2).injective ?_⟩
    rw [map_zero, sub_zero, univHomologyEquiv_incl]
    exact hu

/-- The complements of the cores of an exchange are homeomorphic by it. -/
theorem IsExchange.exists_complementHomeomorph (e : IsExchange Z M T F h) :
    ∃ ρ : ↥(circleCore T)ᶜ ≃ₜ ↥(sphereCore F)ᶜ, ∀ z, (ρ z : M.carrier) = h z :=
  ⟨(isOpenEmbedding_domRestrict e.circleTube.isClosed_core.isOpen_compl
      (fun z => e.isLocalDiffeomorphAt z z.2) e.injOn).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr ((range_domRestrict h _).trans e.image_eq)), fun _ => rfl⟩

/-- The unit sphere of a normed space includes into the punctured space by a homotopy
equivalence. -/
theorem exists_homotopyEquiv_punctured (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ g : ContinuousMap.HomotopyEquiv ↥(sphere (0 : E) 1) ↥({0}ᶜ : Set E),
      ∀ s, (g.toFun s : E) = s := by
  have hne : ∀ a : ↥({0}ᶜ : Set E), (a : E) ≠ 0 := fun a => a.2
  have hmem : ∀ a : ↥({0}ᶜ : Set E), ‖(a : E)‖⁻¹ • (a : E) ∈ sphere (0 : E) 1 := fun a => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne a))]
  let ret : C(↥({0}ᶜ : Set E), ↥(sphere (0 : E) 1)) :=
    ⟨fun a => ⟨‖(a : E)‖⁻¹ • (a : E), hmem a⟩, Continuous.subtype_mk
      ((continuous_subtype_val.norm.inv₀ fun a => norm_ne_zero_iff.2 (hne a)).smul
        continuous_subtype_val) hmem⟩
  let incl : C(↥(sphere (0 : E) 1), ↥({0}ᶜ : Set E)) :=
    ⟨fun s => ⟨s, ne_zero_of_mem_unit_sphere s⟩, by fun_prop⟩
  have hl : ret.comp incl = ContinuousMap.id ↥(sphere (0 : E) 1) :=
    ContinuousMap.ext fun s => Subtype.ext (by
    simp [ret, incl, norm_eq_of_mem_sphere])
  refine ⟨⟨incl, ret, hl ▸ ContinuousMap.Homotopic.refl _, ⟨⟨⟨fun q : unitInterval × _ =>
    ⟨((1 - (q.1 : ℝ)) * ‖(q.2 : E)‖⁻¹ + (q.1 : ℝ)) • (q.2 : E), ?_⟩, ?_⟩, fun a => ?_,
      fun a => ?_⟩⟩⟩, fun s => rfl⟩
  · refine smul_ne_zero (ne_of_gt ?_) (hne q.2)
    have hp : 0 < ‖(q.2 : E)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hne q.2))
    rcases eq_or_lt_of_le q.1.2.2 with h1 | h1
    · simp [h1]
    · nlinarith [q.1.2.1]
  · refine Continuous.subtype_mk ?_ _
    exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).norm.inv₀
        fun q => norm_ne_zero_iff.2 (hne q.2))).add
      (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)
  · exact Subtype.ext (by simp [ret, incl])
  · exact Subtype.ext (by simp)

/-- The complement of the core of a circle tube and the tube cover the manifold. -/
theorem IsCircleTube.isCoverSquare (hT : IsCircleTube Z T) :
    IsCoverSquare ((circleCore T)ᶜ ∩ range T) (circleCore T)ᶜ (range T) univ :=
  ⟨hT.isClosed_core.isOpen_compl, hT.isOpenEmbedding.isOpen_range, rfl,
    eq_univ_of_forall fun y =>
      (em (y ∈ circleCore T)).symm.imp id fun h => image_subset_range _ _ h⟩

/-- A circle tube without its core is homotopy equivalent to the product of the sphere and the
circle. -/
theorem IsCircleTube.exists_meetEquiv (hT : IsCircleTube Z T) :
    ∃ g : ContinuousMap.HomotopyEquiv (S2 × Circle) ↥((circleCore T)ᶜ ∩ range T),
      ∀ s θ, (g.toFun (s, θ) : Z.carrier) = T ((s : EuclideanSpace ℝ (Fin 3)), θ) := by
  let P : Set (EuclideanSpace ℝ (Fin 3)) := {0}ᶜ
  have hr : range (fun q : P × Circle => T ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2)) =
      (circleCore T)ᶜ ∩ range T := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨fun hc => q.1.2 (hT.mem_core_iff.1 hc), _, rfl⟩
    · rintro ⟨hc, ⟨a, θ⟩, rfl⟩
      exact ⟨(⟨a, fun ha => hc (hT.mem_core_iff.2 ha)⟩, θ), rfl⟩
  let eQ : P × Circle ≃ₜ ↥((circleCore T)ᶜ ∩ range T) :=
    ((hT.isOpenEmbedding.isEmbedding.comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)).toHomeomorph).trans (Homeomorph.setCongr hr)
  obtain ⟨g, hg⟩ := exists_homotopyEquiv_punctured (EuclideanSpace ℝ (Fin 3))
  exact ⟨(g.prodCongr (ContinuousMap.HomotopyEquiv.refl Circle)).trans eQ.toHomotopyEquiv,
    fun s θ => congrArg (fun a => T (a, θ)) (hg s)⟩

/-- The first homology of a circle tube without its core injects into that of the tube. -/
theorem IsCircleTube.injective_incl_meet (hT : IsCircleTube Z T) :
    Injective (subspaceHomologyIncl Zc hT.isCoverSquare.subset_right 1) := by
  have := EuclideanSpace.pathConnectedSpace_sphere 1
  have := EuclideanSpace.pathConnectedSpace_sphere 0
  obtain ⟨gQ, hgQ⟩ := hT.exists_meetEquiv
  let eB : CircleModel ≃ₜ ↥(range T) := hT.isOpenEmbedding.isEmbedding.toHomeomorph
  let p : C(↥(range T), Circle) := ⟨fun b => (eB.symm b).2, by fun_prop⟩
  let j : C(↥((circleCore T)ᶜ ∩ range T), ↥(range T)) :=
    ⟨fun x => ⟨x, x.2.2⟩, by fun_prop⟩
  have hb : Bijective (integralH1.map (p.comp (j.comp gQ.toFun))) := by
    have e1 : p.comp (j.comp gQ.toFun) = ⟨Prod.snd, continuous_snd⟩ := ContinuousMap.ext fun q =>
      (congrArg (fun b => (eB.symm b).2) (Subtype.ext (hgQ q.1 q.2) : j (gQ.toFun q) =
        eB ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2))).trans
        (congrArg Prod.snd (eB.symm_apply_apply _))
    rw [e1]
    exact bijective_map_snd
  intro a b hab
  obtain ⟨a', rfl⟩ := (singularHomologyLinearEquivOfHomotopyEquiv Zc 1 gQ).surjective a
  obtain ⟨b', rfl⟩ := (singularHomologyLinearEquivOfHomotopyEquiv Zc 1 gQ).surjective b
  refine congrArg _ (hb.1 ?_)
  rw [integralH1.map_comp_apply, integralH1.map_comp_apply, integralH1.map_comp_apply,
    integralH1.map_comp_apply]
  exact congrArg (integralH1.map p) hab

/-- **The complement of a circle in a simply connected four-manifold has no first homology.** -/
theorem IsCircleTube.subsingleton_homologyOne_compl [SimplyConnectedSpace Z.carrier]
    (hT : IsCircleTube Z T) : Subsingleton (integralH1 ↥(circleCore T)ᶜ) := by
  have hs := hT.isCoverSquare
  have hZ : Subsingleton (subspaceHomology Zc (univ : Set Z.carrier) 1) := by
    have : SimplyConnectedSpace ↥(univ : Set Z.carrier) :=
      (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
    exact Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
  refine ⟨fun a b => ?_⟩
  suffices h : ∀ u : subspaceHomology Zc (circleCore T)ᶜ 1, u = 0 from (h a).trans (h b).symm
  intro u
  obtain ⟨w, hw, hw'⟩ := (hs.incl_eq_incl_iff Zc 1 u 0).1 (Subsingleton.elim _ _)
  rw [← hw, hT.injective_incl_meet (hw'.trans (map_zero _).symm), map_zero]

/-- The complement of the sphere of an exchange whose source is simply connected has no first
homology. -/
theorem IsExchange.subsingleton_homologyOne_compl [SimplyConnectedSpace Z.carrier]
    (e : IsExchange Z M T F h) : Subsingleton (integralH1 ↥(sphereCore F)ᶜ) := by
  obtain ⟨ρ, -⟩ := e.exists_complementHomeomorph
  have := e.circleTube.subsingleton_homologyOne_compl
  exact (singularHomologyLinearEquivOfHomeomorph Zc 1 ρ).symm.toEquiv.subsingleton

/-- **Second homology across an exchange**: the classes off the core of the sphere map onto the
second homology of the surgered manifold, and the kernel consists of classes of the parallel. -/
theorem IsExchange.exists_homology (e : IsExchange Z M T F h) :
    ∃ r : C(↥(sphereCore F)ᶜ, Z.carrier), Surjective (push₂ r) ∧
      (∀ z, ∀ hz : h z ∈ (sphereCore F)ᶜ, z ∉ circleCore T → r ⟨h z, hz⟩ = z) ∧
      ∃ v, ∃ hv : v ≠ 0,
        LinearMap.ker (push₂ r) = LinearMap.range (push₂ (e.sphereTube.parallel (v := v) hv)) := by
  obtain ⟨ρ, hρ⟩ := e.exists_complementHomeomorph
  have := EuclideanSpace.pathConnectedSpace_sphere 1
  have := EuclideanSpace.pathConnectedSpace_sphere 0
  have hP : PathConnectedSpace Circle :=
    Circle.homeomorphSphere.toHomotopyEquiv.pathConnectedSpace
  have hsq := e.circleTube.isCoverSquare
  obtain ⟨gQ, hgQ⟩ := e.circleTube.exists_meetEquiv
  have hinj := e.circleTube.injective_incl_meet
  let eB : CircleModel ≃ₜ ↥(range T) := e.circleTube.isOpenEmbedding.isEmbedding.toHomeomorph
  -- the tube has the homology of the circle
  have hB2 : Subsingleton (subspaceHomology Zc (range T) 2) := by
    obtain ⟨k⟩ := ContractibleSpace.hequiv_unit (EuclideanSpace ℝ (Fin 3))
    have h0 := subsingleton_singularHomology_sphere (M := Zc) (k := 2) (d := 1) (by norm_num)
      (by norm_num)
    exact (singularHomologyLinearEquivOfHomotopyEquiv Zc 2
      (eB.symm.toHomotopyEquiv.trans ((k.prodCongr (ContinuousMap.HomotopyEquiv.refl Circle)).trans
        ((Homeomorph.punitProd Circle).trans Circle.homeomorphSphere).toHomotopyEquiv))
      ).toEquiv.subsingleton
  let r : C(↥(sphereCore F)ᶜ, Z.carrier) :=
    (inclOf (circleCore T)ᶜ).comp (ρ.symm : C(↥(sphereCore F)ᶜ, ↥(circleCore T)ᶜ))
  let v : EuclideanSpace ℝ (Fin 2) := circleVector 1
  -- the meridian sphere
  have hv : v ≠ 0 := fun hv => by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hv
    simp [v, circleVector] at this
  refine ⟨r, fun x => ?_, fun z hz hzc => ?_, v, hv, ?_⟩
  · obtain ⟨u, w, huw⟩ := (hsq.bd_eq_zero_iff Zc 1 ((univHomologyEquiv Zc 2).symm x)).1
      (hinj ((hsq.incl_right_bd Zc 1 _).trans (map_zero _).symm))
    have e' := congrArg (univHomologyEquiv Zc 2) huw
    rw [map_sub, univHomologyEquiv_incl, univHomologyEquiv_incl, LinearEquiv.apply_symm_apply,
      Subsingleton.elim w 0, map_zero, sub_zero] at e'
    refine ⟨push₂ (ρ : C(↥(circleCore T)ᶜ, ↥(sphereCore F)ᶜ)) u, ?_⟩
    rw [push₂_comp, ← e']
    exact LinearMap.congr_fun (congrArg push₂
      (ContinuousMap.ext fun z => congrArg Subtype.val (ρ.symm_apply_apply z))) u
  · have : (ρ.symm ⟨h z, hz⟩) = ⟨z, hzc⟩ := by
      rw [ρ.symm_apply_eq]
      exact Subtype.ext (hρ ⟨z, hzc⟩).symm
    exact congrArg Subtype.val this
  · -- the parallel is the image of the meridian sphere
    have hT : ∀ s : S2, h (T ((s : EuclideanSpace ℝ (Fin 3)), 1)) = F (s, v) := fun s => by
      have hs : (s : EuclideanSpace ℝ (Fin 3)) ≠ 0 := ne_zero_of_mem_unit_sphere s
      rw [e.map_tube _ hs 1, Manifold.CircleSurgery.retraction_coe, norm_eq_of_mem_sphere, one_smul]
    let m : C(S2, ↥(circleCore T)ᶜ) := ⟨fun s => ⟨T ((s : EuclideanSpace ℝ (Fin 3)), 1),
      fun hc => ne_zero_of_mem_unit_sphere s (e.circleTube.mem_core_iff.1 hc)⟩,
      (e.circleTube.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
    have hm : e.sphereTube.parallel hv = (ρ : C(↥(circleCore T)ᶜ, ↥(sphereCore F)ᶜ)).comp m :=
      ContinuousMap.ext fun s => Subtype.ext ((hT s).symm.trans (hρ (m s)).symm)
    ext y
    constructor
    · intro hy
      obtain ⟨u, rfl⟩ := (singularHomologyLinearEquivOfHomeomorph Zc 2 ρ).surjective y
      have hu : push₂ (inclOf (circleCore T)ᶜ) u = 0 := by
        refine Eq.trans ?_ hy
        rw [show singularHomologyLinearEquivOfHomeomorph Zc 2 ρ u =
          push₂ (ρ : C(↥(circleCore T)ᶜ, ↥(sphereCore F)ᶜ)) u from rfl, push₂_comp]
        exact LinearMap.congr_fun (congrArg push₂
          (ContinuousMap.ext fun z => congrArg Subtype.val (ρ.symm_apply_apply z).symm)) u
      obtain ⟨w, hw, -⟩ := (hsq.incl_eq_incl_iff Zc 2 u 0).1 <| by
        rw [map_zero]
        apply (univHomologyEquiv Zc 2).injective
        rw [map_zero, univHomologyEquiv_incl]
        exact hu
      obtain ⟨w', rfl⟩ := (singularHomologyLinearEquivOfHomotopyEquiv Zc 2 gQ).surjective w
      obtain ⟨s, rfl⟩ := surjective_push₂_slice (1 : Circle) w'
      refine ⟨s, ?_⟩
      rw [← hw, hm, ← push₂_comp]
      refine congrArg (push₂ (ρ : C(↥(circleCore T)ᶜ, ↥(sphereCore F)ᶜ))) (Eq.trans ?_
        (congrArg (push₂ (restrictPair (ContinuousMap.id Z.carrier) hsq.subset_left))
          (push₂_comp gQ.toFun (sliceFst 1) s)).symm)
      rw [push₂_comp]
      refine LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun s => Subtype.ext ?_)) s
      exact (hgQ s 1).symm
    · rintro ⟨s, rfl⟩
      rw [LinearMap.mem_ker, hm, push₂_comp]
      have hnull : (r.comp ((ρ : C(↥(circleCore T)ᶜ, ↥(sphereCore F)ᶜ)).comp m)).Homotopic
          (ContinuousMap.const S2 (T (0, 1))) := by
        refine ⟨⟨⟨fun q : unitInterval × S2 =>
          T ((1 - (q.1 : ℝ)) • (q.2 : EuclideanSpace ℝ (Fin 3)), 1),
          e.circleTube.isOpenEmbedding.continuous.comp (by fun_prop)⟩, fun s => ?_, fun s => ?_⟩⟩
        · simp only [Set.Icc.coe_zero, sub_zero, one_smul]
          exact (congrArg Subtype.val (ρ.symm_apply_apply (m s))).symm
        · simp
      rw [push₂_congr hnull]
      have : ContractibleSpace ↥({T (0, 1)} : Set Z.carrier) :=
        (Homeomorph.homeomorphOfUnique PUnit ↥({T (0, 1)} : Set Z.carrier)).symm.contractibleSpace
      exact LinearMap.congr_fun (push₂_eq_zero (D := ({T (0, 1)} : Set Z.carrier)) fun s => rfl) s

end HandleCalculus.Wall
