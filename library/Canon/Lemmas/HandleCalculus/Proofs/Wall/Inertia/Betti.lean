/-
The first Betti number across an exchange.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyTubes
import Canon.Lemmas.SingularHomology.CoverSquareIso
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# The first homology across an exchange

The complement of the circle has the first homology of the source.  The first homology of the
target is that of the complement of the sphere modulo the meridian, which has finite order exactly
when some class is not carried by the complement.

## Main results

* `HandleCalculus.Wall.IsExchange.finrank_homologyOne`: finite generation is kept, and the first
  Betti numbers.
-/

open Set Function Topology Metric CategoryTheory AlgebraicTopology SingularHomology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The coefficient module. -/
private abbrev Zc : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- A map onto with kernel the image of a copy of `ℤ`: finite generation and ranks. -/
private theorem finrank_of_cyclic_kernel {L A B : Type*} [AddCommGroup L] [Module ℤ L]
    [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B] (φ : L →ₗ[ℤ] A) (f : A →ₗ[ℤ] B)
    (eL : L ≃ₗ[ℤ] ℤ) (hf : Surjective f) (hk : LinearMap.range φ = LinearMap.ker f) :
    (Module.Finite ℤ A ↔ Module.Finite ℤ B) ∧ (Module.Finite ℤ B →
      (Injective φ → Module.finrank ℤ A = Module.finrank ℤ B + 1) ∧
      (¬ Injective φ → Module.finrank ℤ A = Module.finrank ℤ B)) := by
  obtain rfl : ‹Module ℤ L› = AddCommGroup.toIntModule L := Subsingleton.elim _ _
  obtain rfl : ‹Module ℤ A› = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  obtain rfl : ‹Module ℤ B› = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  have : Module.Finite ℤ L := Module.Finite.equiv eL.symm
  have hker : Module.Finite ℤ ↥(LinearMap.ker f) := hk ▸ Module.Finite.range φ
  let e := f.quotKerEquivOfSurjective hf
  have hAB : Module.Finite ℤ B → Module.Finite ℤ A := fun _ =>
    have := Module.Finite.equiv e.symm
    Module.Finite.of_submodule_quotient (LinearMap.ker f)
  refine ⟨⟨fun _ => Module.Finite.of_surjective f hf, hAB⟩, fun hB => ?_⟩
  have := hAB hB
  have hr := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
  rw [e.finrank_eq, ← hk] at hr
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · rw [← (LinearEquiv.ofInjective φ hi).finrank_eq, eL.finrank_eq, Module.finrank_self] at hr
    exact hr.symm
  · obtain ⟨l₀, hl₀, hne⟩ : ∃ l, φ l = 0 ∧ l ≠ 0 := by
      simpa [injective_iff_map_eq_zero] using hi
    have h0 : Module.finrank ℤ ↥(LinearMap.range φ) = 0 := by
      refine Module.finrank_eq_zero_iff.2 fun x => ⟨eL l₀, fun h => hne (eL.injective
        (h.trans (map_zero eL).symm)), ?_⟩
      obtain ⟨l, hl⟩ := LinearMap.mem_range.1 x.2
      have e' : eL l₀ • l = eL l • l₀ := eL.injective (by simp [mul_comm])
      apply Subtype.ext
      rw [Submodule.coe_smul, ← hl, ← map_smul, e', map_smul, hl₀, smul_zero]
      rfl
    omega

/-- The inclusion of a path-connected set is injective on zeroth homology. -/
private theorem injective_incl_zero {X : Type} [TopologicalSpace X] {W W' : Set X} (h : W ⊆ W')
    [PathConnectedSpace W] : Injective (subspaceHomologyIncl Zc h 0) := fun a b hab =>
  (ConcreteCategory.bijective_of_isIso ((TopCat.of ↥W).singularHomology₀ε Zc)).1 <| by
    rw [← singularHomology₀ε_subspaceHomologyIncl Zc h, hab,
      singularHomology₀ε_subspaceHomologyIncl]

variable {Z M : ClosedFour} {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier}

/-- The complement of the circle has the first homology of the manifold. -/
private theorem IsCircleTube.bijective_incl_compl (hT : IsCircleTube Z T) :
    Bijective (subspaceHomologyIncl Zc hT.isCoverSquare.left_subset 1) := by
  have := EuclideanSpace.pathConnectedSpace_sphere 1
  have := EuclideanSpace.pathConnectedSpace_sphere 0
  have : PathConnectedSpace Circle :=
    Circle.homeomorphSphere.toHomotopyEquiv.pathConnectedSpace
  obtain ⟨gQ, hgQ⟩ := hT.exists_meetEquiv
  have : PathConnectedSpace ↥((circleCore T)ᶜ ∩ range T) := gQ.symm.pathConnectedSpace
  refine ⟨hT.isCoverSquare.injective_incl_left_subset Zc 1 hT.injective_incl_meet,
    hT.isCoverSquare.surjective_incl_left_subset_succ Zc 0 (injective_incl_zero _) ?_⟩
  let eB : CircleModel ≃ₜ ↥(range T) := hT.isOpenEmbedding.isEmbedding.toHomeomorph
  let p : C(↥(range T), Circle) := ⟨fun b => (eB.symm b).2, by fun_prop⟩
  let s₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let j : C(↥((circleCore T)ᶜ ∩ range T), ↥(range T)) :=
    restrictPair (ContinuousMap.id Z.carrier) hT.isCoverSquare.subset_right
  let s : C(Circle, ↥((circleCore T)ᶜ ∩ range T)) :=
    gQ.toFun.comp ((ContinuousMap.const Circle s₀).prodMk (ContinuousMap.id Circle))
  have hs : ((j.comp s).comp p).Homotopic (ContinuousMap.id ↥(range T)) := by
    refine ⟨⟨⟨fun q : unitInterval × ↥(range T) => eB ((1 - (q.1 : ℝ)) •
      (s₀ : EuclideanSpace ℝ (Fin 3)) + (q.1 : ℝ) • (eB.symm q.2).1, (eB.symm q.2).2),
      by fun_prop⟩, fun b => ?_, fun b => ?_⟩⟩
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact Subtype.ext (hgQ s₀ _).symm
    · simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      exact eB.apply_symm_apply b
  intro y
  obtain ⟨x, hx⟩ := integralH1.surjective_map_of_comp_homotopic_id hs y
  exact ⟨integralH1.map s x, (integralH1.map_comp_apply j s x).symm.trans hx⟩

/-- **First homology across an exchange**: finite generation is kept, and the Betti number drops
by one exactly when every class is carried by the complement of the sphere. -/
theorem IsExchange.finrank_homologyOne (e : IsExchange Z M T F h) :
    (Module.Finite ℤ (integralH1 Z.carrier) ↔ Module.Finite ℤ (integralH1 M.carrier)) ∧
      (Module.Finite ℤ (integralH1 M.carrier) →
        (classesOff (sphereCore F) = ⊤ → Module.finrank ℤ (integralH1 Z.carrier) =
          Module.finrank ℤ (integralH1 M.carrier) + 1) ∧
        (classesOff (sphereCore F) ≠ ⊤ → Module.finrank ℤ (integralH1 Z.carrier) =
          Module.finrank ℤ (integralH1 M.carrier))) := by
  have hs := e.sphereTube.isCoverSquare
  obtain ⟨eQ, -⟩ := e.sphereTube.exists_meetHomeomorph
  have := EuclideanSpace.pathConnectedSpace_sphere 1
  have : PathConnectedSpace ↥({0}ᶜ : Set R2) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0)
  have : PathConnectedSpace ↥((sphereCore F)ᶜ ∩ range F) :=
    eQ.symm.toHomotopyEquiv.pathConnectedSpace
  obtain ⟨eL⟩ := nonempty_homologyOne_punctured_plane
  have hB : Subsingleton (subspaceHomology Zc (range F) 1) := by
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : SimplyConnectedSpace R2 := SimplyConnectedSpace.ofContractible _
    have : SimplyConnectedSpace SphereModel := SimplyConnectedSpace.prod
    have : SimplyConnectedSpace ↥(range F) :=
      e.sphereTube.isOpenEmbedding.isEmbedding.toHomeomorph.symm.toHomotopyEquiv
        |>.simplyConnectedSpace
    exact Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
  obtain ⟨ρ, -⟩ := e.exists_complementHomeomorph
  let EA := (singularHomologyLinearEquivOfHomeomorph Zc 1 ρ).symm.trans
    ((LinearEquiv.ofBijective _ e.circleTube.bijective_incl_compl).trans
      (univHomologyEquiv Zc 1))
  let φ := subspaceHomologyIncl Zc hs.subset_left 1
  have hk : LinearMap.range φ = LinearMap.ker ((univHomologyEquiv Zc 1).toLinearMap.comp
      (subspaceHomologyIncl Zc hs.left_subset 1)) := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
    constructor
    · rintro ⟨w, rfl⟩
      rw [hs.incl_left_incl Zc 1 w, Subsingleton.elim (subspaceHomologyIncl Zc hs.subset_right 1 w)
        0, map_zero]
    · intro hu
      obtain ⟨w, hw, -⟩ := (hs.incl_eq_incl_iff Zc 1 u 0).1 (by rw [hu, map_zero])
      exact ⟨w, hw⟩
  let eW : subspaceHomology Zc ((sphereCore F)ᶜ ∩ range F) 1 ≃ₗ[ℤ] ℤ :=
    (singularHomologyLinearEquivOfHomeomorph Zc 1 eQ.symm).trans
      ((LinearEquiv.ofBijective _ bijective_map_snd).trans eL)
  let f : subspaceHomology Zc (sphereCore F)ᶜ 1 →ₗ[ℤ] integralH1 M.carrier :=
    (univHomologyEquiv Zc 1).toLinearMap.comp (subspaceHomologyIncl Zc hs.left_subset 1)
  have hi0 : Injective (subspaceHomologyIncl Zc hs.subset_right 0) := injective_incl_zero _
  have hsur : Surjective (subspaceHomologyIncl Zc hs.left_subset 1) :=
    hs.surjective_incl_left_subset_succ Zc 0 hi0 fun y => ⟨0, Subsingleton.elim _ _⟩
  have hf : Surjective f := fun y => by
    obtain ⟨u, hu⟩ := hsur ((univHomologyEquiv Zc 1).symm y)
    exact ⟨u, by rw [LinearMap.comp_apply, hu]; exact LinearEquiv.apply_symm_apply _ y⟩
  obtain ⟨hfin, hrank⟩ := finrank_of_cyclic_kernel φ f eW hf hk
  have hinj : Injective φ ↔ classesOff (sphereCore F) = ⊤ := by
    rw [injective_iff_map_eq_zero, Submodule.eq_top_iff']
    constructor
    · intro hi x
      obtain ⟨z, rfl⟩ := (univHomologyEquiv Zc 2).surjective x
      exact (e.sphereTube.bd_eq_zero_iff z).1 (hi _ ((hs.exists_bd_eq_iff Zc 1 _).1 ⟨z, rfl⟩).1)
    · intro htop w hw
      obtain ⟨z, rfl⟩ := (hs.exists_bd_eq_iff Zc 1 w).2 ⟨hw, Subsingleton.elim _ _⟩
      exact (e.sphereTube.bd_eq_zero_iff z).2 (htop _)
  refine ⟨(Module.Finite.equiv_iff EA).symm.trans hfin, fun hM => ?_⟩
  rw [← EA.finrank_eq, Ne, ← hinj]
  exact hrank hM

end HandleCalculus.Wall
