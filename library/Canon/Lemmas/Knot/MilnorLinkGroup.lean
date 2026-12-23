/-
The group of a link with a peripheral system: homology of the complement and lifting of
homomorphisms.
-/
import Canon.Knot.MilnorMu
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.CentralLiftingGenerators
import Canon.Lemmas.FundamentalGroup.StallingsTheorem
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.GroupTheory.MilnorCongruence.Quotient
import Canon.Lemmas.Knot.PeripheralHomology
import Canon.Lemmas.SingularHomology.ComplementPeripheralSpan
import Canon.Lemmas.SingularHomology.SphereHomology
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The group of a link with a peripheral system

For a link of the 3-sphere with a peripheral system the meridians, taken inverted so that a word
is read in Mathlib's product of loops, freely generate the abelianised group, and the boundary
tori of the tubes carry the second homology of the complement. So a homomorphism lifts to a
central extension as soon as the images of each meridian and longitude have commuting preimages.

No tameness is assumed: the tubes of the peripheral system are all that is used.

## Main results

* `Knot.IsPeripheralSystem.isPathConnected_compl`: the complement is path-connected.
* `Knot.IsPeripheralSystem.bijective_abelianization`: the abelianisation.
* `Knot.IsPeripheralSystem.hasTorusLifting`: the lifting property.
-/

open CategoryTheory Metric Set Topology AlgebraicTopology
open scoped unitInterval

namespace Knot

variable {m : ℕ} {L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The classes of the two coordinate loops of the torus at `(1, 1)`. -/
theorem torusEquiv_symm_eq_loops :
    (FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusParallelLoop (1, 1))) ∧
      (FundamentalGroup.torusEquiv 1 1).symm (1, Multiplicative.ofAdd 1) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusMeridianLoop (1, 1))) := by
  constructor
  · rw [MulEquiv.symm_apply_eq]
    exact ((FundamentalGroup.torusEquiv_apply_eq_iff (torusParallelLoop (1, 1))
      ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ ⟨fun _ => 0, continuous_const⟩
      (fun t => by simp [torusParallelLoop]) (fun t => by simp [torusParallelLoop]) 1 0).2
        ⟨by simp, by simp⟩).symm
  · rw [MulEquiv.symm_apply_eq]
    exact ((FundamentalGroup.torusEquiv_apply_eq_iff (torusMeridianLoop (1, 1))
      ⟨fun _ => 0, continuous_const⟩ ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
      (fun t => by simp [torusMeridianLoop]) (fun t => by simp [torusMeridianLoop]) 0 1).2
        ⟨by simp, by simp⟩).symm

/-- The component of a tube given with the parametrisation of its core is the core circle. -/
theorem range_eq_range_core {i : Fin m}
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {θ : ℝ ≃o ℝ}
    (hcore : ∀ t, L i t = ν (Circle.exp (θ t), ⟨0, mem_closedBall_self zero_le_one⟩)) :
    range (L i) =
      range fun z : Circle => ν (z, ⟨0, mem_closedBall_self zero_le_one⟩) := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp (θ t), (hcore t).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
    exact ⟨θ.symm s, by rw [hcore, θ.apply_symm_apply]⟩

/-- Finitely many disjoint nonempty closed sets of a metric space lie in disjoint open sets: the
sets of the points nearer to one of them than to the others. -/
theorem exists_pairwise_disjoint_open_nhds {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    {K : ι → Set X} (hK : ∀ i, IsClosed (K i)) (hne : ∀ i, (K i).Nonempty)
    (hd : Pairwise (Function.onFun Disjoint K)) :
    ∃ O : ι → Set X, (∀ i, IsOpen (O i)) ∧ (∀ i, K i ⊆ O i) ∧
      Pairwise (Function.onFun Disjoint O) := by
  classical
  refine ⟨fun i => ⋂ j ∈ Finset.univ.erase i, {y | infDist y (K i) < infDist y (K j)},
    fun i => isOpen_biInter_finset fun j _ =>
      isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _),
    fun i y hy => mem_iInter₂.2 fun j hj => ?_,
    fun i j hij => Set.disjoint_left.2 fun y hi hj => ?_⟩
  · have hyj : y ∉ K j := fun hyj =>
      Set.disjoint_left.1 (hd (Finset.ne_of_mem_erase hj).symm) hy hyj
    show infDist y (K i) < infDist y (K j)
    rw [infDist_zero_of_mem hy]
    exact ((hK j).notMem_iff_infDist_pos (hne j)).1 hyj
  · have h1 : infDist y (K i) < infDist y (K j) := mem_iInter₂.1 hi j (by simp [hij.symm])
    have h2 : infDist y (K j) < infDist y (K i) := mem_iInter₂.1 hj i (by simp [hij])
    exact lt_asymm h1 h2

namespace IsPeripheralSystem

variable {x : ↥(⋃ j, range (L j))ᶜ}
  {mer lon : Fin m → FundamentalGroup ↥(⋃ j, range (L j))ᶜ x}

/-- The components of a link with a peripheral system are disjoint embedded circles. -/
theorem exists_circles (h : IsPeripheralSystem L mer lon) :
    ∃ γ : Fin m → C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i, Function.Injective (γ i)) ∧ (∀ i, range (γ i) = range (L i)) ∧
        Pairwise (Function.onFun Disjoint fun i => range (L i)) := by
  choose ν hν hd θ γ hθ hcore hpar hmer hlon using h
  refine ⟨fun i => ⟨fun z => ν i (z, ⟨0, mem_closedBall_self zero_le_one⟩),
      (hν i).isTube.1.continuous.comp (by fun_prop)⟩,
    fun i z z' e => congrArg Prod.fst ((hν i).isTube.1.injective e),
    fun i => (range_eq_range_core (hcore i)).symm, fun i j hij => ?_⟩
  refine (hd i j hij.symm).mono_left ?_
  rintro y ⟨t, rfl⟩
  exact ⟨_, (hcore i t).symm⟩

/-- The complement of a link with a peripheral system is path-connected. -/
theorem isPathConnected_compl (h : IsPeripheralSystem L mer lon) :
    IsPathConnected (⋃ j, range (L j))ᶜ := by
  obtain ⟨γ, hγ, hr, hd⟩ := h.exists_circles
  have := SingularHomology.isPathConnected_compl_iUnion_range_circle (n := 3)
    (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) le_rfl γ hγ
    (fun i j hij => by simpa [Function.onFun, hr] using hd hij)
  simpa only [hr] using this

/-- The components are closed. -/
theorem isClosed_range (h : IsPeripheralSystem L mer lon) (i : Fin m) : IsClosed (range (L i)) := by
  obtain ⟨γ, -, hr, -⟩ := h.exists_circles
  exact hr i ▸ (isCompact_range (γ i).continuous).isClosed

/-- The components lie in disjoint open sets. -/
theorem exists_open_disjoint (h : IsPeripheralSystem L mer lon) :
    ∃ O : Fin m → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i, IsOpen (O i)) ∧ (∀ i, range (L i) ⊆ O i) ∧
        Pairwise (Function.onFun Disjoint O) :=
  exists_pairwise_disjoint_open_nhds h.isClosed_range (fun _ => range_nonempty _)
    h.exists_circles.choose_spec.2.2

/-- The meridians freely generate the abelianised group of the link. -/
theorem bijective_abelianization (h : IsPeripheralSystem L mer lon) :
    Function.Bijective (Abelianization.map (FreeGroup.lift fun i => (mer i)⁻¹)) := by
  obtain ⟨circ, hcirc, hr, hdisj⟩ := h.exists_circles
  choose ν hν hd θ γ hθ hcore hpar hmer hlon using h
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  -- the inclusion into the complement of each component
  let j : ∀ i, C(↥(⋃ k, range (L k))ᶜ, ↥(range (L i))ᶜ) := fun i =>
    ⟨fun y => ⟨y.1, fun hy => y.2 (mem_iUnion.2 ⟨i, hy⟩)⟩,
      continuous_subtype_val.subtype_mk _⟩
  -- coordinates in the homology of each knot complement
  have hcoord : ∀ i, ∃ φ : FundamentalGroup ↥(range (L i))ᶜ (j i x) →* Multiplicative ℤ,
      φ (FundamentalGroup.map (j i) x (mer i)) = Multiplicative.ofAdd 1 ∧
      ∀ k, k ≠ i → φ (FundamentalGroup.map (j i) x (mer k)) = 1 := by
    intro i
    let g := Abelianization.of ((hν i).isTube.meridian (1, 1))
    have hbij : Function.Bijective fun k : Multiplicative ℤ => g ^ k.toAdd := by
      refine ⟨fun a b e => Multiplicative.toAdd.injective
        ((hν i).isTube.zpow_abelianization_meridian_injective (1, 1) e), fun y => ?_⟩
      obtain ⟨k, hk⟩ : y ∈ Subgroup.zpowers g := by
        rw [(hν i).isTube.zpowers_abelianization_meridian (1, 1)]
        exact Subgroup.mem_top y
      exact ⟨Multiplicative.ofAdd k, hk⟩
    let e : Multiplicative ℤ ≃* _ := MulEquiv.ofBijective (zpowersHom _ g) hbij
    let δ : Path ((hν i).isTube.boundaryTorus (1, 1)) (j i x) := (γ i).map (j i).continuous
    let φ : FundamentalGroup ↥(range (L i))ᶜ (j i x) →* Multiplicative ℤ :=
      (e.symm.toMonoidHom.comp Abelianization.of).comp
        (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm.toMonoidHom
    have hnat : ∀ k, FundamentalGroup.map (j i) x (mer k) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath ((γ k).map (j i).continuous)
          (FundamentalGroup.map ((j i).comp ((hν k).isTube.linkTorus (hd k))) (1, 1)
            (FundamentalGroup.fromPath
              (Path.Homotopic.Quotient.mk (torusMeridianLoop (1, 1))))) := by
      intro k
      rw [← hmer k, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
      rfl
    refine ⟨φ, ?_, fun k hk => ?_⟩
    · rw [hnat i]
      have heq : e.symm (Abelianization.of ((hν i).isTube.meridian (1, 1))) =
          Multiplicative.ofAdd 1 := by
        rw [MulEquiv.symm_apply_eq]
        exact (zpow_one g).symm
      refine Eq.trans (congrArg (fun y => e.symm (Abelianization.of y))
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm_apply_apply _)) heq
    · rw [hnat k]
      have hnull : FundamentalGroup.map ((j i).comp ((hν k).isTube.linkTorus (hd k))) (1, 1)
          (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (torusMeridianLoop (1, 1)))) = 1 := by
        have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
          (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
        let ν' : C(Circle × closedBall (0 : ℂ) 1, ↥(range (L i))ᶜ) :=
          ⟨fun q => ⟨ν k q, fun hq => Set.disjoint_left.1 (hd k i hk.symm) ⟨q, rfl⟩ hq⟩,
            (hν k).isTube.1.continuous.subtype_mk _⟩
        have e1 : (torusMeridianLoop (1, 1)).map
            ((j i).comp ((hν k).isTube.linkTorus (hd k))).continuous =
            ((torusMeridianLoop (1, 1)).map torusInclusion.continuous).map ν'.continuous :=
          Path.ext (funext fun t => rfl)
        have hloop : ((torusMeridianLoop (1, 1)).map torusInclusion.continuous).Homotopic
            (Path.refl (torusInclusion (1, 1))) := by
          have h2 : (((torusMeridianLoop (1, 1)).map torusInclusion.continuous).map
              continuous_snd).Homotopic (Path.refl (torusInclusion (1, 1)).2) :=
            SimplyConnectedSpace.paths_homotopic _ _
          have e2 : (torusMeridianLoop (1, 1)).map torusInclusion.continuous =
              (Path.refl (torusInclusion (1, 1)).1).prod
                (((torusMeridianLoop (1, 1)).map torusInclusion.continuous).map
                  continuous_snd) :=
            Path.ext (funext fun t => Prod.ext rfl rfl)
          have e3 : Path.refl (torusInclusion (1, 1)) =
              (Path.refl (torusInclusion (1, 1)).1).prod (Path.refl (torusInclusion (1, 1)).2) :=
            Path.ext (funext fun t => rfl)
          rw [e2, e3]
          obtain ⟨H⟩ := h2
          exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.refl _) H⟩
        change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((torusMeridianLoop (1, 1)).map
            ((j i).comp ((hν k).isTube.linkTorus (hd k))).continuous)) = 1
        rw [e1]
        exact congrArg FundamentalGroup.fromPath
          (Quotient.sound (hloop.map ν'))
      rw [hnull, map_one, map_one]
  choose φ hφ₁ hφ₂ using hcoord
  -- the total coordinate map
  let Ψ : Additive (Abelianization (FundamentalGroup ↥(⋃ k, range (L k))ᶜ x)) →+ (Fin m → ℤ) :=
    AddMonoidHom.mk' (fun a i => (Abelianization.lift ((φ i).comp (FundamentalGroup.map (j i) x))
      a.toMul).toAdd) fun a b => funext fun i => by simp
  let f := FreeGroup.lift fun i => (mer i)⁻¹
  have hΨ : ∀ k, Ψ (Additive.ofMul (Abelianization.of (f (FreeGroup.of k)))) =
      -Pi.single k 1 := by
    intro k
    funext i
    simp only [Ψ, f, AddMonoidHom.mk'_apply, toMul_ofMul, Abelianization.lift_apply_of,
      FreeGroup.lift_apply_of, MonoidHom.comp_apply, map_inv, toAdd_inv, Pi.neg_apply]
    by_cases hik : i = k
    · subst hik
      rw [hφ₁, Pi.single_eq_same]
      rfl
    · rw [hφ₂ i k (Ne.symm hik), Pi.single_eq_of_ne hik]
      rfl
  have hspan : Function.Surjective Ψ := by
    intro v
    refine ⟨∑ k, (-v k) • Additive.ofMul (Abelianization.of (f (FreeGroup.of k))), ?_⟩
    rw [map_sum]
    simp only [map_zsmul, hΨ]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  -- the group is free abelian of the same rank
  have := isPathConnected_iff_pathConnectedSpace.1
    (SingularHomology.isPathConnected_compl_iUnion_range_circle (n := 3)
      (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) le_rfl circ hcirc
      (fun i k hik => by simpa [Function.onFun, hr] using hdisj hik))
  have hU : (⋃ k, range (circ k))ᶜ = (⋃ k, range (L k))ᶜ := by simp only [hr]
  obtain ⟨E⟩ : Nonempty (Additive (Abelianization (FundamentalGroup ↥(⋃ k, range (L k))ᶜ x)) ≃+
      (Fin m → ℤ)) := by
    have hE := fun y => SingularHomology.nonempty_abelianization_fundamentalGroup_compl_iUnion_range_circle_addEquiv
      (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) circ hcirc
      (fun i k hik => by simpa [Function.onFun, hr] using hdisj hik) y
    have key : ∀ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), (⋃ k, range (circ k))ᶜ = U →
        ∀ y : ↥U, Nonempty (Additive (Abelianization (FundamentalGroup ↥U y)) ≃+ (Fin m → ℤ)) := by
      rintro U rfl y
      exact hE y
    exact key _ hU x
  have hinj : Function.Injective Ψ := by
    let T : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ) := (Ψ.comp E.symm.toAddMonoidHom).toIntLinearMap
    have hT : Function.Injective T := OrzechProperty.injective_of_surjective_endomorphism T
      (hspan.comp E.symm.surjective)
    intro a b hab
    have := hT (a₁ := E a) (a₂ := E b) (by
      show Ψ (E.symm (E a)) = Ψ (E.symm (E b))
      rw [E.symm_apply_apply, E.symm_apply_apply, hab])
    exact E.injective this
  let B : (Fin m → ℤ) →+ Additive (Abelianization (FreeGroup (Fin m))) :=
    AddMonoidHom.mk' (fun v => ∑ k, (-v k) • Additive.ofMul (Abelianization.of (FreeGroup.of k)))
      fun v w => by simp [add_smul, Finset.sum_add_distrib, add_comm]
  let Mf := (Abelianization.map f).toAdditive
  have hMf : ∀ v, Ψ (Mf (B v)) = v := fun v => by
    simp only [B, AddMonoidHom.mk'_apply, map_sum, map_zsmul]
    rw [show (∑ k, (-v k) • Ψ (Mf (Additive.ofMul (Abelianization.of (FreeGroup.of k))))) =
      ∑ k, (-v k) • -Pi.single k (1 : ℤ) from Finset.sum_congr rfl fun k _ => by
        rw [← hΨ k]; rfl]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hBM : B.comp (Ψ.comp Mf) = AddMonoidHom.id _ := by
    refine MonoidHom.toAdditive.symm.injective (Abelianization.hom_ext _ _
      (FreeGroup.ext_hom _ _ fun k => ?_))
    change Additive.toMul (B (Ψ (Mf (Additive.ofMul (Abelianization.of (FreeGroup.of k)))))) = _
    have hk : Ψ (Mf (Additive.ofMul (Abelianization.of (FreeGroup.of k)))) = -Pi.single k 1 :=
      hΨ k
    rw [hk]
    simp [B, Pi.single_apply]
  constructor
  · intro a b hab
    have e1 := DFunLike.congr_fun hBM (Additive.ofMul a)
    have e2 := DFunLike.congr_fun hBM (Additive.ofMul b)
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at e1 e2
    apply Additive.ofMul.injective
    rw [← e1, ← e2, show Mf (Additive.ofMul a) = Mf (Additive.ofMul b) from
      congrArg Additive.ofMul hab]
  · intro y
    exact ⟨(B (Ψ (Additive.ofMul y))).toMul,
      congrArg Additive.toMul (hinj (hMf (Ψ (Additive.ofMul y))))⟩

/-- Tori carry the second homology, so homomorphisms lift to central extensions as soon as the
images of each meridian and longitude have commuting preimages. -/
theorem hasTorusLifting (h : IsPeripheralSystem L mer lon) :
    FreeGroup.HasTorusLifting (FreeGroup.lift fun i => (mer i)⁻¹) fun i => (lon i)⁻¹ := by
  intro E Q _ _ p hp hc ψ hcomm
  have hpc := isPathConnected_iff_pathConnectedSpace.1 h.isPathConnected_compl
  have hproj := FundamentalGroup.projective_homology_one_of_abelianization x
    (FreeGroup.lift fun i => (mer i)⁻¹) h.bijective_abelianization
  have hclosed := h.isClosed_range
  obtain ⟨O, hO, hLO, hdO⟩ := h.exists_open_disjoint
  choose ν hν hd θ γ hθ hcore hpar hmer hlon using h
  refine FundamentalGroup.exists_lift_of_central_of_tori x p hp hc
    (fun i => (hν i).isTube.linkTorus (hd i)) (fun _ => 1) (fun _ => 1) γ ?_ ψ fun i => ?_
  · -- punctured neighbourhoods retract onto the tori
    let V : Fin m → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun i =>
      interior (range (ν i)) ∩ O i
    have hsub : ∀ i, V i \ range (L i) ⊆ (⋃ k, range (L k))ᶜ := by
      rintro i y ⟨⟨hy, -⟩, hyi⟩ hU
      obtain ⟨k, hk⟩ := mem_iUnion.1 hU
      by_cases hki : k = i
      · exact hyi (hki ▸ hk)
      · exact Set.disjoint_left.1 (hd i k hki) (interior_subset hy) hk
    have hH2 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
      subsingleton_singularHomology_sphere (by norm_num) (by norm_num)
    have key := SingularHomology.iSup_range_subspaceHomologyIncl_sdiff_eq_top
      (fun i => range (L i)) V hclosed (fun i => isOpen_interior.inter (hO i))
      (fun i => subset_inter (fun y hy => mem_interior_iff_mem_nhds.2
        (mem_nhdsSet_iff_forall.1 (hν i).isTube.2.2 y hy)) (hLO i))
      (fun i k hik => (hdO hik).mono inter_subset_right inter_subset_right) hsub 2
    refine eq_top_iff.2 (key.ge.trans (iSup_mono fun i => ?_))
    -- coordinates in the tube
    let c : C(↥(V i \ range (L i)), Circle × closedBall (0 : ℂ) 1) :=
      ⟨fun y => (hν i).isTube.1.toHomeomorph.symm ⟨y.1, interior_subset y.2.1.1⟩,
        (hν i).isTube.1.toHomeomorph.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _)⟩
    have hc' : ∀ y, ν i (c y) = y.1 := fun y =>
      congrArg Subtype.val ((hν i).isTube.1.toHomeomorph.apply_symm_apply _)
    have hc0 : ∀ y, ((c y).2 : ℂ) ≠ 0 := fun y hy0 => y.2.2
      ((hc' y) ▸ (Set.ext_iff.1 (hν i).isTube.2.1 (ν i (c y))).1 ⟨c y, hy0, rfl⟩)
    have hc1 : ∀ y, ‖((c y).2 : ℂ)‖ ≤ 1 := fun y => mem_closedBall_zero_iff.1 (c y).2.2
    let r : C(↥(V i \ range (L i)), Circle × Circle) :=
      ⟨fun y => ((c y).1, ⟨((c y).2 : ℂ) / (‖((c y).2 : ℂ)‖ : ℂ),
          mem_sphere_zero_iff_norm.2 (by simp [norm_ne_zero_iff.2 (hc0 y)])⟩),
        Continuous.prodMk (by fun_prop) ((Continuous.div (by fun_prop) (by fun_prop) fun y => by
          simpa using hc0 y).subtype_mk _)⟩
    let rad : I × ↥(V i \ range (L i)) → ℝ := fun q =>
      (1 - (q.1 : ℝ)) + q.1 * ‖((c q.2).2 : ℂ)‖⁻¹
    have hrad : ∀ q, 0 < rad q ∧ rad q * ‖((c q.2).2 : ℂ)‖ ≤ 1 := fun q => by
      have hpos := norm_pos_iff.2 (hc0 q.2)
      constructor
      · have := inv_pos.2 hpos
        rcases q.1.2.2.lt_or_eq with ht | ht
        · nlinarith [q.1.2.1]
        · simp only [rad]
          rw [ht]
          linarith
      · simp only [rad]
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hpos.ne']
        nlinarith [q.1.2.1, q.1.2.2, hc1 q.2]
    let P : C(I × ↥(V i \ range (L i)), Circle × closedBall (0 : ℂ) 1) :=
      ⟨fun q => ((c q.2).1, ⟨rad q • ((c q.2).2 : ℂ), mem_closedBall_zero_iff.2 (by
          rw [norm_smul, Real.norm_of_nonneg (hrad q).1.le]
          exact (hrad q).2)⟩),
        Continuous.prodMk (by fun_prop) ((Continuous.smul
          ((continuous_const.sub (by fun_prop)).add ((show Continuous fun q :
            I × ↥(V i \ range (L i)) => (q.1 : ℝ) by fun_prop).mul
              ((show Continuous fun q : I × ↥(V i \ range (L i)) => ‖((c q.2).2 : ℂ)‖ by
                fun_prop).inv₀ fun q => norm_ne_zero_iff.2 (hc0 q.2)))) (by fun_prop)).subtype_mk
                  _)⟩
    have hP : ∀ q, ν i (P q) ∈ (⋃ k, range (L k))ᶜ := by
      intro q hU
      obtain ⟨k, hk⟩ := mem_iUnion.1 hU
      by_cases hki : k = i
      · subst hki
        obtain ⟨q', hq', hqq⟩ := (Set.ext_iff.1 (hν k).isTube.2.1 _).2 hk
        rw [(hν k).isTube.1.injective hqq] at hq'
        exact smul_ne_zero (hrad q).1.ne' (hc0 q.2) hq'
      · exact Set.disjoint_left.1 (hd i k hki) ⟨_, rfl⟩ hk
    have hhom : (restrictPair (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (hsub i)).Homotopic (((hν i).isTube.linkTorus (hd i)).comp r) := by
      refine ⟨⟨⟨fun q => ⟨ν i (P q), hP q⟩,
        ((hν i).isTube.1.continuous.comp P.continuous).subtype_mk _⟩, fun y => Subtype.ext ?_,
        fun y => Subtype.ext ?_⟩⟩
      · change ν i (P (0, y)) = y.1
        rw [show P (0, y) = c y from Prod.ext rfl (Subtype.ext (by simp [P, rad]))]
        exact hc' y
      · change ν i (P (1, y)) = ν i (torusInclusion (r y))
        congr 1
        refine Prod.ext rfl (Subtype.ext ?_)
        simp [P, rad, r, torusInclusion, div_eq_inv_mul]
    have hmap : SingularHomology.subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) (hsub i) 2 =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom (((hν i).isTube.linkTorus (hd i)).comp r))).hom :=
      congrArg ModuleCat.Hom.hom (singularHomologyFunctor_map_eq_of_homotopic
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
        (f := TopCat.ofHom (restrictPair (ContinuousMap.id _) (hsub i)))
        (g := TopCat.ofHom (((hν i).isTube.linkTorus (hd i)).comp r)) hhom)
    rw [hmap, TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _
  · obtain ⟨u, v, huv, hu, hv⟩ := hcomm i
    refine ⟨v⁻¹, u⁻¹, huv.symm.inv_inv, ?_, ?_⟩
    · rw [torusEquiv_symm_eq_loops.1, hlon, map_inv, hv, map_inv, inv_inv]
    · rw [torusEquiv_symm_eq_loops.2, hmer, map_inv, hu, FreeGroup.lift_apply_of, map_inv, inv_inv]

end IsPeripheralSystem

end Knot
