/-
Classes off two spheres, seen by a map to the circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Meridian.CircleMap
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Models
import Mathlib.Topology.Homotopy.Product

/-!
# Classes off two spheres

Two spheres cross along fibres of the tube of the first in finitely many points, neither
complement has first homology, and a map to the circle off both winds once about a meridian of
the first.  Then both carry the same second classes: a class off the second sphere meets the first
in a multiple of the meridian, which bounds off both, so the multiple is zero.

## Main results

* `HandleCalculus.Wall.classesOff_eq_of_circleMap`: the classes off the two spheres agree.
-/

open Set Function Filter Topology Metric AlgebraicTopology SingularHomology Manifold
open Manifold.CircleSurgery (circleVector norm_circleVector contMDiff_circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The coefficient module. -/
private abbrev Zc : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P] {M : ClosedFour}
  {F F' : SphereModel → M.carrier}

/-- The class of a loop is carried to that of the image loop. -/
private theorem map_loopClass {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
    (f : C(Y, Y')) {a : Y} {b : Y'} (q : Path a a) (q' : Path b b) (hb : f a = b)
    (h : ∀ t, f (q t) = q' t) :
    integralH1.map f (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv a
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)))) =
    Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv b
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q'))) := by
  subst hb
  have hq : FundamentalGroup.map f a (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q') :=
    congrArg (fun r => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r))
      (show q.map f.continuous = q' from Path.ext (funext h))
  rw [← hq]
  exact Hurewicz.loopClass_map (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv f a _

/-- First homology of a product is carried by two slices. -/
private theorem homologyOne_prod_eq [PathConnectedSpace X] [PathConnectedSpace P] (x₀ : X) (p₀ : P)
    (c : integralH1 (X × P)) :
    c = integralH1.map ((ContinuousMap.id X).prodMk (ContinuousMap.const X p₀))
          (integralH1.map ⟨Prod.fst, continuous_fst⟩ c) +
        integralH1.map ((ContinuousMap.const P x₀).prodMk (ContinuousMap.id P))
          (integralH1.map ⟨Prod.snd, continuous_snd⟩ c) := by
  let L := Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv (x₀, p₀)
  obtain ⟨g, rfl⟩ := Hurewicz.loopClass_surjective (ψ := ULift.moduleEquiv) (x₀, p₀) c
  induction g using Additive.rec with | ofMul g =>
  obtain ⟨q, rfl⟩ : ∃ q : Path (x₀, p₀) (x₀, p₀),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = g :=
    Path.Homotopic.Quotient.mk_surjective g
  let q₁ : Path (x₀, p₀) (x₀, p₀) := (q.map continuous_fst).prod (Path.refl p₀)
  let q₂ : Path (x₀, p₀) (x₀, p₀) := (Path.refl x₀).prod (q.map continuous_snd)
  rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
  have key : ∀ {g g' : FundamentalGroup (X × P) (x₀, p₀)}, g = g' →
      L (Additive.ofMul g) = L (Additive.ofMul g') := fun h => h ▸ rfl
  rw [map_loopClass (b := (x₀, p₀)) _ q q₁ rfl fun _ => rfl,
    map_loopClass (b := (x₀, p₀)) _ q q₂ rfl fun _ => rfl]
  refine Eq.trans ?_ (map_add L _ _)
  refine key ?_
  show Path.Homotopic.Quotient.mk q =
    (Path.Homotopic.Quotient.mk q₂).trans (Path.Homotopic.Quotient.mk q₁)
  rw [← Path.Homotopic.prod_lift, ← Path.Homotopic.prod_lift,
    Path.Homotopic.comp_prod_eq_prod_comp]
  simp [Path.Homotopic.prod_lift]
  rfl

/-- A self-map of the circle of degree one is an isomorphism on first homology. -/
private theorem bijective_map_of_degree_eq_one {g : C(Circle, Circle)}
    (hg : Circle.degree g = 1) : Bijective (integralH1.map g) := by
  have h := Circle.degree_zpow_mul_zpow g (ContinuousMap.id Circle) 1 (-1)
  rw [hg, Circle.degree_id] at h
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero (h.trans (by norm_num))
  have e : ∀ u, g u = Circle.exp (φ u) * u := fun u => by
    have := hφ u
    simp only [ContinuousMap.coe_mk, zpow_one, zpow_neg, ContinuousMap.id_apply] at this
    rw [← this, inv_mul_cancel_right]
  have hid : g.Homotopic (ContinuousMap.id Circle) := ⟨{
    toFun := fun x => Circle.exp ((1 - (x.1 : ℝ)) * φ x.2) * x.2
    continuous_toFun := (Circle.exp.continuous.comp (by fun_prop)).mul continuous_snd
    map_zero_left := fun u => by simp [e]
    map_one_left := fun u => by simp }⟩
  rw [integralH1.map_eq_of_homotopic hid, integralH1.map_id]
  exact bijective_id

/-- The crossings have a radius within which the second sphere is the fibres over them. -/
private theorem exists_thin_crossed (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    (hfin : (sphereCore F ∩ sphereCore F').Finite)
    (hcross : ∀ p : S2, F (p, 0) ∈ sphereCore F' → ∃ U, IsOpen U ∧ F (p, 0) ∈ U ∧
      sphereCore F' ∩ U = F '' ({p} ×ˢ univ) ∩ U) :
    ∃ r > 0, ∀ q : SphereModel, ‖q.2‖ < r →
      (F q ∈ sphereCore F' ↔ F (q.1, 0) ∈ sphereCore F') := by
  choose U hUo hpU hU using hcross
  let P : Set S2 := {p | F (p, 0) ∈ sphereCore F'}
  have hP : P.Finite := by
    refine (hfin.preimage fun a _ b _ h => (Prod.ext_iff.1 (hF.injective h)).1 :
      ((fun p : S2 => F (p, 0)) ⁻¹' (sphereCore F ∩ sphereCore F')).Finite).subset ?_
    exact fun p hp => ⟨⟨(p, 0), rfl, rfl⟩, hp⟩
  have := hP.fintype
  let C : Set M.carrier := sphereCore F' ∩ (⋃ p : P, U p.1 p.2)ᶜ
  have hC : IsCompact C := by
    exact (hF'.isClosed_core.inter (isOpen_iUnion fun p => hUo _ _).isClosed_compl).isCompact
  have hd : Disjoint C (sphereCore F) := disjoint_left.2 fun y hy hyF => by
    obtain ⟨⟨p, v⟩, hv, rfl⟩ := hyF
    obtain rfl : v = 0 := hv
    exact hy.2 (mem_iUnion.2 ⟨⟨p, hy.1⟩, hpU p hy.1⟩)
  obtain ⟨r₀, hr₀, hr₀C⟩ := exists_thin_disjoint hF.isOpenEmbedding.continuous hC hd
  -- small fibres over the crossings stay in their neighbourhoods
  obtain ⟨r₁, hr₁, hr₁U⟩ : ∃ r₁ > 0, ∀ (p : P) (v : R2), ‖v‖ < r₁ → F (p.1, v) ∈ U p.1 p.2 := by
    have hn : (⋂ p : P, (fun v : R2 => F (p.1, v)) ⁻¹' U p.1 p.2) ∈ 𝓝 (0 : R2) :=
      iInter_mem.2 fun p => ((hUo _ _).preimage
        (hF.isOpenEmbedding.continuous.comp (Continuous.prodMk_right _))).mem_nhds (hpU _ p.2)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hn
    exact ⟨r, hr, fun p v hv => mem_iInter.1 (hball (mem_ball_zero_iff.2 hv)) p⟩
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨p, hp⟩ := mem_iUnion.1 (not_not.1 fun hn =>
      hr₀C q (hq.trans_le (min_le_left _ _)) ⟨h, hn⟩)
    have h2 : F q ∈ F '' ({p.1} ×ˢ univ) ∩ U p.1 p.2 := hU p.1 p.2 ▸ ⟨h, hp⟩
    obtain ⟨q', hq', he⟩ := h2.1
    rw [← hF.injective he, show q'.1 = p.1 from hq'.1]
    exact p.2
  · have h2 : F q ∈ F '' ({q.1} ×ˢ univ) ∩ U q.1 h :=
      ⟨⟨q, ⟨rfl, trivial⟩, rfl⟩, hr₁U ⟨q.1, h⟩ q.2 (hq.trans_le (min_le_right _ _))⟩
    rw [← hU q.1 h] at h2
    exact h2.1

/-- Two submodules cut out by surjective functionals to `ℤ` are equal when one contains the
other. -/
private theorem ker_eq_of_le {H A B : Type} [AddCommGroup H] [AddCommGroup A] [AddCommGroup B]
    [Module ℤ H] [Module ℤ A] [Module ℤ B] (φ : H →ₗ[ℤ] A) (ψ : H →ₗ[ℤ] B) (hφ : Surjective φ)
    (hψ : Surjective ψ) (eA : A ≃ₗ[ℤ] ℤ) (eB : B ≃ₗ[ℤ] ℤ)
    (h : LinearMap.ker ψ ≤ LinearMap.ker φ) : LinearMap.ker φ = LinearMap.ker ψ := by
  refine le_antisymm (fun x hx => ?_) h
  obtain ⟨g, hg⟩ := hψ (eB.symm 1)
  have hx' : x - eB (ψ x) • g ∈ LinearMap.ker ψ := by
    rw [LinearMap.mem_ker, map_sub, map_zsmul, hg, ← map_zsmul, zsmul_one, Int.cast_id,
      eB.symm_apply_apply, sub_self]
  have hc : eB (ψ x) * eA (φ g) = 0 := by
    have := congrArg eA (LinearMap.mem_ker.1 (h hx'))
    rwa [map_sub, LinearMap.mem_ker.1 hx, zero_sub, map_neg, map_zsmul, map_zsmul, map_zero,
      neg_eq_zero, smul_eq_mul] at this
  rcases mul_eq_zero.1 hc with h0 | h0
  · exact LinearMap.mem_ker.2 (eB.injective (h0.trans (map_zero eB).symm))
  · obtain ⟨y, hy⟩ := hφ (eA.symm 1)
    have hy' : y - eB (ψ y) • g ∈ LinearMap.ker ψ := by
      rw [LinearMap.mem_ker, map_sub, map_zsmul, hg, ← map_zsmul, zsmul_one, Int.cast_id,
        eB.symm_apply_apply, sub_self]
    have := congrArg eA (LinearMap.mem_ker.1 (h hy'))
    rw [map_sub, hy, map_zsmul, map_sub, eA.apply_symm_apply, map_zsmul, h0, smul_zero,
      sub_zero, map_zero] at this
    exact absurd this one_ne_zero

/-- The boundary to the tube of a sphere is onto when its complement has no first homology. -/
private theorem surjective_bd (hF : IsSphereTube M F)
    (h1 : Subsingleton (integralH1 ↥(sphereCore F)ᶜ)) :
    Surjective (hF.isCoverSquare.bd Zc 1) := by
  intro y
  refine (hF.isCoverSquare.exists_bd_eq_iff Zc 1 y).2 ⟨h1.elim _ _, ?_⟩
  have : Subsingleton (subspaceHomology Zc (range F) 1) := by
    have hR : SimplyConnectedSpace R2 := SimplyConnectedSpace.ofContractible _
    have := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
      (X := R2) (A₀ := Zc) ULift.moduleEquiv
    exact ((singularHomologyLinearEquivOfHomeomorph Zc 1
      hF.isOpenEmbedding.isEmbedding.toHomeomorph.symm).trans
      (LinearEquiv.ofBijective _ bijective_map_snd)).toEquiv.subsingleton
  exact Subsingleton.elim _ _

/-- **A map to the circle off two spheres which winds once about the first makes the classes off
them agree**, when they cross along fibres and neither complement has first homology. -/
theorem classesOff_eq_of_circleMap (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    (hfin : (sphereCore F ∩ sphereCore F').Finite)
    (hcross : ∀ p : S2, F (p, 0) ∈ sphereCore F' → ∃ U, IsOpen U ∧ F (p, 0) ∈ U ∧
      sphereCore F' ∩ U = F '' ({p} ×ˢ univ) ∩ U)
    (h1 : Subsingleton (integralH1 ↥(sphereCore F)ᶜ))
    (h1' : Subsingleton (integralH1 ↥(sphereCore F')ᶜ))
    {f : M.carrier → Circle} (hf : ContinuousOn f (sphereCore F ∪ sphereCore F')ᶜ)
    (hw : ∀ (s : S2) (r : ℝ), 0 < r → (∀ v : R2, ‖v‖ ≤ r → F (s, v) ∉ sphereCore F') →
      Circle.winding (fun z => f (F (s, planeVector z))) 0 r = 1) :
    classesOff (sphereCore F) = classesOff (sphereCore F') := by
  obtain ⟨δ, hδ, hthin⟩ := exists_thin_crossed hF hF' hfin hcross
  -- the thinner tube
  let G : SphereModel → M.carrier := thinSphere δ F
  have hG : IsSphereTube M G := hF.thin hδ
  have hcore : sphereCore G = sphereCore F := sphereCore_thinSphere F hδ
  have hGF : ∀ q, G q ∈ sphereCore F' ↔ F (q.1, 0) ∈ sphereCore F' := fun q =>
    hthin _ (norm_squash_lt hδ q.2)
  let W : Set S2 := {x | F (x, 0) ∉ sphereCore F'}
  have hWfin : Wᶜ.Finite := by
    refine (hfin.preimage fun a _ b _ h => (Prod.ext_iff.1 (hF.injective h)).1 :
      ((fun p : S2 => F (p, 0)) ⁻¹' (sphereCore F ∩ sphereCore F')).Finite).subset ?_
    exact fun p hp => ⟨⟨(p, 0), rfl, rfl⟩, not_not.1 hp⟩
  suffices hle : classesOff (sphereCore F') ≤ classesOff (sphereCore F) by
    have hker : ∀ {H : SphereModel → M.carrier} (hH : IsSphereTube M H),
        classesOff (sphereCore H) = LinearMap.ker ((hH.isCoverSquare.bd Zc 1).comp
          (univHomologyEquiv Zc 2).symm.toLinearMap) := fun hH => by
      ext x
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, hH.bd_eq_zero_iff,
        LinearEquiv.apply_symm_apply]
    have hZ : ∀ {H : SphereModel → M.carrier} (hH : IsSphereTube M H),
        Nonempty (subspaceHomology Zc ((sphereCore H)ᶜ ∩ range H) 1 ≃ₗ[ℤ] ℤ) := fun hH => by
      obtain ⟨eQ, -⟩ := hH.exists_meetHomeomorph
      have : PathConnectedSpace ↥({0}ᶜ : Set R2) :=
        isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank
          (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0)
      obtain ⟨e⟩ := nonempty_homologyOne_punctured_plane
      exact ⟨(singularHomologyLinearEquivOfHomeomorph Zc 1 eQ.symm).trans
        ((LinearEquiv.ofBijective _ bijective_map_snd).trans e)⟩
    rw [hker hF, hker hF'] at hle ⊢
    obtain ⟨eA⟩ := hZ hF
    obtain ⟨eB⟩ := hZ hF'
    exact ker_eq_of_le _ _ ((surjective_bd hF h1).comp (univHomologyEquiv Zc 2).symm.surjective)
      ((surjective_bd hF' h1').comp (univHomologyEquiv Zc 2).symm.surjective) eA eB hle
  rintro _ ⟨v, rfl⟩
  rw [← hcore]
  -- the squares
  let P : Set M.carrier := sphereCore F ∩ sphereCore F'
  have hU := hG.isClosed_core.isOpen_compl
  have hV := hF'.isClosed_core.isOpen_compl
  have sq2 : IsCoverSquare (sphereCore F ∪ sphereCore F')ᶜ (sphereCore G)ᶜ (sphereCore F')ᶜ Pᶜ :=
    ⟨hU, hV, hcore.symm ▸ (compl_union _ _).symm, hcore.symm ▸ (compl_inter _ _).symm⟩
  have sq3 : IsCoverSquare ((sphereCore G)ᶜ ∩ ((sphereCore F')ᶜ ∩ range G)) (sphereCore G)ᶜ
      ((sphereCore F')ᶜ ∩ range G) Pᶜ := by
    refine ⟨hU, hV.inter hG.isOpenEmbedding.isOpen_range, rfl, ?_⟩
    ext y
    have := @image_subset_range _ _ G {q | q.2 = 0} y
    simp only [P, ← hcore, mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  have m2A : MapsTo (ContinuousMap.id M.carrier) (sphereCore G)ᶜ (sphereCore G)ᶜ := fun _ h => h
  have m2B : MapsTo (ContinuousMap.id M.carrier) ((sphereCore F')ᶜ ∩ range G) (sphereCore F')ᶜ :=
    fun _ h => h.1
  have m1B : MapsTo (ContinuousMap.id M.carrier) ((sphereCore F')ᶜ ∩ range G) (range G) :=
    fun _ h => h.2
  let x := subspaceHomologyIncl Zc sq2.right_subset 2 v
  have n2 := sq3.bd_map Zc sq2 (ContinuousMap.id M.carrier) m2A m2B 1 x
  have n1 := sq3.bd_map Zc hG.isCoverSquare (ContinuousMap.id M.carrier) m2A m1B 1 x
  have h2 : subspaceHomologyMap Zc (ContinuousMap.id M.carrier) (sq3.mapsTo_inter sq2 m2A m2B) 1
      (sq3.bd Zc 1 x) = 0 := by
    rw [← n2, LinearMap.congr_fun (subspaceHomologyMap_id Zc Pᶜ 2) x]
    exact sq2.bd_incl_right Zc 1 v
  suffices he : sq3.bd Zc 1 x = 0 by
    rw [he, map_zero, hG.bd_eq_zero_iff] at n1
    convert n1 using 1
    show _ = univHomologyEquiv Zc 2 (subspaceHomologyIncl Zc (subset_univ Pᶜ) 2
      (subspaceHomologyIncl Zc sq2.right_subset 2 v))
    rw [subspaceHomologyIncl_incl, univHomologyEquiv_incl]
    rfl
  -- the meet of the three is a product
  have hWo : IsOpen W := hF'.isClosed_core.isOpen_compl.preimage
    (hF.isOpenEmbedding.continuous.comp (by fun_prop))
  have hr : range (fun q : W × ↥({0}ᶜ : Set R2) => G ((q.1 : S2), (q.2 : R2))) =
      (sphereCore G)ᶜ ∩ ((sphereCore F')ᶜ ∩ range G) := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨fun hc => q.2.2 (hG.mem_core_iff.1 hc), fun hc => q.1.2 ((hGF _).1 hc), _, rfl⟩
    · rintro ⟨hc, hc', ⟨s, w⟩, rfl⟩
      exact ⟨(⟨s, fun h => hc' ((hGF (s, w)).2 h)⟩, ⟨w, fun hw => hc (hG.mem_core_iff.2 hw)⟩), rfl⟩
  let eQ : W × ↥({0}ᶜ : Set R2) ≃ₜ ↥((sphereCore G)ᶜ ∩ ((sphereCore F')ᶜ ∩ range G)) :=
    ((hG.isOpenEmbedding.isEmbedding.comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)).toHomeomorph).trans
        (Homeomorph.setCongr hr)
  obtain ⟨s₀, r, hr0, hd⟩ := hG.exists_meridian_avoiding hF'.isClosed_core (hcore.symm ▸ hfin)
  have hs₀ : s₀ ∈ W := fun h => hd 0 (by simpa using hr0.le) ((hGF (s₀, 0)).2 h)
  have := EuclideanSpace.pathConnectedSpace_sphere 1
  have hWp : IsPathConnected W := by
    refine ⟨s₀, hs₀, fun {y} hy => ?_⟩
    simpa using joinedIn_compl_finite (E := R2) (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hWfin
      (x := s₀) (y := y) (not_not.2 hs₀) (not_not.2 hy)
      (by simp [PreconnectedSpace.connectedComponent_eq_univ])
  have : PathConnectedSpace W := isPathConnected_iff_pathConnectedSpace.1 hWp
  have hpp : PathConnectedSpace ↥({0}ᶜ : Set R2) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0)
  let c : C(Circle, ↥({0}ᶜ : Set R2)) :=
    ⟨fun θ => ⟨r • circleVector θ, smul_ne_zero hr0.ne' fun h0 => by
      simpa [h0] using norm_circleVector θ⟩,
      (contMDiff_circleVector.continuous.const_smul r).subtype_mk _⟩
  have hc : Bijective (integralH1.map c) := by
    obtain ⟨g, hg⟩ := exists_homotopyEquiv_punctured R2
    let σ : ↥({0}ᶜ : Set R2) ≃ₜ ↥({0}ᶜ : Set R2) :=
      (Homeomorph.smulOfNeZero r hr0.ne').subtype fun v => by simp [hr0.ne']
    let E := (Circle.homeomorphSphere.toHomotopyEquiv.trans g).trans σ.toHomotopyEquiv
    rw [← show E.toFun = c from
      ContinuousMap.ext fun θ => Subtype.ext (congrArg (r • ·) (hg _))]
    exact (singularHomologyLinearEquivOfHomotopyEquiv Zc 1 E).bijective
  obtain ⟨e, he'⟩ := (singularHomologyLinearEquivOfHomeomorph Zc 1 eQ).surjective (sq3.bd Zc 1 x)
  have hsplit := homologyOne_prod_eq (⟨s₀, hs₀⟩ : W) (c 1) e
  -- the part along the sphere dies in the tube off the second sphere
  have hfst : integralH1.map (⟨Prod.fst, continuous_fst⟩ : C(W × ↥({0}ᶜ : Set R2), W)) e = 0 := by
    let pr : C(↥((sphereCore F')ᶜ ∩ range G), W) :=
      ⟨fun y => ⟨(hG.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨y, y.2.2⟩).1, fun h =>
          y.2.1 (by
            have := (hGF (hG.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨y, y.2.2⟩)).2 h
            rwa [show G (hG.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨y, y.2.2⟩) = y from
              congrArg Subtype.val (hG.isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply
                ⟨(y : M.carrier), y.2.2⟩)] at this)⟩,
        ((continuous_fst.comp (hG.isOpenEmbedding.isEmbedding.toHomeomorph.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _)))).subtype_mk _⟩
    have h0 : integralH1.map (pr.comp (restrictPair (ContinuousMap.id M.carrier)
        sq3.subset_right)) (sq3.bd Zc 1 x) = 0 := by
      rw [integralH1.map_comp_apply]
      exact (congrArg (integralH1.map pr) (sq3.incl_right_bd Zc 1 x)).trans (map_zero _)
    rw [← he'] at h0
    refine Eq.trans ?_ ((integralH1.map_comp_apply _ _ e).trans h0)
    refine LinearMap.congr_fun (congrArg integralH1.map (ContinuousMap.ext fun q => ?_)) e
    exact Subtype.ext (congrArg Prod.fst
      (hG.isOpenEmbedding.isEmbedding.toHomeomorph.symm_apply_apply ((q.1 : S2), (q.2 : R2)))).symm
  rw [hfst, map_zero, zero_add] at hsplit
  obtain ⟨β, hβ⟩ := hc.2 (integralH1.map ⟨Prod.snd, continuous_snd⟩ e)
  -- so it is a multiple of the meridian, on which the map winds
  let μ : C(Circle, ↥(sphereCore F ∪ sphereCore F')ᶜ) :=
    ⟨fun θ => ⟨G (s₀, r • circleVector θ), fun h => h.elim
      (fun h => (c θ).2 (show r • circleVector θ = 0 from
        hG.mem_core_iff.1 (hcore.symm ▸ h))) fun h => hs₀ ((hGF _).1 h)⟩,
      (hG.isOpenEmbedding.continuous.comp (continuous_const.prodMk
        (contMDiff_circleVector.continuous.const_smul r))).subtype_mk _⟩
  have hμ : integralH1.map μ β = 0 := by
    refine Eq.trans ?_ h2
    rw [← he', hsplit, ← hβ]
    let sl : C(↥({0}ᶜ : Set R2), W × ↥({0}ᶜ : Set R2)) :=
      (ContinuousMap.const _ (⟨s₀, hs₀⟩ : W)).prodMk (ContinuousMap.id _)
    let eQc : C(W × ↥({0}ᶜ : Set R2),
      ↥((sphereCore G)ᶜ ∩ ((sphereCore F')ᶜ ∩ range G))) := ⟨eQ, eQ.continuous⟩
    let inc := restrictPair (ContinuousMap.id M.carrier) (sq3.mapsTo_inter sq2 m2A m2B)
    have hcomp : inc.comp (eQc.comp (sl.comp c)) = μ :=
      ContinuousMap.ext fun θ => Subtype.ext rfl
    rw [← hcomp, integralH1.map_comp_apply, integralH1.map_comp_apply, integralH1.map_comp_apply]
    rfl
  have hdeg : Circle.degree (⟨fun θ => f (μ θ), hf.comp_continuous
      (continuous_subtype_val.comp μ.continuous) fun θ => (μ θ).2⟩ : C(Circle, Circle)) = 1 := by
    let ρ : ℝ := δ / √(1 + r ^ 2) * r
    have hρ : 0 < ρ := mul_pos (div_pos hδ (Real.sqrt_pos.2 (by positivity))) hr0
    have hρd : ρ < δ := by
      have h1 : ‖squash δ (r • circleVector (1 : Circle))‖ = ρ := by
        rw [norm_squash hδ, norm_smul, norm_circleVector, mul_one, Real.norm_of_nonneg hr0.le]
      exact h1 ▸ norm_squash_lt hδ _
    have hsq : ∀ θ : Circle, squash δ (r • circleVector θ) = ρ • circleVector θ := fun θ => by
      rw [squash, norm_smul, norm_circleVector, mul_one, Real.norm_of_nonneg hr0.le, smul_smul]
    have e : ∀ u : Circle, planeVector (0 + ρ * u) = ρ • circleVector u := fun u => by
      rw [zero_add, ← Complex.real_smul, map_smul]; rfl
    refine Eq.trans ?_ (hw s₀ ρ hρ fun w hw' => fun hmem =>
      hs₀ ((hthin (s₀, w) (hw'.trans_lt hρd)).1 hmem))
    unfold Circle.winding
    have hfun : (fun u : Circle => f (F (s₀, planeVector (0 + ρ * u)))) = fun θ => f (μ θ) := by
      funext u
      rw [e, ← hsq]
      rfl
    rw [dif_pos (hfun ▸ (hf.comp_continuous (continuous_subtype_val.comp μ.continuous)
      fun θ => (μ θ).2))]
    exact congrArg Circle.degree (ContinuousMap.ext fun θ => (congrFun hfun θ).symm)
  have hinj : Injective (integralH1.map μ) := fun a b hab => by
    refine (bijective_map_of_degree_eq_one hdeg).1 ?_
    let fQ : C(↥(sphereCore F ∪ sphereCore F')ᶜ, Circle) :=
      ⟨fun y => f y, continuousOn_iff_continuous_domRestrict.1 hf⟩
    exact (integralH1.map_comp_apply fQ μ a).trans
      ((congrArg (integralH1.map fQ) hab).trans (integralH1.map_comp_apply fQ μ b).symm)
  have hβ0 : β = 0 := hinj (hμ.trans (map_zero _).symm)
  rw [hβ0, map_zero] at hβ
  rw [← hβ, map_zero] at hsplit
  rw [← he', hsplit, map_zero]

end HandleCalculus.Wall
