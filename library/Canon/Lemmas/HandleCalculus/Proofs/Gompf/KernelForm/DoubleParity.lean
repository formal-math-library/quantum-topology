/-
The self-intersection of the cycle of a curve of a surface.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Double
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Parity
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SplitCycle
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.HomologyChangeOfRing

/-!
# The self-intersection of the cycle of a curve

The cycle of a turned curve of a surface is twice another one after the surgery along the core of
its tube, and this half crosses the new sphere.  So the self-intersection of the cycle is four times
a number which is even if and only if the tube is good.

## Main definitions

* `Canon.EdgeTwist.modTwo`: homology classes modulo two.

## Main results

* `HandleCalculus.Gompf.closedForm_modTwo`: intersection numbers modulo two.
* `HandleCalculus.Gompf.notMem_range_of_disc`: classes that cross a sphere.
* `HandleCalculus.Gompf.exists_isDouble`: the cycle of a curve, with its self-intersection.
-/

open Set Function Topology Metric Canon Canon.EdgeTwist Finsupp
open HandleCalculus.Wall
open FurtherTheorems.StableTheory (AgreeOff)
open Manifold.CircleSurgery (circleVector norm_circleVector)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Canon.EdgeTwist

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {k : ℕ}

/-- Cycles of the same class differ by a boundary. -/
theorem exists_boundary_eq_of_relClass_eq {η : EdgeTwist X R} {a b : TwistedChains X R (k + 1)}
    {ha : a ∈ relCycles η.boundary (twistedWithin R univ) (fun _ => ⊥) (k + 1)}
    {hb : b ∈ relCycles η.boundary (twistedWithin R univ) (fun _ => ⊥) (k + 1)}
    (h : relClass η.boundary (twistedWithin R univ) (fun _ => ⊥) (k + 1) ⟨a, ha⟩ =
      relClass _ _ _ (k + 1) ⟨b, hb⟩) : ∃ w, a - b = η.boundary (k + 1) w := by
  rw [← sub_eq_zero, ← map_sub, relClass_eq_zero] at h
  obtain ⟨w, -, h⟩ := h
  exact ⟨w, sub_eq_zero.1 h⟩

/-- The only twist modulo two is the trivial one. -/
theorem eq_trivial (θ : EdgeTwist X (ZMod 2)) : θ = EdgeTwist.trivial X (ZMod 2) :=
  Published2.Links.LocalCoefficients.edgeTwist_ext fun _ => Subsingleton.elim _ _

variable (θ : EdgeTwist X R) (ε : R →+* ZMod 2)

/-- The chains modulo two commute with the boundary. -/
theorem mapCoeffs_boundary_zmod (k : ℕ) (c : TwistedChains X R (k + 1)) :
    mapCoeffs ε k (θ.boundary k c) =
      (EdgeTwist.trivial X (ZMod 2)).boundary k (mapCoeffs ε (k + 1) c) := by
  rw [boundary_mapCoeffs, eq_trivial (θ.mapRing ε)]

/-- The homology modulo two does not depend on the twist. -/
def modTwo (k : ℕ) :
    θ.Homology univ k →ₛₗ[ε] (EdgeTwist.trivial X (ZMod 2)).Homology univ k :=
  relMap (mapCoeffs ε) (fun _ _ h => mapCoeffs_mem_within ε h)
    (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _)
    (θ.mapCoeffs_boundary_zmod ε) k

/-- The map of chains modulo two induced by a map of systems. -/
theorem SystemMap.mapCoeffs_chainMap {θ : EdgeTwist X R} {θ' : EdgeTwist Y R}
    (F : SystemMap θ θ' (RingHom.id R)) (c : TwistedChains X R k) :
    mapCoeffs ε k (F.chainMap k c) = pushTwisted (ZMod 2) F.map k (mapCoeffs ε k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single τ a =>
    have h : ε (F.unit (τ (simplexVertex 0))) = 1 :=
      congrArg Units.val (Subsingleton.elim (Units.map (ε : R →* ZMod 2) (F.unit _)) 1)
    rw [F.chainMap_single, mapCoeffs_single, mapCoeffs_single, pushTwisted_single, map_mul, h,
      mul_one, RingHom.id_apply]

/-- A turn for a twist is one for its inverse. -/
theorem IsTurn.inv {θ : EdgeTwist Y R} {f : C(X, Y)} {K : C(I × X, Y)} (h : θ.IsTurn f K) :
    θ.inv.IsTurn f K :=
  ⟨h.apply_zero, h.apply_one, fun x => by
    show (θ.val (trackSimplex K x))⁻¹ = -1
    rw [h.val_track, inv_neg_one]⟩

end Canon.EdgeTwist

namespace HandleCalculus.Gompf

variable {M : ClosedFour} {R : Type} [CommRing R]

section ModTwo

variable (ε : R →+* ZMod 2) {U : Set M.carrier}

/-- The classes modulo two of an open part in the manifold. -/
def modTwoIn (U : Set M.carrier) (κ : EdgeTwist U R) (v : κ.Homology univ 2) :
    (EdgeTwist.trivial M.carrier (ZMod 2)).Homology univ 2 :=
  pushHomology (EdgeTwist.trivial M.carrier (ZMod 2)) (subtypeInclusion U) 2 (κ.modTwo ε 2 v)

/-- The class modulo two of a cycle. -/
theorem modTwoIn_relClass (κ : EdgeTwist U R) {c : TwistedChains U R 2}
    (hc : c ∈ relCycles κ.boundary (twistedWithin R univ) (fun _ => ⊥) 2) :
    ∃ hz, modTwoIn ε U κ (relClass _ _ _ 2 ⟨c, hc⟩) =
      relClass (EdgeTwist.trivial M.carrier (ZMod 2)).boundary (twistedWithin (ZMod 2) univ)
        (fun _ => ⊥) 2 ⟨pushTwisted (ZMod 2) (subtypeInclusion U) 2 (mapCoeffs ε 2 c), hz⟩ :=
  ⟨_, rfl⟩

/-- The **intersection numbers modulo two**. -/
theorem closedForm_modTwo (hU : IsOpen U) {θ η : EdgeTwist U R} (h : η = θ.inv)
    (x : θ.Homology univ 2) (y : η.Homology univ 2) :
    closedForm M (ZMod 2) (modTwoIn ε U θ x) (modTwoIn ε U η y) = ε (twistedForm hU h x y) := by
  refine (closedForm_push hU Subtype.val_injective (g := id) (fun _ => rfl)
    (fun u _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph u)
    (fun u _ => Manifold.Orientation.preservesAt_id _ u) _ _).trans ?_
  have key : ∀ {κ κ' : EdgeTwist U (ZMod 2)} (_ : θ.mapRing ε = κ) (_ : η.mapRing ε = κ')
      (h' : κ' = κ.inv)
      (hb : ∀ k (c : TwistedChains U R (k + 1)),
        mapCoeffs ε k (θ.boundary k c) = κ.boundary k (mapCoeffs ε (k + 1) c))
      (hb' : ∀ k (c : TwistedChains U R (k + 1)),
        mapCoeffs ε k (η.boundary k c) = κ'.boundary k (mapCoeffs ε (k + 1) c)),
      twistedForm hU h'
        (relMap (mapCoeffs ε) (fun _ _ h => mapCoeffs_mem_within ε h)
          (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _) hb 2 x)
        (relMap (mapCoeffs ε) (fun _ _ h => mapCoeffs_mem_within ε h)
          (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _) hb' 2 y) =
      ε (twistedForm hU h x y) := by
    rintro _ _ rfl rfl h' hb hb'
    exact twistedForm_mapRing hU h ε h' x y
  exact key (eq_trivial _) (eq_trivial _) _ _ _

end ModTwo

/-- **Classes that cross a sphere.**  A chain off the core of a sphere tube, closed by a disc of the
tube, is not homologous to a cycle off the core. -/
theorem notMem_range_of_disc {F : SphereModel → M.carrier} (hF : IsSphereTube M F)
    {D : C(UnitDisc, M.carrier)} {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hD : ∀ w, D w = F (p, w)) {r : R} (hr : r ≠ 0) {a : TwistedChains M.carrier R 2}
    (ha : a ∈ twistedWithin R (sphereCore F)ᶜ 2) {z : TwistedChains UnitDisc R 2}
    (hz : (EdgeTwist.trivial _ R).boundary 1 z = r • pushTwisted R rim 1 (single circleEdge 1))
    (hv : a - pushTwisted R D 2 z ∈
      relCycles (EdgeTwist.trivial M.carrier R).boundary (twistedWithin R univ) (fun _ => ⊥) 2) :
    relClass _ _ _ 2 ⟨_, hv⟩ ∉ LinearMap.range (pushHomology (EdgeTwist.trivial M.carrier R)
      (inclOf (sphereCore F)ᶜ) 2) := by
  rintro ⟨u, hu⟩
  obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective u
  have hFo := hF.isOpenEmbedding
  obtain ⟨hcM, hcu⟩ := pushAlong_relClass (θ := EdgeTwist.trivial M.carrier R) rfl ⟨c, hc⟩
  obtain ⟨w, hw⟩ := exists_boundary_eq_of_relClass_eq (hcu.symm.trans hu)
  have hc' : pushTwisted R (inclOf (sphereCore F)ᶜ) 2 c ∈ twistedWithin R (sphereCore F)ᶜ 2 :=
    pushTwisted_mem_within _ (fun x _ => x.2) hc.1
  have hz' : pushTwisted R D 2 z ∈ twistedWithin R (range F) 2 :=
    pushTwisted_mem_within D (show MapsTo D univ (range F) from fun w _ => ⟨(p, w), (hD w).symm⟩)
      (twistedWithin_univ (R := R).ge trivial)
  obtain ⟨b, hb, hdb⟩ := (EdgeTwist.trivial M.carrier R).exists_boundary_eq_of_sub
    hF.isClosed_core.isOpen_compl hFo.isOpen_range (compl_subset_iff_union.1 (by
      rw [compl_compl]
      exact image_subset_range _ _)) (sub_mem ha hc') hz' (r := -w) (by
      rw [map_neg, ← hw]
      abel)
  -- the circle of the disc would bound off the core in the tube
  let E : C({q : SphereModel // q.2 ≠ 0}, M.carrier) :=
    ⟨fun q => F q, hFo.continuous.comp continuous_subtype_val⟩
  have hE : IsEmbedding E := hFo.isEmbedding.comp IsEmbedding.subtypeVal
  have hrange : (sphereCore F)ᶜ ∩ range F ⊆ range E := by
    rintro _ ⟨hx, q, rfl⟩
    exact ⟨⟨q, fun hq => hx ⟨q, hq, rfl⟩⟩, rfl⟩
  obtain ⟨b, rfl⟩ := exists_pushTwisted_eq_of_range hE (twistedWithin_mono hrange hb)
  have hrim : ∀ s, (rim s : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun s h => by
    have h1 := norm_circleVector s
    rw [show circleVector s = 0 from h, norm_zero] at h1
    exact zero_ne_one h1
  let γ : C(Circle, {q : SphereModel // q.2 ≠ 0}) :=
    ⟨fun s => ⟨(p, rim s), hrim s⟩, (continuous_const.prodMk
      (continuous_subtype_val.comp rim.continuous)).subtype_mk _⟩
  let q : C({q : SphereModel // q.2 ≠ 0}, Circle) := Circle.ofNonzero.comp
    ⟨fun q => ⟨Complex.orthonormalBasisOneI.repr.symm q.1.2,
      (map_ne_zero_iff _ (LinearIsometryEquiv.injective _)).2 q.2⟩, by fun_prop⟩
  refine boundary_ne_smul_circleEdge (γ := γ) (q := q) (fun s => ?_) hr b ?_
  · refine Eq.trans (congrArg Circle.ofNonzero (Subtype.ext ?_)) (Circle.ofNonzero_toNonzero s)
    exact Complex.orthonormalBasisOneI.repr.symm_apply_apply _
  · have h1 : (EdgeTwist.trivial M.carrier R).boundary 1 (pushTwisted R D 2 z) =
        r • pushTwisted R (D.comp rim) 1 (single circleEdge 1) := by
      rw [← boundary_pushTwisted, pushTwisted_comp, ← map_smul]
      exact congrArg (pushTwisted R D 1) hz
    have h2 : (EdgeTwist.trivial M.carrier R).boundary 1
        (pushTwisted R (inclOf (sphereCore F)ᶜ) 2 c) = 0 := by
      rw [← boundary_pushTwisted]
      exact (congrArg _ hc.2).trans (map_zero _)
    have h3 : (EdgeTwist.trivial M.carrier R).boundary 1 (a - pushTwisted R D 2 z) = 0 := hv.2
    rw [map_sub, h2, sub_zero, sub_eq_zero.1 ((map_sub _ _ _).symm.trans h3), h1,
      ← boundary_pushTwisted] at hdb
    refine pushTwisted_injective hE.injective (hdb.trans ?_)
    rw [map_smul, ← pushTwisted_comp]
    exact congrArg (fun g => r • pushTwisted R g 1 _) (ContinuousMap.ext fun s => hD _)

section Carried

variable {M' : ClosedFour} {Y P : Type} [TopologicalSpace Y] [NormedAddCommGroup P]
  [NormedSpace ℝ P] {f : C(M.carrier, Y)} {W : Set Y} {θ : EdgeTwist W R}
  {T : CircleModel → M.carrier} {F : SphereModel → M'.carrier} {h : M.carrier → M'.carrier}
  {K : C(I × Circle, f ⁻¹' W)} (ε : R →+* ZMod 2)

/-- The half of the cycle of a curve modulo two. -/
theorem IsHalf.exists_modTwo_eq {S : CarriedSystem f θ F h} {κ : EdgeTwist (S.map ⁻¹' W) R} {r : R}
    {y : TwistedChains (f ⁻¹' W) R 2} {v : κ.Homology univ 2} (hv : IsHalf S r y v) :
    ∃ z, (EdgeTwist.trivial _ (ZMod 2)).boundary 1 z =
        ε r • pushTwisted (ZMod 2) rim 1 (single circleEdge 1) ∧
      ∃ hv', modTwoIn ε _ κ v = relClass _ _ _ 2
        ⟨pushTwisted (ZMod 2) ((subtypeInclusion _).comp S.incl) 2 (mapCoeffs ε 2 y) -
          pushTwisted (ZMod 2) ((subtypeInclusion _).comp (S.disc.comp circleSlice)) 2 z, hv'⟩ := by
  obtain ⟨z, hz, hv, rfl⟩ := hv
  refine ⟨mapCoeffs ε 2 z, ?_, ?_⟩
  · rw [← mapCoeffs_boundary_zmod ((κ.comap S.disc).comap circleSlice), hz, map_smulₛₗ,
      Published2.Links.LocalCoefficients.mapCoeffs_pushTwisted, mapCoeffs_single, map_one]
  · obtain ⟨h1, h2⟩ := modTwoIn_relClass ε κ hv
    have h3 : pushTwisted (ZMod 2) (subtypeInclusion _) 2 (mapCoeffs ε 2
        (pushTwisted R S.incl 2 y - pushTwisted R S.disc 2 (pushTwisted R circleSlice 2 z))) =
      pushTwisted (ZMod 2) ((subtypeInclusion _).comp S.incl) 2 (mapCoeffs ε 2 y) -
          pushTwisted (ZMod 2) ((subtypeInclusion _).comp (S.disc.comp circleSlice)) 2
            (mapCoeffs ε 2 z) := by
      simp only [map_sub, Published2.Links.LocalCoefficients.mapCoeffs_pushTwisted,
        pushTwisted_comp]
    exact ⟨h3 ▸ h1, h2.trans (congrArg (relClass _ _ _ 2) (Subtype.ext h3))⟩

/-- The halves of the cycles of a curve for two twists are the same modulo two if the chains
are. -/
theorem IsHalf.modTwoIn_eq {S : CarriedSystem f θ F h} {κ κ' : EdgeTwist (S.map ⁻¹' W) R}
    {r r' : R} {y y' : TwistedChains (f ⁻¹' W) R 2} {v : κ.Homology univ 2}
    {v' : κ'.Homology univ 2} (hv : IsHalf S r y v) (hv' : IsHalf S r' y' v') (hr : ε r' = ε r)
    (hy : mapCoeffs ε 2 y' = mapCoeffs ε 2 y) : modTwoIn ε _ κ' v' = modTwoIn ε _ κ v := by
  obtain ⟨z, hz, h1, h2⟩ := hv.exists_modTwo_eq ε
  obtain ⟨z', hz', h1', h2'⟩ := hv'.exists_modTwo_eq ε
  have hD : ((subtypeInclusion (S.map ⁻¹' W)).comp (S.disc.comp circleSlice)).Nullhomotopic :=
    ((contractible_iff_id_nullhomotopic UnitDisc).1 inferInstance).comp_right
      ((subtypeInclusion (S.map ⁻¹' W)).comp (S.disc.comp circleSlice))
  obtain ⟨w, hw⟩ := (EdgeTwist.trivial M'.carrier (ZMod 2)).exists_boundary_eq_of_nullhomotopic hD
    (c := z - z') (by
      refine (map_sub ((EdgeTwist.trivial _ (ZMod 2)).boundary 1) z z').trans ?_
      rw [hz, hz', hr, sub_self])
  rw [h2, h2']
  refine relClass_eq_relClass (w := w) ?_ _ _
  rw [hw, hy, map_sub]
  abel

/-- Classes in the kernel over the open set die in the target. -/
theorem CarriedSystem.pushHomology_modTwoIn (S : CarriedSystem f θ F h)
    {v : S.twist.Homology univ 2} (hv : S.system.homology 2 v = 0) :
    pushHomology (EdgeTwist.trivial Y (ZMod 2)) S.map 2 (modTwoIn ε _ S.twist v) = 0 := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective v
  obtain ⟨h1, h2⟩ := modTwoIn_relClass ε S.twist hc
  obtain ⟨w, -, hw⟩ := relClass_eq_zero.1 hv
  replace hw : S.system.chainMap 2 c = θ.boundary 2 w := sub_eq_zero.1 hw
  have h3 := S.system.mapCoeffs_chainMap ε c
  rw [S.system_map, hw, mapCoeffs_boundary_zmod] at h3
  obtain ⟨h4, h5⟩ := pushAlong_relClass (θ := EdgeTwist.trivial Y (ZMod 2)) (f := S.map) rfl ⟨_, h1⟩
  refine (congrArg _ h2).trans (h5.trans (relClass_eq_zero.2
    ⟨pushTwisted (ZMod 2) (subtypeInclusion W) 3 (mapCoeffs ε 3 w),
      twistedWithin_univ (R := ZMod 2).ge trivial, sub_eq_zero.2 ?_⟩))
  rw [← boundary_pushTwisted]
  refine Eq.trans ?_ (congrArg (pushTwisted (ZMod 2) (subtypeInclusion W) 2) h3.symm)
  exact (pushTwisted_comp _ _ _).symm.trans
    (pushTwisted_comp (subtypeInclusion W) (S.map.restrictPreimage W) _)

/-- **The cycle of a curve of a surface and its self-intersection.**  If a multiple of the turned
curve bounds, the chain can be chosen so that the cycle dies in the target.  Then its intersection
number with the cycle for the inverse twist, of a chain that is the same modulo two, is four times a
number which is even if and only if the tube is good. -/
theorem exists_isDouble [ConnectedSpace M.carrier] (hM : ∀ z : M.carrier, ¬TurnBounds univ z)
    {φ : C(P × ℂ, Y)} (hT : IsCurveTube f φ T) (hn : hT.isCircleTube.coreMap.Nullhomotopic)
    {k : C(Y, M.carrier)} (hk : (k.comp f).Homotopic (.id _)) (hW : IsOpen W)
    (hφ : ∀ p, φ p ∈ W ↔ p.2 ≠ 0) (hθ : ∀ γ : SingularSimplex W 1,
      (∀ t, (γ t : Y) = φ (0, Circle.exp (2 * Real.pi * t 1))) → θ.val γ = -1)
    (hK : ∀ q, (K q : M.carrier) = T (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2)) {r : R}
    (hr : ε r = 1) {y₀ : TwistedChains (f ⁻¹' W) R 2}
    (hy₀ : (θ.comap (f.restrictPreimage W)).boundary 1 y₀ =
      r • pushTwisted R (K.curry 0) 1 (single circleEdge 1))
    (hf : Surjective (pushHomology θ (f.restrictPreimage W) 2)) :
    ∃ y x, IsDouble (θ.comap (f.restrictPreimage W)) K r y x ∧
      pushHomology θ (f.restrictPreimage W) 2 x = 0 ∧
        ∀ r' y' x', IsDouble (θ.inv.comap (f.restrictPreimage W)) K r' y' x' → ε r' = 1 →
          mapCoeffs ε 2 y' = mapCoeffs ε 2 y →
            ∃ n, twistedForm (hW.preimage f.continuous) rfl x x' = 4 * n ∧
              (ε n = 0 ↔ hT.isCircleTube.IsGoodNull) := by
  obtain ⟨M', F, h, e⟩ := hT.isCircleTube.exists_surgery
  obtain ⟨S, hS, -⟩ := exists_carriedSystem e hT hφ hθ
  obtain ⟨y, x, v, hx, hx0, hv, hxv, hv0⟩ := S.exists_isDouble e hK hy₀ hf
  refine ⟨y, x, hx, hx0, fun r' y' x' hx' hr' hy' => ?_⟩
  have hi : S.twist.inv.comap S.incl = θ.inv.comap (f.restrictPreimage W) :=
    congrArg EdgeTwist.inv S.comap_incl
  obtain ⟨v', hv', hxv'⟩ := S.exists_isHalf e hK hi S.isTurn.inv hx'
  refine ⟨twistedForm (hW.preimage S.map.continuous) rfl v v', ?_, ?_⟩
  · refine (S.twistedForm_pushAlong e hW (fun z => hT.notMem_core hφ) S.comap_incl hi rfl rfl x
      x').symm.trans ?_
    rw [hxv, hxv', map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    norm_num
  · have h1 := closedForm_modTwo ε (hW.preimage S.map.continuous) rfl v v'
    have h2 := hv.modTwoIn_eq ε hv' (hr'.trans hr.symm) hy'
    have h3 := closedForm_self_eq_zero_iff e hM hn hS hk (S.pushHomology_modTwoIn ε hv0)
    rw [← h1]
    refine (congrArg (fun a => closedForm M' (ZMod 2) _ a = 0) h2).to_iff.trans
      (h3.trans (or_iff_right ?_))
    obtain ⟨z, hz, h4, h5⟩ := hv.exists_modTwo_eq ε
    rw [h5]
    refine notMem_range_of_disc e.sphereTube (p := equator 1) (fun w => S.coe_disc _)
      (hr ▸ one_ne_zero) ?_ hz h4
    exact pushTwisted_mem_within _ (show MapsTo _ univ _ from fun u _ =>
      (congrArg (· ∈ (sphereCore F)ᶜ) (S.coe_incl u)).mpr (e.apply_notMem (hT.notMem_core hφ u.2)))
      (twistedWithin_univ (R := ZMod 2).ge trivial)

end Carried

end HandleCalculus.Gompf
