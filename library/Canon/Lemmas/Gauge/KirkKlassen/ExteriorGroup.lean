/-
Fundamental groups of knot exteriors and of their Dehn fillings.
-/
import Canon.GukovManolescu.KnotSurgery
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Manifold3.SurgeryHomology

/-!
# Knot exteriors and their fillings on fundamental groups

* `Knot.Tube.exterior_union_image_closedBall`: the exterior and the closed solid torus of a tube
  of a knot make up the manifold.
* `Knot.Tube.map_exteriorInclusion_bijective`: the exterior has the fundamental group of the
  complement of the link.
* `Knot.Tube.map_exterior_surjective`: the exterior maps onto the group of the manifold.
* `Knot.Tube.exists_monoidHom_comp_map_exterior_eq`: a homomorphism on the group of a knot
  exterior that kills the meridian factors through the group of the manifold.
* `GukovManolescu.IsKnotSurgery.surjective_map_exterior_and_ker_eq_normalClosure`: the group of
  the surgery `S³_{p/r}(K)` is that of the exterior of a zero-framed tube of `K` modulo the normal
  closure of the meridian to the power `p` times the longitude to the power `r`, here written with
  the reversed longitude `l` and `r = -q`.
-/

open scoped Manifold ContDiff
open Set Metric FundamentalGroup

namespace FundamentalGroup

/-- Changing the base point along a path keeps a surjective induced map surjective and moves
normal generators of its kernel along the path. -/
theorem surjective_map_and_ker_eq_normalClosure_of_path {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {b a : X} (γ : Path b a) {c : FundamentalGroup X b}
    (hs : Function.Surjective (map f b)) (hk : (map f b).ker = Subgroup.normalClosure {c}) :
    Function.Surjective (map f a) ∧
      (map f a).ker = Subgroup.normalClosure {fundamentalGroupMulEquivOfPath γ c} := by
  refine ⟨fun g => ?_, ?_⟩
  · obtain ⟨g', hg'⟩ := hs ((fundamentalGroupMulEquivOfPath (γ.map f.continuous)).symm g)
    exact ⟨fundamentalGroupMulEquivOfPath γ g', by
      rw [map_fundamentalGroupMulEquivOfPath, hg', MulEquiv.apply_symm_apply]⟩
  · have h : Subgroup.map (fundamentalGroupMulEquivOfPath γ).toMonoidHom (map f b).ker =
        (map f a).ker := by
      ext g
      obtain ⟨g', rfl⟩ := (fundamentalGroupMulEquivOfPath γ).surjective g
      rw [MonoidHom.mem_ker, map_fundamentalGroupMulEquivOfPath, EmbeddingLike.map_eq_one_iff,
        ← MonoidHom.mem_ker]
      exact Subgroup.mem_map_equiv.trans (by rw [MulEquiv.symm_apply_apply])
    rw [← h, hk, Subgroup.map_normalClosure _ _ (fundamentalGroupMulEquivOfPath γ).surjective,
      Set.image_singleton]
    rfl

end FundamentalGroup

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The exterior and the closed solid torus of a tube of a knot make up the manifold. -/
theorem exterior_union_image_closedBall {K : Link (𝓡 3) M 1} (T : Tube K) :
    T.exterior ∪ T 0 '' (univ ×ˢ closedBall (0 : ℂ) 1) = univ := by
  refine eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 hx)
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact image_mono (prod_mono le_rfl ball_subset_closedBall) hi

variable [T2Space M]

/-- The inclusion of the exterior of a tube into the complement of the link is bijective on
fundamental groups. -/
theorem map_exteriorInclusion_bijective {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L)
    (x : T.exterior) : Function.Bijective (FundamentalGroup.map T.exteriorInclusion x) := by
  refine ⟨map_injective_of_comp_eq_id _ T.exteriorRetraction
    (ContinuousMap.ext T.exteriorRetraction_exteriorInclusion) x, fun y => ?_⟩
  obtain ⟨g, hg⟩ := (mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x).surjective y
  refine ⟨g, ?_⟩
  rw [← hg]
  induction g using Quotient.inductionOn with
  | _ γ => rfl

/-- The inclusion of the exterior of a knot into the manifold is surjective on fundamental
groups. -/
theorem map_exterior_surjective [PathConnectedSpace M] {K : Link (𝓡 3) M 1} (T : Tube K)
    (x : T.exterior) (incl : C(T.exterior, M)) (hincl : ∀ z, incl z = z) :
    Function.Surjective (FundamentalGroup.map incl x) := by
  obtain rfl : incl = (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Set.range (K 0))ᶜ, M)).comp
      ((Homeomorph.setCongr (coe_complement_eq_compl_range K) :
        C(K.complement, ↥(Set.range (K 0))ᶜ)).comp T.exteriorInclusion) := ContinuousMap.ext hincl
  intro g
  obtain ⟨g₂, rfl⟩ := T.map_subtypeVal_surjective 0 (T.isPathConnected_compl_range 0) _ g
  obtain ⟨g₁, rfl⟩ := (map_homeomorph_bijective
    (Homeomorph.setCongr (coe_complement_eq_compl_range K)) (T.exteriorInclusion x)).2 g₂
  obtain ⟨g₀, rfl⟩ := (T.map_exteriorInclusion_bijective x).2 g₁
  exact ⟨g₀, by rw [map_comp_apply, map_comp_apply]⟩

/-- A homomorphism on the fundamental group of the exterior of a knot that kills the meridian
factors through the fundamental group of the manifold. -/
theorem exists_monoidHom_comp_map_exterior_eq [PathConnectedSpace M] {K : Link (𝓡 3) M 1}
    (T : Tube K) {x₀ : T.exterior} (m : Path x₀ x₀)
    (hm : ∀ s : unitInterval, (m s : M) = T 0 (0, Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I)))
    (incl : C(T.exterior, M)) (hincl : ∀ x, incl x = x) {G : Type*} [Group G]
    (σ : FundamentalGroup T.exterior x₀ →* G)
    (hσ : σ (fromPath (Path.Homotopic.Quotient.mk m)) = 1) :
    ∃ σY : FundamentalGroup M (incl x₀) →* G, σY.comp (FundamentalGroup.map incl x₀) = σ := by
  let i : C(T.exterior, ↥(Set.range (K 0))ᶜ) :=
    (Homeomorph.setCongr (coe_complement_eq_compl_range K) :
      C(K.complement, ↥(Set.range (K 0))ᶜ)).comp T.exteriorInclusion
  have hi : Function.Bijective (FundamentalGroup.map i x₀) := by
    have h := (map_homeomorph_bijective (Homeomorph.setCongr (coe_complement_eq_compl_range K))
      (T.exteriorInclusion x₀)).comp (T.map_exteriorInclusion_bijective x₀)
    have e : (FundamentalGroup.map i x₀ : _ → _) =
        FundamentalGroup.map (Homeomorph.setCongr (coe_complement_eq_compl_range K) :
          C(K.complement, ↥(Set.range (K 0))ᶜ)) (T.exteriorInclusion x₀) ∘
        FundamentalGroup.map T.exteriorInclusion x₀ := funext fun g => map_comp_apply _ _ x₀ g
    rwa [e]
  let E := MulEquiv.ofBijective (FundamentalGroup.map i x₀) hi
  obtain rfl : incl =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Set.range (K 0))ᶜ, M)).comp i :=
    ContinuousMap.ext hincl
  obtain ⟨σY, hσY⟩ := T.exists_monoidHom_comp_map_eq 0 (T.isPathConnected_compl_range 0)
    (m.map i.continuous) hm (σ.comp E.symm.toMonoidHom) (by
      show σ (E.symm (E (fromPath (Path.Homotopic.Quotient.mk m)))) = 1
      rw [MulEquiv.symm_apply_apply, hσ])
  refine ⟨σY, MonoidHom.ext fun g => ?_⟩
  have h := DFunLike.congr_fun hσY (E g)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply] at h
  rw [MonoidHom.comp_apply, map_comp_apply]
  exact h

end Knot.Tube

namespace GukovManolescu

open Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **The fundamental group of a Dehn filling of a knot exterior.**  Let `T` be a zero-framed
tube of the knot `K` that preserves orientation, `m` the meridian and `l` the reversed parallel
as loops of the exterior, and `ψ` a surgery with coefficient `p / (-q)`.  The restriction of `ψ`
to the exterior is surjective on fundamental groups, and its kernel is the normal closure of
`m ^ p * l ^ q`. -/
theorem IsKnotSurgery.surjective_map_exterior_and_ker_eq_normalClosure {p q : ℤ}
    (hψ : IsKnotSurgery K p (-q) oM ψ) (T : Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hT₀ : T.IsZeroFramed)
    {x₀ : T.exterior} (m l : Path x₀ x₀)
    (hm : ∀ u : unitInterval, (m u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (2 * Real.pi * (u : ℝ) * Complex.I)))
    (hl : ∀ u : unitInterval, (l u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (-(2 * Real.pi * (u : ℝ)), 1))
    (j : C(T.exterior, M)) (hj : ∀ x, j x = ψ x) :
    Function.Surjective (FundamentalGroup.map j x₀) ∧
      (FundamentalGroup.map j x₀).ker = Subgroup.normalClosure
        {fromPath (Path.Homotopic.Quotient.mk m) ^ p *
          fromPath (Path.Homotopic.Quotient.mk l) ^ q} := by
  obtain ⟨U, -, hU, h, r, s, hemb, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := hψ
  set k := (U.corePair 0).sphereLinkingNumber 0 1 with hk
  have := K.pathConnectedSpace_complement_knot
  -- the meridian and the parallel of the tube of the surgery
  let y : K.complement := U.torusMap 0 (0, 0)
  let c : ℤ → ℤ → Path y y := fun a b => gridLoop (U.continuous_torusMap 0)
    (U.torusMap_add_one_left 0) (U.torusMap_add_one_right 0) rfl b a
  have hc : ∀ (a b : ℤ) (t : unitInterval), (c a b t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      U 0 (b * (2 * Real.pi * t), Complex.exp (a * (2 * Real.pi * t) * Complex.I)) := by
    intro a b t
    simp only [c, gridLoop_apply]
    show U 0 (2 * Real.pi * ((0 : ℝ) + t * b),
      Complex.exp (2 * Real.pi * (((0 : ℝ) + t * a : ℝ) : ℂ) * Complex.I)) = _
    congr 2
    · ring
    · push_cast
      ring_nf
  obtain ⟨E, hE⟩ := Manifold3.SurgeryData.exists_mulEquiv_quotient_normalClosure hemb.isEmbedding
    hhs (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet
    hglue (c (p - -q * k) (-q)) (hc _ _)
  let e : C(K.complement, M) := ⟨fun z => ψ z, hemb.continuous⟩
  have hsurj : Function.Surjective (FundamentalGroup.map e y) := fun g => by
    obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective (E g)
    exact ⟨g', E.injective ((hE g').trans hg')⟩
  have hker : (FundamentalGroup.map e y).ker =
      Subgroup.normalClosure {fromPath (Path.Homotopic.Quotient.mk (c (p - -q * k) (-q)))} := by
    ext g
    rw [MonoidHom.mem_ker, ← QuotientGroup.eq_one_iff (N := Subgroup.normalClosure _)]
    exact E.map_eq_one_iff.symm.trans (Eq.congr_left (hE g))
  -- the tube of the surgery against the zero-framed one
  let x₁ : K.complement := T.exteriorInclusion x₀
  let m₁ : Path x₁ x₁ := m.map T.exteriorInclusion.continuous
  let l₁ : Path x₁ x₁ := (l.map T.exteriorInclusion.continuous).symm
  have hl₁ : ∀ t : unitInterval, (l₁ t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (2 * Real.pi * t, 1) := fun t => by
    show (l (unitInterval.symm t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
    rw [hl, unitInterval.coe_symm_eq, ← T.periodic]
    congr 2
    ring
  have hUk : U.HasFraming 0 k :=
    (U.abelianization_eq_meridian_zpow_iff_of_frameDet_pos 0
      ((Tube.preservesOrientation_sphere_iff U).1 hU 0 (0, 0)) (U.parallelLoop 0)
      (U.meridianLoop 0) (fun _ => rfl) (fun _ => rfl) k).2 hk.symm
  obtain ⟨γ, hγm, hγl⟩ := T.exists_path_meridian_parallel_sphere U hT hU 0
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT₀ 0) hUk m₁ l₁ (c 1 0) (c 0 1) hm hl₁
    (fun t => by rw [hc]; simp) (fun t => by rw [hc]; simp)
  obtain ⟨hs₁, hk₁⟩ := surjective_map_and_ker_eq_normalClosure_of_path e γ hsurj hker
  rw [sub_zero] at hγl
  have hcomm := (U.torus_commute 0 c hc 1 0 0 1).map (fundamentalGroupMulEquivOfPath γ)
  rw [hγm, hγl] at hcomm
  have hml : Commute (fromPath (Path.Homotopic.Quotient.mk m₁))
      (fromPath (Path.Homotopic.Quotient.mk l₁)) := by
    have h := hcomm.mul_right (Commute.self_zpow _ (-k))
    rwa [zpow_neg, mul_inv_cancel_right] at h
  have hslope : fundamentalGroupMulEquivOfPath γ
      (fromPath (Path.Homotopic.Quotient.mk (c (p - -q * k) (-q)))) =
      FundamentalGroup.map T.exteriorInclusion x₀ (fromPath (Path.Homotopic.Quotient.mk m) ^ p *
        fromPath (Path.Homotopic.Quotient.mk l) ^ q) := by
    rw [U.torus_eq_zpow_mul_zpow 0 c hc, map_mul, map_zpow, map_zpow, hγm, hγl,
      (hml.symm.zpow_right k).mul_zpow, ← zpow_mul, (hml.symm.zpow_zpow (-q) (k * -q)).eq,
      ← mul_assoc, ← zpow_add, show p - -q * k + k * -q = p by ring,
      show fromPath (Path.Homotopic.Quotient.mk l₁) =
        (fromPath (Path.Homotopic.Quotient.mk (l.map T.exteriorInclusion.continuous)))⁻¹ from rfl,
      inv_zpow', neg_neg, map_mul, map_zpow, map_zpow]
    rfl
  rw [hslope] at hk₁
  -- the exterior has the group of the complement
  obtain rfl : j = e.comp T.exteriorInclusion := ContinuousMap.ext hj
  have hi := T.map_exteriorInclusion_bijective x₀
  refine ⟨fun g => ?_, ?_⟩
  · obtain ⟨g₁, rfl⟩ := hs₁ g
    obtain ⟨g₀, rfl⟩ := hi.2 g₁
    exact ⟨g₀, map_comp_apply _ _ x₀ g₀⟩
  · refine Subgroup.map_injective hi.1 ?_
    rw [Subgroup.map_normalClosure _ _ hi.2, Set.image_singleton, ← hk₁]
    ext g
    obtain ⟨g₀, rfl⟩ := hi.2 g
    rw [Subgroup.mem_map_iff_mem hi.1, MonoidHom.mem_ker, MonoidHom.mem_ker, map_comp_apply]

end GukovManolescu
