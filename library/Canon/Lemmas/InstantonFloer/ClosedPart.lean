/-
The union of the closed components of the surface of a cobordism.
-/
import Canon.InstantonFloer.CobordismMap
import Canon.Lemmas.InstantonFloer.SurfaceCurves
import Canon.Lemmas.FurtherProofs.SingularCobordism.Embedding
import Canon.Lemmas.FurtherProofs.SingularCobordism.Shear

/-!
# The closed components of the surface of a cobordism

The components of a surface in `ℝ × S³` are open in it.  If the surface is that of a cobordism
between links, then its closed components form a compact set, which lies between the two ends and
at a positive distance from the other components.

## Main results

* `SingularInstanton.IsSurface.connectedComponentIn_mem_nhdsWithin`: components are open.
* `SingularInstanton.CobordismData.isCompact_of_isClosedPart`: the closed components.
* `SingularInstanton.CobordismData.exists_finite_of_isClosedPart`: points on all of them.
-/

open scoped Topology Quaternion
open Filter Set Metric
open FurtherProofs.Orbifold (cylinderPoint exists_cylinderPoint_eq
  isClosedEmbedding_cylinderPoint)

namespace SingularInstanton

/-- **The components of a surface are open** in the surface. -/
theorem IsSurface.connectedComponentIn_mem_nhdsWithin {S : Set (ℝ × ℍ[ℝ])} (hS : IsSurface S)
    {p : ℝ × ℍ[ℝ]} (hp : p ∈ S) : connectedComponentIn S p ∈ 𝓝[S] p := by
  have h1 := hS.1 p hp
  obtain ⟨U, ζ, hU, h⟩ : ∃ U ζ, p ∈ U ∧ IsSurfaceFunctionOn S U ζ := hS.2 p.1 p.2 h1
  let g (q : ℝ × ℍ[ℝ]) : ℂ := ζ q.1 (‖q.2‖⁻¹ • q.2)
  have hD : HasStrictFDerivAt g (fderiv ℝ g p) p :=
    (h.contDiffAt hU h1).hasStrictFDerivAt (by simp)
  have hn : ∀ᶠ q in 𝓝 p, q.2 ≠ 0 ∧ toCylinder q ∈ U := h.eventually_mem hU h1
  have hr : (fderiv ℝ g p).range = ⊤ := LinearMap.range_eq_top.2 fun z => by
    obtain ⟨w, hw⟩ := h.2.2.2 p ⟨hp, hU⟩ z
    exact ⟨_, (surfaceDeriv_eq_fderiv h1 hD.differentiableAt w).symm.trans hw⟩
  have hz {q : ℝ × ℍ[ℝ]} (hq : q.2 ≠ 0 ∧ toCylinder q ∈ U) : g q = 0 ↔ toCylinder q ∈ S :=
    h.2.2.1 _ _ (norm_toCylinder hq.1) hq.2
  have hp0 : g p = 0 := (hz hn.self_of_nhds).2
    ((toCylinder_of_norm_eq_one h1).symm ▸ hp)
  set φ := hD.implicitToOpenPartialHomeomorph g _ hr
  have hφp : φ p = (0, 0) := (hD.implicitToOpenPartialHomeomorph_self hr).trans (by rw [hp0])
  have hpφ : p ∈ φ.source := hD.mem_implicitToOpenPartialHomeomorph_source hr
  -- a ball of zeros of the defining function
  have h2 : ∀ᶠ v in 𝓝 (φ p), v ∈ φ.target ∧ (φ.symm v).2 ≠ 0 ∧ toCylinder (φ.symm v) ∈ U :=
    (φ.open_target.eventually_mem (φ.map_source hpφ)).and ((φ.tendsto_symm hpφ).eventually hn)
  rw [hφp, nhds_prod_eq] at h2
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h2.curry.self_of_nhds
  set N := (fun v => toCylinder (φ.symm (0, v))) '' ball 0 ε
  have hN : N ⊆ S := by
    rintro _ ⟨v, hv, rfl⟩
    refine (hz (hb v hv).2).1 ?_
    rw [← hD.implicitToOpenPartialHomeomorph_fst hr]
    exact congrArg Prod.fst (φ.right_inv (hb v hv).1)
  have hc : ContinuousOn (fun v => toCylinder (φ.symm (0, v))) (ball 0 ε) :=
    contDiffOn_toCylinder.continuousOn.comp (φ.continuousOn_symm.comp
      (Continuous.prodMk_right 0).continuousOn fun v hv => (hb v hv).1) fun v hv => (hb v hv).2.1
  have hpN : p ∈ N := ⟨0, mem_ball_self hε, by
    simp only [← hφp, φ.left_inv hpφ, toCylinder_of_norm_eq_one h1]⟩
  refine mem_of_superset ?_
    (((convex_ball 0 ε).isPreconnected.image _ hc).subset_connectedComponentIn hpN hN)
  have h3 : ∀ᶠ q in 𝓝 p, (φ q).2 ∈ ball 0 ε :=
    (φ.continuousAt hpφ).snd.eventually (isOpen_ball.mem_nhds (by simp [hφp, hε]))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h3, nhdsWithin_le_nhds hn,
    nhdsWithin_le_nhds (φ.open_source.mem_nhds hpφ)] with q hq hq2 hqU hqφ
  have hq1 := toCylinder_of_norm_eq_one (hS.1 q hq)
  have hq0 : φ q = (0, (φ q).2) :=
    Prod.ext ((hD.implicitToOpenPartialHomeomorph_fst hr q).trans ((hz hqU).2 (hq1.symm ▸ hq))) rfl
  exact ⟨_, hq2, by simp only [← hq0, φ.left_inv hqφ, hq1]⟩

namespace CobordismData

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {S T : Set (ℝ × ℍ[ℝ])} (c : CobordismData S a₁ a₀)
  (hT : IsClosedPart S T)
include c hT

/-- **The closed components** of the surface of a cobordism are a compact part, apart from the
other components and the ends. -/
theorem isCompact_of_isClosedPart :
    IsCompact T ∧ (∀ p ∈ T, p.1 ∈ Ioo 0 1) ∧ ∃ r > 0, S ∩ thickening r T ⊆ T := by
  have hS := c.isSurface.isClosed
  have hmem (p) : p ∈ T ↔ p ∈ S ∧ Bornology.IsBounded (connectedComponentIn S p) := by
    rw [hT]; rfl
  -- a closed component does not reach the ends
  have hray {p : ℝ × ℍ[ℝ]} {I : Set ℝ} (hI : I.OrdConnected) (hp : p.1 ∈ I) (hpT : p ∈ T)
      (h : ∀ t ∈ I, (t, p.2) ∈ S) : Bornology.IsBounded I := by
    have h1 : (fun t => (t, p.2)) '' I ⊆ connectedComponentIn S p :=
      (hI.isPreconnected.image _ (by fun_prop)).subset_connectedComponentIn ⟨_, hp, rfl⟩
        (image_subset_iff.2 h)
    have h2 := (((hmem p).1 hpT).2.subset h1).image_fst
    rwa [image_image, image_id'] at h2
  have hIoo (p) (hp : p ∈ T) : p.1 ∈ Ioo 0 1 := by
    have hpS := ((hmem p).1 hp).1
    refine ⟨not_le.1 fun h => ?_, not_le.1 fun h => ?_⟩
    · exact not_bddBelow_Iic (0 : ℝ) (hray ordConnected_Iic h hp fun t ht =>
        (c.mem_iff_of_nonpos t ht _).2 ((c.mem_iff_of_nonpos _ h _).1 hpS)).bddBelow
    · exact not_bddAbove_Ici (1 : ℝ) (hray ordConnected_Ici h hp fun t ht =>
        (c.mem_iff_of_one_le t ht _).2 ((c.mem_iff_of_one_le _ h _).1 hpS)).bddAbove
  -- the components are open, so `T` and its complement in the surface are closed
  have hclosed {R : Set (ℝ × ℍ[ℝ])} (hR : R ⊆ S)
      (h : ∀ p ∈ R, ∀ q ∈ S, connectedComponentIn S p = connectedComponentIn S q → q ∈ R) :
      IsClosed R := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have hpS : p ∈ S := closure_minimal hR hS hp
    have h1 := mem_closure_iff_nhdsWithin_neBot.1 hp
    obtain ⟨q, hq, hqR⟩ := h1.nonempty_of_mem (inter_mem (nhdsWithin_mono p hR
      (c.isSurface.connectedComponentIn_mem_nhdsWithin hpS)) self_mem_nhdsWithin)
    exact h q hqR p hpS (connectedComponentIn_eq hq).symm
  have hTc : IsClosed T := hclosed (fun p hp => ((hmem p).1 hp).1) fun p hp q hq h =>
    (hmem q).2 ⟨hq, h ▸ ((hmem p).1 hp).2⟩
  have hRc : IsClosed (S \ T) := hclosed sdiff_subset fun p hp q hq h =>
    ⟨hq, fun hqT => hp.2 ((hmem p).2 ⟨hp.1, h ▸ ((hmem q).1 hqT).2⟩)⟩
  have hTk : IsCompact T := (isCompact_Icc.prod (isCompact_sphere 0 1)).of_isClosed_subset hTc
    fun p hp => ⟨Ioo_subset_Icc_self (hIoo p hp),
      mem_sphere_zero_iff_norm.2 (c.isSurface.1 p ((hmem p).1 hp).1)⟩
  obtain ⟨r, hr, h⟩ := disjoint_sdiff_right.exists_thickenings hTk hRc
  exact ⟨hTk, hIoo, r, hr, fun q hq => by_contra fun hqT =>
    disjoint_left.1 h hq.2 (self_subset_thickening hr _ ⟨hq.1, hqT⟩)⟩

/-- **Finitely many points** meet all closed components of the surface of a cobordism.  They may be
taken from points with a given property if there is such a point on each of these components. -/
theorem exists_finite_of_isClosedPart {P : ℝ × ℍ[ℝ] → Prop}
    (hP : ∀ p ∈ T, ∃ q ∈ connectedComponentIn S p, P q) :
    ∃ Z : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Z.Finite ∧
      (∀ z ∈ Z, cylinderPoint z ∈ T ∧ P (cylinderPoint z)) ∧
        ∀ p ∈ S, Bornology.IsBounded (connectedComponentIn S p) →
          ∃ z ∈ Z, cylinderPoint z ∈ connectedComponentIn S p := by
  have hmem (p) : p ∈ T ↔ p ∈ S ∧ Bornology.IsBounded (connectedComponentIn S p) := by
    rw [hT]; rfl
  choose! q hq hPq using hP
  obtain ⟨t, ht, htT⟩ := (c.isCompact_of_isClosedPart hT).1.elim_nhdsWithin_subcover
    (connectedComponentIn S) fun p hp => nhdsWithin_mono p (fun p hp => ((hmem p).1 hp).1)
      (c.isSurface.connectedComponentIn_mem_nhdsWithin ((hmem p).1 hp).1)
  refine ⟨cylinderPoint ⁻¹' (q '' t), (t.finite_toSet.image q).preimage
    isClosedEmbedding_cylinderPoint.injective.injOn, ?_, fun p hp hb => ?_⟩
  · rintro z ⟨p, hp, hz⟩
    have h1 := hq p (ht p hp)
    rw [← hz]
    exact ⟨(hmem _).2 ⟨connectedComponentIn_subset S p h1, connectedComponentIn_eq h1 ▸
      ((hmem p).1 (ht p hp)).2⟩, hPq p (ht p hp)⟩
  · obtain ⟨p', hp', h1⟩ := mem_iUnion₂.1 (htT ((hmem p).2 ⟨hp, hb⟩))
    have h2 := hq p' (ht p' hp')
    obtain ⟨z, hz⟩ := exists_cylinderPoint_eq (c.isSurface.1 _ (connectedComponentIn_subset S _ h2))
    exact ⟨z, ⟨p', hp', hz.symm⟩, by rwa [hz, ← connectedComponentIn_eq h1]⟩

end CobordismData

end SingularInstanton
