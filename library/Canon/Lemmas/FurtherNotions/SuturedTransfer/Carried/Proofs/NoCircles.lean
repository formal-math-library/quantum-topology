/-
Twisted groups of diagrams all of whose regions are outer.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Split
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Selection

/-!
# Twisted groups without inner regions

When all regions of a balanced diagram are outer, the domain of every map to the circle is zero and
no class of disks on a capping is counted.  So all twists by characters have the group that is free
on the chosen generators.  This holds for a diagram without circles and for its stabilisation, which
so have the same twisted groups.

## Main results

* `FurtherNotions.SuturedTransfer.hasTwistedGroupsIn_iff_of_forall_outer`: the groups.
* `FurtherNotions.SuturedTransfer.hasTwistedGroupsIn_iff_of_size_eq_zero`: two diagrams without circles.
* `FurtherNotions.SuturedTransfer.hasTwistedGroupsIn_iff_of_split_size_eq_zero`: the stabilisation.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Sutured FarFloer.Sutured
open FarFloer.Based FurtherTheory.SuturedGraded SymmetricProductSpace
open Manifold3 (circleSet)

noncomputable section

namespace FurtherNotions.SuturedTransfer

section Based

variable {B : BasedDiagram} {S : Set B.Generator}

/-- No class is counted when every region holds a basepoint. -/
theorem not_isHatClass (h : offCurves (range ∘ B.lower) (range ∘ B.upper) ⊆ B.baseRegion)
    {x y : B.Generator} (φ : DiskClass B x y) : ¬ IsHatClass B x y φ := by
  intro hφ
  obtain ⟨F, hF⟩ := exists_isDomain φ
  have hz : EqOn F (fun _ => 0) (offCurves (range ∘ B.lower) (range ∘ B.upper)) := fun q hq => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 (h hq)
    rw [hF.eq_of_mem_connectedComponentIn (fun i => (B.isClosed_circles i).1)
      (fun i => (B.isClosed_circles i).2) (B.w_notMem m) hm]
    exact ((hF _ (B.w_notMem m) 0).1 ((hφ.2 m 0).2 rfl)).symm
  have hpoint : pointMeasureAt (range ∘ B.lower) (range ∘ B.upper) (fun _ => 0) = fun _ => 0 :=
    funext fun p => by simp [pointMeasureAt]
  have := B.maslovIndex_eq_measures x y ((hφ.1 1).2 rfl) hF
  rw [eulerMeasure_congr hz, pointMeasure_congr hz, pointMeasure_congr hz] at this
  simp [eulerMeasure, pointMeasure, hpoint, regionValue] at this

/-- Without counted classes every system has the group that is free on the generators. -/
theorem hasGroup_finsupp (h : ∀ (x y : B.Generator) (φ : DiskClass B x y), ¬ IsHatClass B x y φ)
    (o : TamedSystems B) : HasGroup o S (↥S →₀ ℤ) := by
  intro A J _ _
  have h0 : o.signedDifferential J (IsHatClass B) S = 0 := by
    have h' : ∀ x y : B.Generator, o.signedCount J x y (IsHatClass B x y) = 0 := fun x y =>
      finsum_eq_zero_of_forall_eq_zero fun φ => if_neg (h x y φ)
    refine Finsupp.lhom_ext fun x a => ?_
    simp [CoherentOrientation.signedDifferential, h']
  unfold CoherentOrientation.signedHomology
  rw [h0]
  exact ⟨((Submodule.quotEquivOfEqBot _ (by simp [Submodule.submoduleOf])).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)).toAddEquiv⟩

/-- Every based diagram has a system for all tamed paths. -/
theorem nonempty_tamedSystems (B : BasedDiagram) : Nonempty (TamedSystems B) := by
  obtain ⟨F, hF⟩ := exists_framedTori B.isCurveFamily_lower B.isCurveFamily_upper B.transverse
    (fun k => contMDiff_circle_angle (B.lower_isSmoothEmbedding k))
    fun k => contMDiff_circle_angle (B.upper_isSmoothEmbedding k)
  exact nonempty_coherentOrientation hF fun _ hJ => hJ

/-- A system is its own twist by a rule with no sign but one. -/
theorem isTwist_self {R : SignRule B} (hR : ∀ F ε, R F ε → ε = 1) (o : TamedSystems B) :
    IsTwist R S o o := fun x _ φ F ε _ _ hε J r hJ hr b hb => by
  rw [hR F ε hε, Units.val_one, one_mul]

end Based

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {O : Set γ.Spinc} {D D' : BalancedDiagram γ}
  {G : Character M → ModuleCat.{0} ℤ}

/-- Characters give the sign one to the domains of a diagram all of whose regions are outer. -/
theorem charRule_eq_one (hout : ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, p ∈ D.outerRegions)
    {χ : Character M} {F : D.Surface → ℤ} {ε : ℤˣ} (h : charRule D χ F ε) : ε = 1 := by
  obtain ⟨η, hη, rfl⟩ := h
  obtain ⟨ζ, rfl⟩ := hη.exists_sq fun z hz => hη.isPeriodicDomain.2.1 z (hout z hz)
  rw [map_mul, Int.units_mul_self]

/-- The regions of a capping hold the basepoint when those of the diagram are outer. -/
theorem offCurves_subset_baseRegion
    (hout : ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, p ∈ D.outerRegions) {K : Set D.Surface}
    (C : D.Capping K) (h : 0 < D.size) :
    offCurves (range ∘ C.lower) (range ∘ C.upper) ⊆ (cappedDiagram C h).baseRegion := fun q hq => by
  by_cases hqt : q ∈ C.map.target
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ C.map.source, C.map p = q :=
      ⟨_, C.map.map_target hqt, C.map.right_inv hqt⟩
    exact (map_mem_baseRegion_iff C h ((D.isCompact_iUnion_range D.isCurveFamily_lower).union
      (D.isCompact_iUnion_range D.isCurveFamily_upper)) (circles_subset_source C)
      (fun p hp => hout p hp) hp).2 (hout p ((Sheet.mem_offCurves_iff C.carriesCurves hp).2 hq))
  · exact mem_baseRegion_of_notMem_target C h hqt

/-- **When all regions are outer** the twisted groups are free on the chosen generators. -/
theorem hasTwistedGroupsIn_iff_of_forall_outer
    (hout : ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, p ∈ D.outerRegions) :
    HasTwistedGroupsIn O G D ↔ ∀ χ, Nonempty (G χ ≃+ (↥(generatorsIn O D) →₀ ℤ)) := by
  rcases Nat.eq_zero_or_pos D.size with h0 | hs
  · exact ⟨fun hG => hG.1 h0, fun hG => ⟨fun _ => hG, fun h => absurd h0 h.ne'⟩⟩
  have : Nonempty D.Surface := ⟨D.lower ⟨0, hs⟩ 1⟩
  have key : ∀ {K : Set D.Surface} (C : D.Capping K),
      HasTwistedGroups (cappedCharRule C hs) (cappedIn O C hs) G ↔
        ∀ χ, Nonempty (G χ ≃+ (↥(generatorsIn O D) →₀ ℤ)) := fun C => by
    have hfree := hasGroup_finsupp (S := cappedIn O C hs) fun x y φ =>
      not_isHatClass (offCurves_subset_baseRegion hout C hs) φ
    let e : (↥(generatorsIn O D) →₀ ℤ) ≃+ (↥(cappedIn O C hs) →₀ ℤ) :=
      Finsupp.domCongr (C.generatorEquiv.image (generatorsIn O D))
    constructor
    · rintro ⟨oC, hoC⟩ χ
      have hself := hoC χ oC (isTwist_self (fun F ε ⟨f, hf, _⟩ => charRule_eq_one hout hf) oC)
      obtain ⟨A, J, hJ, hr⟩ := exists_regularPath (cappedDiagram C hs)
      obtain ⟨a⟩ := hself A J hJ hr
      obtain ⟨b⟩ := hfree oC A J hJ hr
      exact ⟨(a.symm.trans b).trans e.symm⟩
    · intro hG
      obtain ⟨oC⟩ := nonempty_tamedSystems (cappedDiagram C hs)
      refine ⟨oC, fun χ o₁ _ A J hJ hr => ?_⟩
      obtain ⟨a⟩ := hG χ
      obtain ⟨b⟩ := hfree o₁ A J hJ hr
      exact ⟨b.trans (a.trans e).symm⟩
  refine ⟨fun hG => ?_, fun hG => ⟨fun h0 => absurd h0 hs.ne', fun {_} _ =>
    ⟨∅, isCompact_empty, fun {K} C _ _ => (key C).2 hG⟩⟩⟩
  obtain ⟨K₀, hK₀, hgroup⟩ := hG.2 hs
  obtain ⟨C⟩ := D.exists_capping hK₀
  exact (key C).1 (hgroup C hK₀ Subset.rfl)

/-- Two diagrams with outer regions and one generator each, chosen together. -/
theorem hasTwistedGroupsIn_iff_of_unique
    (hout : ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, p ∈ D.outerRegions)
    (hout' : ∀ p ∉ circleSet D'.lower ∪ circleSet D'.upper, p ∈ D'.outerRegions)
    {x₀ : D.Generator} {y₀ : D'.Generator} (hx : ∀ x, x = x₀) (hy : ∀ y, y = y₀)
    (hiff : x₀ ∈ generatorsIn O D ↔ y₀ ∈ generatorsIn O D') :
    HasTwistedGroupsIn O G D ↔ HasTwistedGroupsIn O G D' := by
  let e : ↥(generatorsIn O D) ≃ ↥(generatorsIn O D') :=
    { toFun := fun x => ⟨y₀, hiff.1 (hx x.1 ▸ x.2)⟩
      invFun := fun y => ⟨x₀, hiff.2 (hy y.1 ▸ y.2)⟩
      left_inv := fun x => Subtype.ext (hx x.1).symm
      right_inv := fun y => Subtype.ext (hy y.1).symm }
  rw [hasTwistedGroupsIn_iff_of_forall_outer hout, hasTwistedGroupsIn_iff_of_forall_outer hout']
  exact forall_congr' fun χ => ⟨fun ⟨f⟩ => ⟨f.trans (Finsupp.domCongr e)⟩,
    fun ⟨f⟩ => ⟨f.trans (Finsupp.domCongr e).symm⟩⟩

/-- Without circles all points are outer. -/
theorem mem_outerRegions_of_size_eq_zero (h : D.size = 0) (p : D.Surface) :
    p ∈ D.outerRegions := by
  have : IsEmpty (Fin D.size) := by rw [h]; infer_instance
  have hl : circleSet D.lower = ∅ := iUnion_of_empty _
  have hu : circleSet D.upper = ∅ := iUnion_of_empty _
  refine ⟨by simp [hl, hu], ?_⟩
  rw [hu, union_empty]
  exact D.lower_reaches _ (by simp [hl])

/-- **Without circles** the twisted groups agree when the generators are chosen together. -/
theorem hasTwistedGroupsIn_iff_of_size_eq_zero (h : D.size = 0) (h' : D'.size = 0)
    (hiff : ∀ x y, x ∈ generatorsIn O D ↔ y ∈ generatorsIn O D') :
    HasTwistedGroupsIn O G D ↔ HasTwistedGroupsIn O G D' := by
  obtain ⟨x₀, hx₀, -⟩ := existsUnique_generator_of_size_eq_zero h
  obtain ⟨y₀, hy₀, -⟩ := existsUnique_generator_of_size_eq_zero h'
  exact hasTwistedGroupsIn_iff_of_unique (fun p _ => mem_outerRegions_of_size_eq_zero h p)
    (fun p _ => mem_outerRegions_of_size_eq_zero h' p) hx₀ hy₀ (hiff x₀ y₀)

variable {e : OpenPartialHomeomorph D.Surface D'.Surface} {W : Set D'.Surface}
  {σ τ : Option (Fin D.size) ≃ Fin D'.size} {c : D'.Surface}

/-- **Stabilised without circles** the twisted groups stay. -/
theorem hasTwistedGroupsIn_iff_of_split_size_eq_zero
    (hsplit : IsSplitStabilisation D D' e W σ τ c) (hW : IsCompact (closure W))
    (hclass : KeepsInAcrossSplit O D D' e c) (h : D.size = 0) :
    HasTwistedGroupsIn O G D ↔ HasTwistedGroupsIn O G D' := by
  have : IsEmpty (Fin D.size) := by rw [h]; infer_instance
  have : Subsingleton (Fin D'.size) := ⟨fun a b => σ.symm.injective (Subsingleton.elim _ _)⟩
  obtain ⟨x₀, hx₀, hpx₀⟩ := existsUnique_generator_of_size_eq_zero h
  have hmeet : ∀ k, range (D'.lower k) ∩ range (D'.upper k) = {c} := fun k => by
    rw [Subsingleton.elim k (σ none)]
    nth_rw 2 [Subsingleton.elim (σ none) (τ none)]
    exact hsplit.inter_eq
  have hy : ∀ y : D'.Generator, points (y : D'.SymProduct) = {c} := fun y => by
    obtain ⟨p, hp, hpy⟩ := y.2.1
    obtain ⟨q, hq, hqy⟩ := y.2.2
    obtain ⟨a, ha⟩ : ∃ a, points (y : D'.SymProduct) = {a} := Multiset.card_eq_one.1
      (Sym.card_coe.trans (by simpa [h] using (Fintype.card_congr σ).symm))
    have hmem : ∀ {r : Fin D'.size → D'.Surface},
        SymmetricProductSpace.mk r = (y : D'.SymProduct) → ∀ k, r k = a := fun {r} hr k =>
      Multiset.mem_singleton.1 (ha ▸ hr ▸ mem_points_mk.2 ⟨k, rfl⟩)
    obtain rfl : a = c := (hmeet (σ none)).subset
      ⟨hmem hpy (σ none) ▸ hp (σ none), hmem hqy (σ none) ▸ hq (σ none)⟩
    exact ha
  let y₀ : D'.Generator := ⟨SymmetricProductSpace.mk fun _ => c,
    ⟨fun _ => c, fun k => ((hmeet k).superset rfl).1, rfl⟩,
    ⟨fun _ => c, fun k => ((hmeet k).superset rfl).2, rfl⟩⟩
  exact hasTwistedGroupsIn_iff_of_unique (fun p _ => mem_outerRegions_of_size_eq_zero h p)
    (fun _ hp => hsplit.mem_outerRegions_of_size_eq_zero hW h hp) hx₀
    (fun y => Subtype.ext (Sym.coe_injective ((hy y).trans (hy y₀).symm)))
    (hclass x₀ y₀ (by rw [hy y₀, hpx₀, Multiset.map_zero]; rfl))

end FurtherNotions.SuturedTransfer

end
