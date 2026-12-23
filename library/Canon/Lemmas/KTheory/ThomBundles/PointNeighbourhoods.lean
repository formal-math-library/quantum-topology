/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle
import Canon.Lemmas.KTheory.Banach.ClosedSubgroup
import Canon.Lemmas.KTheory.PushForward.TwoParts
import Canon.Lemmas.KTheory.Sections.FixedPoint
import Canon.Lemmas.KTheory.Sections.Slice

/-!
# Twisted classes near an orbit

Let a compact group `G` act on a locally compact Hausdorff space `X`.  The restriction of twisted
classes from the orbit of a point `x` to `x` itself, for the stabiliser of `x`, is bijective, and
the sections over the closed invariant neighbourhoods of `x` have the sections over the orbit as
limit.  So a twisted class whose restriction to `x` vanishes is zero over a closed invariant
neighbourhood of `x`, and every class at `x` is the restriction of one over such a neighbourhood.

## Main results

* `KTheory.CompactOperatorBundle.isLimitCone_orbit`: the limit at an orbit.
* `KTheory.CompactOperatorBundle.exists_forall_twistedMap_eq_zero`: classes that vanish at a point.
* `KTheory.CompactOperatorBundle.exists_twistedMap_const_eq`: classes at a point extend.
-/

open MulAction Topology

noncomputable section

namespace KTheory

/-- A map of algebras followed by one along a homomorphism of the groups. -/
theorem AlgAction.k0Map_k0Restrict_comp {G K A B C : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K]
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    [NonUnitalNormedRing C] [NormedSpace ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C]
    {α : AlgAction G A} {β : AlgAction G B} {γ : AlgAction K C} {φ : K →* G} (hφ : Continuous φ)
    {i : A →ₙₐ[ℂ] B} (hi : α.IsEquivariant β i) {f : B →ₙₐ[ℂ] C}
    (hf : (β.comap φ hφ).IsEquivariant γ f) {g : A →ₙₐ[ℂ] C}
    (hg : (α.comap φ hφ).IsEquivariant γ g) (h : ∀ a, f (i a) = g a) (x : α.k0) :
    k0Map f hf (β.k0Restrict φ hφ (k0Map i hi x)) = k0Map g hg (α.k0Restrict φ hφ x) := by
  rw [k0Restrict_k0Map, k0Map_k0Map]
  exact k0Map_congr _ _ h _

namespace CompactOperatorBundle

section orbit

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

omit [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] in
variable (G) in
/-- The orbit of a point as an invariant subset. -/
def orbitSet (x : X) : SubMulAction G X where
  carrier := orbit G x
  smul_mem' g y := by
    rintro ⟨h, rfl⟩
    exact ⟨g * h, mul_smul g h x⟩

variable [CompactSpace G] {x : X}

/-- The orbit of a point under a compact group is compact. -/
theorem isCompact_orbitSet : IsCompact (orbitSet G x : Set X) :=
  isCompact_range (continuous_id.smul continuous_const)

omit [TopologicalSpace G] [ContinuousSMul G X] [CompactSpace G] in
/-- The orbit of a point lies in each of its invariant neighbourhoods. -/
theorem orbitSet_subset (S : InvariantNhds G x) : (orbitSet G x : Set X) ⊆ S.subset := by
  rintro _ ⟨g, rfl⟩
  exact S.subset.smul_mem g (mem_of_mem_nhds S.mem_nhds)

/-- A closed set with the orbit of a point in its interior has a closed invariant neighbourhood of
the point inside it. -/
theorem exists_invariantNhds_subset_of_orbit {C : Set X} (hC : IsClosed C)
    (h : ∀ g : G, C ∈ 𝓝 (g • x)) : ∃ S : InvariantNhds G x, (S.subset : Set X) ⊆ C := by
  refine ⟨OrderDual.toDual ⟨⋂ g : G, (g • ·) ⁻¹' C,
    isClosed_iInter fun g => hC.preimage (continuous_const_smul g), ?_, fun g y hy => ?_⟩,
    fun y hy => by simpa using Set.mem_iInter.1 hy 1⟩
  · have h' : ∀ᶠ y in 𝓝 x, ∀ g ∈ (Set.univ : Set G), g • y ∈ C :=
      isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x)
        (P := fun y g => g • y ∈ C) fun g _ =>
          ((continuous_snd.smul continuous_fst).tendsto (x, g)).eventually (h g)
    filter_upwards [h'] with y hy
    exact Set.mem_iInter.2 fun g => hy g (Set.mem_univ g)
  · exact Set.mem_iInter.2 fun g' => by simpa [smul_smul] using Set.mem_iInter.1 hy (g' * g)

end orbit

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X] [LocallyCompactSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P) (x : X)

/-- **The sections near an orbit have the sections over the orbit as limit.** -/
theorem isLimitCone_orbit :
    AlgAction.IsLimitCone (fun S : InvariantNhds G x => (τ.restrict S.subset).Sections)
      (τ.restrict (orbitSet G x)).sectionsAction (fun S => (τ.restrict S.subset).sectionsAction)
      (fun {_ T} h => τ.restrictMap (InvariantNhds.subset_of_le h) T.isClosed)
      (fun S => τ.restrictMap (orbitSet_subset S) isCompact_orbitSet.isClosed) := by
  refine τ.isLimitCone_restrictMap _ (fun h => InvariantNhds.subset_of_le h)
    (fun S T => ⟨OrderDual.toDual ⟨(S.subset : Set X) ∩ T.subset, S.isClosed.inter T.isClosed,
      Filter.inter_mem S.mem_nhds T.mem_nhds,
      fun g x hx => ⟨S.subset.smul_mem g hx.1, T.subset.smul_mem g hx.2⟩⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩)
    (fun S => S.isClosed) isCompact_orbitSet.isClosed orbitSet_subset ?_
  intro y hy
  by_contra hne
  obtain ⟨L, hL, hLo, hLy⟩ := exists_compact_between (isCompact_orbitSet (G := G) (x := x))
    (isOpen_compl_singleton (x := y)) fun z hz hzy => hne (hzy ▸ hz)
  obtain ⟨S, hS⟩ := exists_invariantNhds_subset_of_orbit hL.isClosed fun g : G =>
    mem_interior_iff_mem_nhds.1 (hLo ⟨g, rfl⟩)
  exact hLy (hS (Set.mem_iInter.1 hy S)) rfl

section slice

variable {τ} {x} {K Y Q : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y] [TopologicalSpace Q]
  [MulAction K Q] {σ : CompactOperatorBundle K Y H Q} {φ : K →* G} {f : Y → X} {F : Q → P}

namespace IsBundleMapAlong

variable (hb : IsBundleMapAlong φ σ τ f F) (hφ : Continuous φ)

/-- The pull-back of the classes of the sections along a map of twistings. -/
def k0Pull (hf : IsProperMap f) : τ.sectionsAction.k0 →+ σ.sectionsAction.k0 :=
  (AlgAction.k0Map (hb.pullback hf) (hb.isEquivariant_pullback hφ hf)).comp
    (τ.sectionsAction.k0Restrict φ hφ)

include hb

/-- **Pull-back to a slice of an induced space is bijective.** -/
theorem bijective_k0Pull_of_slice (hf : IsClosedEmbedding f)
    (hsurj : ∀ x, ∃ (g : G) (y : Y), g • f y = x)
    (hfib : ∀ (g : G) (y y' : Y), g • f y = f y' → g ∈ Set.range φ)
    (hsum : HasRestrictedSummands φ) : Function.Bijective (hb.k0Pull hφ hf.isProperMap) := by
  let _ : MulAction K X := MulAction.compHom _ φ
  have : ContinuousSMul K X := ⟨(hφ.comp continuous_fst).smul continuous_snd⟩
  let _ : MulAction K P := MulAction.compHom _ φ
  have hb' : IsBundleMap σ (τ.comapGroup φ hφ (fun _ _ => rfl) (fun _ _ => rfl)) f F :=
    ⟨hb.continuous_map, hb.proj_map, hb.map_act, hb.map_smul⟩
  exact k0Map_sliceMap_bijective hb' hf hsurj hfib hsum

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [LocallyCompactSpace X]
  [IsTopologicalGroup K] [CompactSpace K] in
/-- A map of twistings whose base map goes into an invariant subset. -/
theorem toSubset (S : SubMulAction G X) (h : ∀ y, f y ∈ (S : Set X)) :
    IsBundleMapAlong φ σ (τ.restrict S) (fun y => ⟨f y, h y⟩)
      (fun q => ⟨F q, show τ.proj (F q) ∈ (S : Set X) by rw [hb.proj_map]; exact h _⟩) :=
  ⟨hb.continuous_map.subtype_mk _, fun q => Subtype.ext (hb.proj_map q),
    fun q u => Subtype.ext (hb.map_act q u), fun k q => Subtype.ext (hb.map_smul k q)⟩

omit [T2Space X] [LocallyCompactSpace X] in
/-- Pull-backs compose. -/
theorem k0Pull_k0Map {Z R : Type*} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    [TopologicalSpace R] [MulAction G R] {ρ : CompactOperatorBundle G Z H R} {f' : Y → Z}
    {F' : Q → R} {e : Z → X} {E : R → P} (hb' : IsBundleMapAlong φ σ ρ f' F')
    (hE : IsBundleMap ρ τ e E) (he : IsProperMap e) (hf : IsProperMap f) (hf' : IsProperMap f')
    (h : ∀ q, E (F' q) = F q) (u : τ.sectionsAction.k0) :
    hb'.k0Pull hφ hf' (AlgAction.k0Map (hE.pullback he) (hE.isEquivariant_pullback he) u) =
      hb.k0Pull hφ hf u :=
  AlgAction.k0Map_k0Restrict_comp hφ _ _ _
    (fun s => Sections.ext fun q => congrArg (fun p => s p) (h q)) u

end IsBundleMapAlong

end slice

section point

variable {τ} {x} {Y Q : Type*} [TopologicalSpace Y] [MulAction (stabilizer G x) Y]
  [ContinuousSMul (stabilizer G x) Y] [Unique Y] [TopologicalSpace Q]
  [MulAction (stabilizer G x) Q] {σ : CompactOperatorBundle (stabilizer G x) Y H Q} {F : Q → P}
  (hb : IsBundleMapAlong (stabilizer G x).subtype σ τ (fun _ => x) F)

include hb

/-- Restriction of classes from the orbit of a point to the point is bijective. -/
theorem bijective_k0Pull_orbit :
    Function.Bijective ((hb.toSubset (orbitSet G x) fun _ => mem_orbit_self x).k0Pull
      continuous_subtype_val continuous_const.isProperMap) := by
  have : LocallyCompactSpace (orbitSet G x) := isCompact_orbitSet.isClosed.locallyCompactSpace
  exact (hb.toSubset (orbitSet G x) fun _ => mem_orbit_self x).bijective_k0Pull_of_slice
    continuous_subtype_val
    (continuous_const.isClosedEmbedding (Function.injective_of_subsingleton _))
    (fun y => by
      obtain ⟨g, hg⟩ := y.2
      exact ⟨g, default, Subtype.ext hg⟩)
    (fun g _ _ hg => ⟨⟨g, congrArg Subtype.val hg⟩, rfl⟩)
    (hasRestrictedSummands_of_isClosedEmbedding
      (isClosed_eq (continuous_id.smul continuous_const)
        continuous_const).isClosedEmbedding_subtypeVal)

/-- **A class whose restriction to a point vanishes** is zero over a closed invariant neighbourhood
of the point. -/
theorem exists_k0Map_restrict_eq_zero (u : τ.sectionsAction.k0)
    (hu : hb.k0Pull continuous_subtype_val continuous_const.isProperMap u = 0) :
    ∃ S : InvariantNhds G x, AlgAction.k0Map ((τ.isBundleMap_restrict S.subset).pullback
      S.isClosed.isClosedEmbedding_subtypeVal.isProperMap)
      ((τ.isBundleMap_restrict S.subset).isEquivariant_pullback _) u = 0 := by
  obtain ⟨S₀⟩ : Nonempty (InvariantNhds G x) := inferInstance
  obtain ⟨S, h, hS⟩ := (τ.isLimitCone_orbit x).exists_k0Map_eq_zero
    (AlgAction.k0Map ((τ.isBundleMap_restrict S₀.subset).pullback
      S₀.isClosed.isClosedEmbedding_subtypeVal.isProperMap)
      ((τ.isBundleMap_restrict S₀.subset).isEquivariant_pullback _) u)
    ((injective_iff_map_eq_zero _).1 (bijective_k0Pull_orbit hb).1 _
      (((hb.toSubset S₀.subset fun _ => mem_of_mem_nhds S₀.mem_nhds).k0Pull_k0Map
        continuous_subtype_val (hb.toSubset (orbitSet G x) fun _ => mem_orbit_self x)
        (τ.isBundleMap_restrict_inclusion _ (orbitSet_subset S₀)) _
        continuous_const.isProperMap _ (fun _ => rfl) _).trans
          ((hb.k0Pull_k0Map continuous_subtype_val _ (τ.isBundleMap_restrict S₀.subset) _
            continuous_const.isProperMap _ (fun _ => rfl) u).trans hu)))
  have e := (AlgAction.k0Map_k0Map ((τ.isBundleMap_restrict S₀.subset).isEquivariant_pullback _)
    (τ.isEquivariant_restrictMap (InvariantNhds.subset_of_le h) S.isClosed) u).symm.trans hS
  exact ⟨S, (AlgAction.k0Map_congr _ _ (fun _ => rfl) u).trans e⟩

/-- **Every class at a point is the restriction of a class** over a closed invariant neighbourhood
of the point. -/
theorem exists_k0Pull_restrict_eq (v : σ.sectionsAction.k0) :
    ∃ (S : InvariantNhds G x) (u : (τ.restrict S.subset).sectionsAction.k0),
      (hb.toSubset S.subset fun _ => mem_of_mem_nhds S.mem_nhds).k0Pull continuous_subtype_val
        continuous_const.isProperMap u = v := by
  obtain ⟨w, rfl⟩ := (bijective_k0Pull_orbit hb).2 v
  obtain ⟨S, u, rfl⟩ := (τ.isLimitCone_orbit x).exists_k0Map_eq w
  exact ⟨S, u, ((hb.toSubset S.subset fun _ => mem_of_mem_nhds S.mem_nhds).k0Pull_k0Map
    continuous_subtype_val (hb.toSubset (orbitSet G x) fun _ => mem_orbit_self x)
    (τ.isBundleMap_restrict_inclusion _ (orbitSet_subset S)) _ continuous_const.isProperMap _
      (fun _ => rfl) u).symm⟩

end point

section twistedMap

open FurtherNotions.TwistedDegree

variable {τ} {K Y Q : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y] [TopologicalSpace Q]
  [MulAction K Q] {σ : CompactOperatorBundle K Y H Q} {φ : K →ₜ* G}

omit [T2Space X] [LocallyCompactSpace X] in
/-- The pull-back of twisted classes is that of the classes of the sections. -/
theorem IsBundleMap.twistedMap_twistedKEquiv {f : Y → Along φ X} {F : Q → Along φ P}
    (hF : IsBundleMap σ (τ.along φ) f F) (hf : IsProperMap f) (u : τ.sectionsAction.k0) :
    hF.twistedMap hf (τ.twistedKEquiv u) =
      σ.twistedKEquiv ((isBundleMapAlong_out hF).k0Pull φ.continuous hf u) :=
  Subtype.ext ((k0Map_eq_pullClass hF hf _).trans
    ((isBundleMapAlong_out hF).pullClass_coe hf φ.continuous u))

end twistedMap

section point

open EquivariantVectorBundle

variable {τ} {x} {Y Q : Type*} [TopologicalSpace Y] [MulAction (stabilizer G x) Y]
  [ContinuousSMul (stabilizer G x) Y] [Unique Y] [TopologicalSpace Q]
  [MulAction (stabilizer G x) Q] {σ : CompactOperatorBundle (stabilizer G x) Y H Q}
  {F : Q → Along (stabilizerHom (G := G) x) P}
  (hb : IsBundleMap σ (τ.along (stabilizerHom x)) (fun _ => Along.mk _ x) F)

/-- **A twisted class whose restriction to a point vanishes**, for the stabiliser of the point, is
zero over a closed invariant neighbourhood of the point. -/
theorem exists_forall_twistedMap_eq_zero (hf : IsProperMap fun _ : Y => Along.mk
    (stabilizerHom (G := G) x) x) (u : τ.twistedK) (hu : hb.twistedMap hf u = 0) :
    ∃ S : SubMulAction G X, IsClosed (S : Set X) ∧ (S : Set X) ∈ 𝓝 x ∧
      ∀ {R : Type*} [TopologicalSpace R] [MulAction G R] (ρ : CompactOperatorBundle G S H R)
        {E : R → Along (.id G) P}
        (hE : IsBundleMap ρ (τ.along (.id G)) (fun s : S => Along.mk _ (s : X)) E)
        (hp : IsProperMap fun s : S => Along.mk (.id G) (s : X)), hE.twistedMap hp u = 0 := by
  obtain ⟨v, rfl⟩ := τ.twistedKEquiv.surjective u
  obtain ⟨S, hS⟩ := exists_k0Map_restrict_eq_zero
    (FurtherNotions.TwistedDegree.isBundleMapAlong_out hb) v
    ((map_eq_zero_iff _ σ.twistedKEquiv.injective).1
      ((hb.twistedMap_twistedKEquiv hf v).symm.trans hu))
  refine ⟨S.subset, S.isClosed, S.mem_nhds, fun ρ E hE hp => ?_⟩
  have hE' := FurtherNotions.TwistedDegree.isBundleMapAlong_out hE
  have h := hE'.k0Pull_k0Map (ContinuousMonoidHom.id G).continuous
    (hE'.toSubset S.subset fun s => s.2) (τ.isBundleMap_restrict S.subset)
    S.isClosed.isClosedEmbedding_subtypeVal.isProperMap hp isProperMap_id (fun _ => rfl) v
  rw [hS, map_zero] at h
  exact (hE.twistedMap_twistedKEquiv hp v).trans
    ((congrArg ρ.twistedKEquiv h.symm).trans (map_zero _))

end point

section trivial

open EquivariantVectorBundle FurtherNotions.TwistedDegree

variable {G X K : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [Group K] [TopologicalSpace K]

/-- A fixed point of a group as a map of the trivial twistings. -/
theorem isBundleMap_trivial_const {φ : K →ₜ* G} {x : X} (h : ∀ k, φ k • x = x) :
    IsBundleMap (trivialTwisting K (WithTrivialAction K PUnit.{1}) ℂ)
      ((trivialTwisting G X ℂ).along φ) (fun _ => Along.mk φ x)
      (fun p => Along.mk φ (x, p.2)) where
  continuous_map := continuous_const.prodMk continuous_snd
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul k _ := Prod.ext (h k).symm rfl

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [LocallyCompactSpace X] {x : X}

/-- **Every class of a point is the restriction of a class** over a closed invariant neighbourhood
of the point. -/
theorem exists_twistedMap_const_eq (v : (trivialTwisting (stabilizer G x)
    (WithTrivialAction (stabilizer G x) PUnit.{1}) ℂ).twistedK) :
    ∃ (S : SubMulAction G X) (hx : x ∈ S) (u : (trivialTwisting G S ℂ).twistedK),
      IsClosed (S : Set X) ∧ (S : Set X) ∈ 𝓝 x ∧
      (isBundleMap_trivial_const (φ := stabilizerHom x) (x := (⟨x, hx⟩ : S))
        fun g => Subtype.ext (mem_stabilizer_iff.1 g.2)).twistedMap
          continuous_const.isProperMap u = v := by
  obtain ⟨v, rfl⟩ := (trivialTwisting (stabilizer G x)
    (WithTrivialAction (stabilizer G x) PUnit.{1}) ℂ).twistedKEquiv.surjective v
  obtain ⟨S, u, rfl⟩ := exists_k0Pull_restrict_eq (τ := trivialTwisting G X ℂ)
    (isBundleMapAlong_out (isBundleMap_trivial_const (φ := stabilizerHom x) (x := x)
      fun g => g.2)) v
  have hE : IsBundleMap (trivialTwisting G S.subset ℂ) ((trivialTwisting G X ℂ).restrict S.subset)
      id (fun p => ⟨(p.1.1, p.2), p.1.2⟩) :=
    ⟨((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _,
      fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨S.subset, mem_of_mem_nhds S.mem_nhds, (trivialTwisting G S.subset ℂ).twistedKEquiv
    (AlgAction.k0Map (hE.pullback isProperMap_id) (hE.isEquivariant_pullback _) u), S.isClosed,
    S.mem_nhds, ?_⟩
  have hb : IsBundleMap (trivialTwisting (stabilizer G x)
      (WithTrivialAction (stabilizer G x) PUnit.{1}) ℂ)
      ((trivialTwisting G S.subset ℂ).along (stabilizerHom x))
      (fun _ => Along.mk _ ⟨x, mem_of_mem_nhds S.mem_nhds⟩) (fun p => Along.mk _ (⟨x, _⟩, p.2)) :=
    isBundleMap_trivial_const fun g => Subtype.ext (mem_stabilizer_iff.1 g.2)
  refine (hb.twistedMap_twistedKEquiv _ _).trans (congrArg _ ?_)
  exact IsBundleMapAlong.k0Pull_k0Map _ _ (isBundleMapAlong_out hb) hE _ _ _ (fun _ => rfl) u

end trivial

end CompactOperatorBundle

end KTheory
