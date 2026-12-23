/-
The first cohomology and the components of a bordism glued along a connected surface.
-/
import Canon.Lemmas.AlgebraicTopology.LocalPotential
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.FurtherProofs.LaszloTransport.MaslovParity

/-!
# Betti numbers of a glued bordism

The lowest part of the Mayer–Vietoris sequence of a gluing along a connected, possibly empty,
manifold.

## Main results

* `LaszloTransport.eq_zero_of_map_eq_zero`: restriction to the two pieces is injective on first
  cohomology.
* `LaszloTransport.finrank_one_gluing`: the first Betti number of a glued bordism.
* `LaszloTransport.finrank_locallyConstant_gluing`: the number of its components.
-/

open AlgebraicTopology BordismB CategoryTheory Module Simplicial Opposite SingularCochain
  SingularSimplex Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace LaszloTransport

/-- A class of first cohomology whose pull-back along `f` is zero has a potential along `f`. -/
theorem exists_potential_of_map_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (φ : singularCocyclesB ℝ Y ℝ 1)
    (h : singularCohomologyB.map ℝ ℝ 1 f (Submodule.Quotient.mk φ) = 0) :
    ∃ g : X → ℝ, ∀ {a b : X} (p : Path a b),
      (φ : singularCochain Y ℝ 1) (ofPath (p.map f.continuous)) = g b - g a := by
  rw [singularCohomologyB.map_mk] at h
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 h
  have h2 : ((singularCocycleMap ℝ ℝ 1 f φ : singularCocyclesB ℝ X ℝ 1) : singularCochain X ℝ 1) ∈
      oneCoboundariesSubmodule ℝ X ℝ := (singularCoboundaries_one_eq ℝ X ℝ).le h1
  obtain ⟨ψ, hψ⟩ := mem_oneCoboundaries.1 h2
  refine ⟨fun x => ψ (vertexAt x), fun {a b} p => ?_⟩
  have h3 := hψ (ofPath p)
  rw [δ_zero_ofPath, δ_one_ofPath] at h3
  rw [← h3, ← toSSet_map_ofPath]
  rfl

/-- A potential along an embedding gives the value of a cocycle on the paths in its range. -/
theorem apply_ofPath_eq_sub {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    (hf : IsEmbedding f) {φ : singularCochain Y ℝ 1} {g : X → ℝ}
    (hg : ∀ {a b : X} (p : Path a b), φ (ofPath (p.map f.continuous)) = g b - g a) {F : Y → ℝ}
    {k : ℝ} (hF : ∀ x, F (f x) = g x + k) {a b : Y} (p : Path a b) (hp : ∀ t, p t ∈ range f) :
    φ (ofPath p) = F b - F a := by
  obtain ⟨a', rfl⟩ : a ∈ range f := p.source ▸ hp 0
  obtain ⟨b', rfl⟩ : b ∈ range f := p.target ▸ hp 1
  let q : Path a' b' :=
    { toFun := fun t => hf.toHomeomorph.symm ⟨p t, hp t⟩
      continuous_toFun := hf.toHomeomorph.symm.continuous.comp (p.continuous.subtype_mk hp)
      source' := (Homeomorph.symm_apply_eq _).2 (Subtype.ext p.source)
      target' := (Homeomorph.symm_apply_eq _).2 (Subtype.ext p.target) }
  have hq : q.map f.continuous = p := Path.ext (funext fun t =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨p t, hp t⟩))
  rw [← hq, hg, hF, hF]
  ring

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- **Restriction to the two pieces of a gluing** along a connected manifold is injective on first
cohomology. -/
theorem eq_zero_of_map_eq_zero [PreconnectedSpace N.carrier]
    (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂) {c : singularCohomologyB ℝ X.carrier ℝ 1}
    (h₁ : singularCohomologyB.map ℝ ℝ 1 ⟨j₁, hg.continuous_left⟩ c = 0)
    (h₂ : singularCohomologyB.map ℝ ℝ 1 ⟨j₂, hg.continuous_right⟩ c = 0) : c = 0 := by
  classical
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  have hφ : (φ : singularCochain X.carrier ℝ 1) ∈ oneCocycles X.carrier ℝ :=
    (mem_oneCocyclesSubmodule ℝ).1 ((singularCocycles_one_eq ℝ X.carrier ℝ).le φ.2)
  obtain ⟨f, hf⟩ := exists_potential_of_map_eq_zero _ φ h₁
  obtain ⟨g, hgp⟩ := exists_potential_of_map_eq_zero _ φ h₂
  have hseam : ∀ y, j₁ (W₁.outEnd y) = j₂ (W₂.inEnd y) := fun y => (hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  -- the two potentials differ by a constant on the seam
  obtain ⟨k, hk⟩ : ∃ k, ∀ y, f (W₁.outEnd y) = g (W₂.inEnd y) + k := by
    by_cases hN : Nonempty N.carrier
    swap
    · exact ⟨0, fun y => (hN ⟨y⟩).elim⟩
    obtain ⟨y₀⟩ := hN
    have : ConnectedSpace N.carrier := { toNonempty := ⟨y₀⟩ }
    have : LocallyPathConnectedSpace N.carrier :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin m)) _
    have : PathConnectedSpace N.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
    refine ⟨f (W₁.outEnd y₀) - g (W₂.inEnd y₀), fun y => ?_⟩
    let q := PathConnectedSpace.somePath y₀ y
    have e1 := hf (q.map W₁.outEnd.continuous)
    have e2 := hgp (q.map W₂.inEnd.continuous)
    have e3 : ofPath ((q.map W₁.outEnd.continuous).map hg.continuous_left) =
        ofPath ((q.map W₂.inEnd.continuous).map hg.continuous_right) := by
      refine ext_toMap fun s => ?_
      rw [toMap_ofPath, toMap_ofPath]
      exact hseam _
    have e4 := (congrArg (φ : singularCochain X.carrier ℝ 1) e3)
    have e5 := e1.symm.trans (e4.trans e2)
    linarith
  let F : X.carrier → ℝ := Function.extend j₁ f (Function.extend j₂ (fun w => g w + k) 0)
  have hF₁ : ∀ w, F (j₁ w) = f w + 0 := fun w => by
    rw [add_zero]
    exact hg.injective_left.extend_apply _ _ w
  have hF₂ : ∀ w, F (j₂ w) = g w + k := fun w => by
    by_cases hw : ∃ v, j₁ v = j₂ w
    · obtain ⟨v, hv⟩ := hw
      obtain ⟨y, rfl, rfl⟩ := (hg.eq_iff _ _).1 hv
      rw [← hv, hF₁, add_zero]
      exact hk y
    · exact (Function.extend_apply' _ _ _ hw).trans (hg.injective_right.extend_apply _ _ w)
  have hside : ∀ {a b : X.carrier} (p : Path a b),
      ((∀ t, p t ∈ range j₁) ∨ ∀ t, p t ∈ range j₂) →
        (φ : singularCochain X.carrier ℝ 1) (ofPath p) = F b - F a := fun p hp => by
    rcases hp with hp | hp
    · exact apply_ofPath_eq_sub (f := ⟨j₁, hg.continuous_left⟩)
        (hg.continuous_left.isClosedEmbedding hg.injective_left).isEmbedding hf hF₁ p hp
    · exact apply_ofPath_eq_sub (f := ⟨j₂, hg.continuous_right⟩)
        (hg.continuous_right.isClosedEmbedding hg.injective_right).isEmbedding hgp hF₂ p hp
  refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℝ X.carrier ℝ _ fun x γ => ?_
  refine (map_ofPath_eq_sub_of_local hφ F (fun p => ?_) γ).trans (sub_self _)
  have hcov : ∀ z, z ∈ range j₁ ∨ z ∈ range j₂ := fun z => hg.range_union.ge (mem_univ z)
  by_cases hp₂ : p ∈ range j₂
  swap
  · exact ⟨(range j₂)ᶜ, (isCompact_range hg.continuous_right).isClosed.isOpen_compl.mem_nhds hp₂,
      fun a b δ hδ => hside δ (.inl fun t => (hcov _).resolve_right (hδ t))⟩
  by_cases hp₁ : p ∈ range j₁
  swap
  · exact ⟨(range j₁)ᶜ, (isCompact_range hg.continuous_left).isClosed.isOpen_compl.mem_nhds hp₁,
      fun a b δ hδ => hside δ (.inr fun t => (hcov _).resolve_left (hδ t))⟩
  -- near the seam a path is pushed to the seam
  set β := bicollar W₁ W₂ j₁ j₂
  have hβ : IsOpenEmbedding β :=
    hg.isLocalDiffeomorph_bicollar.isLocalHomeomorph.isOpenEmbedding_of_injective
      hg.injective_bicollar
  have hpβ : p ∈ range β := by
    obtain ⟨w, rfl⟩ := hp₁
    obtain ⟨w', hw'⟩ := hp₂
    obtain ⟨y, rfl, -⟩ := (hg.eq_iff _ _).1 hw'.symm
    exact ⟨(0, y), hg.bicollar_zero y⟩
  refine ⟨range β, hβ.isOpen_range.mem_nhds hpβ, fun a b δ hδ => ?_⟩
  let q : C(unitInterval, ℝ × N.carrier) :=
    ⟨fun t => hβ.isEmbedding.toHomeomorph.symm ⟨δ t, hδ t⟩,
      hβ.isEmbedding.toHomeomorph.symm.continuous.comp (δ.continuous.subtype_mk hδ)⟩
  have hq : ∀ t, β (q t) = δ t := fun t =>
    congrArg Subtype.val (hβ.isEmbedding.toHomeomorph.apply_symm_apply ⟨δ t, hδ t⟩)
  let G : C(ℝ × ℝ, X.carrier) :=
    ⟨fun v => β ((clampI v.1 : ℝ) * (q (clampI v.2)).1, (q (clampI v.2)).2), by
      have := hβ.continuous
      fun_prop⟩
  have hseg : ∀ v w : ℝ × ℝ,
      ((∀ t : unitInterval, G ((1 - (t : ℝ)) • v + (t : ℝ) • w) ∈ range j₁) ∨
        ∀ t : unitInterval, G ((1 - (t : ℝ)) • v + (t : ℝ) • w) ∈ range j₂) →
      (φ : singularCochain X.carrier ℝ 1) (seg G v w) = F (G w) - F (G v) := fun v w h => by
    let r : Path (G v) (G w) :=
      { toFun := fun t => G ((1 - (t : ℝ)) • v + (t : ℝ) • w)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    rw [seg_eq_ofPath G v w r fun t => rfl]
    exact hside r h
  -- the vertical paths stay on one side
  have hvert : ∀ c : ℝ, (∀ v : ℝ × ℝ, v.2 = c → G v ∈ range j₁) ∨
      ∀ v : ℝ × ℝ, v.2 = c → G v ∈ range j₂ := fun c => by
    rcases le_total (q (clampI c)).1 0 with h | h
    · refine .inl fun v hv => (hg.bicollar_mem_range_left_iff _).2 ?_
      exact mul_nonpos_of_nonneg_of_nonpos (clampI v.1).2.1 (hv ▸ h)
    · refine .inr fun v hv => (hg.bicollar_mem_range_right_iff _).2 ?_
      exact mul_nonneg (clampI v.1).2.1 (hv ▸ h)
  have e1 := hseg (1, 0) (0, 0) ((hvert 0).imp (fun h t => h _ (by simp)) fun h t => h _ (by simp))
  have e2 := hseg (0, 1) (1, 1) ((hvert 1).imp (fun h t => h _ (by simp)) fun h t => h _ (by simp))
  have e3 := hseg (0, 0) (0, 1) (.inl fun t => (hg.bicollar_mem_range_left_iff _).2
    (by simp [clampI_zero]))
  have e4 := map_seg_add hφ G (1, 0) (0, 0) (1, 1)
  have e5 := map_seg_add hφ G (0, 0) (0, 1) (1, 1)
  have e6 : seg G (1, 0) (1, 1) = ofPath δ := seg_eq_ofPath G _ _ δ fun t => by
    refine Eq.trans ?_ (hq t)
    simp [G, clampI_one, clampI_coe]
  have ha : G (1, 0) = a := by
    refine Eq.trans ?_ ((hq 0).trans δ.source)
    simp [G, clampI_one, clampI_zero]
  have hb : G (1, 1) = b := by
    refine Eq.trans ?_ ((hq 1).trans δ.target)
    simp [G, clampI_one]
  rw [← e6, e4, e5, e1, e2, e3, ha, hb]
  ring

/-- The first cohomology of a bordism has finite dimension. -/
theorem finiteDimensional_one (W : BordismB M N) :
    FiniteDimensional ℝ (singularCohomologyB ℝ W.carrier ℝ 1) :=
  singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡∂ (m + 1)) _

/-- **The first Betti number of a gluing** along a connected manifold. -/
theorem finrank_one_gluing [PreconnectedSpace N.carrier] (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂) :
    finrank ℝ (singularCohomologyB ℝ X.carrier ℝ 1) =
      finrank ℝ (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 W₁.outEnd)) +
        finrank ℝ (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 W₂.inEnd)) +
        finrank ℝ ↥(LinearMap.range (singularCohomologyB.map ℝ ℝ 1 W₁.outEnd) ⊓
          LinearMap.range (singularCohomologyB.map ℝ ℝ 1 W₂.inEnd)) := by
  have := finiteDimensional_one W₁
  have := finiteDimensional_one X
  set r₁ := singularCohomologyB.map ℝ ℝ 1 W₁.outEnd
  set r₂ := singularCohomologyB.map ℝ ℝ 1 W₂.inEnd
  let ρ₁ := singularCohomologyB.map ℝ ℝ 1 (⟨j₁, hg.continuous_left⟩ : C(W₁.carrier, X.carrier))
  let ρ₂ := singularCohomologyB.map ℝ ℝ 1 (⟨j₂, hg.continuous_right⟩ : C(W₂.carrier, X.carrier))
  have hseam : ∀ c, r₁ (ρ₁ c) = r₂ (ρ₂ c) := fun c => (hg.map_ends_eq c).2.1
  have hrange : LinearMap.range ρ₁ = (LinearMap.range r₂).comap r₁ := by
    ext a
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨ρ₂ c, (hseam c).symm⟩
    · rintro ⟨b, hb⟩
      obtain ⟨c, hc, -⟩ := hg.exists_map_left_eq_and_map_right_eq ℝ ℝ a b hb.symm
      exact ⟨c, hc⟩
  have hker : finrank ℝ (LinearMap.ker ρ₁) = finrank ℝ (LinearMap.ker r₂) := by
    refine (LinearEquiv.ofBijective ((ρ₂.domRestrict (LinearMap.ker ρ₁)).codRestrict
      (LinearMap.ker r₂) fun c => ?_) ⟨?_, ?_⟩).finrank_eq
    · show r₂ (ρ₂ c) = 0
      rw [← hseam, show ρ₁ c = 0 from c.2, map_zero]
    · refine (injective_iff_map_eq_zero _).2 fun c hc => Subtype.ext ?_
      exact eq_zero_of_map_eq_zero hg c.2 (congrArg Subtype.val hc)
    · rintro ⟨b, hb⟩
      obtain ⟨c, hc, hc'⟩ := hg.exists_map_left_eq_and_map_right_eq ℝ ℝ 0 b
        ((map_zero _).trans hb.symm)
      exact ⟨⟨c, hc⟩, Subtype.ext hc'⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker ρ₁
  have h2 := finrank_eq_of_ker_le r₁ (R := (LinearMap.range r₂).comap r₁) fun x hx => by
    rw [Submodule.mem_comap, show r₁ x = 0 from hx]
    exact Submodule.zero_mem _
  rw [Submodule.map_comap_eq] at h2
  rw [hrange] at h1
  omega

/-- Locally constant functions on a compact locally connected space have finite dimension. -/
instance finiteDimensional_locallyConstant (Y : Type) [TopologicalSpace Y] [CompactSpace Y]
    [LocallyConnectedSpace Y] : FiniteDimensional ℝ (LocallyConstant Y ℝ) := by
  let E : LocallyConstant Y ℝ →ₗ[ℝ] (ConnectedComponents Y → ℝ) :=
    { toFun := fun f c => f c.out
      map_add' := fun f g => rfl
      map_smul' := fun a f => rfl }
  refine FiniteDimensional.of_injective E fun f g h => LocallyConstant.ext fun x => ?_
  have hx : (ConnectedComponents.mk x).out ∈ connectedComponent x :=
    ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _)
  have h1 : ∀ e : LocallyConstant Y ℝ, e (ConnectedComponents.mk x).out = e x := fun e =>
    e.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent hx
      mem_connectedComponent
  rw [← h1 f, ← h1 g]
  exact congrFun h _

/-- Locally constant functions on the two pieces with the same values on the seam are glued. -/
theorem exists_locallyConstant_gluing (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂)
    (f : LocallyConstant W₁.carrier ℝ) (g : LocallyConstant W₂.carrier ℝ)
    (h : ∀ y, f (W₁.outEnd y) = g (W₂.inEnd y)) :
    ∃ F : LocallyConstant X.carrier ℝ, (∀ w, F (j₁ w) = f w) ∧ ∀ w, F (j₂ w) = g w := by
  let F : X.carrier → ℝ := Function.extend j₁ f (Function.extend j₂ g 0)
  have hF₁ : ∀ w, F (j₁ w) = f w := fun w => hg.injective_left.extend_apply _ _ w
  have hF₂ : ∀ w, F (j₂ w) = g w := fun w => by
    by_cases hw : ∃ v, j₁ v = j₂ w
    · obtain ⟨v, hv⟩ := hw
      obtain ⟨y, rfl, rfl⟩ := (hg.eq_iff _ _).1 hv
      rw [← hv, hF₁]
      exact h y
    · exact (Function.extend_apply' _ _ _ hw).trans (hg.injective_right.extend_apply _ _ w)
  refine ⟨⟨F, fun s => ?_⟩, hF₁, hF₂⟩
  have hs : (F ⁻¹' s)ᶜ = j₁ '' (f ⁻¹' sᶜ) ∪ j₂ '' (g ⁻¹' sᶜ) := by
    ext x
    constructor
    · intro hx
      rcases hg.range_union.ge (mem_univ x) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact .inl ⟨w, fun hw => hx (by rwa [mem_preimage, hF₁]), rfl⟩
      · exact .inr ⟨w, fun hw => hx (by rwa [mem_preimage, hF₂]), rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) hx
      · exact hw (by rwa [mem_preimage, hF₁] at hx)
      · exact hw (by rwa [mem_preimage, hF₂] at hx)
  rw [← isClosed_compl_iff, hs]
  exact ((hg.continuous_left.isClosedEmbedding hg.injective_left).isClosedMap _
    (isClosed_compl_iff.2 (f.isLocallyConstant s))).union
    ((hg.continuous_right.isClosedEmbedding hg.injective_right).isClosedMap _
    (isClosed_compl_iff.2 (g.isLocallyConstant s)))

/-- A bordism is locally connected. -/
theorem locallyConnectedSpace_carrier (W : BordismB M N) : LocallyConnectedSpace W.carrier :=
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace (m + 1)) W.carrier
  inferInstance

/-- **The components of a gluing** along a connected manifold. -/
theorem finrank_locallyConstant_gluing [PreconnectedSpace N.carrier]
    (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂) :
    finrank ℝ (LocallyConstant X.carrier ℝ) + finrank ℝ (LocallyConstant N.carrier ℝ) =
      finrank ℝ (LocallyConstant W₁.carrier ℝ) + finrank ℝ (LocallyConstant W₂.carrier ℝ) := by
  have := locallyConnectedSpace_carrier W₂
  have := locallyConnectedSpace_carrier X
  let ρ₁ : LocallyConstant X.carrier ℝ →ₗ[ℝ] LocallyConstant W₁.carrier ℝ :=
    LocallyConstant.comapₗ ℝ ⟨j₁, hg.continuous_left⟩
  let ρ₂ : LocallyConstant X.carrier ℝ →ₗ[ℝ] LocallyConstant W₂.carrier ℝ :=
    LocallyConstant.comapₗ ℝ ⟨j₂, hg.continuous_right⟩
  let r₂ : LocallyConstant W₂.carrier ℝ →ₗ[ℝ] LocallyConstant N.carrier ℝ :=
    LocallyConstant.comapₗ ℝ W₂.inEnd
  have hseam : ∀ y, j₁ (W₁.outEnd y) = j₂ (W₂.inEnd y) := fun y => (hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hr₂ : LinearMap.range r₂ = ⊤ := LinearMap.range_eq_top.2 fun f => by
    obtain ⟨a, rfl⟩ := f.exists_eq_const
    exact ⟨LocallyConstant.const _ a, rfl⟩
  have hρ₁ : LinearMap.range ρ₁ = ⊤ := LinearMap.range_eq_top.2 fun f => by
    obtain ⟨g, hg₂⟩ := LinearMap.range_eq_top.1 hr₂ (f.comap W₁.outEnd)
    obtain ⟨F, hF, -⟩ := exists_locallyConstant_gluing hg f g fun y =>
      (LocallyConstant.congr_fun hg₂ y).symm
    exact ⟨F, LocallyConstant.ext hF⟩
  have hker : finrank ℝ (LinearMap.ker ρ₁) = finrank ℝ (LinearMap.ker r₂) := by
    refine (LinearEquiv.ofBijective ((ρ₂.domRestrict (LinearMap.ker ρ₁)).codRestrict
      (LinearMap.ker r₂) fun F => ?_) ⟨?_, ?_⟩).finrank_eq
    · refine LocallyConstant.ext fun y => ?_
      show (F : LocallyConstant X.carrier ℝ) (j₂ (W₂.inEnd y)) = 0
      rw [← hseam]
      exact LocallyConstant.congr_fun F.2 (W₁.outEnd y)
    · refine (injective_iff_map_eq_zero _).2 fun F hF => Subtype.ext (LocallyConstant.ext ?_)
      intro x
      rcases hg.range_union.ge (mem_univ x) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact LocallyConstant.congr_fun F.2 w
      · exact LocallyConstant.congr_fun (congrArg Subtype.val hF) w
    · rintro ⟨g, hg₂⟩
      obtain ⟨F, hF, hF'⟩ := exists_locallyConstant_gluing hg 0 g fun y =>
        (LocallyConstant.congr_fun hg₂ y).symm
      exact ⟨⟨F, LocallyConstant.ext hF⟩, Subtype.ext (LocallyConstant.ext hF')⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker ρ₁
  have h2 := LinearMap.finrank_range_add_finrank_ker r₂
  rw [hρ₁, finrank_top] at h1
  rw [hr₂, finrank_top] at h2
  omega

end LaszloTransport

end
