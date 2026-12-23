/-
Integrals over charts of obstruction theories without obstructions.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Count.Values
import Canon.Lemmas.GromovWitten.Orbibundle.Extension
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.LocalInjective
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.WithoutObstructions
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.ConnectedSupport
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.InjectiveDegree
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.LeastAutomorphisms

/-!
# Integrals over charts without obstructions

Let the objects form a compact orbifold, and let a chart of an obstruction theory have no
obstructions.  The integral over the deformations of a class with support at the points of the chart
is then a multiple of its integral over the orbifold.  The factor is the sum of the local degrees,
each one or minus one, at the deformations of one object near the chart, counted with their
automorphisms.  So its absolute value is at most the number of sheets.

## Main results

* `GromovWitten.ObstructionChart.exists_value`: the local degree.
* `GromovWitten.ObstructionChart.exists_norm_le`: the integral.
* `GromovWitten.ObstructionChart.HasClass.exists_norm_le_one`: the values of the virtual class.
-/

open AlgebraicTopology OpenCochains Set StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon Topology
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- A cocycle with support in an open set kills the relative cycles if it kills those of the open
set. -/
private theorem killsRelCycles_of_isOpen {X : Type*} [TopologicalSpace X] {S U : Set X}
    (hS : IsClosed S) (hU : IsOpen U) (hSU : S ⊆ U) {k : ℕ} {T : singularCochain X ℂ k}
    (hT : IsRelCocycleOn S univ T) (h : KillsRelCycles S U T) : KillsRelCycles S univ T := by
  have e : ⋃ i ∈ ({()} : Finset Unit), (fun _ => S) i = S := Finset.set_biUnion_singleton _ _
  have h1 := killsRelCycles_of_cover (t := ({()} : Finset Unit)) (S := fun _ => S) (U := fun _ => U)
    (T := T)
  rw [e] at h1
  exact h1 hS (fun _ _ => hU) (fun _ _ => hSU) (fun i _ j _ hij => absurd rfl hij) hT fun _ _ => h

namespace ObstructionChart

variable {M B : Type} [TopologicalSpace M] [T2Space M] [MulAction (Unit → ℂˣ) M]
  [TopologicalSpace B] [T2Space B] {D r : ℕ} {aut : M → ℕ} {chart : B → OrbifoldChart D B}
  {i : C(B, M)} (K : ObstructionChart aut chart i) {weight : B → ℕ}
  {chartM : M → OrbifoldChart r M}

/-- **The local degree** of a chart without obstructions is one or minus one. -/
theorem exists_value (hB : IsOrbifoldAtlas weight chart) (h0 : K.obstructionRank = 0)
    (hr : K.rank + D ≠ 0) {e : OrbifoldChart (K.rank + D) M}
    (he : ∃ V ∈ 𝓝 e.centre, InjOn e.map V)
    (haut : ∀ᶠ x in 𝓝 (e.map e.centre), aut x = aut (e.map e.centre))
    {ω : singularCochain M ℂ (2 * (K.rank + D))}
    (hω : singularCoboundary ℂ M ℂ (2 * (K.rank + D)) ω = 0)
    (hω0 : IsVanishingOn ω {e.map e.centre}ᶜ) (hω1 : ∀ g, e.orientation g e.centre →
      Finsupp.linearCombination ℤ ω (singularChainPush (2 * (K.rank + D)) e.map g) = 1)
    {T : Set K.domain} (hT : IsOpen T) {Z : Set K.deformations.Total} (hZ : Z.Finite)
    {χ : singularCochain K.deformations.Total ℂ (2 * (K.rank + D))}
    (hχ : singularCochainMap ℂ ℂ (2 * (K.rank + D))
        (⟨fun y => y.1.1, by fun_prop⟩ : C(T, K.deformations.Total)) χ -
      singularCochainMap ℂ ℂ (2 * (K.rank + D)) (K.toSpace.comp ⟨Subtype.val, by fun_prop⟩) ω ∈
        relativeCoboundaries ℂ T ℂ {y | y.1.1 ∉ Z} (2 * (K.rank + D)))
    {y : K.domain} (hyT : y ∈ T) (hy : K.toSpace y = e.map e.centre) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ q, (K.deformations.chartAt (K.deformations.proj y.1)).total.map q = y.1 →
      ∀ O, IsOpen O → q ∈ O → ∃ g ∈ singularChainsIn _ O (2 * (K.rank + D)),
        (K.deformations.chartAt (K.deformations.proj y.1)).total.orientation g q ∧
          Finsupp.linearCombination ℤ χ (singularChainPush _
            (K.deformations.chartAt (K.deformations.proj y.1)).total.map g) = a := by
  have : T2Space K.deformations.Total := K.deformations.t2Space
  let c := (K.deformations.chartAt (K.deformations.proj y.1)).total
  obtain ⟨q₀, hq₀⟩ := K.deformations.exists_map_eq y.1
  obtain ⟨N, hN, hqN, f, hf, hinj⟩ := K.exists_injOn_toSpace hB h0 (y := y)
    (by rwa [hy]) hq₀
  -- the part of the chart over the tube and off the other points
  have hT' : IsOpen (Subtype.val '' T : Set K.deformations.Total) :=
    (K.isOpen_domain h0).isOpenMap_subtype_val T hT
  let N' : Set c.source := N ∩ c.map ⁻¹' ((Subtype.val '' T) ∩ (Z \ {y.1})ᶜ)
  have hN' : IsOpen N' := hN.inter ((hT'.inter
    (hZ.subset sdiff_subset).isClosed.isOpen_compl).preimage c.map.continuous)
  have hqN' : q₀ ∈ N' := ⟨hqN, ⟨y, hyT, hq₀.symm⟩, fun h => h.2 hq₀⟩
  have hfT (p : N') : f ⟨p.1, p.2.1⟩ ∈ T := by
    obtain ⟨y', hy', h⟩ := p.2.2.1
    have h1 : f ⟨p.1, p.2.1⟩ = y' := Subtype.ext ((hf _).trans h.symm)
    exact h1 ▸ hy'
  let j : C(N', T) := ⟨fun p => ⟨f ⟨p.1, p.2.1⟩, hfT p⟩, by fun_prop⟩
  let F : C(N', M) := (K.toSpace.comp ⟨Subtype.val, by fun_prop⟩).comp j
  have hF : Function.Injective F := fun p p' h =>
    Subtype.ext (congrArg (fun p : N => p.1) (hinj (a₁ := ⟨p.1, p.2.1⟩) (a₂ := ⟨p'.1, p'.2.1⟩) h))
  have hy₀ : f ⟨q₀, hqN⟩ = y := Subtype.ext ((hf _).trans hq₀)
  obtain ⟨a, ha, haω⟩ := c.exists_norm_eq_one hr e hN' hqN' hF
    ((congrArg K.toSpace hy₀).trans hy) he hω hω0 hω1
  refine ⟨a, ha, ?_⟩
  -- the value at one point of the chart over the deformation
  have key : ∀ O, IsOpen O → q₀ ∈ O → ∃ g ∈ singularChainsIn _ O (2 * (K.rank + D)),
      c.orientation g q₀ ∧
        Finsupp.linearCombination ℤ χ (singularChainPush _ c.map g) = a := by
    intro O hO hqO
    obtain ⟨Φ, hΦ, hΦ'⟩ := exists_isOrientedFundamentalChain_mem c.isOrientation_orientation
      (isCompact_singleton (x := q₀)) (hN'.inter hO) (singleton_subset_iff.2 ⟨hqN', hqO⟩)
    obtain ⟨g, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding
      (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(N', c.source))) IsEmbedding.subtypeVal
      (singularChainsIn_mono (inter_subset_left.trans Subtype.range_val.superset) _ hΦ)
    refine ⟨_, singularChainsIn_mono inter_subset_right _ hΦ, hΦ'.2 _ rfl, ?_⟩
    let S : Set N' := {p | c.map p.1 ∈ Z}
    have hj : MapsTo j Sᶜ {y | y.1.1 ∉ Z} := fun p hp h =>
      hp ((hf ⟨p.1, p.2.1⟩).subst (motive := (· ∈ Z)) h)
    have hg : singularChainBoundary N' _ g ∈ singularChainsIn N' (univ \ S) _ := by
      refine mem_singularChainsIn_of_singularChainPush_mem
        (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(N', c.source))) Subtype.val_injective ?_
      rw [← singularChainBoundary_singularChainPush]
      refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
      have h1 := (mem_singularChainsIn_iff _).1 hΦ'.1 σ hσ t
      have h2 := (mem_singularChainsIn_iff _).1
        (singularChainBoundary_mem_singularChainsIn hΦ) σ hσ t
      refine ⟨⟨_, h2.1⟩, ⟨mem_univ _, fun h => h1 ?_⟩, rfl⟩
      have h3 := not_not.1 fun h3 => h2.1.2.2 ⟨h, h3⟩
      exact congrArg Subtype.val (hF (a₁ := ⟨_, h2.1⟩) (a₂ := ⟨q₀, hqN'⟩) (congrArg K.toSpace
        (Subtype.ext ((hf _).trans (h3.trans (congrArg Subtype.val hy₀).symm)))))
    have h1 := Orbibundle.killsRelCycles_of_mem
      (singularCochainMap_mem_relativeCoboundaries hj hχ) g
        ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) hg
    rw [map_sub, linearCombination_sub_cochain, sub_eq_zero] at h1
    simp only [linearCombination_singularCochainMap_eq, ← singularChainPush_comp] at h1
    have h2 : c.map.comp ⟨Subtype.val, continuous_subtype_val⟩ =
        (⟨fun y => y.1.1, by fun_prop⟩ : C(T, K.deformations.Total)).comp j :=
      ContinuousMap.ext fun p => (hf ⟨p.1, p.2.1⟩).symm
    rw [← haω g (hΦ'.2 _ rfl), ← singularChainPush_comp, h2]
    exact h1
  rintro q hq O hO hqO
  obtain ⟨γ, rfl⟩ := (c.map_eq_iff q₀ q).1 (hq₀.trans hq.symm)
  obtain ⟨g, hg, hor, hga⟩ := key ((γ • ·) ⁻¹' O) (hO.preimage (continuous_const_smul γ)) hqO
  refine ⟨singularChainPush _ (translateMap c.G γ) g, singularChainPush_mem_singularChainsIn _ _
    (fun _ h => h) hg, c.mapsOrientation_translate γ g q₀ hor, ?_⟩
  rw [← singularChainPush_comp, show c.map.comp (translateMap c.G γ) = c.map from
    ContinuousMap.ext fun p => c.map_smul γ p]
  exact hga

omit [T2Space M] in
/-- A cocycle of the deformations near a compact set kills the relative cycles when it is the
pull-back of a cocycle of the objects that does. -/
theorem killsRelCycles_of_toSpace (h0 : K.obstructionRank = 0) {T C : Set K.domain} (hT : IsOpen T)
    (hC : IsCompact C) (hCT : C ⊆ T) {W : Set M} (hTW : ∀ y ∈ T, K.toSpace y ∈ W → y ∈ C) {n : ℕ}
    {φ : singularCochain K.deformations.Total ℂ n}
    (hφ : IsRelCocycleOn (X := K.deformations.Total) (Subtype.val '' C) univ φ)
    {ψ : singularCochain M ℂ n} (hψ : KillsRelCycles W univ ψ)
    (h : KillsRelCycles {y : ↥T | y.1 ∈ C} univ (singularCochainMap ℂ ℂ n
        (⟨fun y => y.1.1, by fun_prop⟩ : C(T, K.deformations.Total)) φ -
      singularCochainMap ℂ ℂ n (K.toSpace.comp ⟨Subtype.val, by fun_prop⟩) ψ)) :
    KillsRelCycles (X := K.deformations.Total) (Subtype.val '' C) univ φ := by
  have : T2Space K.action.Space := K.deformations.t2Space
  let ι : C(T, K.deformations.Total) := ⟨fun y => y.1.1, by fun_prop⟩
  have hv : IsEmbedding (Subtype.val : K.domain → K.deformations.Total) := IsEmbedding.subtypeVal
  have hι : IsEmbedding ι := hv.comp IsEmbedding.subtypeVal
  have hιT : range ι = Subtype.val '' T := Set.ext fun x =>
    ⟨fun ⟨y, hy⟩ => ⟨y.1, y.2, hy⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩
  refine killsRelCycles_of_isOpen (hC.image continuous_subtype_val).isClosed
    (hιT ▸ (K.isOpen_domain h0).isOpenMap_subtype_val T hT) (hιT ▸ image_mono hCT) hφ
      fun z hz hdz => ?_
  obtain ⟨z, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding hι hz
  let P : Set T := {y | y.1 ∉ C}
  have hz' : singularChainBoundary T _ z ∈ singularChainsIn T P _ := by
    refine mem_singularChainsIn_of_singularChainPush_mem hι.injective ?_
    rw [← singularChainBoundary_singularChainPush]
    refine singularChainsIn_mono ?_ _ hdz
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    exact ⟨y, fun h => hy ⟨_, h, rfl⟩, rfl⟩
  have h1 := h z ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
    (singularChainsIn_mono (show P ⊆ univ \ {y | y.1 ∈ C} from fun y hy => ⟨mem_univ _, hy⟩) _ hz')
  rw [linearCombination_sub_cochain, linearCombination_singularCochainMap_eq,
    linearCombination_singularCochainMap_eq, hψ _ ((mem_singularChainsIn_iff _).2 fun _ _ _ =>
      mem_univ _) (by
        rw [singularChainBoundary_singularChainPush]
        exact singularChainPush_mem_singularChainsIn _ _ (S := P) (T := univ \ W) (fun y hy =>
          ⟨mem_univ _, fun h => hy (hTW _ y.2 h)⟩) hz'), sub_zero] at h1
  exact h1

variable [CompactSpace M] [CompactSpace B] [ConnectedSpace B]

/-- **A tube** round the zero vectors: over a connected open set round the points of the chart it is
compact. -/
theorem exists_tube (hM : IsOrbifoldAtlas aut chartM) (h0 : K.obstructionRank = 0) :
    ∃ (T C : Set K.domain) (W : Set M), IsOpen T ∧ IsCompact C ∧ C ⊆ T ∧ IsOpen W ∧
      IsConnected W ∧ range i ⊆ W ∧ (∀ b, ⟨K.deformations.zero b, K.zero_mem b⟩ ∈ C) ∧
        ∀ y ∈ T, K.toSpace y ∈ W → y ∈ C := by
  have : LocallyPathConnectedSpace M :=
    locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.2 fun x W hW hx =>
      (Recon.isOpen_pathComponentIn hM hW x).mem_nhds (mem_pathComponentIn_self hx)
  have : T2Space K.action.Space := K.deformations.t2Space
  have : LocallyCompactSpace K.deformations.Total := K.deformations.locallyCompactSpace
  have : LocallyCompactSpace K.domain := (K.isOpen_domain h0).locallyCompactSpace
  have hz : Continuous fun b => (⟨K.deformations.zero b, K.zero_mem b⟩ : K.domain) :=
    (map_continuous K.deformations.zero).subtype_mk _
  obtain ⟨T, hT, hzT, -, hTc⟩ := exists_open_between_and_isCompact_closure (isCompact_range hz)
    isOpen_univ (subset_univ _)
  -- the objects at the boundary of the tube are not in the chart
  have hP : IsClosed (K.toSpace '' (closure T \ T)) :=
    ((hTc.diff hT).image K.toSpace.continuous).isClosed
  have hd : range i ⊆ (K.toSpace '' (closure T \ T))ᶜ := by
    rintro _ ⟨b, rfl⟩ ⟨y, hy, hyb⟩
    obtain ⟨b', hb'⟩ := K.mem_range_zero_of_toSpace fun t => by rw [hyb, K.smul_apply]
    exact hy.2 (hzT ⟨b', Subtype.ext hb'⟩)
  obtain ⟨V, hV, hiV, hVP⟩ := normal_exists_closure_subset (isCompact_range i.continuous).isClosed
    hP.isOpen_compl hd
  obtain ⟨b₀⟩ : Nonempty B := inferInstance
  refine ⟨T, closure T ∩ K.toSpace ⁻¹' closure V, connectedComponentIn V (i b₀), hT,
    hTc.inter_right (isClosed_closure.preimage K.toSpace.continuous), fun y hy => ?_,
      hV.connectedComponentIn, isConnected_connectedComponentIn_iff.2 (hiV ⟨b₀, rfl⟩),
        (isPreconnected_range i.continuous).subset_connectedComponentIn ⟨b₀, rfl⟩ hiV,
          fun b => ⟨subset_closure (hzT ⟨b, rfl⟩), subset_closure ?_⟩,
            fun y hy h => ⟨subset_closure hy, subset_closure (connectedComponentIn_subset _ _ h)⟩⟩
  · by_contra h
    exact hVP hy.2 ⟨y, ⟨hy.1, h⟩, rfl⟩
  · exact (K.toSpace_zero b).symm ▸ hiV ⟨b, rfl⟩

/-- **The integral over a chart without obstructions** of a class with support at the points of the
chart is a multiple of its integral over the orbifold. -/
theorem exists_norm_le (hB : IsOrbifoldAtlas weight chart)
    (hM : IsOrbifoldAtlas aut chartM) (h0 : K.obstructionRank = 0) (hr : K.rank + D = r)
    (hr0 : r ≠ 0) {τ : singularCochain K.deformations.Total ℂ (2 * K.rank)}
    (hτ : K.deformations.IsThomCocycle τ)
    (hinj : ∀ a : singularCocyclesB ℂ B ℂ (2 * D), KillsRelCycles (range K.deformations.zero) univ
      (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * K.rank) (2 * D) (2 * r) τ
        (singularCochainMap ℂ ℂ (2 * D) K.deformations.proj a.1)) →
          hB.integral (ComplexCohomology.of (2 * D) (Submodule.Quotient.mk a)) = 0) :
    ∃ l : ℂ, ‖l‖ ≤ K.degree ∧ ∀ (x : singularCocyclesB ℂ M ℂ (2 * r))
      (b : singularCocyclesB ℂ B ℂ (2 * D)), IsVanishingOn x.1 (range i)ᶜ →
      singularCochainMap ℂ ℂ (2 * r)
          (⟨Subtype.val, continuous_subtype_val⟩ : C(K.domain, K.deformations.Total))
          (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * K.rank) (2 * D) (2 * r) τ
            (singularCochainMap ℂ ℂ (2 * D) K.deformations.proj b.1)) -
        singularCochainMap ℂ ℂ (2 * r) K.toSpace x.1 ∈
        relativeCoboundaries ℂ K.domain ℂ
          (Subtype.val ⁻¹' (range K.deformations.zero)ᶜ) (2 * r) →
      hB.integral (ComplexCohomology.of _ (Submodule.Quotient.mk b)) =
        l * hM.integral (ComplexCohomology.of _ (Submodule.Quotient.mk x)) := by
  classical
  subst hr
  have : T2Space K.deformations.Total := K.deformations.t2Space
  obtain ⟨T, C, W, hT, hC, hCT, hW, hWc, hiW, hzC, hTW⟩ := K.exists_tube hM h0
  obtain ⟨b₀⟩ : Nonempty B := inferInstance
  -- an object with the least number of automorphisms, and a cocycle there
  obtain ⟨m, ⟨hmW, y₀, hy₀, hm⟩, haut, he⟩ := hM.exists_eventually_weight_eq
    (hW.inter (K.isOpenMap_toSpace T hT)) ⟨i b₀, hiW ⟨b₀, rfl⟩, _, hCT (hzC b₀), K.toSpace_zero b₀⟩
  have hcm : (chartM m).map (chartM m).centre = m := hM.apply_zero m
  obtain ⟨ω, hω, hω0, hω1⟩ := (chartM m).exists_centreCocycle
  -- the deformations of this object in the tube
  have hfin : (K.toSpace ⁻¹' {m}).Finite := hm ▸ K.finite_preimage y₀
  let Z : Finset K.deformations.Total :=
    (hfin.toFinset.filter (· ∈ T)).map (Function.Embedding.subtype (· ∈ K.domain))
  have hZ (x) : x ∈ Z ↔ ∃ y ∈ T, K.toSpace y = m ∧ y.1 = x := by
    refine Finset.mem_map.trans (exists_congr fun y => ?_)
    rw [Finset.mem_filter, hfin.mem_toFinset, and_comm (a := y ∈ K.toSpace ⁻¹' {m}), and_assoc]
    exact Iff.rfl
  let ι : C(T, K.deformations.Total) := ⟨fun y => y.1.1, by fun_prop⟩
  let g : C(T, M) := K.toSpace.comp ⟨Subtype.val, by fun_prop⟩
  have hv : IsEmbedding (Subtype.val : K.domain → K.deformations.Total) := IsEmbedding.subtypeVal
  have hι : IsEmbedding ι := hv.comp IsEmbedding.subtypeVal
  have hιT : range ι = Subtype.val '' T := Set.ext fun x =>
    ⟨fun ⟨y, hy⟩ => ⟨y.1, y.2, hy⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩
  have hιo : IsOpen (range ι) := hιT ▸ (K.isOpen_domain h0).isOpenMap_subtype_val T hT
  obtain ⟨u, hu⟩ := (relativeCohomology.bijective_map_excision ℂ ℂ ι hι (Z : Set _)ᶜ (by
    rw [hιo.interior_eq, Z.finite_toSet.isClosed.isOpen_compl.interior_eq]
    refine eq_univ_of_forall fun x => or_iff_not_imp_right.2 fun hx => ?_
    obtain ⟨y, hy, -, rfl⟩ := (hZ x).1 (not_not.1 hx)
    exact ⟨⟨y, hy⟩, rfl⟩) (2 * (K.rank + D)) (mapsTo_preimage ι _)).2
      (Submodule.Quotient.mk ⟨singularCochainMap ℂ ℂ _ g ω, map_mem_relativeCocycles (S := {m}ᶜ)
        (fun y hy h => hy ((hZ _).2 ⟨y.1, y.2, h, rfl⟩))
          ⟨mem_relativeCochains_iff_isVanishingOn.2 (hcm ▸ hω0), mem_singularCocycles_iff.2 hω⟩⟩)
  obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hχ := (relativeCohomology.mk_eq_mk_iff _ _).1 ((relativeCohomology.map_mk ..).symm.trans hu)
  -- the local degrees
  have ha (x) : ∃ a : ℂ, x ∈ Z → ‖a‖ = 1 ∧
      ∀ q, (K.deformations.chartAt (K.deformations.proj x)).total.map q = x →
        ∀ O, IsOpen O → q ∈ O → ∃ g ∈ singularChainsIn _ O (2 * (K.rank + D)),
          (K.deformations.chartAt (K.deformations.proj x)).total.orientation g q ∧
            Finsupp.linearCombination ℤ χ.1 (singularChainPush _
              (K.deformations.chartAt (K.deformations.proj x)).total.map g) = a := by
    by_cases hx : x ∈ Z
    · obtain ⟨y, hyT, hy, rfl⟩ := (hZ x).1 hx
      obtain ⟨a, ha⟩ := K.exists_value hB h0 hr0 he (hcm.symm ▸ haut) hω hω0 hω1 hT
        Z.finite_toSet hχ hyT (hy.trans hcm.symm)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose a ha using ha
  refine ⟨aut m * ∑ x ∈ Z, a x * (K.deformations.stabilizerCard x : ℂ)⁻¹, ?_, fun x b hx hb => ?_⟩
  · have h1 := K.finsum_div_stabilizerCard y₀
    rw [hm, finsum_mem_eq_finite_toFinset_sum _ hfin] at h1
    have h2 := congrArg (fun q : ℚ => (q : ℝ)) h1
    push_cast at h2
    rw [← h2, norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_map _ _ _).trans_le ((Finset.sum_le_sum fun y hy => le_of_eq ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => by positivity))
    rw [norm_mul, (ha _ (Finset.mem_map_of_mem _ hy)).1, one_mul, norm_inv, Complex.norm_natCast,
      div_eq_mul_inv]
    rfl
  · let ω' : singularCocyclesB ℂ M ℂ (2 * (K.rank + D)) := ⟨ω, mem_singularCocycles_iff.2 hω⟩
    let κ := aut m * hM.integral (ComplexCohomology.of _ (Submodule.Quotient.mk x))
    have hω' : hM.integral (ComplexCohomology.of _ (Submodule.Quotient.mk ω')) = (aut m : ℂ)⁻¹ :=
      hM.integral_centreCocycle m ω' (hcm ▸ hω0) hω1
    have ham : (aut m : ℂ) ≠ 0 := by
      rw [← hM.natCard_group m]
      exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
    have h1 : KillsRelCycles W univ (κ • ω' - x).1 := by
      refine hM.killsRelCycles_of_integral_eq_zero hr0 hW hWc (K := insert m (range i))
        ((isCompact_range i.continuous).insert m).isClosed (insert_subset hmW hiW)
          (((hω0.mono (compl_subset_compl.2 (singleton_subset_iff.2 (Or.inl hcm)))).smul κ).sub
            (hx.mono (compl_subset_compl.2 (subset_insert m _)))) ?_
      let I : singularCocyclesB ℂ M ℂ (2 * (K.rank + D)) →ₗ[ℂ] ℂ := hM.integral ∘ₗ
        ComplexCohomology.of _ ∘ₗ Submodule.mkQ _
      change I (κ • ω' - x) = 0
      rw [map_sub, map_smul, sub_eq_zero, show I ω' = (aut m : ℂ)⁻¹ from hω', smul_eq_mul,
        ← div_eq_mul_inv, div_eq_iff ham]
      exact mul_comm _ _
    have hχ' : IsRelCocycleOn (Z : Set K.deformations.Total) univ (κ • χ.1) := by
      refine ⟨?_, isVanishingOn_univ_iff.2 ?_⟩
      · rw [← compl_eq_univ_sdiff]
        exact (mem_relativeCochains_iff_isVanishingOn.1 χ.2.1).smul κ
      · rw [map_smul, LinearMap.mem_ker.1 χ.2.2, smul_zero]
    have hcup := hτ.isRelCocycleOn_cup (N := 2 * (K.rank + D)) (by omega)
      (mem_singularCocycles_iff.1 b.2)
    have h2 : KillsRelCycles (X := K.deformations.Total) (Subtype.val '' C) univ (κ • χ.1 -
        cochainCupAux (LinearMap.mul ℂ ℂ) (2 * K.rank) (2 * D) (2 * (K.rank + D)) τ
          (singularCochainMap ℂ ℂ (2 * D) K.deformations.proj b.1)) := by
      refine K.killsRelCycles_of_toSpace h0 hT hC hCT hTW (ψ := κ • ω - x.1)
        ⟨(hχ'.1.mono (sdiff_subset_sdiff_right fun x hx => ?_)).sub (hcup.1.mono
          (sdiff_subset_sdiff_right (range_subset_iff.2 fun b => ⟨_, hzC b, rfl⟩))), ?_⟩ ?_ ?_
      · obtain ⟨y, hyT, hy, rfl⟩ := (hZ x).1 hx
        exact ⟨y, hTW y hyT (hy.symm ▸ hmW), rfl⟩
      · rw [map_sub]
        exact hχ'.2.sub hcup.2
      · exact h1
      · intro z hz hdz
        have hZC : ι ⁻¹' Z ⊆ {y | y.1 ∈ C} := fun y hy => by
          obtain ⟨y', -, hm', h⟩ := (hZ _).1 hy
          obtain rfl : y' = y.1 := Subtype.ext h
          exact hTW _ y.2 (hm'.symm ▸ hmW)
        have h0C : ι ⁻¹' range K.deformations.zero ⊆ {y | y.1 ∈ C} := fun y ⟨b, hb⟩ =>
          show y.1 ∈ C from (Subtype.ext hb : (⟨_, K.zero_mem b⟩ : K.domain) = y.1) ▸ hzC b
        have h3 := Orbibundle.killsRelCycles_of_mem (S := ι ⁻¹' Z) hχ z hz
          (singularChainsIn_mono (sdiff_subset_sdiff_right hZC) _ hdz)
        have h4 := Orbibundle.killsRelCycles_of_mem (S := ι ⁻¹' range K.deformations.zero)
          (singularCochainMap_mem_relativeCoboundaries (f := ⟨Subtype.val, continuous_subtype_val⟩)
            (S := (ι ⁻¹' range K.deformations.zero)ᶜ) (fun y hy => hy) hb) z hz
              (singularChainsIn_mono (sdiff_subset_sdiff_right h0C) _ hdz)
        simp only [linearCombination_singularCochainMap_eq, ← singularChainPush_comp, map_sub,
          linearCombination_sub_cochain, linearCombination_smul_cochain, sub_eq_zero] at h3 h4 ⊢
        exact congrArg₂ (· - ·) (congrArg (κ • ·)
          ((linearCombination_singularCochainMap_eq (R := ℂ) _ ι χ.1 z).symm.trans h3)) h4
    rw [Orbibundle.integral_eq_sum_of_values hB hr0 hτ (Z := Z) (χ := κ • χ.1) ?_
      (a := fun x => κ * a x) (fun y hy q hq O hO hqO => ?_) 
        (hC.image continuous_subtype_val) b h2 hinj, Finset.mul_sum, Finset.sum_mul]
    · exact Finset.sum_congr rfl fun y _ => by ring
    · exact hχ'
    · obtain ⟨g, hg, hor, hga⟩ := (ha y hy).2 q hq O hO hqO
      exact ⟨g, hg, hor, (linearCombination_smul_cochain ..).trans (congrArg (κ * ·) hga)⟩

/-- **The virtual class of a chart without obstructions**: at a class of top degree with support at
the points of the chart it is a multiple of the integral over the orbifold of all objects. -/
theorem HasClass.exists_norm_le_one [ContinuousConstSMul (Unit → ℂˣ) M]
    {K : ObstructionChart aut chart i} {hB : IsOrbifoldAtlas weight chart}
    {c : ComplexCohomology (HomotopyQuotient Unit M) →ₗ[ℂ] ℂ[T;T⁻¹]} (hc : K.HasClass hB c)
    (hM : IsOrbifoldAtlas aut chartM) (h0 : K.obstructionRank = 0) (hr : K.rank + D = r)
    (hr0 : K.rank ≠ 0) :
    ∃ l : ℂ, ‖l‖ ≤ 1 ∧ ∀ x : singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ (2 * r),
      x.1 ∈ relativeCochains ℂ _ ℂ (toHomotopyQuotient '' {p | p.1 ∉ range i}) (2 * r) →
        c (ComplexCohomology.of _ (Submodule.Quotient.mk x)) = LaurentPolynomial.C
          (l * hM.integral (ComplexCohomology.pullback (atBasic M)
            (ComplexCohomology.of _ (Submodule.Quotient.mk x)))) := by
  obtain ⟨τ, -, hτ, hτ', hinj⟩ := K.action.exists_isThomCocycle hr0
  obtain ⟨l, hl, h⟩ := K.exists_norm_le hB hM h0 hr (by omega) hτ fun a ha => by
    rw [singularCohomologyB.mk_eq_zero_iff.2 (hinj hr a ha), map_zero, map_zero]
  refine ⟨(K.degree : ℂ)⁻¹ * l, ?_, fun x hx => ?_⟩
  · rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
      (inv_mul_cancel₀ (Nat.cast_ne_zero.2 K.degree_pos.ne')).le
  · obtain ⟨b, hb, hb'⟩ := hc.exists_cocycle h0 hr hτ' hx
    rw [hb, h (singularCocycleMap ℂ ℂ (2 * r) (atBasic M) x) b ?_ hb', mul_assoc]
    · congr 3
      exact congrArg hM.integral (singularCohomologyRingMap_of ℂ (atBasic M) (2 * r)
        (Submodule.Quotient.mk x)).symm
    · refine mem_relativeCochains_iff_isVanishingOn.1
        (singularCochainMap_mem_relativeCochains_of_mapsTo ℂ ℂ _ _ (fun m hm => ?_) hx)
      exact ⟨_, hm, rfl⟩

end ObstructionChart

end GromovWitten
