/-
Pull back of vanishing cycles along submersions.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CoverSheets
import Canon.Lemmas.FurtherTheory.LagrangianFloer.GermQuasiIso
import Mathlib.Geometry.Manifold.Submersion

/-!
# Pull back of vanishing cycles along submersions

Near a point at which a map is the projection of a product its fibres can be contracted
(`exists_fibre_contraction`).  So pull back of vanishing cycles along a submersion is a
quasi-isomorphism on germs (`quasiIso_stalk_pullback_of_product`).
-/

open CategoryTheory TopologicalSpace TopCat.Sheaf.Microlocal Manifold
open scoped ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

section Topology

variable {U U' : Type} {K : Type*} [TopologicalSpace U] [TopologicalSpace U'] [NormedAddCommGroup K]
  [NormedSpace ℝ K] {G : U' → U}

/-- Near a point at which `G` is a projection of a product, the fibres of `G` can be contracted. -/
theorem exists_fibre_contraction (Φ : OpenPartialHomeomorph U' (U × K))
    (hΦ : ∀ v ∈ Φ.source, (Φ v).1 = G v) {a : U'} (ha : a ∈ Φ.source) (W : Opens U) (hW : G a ∈ W)
    (W' : Opens U') (hW' : a ∈ W') :
    ∃ V ≤ W, ∃ V' ≤ W', G a ∈ V ∧ a ∈ V' ∧ ∃ hV : Set.MapsTo G V' V, ∃ (r : C(V, V'))
      (H : C(unitInterval × V', V')), (∀ u, G (r u) = u.1) ∧ (∀ v, H (0, v) = v) ∧
        (∀ v, H (1, v) = r ⟨G v, hV v.2⟩) ∧ ∀ t v, G (H (t, v)) = G v := by
  have hm : Φ a ∈ Φ '' (Φ.source ∩ W') := ⟨a, ⟨ha, hW'⟩, rfl⟩
  obtain ⟨V₁, N, hV₁, hN, h₁, h₂, hsub⟩ :=
    isOpen_prod_iff.1 (Φ.isOpen_image_source_inter W'.2) _ _ hm
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hN _ h₂
  let B := Metric.ball (Φ a).2 ε
  let V : Opens U := ⟨V₁ ∩ W, hV₁.inter W.2⟩
  let V' : Opens U' := ⟨Φ.source ∩ Φ ⁻¹' ((V : Set U) ×ˢ B),
    Φ.isOpen_inter_preimage (V.2.prod Metric.isOpen_ball)⟩
  have key : ∀ z : U × K, z.1 ∈ V → z.2 ∈ B → z ∈ Φ.target ∧ Φ.symm z ∈ W' := fun z h₁ h₂ => by
    obtain ⟨v, hv, hz⟩ := hsub ⟨h₁.1, hb h₂⟩
    rw [← hz, Φ.left_inv hv.1]
    exact ⟨Φ.map_source hv.1, hv.2⟩
  have hV : Set.MapsTo G V' V := fun v hv => hΦ v hv.1 ▸ hv.2.1
  let π : C(V', V × B) := ⟨fun v => (⟨(Φ v).1, v.2.2.1⟩, ⟨(Φ v).2, v.2.2.2⟩), by
    have h : Continuous fun v : V' => Φ v :=
      Φ.continuousOn.comp_continuous continuous_subtype_val fun v => v.2.1
    exact (h.fst.subtype_mk _).prodMk (h.snd.subtype_mk _)⟩
  let σ : C(V × B, V') := ⟨fun z => ⟨Φ.symm (z.1, z.2), Φ.map_target (key _ z.1.2 z.2.2).1, by
      rw [Set.mem_preimage, Φ.right_inv (key _ z.1.2 z.2.2).1]
      exact ⟨z.1.2, z.2.2⟩⟩, (Φ.continuousOn_symm.comp_continuous (by fun_prop)
        fun z => (key _ z.1.2 z.2.2).1).subtype_mk _⟩
  have hσ : ∀ z, G (σ z) = z.1 := fun z => by
    rw [← hΦ _ (σ z).2.1]
    exact congrArg Prod.fst (Φ.right_inv (key _ z.1.2 z.2.2).1)
  have hπ : ∀ v, σ (π v) = v := fun v => Subtype.ext (Φ.left_inv v.2.1)
  let c : B := ⟨(Φ a).2, Metric.mem_ball_self hε⟩
  let L : C(unitInterval × B, B) := ⟨fun z => ⟨AffineMap.lineMap (z.2 : K) (c : K) (z.1 : ℝ),
    (convex_ball _ _).lineMap_mem z.2.2 c.2 z.1.2⟩, by
      refine Continuous.subtype_mk ?_ _
      simp only [AffineMap.lineMap_apply]
      fun_prop⟩
  refine ⟨V, fun _ h => h.2, V', fun v hv => Φ.left_inv hv.1 ▸ (key _ hv.2.1 hv.2.2).2,
    ⟨hΦ a ha ▸ h₁, hW⟩, ⟨ha, ⟨h₁, hΦ a ha ▸ hW⟩, Metric.mem_ball_self hε⟩, hV,
    σ.comp ((ContinuousMap.id V).prodMk (.const _ c)),
    σ.comp ⟨fun z => ((π z.2).1, L (z.1, (π z.2).2)), by fun_prop⟩, fun u => hσ _, fun v => ?_,
    fun v => ?_, fun t v => ?_⟩
  · exact (congrArg σ (show ((π v).1, L (0, (π v).2)) = π v from
      Prod.ext rfl (Subtype.ext (AffineMap.lineMap_apply_zero _ _)))).trans (hπ v)
  · exact congrArg σ (Prod.ext (Subtype.ext (hΦ v v.2.1))
      (Subtype.ext (AffineMap.lineMap_apply_one _ _)))
  · exact (hσ _).trans (hΦ v v.2.1)

/-- A map which is a linear projection in charts is locally the projection of a product. -/
theorem exists_product_chart {E E' F : Type*} [TopologicalSpace E] [TopologicalSpace E']
    [TopologicalSpace F] {a : U'} (φ' : OpenPartialHomeomorph U' E') (φ : OpenPartialHomeomorph U E)
    (e : E' ≃ₜ E × F) (ha : a ∈ φ'.source) (hs : ∀ v ∈ φ'.source, G v ∈ φ.source)
    (hG : ∀ v ∈ φ'.source, φ (G v) = (e (φ' v)).1) :
    ∃ Φ : OpenPartialHomeomorph U' (U × F), a ∈ Φ.source ∧ ∀ v ∈ Φ.source, (Φ v).1 = G v := by
  refine ⟨φ'.trans (e.toOpenPartialHomeomorph.trans (φ.symm.prod (.refl F))), ?_, fun v hv => ?_⟩
  · refine ⟨ha, trivial, ?_, trivial⟩
    show (e (φ' a)).1 ∈ φ.target
    exact hG a ha ▸ φ.map_source (hs a ha)
  · show φ.symm (e (φ' v)).1 = G v
    rw [← hG v hv.1, φ.left_inv (hs v hv.1)]

/-- A submersion is locally the projection of a product. -/
theorem exists_product_chart_of_isSubmersionAt {E E' F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [ChartedSpace E U] [ChartedSpace E' U'] {a : U'}
    (h : IsSubmersionAtOfComplement F 𝓘(ℂ, E') 𝓘(ℂ, E) ω G a) :
    ∃ Φ : OpenPartialHomeomorph U' (U × F), a ∈ Φ.source ∧ ∀ v ∈ Φ.source, (Φ v).1 = G v := by
  refine exists_product_chart h.domChart h.codChart h.equiv.toHomeomorph h.mem_domChart_source
    h.mapsto_domChart_source_codChart_source fun v hv => ?_
  have := h.writtenInCharts ((h.domChart.extend 𝓘(ℂ, E')).map_source (x := v) (by simpa using hv))
  refine Eq.trans ?_ this
  show h.codChart (G v) = h.codChart (G (h.domChart.symm (h.domChart v)))
  rw [h.domChart.left_inv hv]

end Topology

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology.SkeinFloer (stalkComplexMap spaceOver)

/-- The part of a covering over a Hausdorff open set is Hausdorff. -/
theorem t2Space_spaceOver {U : TopCat.{0}} {q : Over U} (hq : IsCoveringMap q.hom) (W : Opens U)
    (hW : T2Space W) : T2Space (spaceOver q W) := by
  refine ⟨fun a b h => ?_⟩
  by_cases hab : q.hom a.1 = q.hom b.1
  · obtain ⟨s, t, hs, ht, ha, hb, hst⟩ := hq.isSeparatedMap a.1 b.1 hab fun h' => h (Subtype.ext h')
    exact ⟨Subtype.val ⁻¹' s, Subtype.val ⁻¹' t, hs.preimage continuous_subtype_val,
      ht.preimage continuous_subtype_val, ha, hb, hst.preimage _⟩
  · have hc : Continuous fun e : spaceOver q W => (⟨q.hom e.1, e.2⟩ : W) := by fun_prop
    obtain ⟨s, t, hs, ht, ha, hb, hst⟩ := t2_separation (x := (⟨q.hom a.1, a.2⟩ : W))
      (y := ⟨q.hom b.1, b.2⟩) fun h' => hab (congrArg Subtype.val h')
    exact ⟨_, _, hs.preimage hc, ht.preimage hc, ha, hb, hst.preimage _⟩

variable {k : Type} [Field k] {U P U' P' : TopCat.{0}} {f : U → ℂ} {f' : U' → ℂ} {i : P ⟶ U}
  {i' : P' ⟶ U'} {j : P' ⟶ P} {G : U' ⟶ U} (h : j ≫ i = i' ≫ G) (hf : ∀ u, f' u = f (G u))
  {q : Over U} {τ : q ⟶ q} {q' : Over U'} {τ' : q' ⟶ q'}
  (m : (Over.map G).obj q' ⟶ q) (hm : (Over.map G).map τ' ≫ m = m ≫ τ)

/-- **Pull back of vanishing cycles is a quasi-isomorphism on germs where the map of the bases is
the projection of a product.** -/
theorem quasiIso_stalk_pullback_of_product (hq : IsCoveringMap q.hom) (hq' : IsCoveringMap q'.hom)
    (hs : Function.Surjective q'.hom) (hτ : ExchangesSheets τ) (hτ' : ExchangesSheets τ') (x : P')
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] (Φ : OpenPartialHomeomorph U' (U × K))
    (hΦ : ∀ v ∈ Φ.source, (Φ v).1 = G v) (hx : i' x ∈ Φ.source) (V₀ : Opens U)
    (hV₀ : i (j x) ∈ V₀) (ht : T2Space V₀) :
    QuasiIso (stalkComplexMap k j (oddVanishingCyclesPullback k h hf m hm) x) := by
  refine quasiIso_stalk_pullback h hf m hm x fun W hW W' hW' => ?_
  have hG : i (j x) = G (i' x) := ConcreteCategory.congr_hom h x
  have hw : ∀ y : q'.left, q.hom (m.left y) = G (q'.hom y) :=
    fun y => ConcreteCategory.congr_hom (Over.w m) y
  obtain ⟨y, hy⟩ := hs (i' x)
  obtain ⟨e', he', hq₁'⟩ := hq'.isLocalHomeomorph y
  obtain ⟨e, he, hq₁⟩ := hq.isLocalHomeomorph (m.left y)
  let A : Opens U := ⟨e.target, e.open_target⟩
  let N : Opens U' := ⟨e'.target ∩ e'.symm ⁻¹' (m.left ⁻¹' e.source),
    e'.isOpen_inter_preimage_symm (e.open_source.preimage m.left.hom.continuous)⟩
  let S : Opens U' := ⟨Φ.source, Φ.open_source⟩
  have hy' : e' y = i' x := (congrFun hq₁' y).symm.trans hy
  have hyA : i (j x) ∈ A := by
    have h₁ : e (m.left y) = i (j x) := (congrFun hq₁ _).symm.trans ((hw y).trans
      ((congrArg G hy).trans hG.symm))
    exact h₁ ▸ e.map_source he
  have hyN : i' x ∈ N := by
    refine ⟨hy' ▸ e'.map_source he', ?_⟩
    show m.left (e'.symm (i' x)) ∈ e.source
    rw [← hy', e'.left_inv he']
    exact he
  obtain ⟨V, hV, V', hV', hxV, hxV', hVV', r, H, hr, h₀, h₁, hH⟩ := exists_fibre_contraction Φ hΦ hx
    (W ⊓ A ⊓ V₀) (hG ▸ ⟨⟨hW, hyA⟩, hV₀⟩) (W' ⊓ N ⊓ S) ⟨⟨hW', hyN⟩, hx⟩
  refine ⟨V, hV.trans (inf_le_left.trans inf_le_left), V',
    hV'.trans (inf_le_left.trans inf_le_left), hG ▸ hxV, hxV', hVV', ?_⟩
  have hT : T2Space V := T2Space.of_injective_continuous (f := fun v : V => (⟨v, (hV v.2).2⟩ : V₀))
    (fun a b h => Subtype.ext (congrArg (fun v : V₀ => v.1) h)) (by fun_prop)
  have hT' : T2Space V' := by
    have hc : Continuous fun v : V' => Φ v :=
      Φ.continuousOn.comp_continuous continuous_subtype_val fun v => (hV' v.2).2
    refine T2Space.of_injective_continuous (f := fun v : V' => ((⟨G v, hVV' v.2⟩ : V), (Φ v).2))
      (fun a b h => Subtype.ext (Φ.injOn (hV' a.2).2 (hV' b.2).2 (Prod.ext ?_ ?_)))
      (((G.hom.continuous.comp continuous_subtype_val).subtype_mk _).prodMk hc.snd)
    · exact (hΦ _ (hV' a.2).2).trans
        ((congrArg (fun z : V × K => z.1.1) h).trans (hΦ _ (hV' b.2).2).symm)
    · exact congrArg (fun z : V × K => z.2) h
  let s : C(V, q.left) := ⟨fun u => e.symm u, e.continuousOn_symm.comp_continuous
    continuous_subtype_val fun u => (hV u.2).1.2⟩
  let s' : C(V', q'.left) := ⟨fun u => e'.symm u, e'.continuousOn_symm.comp_continuous
    continuous_subtype_val fun u => (hV' u.2).1.2.1⟩
  refine quasiIso_logConePullback_of_contraction hVV' m hm hf hτ hτ' s (fun u => ?_) s'
    (fun u => ?_) (fun v => ?_) (t2Space_spaceOver hq V hT) (t2Space_spaceOver hq' V' hT') r hr H
    h₀ h₁ hH
  · exact (congrFun hq₁ _).trans (e.right_inv (hV u.2).1.2)
  · exact (congrFun hq₁' _).trans (e'.right_inv (hV' u.2).1.2.1)
  · refine e.injOn (hV' v.2).1.2.2 (e.map_target (hV (hVV' v.2)).1.2) ?_
    refine Eq.trans ?_ (e.right_inv (hV (hVV' v.2)).1.2).symm
    refine (congrFun hq₁ _).symm.trans ((hw _).trans (congrArg G ?_))
    exact (congrFun hq₁' _).trans (e'.right_inv (hV' v.2).1.2.1)

/-- A map out of an inverse image is a quasi-isomorphism if it is one on all germs. -/
theorem quasiIso_of_stalkComplexMap {P P' : TopCat.{0}} (j : P' ⟶ P)
    {C : CochainComplex (P.Sheaf (ModuleCat.{0} k)) ℤ}
    {C' : CochainComplex (P'.Sheaf (ModuleCat.{0} k)) ℤ} (Ψ : inverseImage k j C ⟶ C')
    (h : ∀ x, QuasiIso (stalkComplexMap k j Ψ x)) : QuasiIso Ψ := by
  let T (x : P') := (NatTrans.mapHomologicalComplex
    (FarTopology.SkeinFloer.pullbackStalkTrans k j x) (ComplexShape.up ℤ)).app C
  have hT : ∀ x, IsIso (T x) := fun x =>
    have : ∀ n, IsIso ((T x).f n) := fun n => isIso_pullbackStalkHom j (C.X n) x
    HomologicalComplex.Hom.isIso_of_components _
  refine ⟨fun n => (quasiIsoAt_iff_stalk Ψ n).2 fun x => ?_⟩
  have := hT x
  exact (quasiIsoAt_iff_comp_left (T x) _ n).1 ((h x).quasiIsoAt n)

end FurtherTheory.LagrangianFloer

end
