/-
Intersection numbers of classes carried by a map of coverings.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.Transfer
import Canon.Lemmas.MixedLemmas.Duality.Number
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverManifold
import Canon.Lemmas.MixedLemmas.HalfSolvable.CycleDual
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorCover
import Canon.Lemmas.MixedLemmas.HalfSolvable.SolutionCycles
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Lemmas.TopManifold.SphereProductHomology
import Canon.Topology.Covering.Deck

/-!
# Intersection numbers under maps of coverings

Let `f : V → V'` be a map of compact 4-manifolds that embeds the interior as an open subset, for
instance the identity, let `p : E → V` be a regular covering and `p' : E' → V'` a covering, and let
`J` and `K` be maps from `E` to `E'` over `f`.  Up to a common sign, the intersection number of
`J(x)` and `K(y)` is the sum of those of `x` and `τ(y)` over the covering transformations `τ` with
`J ∘ τ = K`.

## Main results

* `MixedLemmas.HalfSolvable.exists_isIntersectionNumber_lift`: the formula.
* `MixedLemmas.HalfSolvable.isIntersectionNumber_zero_of_disjoint`: classes of disjoint pieces.
-/

open AlgebraicTopology CassonGordon CategoryTheory Set SingularHomology TopManifold Topology
open Finsupp (linearCombination)

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {V V' E E' : Type} [TopologicalSpace V] [TopologicalSpace V'] [TopologicalSpace E]
  [TopologicalSpace E']

/-- A lift to coverings of a map that embeds the interior as an open subset restricts to a local
homeomorphism of the interiors. -/
theorem exists_isLocalHomeomorph_manifoldInterior {n : ℕ} [NeZero n]
    (hE : IsTopologicalManifold n E) (hV : IsTopologicalManifold n V)
    (hE' : IsTopologicalManifold n E') {p : C(E, V)} (hp : IsLocalHomeomorph p) {p' : C(E', V')}
    (hp' : IsLocalHomeomorph p') {f : C(V, V')}
    (hf : IsOpenEmbedding ((manifoldInterior n V).domRestrict f)) {F : C(E, E')}
    (hF : p'.comp F = f.comp p) :
    ∃ φ : C(↥(manifoldInterior n E), ↥(manifoldInterior n E')),
      IsLocalHomeomorph φ ∧ ∀ e, (φ e : E') = F e := by
  have hq : IsLocalHomeomorph fun e : ↥(manifoldInterior n E) =>
      (⟨p e, (manifoldInterior_eq_preimage hp).le e.2⟩ : ↥(manifoldInterior n V)) :=
    .of_comp (g := Subtype.val)
      (hp.comp hE.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      hV.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.isLocalHomeomorph (by fun_prop)
  have hj : IsLocalHomeomorph fun e : ↥(manifoldInterior n E) => F e := by
    refine .of_comp (g := p') ?_ hp' (by fun_prop)
    convert hf.isLocalHomeomorph.comp hq using 1
    exact funext fun e => DFunLike.congr_fun hF e.1
  have hφ : ∀ e : ↥(manifoldInterior n E), F e ∈ manifoldInterior n E' := fun e _ he => by
    have h := (mem_boundary_iff_of_isLocalHomeomorph hj e).1 he
    rwa [boundary_eq_empty_of_forall_exists_chart hE.exists_chart_manifoldInterior] at h
  exact ⟨⟨fun e => ⟨F e, hφ e⟩, by fun_prop⟩, .of_comp (g := Subtype.val) hj
    hE'.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.isLocalHomeomorph (by fun_prop),
    fun _ => rfl⟩

/-- Two lifts that agree at a point are equal. -/
theorem eq_of_lifts [PreconnectedSpace E] {p : C(E, V)} {p' : C(E', V')} (hp' : IsCoveringMap p')
    {f : C(V, V')} {J K : C(E, E')} (hJ : p'.comp J = f.comp p) (hK : p'.comp K = f.comp p) {e : E}
    (h : J e = K e) : J = K :=
  DFunLike.coe_injective (hp'.eq_of_comp_eq J.continuous K.continuous
    (congrArg DFunLike.coe (hJ.trans hK.symm)) e h)

/-- A lift composed with a covering transformation is a lift. -/
theorem comp_deck {p : C(E, V)} {p' : C(E', V')} {f : C(V, V')} {J : C(E, E')}
    (hJ : p'.comp J = f.comp p) (τ : deckTransformations p) :
    p'.comp (J.comp (τ.1 : C(E, E))) = f.comp p :=
  ContinuousMap.ext fun e => (DFunLike.congr_fun hJ (τ.1 e)).trans (congrArg f (congrFun τ.2 e))

/-- **The image of a lift.**  A lift of a map that is injective on a subset, restricted to the part
over this subset, is the quotient by a group of covering transformations onto its image. -/
theorem exists_isAddQuotientCoveringMap_lift [PreconnectedSpace E] {p : C(E, V)}
    (hp : IsNormalCovering p) {p' : C(E', V')} (hp' : IsCoveringMap p') {f : C(V, V')} {S : Set V}
    (hf : InjOn f S) {J : C(E, E')} (hJ : p'.comp J = f.comp p) {N : Set E} (hN : N = p ⁻¹' S)
    {N' : Set E'} {φ : C(N, N')} (hφ : IsLocalHomeomorph φ) (hφJ : ∀ e, (φ e : E') = J e) :
    ∃ (H : Subgroup (deckTransformations p)) (_ : AddAction (Additive H) N),
      (∀ τ : deckTransformations p, τ ∈ H ↔ J.comp (τ.1 : C(E, E)) = J) ∧
      IsAddQuotientCoveringMap (rangeFactorization φ) (Additive H) ∧
      ∀ (τ : H) (e : N), ((Additive.ofMul τ +ᵥ e : N) : E) = τ.1.1 e := by
  subst hN
  let H : Subgroup (deckTransformations p) :=
    { carrier := {τ | J.comp (τ.1 : C(E, E)) = J}
      one_mem' := ContinuousMap.ext fun _ => rfl
      mul_mem' := fun {σ τ} hσ hτ => ContinuousMap.ext fun e =>
        (DFunLike.congr_fun hσ (τ.1 e)).trans (DFunLike.congr_fun hτ e)
      inv_mem' := fun {τ} hτ => ContinuousMap.ext fun e =>
        (DFunLike.congr_fun hτ (τ.1⁻¹ e)).symm.trans (congrArg J (τ.1.apply_symm_apply e)) }
  let act : AddAction (Additive H) (p ⁻¹' S) :=
    { vadd := fun τ e => ⟨τ.toMul.1.1 e, by
        have h : p (τ.toMul.1.1 e) = p e := congrFun τ.toMul.1.2 e.1
        exact (congrArg (· ∈ S) h).mpr e.2⟩
      zero_vadd := fun _ => rfl
      add_vadd := fun _ _ _ => rfl }
  have hopen : IsOpenMap (rangeFactorization φ) := fun U hU =>
    ⟨φ '' U, hφ.isOpenMap U hU, by
      ext ⟨y, hy⟩
      simp [rangeFactorization]⟩
  refine ⟨H, act, fun _ => Iff.rfl,
    { toIsQuotientMap := hopen.isQuotientMap (by fun_prop) rangeFactorization_surjective
      continuous_const_vadd := fun τ =>
        (τ.toMul.1.1.continuous.comp continuous_subtype_val).subtype_mk _
      apply_eq_iff_mem_orbit := fun {a b} => ⟨fun h => ?_, ?_⟩
      disjoint := fun e => ?_ }, fun _ _ => rfl⟩
  · have h1 : J a = J b := (hφJ a).symm.trans
      ((congrArg (fun y : range φ => ((y : N') : E')) h).trans (hφJ b))
    have h2 : p b = p a := hf b.2 a.2 ((DFunLike.congr_fun hJ b.1).symm.trans
      ((congrArg p' h1.symm).trans (DFunLike.congr_fun hJ a.1)))
    obtain ⟨τ, hτ, hτb⟩ := hp.exists_deck b.1 a.1 h2
    exact ⟨Additive.ofMul ⟨⟨τ, hτ⟩, eq_of_lifts hp' (comp_deck hJ ⟨τ, hτ⟩) hJ (e := b.1)
      ((congrArg J hτb).trans h1)⟩, Subtype.ext hτb⟩
  · rintro ⟨τ, rfl⟩
    exact Subtype.ext (Subtype.ext ((hφJ _).trans ((DFunLike.congr_fun τ.toMul.2 b.1).trans
      (hφJ _).symm)))
  · obtain ⟨Φ, he, hΦ⟩ := hp.isCoveringMap.isLocalHomeomorph e.1
    refine ⟨Subtype.val ⁻¹' Φ.source, continuous_subtype_val.continuousAt
      (Φ.open_source.mem_nhds he), fun τ => ?_⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, hu'⟩
    have h1 : p (τ.toMul.1.1 u.1) = p u.1 := congrFun τ.toMul.1.2 u.1
    have h2 : τ.toMul.1.1 u.1 = u.1 := Φ.injOn hu' hu (by rw [← hΦ]; exact h1)
    exact Subtype.ext (Subtype.ext (Homeomorph.ext (congrFun (hp.isCoveringMap.eq_of_comp_eq
      τ.toMul.1.1.continuous continuous_id τ.toMul.1.2 u.1 h2))))

/-- **The value of a transfer on the image of a chain** is the sum of the values of the cochain on
the translates. -/
theorem linearCombination_transfer_push {X : Type} [TopologicalSpace X] [T2Space X] {G : Type*}
    [AddGroup G] [AddAction G E] {U : Set X} {q : E → ↥U} (hq : IsAddQuotientCoveringMap q G)
    {n : ℕ} {A : Set E} (hA : IsCompact A) {α : singularCochain E ℚ n} (hαA : IsVanishingOn α Aᶜ)
    {Φ : singularCochain X ℚ n}
    (hΦ : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ U) → Φ σ = liftSum hq A α σ)
    (c : singularChain E n) :
    linearCombination ℤ Φ (singularChainPush n (coverProj hq) c) =
      ∑ᶠ g : G, linearCombination ℤ α (singularChainPush n (translate hq g) c) := by
  let L : Set E := ⋃ σ ∈ c.support, range (SingularSimplex.toMap σ)
  have hL : IsCompact L := c.support.isCompact_biUnion fun σ _ =>
    isCompact_range (SingularSimplex.toMap σ).continuous
  have hcL : c ∈ singularChainsIn E L n :=
    (mem_singularChainsIn_iff c).2 fun σ hσ t => mem_iUnion₂.2 ⟨σ, hσ, mem_range_self t⟩
  obtain ⟨S, hS, hS'⟩ := exists_finset_liftSum_comp hq hA hL hαA
  have h0 : ∀ g ∉ S, linearCombination ℤ α (singularChainPush n (translate hq g) c) = 0 :=
    fun g hg => by
      rw [← linearCombination_singularCochainMap_eq (R := ℚ)]
      exact (hS g hg).linearCombination_eq_zero hcL
  have hvan : IsVanishingOn (singularCochainMap ℚ ℚ n (coverProj hq) Φ -
      ∑ g ∈ S, singularCochainMap ℚ ℚ n (translate hq g) α) L := fun σ hσ => by
    rw [Pi.sub_apply, singularCochainMap_apply, hΦ _ fun t => coverProj_mem hq _]
    exact hS' σ hσ
  have h1 := hvan.linearCombination_eq_zero hcL
  rw [linearCombination_sub_cochain, sub_eq_zero, linearCombination_singularCochainMap_eq] at h1
  rw [h1, finsum_eq_sum_of_support_subset _ (s := S) fun g hg => by_contra fun h => hg (h0 g h)]
  simp only [← linearCombination_singularCochainMap_eq (R := ℚ), Finsupp.linearCombination_apply,
    Finsupp.sum, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

/-- **Intersection numbers under a map of coverings.** -/
theorem exists_isIntersectionNumber_lift [CompactSpace V] [CompactSpace V'] [PathConnectedSpace E]
    [PreconnectedSpace E'] (hV : IsTopologicalManifold (2 + 2) V)
    (hV' : IsTopologicalManifold (2 + 2) V') {p : C(E, V)} (hp : IsNormalCovering p)
    {p' : C(E', V')} (hp' : IsCoveringMap p') {f : C(V, V')}
    (hf : IsOpenEmbedding ((manifoldInterior (2 + 2) V).domRestrict f)) {J : C(E, E')}
    (hJ : p'.comp J = f.comp p) (o : Orientation (2 + 2) E) (o' : Orientation (2 + 2) E') :
    ∃ u : ℤˣ, ∀ K : C(E, E'), p'.comp K = f.comp p →
      ∀ (x y : integralH2 E) (c : deckTransformations p → ℤ),
        (∀ τ, IsIntersectionNumber o x (integralH2Map (τ.1 : C(E, E)) y) (c τ)) →
          IsIntersectionNumber o' (integralH2Map J x) (integralH2Map K y)
            (u * ∑ᶠ τ ∈ {τ : deckTransformations p | J.comp (τ.1 : C(E, E)) = K}, c τ) := by
  have hE : IsTopologicalManifold (2 + 2) E := isTopologicalManifold_of_isCoveringMap hV
    hp.isCoveringMap
  have hE' : IsTopologicalManifold (2 + 2) E' := isTopologicalManifold_of_isCoveringMap hV' hp'
  have := hE.t2Space
  have := hE'.t2Space
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  have := pathConnectedSpace_manifoldInterior hE
  have hint := manifoldInterior_eq_preimage (n := 2 + 2) hp.isCoveringMap.isLocalHomeomorph
  have hφ := fun {K : C(E, E')} (hK : p'.comp K = f.comp p) =>
    exists_isLocalHomeomorph_manifoldInterior hE hV hE' hp.isCoveringMap.isLocalHomeomorph
      hp'.isLocalHomeomorph hf hK
  obtain ⟨φ, hφl, hφJ⟩ := hφ hJ
  obtain ⟨H, _, hH, hq, hact⟩ := exists_isAddQuotientCoveringMap_lift hp hp'
    (injOn_iff_injective.2 hf.injective) hJ hint hφl hφJ
  have hU : IsOpen (range φ) := hφl.isOpenMap.isOpen_range
  obtain ⟨O, hO, hOo⟩ := exists_isOrientation_manifoldInterior hE two_pos o
  obtain ⟨O', hO', hOo'⟩ := exists_isOrientation_manifoldInterior hE' two_pos o'
  obtain ⟨u, hu⟩ := exists_eq_signedOrientation (hO'.pullback
    (isLocalHomeomorph_coverProj hq hU)) hO (by norm_num) isPreconnected_univ fun x =>
      ⟨.id _, mem_univ _, LowDimensionalTopology.mapsOrientation_id _, LowDimensionalTopology.mapsOrientation_id _⟩
  refine ⟨u, fun K hK x y c h => ?_⟩
  have hpush : ∀ {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (g : C(M, N))
      {z : singularChain M 2}, singularChainBoundary M 2 z = 0 →
      singularChainBoundary N 2 (singularChainPush 2 g z) = 0 := fun g z hz => by
    rw [singularChainBoundary_singularChainPush, hz, map_zero]
  obtain ⟨ψ, -, hψK⟩ := hφ hK
  obtain ⟨a, ha, hax⟩ := exists_interior_chainClass_eq hE x
  obtain ⟨b, hb, hby⟩ := exists_interior_chainClass_eq hE y
  have hcl : ∀ {L : C(E, E')}
      {θ : C(↥(manifoldInterior (2 + 2) E), ↥(manifoldInterior (2 + 2) E'))},
      (∀ e, (θ e : E') = L e) → ∀ {z : singularChain ↥(manifoldInterior (2 + 2) E) 2}
        {v : integralH2 E}, singularChainBoundary _ 2 z = 0 →
        chainClass (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ z) = v →
        chainClass (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩
          (singularChainPush 2 θ z)) = integralH2Map L v := fun {L θ} hθ {z v} hz hv => by
    rw [← hv, integralH2Map, map_chainClass L (hpush _ hz), ← singularChainPush_comp,
      ← singularChainPush_comp]
    exact congrArg (fun g => chainClass (singularChainPush 2 g z)) (ContinuousMap.ext hθ)
  obtain ⟨m, hm⟩ := exists_isIntersectionNumber hE' two_pos o' (integralH2Map J x)
    (integralH2Map K y)
  -- the dual cochains
  obtain ⟨α, ⟨⟨A, hA, -, hαA⟩, hαδ⟩, hαd, hαv⟩ := (h 1).exists_dual_cochain hE two_pos hO hOo ha hax
  obtain ⟨β, hβ, hβd, hβv⟩ := hm.exists_dual_cochain hE' two_pos hO' hOo' (hpush φ ha)
    (hcl hφJ ha hax)
  obtain ⟨Φ, hΦ, hΦA, hΦU⟩ := exists_transferCochain hq hU hA hαA hαδ
  have h1 : linearCombination ℤ β (singularChainPush 2 ψ b) =
      ((u : ℤ) : ℚ) * linearCombination ℤ Φ (singularChainPush 2 ψ b) := by
    have hΦ' : Φ ∈ compactSupportCocycles univ 2 := mem_compactSupportCocycles.2
      ⟨⟨_, hA.image (coverProj hq).continuous, subset_univ _, hΦA⟩, hΦ⟩
    refine (linearCombination_eq_of_cupPairing_eq hO' hβ (Submodule.smul_mem _ ((u : ℤ) : ℚ) hΦ')
      (fun w hw => ?_) (hpush ψ hb)).trans (linearCombination_smul_cochain _ _ _)
    have hw0 : singularCoboundary ℚ _ ℚ 2 w = 0 := by rwa [cocyclesOn_univ] at hw
    have hwφ : singularCoboundary ℚ _ ℚ 2 (singularCochainMap ℚ ℚ 2 (coverProj hq) w) = 0 := by
      rw [← singularCochainMap_singularCoboundary, hw0, map_zero]
    have hu2 : ((u : ℤ) : ℚ) * ((u : ℤ) : ℚ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    rw [← hβd w hw0, Oriented.cupPairing_smul_right hO' isOpen_univ rfl _ hw hΦ',
      cupPairing_transfer hq hO' hU hA hαA hαδ hΦ hΦA hΦU rfl hw0, hu,
      cupPairing_signedOrientation hO (by norm_num) u rfl (by rwa [cocyclesOn_univ])
        (mem_compactSupportCocycles.2 ⟨⟨A, hA, subset_univ _, hαA⟩, hαδ⟩), ← mul_assoc, hu2,
      one_mul, ← hαd _ hwφ, linearCombination_singularCochainMap_eq]
    rfl
  have h2 : linearCombination ℤ Φ (singularChainPush 2 ψ b) =
      ((∑ᶠ τ ∈ {τ : deckTransformations p | J.comp (τ.1 : C(E, E)) = K}, c τ : ℤ) : ℚ) := by
    by_cases hτ : ∃ τ : deckTransformations p, J.comp (τ.1 : C(E, E)) = K
    · obtain ⟨τ, hτ⟩ := hτ
      let t : C(↥(manifoldInterior (2 + 2) E), ↥(manifoldInterior (2 + 2) E)) :=
        ⟨fun e => ⟨τ.1 e, by
          refine (Set.ext_iff.1 hint _).2 ?_
          rw [mem_preimage, show p (τ.1 e) = p e from congrFun τ.2 e.1]
          exact (Set.ext_iff.1 hint e.1).1 e.2⟩, by fun_prop⟩
      have hψ : ψ = (coverProj hq).comp t := ContinuousMap.ext fun e => Subtype.ext
        ((hψK e).trans ((DFunLike.congr_fun hτ e.1).symm.trans (hφJ (t e)).symm))
      have h4 : ∀ g : Additive H, linearCombination ℤ α (singularChainPush 2 (translate hq g)
          (singularChainPush 2 t b)) = ((c (g.toMul.1 * τ) : ℤ) : ℚ) := fun g => by
        refine hαv _ (hpush _ (hpush _ hb)) _ ?_
        rw [← singularChainPush_comp, ← singularChainPush_comp]
        have h5 := h (g.toMul.1 * τ)
        rw [← hby, integralH2Map, map_chainClass _ (hpush _ hb), ← singularChainPush_comp] at h5
        convert h5 using 4
        exact ContinuousMap.ext fun e => hact g.toMul (t e)
      rw [hψ, singularChainPush_comp, linearCombination_transfer_push hq hA hαA hΦU,
        finsum_congr h4]
      have h6 : {σ : deckTransformations p | J.comp (σ.1 : C(E, E)) = K} =
          range fun g : Additive H => g.toMul.1 * τ := by
        ext σ
        refine ⟨fun hσ => ⟨Additive.ofMul ⟨σ * τ⁻¹, (hH _).2 (ContinuousMap.ext fun e => ?_)⟩,
          inv_mul_cancel_right σ τ⟩, ?_⟩
        · exact (DFunLike.congr_fun (hσ.trans hτ.symm) (τ.1⁻¹ e)).trans
            (congrArg J (τ.1.apply_symm_apply e))
        · rintro ⟨g, rfl⟩
          exact ContinuousMap.ext fun e => (DFunLike.congr_fun ((hH _).1 g.toMul.2) (τ.1 e)).trans
            (DFunLike.congr_fun hτ e)
      rw [h6, finsum_mem_range (g := fun g : Additive H => g.toMul.1 * τ)
        fun g g' h => Subtype.ext (mul_right_cancel h)]
      exact ((Int.castAddHom ℚ).map_finsum_of_injective Int.cast_injective _).symm
    · push Not at hτ
      rw [show {τ : deckTransformations p | J.comp (τ.1 : C(E, E)) = K} = ∅ from
        eq_empty_of_forall_notMem hτ, finsum_mem_empty, Int.cast_zero]
      refine hΦA.linearCombination_eq_zero (singularChainPush_mem_singularChainsIn_of_forall 2 ψ
        (fun e => ?_) b)
      rintro ⟨e', -, he'⟩
      have h7 : J e' = K e := (hφJ e').symm.trans ((congrArg Subtype.val he').trans (hψK e))
      have h8 : p e = p e' := injOn_iff_injective.2 hf.injective ((Set.ext_iff.1 hint e.1).1 e.2)
        ((Set.ext_iff.1 hint e'.1).1 e'.2) ((DFunLike.congr_fun hK e.1).symm.trans
          ((congrArg p' h7.symm).trans (DFunLike.congr_fun hJ e'.1)))
      obtain ⟨τ, hτ', hτe⟩ := hp.exists_deck e.1 e'.1 h8
      exact hτ ⟨τ, hτ'⟩ (eq_of_lifts hp' (comp_deck hJ ⟨τ, hτ'⟩) hK (e := e.1)
        ((congrArg J hτe).trans h7))
  have h3 := hβv _ (hpush ψ hb) m (by rwa [hcl hψK hb hby])
  rw [h1, h2] at h3
  rwa [show (u : ℤ) * _ = m by exact_mod_cast h3]

/-- **Classes of disjoint pieces** of the interior, the first one open, have the intersection number
zero. -/
theorem isIntersectionNumber_zero_of_disjoint {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (hX : IsTopologicalManifold (2 + 2) X)
    (o : Orientation (2 + 2) X) {g : C(Y, ↥(manifoldInterior (2 + 2) X))}
    {h : C(Z, ↥(manifoldInterior (2 + 2) X))} (hg : IsOpen (range g))
    (hd : Disjoint (range g) (range h)) (x : integralH2 Y) (y : integralH2 Z) :
    IsIntersectionNumber o
      (integralH2Map ((⟨Subtype.val, continuous_subtype_val⟩ : C(_, X)).comp g) x)
      (integralH2Map ((⟨Subtype.val, continuous_subtype_val⟩ : C(_, X)).comp h) y) 0 := by
  have := hX.t2Space
  obtain ⟨O, hO, hOo⟩ := exists_isOrientation_manifoldInterior hX two_pos o
  obtain ⟨a, ha, rfl⟩ := exists_chainClass_eq x
  obtain ⟨b, hb, rfl⟩ := exists_chainClass_eq y
  have hpush : ∀ {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (g : C(M, N))
      {z : singularChain M 2}, singularChainBoundary M 2 z = 0 →
      singularChainBoundary N 2 (singularChainPush 2 g z) = 0 := fun g z hz => by
    rw [singularChainBoundary_singularChainPush, hz, map_zero]
  obtain ⟨α, K, hK, hKg, hα, μ, -, hμ, hcap⟩ :=
    (Duality.hasDuality_of_isOpen hO (by norm_num) hg).exists_isDual (p := 2) (q := 2) rfl
      (singularChainPush 2 g a) (singularChainPush_mem_singularChainsIn_of_forall 2 g
        (fun e => mem_range_self e) a) (hpush g ha)
  refine ⟨chainClass (singularChainPush 2 g a), chainClass (singularChainPush 2 h b), K, μ, ⟨α, hα⟩,
    ?_, ?_, hK, hμ.1, fun p hp => ((hOo μ p).1 (hμ.2 p hp)).2,
    isCapClass_of_sub_mem_boundariesIn hα hμ.1 (hpush g ha)
      (Duality.boundariesIn_mono (subset_univ _) hcap), ?_⟩
  · rw [map_chainClass _ (hpush g ha), integralH2Map, map_chainClass _ ha, singularChainPush_comp]
  · rw [map_chainClass _ (hpush h hb), integralH2Map, map_chainClass _ hb, singularChainPush_comp]
  · refine (singularCocycleEval_chainClass ⟨α, hα.2⟩ (hpush h hb)).trans ?_
    exact (mem_relativeCochains_iff_isVanishingOn.1 hα.1).linearCombination_eq_zero
      (singularChainPush_mem_singularChainsIn_of_forall 2 h (T := Kᶜ) (fun e he =>
        disjoint_left.1 hd (hKg he) (mem_range_self e)) b)

end MixedLemmas.HalfSolvable
