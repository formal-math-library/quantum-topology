/-
Products of homology cylinders exist, and are unique and associative up to equivalence.
-/
import Canon.Lemmas.HomologyCylinder.Gluing
import Canon.Lemmas.HomologyCylinder.Intertwining
import Canon.Lemmas.HomologyCylinder.Stallings
import Canon.Lemmas.SingularHomology.ExcisionSquare

/-!
# Products of homology cylinders

The space glued from `M` and `N` is a homology cylinder: a neighbourhood of `M` in it deforms onto
`M` and the bottom of `N` carries the homology of `N`, so by excision `M` carries the homology of
the whole.  Products are unique up to equivalence, respect equivalence and are associative.

## Main results

* `HomologyCylinder.exists_isProduct`: products exist.
* `HomologyCylinder.IsProduct.equivalent`: they respect equivalence.
* `HomologyCylinder.IsProduct.assoc`: they are associative.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} {P : Type} [TopologicalSpace P]

namespace IsGlued

variable {M N : HomologyCylinder S} {jM : C(M.carrier, P)} {jN : C(N.carrier, P)}
  (h : IsGlued M N jM jN)

include h

/-- The map of the disjoint union onto the glued space is surjective. -/
theorem surjective_sumElim : Function.Surjective (Sum.elim jM jN) := fun z => by
  rcases h.range_union.symm.subset (mem_univ z) with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨Sum.inl a, rfl⟩
  · exact ⟨Sum.inr b, rfl⟩

/-- A pair of maps out of the two copies which agree on the seam is a map of the glued space. -/
theorem exists_desc {X : Type} [TopologicalSpace X] (f : C(M.carrier, X)) (f' : C(N.carrier, X))
    (hf : ∀ x, f (M.plus x) = f' (N.minus x)) :
    ∃ F : C(P, X), (∀ a, F (jM a) = f a) ∧ ∀ b, F (jN b) = f' b := by
  have hc : Continuous (Sum.elim jM jN) := jM.continuous.sumElim jN.continuous
  have := h.t2Space
  have hq : IsQuotientMap (Sum.elim jM jN) :=
    hc.isClosedMap.isQuotientMap hc h.surjective_sumElim
  have hF : ∀ a b, Sum.elim jM jN a = Sum.elim jM jN b → Sum.elim f f' a = Sum.elim f f' b := by
    rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e ⊢
    · rw [h.injective_left e]
    · obtain ⟨x, rfl, rfl⟩ := h.meet a b e; exact hf x
    · obtain ⟨x, rfl, rfl⟩ := h.meet b a e.symm; exact (hf x).symm
    · rw [h.injective_right e]
  let q : C(M.carrier ⊕ N.carrier, P) := ⟨Sum.elim jM jN, hc⟩
  let w : C(M.carrier ⊕ N.carrier, X) := ⟨Sum.elim f f', f.continuous.sumElim f'.continuous⟩
  have hq' : IsQuotientMap q := hq
  have hw : Function.FactorsThrough w q := fun a b e => hF a b e
  refine ⟨hq'.lift w hw, fun a => ?_, fun b => ?_⟩
  · exact DFunLike.congr_fun (hq'.lift_comp w hw) (Sum.inl a)
  · exact DFunLike.congr_fun (hq'.lift_comp w hw) (Sum.inr b)

/-- **Glued spaces of the same two cylinders are homeomorphic** compatibly with the copies. -/
theorem exists_homeomorph {Q : Type} [TopologicalSpace Q] {kM : C(M.carrier, Q)}
    {kN : C(N.carrier, Q)} (h' : IsGlued M N kM kN) :
    ∃ e : P ≃ₜ Q, (∀ a, e (jM a) = kM a) ∧ ∀ b, e (jN b) = kN b := by
  obtain ⟨F, hF, hF'⟩ := h.exists_desc kM kN h'.glue
  obtain ⟨G, hG, hG'⟩ := h'.exists_desc jM jN h.glue
  refine ⟨⟨⟨F, G, fun z => ?_, fun z => ?_⟩, F.continuous, G.continuous⟩, hF, hF'⟩
  · obtain ⟨a | b, rfl⟩ := h.surjective_sumElim z
    · exact (congrArg G (hF a)).trans (hG a)
    · exact (congrArg G (hF' b)).trans (hG' b)
  · obtain ⟨a | b, rfl⟩ := h'.surjective_sumElim z
    · exact (congrArg F (hG a)).trans (hF a)
    · exact (congrArg F (hG' b)).trans (hF' b)

/-- Gluing data can be transported along homeomorphisms of the two cylinders which respect the
glued ends. -/
theorem comp {M' N' : HomologyCylinder S} (eM : M'.carrier ≃ₜ M.carrier)
    (eN : N'.carrier ≃ₜ N.carrier) (hM : ∀ x, eM (M'.plus x) = M.plus x)
    (hN : ∀ x, eN (N'.minus x) = N.minus x) :
    IsGlued M' N' (jM.comp (eM : C(M'.carrier, M.carrier)))
      (jN.comp (eN : C(N'.carrier, N.carrier))) where
  t2Space := h.t2Space
  injective_left := h.injective_left.comp eM.injective
  injective_right := h.injective_right.comp eN.injective
  range_union := by
    rw [ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp]
    show jM '' range eM ∪ jN '' range eN = univ
    rw [eM.surjective.range_eq, eN.surjective.range_eq, image_univ, image_univ, h.range_union]
  glue x := by
    show jM (eM _) = jN (eN _)
    rw [hM, hN, h.glue]
  meet a b e := by
    obtain ⟨x, h₁, h₂⟩ := h.meet _ _ e
    exact ⟨x, eM.injective (h₁.trans (hM x).symm), eN.injective (h₂.trans (hN x).symm)⟩

/-- **The first copy carries the homology of the glued space.** -/
theorem isIso_map_left (n : ℕ) : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom jM)) := by
  classical
  have := h.t2Space
  obtain ⟨W, D, hW, hiW, hD0, hD1, hDfix⟩ := N.isBoundaryPair.symm.exists_deformation_nhds
  set U : Set P := jM '' univ ∪ jN '' W with hUdef
  have hU : IsOpen U := h.isOpen_union_image isOpen_univ hW fun x =>
    iff_of_true trivial (hiW ⟨x, rfl⟩)
  have hMU : ∀ a, jM a ∈ U := fun a => Or.inl ⟨a, trivial, rfl⟩
  have hNU : ∀ b, jN b ∈ U → b ∈ W := by
    rintro b (⟨a, -, e⟩ | ⟨b', hb', e⟩)
    · obtain ⟨x, -, rfl⟩ := h.meet a b e; exact hiW ⟨x, rfl⟩
    · exact h.injective_right e ▸ hb'
  -- the homotopy equivalence of the bottom of `N` with its neighbourhood
  let ι : C(S.carrier, W) := ⟨fun x => ⟨N.minus x, hiW ⟨x, rfl⟩⟩, by fun_prop⟩
  have : T2Space N.carrier := N.isTopologicalManifold.t2Space
  let em := N.isEmbedding_minus.toHomeomorph
  let rW : C(W, S.carrier) := ⟨fun w => em.symm ⟨D (w, 1), hD1 w⟩,
    em.symm.continuous.comp ((continuous_subtype_val.comp
      (D.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _)⟩
  have hrW : ∀ w, N.minus (rW w) = (D (w, 1) : N.carrier) := fun w =>
    congrArg Subtype.val (em.apply_symm_apply _)
  let eW : ContinuousMap.HomotopyEquiv S.carrier W :=
    { toFun := ι
      invFun := rW
      left_inv := by
        rw [show rW.comp ι = ContinuousMap.id _ from ContinuousMap.ext fun x =>
          N.isEmbedding_minus.injective (by
            show N.minus (rW (ι x)) = _
            rw [hrW, hDfix (ι x) ⟨x, rfl⟩ 1]
            rfl)]
      right_inv := ⟨ContinuousMap.Homotopy.symm
        { toFun := fun p => D (p.2, p.1)
          continuous_toFun := by fun_prop
          map_zero_left := hD0
          map_one_left := fun w => Subtype.ext (hrW w).symm }⟩ }
  let F := fun k => (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  let inclW : C(W, N.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hb : ∀ k, IsIso ((F k).map (TopCat.ofHom inclW)) := fun k => by
    have : IsIso ((F k).map (TopCat.ofHom ι)) :=
      (singularHomologyIsoOfHomotopyEquiv _ k eW).isIso_hom
    have : IsIso ((F k).map (TopCat.ofHom ι) ≫ (F k).map (TopCat.ofHom inclW)) := by
      rw [← Functor.map_comp]
      exact N.isIso_minus k
    exact IsIso.of_isIso_comp_left ((F k).map (TopCat.ofHom ι)) _
  -- the homotopy equivalence of `M` with its neighbourhood
  let κ : C(M.carrier, U) := ⟨fun a => ⟨jM a, hMU a⟩, by fun_prop⟩
  let α : C(W, U) := ⟨fun w => ⟨jN w, Or.inr ⟨w, w.2, rfl⟩⟩, by fun_prop⟩
  have hα : IsEmbedding α := IsEmbedding.of_comp α.continuous continuous_subtype_val
    (h.isClosedEmbedding_right.isEmbedding.comp IsEmbedding.subtypeVal)
  obtain ⟨DU, hDUM, hDUN⟩ : ∃ DU : C(U × I, U),
      (∀ a s, DU (κ a, s) = κ a) ∧ ∀ w s, DU (α w, s) = α (D (w, s)) := by
    let f : U × I → U := fun p =>
      if hp : (p.1 : P) ∈ range jN then α (D (⟨hp.choose,
        hNU _ (by rw [hp.choose_spec]; exact p.1.2)⟩, p.2)) else p.1
    have e2 : ∀ w s, f (α w, s) = α (D (w, s)) := fun w s => by
      have hp : ((α w : U) : P) ∈ range jN := ⟨w, rfl⟩
      simp only [f, dif_pos hp]
      exact congrArg (fun w => α (D (w, s))) (Subtype.ext (h.injective_right hp.choose_spec))
    have e1 : ∀ a s, f (κ a, s) = κ a := fun a s => by
      simp only [f]
      split_ifs with hp
      · obtain ⟨x, rfl, hx⟩ := h.meet a _ hp.choose_spec.symm
        refine Subtype.ext ?_
        show jN (D _) = jM (M.plus x)
        rw [hDfix _ ⟨x, hx.symm⟩ s, h.glue]
        exact congrArg jN hx
      · rfl
    have h1 : ContinuousOn f ((Subtype.val ⁻¹' range jM) ×ˢ univ) :=
      continuous_fst.continuousOn.congr fun p hp => by
        obtain ⟨a, ha⟩ := hp.1
        rw [show p = (κ a, p.2) from Prod.ext (Subtype.ext ha.symm) rfl, e1]
    have h2 : ContinuousOn f ((Subtype.val ⁻¹' range jN) ×ˢ univ) := by
      have hr : (Subtype.val ⁻¹' range jN : Set U) ×ˢ (univ : Set I) =
          Prod.map α id '' univ := by
        rw [image_univ, range_prodMap, range_id]
        congr 1
        ext z
        exact ⟨fun ⟨b, hb⟩ => ⟨⟨b, hNU b (by rw [hb]; exact z.2)⟩, Subtype.ext hb⟩,
          fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩⟩
      rw [hr, (hα.isInducing.prodMap IsInducing.id).continuousOn_image_iff]
      exact (α.comp D).continuous.continuousOn.congr fun p _ => e2 p.1 p.2
    refine ⟨⟨f, continuousOn_univ.1 ((h1.union_of_isClosed h2
      ((h.isClosedEmbedding_left.isClosed_range.preimage continuous_subtype_val).prod
        isClosed_univ) ((h.isClosedEmbedding_right.isClosed_range.preimage
          continuous_subtype_val).prod isClosed_univ)).mono fun p _ => ?_)⟩, e1, e2⟩
    exact (h.range_union.symm.subset (mem_univ (p.1 : P))).imp (fun a => ⟨a, trivial⟩)
      fun a => ⟨a, trivial⟩
  have hcases : ∀ u : U, (∃ a, u = κ a) ∨ ∃ w, u = α w := fun u => by
    rcases u.2 with ⟨a, -, ha⟩ | ⟨b, hb, e⟩
    · exact Or.inl ⟨a, Subtype.ext ha.symm⟩
    · exact Or.inr ⟨⟨b, hb⟩, Subtype.ext e.symm⟩
  have hDU1 : ∀ u, (DU (u, 1) : P) ∈ range jM := fun u => by
    rcases hcases u with ⟨a, rfl⟩ | ⟨w, rfl⟩
    · rw [hDUM]; exact ⟨a, rfl⟩
    · rw [hDUN]
      obtain ⟨x, hx⟩ := hD1 w
      exact ⟨M.plus x, (h.glue x).trans (congrArg jN hx)⟩
  let eM := h.isClosedEmbedding_left.isEmbedding.toHomeomorph
  let rU : C(U, M.carrier) := ⟨fun u => eM.symm ⟨DU (u, 1), hDU1 u⟩,
    eM.symm.continuous.comp ((continuous_subtype_val.comp
      (DU.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _)⟩
  have hrU : ∀ u, jM (rU u) = (DU (u, 1) : P) := fun u =>
    congrArg Subtype.val (eM.apply_symm_apply _)
  let eU : ContinuousMap.HomotopyEquiv M.carrier U :=
    { toFun := κ
      invFun := rU
      left_inv := by
        rw [show rU.comp κ = ContinuousMap.id _ from ContinuousMap.ext fun a =>
          h.injective_left (by
            show jM (rU (κ a)) = _
            rw [hrU, hDUM]
            rfl)]
      right_inv := ⟨ContinuousMap.Homotopy.symm
        { toFun := fun p => DU (p.2, p.1)
          continuous_toFun := by fun_prop
          map_zero_left := fun u => by
            rcases hcases u with ⟨a, rfl⟩ | ⟨w, rfl⟩
            · exact hDUM a 0
            · exact (hDUN w 0).trans (congrArg α (hD0 w))
          map_one_left := fun u => Subtype.ext (hrU u).symm }⟩ }
  let inclU : C(U, P) := ⟨Subtype.val, continuous_subtype_val⟩
  have hU' : IsIso ((F n).map (TopCat.ofHom inclU)) :=
    SingularHomology.isIso_homologyMap_of_excisive_square (ModuleCat.of ℤ (ULift.{0} ℤ))
      (P := TopCat.of W) (TopCat.ofHom α) (TopCat.ofHom inclW) (TopCat.ofHom inclU)
      (TopCat.ofHom jN) rfl IsEmbedding.subtypeVal IsEmbedding.subtypeVal
      h.isClosedEmbedding_right.isEmbedding
      (fun u b e => ⟨⟨b, hNU b (e ▸ u.2)⟩, Subtype.ext e.symm, rfl⟩)
      (by
        refine eq_univ_of_forall fun z => ?_
        by_cases hz : z ∈ range jM
        · refine Or.inl (mem_interior.2 ⟨U, fun u hu => ⟨⟨u, hu⟩, rfl⟩, hU, ?_⟩)
          obtain ⟨a, rfl⟩ := hz
          exact hMU a
        · exact Or.inr (mem_interior.2 ⟨(range jM)ᶜ,
            fun u hu => (h.range_union.symm.subset (mem_univ u)).resolve_left hu,
            h.isClosedEmbedding_left.isClosed_range.isOpen_compl, hz⟩))
      hb n
  have : IsIso ((F n).map (TopCat.ofHom κ)) :=
    (singularHomologyIsoOfHomotopyEquiv _ n eU).isIso_hom
  rw [show TopCat.ofHom jM = TopCat.ofHom κ ≫ TopCat.ofHom inclU from rfl, Functor.map_comp]
  exact IsIso.comp_isIso

end IsGlued

variable (M N : HomologyCylinder S)

/-- The glued space exists. -/
theorem exists_isGlued : ∃ (P : Type) (_ : TopologicalSpace P) (jM : C(M.carrier, P))
    (jN : C(N.carrier, P)), IsGlued M N jM jN := by
  classical
  let rep : M.carrier ⊕ N.carrier → M.carrier ⊕ N.carrier := Sum.elim Sum.inl fun b =>
    if hb : b ∈ range N.minus then Sum.inl (M.plus hb.choose) else Sum.inr b
  have hrep : ∀ x, rep (Sum.inr (N.minus x)) = Sum.inl (M.plus x) := fun x => by
    have hb : N.minus x ∈ range N.minus := ⟨x, rfl⟩
    simp only [rep, Sum.elim_inr, dif_pos hb]
    rw [N.isEmbedding_minus.injective hb.choose_spec]
  have hrep' : ∀ b, b ∉ range N.minus → rep (Sum.inr b) = Sum.inr b := fun b hb => by
    simp only [rep, Sum.elim_inr, dif_neg hb]
  let r : Setoid (M.carrier ⊕ N.carrier) := Setoid.ker rep
  let π : C(M.carrier ⊕ N.carrier, Quotient r) := ⟨Quotient.mk r, continuous_quot_mk⟩
  have hπ : ∀ a b, π a = π b ↔ rep a = rep b := fun a b => Quotient.eq (r := r)
  have hll : ∀ a a', π (Sum.inl a) = π (Sum.inl a') → a = a' := fun a a' e =>
    Sum.inl_injective ((hπ _ _).1 e)
  have hlr : ∀ a b, π (Sum.inl a) = π (Sum.inr b) → ∃ x, a = M.plus x ∧ b = N.minus x := by
    intro a b e
    by_cases hb : b ∈ range N.minus
    · obtain ⟨x, rfl⟩ := hb
      exact ⟨x, Sum.inl_injective (((hπ _ _).1 e).trans (hrep x)), rfl⟩
    · exact absurd (((hπ _ _).1 e).trans (hrep' b hb)) Sum.inl_ne_inr
  have hglue : ∀ x, π (Sum.inl (M.plus x)) = π (Sum.inr (N.minus x)) := fun x =>
    (hπ _ _).2 (hrep x).symm
  have hrr : ∀ b b', π (Sum.inr b) = π (Sum.inr b') → b = b' := by
    intro b b' e
    have e' := (hπ _ _).1 e
    by_cases hb : b ∈ range N.minus <;> by_cases hb' : b' ∈ range N.minus
    · obtain ⟨x, rfl⟩ := hb
      obtain ⟨y, rfl⟩ := hb'
      rw [hrep, hrep] at e'
      rw [M.isEmbedding_plus.injective (Sum.inl_injective e')]
    · obtain ⟨x, rfl⟩ := hb
      rw [hrep, hrep' b' hb'] at e'
      exact absurd e' Sum.inl_ne_inr
    · obtain ⟨y, rfl⟩ := hb'
      rw [hrep, hrep' b hb] at e'
      exact absurd e' Sum.inr_ne_inl
    · rw [hrep' b hb, hrep' b' hb'] at e'
      exact Sum.inr_injective e'
  have : T2Space M.carrier := M.isTopologicalManifold.t2Space
  have : T2Space N.carrier := N.isTopologicalManifold.t2Space
  have hclosed : IsClosedMap π := fun C hC => by
    rw [← (isQuotientMap_quotient_mk' (s := r)).isClosed_preimage]
    have e : π ⁻¹' (π '' C) = C ∪ Sum.inl '' (M.plus '' (N.minus ⁻¹' (Sum.inr ⁻¹' C))) ∪
        Sum.inr '' (N.minus '' (M.plus ⁻¹' (Sum.inl ⁻¹' C))) := by
      ext z
      constructor
      · rintro ⟨c, hc, e⟩
        rcases c with c | c <;> rcases z with z | z
        · exact Or.inl (Or.inl (hll c z e ▸ hc))
        · obtain ⟨x, rfl, rfl⟩ := hlr c z e
          exact Or.inr ⟨_, ⟨x, hc, rfl⟩, rfl⟩
        · obtain ⟨x, rfl, rfl⟩ := hlr z c e.symm
          exact Or.inl (Or.inr ⟨_, ⟨x, hc, rfl⟩, rfl⟩)
        · exact Or.inl (Or.inl (hrr c z e ▸ hc))
      · rintro ((hz | ⟨_, ⟨x, hx, rfl⟩, rfl⟩) | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
        · exact ⟨z, hz, rfl⟩
        · exact ⟨_, hx, (hglue x).symm⟩
        · exact ⟨_, hx, hglue x⟩
    show IsClosed (π ⁻¹' (π '' C))
    rw [e]
    exact (hC.union (IsClosedEmbedding.inl.isClosedMap _
      ((hC.preimage continuous_inr).preimage N.minus.continuous |>.isCompact.image
        M.plus.continuous).isClosed)).union (IsClosedEmbedding.inr.isClosedMap _
      ((hC.preimage continuous_inl).preimage M.plus.continuous |>.isCompact.image
        N.minus.continuous).isClosed)
  have ht : T2Space (Quotient r) := by
    refine ⟨fun p q hpq => ?_⟩
    have hfib : ∀ p, IsClosed (π ⁻¹' {p}) := fun p => by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep p
      have := hclosed {a} isClosed_singleton
      rw [image_singleton] at this
      exact this.preimage π.continuous
    obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ :=
      normal_separation (hfib p) (hfib q) ((disjoint_singleton.2 hpq).preimage _)
    refine ⟨(π '' Uᶜ)ᶜ, (π '' Vᶜ)ᶜ, (hclosed _ hU.isClosed_compl).isOpen_compl,
      (hclosed _ hV.isClosed_compl).isOpen_compl, fun ⟨a, ha, hap⟩ => ha (hpU hap),
      fun ⟨a, ha, haq⟩ => ha (hqV haq), ?_⟩
    rw [disjoint_left]
    intro z hzU hzV
    obtain ⟨a, rfl⟩ := Quotient.exists_rep z
    exact disjoint_left.1 hUV (by_contra fun ha => hzU ⟨a, ha, rfl⟩)
      (by_contra fun ha => hzV ⟨a, ha, rfl⟩)
  refine ⟨Quotient r, inferInstance, π.comp ⟨Sum.inl, continuous_inl⟩,
    π.comp ⟨Sum.inr, continuous_inr⟩, ht, fun a a' => hll a a', fun b b' => hrr b b', ?_,
    hglue, hlr⟩
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨a | b, rfl⟩ := Quotient.exists_rep z
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

/-- **Products of homology cylinders exist.** -/
theorem exists_isProduct : ∃ P, IsProduct N M P := by
  obtain ⟨X, _, jM, jN, h⟩ := exists_isGlued M N
  obtain ⟨hX, hbd⟩ := h.isTopologicalManifold
  have := h.compactSpace
  let plus : C(S.carrier, X) := jN.comp N.plus
  let minus : C(S.carrier, X) := jM.comp M.minus
  have hp : IsEmbedding plus := h.isClosedEmbedding_right.isEmbedding.comp N.isEmbedding_plus
  have hm : IsEmbedding minus := h.isClosedEmbedding_left.isEmbedding.comp M.isEmbedding_minus
  have hu : range plus ∪ range minus = manifoldBoundary 3 X := by
    rw [union_comm]; exact hbd.symm
  have he : ∀ x ∈ S.boundary, plus x = minus x := fun x hx => by
    show jN (N.plus x) = jM (M.minus x)
    rw [N.eq_on_boundary x hx, ← h.glue, M.eq_on_boundary x hx]
  have hi : range plus ∩ range minus = plus '' S.boundary := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      obtain ⟨w, hw, hw'⟩ := h.meet _ _ hy
      exact ⟨x, (N.isBoundaryPair.eq_of_apply_eq hw').2, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, x, (he x hx).symm⟩
  let F := fun k => (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  have hjN : ∀ k, IsIso ((F k).map (TopCat.ofHom jN)) := fun k => by
    have := h.isIso_map_left k
    have := M.isIso_plus k
    have := N.isIso_minus k
    have e : TopCat.ofHom N.minus ≫ TopCat.ofHom jN = TopCat.ofHom M.plus ≫ TopCat.ofHom jM := by
      ext x
      exact (h.glue x).symm
    have : IsIso ((F k).map (TopCat.ofHom N.minus) ≫ (F k).map (TopCat.ofHom jN)) := by
      rw [← Functor.map_comp, e, Functor.map_comp]
      exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_left ((F k).map (TopCat.ofHom N.minus)) _
  have hisop : ∀ k, IsIso ((F k).map (TopCat.ofHom plus)) := fun k => by
    have := hjN k
    have := N.isIso_plus k
    rw [show TopCat.ofHom plus = TopCat.ofHom N.plus ≫ TopCat.ofHom jN from rfl, Functor.map_comp]
    exact IsIso.comp_isIso
  have hisom : ∀ k, IsIso ((F k).map (TopCat.ofHom minus)) := fun k => by
    have := h.isIso_map_left k
    have := M.isIso_minus k
    rw [show TopCat.ofHom minus = TopCat.ofHom M.minus ≫ TopCat.ofHom jM from rfl, Functor.map_comp]
    exact IsIso.comp_isIso
  have := (M.pathConnectedSpace_carrier).connectedSpace
  have := (N.pathConnectedSpace_carrier).connectedSpace
  have : ConnectedSpace X := by
    rw [connectedSpace_iff_univ, ← h.range_union]
    exact (isConnected_range jM.continuous).union
      ⟨_, ⟨M.plus S.basepoint, rfl⟩, N.minus S.basepoint, (h.glue _).symm⟩
      (isConnected_range jN.continuous)
  obtain ⟨z, hμ, hz₁, hz₂⟩ := exists_orientationClass S hX plus minus hu he hp hi
    (subsingleton_homology_of_isIso S plus hisop).1
  exact ⟨{
    carrier := X
    isTopologicalManifold := hX
    compactSpace := inferInstance
    fundamentalClass := z
    exists_orientation := hμ
    plus := plus
    minus := minus
    isEmbedding_plus := hp
    isEmbedding_minus := hm
    range_union_range := hu
    range_inter_range := hi
    eq_on_boundary := he
    orientation_plus := hz₁
    orientation_minus := hz₂
    isIso_plus := hisop
    isIso_minus := hisom },
    jM, jN, h.isClosedEmbedding_left.isEmbedding, h.isClosedEmbedding_right.isEmbedding,
    h.range_union, h.glue, h.meet, fun _ => rfl, fun _ => rfl⟩

variable {M N} {M' N' P' Q A B C : HomologyCylinder S} {R : HomologyCylinder S}

/-- A product is a gluing. -/
theorem IsProduct.exists_isGlued (h : IsProduct N M R) :
    ∃ jM jN, IsGlued M N jM jN ∧ (∀ x, R.minus x = jM (M.minus x)) ∧
      ∀ x, R.plus x = jN (N.plus x) := by
  obtain ⟨jM, jN, hM, hN, hu, hg, hm, hmi, hpl⟩ := h
  exact ⟨jM, jN, ⟨R.isTopologicalManifold.t2Space, hM.injective, hN.injective, hu, hg, hm⟩,
    hmi, hpl⟩

/-- A gluing with the right ends is a product. -/
theorem IsGlued.isProduct {jM : C(M.carrier, R.carrier)} {jN : C(N.carrier, R.carrier)}
    (h : IsGlued M N jM jN) (hm : ∀ x, R.minus x = jM (M.minus x))
    (hp : ∀ x, R.plus x = jN (N.plus x)) : IsProduct N M R :=
  ⟨jM, jN, h.isClosedEmbedding_left.isEmbedding, h.isClosedEmbedding_right.isEmbedding,
    h.range_union, h.glue, h.meet, hm, hp⟩

/-- **Products respect equivalence**; in particular they are unique up to equivalence. -/
theorem IsProduct.equivalent (h : IsProduct N M R) (h' : IsProduct N' M' P')
    (hM : Equivalent M M') (hN : Equivalent N N') : Equivalent R P' := by
  obtain ⟨jM, jN, hg, hm, hp⟩ := h.exists_isGlued
  obtain ⟨jM', jN', hg', hm', hp'⟩ := h'.exists_isGlued
  obtain ⟨eM, heMp, heMm, -⟩ := hM
  obtain ⟨eN, heNp, heNm, -⟩ := hN
  obtain ⟨e, he, he'⟩ := hg.exists_homeomorph (hg'.comp eM eN heMp heNm)
  refine equivalent_of_homeomorph e (fun x => ?_) fun x => ?_
  · rw [hp, he', hp']
    exact congrArg jN' (heNp x)
  · rw [hm, he, hm']
    exact congrArg jM' (heMm x)

/-- **The product is associative.** -/
theorem IsProduct.assoc (hA : IsProduct N M A) (hB : IsProduct Q A B) (hC : IsProduct Q N C)
    {D : HomologyCylinder S} (hD : IsProduct C M D) : Equivalent B D := by
  obtain ⟨jM, jN, hgA, hAm, hAp⟩ := hA.exists_isGlued
  obtain ⟨jA, jQ, hgB, hBm, hBp⟩ := hB.exists_isGlued
  obtain ⟨kN, kQ, hgC, hCm, hCp⟩ := hC.exists_isGlued
  obtain ⟨F, hFN, hFQ⟩ := hgC.exists_desc (jA.comp jN) jQ fun x =>
    (congrArg jA (hAp x).symm).trans (hgB.glue x)
  have hFi : Function.Injective F := by
    have hcross : ∀ n q, jA (jN n) = jQ q → kN n = kQ q := fun n q e => by
      obtain ⟨x, h₁, rfl⟩ := hgB.meet _ _ e
      rw [hAp] at h₁
      rw [hgA.injective_right h₁]
      exact hgC.glue x
    intro u v e
    obtain ⟨n | q, rfl⟩ := hgC.surjective_sumElim u <;>
      obtain ⟨n' | q', rfl⟩ := hgC.surjective_sumElim v <;>
      simp only [Sum.elim_inl, Sum.elim_inr, hFN, hFQ, ContinuousMap.comp_apply] at e ⊢
    · rw [hgA.injective_right (hgB.injective_left e)]
    · exact hcross n q' e
    · exact (hcross n' q e.symm).symm
    · rw [hgB.injective_right e]
  have hgl : IsGlued M C (jA.comp jM) F := by
    refine ⟨B.isTopologicalManifold.t2Space, hgB.injective_left.comp hgA.injective_left, hFi,
      eq_univ_of_forall fun z => ?_, fun x => ?_, fun a c e => ?_⟩
    · rcases hgB.range_union.symm.subset (mem_univ z) with ⟨w, rfl⟩ | ⟨q, rfl⟩
      · rcases hgA.range_union.symm.subset (mem_univ w) with ⟨a, rfl⟩ | ⟨n, rfl⟩
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr ⟨kN n, hFN n⟩
      · exact Or.inr ⟨kQ q, hFQ q⟩
    · show jA (jM (M.plus x)) = F (C.minus x)
      rw [hCm, hFN, hgA.glue]
      rfl
    · obtain ⟨n | q, rfl⟩ := hgC.surjective_sumElim c
      · rw [Sum.elim_inl, hFN] at e
        obtain ⟨x, rfl, rfl⟩ := hgA.meet a n (hgB.injective_left e)
        exact ⟨x, rfl, (hCm x).symm⟩
      · rw [Sum.elim_inr, hFQ] at e
        obtain ⟨x, h₁, rfl⟩ := hgB.meet _ q e
        rw [hAp] at h₁
        obtain ⟨y, rfl, h₂⟩ := hgA.meet a _ h₁
        obtain ⟨rfl, hx⟩ := N.isBoundaryPair.eq_of_apply_eq h₂
        refine ⟨x, rfl, ?_⟩
        rw [Sum.elim_inr, hCm, ← h₂]
        exact (hgC.glue x).symm
  refine (hgl.isProduct (R := B) (fun x => ?_) fun x => ?_).equivalent hD (Equivalent.refl M)
    (Equivalent.refl C)
  · rw [hBm, hAm]; rfl
  · rw [hBp, hCp, hFQ]

end HomologyCylinder
