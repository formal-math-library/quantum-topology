/-
A disc on the side of a thickened surface leaves a collar of the side out of the characteristic
submanifold.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.MarkedSide
import Canon.Lemmas.FurtherTheory.Manifold3.SideCollar
import Canon.Lemmas.FurtherTheory.Manifold3.VerticalAnnulus

/-!
# Thickened surfaces with a marked side

Let `F` be a surface with a collar of a boundary circle, and `P` the two ends of `F × [0, 1]`
together with a disc on the side over this circle.  The part of `F × [0, 1]` beside the outer half
of the collar is an interval bundle with one annulus for frontier, and it is the characteristic
submanifold.

## Main results

* `FurtherTheory.isFibredSubmanifold_beside`.
* `FurtherTheory.isCharacteristicSubmanifold_beside`.
-/

open Set Metric Topology TopManifold Manifold3 Manifold3.CharacteristicPairExamples
open scoped unitInterval

namespace FurtherTheory

/-- An essential annulus remains so if the surface is enlarged by a set apart from it. -/
theorem isEssentialAnnulus_union {M : Type*} [TopologicalSpace M] {P D A : Set M} (hP : IsClosed P)
    (hD : IsClosed D) (hPD : Disjoint P D) (h : IsEssentialAnnulus P A) :
    IsEssentialAnnulus (P ∪ D) A := by
  obtain ⟨c, hc, hr, hends, hinj, hpar⟩ := h
  have hmono : P \ closure (boundary 3 M \ P) ⊆ (P ∪ D) \ closure (boundary 3 M \ (P ∪ D)) :=
    fun x hx => ⟨Or.inl hx.1, fun h => hx.2 (closure_mono (sdiff_subset_sdiff_right
      subset_union_left) h)⟩
  have hside : ∀ {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z] {f : Z → M},
      Continuous f → (∀ z, f z ∈ P ∪ D) → (∃ z, f z ∈ P) → ∀ z, f z ∈ P :=
    fun hf hfP ⟨z₀, hz₀⟩ z => by
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range hf) P D hP hD
        (range_subset_iff.2 hfP) (by rw [hPD.inter_eq, inter_empty])).resolve_right
        (fun h => disjoint_left.1 hPD hz₀ (h ⟨z₀, rfl⟩)) ⟨z, rfl⟩
  refine ⟨c, hc, hr, fun z => ⟨hmono (hends z).1, hmono (hends z).2⟩, hinj, ?_⟩
  rintro ⟨g, hg, hg0, hgs, hg1⟩
  have hgc := hg.continuous
  have h2 : ∀ p s, p.2 = 0 ∨ p.2 = 1 → g (p, s) ∈ P := by
    rintro ⟨z, t⟩ s ht
    refine hside (f := fun s => g ((z, t), s)) (by fun_prop) (fun s => hgs _ s ht) ⟨0, ?_⟩ s
    rw [hg0]
    rcases ht with rfl | rfl
    exacts [(hends z).1.1, (hends z).2.1]
  exact hpar ⟨g, hg, hg0, h2, hside (f := fun p => g (p, 1)) (by fun_prop) hg1
    ⟨(1, 0), h2 _ _ (Or.inl rfl)⟩⟩

variable {F : Type} [TopologicalSpace F] {κ : Circle × I → F} {D : Set (F × I)}

/-- The annulus over the inner side of the outer half of the collar is essential. -/
theorem isEssentialAnnulus_collar (hF : IsTopologicalManifold 2 F) (hκ : Continuous κ)
    (hinj : Function.Injective κ)
    (hdisc : ∀ (d : closedBall (0 : ℂ) 1 → F) (ζ : Circle → Circle), Continuous d → Continuous ζ →
      (∀ z, d (Circle.toClosedBall z) = κ (ζ z, ⟨1 / 2, by norm_num⟩)) →
      ∃ Z : closedBall (0 : ℂ) 1 → Circle, Continuous Z ∧ ∀ z, Z (Circle.toClosedBall z) = ζ z) :
    IsEssentialAnnulus (ends F) ((κ '' {q | (q.2 : ℝ) = 1 / 2}) ×ˢ univ) := by
  have hmem : ∀ r : ℝ, 1 / 2 + Real.arctan r / 4 ∈ Icc (0 : ℝ) 1 := fun r => by
    have h1 := Real.neg_pi_div_two_lt_arctan r
    have h2 := Real.arctan_lt_pi_div_two r
    have h3 := Real.pi_le_four
    constructor <;> linarith
  have h0 : (⟨1 / 2 + Real.arctan 0 / 4, hmem 0⟩ : I) = ⟨1 / 2, by norm_num⟩ :=
    Subtype.ext (by simp)
  have h := exists_neighbourhood_vertical hF (P := ends F) subset_rfl
    (κ := fun p => κ (p.1, ⟨_, hmem p.2⟩)) (by fun_prop) (fun p q hpq => by
      have h1 := Prod.mk.inj (hinj hpq)
      have h2 := congrArg Subtype.val h1.2
      exact Prod.ext h1.1 (Real.arctan_injective (by simp only at h2; linarith)))
    isOpen_univ (fun _ => trivial) (fun x _ t ht => ht) (by simpa only [h0] using hdisc)
  simp only [h0] at h
  have e : (κ '' {q | (q.2 : ℝ) = 1 / 2}) ×ˢ (univ : Set I) =
      range fun p : Circle × I => (κ (p.1, ⟨1 / 2, by norm_num⟩), p.2) := by
    ext p
    constructor
    · rintro ⟨⟨q, hq, hqp⟩, -⟩
      exact ⟨(q.1, p.2), Prod.ext (hqp ▸ congrArg κ (Prod.ext rfl (Subtype.ext hq.symm))) rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨⟨_, rfl, rfl⟩, trivial⟩
  exact e ▸ h

/-- **The part of the product beside the outer half of the collar** is a fibred submanifold, an
interval bundle with one annulus for frontier. -/
theorem isFibredSubmanifold_beside [CompactSpace F] [ConnectedSpace F]
    (hF : IsTopologicalManifold 2 F) (hκ : Continuous κ) (hinj : Function.Injective κ)
    (hopen : IsOpen (κ '' {q | q.2 ≠ 1}))
    (hdisc : ∀ (d : closedBall (0 : ℂ) 1 → F) (ζ : Circle → Circle), Continuous d → Continuous ζ →
      (∀ z, d (Circle.toClosedBall z) = κ (ζ z, ⟨1 / 2, by norm_num⟩)) →
      ∃ Z : closedBall (0 : ℂ) 1 → Circle, Continuous Z ∧ ∀ z, Z (Circle.toClosedBall z) = ζ z)
    (hD : IsClosed D) (hde : Disjoint (ends F) D) (hDκ : ∀ p ∈ D, ∃ z, κ (z, 0) = p.1) :
    IsFibredSubmanifold (ends F ∪ D) ((κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ ×ˢ univ) ∧
      IsPreconnected ((κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ ×ˢ (univ : Set I)) ∧
      IsIntervalBundlePiece (ends F ∪ D) ((κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ ×ˢ univ) ∧
      IsEssentialAnnulus (ends F ∪ D) (frontier ((κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ ×ˢ univ)) := by
  have := hF.t2Space
  have hcl : IsClosed (κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ :=
    (isOpen_collar hκ hinj hopen).isClosed_compl
  have hfr : IsEssentialAnnulus (ends F ∪ D)
      (frontier ((κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ ×ˢ univ)) := by
    rw [frontier_prod_univ_eq, frontier_collar hκ hinj hopen]
    exact isEssentialAnnulus_union (isClosed_ends F) hD hde
      (isEssentialAnnulus_collar hF hκ hinj hdisc)
  have hpre : IsPreconnected ((κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ ×ˢ (univ : Set I)) := by
    obtain ⟨G, hG, -, hr, -⟩ := exists_injective_compl_collar hκ hinj hopen
    exact hr ▸ (isPreconnected_range hG).prod isPreconnected_univ
  have hpiece : IsIntervalBundlePiece (ends F ∪ D)
      ((κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ ×ˢ univ) := by
    rw [prod_univ]
    refine exists_intervalBundle_over hcl.isCompact
      ((inter_union_distrib_left _ _ _).trans (union_eq_left.2 ?_))
    rintro p ⟨hp, hpD⟩
    obtain ⟨z, hz⟩ := hDκ p hpD
    exact (hp ⟨(z, 0), show ((0 : I) : ℝ) < 1 / 2 by norm_num, hz⟩).elim
  refine ⟨⟨hcl.prod isClosed_univ, ?_, fun x hx => Or.inl ?_, {frontier (_ ×ˢ univ)},
    fun A hA => Finset.mem_singleton.1 hA ▸ hfr, by
      rw [Finset.coe_singleton]
      exact pairwiseDisjoint_singleton _ _, (Finset.set_biUnion_singleton _ fun A => A).symm⟩,
    hpre, hpiece, hfr⟩
  · rw [interior_prod_eq, closure_prod_eq, interior_univ, closure_univ,
      closure_interior_compl_collar hκ hinj hopen]
  · rwa [Subset.antisymm (connectedComponentIn_subset _ _)
      (hpre.subset_connectedComponentIn hx subset_rfl)]

/-- The rest of the product is the outer half of the collar. -/
theorem closure_compl_beside [T2Space F] (hκ : Continuous κ) (hinj : Function.Injective κ) :
    closure ((κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ ×ˢ (univ : Set I))ᶜ =
      (κ '' {q | (q.2 : ℝ) ≤ 1 / 2}) ×ˢ univ := by
  rw [prod_univ, ← preimage_compl, compl_compl, ← prod_univ, closure_prod_eq, closure_univ,
    closure_collar hκ hinj]

/-- Everything off the side can be moved to the part beside the outer half of the collar. -/
theorem isIsotopicInto_beside [CompactSpace F] [T2Space F] (hκ : Continuous κ)
    (hinj : Function.Injective κ) (hopen : IsOpen (κ '' {q | q.2 ≠ 1}))
    (hDκ : ∀ p ∈ D, ∃ z, κ (z, 0) = p.1) {C : Set (F × I)} (hC : IsClosed C)
    (hCκ : ∀ p ∈ C, ∀ z, κ (z, 0) ≠ p.1) :
    IsIsotopicInto (ends F ∪ D) C ((κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ ×ˢ univ) := by
  have hK : IsClosed (Prod.fst '' C) := (hC.isCompact.image continuous_fst).isClosed
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : I))) (hK.isOpen_compl.preimage hκ) (by
      rintro ⟨z, r⟩ ⟨-, rfl⟩ ⟨p, hp, h⟩
      exact hCκ p hp z h.symm)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  have hδ : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨g, hg, hg0, hgκ, hg1⟩ := exists_isotopy_collar hκ hinj hopen
    (δ := ⟨min ε 1, hδ.le, min_le_right _ _⟩) hδ
  have hfix : ∀ t, ∀ p ∈ D, (g t).prodCongr (Homeomorph.refl I) p = p := fun t p hp => by
    obtain ⟨z, hz⟩ := hDκ p hp
    exact Prod.ext (show g t p.1 = p.1 from hz ▸ hgκ t z) rfl
  refine ⟨fun t => (g t).prodCongr (Homeomorph.refl I), (hg.comp (f := fun p : I × (F × I) =>
    (p.1, p.2.1)) (by fun_prop)).prodMk (continuous_snd.comp continuous_snd),
    Homeomorph.ext fun p => Prod.ext (congrArg (fun f : F ≃ₜ F => f p.1) hg0) rfl, fun t => ?_, ?_⟩
  · rw [image_union, image_congr (hfix t), image_id']
    congr 1
    refine Subset.antisymm (image_subset_iff.2 fun p hp => hp) fun p hp =>
      ⟨((g t).symm p.1, p.2), hp, Prod.ext ((g t).apply_symm_apply _) rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨hg1 p.1 ?_, trivial⟩
    rintro ⟨q, hq, hqp⟩
    refine huv (show q ∈ u ×ˢ v from ⟨hu trivial, hεv ?_⟩) ⟨p, hp, hqp.symm⟩
    have hq' : (q.2 : ℝ) < min ε 1 := hq
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_nonneg q.2.2.1]
    exact hq'.trans_le (min_le_left _ _)

/-- **A characteristic submanifold with frontier.**  In a thickened surface with its two ends and a
disc on one side, the characteristic submanifold is the part beside a collar of that side. -/
theorem isCharacteristicSubmanifold_beside [CompactSpace F] [ConnectedSpace F]
    (hP : IsIncompressiblePair (ends F ∪ D)) (hF : IsTopologicalManifold 2 F) (hκ : Continuous κ)
    (hinj : Function.Injective κ) (hopen : IsOpen (κ '' {q | q.2 ≠ 1}))
    (hdisc : ∀ (d : closedBall (0 : ℂ) 1 → F) (ζ : Circle → Circle), Continuous d → Continuous ζ →
      (∀ z, d (Circle.toClosedBall z) = κ (ζ z, ⟨1 / 2, by norm_num⟩)) →
      ∃ Z : closedBall (0 : ℂ) 1 → Circle, Continuous Z ∧ ∀ z, Z (Circle.toClosedBall z) = ζ z)
    (hde : Disjoint (ends F) D) (hDκ : ∀ p ∈ D, ∃ z, κ (z, 0) = p.1)
    (e : ↥D ≃ₜ closedBall (0 : ℂ) 1) :
    IsCharacteristicSubmanifold (ends F ∪ D) ((κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ ×ˢ univ) ∧
      ∀ R, ¬ IsProductRegion (ends F ∪ D) ((κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ ×ˢ univ) R := by
  have := hF.t2Space
  have : CompactSpace ↥D := e.symm.compactSpace
  have hD : IsClosed D := (isCompact_iff_compactSpace.2 this).isClosed
  obtain ⟨hC, hpre, -, c, hc, hcr, -⟩ :=
    isFibredSubmanifold_beside hF hκ hinj hopen hdisc hD hde hDκ
  have hR := not_isProductRegion_of_isPreconnected hP hC (by
    have e1 : {q : Circle × I | (q.2 : ℝ) ≤ 1 / 2} = univ ×ˢ Iic ⟨1 / 2, by norm_num⟩ := by
      ext q
      exact ⟨fun hq => ⟨trivial, hq⟩, fun hq => hq.2⟩
    rw [closure_compl_beside hκ hinj, e1]
    exact ((isPreconnected_univ.prod isPreconnected_Iic).image κ hκ.continuousOn).prod
      isPreconnected_univ) (hcr ▸ isPreconnected_range (hc.continuous.comp (by fun_prop)))
  refine ⟨⟨hP, hC, ⟨isIrredundant_of_isPreconnected hpre, fun R h => (hR R h).elim⟩, fun C' hC' =>
    isIsotopicInto_beside hκ hinj hopen hDκ hC'.1 fun p hp z hz => ?_⟩, hR⟩
  -- fibred submanifolds miss the side
  let T : Set (F × I) := (range fun z => κ (z, 0)) ×ˢ univ
  have hT : T ⊆ boundary 3 (F × I) := by
    have h1 := hF.boundary_prod_unitInterval
    change boundary 3 (F × I) = _ at h1
    rw [h1]
    rintro p ⟨⟨z, hz⟩, -⟩
    exact Or.inl (hz ▸ mem_boundary_collar hκ hinj hopen z)
  have hPD : (ends F ∪ D) \ D = ends F := by
    rw [union_sdiff_right, hde.sdiff_eq_left]
  have hend : ∀ t : I, t = 0 ∨ t = 1 → (κ (1, 0), t) ∈ T ∩ ((ends F ∪ D) \ D) := fun t ht =>
    ⟨⟨⟨1, rfl⟩, trivial⟩, hPD.symm ▸ ht⟩
  refine disjoint_left.1 (disjoint_of_isFibredSubmanifold hC' hT
    ((isPreconnected_range (by fun_prop)).prod isPreconnected_univ) ?_ hD
    (hPD.symm ▸ isClosed_ends F) (fun p hp => ⟨hDκ p hp, trivial⟩) subset_union_right e
    (hend 0 (Or.inl rfl)) (hend 1 (Or.inr rfl)) fun K hK hKc h0 h1 => ?_)
    (⟨⟨z, hz⟩, trivial⟩ : p ∈ T) hp
  · rintro p ⟨⟨hpκ, -⟩, hp | hp⟩
    · refine Or.inr (mem_closure_iff.2 fun O hO hpO => ?_)
      have hdense : Dense {t : I | ¬ (t = 0 ∨ t = 1)} :=
        (dense_univ.sdiff_finite (toFinite {(0 : I), 1})).mono fun t ht h => ht.2 h
      obtain ⟨t, ht, ht'⟩ := hdense.inter_open_nonempty _
        ((hO.sdiff hD).preimage (Continuous.prodMk_right p.1)) ⟨p.2, hpO, disjoint_left.1 hde hp⟩
      exact ⟨(p.1, t), ht.1, hT ⟨hpκ, trivial⟩, fun h => h.elim ht' ht.2⟩
    · exact Or.inl hp
  · have hc : ∀ t : I, IsClosed {p : F × I | p.2 = t} := fun t =>
      isClosed_eq continuous_snd continuous_const
    have hd : K ∩ ({p : F × I | p.2 = 0} ∩ ({p | p.2 = 1} ∪ D)) = ∅ :=
      eq_empty_of_forall_notMem fun q hq => hq.2.2.elim
        (fun h => zero_ne_one ((show q.2 = 0 from hq.2.1).symm.trans h))
        (disjoint_left.1 hde (Or.inl hq.2.1))
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hKc _ _ (hc 0) ((hc 1).union hD)
      (hK.trans (union_assoc _ _ _).subset) hd with h | h
    · exact zero_ne_one (h h1).symm
    · exact (h h0).elim zero_ne_one (disjoint_left.1 hde (Or.inl rfl))

end FurtherTheory
