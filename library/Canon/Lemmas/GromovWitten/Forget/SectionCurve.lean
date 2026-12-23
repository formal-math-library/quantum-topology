/-
Stable curves with a three-pointed sphere glued on at a mark.
-/
import Canon.Lemmas.GromovWitten.Hodge.GlueLimit
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.ThreePoints
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionPattern
import Canon.Lemmas.StableMappingClass.Recon.Pinching.MovingPoint

/-!
# The curves on a section

The section `σ_i` of the map that forgets the last mark glues a three-pointed sphere on at the mark
`i`.  The curve is the stabilisation of the glued one, and isomorphisms of curves extend to the
glued ones.

## Main results

* `StableMappingClass.Moduli.IsStabilisationMap.exists_isGluingBy`: a curve whose last mark lies
  with the mark `i` on a contracted sphere is glued from its stabilisation and this sphere.
* `GromovWitten.exists_isStabilisationMap_moduliSection`: the curves on a section.
* `GromovWitten.exists_isNodalIso_of_stabilisation`: their isomorphisms.
-/

open Filter Function Set Topology StableMappingClass.Moduli StableMappingClass.Recon RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g m : ℕ} {C' : StableNodalCurve g (m + 2)} {C : StableNodalCurve g (m + 1)}
  {i₀ : C.carrier → C'.carrier} {i : Fin (m + 1)}

/-- **A curve on a section is glued** from its stabilisation and a three-pointed sphere. -/
theorem _root_.StableMappingClass.Moduli.IsStabilisationMap.exists_isGluingBy
    (H : IsStabilisationMap C' C i₀)
    (hi : C'.mark i.castSucc ∈ connectedComponent (C'.mark (Fin.last (m + 1))))
    (hl : C'.mark (Fin.last (m + 1)) ∉ range i₀) :
    ∃ (T : StableNodalCurve 0 3) (j : ∀ b, (twoPieces C T b).carrier → C'.carrier),
      j false = i₀ ∧ IsGluingBy C' (twoPieces C T) {s(⟨false, i⟩, ⟨true, (2 : Fin 3)⟩)}
        (sectionLeg i) j := by
  obtain ⟨hφd, hφ, ⟨hsurj, -⟩ | ⟨P, rfl, hgK, hcard, hr, hn, hm⟩⟩ := H
  · exact absurd (hsurj _) hl
  set K := connectedComponent (C'.mark (Fin.last (m + 1))) with hK
  have hKc : IsClopen K := isClopen_component C' _
  have hout : ∀ x, i₀ x ∉ K := fun x => (Set.ext_iff.1 hr _).1 (mem_range_self x)
  obtain ⟨r, hrK, har⟩ := ((hm i).resolve_left fun h => h.1 hi).2
  have hrb : r ∈ C'.branchSet := mem_branchSet_iff.2 ⟨_, har, Sym2.mem_mk_right _ _⟩
  have hall : ({C'.mark i.castSucc, C'.mark (Fin.last (m + 1)), r} : Set C'.carrier) =
      (range C'.mark ∪ C'.branchSet) ∩ K := by
    refine eq_of_subset_of_ncard_le ?_ ?_
      (((finite_range _).union (finite_branchSet _)).inter_of_left _)
    · rintro y (rfl | rfl | rfl)
      exacts [⟨Or.inl ⟨_, rfl⟩, hi⟩, ⟨Or.inl ⟨_, rfl⟩, mem_connectedComponent⟩,
        ⟨Or.inr hrb, hrK⟩]
    · rw [hcard, ncard_insert_of_notMem, ncard_pair]
      · exact fun he => mark_notMem_branchSet C' _ (he ▸ hrb)
      · rintro (he | he)
        exacts [(Fin.castSucc_lt_last _).ne (C'.injective_mark he),
          mark_notMem_branchSet C' _ (he ▸ hrb)]
  have honly : ∀ p ∈ C'.branchSet, p ∈ K → p = r := fun p hp hpK => by
    rcases hall.symm.subset ⟨Or.inr hp, hpK⟩ with rfl | rfl | rfl
    exacts [absurd hp (mark_notMem_branchSet C' _), absurd hp (mark_notMem_branchSet C' _), rfl]
  have hnew : Sym2.map i₀ '' C.nodePairs = {z ∈ C'.nodePairs | ∀ p ∈ z, p ∉ K} := by
    refine hn.trans (union_eq_left.2 ?_)
    rintro z ⟨x, y, p, q', hp, hq, hpq, -, -, hxp, hyq, -⟩
    exact absurd ((honly p (mem_branchSet_iff.2 ⟨_, hxp, Sym2.mem_mk_right _ _⟩) hp).trans
      (honly q' (mem_branchSet_iff.2 ⟨_, hyq, Sym2.mem_mk_right _ _⟩) hq).symm) hpq
  have hAj : ∀ l, l ≠ i → i₀ (C.mark l) = C'.mark l.castSucc := fun l hl => by
    obtain ⟨-, he⟩ | ⟨hlK, -⟩ := hm l
    · exact he
    · rcases hall.symm.subset ⟨Or.inl ⟨_, rfl⟩, hlK⟩ with he | he | he
      · exact absurd (Fin.castSucc_injective _ (C'.injective_mark he)) hl
      · exact absurd (C'.injective_mark he) (Fin.castSucc_lt_last l).ne
      · exact absurd (he ▸ hrb) (mark_notMem_branchSet C' _)
  -- the sphere
  let U : TopologicalSpace.Opens C'.carrier := ⟨K, hKc.isOpen⟩
  have : CompactSpace U :=
    have := C'.compactSpace
    isCompact_iff_compactSpace.1 hKc.isClosed.isCompact
  have : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  let mU : Fin 3 → U := ![⟨_, hi⟩, ⟨_, mem_connectedComponent⟩, ⟨r, hrK⟩]
  have hmU : Injective mU := by
    have h01 : C'.mark i.castSucc ≠ C'.mark (Fin.last (m + 1)) := fun he =>
      (Fin.castSucc_lt_last i).ne (C'.injective_mark he)
    have h2 : ∀ l, C'.mark l ≠ r := fun l he => mark_notMem_branchSet C' l (he ▸ hrb)
    intro u v huv
    have := congrArg Subtype.val huv
    fin_cases u <;> fin_cases v
    exacts [rfl, absurd this h01, absurd this (h2 _), absurd this.symm h01, rfl,
      absurd this (h2 _), absurd this.symm (h2 _), absurd this.symm (h2 _), rfl]
  obtain ⟨hsU, hcU⟩ := sum_genus_of_connected (X := U)
  obtain ⟨T, t, htP, htm⟩ := exists_stableNodalCurve (g := 0) (n := 3) (X := U) ∅ finite_empty
    (fun z hz => hz.elim) (fun z hz => hz.elim) mU hmU (fun _ z hz => hz.elim)
    (fun F hF _ x y => PreconnectedSpace.constant inferInstance hF)
    (by rw [hsU, hcU, show Surface.genus U = 0 from hgK, ncard_empty])
    (fun x => by
      rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ]
      simp only [mem_empty_iff_false, false_and, exists_false, ofPred_false, union_empty]
      rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hmU, Nat.card_fin]
      omega)
  have hval : IsOpenEmbedding (Subtype.val : U → C'.carrier) := U.isOpen.isOpenEmbedding_subtypeVal
  have hTm : ∀ l, (t.toEquiv.symm (T.mark l) : C'.carrier) = mU l := fun l => by
    rw [htm, t.toEquiv.symm_apply_apply]
  let j : ∀ b, (twoPieces C T b).carrier → C'.carrier
    | false => i₀
    | true => fun x => (t.toEquiv.symm x : C'.carrier)
  refine ⟨T, j, rfl, ⟨⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · rintro (_ | _)
    exacts [hφd, ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero).comp
      t.mdifferentiable_invFun]
  · rintro (_ | _)
    exacts [hφ, hval.comp (biholHomeomorph t).symm.isOpenEmbedding]
  · rintro ⟨_ | _, x⟩ ⟨_ | _, y⟩ hxy
    · exact congrArg (Sigma.mk false) (hφ.injective hxy)
    · exact absurd ((show i₀ x = (t.toEquiv.symm y : C'.carrier) from hxy) ▸
        (t.toEquiv.symm y).2) (hout x)
    · exact absurd ((show (t.toEquiv.symm x : C'.carrier) = i₀ y from hxy) ▸
        (t.toEquiv.symm x).2) (hout y)
    · exact congrArg (Sigma.mk true) (t.toEquiv.symm.injective (Subtype.ext hxy))
  · intro z
    by_cases hz : z ∈ K
    · exact ⟨⟨true, t.toEquiv ⟨z, hz⟩⟩, congrArg Subtype.val (t.toEquiv.symm_apply_apply _)⟩
    · obtain ⟨x, rfl⟩ : z ∈ range i₀ := (Set.ext_iff.1 hr z).2 hz
      exact ⟨⟨false, x⟩, rfl⟩
  · have hT : T.nodePairs = ∅ := by rw [← htP, image_empty]
    have hU : ⋃ b, Sym2.map (j b) '' (twoPieces C T b).nodePairs =
        Sym2.map i₀ '' C.nodePairs := by
      refine Subset.antisymm (iUnion_subset ?_) (subset_iUnion_of_subset false subset_rfl)
      rintro (_ | _)
      · exact subset_rfl
      · change Sym2.map _ '' T.nodePairs ⊆ _
        rw [hT, image_empty]
        exact empty_subset _
    have hr2 : j true (T.mark (2 : Fin 3)) = r := hTm 2
    rw [hU, hnew, image_singleton]
    change _ = _ ∪ {s(i₀ (C.mark i), j true (T.mark (2 : Fin 3)))}
    rw [hr2]
    refine Subset.antisymm (fun z hz => ?_) ?_
    · by_cases hzK : ∀ p ∈ z, p ∉ K
      · exact Or.inl ⟨hz, hzK⟩
      push Not at hzK
      obtain ⟨p, hpz, hpK⟩ := hzK
      obtain rfl := honly p (mem_branchSet_iff.2 ⟨z, hz, hpz⟩) hpK
      exact Or.inr (eq_of_mem_nodePairs hz har hpz (Sym2.mem_mk_right _ _))
    · rintro z (hz | rfl)
      exacts [hz.1, har]
  · rintro ⟨_ | _, l⟩
    · rcases eq_or_ne l i with rfl | hl
      · exact Or.inr ⟨_, rfl, Sym2.mem_mk_left _ _⟩
      · refine Or.inl ⟨l.castSucc, ?_⟩
        rw [sectionLeg, update_of_ne ((Fin.castSucc_injective _).ne hl), Fin.snoc_castSucc]
    · change Fin 3 at l
      fin_cases l
      · exact Or.inl ⟨i.castSucc, update_self ..⟩
      · exact Or.inl ⟨Fin.last (m + 1), by
          rw [sectionLeg, update_of_ne (Fin.castSucc_lt_last i).ne', Fin.snoc_last]; rfl⟩
      · exact Or.inr ⟨_, rfl, Sym2.mem_mk_right _ _⟩
  · intro l
    induction l using Fin.lastCases with
    | last =>
      rw [sectionLeg, update_of_ne (Fin.castSucc_lt_last i).ne', Fin.snoc_last]
      exact (hTm 1).symm
    | cast l =>
      rcases eq_or_ne l i with rfl | hl
      · rw [sectionLeg, update_self]
        exact (hTm 0).symm
      · rw [sectionLeg, update_of_ne ((Fin.castSucc_injective _).ne hl), Fin.snoc_castSucc]
        exact (hAj l hl).symm

/-- An isomorphism followed by a stabilisation map is a stabilisation map. -/
theorem _root_.StableMappingClass.Moduli.IsStabilisationMap.comp_isNodalIso {n : ℕ}
    {C' : StableNodalCurve g (n + 1)} {C D : StableNodalCurve g n} {j : D.carrier → C'.carrier}
    (hj : IsStabilisationMap C' D j) {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e) :
    IsStabilisationMap C' C (j ∘ e.toEquiv) := by
  have hn : Sym2.map (j ∘ e.toEquiv) '' C.nodePairs = Sym2.map j '' D.nodePairs := by
    rw [← he.1, ← image_comp]
    exact image_congr fun z _ => (Sym2.map_map _).symm
  have hm : ∀ l, (j ∘ e.toEquiv) (C.mark l) = j (D.mark l) := fun l => congrArg j (he.2 l).symm
  refine ⟨hj.1.comp e.mdifferentiable_toFun, hj.2.1.comp (biholHomeomorph e).isOpenEmbedding, ?_⟩
  simp only [hn, hm, e.toEquiv.surjective.range_comp]
  exact hj.2.2.imp_left fun h => ⟨h.1.comp e.toEquiv.surjective, h.2⟩

/-- **Isomorphisms extend** to the curves with a sphere glued on. -/
theorem exists_isNodalIso_of_stabilisation {D' : StableNodalCurve g (m + 2)}
    {D : StableNodalCurve g (m + 1)} {j₀ : D.carrier → D'.carrier}
    (hC : IsStabilisationMap C' C i₀)
    (hi : C'.mark i.castSucc ∈ connectedComponent (C'.mark (Fin.last (m + 1))))
    (hl : C'.mark (Fin.last (m + 1)) ∉ range i₀) (hD : IsStabilisationMap D' D j₀)
    (hi' : D'.mark i.castSucc ∈ connectedComponent (D'.mark (Fin.last (m + 1))))
    (hl' : D'.mark (Fin.last (m + 1)) ∉ range j₀) {e : Biholomorph C.carrier D.carrier}
    (he : IsNodalIso C D e) :
    ∃ f, IsNodalIso C' D' f ∧ ∀ x, f.toEquiv (i₀ x) = j₀ (e.toEquiv x) := by
  obtain ⟨T, J, rfl, hG⟩ := hC.exists_isGluingBy hi hl
  obtain ⟨S, K, rfl, hH⟩ := hD.exists_isGluingBy hi' hl'
  have := subsingleton_moduli_zero_three
  obtain ⟨t, ht⟩ := mk_eq_mk_iff.1 (Subsingleton.elim (StableNodalCurve.Moduli.mk T)
    (StableNodalCurve.Moduli.mk S))
  let φ : ∀ b, Biholomorph (twoPieces C T b).carrier (twoPieces D S b).carrier
    | false => e
    | true => t
  have hφ : ∀ b, IsNodalIso _ _ (φ b) := by
    rintro (_ | _)
    exacts [he, ht]
  obtain ⟨H, hH, hHi⟩ := exists_isNodalIso_of_gluingMaps
    (fun v => ⟨hG.mdifferentiable v, hG.isOpenEmbedding v⟩) hG.bijective hG.nodePairs_eq hG.mark_eq
    (fun v => ⟨hH.mdifferentiable v, hH.isOpenEmbedding v⟩) hH.bijective hH.nodePairs_eq hH.mark_eq
    (Equiv.refl _) φ id (fun v => (hφ v).1)
    (fun p => Sigma.ext rfl (heq_of_eq ((hφ p.1).2 p.2))) (by rw [Sym2.map_id, image_id])
    fun _ => rfl
  exact ⟨H, hH, hHi false⟩

/-- **The curve on the section** over a given curve. -/
theorem exists_isStabilisationMap_moduliSection (hg : 2 < 2 * g + (m + 1)) (i : Fin (m + 1))
    (q : StableNodalCurve.Moduli 0 3) (C : StableNodalCurve g (m + 1)) :
    ∃ (C' : StableNodalCurve g (m + 2)) (i₀ : C.carrier → C'.carrier),
      StableNodalCurve.Moduli.mk C' = moduliSection g i q (StableNodalCurve.Moduli.mk C) ∧
        IsStabilisationMap C' C i₀ ∧
        C'.mark i.castSucc ∈ connectedComponent (C'.mark (Fin.last (m + 1))) ∧
        C'.mark (Fin.last (m + 1)) ∉ range i₀ := by
  obtain ⟨C', hC'⟩ := exists_mk_eq (moduliSection g i q (StableNodalCurve.Moduli.mk C))
  obtain ⟨A, j, hj⟩ := exists_isStabilisation hg C'
  obtain ⟨e, he⟩ := mk_eq_mk_iff.1 ((forgetClass_moduliSection hg i q _).symm.trans
    ((congrArg (forgetClass hg) hC'.symm).trans (forgetClass_eq hg ⟨j, hj⟩)))
  obtain ⟨hi, hg0, hcard⟩ := (mk_mem_range_moduliSection_iff hg i q C').1 ⟨_, hC'.symm⟩
  refine ⟨C', _, hC', IsStabilisationMap.comp_isNodalIso hj he, hi, ?_⟩
  rw [e.toEquiv.surjective.range_comp]
  obtain ⟨-, hj, ⟨hs, hn, hm⟩ | ⟨P, rfl, -, -, hr, -⟩⟩ := hj
  · refine absurd ?_ (not_contracted_of_surjective hj hs hn hm hg0)
    rw [← hcard]
    congr 3
    exact Set.ext fun y => mem_branchSet_iff
  · rw [hr]
    exact not_not.2 mem_connectedComponent

end GromovWitten
