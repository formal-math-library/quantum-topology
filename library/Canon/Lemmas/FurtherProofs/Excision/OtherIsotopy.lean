/-
The isotopy between the bifolds before and after an excision, seen from the other side.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso
import Canon.Lemmas.FurtherProofs.Excision.FoldedField
import Canon.Lemmas.FurtherProofs.Excision.NonIntegral

/-!
# The isotopy seen from the other side

An isotopy before an excision which is the identity near the tori is carried to the other side of
the excision.

## Main result

* `FarTopology.Excision.TorusExcision.exists_isotopy_symm`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace FarTopology.Excision.TorusExcision

variable {X X' : TwistedLink} (D : TorusExcision X X') {U : Set X.Y}

/-- An open set around the tori gives one around the new tori. -/
theorem isOpen_around (hU : IsOpen U) (hDU : D.tori ⊆ U) :
    IsOpen (D.symm.tori ∪ D.uncut ⁻¹' U) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  by_cases h : y ∈ D.symm.tori
  · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 h
    have h1 (j) : ∀ᶠ q in 𝓝 ((p, 0) : TorusLine), D.collar j q ∈ U :=
      (D.isCollarPair.1 j).1.continuous.continuousAt (hU.mem_nhds (hDU (mem_iUnion.2 ⟨j, p, rfl⟩)))
    refine mem_of_superset ((D.isCollarPair'.1 i).1.isOpenMap.image_mem_nhds
      ((h1 i).and (h1 i.rev))) ?_
    rintro _ ⟨⟨q, s⟩, ⟨h2, h3⟩, rfl⟩
    obtain hs | rfl | hs := lt_trichotomy s 0
    · exact .inr (show D.symm.cut (D.symm.collar i (q, s)) ∈ U from D.symm.cut_neg i q s hs ▸ h2)
    · exact .inl (mem_iUnion.2 ⟨i, q, rfl⟩)
    · exact .inr (show D.symm.cut (D.symm.collar i (q, s)) ∈ U from D.symm.cut_pos i q s hs ▸ h3)
  · exact mem_of_superset ((D.symm.isLocalDiffeomorphAt_cut h).contMDiffAt.continuousAt
      (hU.mem_nhds (hy.resolve_left h))) subset_union_right

open scoped Classical in
/-- A map which is the identity near the tori, seen from the other side. -/
private def other (k : X.Y → X.Y) (y : X'.Y) : X'.Y :=
  if y ∈ D.symm.tori then y else D.cut (k (D.uncut y))

variable {D}

/-- Points which do not move. -/
private theorem other_of_mem {k : X.Y → X.Y} (hk : ∀ p ∈ U, k p = p) {y : X'.Y}
    (hy : y ∈ D.symm.tori ∪ D.uncut ⁻¹' U) : D.other k y = y := by
  by_cases h : y ∈ D.symm.tori
  · exact if_pos h
  · exact (if_neg h).trans ((congrArg D.cut (hk _ (hy.resolve_left h))).trans (D.cut_uncut y h))

private theorem notMem_tori (hDU : D.tori ⊆ U) {k : X.Y ≃ X.Y} (hk : ∀ p ∈ U, k p = p) {p : X.Y}
    (hp : p ∉ D.tori) : k p ∉ D.tori := fun h => hp (k.injective (hk _ (hDU h)) ▸ h)

private theorem other_cut (k : X.Y → X.Y) {p : X.Y} (hp : p ∉ D.tori) :
    D.other k (D.cut p) = D.cut (k p) :=
  (if_neg (D.mapsTo_cut hp)).trans (congrArg (fun q => D.cut (k q)) (D.uncut_cut p hp))

private theorem other_other (hDU : D.tori ⊆ U) {k : X.Y ≃ X.Y} (hk : ∀ p ∈ U, k p = p) (y : X'.Y) :
    D.other k.symm (D.other k y) = y := by
  by_cases h : y ∈ D.symm.tori
  · rw [other_of_mem hk (.inl h), other, if_pos h]
  · rw [← D.cut_uncut y h, other_cut k (D.mapsTo_uncut h),
      other_cut _ (notMem_tori hDU hk (D.mapsTo_uncut h)), k.symm_apply_apply]

private theorem contMDiff_other (hU : IsOpen U) (hDU : D.tori ⊆ U) {k : ℝ → X.Y ≃ X.Y}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.Y => k q.1 q.2)
    (hkU : ∀ t, ∀ p ∈ U, k t p = p) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X'.Y => D.other (k q.1) q.2 := by
  rintro ⟨t, y⟩
  by_cases h : y ∈ D.symm.tori
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd ((D.isOpen_around hU hDU).mem_nhds (.inl h))] with q hq
      using other_of_mem (hkU q.1) hq
  · have h1 := notMem_tori hDU (hkU t) (D.mapsTo_uncut h)
    refine ((D.isLocalDiffeomorphAt_cut h1).contMDiffAt.comp (t, y) ((hk _).comp (t, y)
      (contMDiffAt_fst.prodMk ((D.symm.isLocalDiffeomorphAt_cut h).contMDiffAt.comp (t, y)
        contMDiffAt_snd)))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd ((isClosed_tori D.symm).isOpen_compl.mem_nhds h)] with q hq
      using if_neg hq

/-- **The isotopy on the other side** of an excision. -/
theorem exists_isotopy_symm (D : TorusExcision X X') {A : BifoldAtlas 3 (𝓡 3) X.Y X.link}
    {A' : BifoldAtlas 3 (𝓡 3) X'.Y X'.link} {h : ℝ → X.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Y} {U : Set X.Y}
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.Y => h q.1 q.2) (hU : IsOpen U)
    (hDU : D.tori ⊆ U) (hp : ∀ t, ∀ p ∈ X.link ∪ X.curve ∪ U, h t p = p)
    (h0 : ∀ t ≤ 0, ∀ p, h t p = p) (h1 : ∀ t, 1 ≤ t → h t = h 1)
    (hD : ∀ y ∉ D.symm.tori, A'.IsIsoAt A (fun y => h 1 (D.uncut y)) y) :
    ∃ (h' : ℝ → X'.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.Y) (U' : Set X'.Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × X'.Y => h' q.1 q.2) ∧
        IsOpen U' ∧ D.symm.tori ⊆ U' ∧ (∀ t, ∀ p ∈ X'.link ∪ X'.curve ∪ U', h' t p = p) ∧
        (∀ t ≤ 0, ∀ p, h' t p = p) ∧ (∀ t, 1 ≤ t → h' t = h' 1) ∧
        (∀ y ∉ D.tori, A.IsIsoAt A' (fun y => h' 1 (D.symm.uncut y)) y) ∧
        ∀ t, ∀ y ∉ D.tori, h' t (D.cut (h t y)) = D.cut y := by
  have hs {t} {p} (h2 : h t p = p) : (h t).symm p = p := (h t).symm_apply_eq.2 h2.symm
  have hU1 (t) (p) (h2 : p ∈ U) : h t p = p := hp t p (.inr h2)
  have hU2 (t) (p) (h2 : p ∈ U) : (h t).symm p = p := hs (hU1 t p h2)
  have k1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X'.Y => D.other (h q.1).symm q.2 :=
    contMDiff_other hU hDU (k := fun t => (h t).symm.toEquiv)
      (fun q => Manifold.contMDiffAt_symm_family hh BoundarylessManifold.isInteriorPoint) hU2
  have k2 := contMDiff_other hU hDU (k := fun t => (h t).toEquiv) hh hU1
  let h' (t : ℝ) : X'.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.Y :=
    { toFun := D.other (h t).symm
      invFun := D.other (h t)
      left_inv := other_other hDU (k := (h t).symm.toEquiv) (hU2 t)
      right_inv := other_other hDU (k := (h t).toEquiv) (hU1 t)
      contMDiff_toFun := k1.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := k2.comp (contMDiff_const.prodMk contMDiff_id) }
  have h2 (t) {y} (hy : y ∉ D.tori) : h' t (D.cut (h t y)) = D.cut y :=
    (other_cut _ (notMem_tori hDU (k := (h t).toEquiv) (hU1 t) hy)).trans
      (congrArg D.cut ((h t).symm_apply_apply y))
  refine ⟨h', D.symm.tori ∪ D.uncut ⁻¹' U, k1, D.isOpen_around hU hDU, subset_union_left,
    fun t p hp' => other_of_mem (U := X.link ∪ X.curve ∪ U) (fun q hq => hs (hp t q hq)) ?_,
    fun t ht p => other_of_mem (U := univ) (fun q _ => hs (h0 t ht q)) (.inr trivial),
    fun t ht => Diffeomorph.ext fun p => ?_, fun y hy => ?_, fun t y hy => h2 t hy⟩
  · by_cases h3 : p ∈ D.symm.tori
    · exact .inl h3
    · exact .inr (hp'.imp (Or.imp (cut_mem_link_iff D.symm h3).2 (D.symm.cut_mem_curve_iff p h3).2)
        fun h4 => h4.resolve_left h3)
  · show D.other (h t).symm p = D.other (h 1).symm p
    rw [h1 t ht]
  · have h3 : (h 1).symm y ∉ D.tori := notMem_tori hDU (k := (h 1).symm.toEquiv) (hU2 1) hy
    have h4 := (hD _ (D.mapsTo_cut h3)).symm (g := fun y => h' 1 (D.cut y)) (by
      filter_upwards [(isClosed_tori D.symm).isOpen_compl.mem_nhds (D.mapsTo_cut h3)] with q hq
        using (h2 1 (D.mapsTo_uncut hq)).trans (D.cut_uncut q hq))
    rwa [D.uncut_cut _ h3, (h 1).apply_symm_apply] at h4

end FarTopology.Excision.TorusExcision
