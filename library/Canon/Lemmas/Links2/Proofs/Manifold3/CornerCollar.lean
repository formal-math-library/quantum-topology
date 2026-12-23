import Canon.Bridge.Proofs.Manifold3.CornerCollar

/-!
# A collar of a surface in the boundary that ends at a corner

Let the boundary of a compact 3-manifold consist of two surfaces which meet in their common
boundary. Then each of them has a collar in the manifold, an open product neighbourhood with the
surface as one end.

## Main results

* `Published2.Links.Manifold3.exists_corner_collar`
-/

open Set Filter Topology

namespace Published2.Links.Manifold3

open _root_.Manifold3 _root_.Manifold3.CornerBend

/-- Each of two surfaces that make up the boundary of a compact 3-manifold and meet in their common
boundary has a collar in the manifold. -/
theorem exists_corner_collar {X : Type*} [TopologicalSpace X] [CompactSpace X] {P Q : Set X}
    (hX : TopManifold.IsTopologicalManifold 3 X)
    (hXb : ∀ x, x ∈ TopManifold.boundary 3 X ↔ x ∈ P ∪ Q) (hPcl : IsClosed P) (hQcl : IsClosed Q)
    (hP : TopManifold.IsTopologicalManifold 2 P)
    (hPb : ∀ x : P, x ∈ TopManifold.boundary 2 P ↔ x ∈ {G : P | G.1 ∈ Q})
    (hQ : TopManifold.IsTopologicalManifold 2 Q)
    (hQb : ∀ x : Q, x ∈ TopManifold.boundary 2 Q ↔ x ∈ {G : Q | G.1 ∈ P}) :
    ∃ H : P × Ico (0 : ℝ) (1 / 4) → X, IsOpenEmbedding H ∧
      ∀ s : P, H (s, ⟨0, by norm_num⟩) = s := by
  classical
  have : T2Space X := hX.2.1
  have := isCompact_iff_compactSpace.1 hPcl.isCompact
  have := isCompact_iff_compactSpace.1 hQcl.isCompact
  -- the three collars
  obtain ⟨c, hc, hc₀, hcb⟩ :=
    exists_boundary_collar hX hXb
  obtain ⟨cS, hcS, hcS₀, hcSb⟩ := exists_boundary_collar hP hPb
  obtain ⟨cT, hcT, hcT₀, hcTb⟩ := exists_boundary_collar hQ hQb
  let Edge := {G : P | G.1 ∈ Q}
  have : CompactSpace Edge := isCompact_iff_compactSpace.1
    ((hQcl.preimage continuous_subtype_val).isCompact)
  let aT : Edge × Ico (0 : ℝ) 1 → Q := fun q => cT (⟨⟨q.1.1.1, q.1.2⟩, q.1.1.2⟩, q.2)
  have haT : IsOpenEmbedding aT := hcT.comp (IsOpenEmbedding.prodMap
    (Homeomorph.isOpenEmbedding
      { toFun := fun b : Edge =>
          (⟨⟨b.1.1, b.2⟩, b.1.2⟩ : {G : Q | G.1 ∈ P})
        invFun := fun b => ⟨⟨b.1.1, b.2⟩, b.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }) IsOpenEmbedding.id)
  have haT₀ : ∀ b : Edge, (aT (b, ⟨0, by simp⟩) : X) = b.1.1 := fun b =>
    congrArg Subtype.val (hcT₀ ⟨⟨b.1.1, b.2⟩, b.1.2⟩)
  have haTb : ∀ q, (aT q : X) ∈ P → (q.2 : ℝ) = 0 := fun q hq => hcTb _ hq
  -- the edge coordinates in the part over the surface
  let φ := hcS.isEmbedding.toHomeomorph
  let K : Set (P) := cS '' {q | (q.2 : ℝ) ≤ 3 / 4}
  have hKcl : IsClosed K := by
    have hcomp : IsCompact ({q : Edge × Ico (0 : ℝ) 1 | (q.2 : ℝ) ≤ 3 / 4}) := by
      have : {q : Edge × Ico (0 : ℝ) 1 | (q.2 : ℝ) ≤ 3 / 4} =
          (univ : Set Edge) ×ˢ {r : Ico (0 : ℝ) 1 | (r : ℝ) ≤ 3 / 4} := by ext; simp
      rw [this]
      refine isCompact_univ.prod (IsEmbedding.subtypeVal.isCompact_iff.2 ?_)
      have hi : Subtype.val '' {r : Ico (0 : ℝ) 1 | (r : ℝ) ≤ 3 / 4} = Icc 0 (3 / 4) := by
        ext r
        exact ⟨fun ⟨u, hu, h⟩ => h ▸ ⟨u.2.1, hu⟩,
          fun h => ⟨⟨r, h.1, by linarith [h.2]⟩, h.2, rfl⟩⟩
      rw [hi]
      exact isCompact_Icc
    exact (hcomp.image hcS.continuous).isClosed
  -- the boundary of the space of sides in the coordinates of the edge
  let Bd := ↥(P ∪ Q)
  have h78 : (0 : ℝ) ≤ 7 / 8 := by norm_num
  let clamp : ℝ → Ico (0 : ℝ) 1 := fun x =>
    ⟨(projIcc 0 (7 / 8) h78 x : ℝ), (projIcc 0 (7 / 8) h78 x).2.1,
      (projIcc 0 (7 / 8) h78 x).2.2.trans_lt (by norm_num)⟩
  have hclampc : Continuous clamp :=
    (continuous_subtype_val.comp continuous_projIcc).subtype_mk _
  have hclamp0 : ∀ {x : ℝ}, x ≤ 0 → clamp x = ⟨0, by simp⟩ := fun {x} hx => by
    refine Subtype.ext ?_
    show ((projIcc 0 (7 / 8) h78 x : Icc (0 : ℝ) (7 / 8)) : ℝ) = 0
    rw [projIcc_of_le_left h78 hx]
  have hclampid : ∀ {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 7 / 8), (clamp x : ℝ) = x := fun {x} h0 h1 => by
    show ((projIcc 0 (7 / 8) h78 x : Icc (0 : ℝ) (7 / 8)) : ℝ) = x
    rw [projIcc_of_mem h78 ⟨h0, h1⟩]
  let edge : Edge × ℝ → Bd := fun q =>
    if 0 ≤ q.2 then ⟨(cS (q.1, clamp q.2)).1, Or.inl (cS _).2⟩
    else ⟨(aT (q.1, clamp (-q.2))).1, Or.inr (aT _).2⟩
  have hedge : Continuous edge := by
    refine continuous_if_le continuous_const continuous_snd ?_ ?_ fun q hq => Subtype.ext ?_
    · exact (((continuous_subtype_val.comp hcS.continuous).comp
        (continuous_fst.prodMk (hclampc.comp continuous_snd))).subtype_mk _).continuousOn
    · exact (((continuous_subtype_val.comp haT.continuous).comp
        (continuous_fst.prodMk (hclampc.comp continuous_snd.neg))).subtype_mk _).continuousOn
    · show (cS (q.1, clamp q.2)).1 = (aT (q.1, clamp (-q.2))).1
      rw [hclamp0 hq.symm.le, hclamp0 (by linarith), hcS₀, haT₀]
  -- the collar in coordinates
  have hφ : ∀ q, φ.symm ⟨cS q, mem_range_self q⟩ = q := fun q =>
    φ.injective (by rw [φ.apply_symm_apply]; rfl)
  have hKdef : ∀ q, cS q ∈ K ↔ (q.2 : ℝ) ≤ 3 / 4 := fun q =>
    hcS.injective.mem_set_image
  let D := P × Icc (0 : ℝ) (1 / 4)
  let bent : D → Bd × Ico (0 : ℝ) 1 := fun q =>
    if h : q.1 ∈ K then
      let p := φ.symm ⟨q.1, image_subset_range _ _ h⟩
      (edge (p.1, bend p.2 q.2), ⟨min (p.2 : ℝ) q.2, le_min p.2.2.1 q.2.2.1,
        (min_le_right _ _).trans_lt (q.2.2.2.trans_lt (by norm_num))⟩)
    else (⟨q.1.1, Or.inl q.1.2⟩, ⟨q.2, q.2.2.1, q.2.2.2.trans_lt (by norm_num)⟩)
  have hbent_mem : ∀ (p : Edge × Ico (0 : ℝ) 1) (t : Icc (0 : ℝ) (1 / 4)), (p.2 : ℝ) ≤ 3 / 4 →
      bent (cS p, t) = (edge (p.1, bend p.2 t), ⟨min (p.2 : ℝ) t, le_min p.2.2.1 t.2.1,
        (min_le_right _ _).trans_lt (t.2.2.trans_lt (by norm_num))⟩) := fun p t hp => by
    simp only [bent, (hKdef p).2 hp, dif_pos, hφ]
  have hbent_out : ∀ (s : P) (t : Icc (0 : ℝ) (1 / 4)), s ∉ K →
      bent (s, t) = (⟨s.1, Or.inl s.2⟩, ⟨t, t.2.1, t.2.2.trans_lt (by norm_num)⟩) :=
    fun s t hs => by
    simp only [bent, hs, dif_neg, not_false_iff]
  have hbent : Continuous bent := by
    refine continuousOn_univ.1 ?_
    have hcov : (univ : Set D) = (Prod.fst ⁻¹' K) ∪ closure (Prod.fst ⁻¹' Kᶜ) :=
      (eq_univ_of_forall fun q => (em (q.1 ∈ K)).imp id fun h => subset_closure h).symm
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hKcl.preimage continuous_fst) isClosed_closure
    · rw [continuousOn_iff_continuous_domRestrict]
      have hp : Continuous fun q : Prod.fst ⁻¹' K =>
          φ.symm ⟨(q.1 : D).1, image_subset_range _ _ q.2⟩ :=
        φ.symm.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
      have hr : Continuous fun q : Prod.fst ⁻¹' K =>
          ((φ.symm ⟨(q.1 : D).1, image_subset_range _ _ q.2⟩).2 : ℝ) :=
        continuous_subtype_val.comp hp.snd
      have ht : Continuous fun q : Prod.fst ⁻¹' K => ((q.1 : D).2 : ℝ) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      refine (Continuous.prodMk (hedge.comp (hp.fst.prodMk (continuous_bend.comp (hr.prodMk ht))))
        ((hr.min ht).subtype_mk fun q => ⟨le_min (φ.symm _).2.2.1 q.1.2.2.1,
          (min_le_right _ _).trans_lt (q.1.2.2.2.trans_lt (by norm_num))⟩)).congr fun q => ?_
      simp only [Set.domRestrict_apply, bent, show (q.1 : D).1 ∈ K from q.2, dif_pos]
      rfl
    · refine ((((continuous_subtype_val.comp continuous_fst).subtype_mk fun q : D =>
        Or.inl q.1.2).prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk fun q : D =>
          ⟨q.2.2.1, q.2.2.2.trans_lt (by norm_num)⟩))).continuousOn.congr fun q hq => ?_
      by_cases hK : q.1 ∈ K
      · obtain ⟨p, hp, hpq⟩ := hK
        have hp34 : (p.2 : ℝ) = 3 / 4 := by
          refine le_antisymm hp (not_lt.1 fun hlt => ?_)
          have hopen : IsOpen (Prod.fst ⁻¹' (cS '' {u | (u.2 : ℝ) < 3 / 4}) : Set D) :=
            (hcS.isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_snd)
              continuous_const)).preimage continuous_fst
          obtain ⟨x, ⟨u, hu, hux⟩, hx⟩ :=
            mem_closure_iff.1 hq _ hopen ⟨p, hlt, hpq⟩
          exact hx ⟨u, (show (u.2 : ℝ) ≤ 3 / 4 from le_of_lt hu), hux⟩
        have hq' : q = (cS p, q.2) := Prod.ext hpq.symm rfl
        rw [hq', hbent_mem p q.2 hp]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show (edge (p.1, bend p.2 q.2)).1 = (cS p).1
          rw [hp34, bend, weight_of_ge le_rfl, mul_zero, sub_zero]
          simp only [edge, show (0 : ℝ) ≤ 3 / 4 by norm_num, if_true]
          rw [show clamp (3 / 4) = p.2 from
            Subtype.ext ((hclampid (by norm_num) (by norm_num)).trans hp34.symm)]
        · show min (p.2 : ℝ) q.2 = q.2
          exact min_eq_right (by linarith [q.2.2.2])
      · exact hbent_out q.1 q.2 hK
  -- the coordinates on the two parts of the boundary
  have hnn : ∀ (b : Edge) {x : ℝ}, 0 ≤ x →
      edge (b, x) = ⟨(cS (b, clamp x)).1, Or.inl (cS _).2⟩ := fun b x hx => by
    simp [edge, hx]
  have hneg : ∀ (b : Edge) {x : ℝ}, x < 0 →
      edge (b, x) = ⟨(aT (b, clamp (-x))).1, Or.inr (aT _).2⟩ := fun b x hx => by
    simp [edge, hx.not_ge]
  have hedge_surface : ∀ (b : Edge) {x : ℝ}, x ≤ 3 / 4 → -(1 / 4) ≤ x →
      (edge (b, x)).1 ∈ P → 0 ≤ x := fun b x hx hx' h => by
    by_contra hlt
    rw [hneg b (not_le.1 hlt)] at h
    have := haTb _ h
    rw [hclampid (by linarith) (by linarith)] at this
    linarith [not_le.1 hlt]
  have hedge_inj : ∀ (b b' : Edge) {x x' : ℝ}, x ∈ Icc (-(1 / 4) : ℝ) (3 / 4) →
      x' ∈ Icc (-(1 / 4) : ℝ) (3 / 4) → edge (b, x) = edge (b', x') → b = b' ∧ x = x' := by
    intro b b' x x' hx hx' h
    rcases le_or_gt 0 x with h0 | h0 <;> rcases le_or_gt 0 x' with h0' | h0'
    · rw [hnn b h0, hnn b' h0'] at h
      obtain ⟨h1, h2⟩ :=
        Prod.ext_iff.1 (hcS.injective (Subtype.ext (congrArg (fun z : Bd => z.1) h :)))
      refine ⟨h1, ?_⟩
      rw [← hclampid h0 (by linarith [hx.2]), ← hclampid h0' (by linarith [hx'.2])]
      exact congrArg Subtype.val h2
    · have h' := hedge_surface b' hx'.2 hx'.1 (h ▸ hnn b h0 ▸ (cS _).2)
      linarith
    · have h' := hedge_surface b hx.2 hx.1 (h.symm ▸ hnn b' h0' ▸ (cS _).2)
      linarith
    · rw [hneg b h0, hneg b' h0'] at h
      obtain ⟨h1, h2⟩ :=
        Prod.ext_iff.1 (haT.injective (Subtype.ext (congrArg (fun z : Bd => z.1) h :)))
      refine ⟨h1, ?_⟩
      have h3 := congrArg Subtype.val h2
      simp only at h3
      rw [hclampid (by linarith) (by linarith [hx.1]),
        hclampid (by linarith) (by linarith [hx'.1])] at h3
      linarith
  have hinj : Function.Injective bent := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    by_cases hs : s ∈ K <;> by_cases hs' : s' ∈ K
    · obtain ⟨p, hp, rfl⟩ := hs
      obtain ⟨p', hp', rfl⟩ := hs'
      rw [hbent_mem p t hp, hbent_mem p' t' hp', Prod.ext_iff] at h
      obtain ⟨h1, h2⟩ := hedge_inj p.1 p'.1 (bend_mem ⟨p.2.2.1, hp⟩ t.2)
        (bend_mem ⟨p'.2.2.1, hp'⟩ t'.2) h.1
      obtain ⟨h3, h4⟩ := eq_of_bend_eq p.2.2.1 p'.2.2.1 t.2.1 t'.2.1
        (by linarith [t.2.2]) (by linarith [t'.2.2]) h2 (congrArg Subtype.val h.2)
      rw [show p = p' from Prod.ext h1 (Subtype.ext h3), Subtype.ext h4]
    · obtain ⟨p, hp, rfl⟩ := hs
      rw [hbent_mem p t hp, hbent_out s' t' hs', Prod.ext_iff] at h
      have hx := bend_mem ⟨p.2.2.1, hp⟩ t.2
      have h0 := hedge_surface p.1 hx.2 hx.1 ((congrArg Subtype.val h.1).symm ▸ s'.2)
      have h1 := congrArg Subtype.val h.1
      rw [hnn _ h0] at h1
      refine absurd ?_ hs'
      rw [show s' = cS (p.1, clamp (bend p.2 t)) from Subtype.ext h1.symm, hKdef]
      rw [hclampid h0 (by linarith [hx.2])]
      exact hx.2
    · obtain ⟨p', hp', rfl⟩ := hs'
      rw [hbent_mem p' t' hp', hbent_out s t hs, Prod.ext_iff] at h
      have hx := bend_mem ⟨p'.2.2.1, hp'⟩ t'.2
      have h0 := hedge_surface p'.1 hx.2 hx.1 ((congrArg Subtype.val h.1) ▸ s.2)
      have h1 := congrArg Subtype.val h.1
      rw [hnn _ h0] at h1
      refine absurd ?_ hs
      rw [show s = cS (p'.1, clamp (bend p'.2 t')) from Subtype.ext h1, hKdef]
      rw [hclampid h0 (by linarith [hx.2])]
      exact hx.2
    · rw [hbent_out s t hs, hbent_out s' t' hs', Prod.ext_iff] at h
      exact Prod.ext (Subtype.ext (congrArg Subtype.val h.1 :))
        (Subtype.ext (congrArg Subtype.val h.2 :))
  -- below `1 / 4` the image is open
  let W : ℝ → Set Bd := fun a =>
    {p | p.1 ∈ P ∨ ∃ q : Edge × Ico (0 : ℝ) 1, (q.2 : ℝ) < a ∧ (aT q).1 = p.1}
  have hW : ∀ a, 0 < a → IsOpen (W a) := fun a ha => by
    refine isClosed_compl_iff.1 ?_
    have hcl : IsClosed (Subtype.val '' (aT '' {q | (q.2 : ℝ) < a})ᶜ : Set (X)) :=
      hQcl.isClosedEmbedding_subtypeVal.isClosedMap _ (haT.isOpenMap _
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)).isClosed_compl
    convert hcl.preimage (continuous_subtype_val : Continuous (Subtype.val : Bd → X))
      using 1
    ext p
    simp only [W, mem_compl_iff, mem_ofPred_eq, mem_preimage, not_or, not_exists, not_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨p.1, p.2.resolve_left h1⟩, fun ⟨q, hq, h⟩ => h2 q hq (congrArg Subtype.val h), rfl⟩
    · rintro ⟨u, hu, hup⟩
      refine ⟨fun hpS => hu ?_, fun q hq h => hu ⟨q, hq, Subtype.ext (h.trans hup.symm)⟩⟩
      refine ⟨(⟨⟨u.1, hup ▸ hpS⟩, u.2⟩, ⟨0, by simp⟩), ha, Subtype.ext (haT₀ _)⟩
  let Z : Set (Bd × Ico (0 : ℝ) 1) :=
    ⋃ a ∈ Ioo (0 : ℝ) (1 / 4 + 1), {p | p.1 ∈ W a ∧ (p.2 : ℝ) < 1 / 4 ∧ (p.2 : ℝ) + a < 1 / 4}
  have hZ : IsOpen Z := isOpen_biUnion fun a ha => ((hW a ha.1).preimage continuous_fst).inter
    ((isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).inter
      (isOpen_lt ((continuous_subtype_val.comp continuous_snd).add continuous_const)
        continuous_const))
  have hmemZ : ∀ p, p ∈ Z ↔ ((p.2 : ℝ) < 1 / 4 ∧ (p.1.1 ∈ P ∨
      ∃ q : Edge × Ico (0 : ℝ) 1, (q.2 : ℝ) + p.2 < 1 / 4 ∧ (aT q).1 = p.1.1)) := fun p => by
    simp only [Z, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨a, -, hW, hp, ha⟩
      exact ⟨hp, hW.imp id fun ⟨q, hq, h⟩ => ⟨q, by linarith, h⟩⟩
    · rintro ⟨hp, h⟩
      rcases h with h | ⟨q, hq, h⟩
      · exact ⟨(1 / 4 - p.2) / 2, ⟨by linarith, by linarith [p.2.2.1]⟩, Or.inl h, hp, by linarith⟩
      · exact ⟨(q.2 + (1 / 4 - p.2)) / 2, ⟨by linarith [q.2.2.1], by linarith [p.2.2.1]⟩,
          Or.inr ⟨q, by linarith, h⟩, hp, by linarith⟩
  have hto : ∀ q : D, (q.2 : ℝ) < 1 / 4 → bent q ∈ Z := by
    rintro ⟨s, t⟩ ht
    rw [hmemZ]
    by_cases hs : s ∈ K
    · obtain ⟨p, hp, rfl⟩ := hs
      rw [hbent_mem p t hp]
      refine ⟨(min_le_right _ _).trans_lt ht, ?_⟩
      rcases le_or_gt 0 (bend p.2 t) with h0 | h0
      · exact Or.inl (by rw [hnn _ h0]; exact (cS _).2)
      · refine Or.inr ⟨(p.1, clamp (-bend p.2 t)), ?_, by rw [hneg _ h0]⟩
        have hx := bend_mem ⟨p.2.2.1, hp⟩ t.2
        rw [hclampid (by linarith) (by linarith [hx.1])]
        have hle : (p.2 : ℝ) ≤ t := by
          by_contra hgt
          linarith [bend_nonneg t.2.1 (not_le.1 hgt).le]
        show -bend p.2 t + min (p.2 : ℝ) t < 1 / 4
        rw [bend_of_le hle (by linarith [t.2.2]), min_eq_left hle]
        linarith
    · rw [hbent_out s t hs]
      exact ⟨ht, Or.inl s.2⟩
  have hfrom : ∀ p ∈ Z, ∃ q : D, (q.2 : ℝ) < 1 / 4 ∧ bent q = p := by
    intro p hp
    obtain ⟨hp2, hp1⟩ := (hmemZ p).1 hp
    rcases hp1 with h | ⟨q, hq, h⟩
    · by_cases hK : (⟨p.1.1, h⟩ : P) ∈ K
      · obtain ⟨u, hu, hup⟩ := hK
        obtain ⟨r, hr, hrx⟩ :=
          exists_bend_eq (x := (u.2 : ℝ)) (t := (p.2 : ℝ)) ⟨u.2.2.1, hu⟩ ⟨p.2.2.1, hp2.le⟩
        refine ⟨(cS (u.1, ⟨r, p.2.2.1.trans hr.1, hr.2.trans_lt (by norm_num)⟩),
          ⟨p.2, p.2.2.1, hp2.le⟩), hp2, ?_⟩
        rw [hbent_mem _ _ hr.2]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext (min_eq_right hr.1))
        show (edge (u.1, bend r p.2)).1 = _
        rw [hrx, hnn _ u.2.2.1, show clamp u.2 = u.2 from Subtype.ext
          (hclampid u.2.2.1 (by linarith [show (u.2 : ℝ) ≤ 3 / 4 from hu]))]
        exact congrArg (fun z : P => z.1) hup
      · exact ⟨(⟨p.1.1, h⟩, ⟨p.2, p.2.2.1, hp2.le⟩), hp2, by rw [hbent_out _ _ hK]⟩
    · have hle : (p.2 : ℝ) ≤ 3 / 4 := by linarith
      refine ⟨(cS (q.1, p.2), ⟨q.2 + p.2, add_nonneg q.2.2.1 p.2.2.1, hq.le⟩), hq, ?_⟩
      rw [hbent_mem _ _ hle]
      have hbq : bend p.2 ((q.2 : ℝ) + p.2) = -(q.2 : ℝ) := by
        rw [bend_of_le (by linarith [q.2.2.1]) (by linarith)]
        ring
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext (min_eq_left (by linarith [q.2.2.1])))
      show (edge (q.1, bend p.2 ((q.2 : ℝ) + p.2))).1 = _
      rw [hbq, ← h]
      rcases eq_or_lt_of_le q.2.2.1 with h0 | h0
      · rw [hnn _ (by linarith), hclamp0 (by linarith), hcS₀,
          show q = (q.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext h0.symm), haT₀]
      · rw [hneg _ (by linarith), show clamp (- -(q.2 : ℝ)) = q.2 from Subtype.ext
          (by rw [neg_neg, hclampid q.2.2.1 (by linarith [p.2.2.1])])]
  -- the collar
  have hemb : IsEmbedding bent := by
    have : T2Space Bd := inferInstanceAs (T2Space ↥(P ∪ Q))
    exact (hbent.isClosedEmbedding hinj).isEmbedding
  let inc : P × Ico (0 : ℝ) (1 / 4) → D := fun q => (q.1, ⟨q.2, q.2.2.1, q.2.2.2.le⟩)
  have hinc : IsEmbedding inc := IsEmbedding.id.prodMap (IsEmbedding.inclusion Ico_subset_Icc_self)
  have hrange : range (bent ∘ inc) = Z := by
    refine Subset.antisymm (range_subset_iff.2 fun q => hto _ q.2.2.2) fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := hfrom p hp
    exact ⟨(q.1, ⟨q.2, q.2.2.1, hq⟩), rfl⟩
  have hopen : IsOpenEmbedding (bent ∘ inc) := ⟨hemb.comp hinc, hrange.symm ▸ hZ⟩
  have hstart : ∀ (s : P) (h : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 4)),
      bent (s, ⟨0, h⟩) = (⟨s.1, Or.inl s.2⟩, ⟨0, by simp⟩) := by
    intro s h
    by_cases hs : s ∈ K
    · obtain ⟨p, hp, rfl⟩ := hs
      rw [hbent_mem p _ hp]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext (min_eq_right p.2.2.1))
      show (edge (p.1, bend p.2 0)).1 = (cS p).1
      rw [show bend p.2 0 = p.2 by simp [bend], hnn _ p.2.2.1, show clamp p.2 = p.2 from
        Subtype.ext (hclampid p.2.2.1 (by linarith [show (p.2 : ℝ) ≤ 3 / 4 from hp]))]
    · exact hbent_out s _ hs
  refine ⟨c ∘ (bent ∘ inc), hc.comp hopen, fun s => ?_⟩
  show c (bent (s, ⟨0, _⟩)) = s
  rw [hstart s ⟨le_rfl, by norm_num⟩, hc₀]

end Published2.Links.Manifold3
