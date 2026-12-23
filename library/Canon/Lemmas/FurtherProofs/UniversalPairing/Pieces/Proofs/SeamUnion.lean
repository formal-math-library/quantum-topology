/-
The tree of the surface of a union, and the groups of its parts.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Proofs.Irreducible
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamGraph
import Canon.Lemmas.FurtherProofs.UniversalPairing.UnionIntegral

/-!
# The tree of the surface of a union

Let a closed manifold be the union of `A` and of the reverse of `B` along their boundary `S`.  The
two collars of `S` fit together to an open embedding of `ℝ × S`.  So the pieces of the universal
cover over `A` and over `B` are the vertices of a tree, whose edges are the pieces over `S`.  In
dimension three, if the fundamental groups of `S` inject in those of `A` and `B`, then these inject
in that of the union.

## Main definitions

* `UniversalPairing.seamHomeomorph`, `UniversalPairing.seamCut`: the surface with its collar.

## Main results

* `UniversalPairing.isOpenEmbedding_unionBicollar`: the collar is an open embedding.
* `UniversalPairing.isTree_union`: the tree.
* `UniversalPairing.injective_map_union`: the groups of the two parts inject.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB Manifold Topology Metric FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)

noncomputable section

namespace UniversalPairing

section Tree

variable {m : ℕ} {S : ClosedOrientedManifold m} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold (m + 1)}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier}

/-- The two-sided collar of a union at times that are not negative. -/
theorem unionBicollar_of_nonneg (h : A.IsUnionAlong B a b X i j) {t : ℝ} (ht : 0 ≤ t)
    (p : S.carrier) : SigmaManifold.unionBicollar a b i j (t, p) = j (b (halfLineMk t, p)) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [SigmaManifold.unionBicollar, if_pos le_rfl, neg_zero]
    exact (h.2.2.2.2.2.2.2.1 _ _).2 ⟨p, h.1.2.2 p, h.2.1.2.2 p⟩
  · exact if_neg (not_le.2 ht)

/-- **The two-sided collar of a union is an open embedding.** -/
theorem isOpenEmbedding_unionBicollar (h : A.IsUnionAlong B a b X i j) :
    IsOpenEmbedding (SigmaManifold.unionBicollar a b i j) := by
  set β := SigmaManifold.unionBicollar a b i j with hβ
  have h1 : ∀ {t : ℝ}, t ≤ 0 → ∀ p, β (t, p) = i (a (halfLineMk (-t), p)) := fun ht p => if_pos ht
  have h2 : ∀ {t : ℝ}, 0 ≤ t → ∀ p, β (t, p) = j (b (halfLineMk t, p)) := fun ht p =>
    unionBicollar_of_nonneg h ht p
  obtain ⟨ha, hb, hi, hj, hi', hj', hcov, hmeet, -, -, -⟩ := h
  have hmk : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → halfLineMk s = halfLineMk t → s = t :=
    fun hs ht e => by
      rw [← halfLineCoord_mk_of_nonneg hs, e, halfLineCoord_mk_of_nonneg ht]
  have hcross : ∀ {s t : ℝ} {p q : S.carrier}, 0 ≤ s → 0 ≤ t →
      i (a (halfLineMk s, p)) = j (b (halfLineMk t, q)) → s = 0 ∧ t = 0 ∧ p = q :=
    fun {s t p q} hs ht e => by
      obtain ⟨r, hr, hr'⟩ := (hmeet _ _).1 e
      rw [← ha.2.2] at hr
      rw [← hb.2.2] at hr'
      have e1 := ha.2.1 hr
      have e2 := hb.2.1 hr'
      exact ⟨hmk hs le_rfl (congrArg Prod.fst e1), hmk ht le_rfl (congrArg Prod.fst e2),
        (congrArg Prod.snd e1).trans (congrArg Prod.snd e2).symm⟩
  have hinj : Injective β := by
    rintro ⟨s, p⟩ ⟨t, q⟩ e
    rcases le_total s 0 with hs | hs <;> rcases le_total t 0 with ht | ht
    · rw [h1 hs, h1 ht] at e
      obtain ⟨e1, rfl⟩ := Prod.mk.inj (ha.2.1 (hi' e))
      rw [neg_injective (hmk (neg_nonneg.2 hs) (neg_nonneg.2 ht) e1)]
    · rw [h1 hs, h2 ht] at e
      obtain ⟨e1, rfl, rfl⟩ := hcross (neg_nonneg.2 hs) ht e
      rw [neg_eq_zero.1 e1]
    · rw [h2 hs, h1 ht] at e
      obtain ⟨e1, rfl, rfl⟩ := hcross (neg_nonneg.2 ht) hs e.symm
      rw [neg_eq_zero.1 e1]
    · rw [h2 hs, h2 ht] at e
      obtain ⟨e1, rfl⟩ := Prod.mk.inj (hb.2.1 (hj' e))
      rw [hmk hs ht e1]
  have hcont : Continuous β := by
    have hc1 : Continuous fun q : ℝ × S.carrier => i (a (halfLineMk (-q.1), q.2)) :=
      hi.continuous.comp (ha.1.contMDiff.continuous.comp
        ((continuous_halfLineMk.comp continuous_fst.neg).prodMk continuous_snd))
    have hc2 : Continuous fun q : ℝ × S.carrier => j (b (halfLineMk q.1, q.2)) :=
      hj.continuous.comp (hb.1.contMDiff.continuous.comp
        ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd))
    refine Continuous.if_le hc1 hc2 continuous_fst continuous_const fun q hq => ?_
    obtain ⟨t, p⟩ := q
    obtain rfl : t = 0 := hq
    exact (h1 le_rfl p).symm.trans (h2 le_rfl p)
  -- the images of short collars are open
  have hopen : ∀ r, IsOpen (β '' {q | |q.1| < r}) := fun r => by
    have hU : IsOpen {q : EuclideanHalfSpace 1 × S.carrier | halfLineCoord q.1 < r} :=
      isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
    have hA := ((ha.1.isLocalHomeomorph.isOpenMap _ hU).isClosed_compl.isCompact.image
      hi.continuous).isClosed
    have hB := ((hb.1.isLocalHomeomorph.isOpenMap _ hU).isClosed_compl.isCompact.image
      hj.continuous).isClosed
    rw [← isClosed_compl_iff]
    convert hA.union hB using 1
    ext x
    constructor
    · intro hx
      rcases hcov.symm.subset (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · refine .inl ⟨y, ?_, rfl⟩
        rintro ⟨q, hq, rfl⟩
        refine hx ⟨(-halfLineCoord q.1, q.2), ?_, ?_⟩
        · show |-halfLineCoord q.1| < r
          rw [abs_neg, abs_of_nonneg (halfLineCoord_nonneg _)]
          exact hq
        · rw [h1 (neg_nonpos.2 (halfLineCoord_nonneg _)), neg_neg, halfLineMk_coord]
      · refine .inr ⟨y, ?_, rfl⟩
        rintro ⟨q, hq, rfl⟩
        refine hx ⟨(halfLineCoord q.1, q.2), ?_, ?_⟩
        · show |halfLineCoord q.1| < r
          rw [abs_of_nonneg (halfLineCoord_nonneg _)]
          exact hq
        · rw [h2 (halfLineCoord_nonneg _), halfLineMk_coord]
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) ⟨⟨t, p⟩, ht, e⟩
      all_goals
        have hr : |t| < r := ht
        have h0 : halfLineCoord (halfLineMk 0) < r := by
          rw [halfLineCoord_mk_of_nonneg le_rfl]
          exact (abs_nonneg t).trans_lt hr
      · rcases le_total t 0 with ht | ht
        · rw [h1 ht] at e
          refine hy ⟨_, ?_, hi' e⟩
          show halfLineCoord _ < r
          rwa [halfLineCoord_mk_of_nonneg (neg_nonneg.2 ht), ← abs_of_nonpos ht]
        · rw [h2 ht] at e
          obtain ⟨q, rfl, -⟩ := (hmeet _ _).1 e.symm
          exact hy ⟨(halfLineMk 0, q), h0, ha.2.2 q⟩
      · rcases le_total t 0 with ht | ht
        · rw [h1 ht] at e
          obtain ⟨q, -, rfl⟩ := (hmeet _ _).1 e
          exact hy ⟨(halfLineMk 0, q), h0, hb.2.2 q⟩
        · rw [h2 ht] at e
          refine hy ⟨_, ?_, hj' e⟩
          show halfLineCoord _ < r
          rwa [halfLineCoord_mk_of_nonneg ht, ← abs_of_nonneg ht]
  refine .of_continuous_injective_isOpenMap hcont hinj fun U hU => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  have hK : IsCompact (Icc (-(|q.1| + 1)) (|q.1| + 1) ×ˢ (univ : Set S.carrier) \ U) :=
    (isCompact_Icc.prod isCompact_univ).diff hU
  filter_upwards [(hopen (|q.1| + 1)).mem_nhds ⟨q, lt_add_one |q.1|, rfl⟩,
    (hK.image hcont).isClosed.isOpen_compl.mem_nhds fun ⟨q', hq', e⟩ => hq'.2 (hinj e ▸ hq)]
  rintro _ ⟨q', hq', rfl⟩ h
  exact ⟨q', not_not.1 fun hU' => h ⟨q', ⟨⟨abs_le.1 (le_of_lt hq'), mem_univ _⟩, hU'⟩, rfl⟩, rfl⟩

/-- The two-sided collar is in the first part of a union at times that are not positive. -/
theorem unionBicollar_mem_range_left (h : A.IsUnionAlong B a b X i j) {t : ℝ} {p : S.carrier} :
    SigmaManifold.unionBicollar a b i j (t, p) ∈ range i ↔ t ≤ 0 := by
  refine ⟨fun ⟨y, hy⟩ => le_of_not_gt fun ht => ht.ne ?_, fun ht => ?_⟩
  · rw [unionBicollar_of_nonneg h ht.le] at hy
    obtain ⟨q, -, hq⟩ := (h.2.2.2.2.2.2.2.1 _ _).1 hy
    rw [← h.2.1.2.2] at hq
    have e := congrArg (fun q => halfLineCoord q.1) (h.2.1.2.1 hq)
    simpa [ht.le] using e.symm
  · rw [SigmaManifold.unionBicollar, if_pos ht]
    exact mem_range_self _

/-- The two-sided collar is in the second part of a union at times that are not negative. -/
theorem unionBicollar_mem_range_right (h : A.IsUnionAlong B a b X i j) {t : ℝ} {p : S.carrier} :
    SigmaManifold.unionBicollar a b i j (t, p) ∈ range j ↔ 0 ≤ t := by
  refine ⟨fun ⟨y, hy⟩ => le_of_not_gt fun ht => ht.ne ?_, fun ht => ?_⟩
  · rw [SigmaManifold.unionBicollar, if_pos ht.le] at hy
    obtain ⟨q, hq, -⟩ := (h.2.2.2.2.2.2.2.1 _ _).1 hy.symm
    rw [← h.1.2.2] at hq
    have e := congrArg (fun q => halfLineCoord q.1) (h.1.2.1 hq)
    simpa [ht.le] using e
  · rw [unionBicollar_of_nonneg h ht]
    exact mem_range_self _

/-- The surface of a union is the intersection of its two parts. -/
def seamHomeomorph (h : A.IsUnionAlong B a b X i j) : S.carrier ≃ₜ ↥(range i ∩ range j) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun p => ⟨i (A.boundaryMap p), mem_range_self _, B.boundaryMap p,
      ((h.2.2.2.2.2.2.2.1 _ _).2 ⟨p, rfl, rfl⟩).symm⟩)
    ⟨fun p q e => by
      have e' := h.2.2.2.2.1 (congrArg Subtype.val e)
      rw [← h.1.2.2, ← h.1.2.2] at e'
      exact congrArg Prod.snd (h.1.2.1 e'), by
      rintro ⟨_, ⟨x, rfl⟩, y, hy⟩
      obtain ⟨p, rfl, -⟩ := (h.2.2.2.2.2.2.2.1 _ _).1 hy.symm
      exact ⟨p, rfl⟩⟩)
    ((h.2.2.1.continuous.comp (boundaryInclusion A).continuous).subtype_mk _)

/-- **The surface of a union with its collar**, which runs from the second part to the first. -/
def seamCut (h : A.IsUnionAlong B a b X i j) : TwoSidedCut X.carrier where
  surface := range i ∩ range j
  collar q := SigmaManifold.unionBicollar a b i j (-q.2, (seamHomeomorph h).symm q.1)
  isCompact := (isCompact_range h.2.2.1.continuous).inter (isCompact_range h.2.2.2.1.continuous)
  isOpenEmbedding := (isOpenEmbedding_unionBicollar h).comp
    ((Homeomorph.prodComm _ _).trans
      ((Homeomorph.neg ℝ).prodCongr (seamHomeomorph h).symm)).isOpenEmbedding
  collar_zero s := by
    obtain ⟨p, rfl⟩ := (seamHomeomorph h).surjective s
    rw [Homeomorph.symm_apply_apply, neg_zero, SigmaManifold.unionBicollar, if_pos le_rfl, neg_zero,
      h.1.2.2]
    rfl

/-- **The tree of a union**: the pieces over its two parts, joined by the pieces over the
surface. -/
theorem isTree_union [ConnectedSpace X.carrier] (h : A.IsUnionAlong B a b X i j) (x₀ : X.carrier) :
    (seamGraph (range i) (range j) x₀).IsTree := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (m + 1))) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact isTree_seamGraph
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 (m + 1)) (M := X.carrier)) (seamCut h) rfl
    (fun s t => (unionBicollar_mem_range_left h).trans neg_nonpos)
    (fun s t => (unionBicollar_mem_range_right h).trans neg_nonneg)
    (isCompact_range h.2.2.1.continuous).isClosed (isCompact_range h.2.2.2.1.continuous).isClosed
    h.2.2.2.2.2.2.1 x₀

end Tree

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier}

/-- **The groups of the parts of a union along an incompressible surface inject.** -/
theorem isPi1Injective_range_union (h : A.IsUnionAlong B a b X i j)
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) :
    Manifold3.IsPi1Injective (range i) ∧ Manifold3.IsPi1Injective (range j) := by
  obtain ⟨g, hg, hreg, h0, -, h2, -, h4⟩ := exists_wallFunction h
  obtain ⟨h5, h6⟩ := injectsIn_range_union h hSA hSB h0
  have hint : ∀ x, g x = 0 → x ∈ interior univ := fun x _ => by simp
  have key : ∀ {P : Set X.carrier}, (∀ F : ℂ → X.carrier, ContinuousOn F (closedBall 0 1) →
      MapsTo F (closedBall 0 1) univ → MapsTo F (sphere 0 1) P → ∃ F' : ℂ → X.carrier,
        ContinuousOn F' (closedBall 0 1) ∧ MapsTo F' (closedBall 0 1) (univ ∩ P) ∧
          EqOn F' F (sphere 0 1)) → Manifold3.IsPi1Injective P := fun {P} hP =>
    Manifold3.isPi1Injective_of_forall_exists_extension fun d hd hb => by
      classical
      let F : ℂ → X.carrier := fun z =>
        if hz : z ∈ closedBall (0 : ℂ) 1 then d ⟨z, hz⟩ else d ⟨0, mem_closedBall_self zero_le_one⟩
      have hF : ∀ z : closedBall (0 : ℂ) 1, F z = d z := fun z => dif_pos z.2
      obtain ⟨F', hF', hF'P, hF'F⟩ := hP F
        (continuousOn_iff_continuous_domRestrict.2 (hd.congr fun z => (hF z).symm))
        (mapsTo_univ _ _) fun z hz => by
          rw [hF ⟨z, sphere_subset_closedBall hz⟩]
          exact hb _ (mem_sphere_zero_iff_norm.1 hz)
      refine ⟨fun z => F' z, continuousOn_iff_continuous_domRestrict.1 hF', ?_, fun z hz =>
        (hF'F (mem_sphere_zero_iff_norm.2 hz)).trans (hF z)⟩
      rintro _ ⟨z, rfl⟩
      exact (hF'P z.2).2
  constructor
  · rw [h2] at h5 ⊢
    rw [h4] at h6
    exact key fun F hF hFU hb => WaldhausenSphere.exists_disc_nonneg hg hreg hint
      (by rwa [univ_inter]) (by rwa [univ_inter]) hF hFU hb
  · rw [h2] at h5
    rw [h4] at h6 ⊢
    exact key fun F hF hFU hb => WaldhausenSphere.exists_disc_nonpos hg hreg hint
      (by rwa [univ_inter]) (by rwa [univ_inter]) hF hFU hb

/-- **The groups of the parts of a union along an incompressible surface** inject in its group. -/
theorem injective_map_union (h : A.IsUnionAlong B a b X i j)
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) :
    (∀ x, Injective (FundamentalGroup.map (unionLeft h) x)) ∧
      ∀ y, Injective (FundamentalGroup.map (unionRight h) y) := by
  have key : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {f : C(Y, X.carrier)},
      Injective f → Manifold3.IsPi1Injective (range f) → ∀ y,
        Injective (FundamentalGroup.map f y) := fun {Y} _ _ f hf hinj y => by
    let e := (f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph
    have h := (hinj (e y)).comp (FundamentalGroup.map_homeomorph_bijective e y).1
    intro c c' hc
    refine h ?_
    induction c using Path.Homotopic.Quotient.ind with | mk l => ?_
    induction c' using Path.Homotopic.Quotient.ind with | mk l' => ?_
    exact hc
  obtain ⟨h1, h2⟩ := isPi1Injective_range_union h hSA hSB
  exact ⟨key h.2.2.2.2.1 h1, key h.2.2.2.2.2.1 h2⟩

end UniversalPairing
