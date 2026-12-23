/-
The union of two manifolds with a cylinder between them.
-/
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Covers
import Canon.Lemmas.StatementNotions.PLUnion.Boundary

/-!
# Two manifolds with a cylinder between them

Let `W` be glued from `M` and `M'` along `Y`.  Then the subset `M × {0} ∪ Y × [0, 1] ∪ M' × {1}` of
`ℝ × W` is a manifold.  Cut at the height `t` it consists of `M` with the collar `Y × [0, t]` and of
`M'` with the collar `Y × [t, 1]`.

## Main definitions

* `PLBlob.GluedAlong.stretch G`: the manifold `M × {0} ∪ Y × [0, 1] ∪ M' × {1}`.
* `PLBlob.GluedAlong.cylinderIncl`, `PLBlob.GluedAlong.leftIncl`, `PLBlob.GluedAlong.rightIncl`: the
  embeddings of cylinders and of `M` and `M'` with collars.

## Main results

* `PLBlob.GluedAlong.exists_isCover_stretch`: the two parts below and above a height.
* `PLBlob.GluedAlong.mem_range_stretch_incl`: the boundary.
-/

open Set Filter Topology PLTopology

noncomputable section

namespace PLBlob

variable {k : ℕ} {M M' W : Manifold (k + 1)} {Y : Manifold k}

namespace BoundaryPart

variable {p : BoundaryPart M Y} {J : OneBall} {m : ℝ} {hm : m = J.1.fst ∨ m = J.1.snd}

/-- The projection of a manifold with a collar. -/
def collarProj (q : p.collar J m hm) : M :=
  ⟨Fin.tail q.1, q.2.elim And.right fun ⟨_, _, h⟩ => h ▸ Subtype.coe_prop _⟩

theorem isPL_collarProj : IsPL (collarProj : p.collar J m hm → M) := isPL_tail fun _ => rfl

theorem isPL_collarHeight : IsPL (p.collarHeight : p.collar J m hm → J.carrier) :=
  isPL_apply_zero fun _ => rfl

theorem collar_ext {q r : p.collar J m hm} (h : (p.collarHeight q).1 = (p.collarHeight r).1)
    (h' : collarProj q = collarProj r) : q = r :=
  Subtype.ext ((Fin.cons_self_tail q.1).symm.trans ((congrArg₂ (fun (t : ℝ) (x : M) =>
    (Fin.cons t x.1 : Fin (M.ambientDim + 1) → ℝ)) h h').trans (Fin.cons_self_tail r.1)))

end BoundaryPart

namespace GluedAlong

variable (G : GluedAlong M M' Y W)

/-- The points of the first manifold. -/
def leftSet : Set (Fin W.ambientDim → ℝ) := Subtype.val '' range G.inl

/-- The points of the common part `Y`. -/
def seamSet : Set (Fin W.ambientDim → ℝ) := Subtype.val '' range (G.inl ∘ M.incl ∘ G.left.incl)

/-- The points of the rest of the boundary of the first manifold. -/
def restSet : Set (Fin W.ambientDim → ℝ) := Subtype.val '' range (G.inl ∘ M.incl ∘ G.left.restIncl)

theorem seamSet_symm : G.symm.seamSet = G.seamSet :=
  G.symm.image_seam_eq.trans ((inter_comm _ _).trans G.image_seam_eq.symm)

/-- The first manifold with an external collar on `Y` is a manifold. -/
theorem isLocallyCube_collar {m e : ℝ} {q : Fin (W.ambientDim + 1) → ℝ}
    (hq : q ∈ prodSet {m} G.leftSet ∪ prodSet (uIcc m e) G.seamSet) :
    IsLocallyCube (k + 1) (prodSet {m} G.leftSet ∪ prodSet (uIcc m e) G.seamSet) q ∧
      (q ∈ boundarySet (k + 1) (prodSet {m} G.leftSet ∪ prodSet (uIcc m e) G.seamSet) ↔
        q 0 = m ∧ Fin.tail q ∈ G.restSet ∨ q 0 = e ∧ Fin.tail q ∈ G.seamSet ∨
          q 0 ∈ uIcc m e ∧ Fin.tail q ∈ rimSet k G.seamSet) := by
  have hc {l : ℕ} {X : Manifold l} {i : X → W} (hi : IsPL i) :
      IsCompact (Subtype.val '' range i) :=
    (isCompact_range hi.continuous).image continuous_subtype_val
  have hY := G.isPL_inl.comp (M.isPL_incl.comp G.left.isPL_incl)
  refine PLTopology.isLocallyCube_collar (fun _ => isLocallyCube_image G.isPL_inl G.inl_injective)
    (hc G.isPL_inl) (G.image_seam_eq ▸ G.inter_subset) (hc hY).isClosed (fun _ =>
      isLocallyCube_image hY (G.inl_injective.comp (M.incl_injective.comp G.left.incl_injective)))
    (fun _ => isLocallyCube_image (G.isPL_inl.comp (M.isPL_incl.comp G.left.isPL_restIncl))
      (G.inl_injective.comp (M.incl_injective.comp G.left.restIncl_injective))) ?_ hq
  exact G.image_seam_eq ▸ G.image_rest_eq

/-- The points of `M ∪ Y × [0, 1] ∪ M'`. -/
def stretchSet : Set (Fin (W.ambientDim + 1) → ℝ) :=
  prodSet {0} G.leftSet ∪ prodSet (Icc 0 1) G.seamSet ∪ prodSet {1} G.symm.leftSet

theorem isLocallyCube_stretchSet {q : Fin (W.ambientDim + 1) → ℝ} (hq : q ∈ G.stretchSet) :
    IsLocallyCube (k + 1) G.stretchSet q ∧ (q ∈ boundarySet (k + 1) G.stretchSet ↔
      q 0 = 0 ∧ Fin.tail q ∈ G.restSet ∨ q 0 = 1 ∧ Fin.tail q ∈ G.symm.restSet ∨
        q 0 ∈ Icc (0 : ℝ) 1 ∧ Fin.tail q ∈ rimSet k G.seamSet) := by
  have h0 : Continuous fun q : Fin (W.ambientDim + 1) → ℝ => q 0 := continuous_apply 0
  by_cases h1 : q 0 < 1
  · have hmem {z : Fin (W.ambientDim + 1) → ℝ} (hz : z 0 < 1) :
        z ∈ prodSet {0} G.leftSet ∪ prodSet (uIcc 0 1) G.seamSet ↔ z ∈ G.stretchSet := by
      rw [uIcc_of_le zero_le_one]
      exact ⟨.inl, fun h => h.resolve_right fun h => hz.ne h.1⟩
    have hg := (sameGerm_of_eventually ((hmem h1).2 hq)
      (((isOpen_lt h0 continuous_const).eventually_mem h1).mono fun z hz => (hmem hz).symm)).symm
    have h := G.isLocallyCube_collar ((hmem h1).2 hq)
    refine ⟨isLocallyCube_of_sameGerm hg h.1, (mem_boundarySet_iff_of_sameGerm hg).trans
      (h.2.trans (or_congr_right (or_congr ?_ ?_)))⟩
    · exact iff_of_false (fun h => h1.ne h.1) fun h => h1.ne h.1
    · rw [uIcc_of_le zero_le_one]
  · replace h1 : 0 < q 0 := zero_lt_one.trans_le (not_lt.1 h1)
    have hmem {z : Fin (W.ambientDim + 1) → ℝ} (hz : 0 < z 0) :
        z ∈ prodSet {1} G.symm.leftSet ∪ prodSet (uIcc 1 0) G.symm.seamSet ↔ z ∈ G.stretchSet := by
      rw [uIcc_of_ge zero_le_one, seamSet_symm, union_comm]
      exact ⟨.imp_left .inr, fun h => h.imp_left fun h => h.resolve_left fun h => hz.ne' h.1⟩
    have hg := (sameGerm_of_eventually ((hmem h1).2 hq)
      (((isOpen_lt continuous_const h0).eventually_mem h1).mono fun z hz => (hmem hz).symm)).symm
    have h := G.symm.isLocallyCube_collar ((hmem h1).2 hq)
    refine ⟨isLocallyCube_of_sameGerm hg h.1, (mem_boundarySet_iff_of_sameGerm hg).trans
      (h.2.trans (.trans (or_congr_right (or_congr ?_ ?_)) or_left_comm))⟩
    · exact iff_of_false (fun h => h1.ne' h.1) fun h => h1.ne' h.1
    · rw [uIcc_of_ge zero_le_one, seamSet_symm]

theorem isCompact_leftSet : IsCompact G.leftSet :=
  (isCompact_range G.isPL_inl.continuous).image continuous_subtype_val

/-- The manifold `M ∪ Y × [0, 1] ∪ M'`, with `M` at the height `0` and `M'` at the height `1`. -/
def stretch : Manifold (k + 1) where
  ambientDim := W.ambientDim + 1
  carrier := G.stretchSet
  isCompact := by
    have hY : IsCompact G.seamSet := (isCompact_range (G.isPL_inl.comp
      (M.isPL_incl.comp G.left.isPL_incl)).continuous).image continuous_subtype_val
    exact ((isCompact_prodSet isCompact_singleton G.isCompact_leftSet).union
      (isCompact_prodSet isCompact_Icc hY)).union
        (isCompact_prodSet isCompact_singleton G.symm.isCompact_leftSet)
  isLocallyCube _ hq := (G.isLocallyCube_stretchSet hq).1

/-- The height of a point of `M ∪ Y × [0, 1] ∪ M'`. -/
def height (q : G.stretch) : Icc (0 : ℝ) 1 :=
  ⟨q.1 (0 : Fin (W.ambientDim + 1)), by
    obtain (h | h) | h := q.2
    exacts [h.1.symm ▸ left_mem_Icc.2 zero_le_one, h.1, h.1.symm ▸ right_mem_Icc.2 zero_le_one]⟩

theorem isPL_height : IsPL G.height := isPL_apply_zero fun _ => rfl

variable {J : OneBall}

/-- The cylinder on `Y`, in `M ∪ Y × [0, 1] ∪ M'`. -/
def cylinderIncl (h : J.carrier ⊆ Icc 0 1) (q : Y.cylinder J) : G.stretch :=
  ⟨Fin.cons (Y.cylinderHeight J q).1 (G.inl (M.incl (G.left.incl (Y.cylinderProj J q)))).1,
    .inl (.inr ⟨h q.2.1, _, ⟨_, rfl⟩, rfl⟩)⟩

/-- The manifold `M` with a collar, in `M ∪ Y × [0, 1] ∪ M'`. -/
def leftIncl (h : J.1.fst = 0) (h' : J.1.snd ≤ 1) (q : G.left.collar J J.1.fst (.inl rfl)) :
    G.stretch :=
  ⟨Fin.cons (G.left.collarHeight q).1 (G.inl (BoundaryPart.collarProj q)).1, .inl <| by
    refine q.2.imp (fun hq => ⟨hq.1.trans h, _, ⟨_, rfl⟩, rfl⟩) fun hq => ⟨⟨h ▸ hq.1.1,
      hq.1.2.trans h'⟩, _, ⟨hq.2.choose, rfl⟩, ?_⟩
    exact congrArg (fun x => (G.inl x).1) (Subtype.ext hq.2.choose_spec)⟩

/-- The manifold `M'` with a collar, in `M ∪ Y × [0, 1] ∪ M'`. -/
def rightIncl (h : 0 ≤ J.1.fst) (h' : J.1.snd = 1) (q : G.right.collar J J.1.snd (.inr rfl)) :
    G.stretch :=
  ⟨Fin.cons (G.right.collarHeight q).1 (G.inr (BoundaryPart.collarProj q)).1, by
    refine q.2.symm.imp (fun hq => .inr ⟨⟨h.trans hq.1.1, h' ▸ hq.1.2⟩, _, ⟨hq.2.choose, rfl⟩, ?_⟩)
      fun hq => ⟨hq.1.trans h', _, ⟨_, rfl⟩, rfl⟩
    exact congrArg Subtype.val ((G.isCover.apply_eq _).trans
      (congrArg G.inr (Subtype.ext hq.2.choose_spec)))⟩

theorem isPL_cylinderIncl (h : J.carrier ⊆ Icc 0 1) : IsPL (G.cylinderIncl h) :=
  isPL_cons (Y.isPL_cylinderHeight J) ((G.isPL_inl.comp (M.isPL_incl.comp G.left.isPL_incl)).comp
    (Y.isPL_cylinderProj J)) fun _ => rfl

theorem isPL_leftIncl (h : J.1.fst = 0) (h' : J.1.snd ≤ 1) : IsPL (G.leftIncl h h') :=
  isPL_cons BoundaryPart.isPL_collarHeight (G.isPL_inl.comp BoundaryPart.isPL_collarProj)
    fun _ => rfl

theorem isPL_rightIncl (h : 0 ≤ J.1.fst) (h' : J.1.snd = 1) : IsPL (G.rightIncl h h') :=
  isPL_cons BoundaryPart.isPL_collarHeight (G.isPL_inr.comp BoundaryPart.isPL_collarProj)
    fun _ => rfl

theorem cons_eq_cons_iff {s t : ℝ} {x y : W} :
    (Fin.cons s x.1 : Fin (W.ambientDim + 1) → ℝ) = Fin.cons t y.1 ↔ s = t ∧ x = y := by
  rw [Fin.cons_inj, Subtype.ext_iff]

theorem cylinderIncl_injective (h : J.carrier ⊆ Icc 0 1) :
    Function.Injective (G.cylinderIncl h) := fun _ _ hqr =>
  let ⟨h1, h2⟩ := cons_eq_cons_iff.1 (congrArg Subtype.val hqr)
  Manifold.cylinder_ext (Subtype.ext h1)
    (G.left.incl_injective (M.incl_injective (G.inl_injective h2)))

theorem leftIncl_injective (h : J.1.fst = 0) (h' : J.1.snd ≤ 1) :
    Function.Injective (G.leftIncl h h') := fun _ _ hqr =>
  let ⟨h1, h2⟩ := cons_eq_cons_iff.1 (congrArg Subtype.val hqr)
  BoundaryPart.collar_ext h1 (G.inl_injective h2)

theorem rightIncl_injective (h : 0 ≤ J.1.fst) (h' : J.1.snd = 1) :
    Function.Injective (G.rightIncl h h') := fun _ _ hqr =>
  let ⟨h1, h2⟩ := cons_eq_cons_iff.1 (congrArg Subtype.val hqr)
  BoundaryPart.collar_ext h1 (G.inr_injective h2)

/-! ### Compatibility of the embeddings -/

section Compatibility

variable {J' : OneBall} (hJ : J.carrier ⊆ J'.carrier)

theorem cylinderIncl_comp (h : J'.carrier ⊆ Icc 0 1) :
    G.cylinderIncl h ∘ Y.cylinderIncl hJ = G.cylinderIncl (hJ.trans h) :=
  rfl

theorem leftIncl_comp_collarCylinder (h : J.1.fst = 0) (h' : J.1.snd ≤ 1) :
    G.leftIncl h h' ∘ G.left.collarCylinder J (.inl rfl) =
      G.cylinderIncl (Icc_subset_Icc h.ge h') :=
  rfl

theorem rightIncl_comp_collarCylinder (h : 0 ≤ J.1.fst) (h' : J.1.snd = 1) :
    G.rightIncl h h' ∘ G.right.collarCylinder J (.inr rfl) =
      G.cylinderIncl (Icc_subset_Icc h h'.le) :=
  funext fun q =>
    Subtype.ext (cons_eq_cons_iff.2 ⟨rfl, (G.isCover.apply_eq (Y.cylinderProj J q)).symm⟩)

end Compatibility

section Cover

variable {t : ℝ} (h : 0 < t) (h' : t < 1)

theorem leftIncl_comp_collarIncl {s : ℝ} (hs : 0 < s) (hst : s < t) :
    G.leftIncl (J := .mk (hs.trans hst)) rfl h'.le ∘ G.left.collarIncl (J := .mk hs)
      (hm := .inl rfl) (OneBall.subset_left hs hst) = G.leftIncl rfl (hst.trans h').le :=
  rfl

theorem rightIncl_comp_collarIncl {s : ℝ} (hts : t < s) (hs : s < 1) :
    G.rightIncl (J := .mk (hts.trans hs)) h.le rfl ∘ G.right.collarIncl (J := .mk hs)
      (hm := .inr rfl) (OneBall.subset_right hts hs) = G.rightIncl (h.trans hts).le rfl :=
  rfl

/-- The two parts below and above the height `t` cover `M ∪ Y × [0, 1] ∪ M'`. -/
theorem exists_isCover_stretch :
    ∃ e e', Manifold.incl _ ∘ e =
        G.left.collarCylinder (.mk h) (.inl rfl) ∘ Y.cylinderEnd (.mk h) ∧
      Manifold.incl _ ∘ e' = G.right.collarCylinder (.mk h') (.inr rfl) ∘ Y.cylinderStart (.mk h') ∧
      IsCover (G.leftIncl (J := .mk h) rfl h'.le) (G.rightIncl (J := .mk h') h.le rfl) e e' := by
  refine exists_isCover (G.isPL_leftIncl _ _) (G.isPL_rightIncl _ _) (G.leftIncl_injective _ _)
    (G.rightIncl_injective _ _) (fun q => ?_)
    ((G.left.isPL_collarCylinder _ _).comp (Y.isPL_cylinderEnd _))
    ((G.right.isPL_collarCylinder _ _).comp (Y.isPL_cylinderStart _))
    ((G.left.collarCylinder_injective _ _).comp (Y.cylinderEnd_injective _))
    ((G.right.collarCylinder_injective _ _).comp (Y.cylinderStart_injective _))
    (fun y => G.left.mem_range_collar_right_incl.2 (.inr (.inl ⟨y, rfl⟩)))
    (fun y => G.right.mem_range_collar_left_incl.2 (.inr (.inl ⟨y, rfl⟩)))
    fun x y => ⟨fun hxy => ?_, ?_⟩
  · obtain (⟨h0, _, ⟨x, rfl⟩, hx⟩ | ⟨hs, _, ⟨y, rfl⟩, hy⟩) | ⟨h1, _, ⟨x, rfl⟩, hx⟩ := q.2
    · exact .inl ⟨⟨Fin.cons 0 x.1, .inl ⟨rfl, x.2⟩⟩,
        Subtype.ext ((congrArg _ hx).trans (cons_tail_eq h0))⟩
    · have hq (J : OneBall) (hJ : J.carrier ⊆ Icc 0 1) (hs : (G.height q).1 ∈ J.carrier) :
          G.cylinderIncl hJ ⟨Fin.cons (G.height q).1 y.1, hs, y.2⟩ = q :=
        Subtype.ext ((congrArg _ hy).trans (Fin.cons_self_tail q.1))
      rcases le_total (G.height q).1 t with hqt | hqt
      · exact .inl ⟨G.left.collarCylinder _ _ _,
          (congrFun (G.leftIncl_comp_collarCylinder rfl h'.le) _).trans
            (hq (.mk h) (Icc_subset_Icc_right h'.le) ⟨hs.1, hqt⟩)⟩
      · exact .inr ⟨G.right.collarCylinder _ _ _,
          (congrFun (G.rightIncl_comp_collarCylinder h.le rfl) _).trans
            (hq (.mk h') (Icc_subset_Icc_left h.le) ⟨hqt, hs.2⟩)⟩
    · exact .inr ⟨⟨Fin.cons 1 x.1, .inl ⟨rfl, x.2⟩⟩,
        Subtype.ext ((congrArg _ hx).trans (cons_tail_eq h1))⟩
  · obtain ⟨h1, h2⟩ := cons_eq_cons_iff.1 (congrArg Subtype.val hxy)
    obtain ⟨p, hp, hp'⟩ := (G.inl_eq_inr_iff _ _).1 h2
    have hx : (G.left.collarHeight x).1 = t :=
      le_antisymm (G.left.collarHeight x).2.2 (h1 ▸ (G.right.collarHeight y).2.1)
    exact ⟨p, BoundaryPart.collar_ext hx hp, BoundaryPart.collar_ext (h1.symm.trans hx) hp'⟩
  · rintro ⟨p, rfl, rfl⟩
    exact Subtype.ext (cons_eq_cons_iff.2 ⟨rfl, G.isCover.apply_eq p⟩)

end Cover

section Boundary

/-- The rest of the boundary of `M`, in `M ∪ Y × [0, 1] ∪ M'`. -/
def leftRest (y : G.left.rest) : G.stretch :=
  ⟨Fin.cons 0 (G.inl (M.incl (G.left.restIncl y))).1, .inl (.inl ⟨rfl, _, ⟨_, rfl⟩, rfl⟩)⟩

/-- The rest of the boundary of `M'`, in `M ∪ Y × [0, 1] ∪ M'`. -/
def rightRest (y : G.right.rest) : G.stretch :=
  ⟨Fin.cons 1 (G.inr (M'.incl (G.right.restIncl y))).1, .inr ⟨rfl, _, ⟨_, rfl⟩, rfl⟩⟩

/-- The side of the cylinder, in `M ∪ Y × [0, 1] ∪ M'`. -/
def side : Y.bdry.cylinder .unit → G.stretch :=
  G.cylinderIncl (J := .unit) subset_rfl ∘ Y.cylinderSide .unit

/-- The boundary of `M ∪ Y × [0, 1] ∪ M'`. -/
theorem mem_range_stretch_incl {q : G.stretch} : q ∈ range G.stretch.incl ↔
    q ∈ range G.leftRest ∨ q ∈ range G.rightRest ∨ q ∈ range G.side := by
  have hrim (y : Y) : (G.inl (M.incl (G.left.incl y))).1 ∈ rimSet k G.seamSet ↔
      y.1 ∈ Y.bdry.carrier :=
    (mem_rimSet_image (G.isPL_inl.comp (M.isPL_incl.comp G.left.isPL_incl)) (G.inl_injective.comp
      (M.incl_injective.comp G.left.incl_injective))).trans Y.mem_bdry_carrier.symm
  refine Manifold.mem_range_incl.trans ((G.isLocallyCube_stretchSet q.2).2.trans
    (or_congr ⟨?_, ?_⟩ (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)))
  · rintro ⟨h, _, ⟨y, rfl⟩, hy⟩
    exact ⟨y, Subtype.ext ((congrArg _ hy).trans (cons_tail_eq h))⟩
  · rintro ⟨y, rfl⟩
    exact ⟨rfl, _, ⟨y, rfl⟩, rfl⟩
  · rintro ⟨h, _, ⟨y, rfl⟩, hy⟩
    exact ⟨y, Subtype.ext ((congrArg _ hy).trans (cons_tail_eq h))⟩
  · rintro ⟨y, rfl⟩
    exact ⟨rfl, _, ⟨y, rfl⟩, rfl⟩
  · rintro ⟨h, hy⟩
    obtain ⟨_, ⟨y, rfl⟩, hy'⟩ := rimSet_subset _ hy
    exact ⟨⟨Fin.cons (G.height q).1 y.1, h, (hrim y).1 (hy' ▸ hy)⟩,
      Subtype.ext ((congrArg _ hy').trans (Fin.cons_self_tail q.1))⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.2.1, (hrim _).2 y.2.2⟩

end Boundary

end GluedAlong

end PLBlob
