import Canon.Lemmas.HigherFusion.Ribbon.Bun.Basic
import Canon.Lemmas.HigherFusion.Ribbon.Bun.LinkMaps
import Canon.Lemmas.HigherFusion.Ribbon.Bun.TotalSpaces
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Unzips

/-!
# Spaces with local models are total spaces

The link maps of the local models of a space over the simplex fit together to link maps of its
unzips.  If these are fibre bundles over the strata of the simplex, then they are a resolved bundle
whose total space is the given space.

## Main definitions

* `HigherFusion.LocalModels.link`: the link maps.
* `HigherFusion.LocalModels.IsEmbedded`: an unzip as a family of manifolds with walls.

## Main results

* `HigherFusion.LocalModels.exists_bundle`: a space with local models is a total space.
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion.LocalModels

open ParameterSpace (cube)
open Region (face lower)
open WalledBundle (toTotal base toTotal_eq_totalPoint)

variable {P : ParameterSpace} {n : ℕ} {X ι : Type} [TopologicalSpace X] {L : LocalModels P n X ι}
  {j : Fin (n + 1)} {a b : ι} [T2Space X]

variable {i : Fin (n + 1)}

omit [T2Space X] in
/-- The link maps of a model keep the part over the chart. -/
theorem toUnzip_mem_piece {y : (L.bundle a).overFace i j} (hy : y.1 ∈ L.piece j a) :
    (L.bundle a).toUnzip i j y ∈ L.piece i a :=
  (congrArg (· ∈ (L.chart a).target) (WalledBundle.toTotal_toUnzip y.2)).mpr hy

omit [T2Space X] in
/-- The link maps of a model keep the point of `X`. -/
theorem under_toUnzip (y : (L.bundle a).overFace i j) :
    L.under i a ((L.bundle a).toUnzip i j y) = L.under j a y.1 :=
  congrArg (L.chart a).symm (WalledBundle.toTotal_toUnzip y.2)

/-- The link maps of the models agree. -/
theorem near_toUnzip {y : (L.bundle a).overFace i j} {y' : (L.bundle b).overFace i j}
    (hy : y.1 ∈ L.piece j a) (hy' : y'.1 ∈ L.piece j b) (h : L.near j a y.1 = L.near j b y'.1) :
    L.near i a ((L.bundle a).toUnzip i j y) = L.near i b ((L.bundle b).toUnzip i j y') := by
  classical
  obtain ⟨g, hgy, -, hgc, hg⟩ := exists_eq_near_eq hy hy' h
  have hb : L.under i a ((L.bundle a).toUnzip i j y) ∈ (L.chart b).source := by
    rw [under_toUnzip, under_eq hy hy' h]
    exact (L.chart b).map_target hy'
  obtain ⟨k, -, hkc, hk⟩ := exists_near_eq (toUnzip_mem_piece hy) hb
  refine hk.self_of_nhds.2.2.trans (congrArg (L.near i b) ?_)
  let g' (x : (L.bundle a).overFace i j) : (L.bundle b).overFace i j :=
    if h : g x.1 ∈ (L.bundle b).overFace i j then ⟨g x.1, h⟩ else y'
  have hg1 := (continuous_subtype_val.tendsto y).eventually (hg.and (isOpen_piece.mem_nhds hy))
  have hg2 : ∀ᶠ x in 𝓝 y, (g' x).1 = g x.1 := by
    filter_upwards [hg1] with x hx
    exact congrArg Subtype.val (dif_pos
      ⟨x.2.1, (congrArg (fun b => b.2 ∈ face i j) hx.1.1).mpr x.2.2⟩)
  have hgy' : g' y = y' := Subtype.ext (hg2.self_of_nhds.trans hgy)
  have hgc' : ContinuousAt g' y := IsInducing.subtypeVal.continuousAt_iff.2
    ((hgc.comp continuous_subtype_val.continuousAt).congr (hg2.mono fun _ h => h.symm))
  have := mem_closure_iff_nhdsWithin_neBot.1 ((L.bundle a).dense_overFace i j y)
  have := (P.prod (cube i)).t2Space
  refine tendsto_nhds_unique (f := fun x => k ((L.bundle a).toUnzip i j x))
    (l := 𝓝[{x | ∀ k, ((L.bundle a).toUnzip i j x).1.2.2 k ∈ Ioc 0 1}] y)
    ((hkc.comp WalledBundle.continuous_toUnzip.continuousAt).mono_left nhdsWithin_le_nhds) ?_
  have h1 : Tendsto (fun x => (L.bundle b).toUnzip i j (g' x)) (𝓝 y)
      (𝓝 ((L.bundle b).toUnzip i j y')) := by
    have h2 := (WalledBundle.continuous_toUnzip (X := L.bundle b) (i := i) (j := j)).continuousAt
      (x := g' y)
    rw [hgy'] at h2
    exact h2.tendsto.comp (hgy' ▸ hgc')
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hg1.and hg2), nhdsWithin_le_nhds
    ((WalledBundle.continuous_toUnzip.tendsto y).eventually hk)] with x hx ⟨⟨⟨h2, h3, h4⟩, h5⟩, h6⟩
      ⟨h7, h8, h9⟩
  have h10 : (g' x).1 ∈ L.piece j b := h6 ▸ h3
  have h11 : (g' x).1.1.2 = x.1.1.2 := (congrArg (fun z => z.1.2) h6).trans h2
  refine injOn_under ⟨fun l => ?_, toUnzip_mem_piece h10⟩ ⟨fun l => ?_, h8⟩ ?_
  · exact (congrArg (fun b => b.2 (l.castLE x.2.1) ∈ Ioc 0 1) h11).mpr (hx l)
  · exact (congrArg (fun b => b.2 l ∈ Ioc 0 1) h7).mpr (hx l)
  · rw [under_toUnzip, h6, ← under_eq h5 h3 h4, ← under_eq (toUnzip_mem_piece h5) h8 h9,
      under_toUnzip]

/-- The parameters depend continuously on the point. -/
theorem continuous_param : Continuous (param : L.Unzip j → _) :=
  Continuous.quotient_lift (continuous_sigma fun _ =>
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _

/-- The images under the link maps of the models are the same. -/
theorem exists_link (hij : i ≤ j) (q : {q : L.Unzip j // param q ∈ {b | b.2 ∈ face i j}}) :
    ∃ q' : L.Unzip i, ∀ (a : ι) (y : L.piece j a) (hy : y.1 ∈ (L.bundle a).overFace i j),
      L.ofPiece j a y = q.1 → q' = L.ofPiece i a ⟨_, toUnzip_mem_piece (y := ⟨y.1, hy⟩) y.2⟩ := by
  obtain ⟨q, hq⟩ := q
  obtain ⟨a, y, rfl⟩ := exists_ofPiece_eq q
  exact ⟨L.ofPiece i a ⟨_, toUnzip_mem_piece (y := ⟨y.1, hij, hq⟩) y.2⟩, fun b y' hy' h =>
    ofPiece_eq_ofPiece.2 (near_toUnzip (y := ⟨y.1, hij, hq⟩) (y' := ⟨y'.1, hy'⟩) y.2 y'.2
      (ofPiece_eq_ofPiece.1 h.symm))⟩

/-- The glued link map. -/
def link (hij : i ≤ j) (q : {q : L.Unzip j // param q ∈ {b | b.2 ∈ face i j}}) : L.Unzip i :=
  (exists_link hij q).choose

/-- The glued link map in a chart. -/
theorem link_ofPiece (hij : i ≤ j) (y : L.piece j a) (hy : y.1.1.2.2 ∈ face i j) :
    link hij ⟨L.ofPiece j a y, hy⟩ =
      L.ofPiece i a ⟨_, toUnzip_mem_piece (y := ⟨y.1, hij, hy⟩) y.2⟩ :=
  (exists_link hij ⟨L.ofPiece j a y, hy⟩).choose_spec a y _ rfl

/-- The glued link maps keep the point of `X`. -/
theorem toSpace_link (hij : i ≤ j) (q : {q : L.Unzip j // param q ∈ {b | b.2 ∈ face i j}}) :
    toSpace (link hij q) = toSpace q.1 := by
  obtain ⟨q, hq⟩ := q
  obtain ⟨a, y, rfl⟩ := exists_ofPiece_eq q
  exact (congrArg toSpace (link_ofPiece hij y hq)).trans (under_toUnzip ⟨y.1, hij, hq⟩)

/-- The glued link maps lie over the projections of the cubes. -/
theorem param_link (hij : i ≤ j) (q : {q : L.Unzip j // param q ∈ {b | b.2 ∈ face i j}}) :
    param (link hij q) = Prod.map id (lower hij) (param q.1) := by
  obtain ⟨q, hq⟩ := q
  obtain ⟨a, y, rfl⟩ := exists_ofPiece_eq q
  exact congrArg param (link_ofPiece hij y hq)

/-- The glued link maps are continuous. -/
theorem continuous_link (hij : i ≤ j) : Continuous (link (L := L) hij) := by
  refine continuous_iff_continuousAt.2 fun ⟨q, hq⟩ => ?_
  obtain ⟨a, y, rfl⟩ := exists_ofPiece_eq q
  have h1 := (isOpenEmbedding_ofPiece (L := L) (j := j) a).restrictPreimage
    {q | param q ∈ {b | b.2 ∈ face i j}}
  refine (h1.continuousAt_iff (x := ⟨y, hq⟩)).1 (Continuous.continuousAt ?_)
  refine Continuous.congr (f := fun z => L.ofPiece i a
    ⟨_, toUnzip_mem_piece (y := ⟨z.1.1, hij, z.2⟩) z.1.2⟩) ?_
      fun z => (link_ofPiece hij z.1 z.2).symm
  exact (isOpenEmbedding_ofPiece a).continuous.comp (Continuous.subtype_mk
    (WalledBundle.continuous_toUnzip.comp (by fun_prop)) _)

/-- The glued link maps are proper. -/
theorem isProperMap_link (hij : i ≤ j) : IsProperMap (link (L := L) hij) := by
  refine isProperMap_of_comp_of_t2 (continuous_link hij) continuous_toSpace ?_
  rw [show toSpace ∘ link hij = toSpace ∘ Subtype.val from funext (toSpace_link hij)]
  exact isProperMap_toSpace.comp (IsClosed.isClosedEmbedding_subtypeVal
    ((Region.isClosed_face i j).preimage (continuous_snd.comp continuous_param))).isProperMap

/-- The glued unzip as a family `V` of manifolds with walls, with the positions `e`. -/
structure IsEmbedded (V : WalledFamily (P.prod (cube j))) (e : L.Unzip j → Fin V.dim → ℝ) :
    Prop where
  isManifold : V.IsManifold (overCube P j)
  isEmbedding : IsEmbedding fun q => (e q, param q)
  range_eq : range (fun q => (e q, param q)) = V.space
  mem_wall : ∀ q, (e q, param q) ∈ V.wall ↔ q ∈ wall
  isSmoothAlong : ∀ a, ∀ q ∈ range (L.ofPiece j a),
    (P.prod (cube j)).IsSmoothAlong param (L.position j a) e q ∧
      (P.prod (cube j)).IsSmoothAlong param e (L.position j a) q

variable (L j) in
/-- The glued unzips are families of manifolds with walls. -/
theorem exists_isEmbedded [Countable ι] [FiniteDimensional ℝ P.Vec] :
    ∃ (V : WalledFamily (P.prod (cube j))) (e : L.Unzip j → Fin V.dim → ℝ), IsEmbedded V e :=
  have ⟨V, e, h1, h2, h3, h4, h5⟩ := (isWalledCover (L := L) (j := j)).exists_isManifold
    (isClosed_overCube P j)
  ⟨V, e, h1, h2, h3, h4, h5⟩

/-- The glued link maps are link maps. -/
theorem IsEmbedded.exists_isLinkMap (hij : i ≤ j) {V : WalledFamily (P.prod (cube j))}
    {e : L.Unzip j → Fin V.dim → ℝ} (he : IsEmbedded V e) {V' : WalledFamily (P.prod (cube i))}
    {e' : L.Unzip i → Fin V'.dim → ℝ} (he' : IsEmbedded V' e') :
    ∃ k, V.IsLinkMap V' (Prod.map id (lower hij)) {b | b.2 ∈ face i j} k ∧
      ∀ q : {q : L.Unzip j // param q ∈ {b | b.2 ∈ face i j}}, k (e q, param q.1) =
        e' (link hij q) := by
  refine WalledFamily.isLinkMap_of_pieces (Region.isSmooth_lower hij) he.isManifold.subset
    he.isEmbedding he.range_eq he'.isEmbedding he'.range_eq (isProperMap_link hij) (param_link hij)
      fun ⟨q, hq⟩ => ?_
  obtain ⟨a, y, rfl⟩ := exists_ofPiece_eq q
  have hl := link_ofPiece hij y hq
  refine ⟨(L.bundle a).unzip j, (L.bundle a).unzip i, (L.bundle a).link i j hij, L.position j a,
    L.position i a, (L.bundle a).isLinkMap i j hij, isWalledCover.map_nhds a _ ⟨y, rfl⟩,
    isWalledCover.map_nhds a _ ⟨_, hl.symm⟩, ?_, ?_, (he.isSmoothAlong a _ ⟨y, rfl⟩).1,
    (he.isSmoothAlong a _ ⟨y, rfl⟩).2, (he'.isSmoothAlong a _ ⟨_, hl.symm⟩).1,
    (he'.isSmoothAlong a _ ⟨_, hl.symm⟩).2, ?_⟩
  · filter_upwards [(isOpenEmbedding_ofPiece a).isOpen_range.mem_nhds ⟨y, rfl⟩] with z hz
    exact (he.mem_wall z).trans (isWalledCover.mem_wall a z hz)
  · filter_upwards [(isOpenEmbedding_ofPiece a).isOpen_range.mem_nhds ⟨_, hl.symm⟩] with z hz
    exact (he'.mem_wall z).trans (isWalledCover.mem_wall a z hz)
  · filter_upwards [(continuous_subtype_val.tendsto _).eventually
      ((isOpenEmbedding_ofPiece a).isOpen_range.mem_nhds ⟨y, rfl⟩)] with ⟨z, hz⟩ ⟨y', hy'⟩
    subst hy'
    exact (congrArg (L.position i a) (link_ofPiece hij y' hz)).trans ((position_ofPiece _).trans
      (congrArg (fun p => (L.bundle a).link i j hij (p, y'.1.1.2)) (position_ofPiece y').symm))

/-- The glued link map of the whole unzip is the identity. -/
theorem link_self (q : {q : L.Unzip j // param q ∈ {b | b.2 ∈ face j j}}) :
    link le_rfl q = q.1 := by
  obtain ⟨q, hq⟩ := q
  obtain ⟨a, y, rfl⟩ := exists_ofPiece_eq q
  exact (link_ofPiece le_rfl y hq).trans (congrArg (L.ofPiece j a) (Subtype.ext (Subtype.ext
    (Prod.ext ((L.bundle a).refl j y.1 y.1.2) rfl))))

/-- Composites of the glued link maps. -/
theorem link_link {k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) {q : L.Unzip k}
    (hq : param q ∈ {b | b.2 ∈ face j k}) (hq' : param q ∈ {b | b.2 ∈ face i k})
    (h : param (link hjk ⟨q, hq⟩) ∈ {b | b.2 ∈ face i j}) :
    link hij ⟨link hjk ⟨q, hq⟩, h⟩ = link (hij.trans hjk) ⟨q, hq'⟩ := by
  obtain ⟨a, y, rfl⟩ := exists_ofPiece_eq q
  have h1 := link_ofPiece hjk y hq
  have h2 : param (L.ofPiece j a ⟨_, toUnzip_mem_piece (y := ⟨y.1, hjk, hq⟩) y.2⟩) ∈
      {b | b.2 ∈ face i j} := h1 ▸ h
  have h3 : link hij ⟨link hjk ⟨L.ofPiece k a y, hq⟩, h⟩ = link hij ⟨_, h2⟩ :=
    congrArg (link hij) (Subtype.ext h1)
  refine h3.trans ((link_ofPiece hij _ h2).trans ((congrArg (L.ofPiece i a) ?_).trans
    (link_ofPiece (hij.trans hjk) y hq').symm))
  exact Subtype.ext (Subtype.ext (Prod.ext
    ((L.bundle a).trans i j k hij hjk y.1 y.1.2 hq' hq) rfl))

/-- Points of the unzips over the strata are determined by their points in `X`. -/
theorem eq_of_toSpace_eq {q : L.Unzip i} {q' : L.Unzip j} (hq : param q ∈ overStratum P i)
    (hq' : param q' ∈ overStratum P j) (h : toSpace q = toSpace q') :
    (⟨i, q⟩ : Σ j, L.Unzip j) = ⟨j, q'⟩ := by
  obtain ⟨a, y, rfl⟩ := exists_ofPiece_eq q
  obtain ⟨y', rfl⟩ := range_ofPiece.ge
    ((congrArg (· ∈ (L.chart a).source) h).mp ((L.chart a).map_target y.2))
  have h1 := (L.chart a).symm.injOn y.2 y'.2 h
  rw [toTotal_eq_totalPoint hq, toTotal_eq_totalPoint hq'] at h1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj h1
  have h3 : y = y' := Subtype.ext (Subtype.ext (congrArg Subtype.val (eq_of_heq h2) :))
  rw [h3]

/-- Every point of `X` lies over a stratum. -/
theorem exists_toSpace_eq (x : X) : ∃ j, ∃ q : L.Unzip j, param q ∈ overStratum P j ∧
    toSpace q = x := by
  obtain ⟨a, ha⟩ := L.exists_mem_source x
  have h1 : toTotal ⟨_, (L.chart a x).2.2.1⟩ = L.chart a x := toTotal_eq_totalPoint
    (x := ⟨_, (L.chart a x).2.2.1⟩) (L.chart a x).2.2.2
  refine ⟨_, L.ofPiece _ a ⟨⟨_, (L.chart a x).2.2.1⟩, ?_⟩, (L.chart a x).2.2.2, ?_⟩
  · exact (congrArg (· ∈ (L.chart a).target) h1).mpr ((L.chart a).map_source ha)
  · exact (congrArg (L.chart a).symm h1).trans ((L.chart a).left_inv ha)

/-- The parameters lie in the cube. -/
theorem param_mem (q : L.Unzip j) : param q ∈ overCube P j := by
  obtain ⟨a, y, rfl⟩ := exists_ofPiece_eq q
  exact WalledBundle.mem_overCube y.1.2

/-- The unzips lie over the simplex. -/
theorem proj_toSpace (q : L.Unzip j) :
    L.proj (toSpace q) = overSimplex j ⟨param q, param_mem q⟩ := by
  obtain ⟨a, y, rfl⟩ := exists_ofPiece_eq q
  exact (L.base_chart a _ ((L.chart a).map_target y.2)).symm.trans
    ((congrArg base ((L.chart a).right_inv y.2)).trans (WalledBundle.base_toTotal y.1))

/-- Over the strata the walls of the unzips are those of `X`. -/
theorem toSpace_mem_walls {q : L.Unzip j} (hq : param q ∈ overStratum P j) :
    toSpace q ∈ L.walls ↔ q ∈ wall := by
  obtain ⟨a, y, rfl⟩ := exists_ofPiece_eq q
  refine ((L.mem_walls a _ ((L.chart a).map_target y.2)).symm.trans ?_).trans (mem_wall_iff y.2)
  rw [(L.chart a).right_inv y.2, toTotal_eq_totalPoint hq]
  rfl

/-- The glued unzip is the family as a space. -/
def IsEmbedded.homeomorph {V : WalledFamily (P.prod (cube j))} {e : L.Unzip j → Fin V.dim → ℝ}
    (he : IsEmbedded V e) : L.Unzip j ≃ₜ V.space :=
  he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr he.range_eq)

variable (L) in
/-- **A space with local models has a resolution.** -/
theorem exists_bundle [Countable ι] [FiniteDimensional ℝ P.Vec]
    (hF : ∀ j V, ∀ e : L.Unzip j → _, IsEmbedded V e →
      (V.withFrame 0).IsFibreBundle (overStratum P j)) :
    ∃ (B : WalledBundle P n) (φ : B.TotalSpace ≃ₜ X) (e : ∀ j, L.Unzip j → Fin (B.unzip j).dim → ℝ)
      (he : ∀ j, IsEmbedded (B.unzip j) (e j)), ∀ j q, φ (toTotal ((he j).homeomorph q)) =
        toSpace q := by
  have h := fun j => L.exists_isEmbedded j
  choose V e he using h
  choose k hk hke using fun i j (h : i ≤ j) => (he j).exists_isLinkMap h (he i)
  have refl : ∀ j, ∀ w ∈ (V j).space, k j j le_rfl w = w.1 := fun j w hw => by
    obtain ⟨q, rfl⟩ := (he j).range_eq.ge hw
    have hq : param q ∈ {b | b.2 ∈ face j j} :=
      ⟨(he j).isManifold.mem_base hw, fun h => absurd h (lt_irrefl _)⟩
    exact (hke j j le_rfl ⟨q, hq⟩).trans (congrArg (e j) (link_self ⟨q, hq⟩))
  have trans : ∀ (i j l : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ l), ∀ w ∈ (V l).space,
      w.2.2 ∈ face i l → w.2.2 ∈ face j l →
        k i j h (k j l h' w, w.2.1, lower h' w.2.2) = k i l (h.trans h') w := by
    intro i j l h h' w hw hi hj
    obtain ⟨q, rfl⟩ := (he l).range_eq.ge hw
    have h1 := hke j l h' ⟨q, hj⟩
    have h2 : param (link h' ⟨q, hj⟩) ∈ {b | b.2 ∈ face i j} := by
      rw [param_link]
      exact Region.lower_mem_face h' hi
    have h3 := hke i j h ⟨_, h2⟩
    rw [param_link] at h3
    beta_reduce
    rw [h1]
    exact h3.trans ((congrArg (e i) (link_link h h' hj hi h2)).trans (hke i l _ ⟨q, hi⟩).symm)
  let B : WalledBundle P n := ⟨V, k, fun j => (he j).isManifold, fun j => hF j _ _ (he j), hk, refl,
    trans⟩
  have hl : ∀ i j (x : B.overFace i j), toSpace ((he i).homeomorph.symm (B.toUnzip i j x)) =
      toSpace ((he j).homeomorph.symm x.1) := by
    rintro i j ⟨x, hij, hx⟩
    obtain ⟨q, rfl⟩ := (he j).homeomorph.surjective x
    rw [Homeomorph.symm_apply_apply, ← toSpace_link hij ⟨q, hx⟩]
    refine congrArg toSpace ((Homeomorph.symm_apply_eq _).2 (Subtype.ext (Prod.ext ?_ ?_)))
    exacts [hke i j hij ⟨q, hx⟩, (param_link hij ⟨q, hx⟩).symm]
  obtain ⟨φ, hφ⟩ := WalledBundle.exists_homeomorph (Y := B)
    (t := fun j => toSpace ∘ (he j).homeomorph.symm)
    (fun j => isProperMap_toSpace.comp (he j).homeomorph.symm.isProperMap) hl
    (fun i j x y hx hy h => by
      obtain ⟨q, rfl⟩ := (he i).homeomorph.surjective x
      obtain ⟨q', rfl⟩ := (he j).homeomorph.surjective y
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply] at h
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj (eq_of_toSpace_eq hx hy h)
      obtain rfl := eq_of_heq h'
      rfl) fun x => by
        obtain ⟨j, q, -, rfl⟩ := L.exists_toSpace_eq x
        exact ⟨j, (he j).homeomorph q, congrArg toSpace ((he j).homeomorph.symm_apply_apply q)⟩
  exact ⟨B, φ, e, he, fun j q => (hφ j _).trans
    (congrArg toSpace ((he j).homeomorph.symm_apply_apply q))⟩

end HigherFusion.LocalModels

end
