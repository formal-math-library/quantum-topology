import Canon.Lemmas.CobordismSingularities.ConeCollar

/-!
# The cones over the open strata of a glued space

In the space glued from all strata of a configuration the open strata are subspaces, the deep ones
together are closed, and the wall over the open stratum of codimension `i + 1` has a cone: a map
from its product with an interval `[0, w)` that is the projection to the stratum at `0`, an open
embedding elsewhere and, with the stratum, a quotient map onto an open set.

## Main definitions

* `CobordismSingularities.ConeSpace.squash h hc`: collapsing the walls of the codimensions above
  `c` and at most `c'`.
* `CobordismSingularities.ConeSpace.openStratum h j`: the open stratum `j` in the glued space.
* `CobordismSingularities.ConeSpace.OpenWall h i`: the wall over the open stratum `i + 1`.
* `CobordismSingularities.ConeSpace.cone hw`: the map from the cone on it.

## Main results

* `CobordismSingularities.ConeSpace.isOpenEmbedding_squash`: off those walls it is an open
  embedding.
* `CobordismSingularities.ConeSpace.isEmbedding_openStratum`: the open strata are subspaces.
* `CobordismSingularities.ConeSpace.isClosed_le_idx`: the deep strata are closed.
* `CobordismSingularities.ConeSpace.cone_zero`: at the vertex the map is the projection.
* `CobordismSingularities.ConeSpace.isOpenEmbedding_cone`: elsewhere it is an open embedding.
* `CobordismSingularities.ConeSpace.isQuotientMap_cone`: with the stratum it is a quotient map onto
  an open set.
-/

open HigherBord Topology Set

namespace CobordismSingularities.ConeSpace

/-- A quotient map followed by a map that is an open embedding on an open set `V`, seen from a
space that is the part of the source over `V`, is a quotient map onto an open set. -/
theorem isQuotientMap_rangeFactorization_of_isOpenEmbedding {X' X Y Z : Type*}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {g : X' → X} {f : X → Y} {ι : Y → Z} {V : Set Y} (hg : IsOpenEmbedding g)
    (hf : IsQuotientMap f) (hι : IsOpenEmbedding (V.domRestrict ι))
    (hgV : Set.range g = f ⁻¹' V) :
    IsOpen (Set.range (ι ∘ f ∘ g)) ∧ IsQuotientMap (Set.rangeFactorization (ι ∘ f ∘ g)) := by
  have hmem : ∀ x, f (g x) ∈ V := fun x => (hgV ▸ Set.mem_range_self x : g x ∈ f ⁻¹' V)
  have hcont : Continuous (ι ∘ f ∘ g) := by
    have : Continuous fun x => (⟨f (g x), hmem x⟩ : V) :=
      (hf.continuous.comp hg.continuous).subtype_mk _
    exact hι.continuous.comp this
  have himage : ∀ s : Set Z, IsOpen ((ι ∘ f ∘ g) ⁻¹' s) → IsOpen (s ∩ Set.range (ι ∘ f ∘ g)) := by
    intro s hs
    have e : f ⁻¹' (Subtype.val '' ((V.domRestrict ι) ⁻¹' s)) = g '' ((ι ∘ f ∘ g) ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨v, hv, hx⟩
        obtain ⟨x', rfl⟩ : x ∈ Set.range g := hgV ▸ (show f x ∈ V from hx ▸ v.2)
        exact ⟨x', show ι (f (g x')) ∈ s from hx ▸ hv, rfl⟩
      · rintro ⟨x', hx', rfl⟩
        exact ⟨⟨f (g x'), hmem x'⟩, hx', rfl⟩
    have hO : IsOpen (Subtype.val '' ((V.domRestrict ι) ⁻¹' s)) := by
      rw [← hf.isOpen_preimage, e]
      exact hg.isOpenMap _ hs
    convert hι.isOpenMap _ (hO.preimage continuous_subtype_val) using 1
    ext z
    constructor
    · rintro ⟨hz, x', rfl⟩
      exact ⟨⟨f (g x'), hmem x'⟩, ⟨⟨f (g x'), hmem x'⟩, hz, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨v', hv', e'⟩, rfl⟩
      obtain rfl := Subtype.ext e'
      obtain ⟨x, hx⟩ := hf.surjective v'.1
      obtain ⟨x', rfl⟩ : x ∈ Set.range g := hgV ▸ (show f x ∈ V from hx ▸ v'.2)
      exact ⟨hv', x', congrArg ι hx⟩
  refine ⟨by simpa using himage Set.univ (by simp), isCoinducing_iff.2 fun t =>
    ⟨fun ht => ?_, fun ht => ht.preimage (hcont.subtype_mk _)⟩, Set.rangeFactorization_surjective⟩
  have e : (ι ∘ f ∘ g) ⁻¹' (Subtype.val '' t) = Set.rangeFactorization (ι ∘ f ∘ g) ⁻¹' t := by
    ext x
    simp [Set.rangeFactorization]
  convert (himage (Subtype.val '' t) (e ▸ ht)).preimage continuous_subtype_val using 1
  ext z
  simp

/-- Finitely many positive continuous functions have a positive continuous lower bound. -/
theorem exists_forall_le {κ A : Type*} [Finite κ] [TopologicalSpace A] {B : Set A}
    (ε : κ → A → ℝ) (hc : ∀ o, ContinuousOn (ε o) B) (hpos : ∀ o, ∀ q ∈ B, 0 < ε o q) :
    ∃ w : A → ℝ, ContinuousOn w B ∧ (∀ q ∈ B, 0 < w q) ∧ ∀ o q, w q ≤ ε o q := by
  have := Fintype.ofFinite κ
  let η : Option κ → A → ℝ := fun o => o.elim (fun _ => 1) ε
  refine ⟨fun q => Finset.univ.inf' Finset.univ_nonempty fun o => η o q,
    ContinuousOn.finset_inf'_apply _ fun o _ => ?_,
    fun q hq => (Finset.lt_inf'_iff _).2 fun o _ => ?_,
    fun o q => Finset.inf'_le (fun o => η o q) (Finset.mem_univ (some o))⟩
  · cases o with
    | none => exact continuousOn_const
    | some o => exact hc o
  · cases o with
    | none => exact one_pos
    | some o => exact hpos o q hq

variable {n k l : ℕ} {P : Fin (k + 1) → Set (TotalInf n l)}
  {B : Set ((Fin n → ℝ) × ExtSimplex l)} (h : IsConfiguration P B) {c c' : ℕ} (hc : c ≤ c')

/-- The strata of codimension at most `c` among those of codimension at most `c'`. -/
def enlarge (a : Pieces P c) : Pieces P c' := ⟨⟨a.1.1, a.1.2.trans hc⟩, a.2⟩

/-- Collapsing the walls of the codimensions above `c` and at most `c'`. -/
noncomputable def squash (a : Space h c) : Space h c' := glue h (enlarge hc (repr h a))

/-- Collapsing after gluing is gluing. -/
theorem squash_glue (a : Pieces P c) : squash h hc (glue h a) = glue h (enlarge hc a) :=
  (eq_comp_glue h (fun b : Pieces P c => glue h (enlarge hc b))
    (fun b i' h1 h2 h3 => (glue_step h (enlarge hc b) i' h1 (h2.trans_le hc) h3).symm) a).symm

/-- The collapse is continuous. -/
theorem continuous_squash : Continuous (squash h hc) := by
  refine (continuous_iff h).2 fun j => ?_
  simp only [squash_glue]
  exact (isQuotientMap_glue h).continuous.comp
    (continuous_sigmaMk (i := (⟨j.1, j.2.trans hc⟩ : {j : Fin (k + 1) // (j : ℕ) ≤ c'}))
      (σ := fun j : {j : Fin (k + 1) // (j : ℕ) ≤ c'} => P j.1))

variable (c c') in
/-- The points on none of the walls of the codimensions above `c` and at most `c'`. -/
def offSet : Set (Space h c) := {a | ∀ i : Fin k, c ≤ i → (i : ℕ) < c' → radialOn h i a ≠ 0}

/-- They form an open set. -/
theorem isOpen_offSet : IsOpen (offSet h c c') := by
  simp only [offSet, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun hi =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_radialOn h hi) continuous_const

/-- Off the walls the collapse changes nothing. -/
theorem squash_of_mem_offSet {a : Space h c} (ha : a ∈ offSet h c c') :
    squash h hc a = ⟨a.idx, a.idx_le.trans hc, a.point, a.mem, fun i h1 h2 =>
      if h' : (i : ℕ) < c then a.offWalls i h1 h' else ha i (not_lt.1 h') h2⟩ :=
  glue_repr h ⟨a.idx, a.idx_le.trans hc, a.point, a.mem, fun i h1 h2 =>
    if h' : (i : ℕ) < c then a.offWalls i h1 h' else ha i (not_lt.1 h') h2⟩

/-- The gluing does not lower the codimension. -/
theorem le_idx_glue (a : Pieces P c) : (a.1.1 : ℕ) ≤ (glue h a).idx := by
  unfold glue
  split_ifs with hS
  · exact (mem_wallsAt.1 ((wallsAt a).max'_mem hS)).1.trans (Nat.le_succ _)
  · exact le_rfl

/-- A point on a wall goes to a stratum at least as deep. -/
theorem lt_idx_glue (a : Pieces P c) {i : Fin k} (hi : (a.1.1 : ℕ) ≤ i) (hic : (i : ℕ) < c)
    (h0 : radial i a.2.1 = 0) : (i : ℕ) < (glue h a).idx := by
  rw [← glue_step h a i hi hic h0]
  exact Nat.lt_of_succ_le (le_idx_glue h (step h a i hi hic h0))

/-- The points off the walls are those that stay in the strata of codimension at most `c`. -/
theorem mem_offSet_iff (a : Space h c) : a ∈ offSet h c c' ↔ ((squash h hc a).idx : ℕ) ≤ c := by
  constructor
  · intro ha
    rw [squash_of_mem_offSet h hc ha]
    exact a.idx_le
  · intro ha i hi hic h0
    exact absurd (lt_idx_glue h (enlarge hc (repr h a)) (a.idx_le.trans hi) hic h0)
      (not_lt.2 (ha.trans hi))

/-- Off the walls the collapse is an open embedding. -/
theorem isOpenEmbedding_squash :
    IsOpenEmbedding fun a : offSet h c c' => squash h hc a.1 := by
  refine .of_continuous_injective_isOpenMap
    ((continuous_squash h hc).comp continuous_subtype_val) ?_ fun W hW => ?_
  · intro a b e
    have e' : squash h hc a.1 = squash h hc b.1 := e
    rw [squash_of_mem_offSet h hc a.2, squash_of_mem_offSet h hc b.2] at e'
    exact Subtype.ext (space_ext h
      (congrArg (fun c : Space h c' => c.idx) e' :)
      (congrArg (fun c : Space h c' => c.point) e' :))
  obtain ⟨D, hD, rfl⟩ := isOpen_induced_iff.1 hW
  rw [← (isQuotientMap_glue h).isOpen_preimage, isOpen_sigma_iff]
  rintro ⟨j, hj⟩
  by_cases hji : (j : ℕ) ≤ c
  · have hD' := ((isQuotientMap_glue h).isOpen_preimage.2 (hD.inter (isOpen_offSet h (c' := c'))))
    rw [isOpen_sigma_iff] at hD'
    convert hD' ⟨j, hji⟩ using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, exists_and_left, exists_prop,
      Set.mem_inter_iff]
    have e : glue h (⟨⟨j, hj⟩, x⟩ : Pieces P c') =
        squash h hc (glue h (⟨⟨j, hji⟩, x⟩ : Pieces P c)) := (squash_glue h hc ⟨⟨j, hji⟩, x⟩).symm
    rw [e]
    constructor
    · rintro ⟨a, haD, ha, e⟩
      have hb : glue h (⟨⟨j, hji⟩, x⟩ : Pieces P c) ∈ offSet h c c' := by
        rw [mem_offSet_iff h hc, ← e, ← mem_offSet_iff h hc]
        exact ha
      rw [squash_of_mem_offSet h hc ha, squash_of_mem_offSet h hc hb] at e
      have hag : a = glue h (⟨⟨j, hji⟩, x⟩ : Pieces P c) := space_ext h
        (congrArg (fun c : Space h c' => c.idx) e :) (congrArg (fun c : Space h c' => c.point) e :)
      exact hag ▸ ⟨haD, ha⟩
    · rintro ⟨haD, ha⟩
      exact ⟨_, haD, ha, rfl⟩
  · convert isOpen_empty using 1
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨a, -, e⟩ := hx
    have h1 := (mem_offSet_iff h hc a.1).1 a.2
    rw [show squash h hc a.1 = _ from e] at h1
    exact hji ((le_idx_glue h ⟨⟨j, hj⟩, x⟩).trans h1)

/-- The image of the collapse off the walls consists of the strata of codimension at most `c`. -/
theorem range_squash :
    Set.range (fun a : offSet h c c' => squash h hc a.1) = {b | (b.idx : ℕ) ≤ c} := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    exact (mem_offSet_iff h hc a.1).1 a.2
  · intro hb
    let a : Space h c :=
      ⟨b.idx, hb, b.point, b.mem, fun i h1 h2 => b.offWalls i h1 (h2.trans_le hc)⟩
    have ha : a ∈ offSet h c c' := fun i h1 h2 => b.offWalls i (le_trans hb h1) h2
    exact ⟨⟨a, ha⟩, (squash_of_mem_offSet h hc ha).trans (space_ext h rfl rfl)⟩

/-- The strata of codimension at most `c` form an open set. -/
theorem isOpen_idx_le (c : ℕ) : IsOpen {b : Space h c' | (b.idx : ℕ) ≤ c} := by
  rcases le_total c c' with hc | hc
  · rw [← range_squash h hc]
    exact (isOpenEmbedding_squash h hc).isOpen_range
  · convert isOpen_univ
    exact Set.eq_univ_of_forall fun b => b.idx_le.trans hc

/-- The strata of codimension at least `j` form a closed set. -/
theorem isClosed_le_idx (j : Fin (k + 1)) : IsClosed {b : Space h c' | j ≤ b.idx} := by
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · convert isClosed_univ
    exact Set.eq_univ_of_forall fun b => Fin.le_def.2 (hj ▸ Nat.zero_le _)
  · convert (isOpen_idx_le h (c' := c') ((j : ℕ) - 1)).isClosed_compl
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Fin.le_def]
    omega

/-! ### The open strata -/

/-- Nothing is glued when there are no walls. -/
theorem isEmbedding_glue_zero : IsEmbedding (glue h (c := 0)) := by
  have hinj : Function.Injective (glue h (c := 0)) := by
    refine Function.LeftInverse.injective (g := repr h) fun a => ?_
    unfold glue
    rw [dif_neg]
    · rfl
    · rintro ⟨i, hi⟩
      exact Nat.not_lt_zero _ (mem_wallsAt.1 hi).2.1
  exact (IsOpenEmbedding.of_continuous_injective_isOpenMap (isQuotientMap_glue h).continuous hinj
    ((isQuotientMap_glue h).isCoinducing.isOpenMap_of_injective hinj)).isEmbedding

/-- The deepest stratum is a subspace. -/
theorem isEmbedding_deepest (j : Fin (k + 1)) :
    IsEmbedding fun x : P j => (⟨j, le_rfl, x.1, x.2, fun _ h1 h2 => absurd h2 (not_lt.2 h1)⟩ :
      Space h (j : ℕ)) := by
  induction j using Fin.cases with
  | zero =>
    have e : (fun x : P 0 => (⟨0, le_rfl, x.1, x.2, fun _ _ h2 => absurd h2 (Nat.not_lt_zero _)⟩ :
        Space h 0)) = glue h ∘ Sigma.mk ⟨0, le_rfl⟩ :=
      funext fun x => (glue_repr h (⟨0, le_rfl, x.1, x.2, fun _ _ h2 =>
        absurd h2 (Nat.not_lt_zero _)⟩ : Space h 0)).symm
    have e' := (isEmbedding_glue_zero h).comp (IsEmbedding.sigmaMk
      (σ := fun j : {j : Fin (k + 1) // (j : ℕ) ≤ 0} => P j.1) (i := ⟨0, le_rfl⟩))
    exact e ▸ e'
  | succ i => exact (isClosedEmbedding_stratum h i).isEmbedding

variable (P) in
/-- The points of the stratum `j` off its walls. -/
abbrev OpenPoints (j : Fin (k + 1)) : Type := {x : P j // IsOffWalls k j x.1}

/-- The open stratum is open in the stratum. -/
theorem isOpenEmbedding_openPoints (j : Fin (k + 1)) :
    IsOpenEmbedding (Subtype.val : OpenPoints P j → P j) := by
  have ho : IsOpen {x : P j | IsOffWalls k j x.1} := by
    simp only [IsOffWalls, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i' => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun
        ((continuous_radial i').comp continuous_subtype_val) continuous_const
  exact ho.isOpenEmbedding_subtypeVal

/-- The open stratum `j` in the glued space. -/
def openStratum (j : Fin (k + 1)) (x : OpenPoints P j) : Space h k :=
  ⟨j, Nat.le_of_lt_succ j.is_lt, x.1.1, x.1.2, x.2⟩

/-- The open strata are subspaces. -/
theorem isEmbedding_openStratum (j : Fin (k + 1)) : IsEmbedding (openStratum h j) := by
  let f : OpenPoints P j → offSet h (j : ℕ) k := fun x =>
    ⟨⟨j, le_rfl, x.1.1, x.1.2, fun _ h1 h2 => absurd h2 (not_lt.2 h1)⟩, x.2⟩
  have hf : IsEmbedding f :=
    .of_comp ((isEmbedding_deepest h j).continuous.comp continuous_subtype_val |>.subtype_mk _)
      continuous_subtype_val ((isEmbedding_deepest h j).comp .subtypeVal)
  convert (isOpenEmbedding_squash h (Nat.le_of_lt_succ j.is_lt)).isEmbedding.comp hf using 1
  exact funext fun x => (squash_of_mem_offSet h _ (f x).2).symm

/-- Every point lies in exactly one open stratum. -/
theorem bijective_openStratum :
    Function.Bijective fun p : Σ j, OpenPoints P j => openStratum h p.1 p.2 := by
  refine ⟨?_, fun a => ⟨⟨a.idx, ⟨a.point, a.mem⟩, a.offWalls⟩, rfl⟩⟩
  rintro ⟨j, x⟩ ⟨j', x'⟩ e
  obtain rfl : j = j' := congrArg Space.idx e
  exact congrArg (Sigma.mk j) (Subtype.ext (Subtype.ext (congrArg Space.point e)))

/-! ### The cones -/

variable (i : Fin k)

/-- The wall over the open stratum of codimension `i + 1`. -/
abbrev OpenWall : Type := {z : Wall h i // ∀ i' > i, radialOn h i' z.1 ≠ 0}

/-- The product of the wall over the open stratum with the intervals `[0, w)`. -/
def coneSet (w : (Fin n → ℝ) × ExtSimplex l → ℝ) : Set (ℝ × OpenWall h i) :=
  {q | 0 ≤ q.1 ∧ q.1 < w (time h q.2.1.1)}

variable {h i}

/-- The point of the open stratum under a point of the wall. -/
noncomputable def openWallPoint (z : OpenWall h i) : OpenPoints P i.succ :=
  ⟨wallPoint h i z.1, fun i' h1 _ => by
    change radial i' (stratumPoint i z.1.1.point) ≠ 0
    rw [radial_stratumPoint (Fin.lt_def.2 (Nat.lt_of_succ_le h1))]
    exact z.2 i' (Fin.lt_def.2 (Nat.lt_of_succ_le h1))⟩

variable {w : (Fin n → ℝ) × ExtSimplex l → ℝ}

open Classical in
/-- The map from the cone on the wall over the open stratum; outside `coneSet` its values are the
points under the wall. -/
noncomputable def cone (hw : IsCollarHeight (P := P) (B := B) i w) (q : ℝ × OpenWall h i) :
    Space h k :=
  if hq : q ∈ coneSet h i w then
    squash h i.is_lt.le (nearHomeo hw ⟨(⟨q.1, hq.1⟩, q.2.1), hq.2⟩).1
  else openStratum h i.succ (openWallPoint q.2)

/-- The cone on the wall over the open stratum is the part of the cone on the wall that is off the
deeper walls. -/
def coneHomeo : coneSet h i w ≃ₜ
    {p : domainSet h i w // ∀ i' > i, radialOn h i' p.1.2.1 ≠ 0} where
  toFun q := ⟨⟨(⟨q.1.1, q.2.1⟩, q.1.2.1), q.2.2⟩, q.1.2.2⟩
  invFun p := ⟨(p.1.1.1.1, ⟨p.1.1.2, p.2⟩), p.1.1.1.2, p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (hw : IsCollarHeight (P := P) (B := B) i w)
include hw

/-- The deeper radial coordinates are constant on the cones. -/
theorem radialOn_nearHomeo_of_ne {i' : Fin k} (hi : i' ≠ i) (p : domainSet h i w) :
    radialOn h i' (nearHomeo hw p).1 = radialOn h i' p.1.2.1 :=
  radial_setRadial hi _ _

omit hw in
/-- The cone on the wall over the open stratum is an open part of the cone on the wall. -/
theorem isOpenEmbedding_coneHomeo : IsOpenEmbedding fun q : coneSet h i w => (coneHomeo q).1 := by
  have hopen : IsOpen {p : domainSet h i w | ∀ i' > i, radialOn h i' p.1.2.1 ≠ 0} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i' => isOpen_iInter_of_finite fun hi => isOpen_ne_fun
      ((continuous_radialOn h (Fin.le_def.1 (le_of_lt hi))).comp (by fun_prop)) continuous_const
  exact hopen.isOpenEmbedding_subtypeVal.comp coneHomeo.isOpenEmbedding

/-- The map from the cone is an open embedding before collapsing. -/
theorem isOpenEmbedding_nearHomeo :
    IsOpenEmbedding fun q : coneSet h i w => (nearHomeo hw (coneHomeo q).1).1 :=
  (isOpen_nearSet hw).isOpenEmbedding_subtypeVal.comp
    ((nearHomeo hw).isOpenEmbedding.comp isOpenEmbedding_coneHomeo)

omit hw in
/-- A point of the wall over the open stratum is collapsed to the point under it. -/
theorem squash_openWall (z : OpenWall h i) :
    squash h i.is_lt.le z.1.1 = openStratum h i.succ (openWallPoint z) :=
  (glue_step h (enlarge i.is_lt.le (repr h z.1.1)) i z.1.1.idx_le i.is_lt z.1.2).symm.trans
    (glue_repr h (openStratum h i.succ (openWallPoint z)))

/-- On the cone the map is the radial coordinate put to the radius, and collapsed. -/
theorem cone_of_mem (q : coneSet h i w) :
    cone hw q = squash h i.is_lt.le (nearHomeo hw (coneHomeo q).1).1 := dif_pos q.2

/-- At the vertex the map is the projection to the stratum. -/
theorem cone_zero (z : OpenWall h i) :
    cone hw (0, z) = openStratum h i.succ (openWallPoint z) := by
  rw [cone_of_mem hw ⟨(0, z), le_rfl, hw.pos _ (time_mem h _)⟩, ← squash_openWall]
  congr 1
  refine space_ext h rfl ?_
  exact (congrArg (fun r => setRadial i r z.1.1.point) z.1.2.symm).trans (setRadial_radial i _)

/-- The map is continuous on the cone. -/
theorem continuousOn_cone : ContinuousOn (cone hw) (coneSet h i w) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((continuous_squash h i.is_lt.le).comp (isOpenEmbedding_nearHomeo hw).continuous).congr
    fun q => (cone_of_mem hw q).symm

/-- Off the vertex the points of the cone are off the walls before collapsing. -/
theorem nearHomeo_mem_offSet {q : coneSet h i w} (h0 : 0 < q.1.1) :
    (nearHomeo hw (coneHomeo q).1).1 ∈ offSet h (i : ℕ) k := by
  intro i' hi' _
  rcases eq_or_lt_of_le (Fin.le_def.2 hi') with rfl | hlt
  · rw [radialOn_nearHomeo hw]
    exact h0.ne'
  · rw [radialOn_nearHomeo_of_ne hw hlt.ne']
    exact q.1.2.2 i' hlt

/-- Off the vertex the map puts the radial coordinate. -/
theorem cone_of_pos {q : coneSet h i w} (h0 : 0 < q.1.1) :
    (cone hw q).idx = q.1.2.1.1.idx ∧ (cone hw q).point = setRadial i q.1.1 q.1.2.1.1.point := by
  rw [cone_of_mem, squash_of_mem_offSet h _ (nearHomeo_mem_offSet hw h0)]
  exact ⟨rfl, rfl⟩

/-- The time is constant on the cones. -/
theorem time_cone (q : coneSet h i w) : time h (cone hw q) = time h q.1.2.1.1 := by
  rw [cone_of_mem, squash, time_glue]
  rfl

/-- On the cone over the class of a point of a stratum the map is the class of that point with the
radial coordinate put to the radius. -/
theorem cone_of_eq_glue (q : coneSet h i w) (b : Pieces P (i : ℕ)) (hb : q.1.2.1.1 = glue h b) :
    ∃ hm : setRadial i q.1.1 b.2.1 ∈ P b.1.1, cone hw q =
      glue h (⟨⟨b.1.1, b.1.2.trans i.is_lt.le⟩, setRadial i q.1.1 b.2.1, hm⟩ : Pieces P k) := by
  have h0 : radial i b.2.1 = 0 := (radialOn_glue h le_rfl b).symm.trans (hb ▸ q.1.2.1.2)
  have ht : b.2.1.2 = time h q.1.2.1.1 := (time_glue h b).symm.trans (congrArg (time h) hb.symm)
  have hm : setRadial i q.1.1 b.2.1 ∈ P b.1.1 := hw.free _ b.1.2 _ b.2.2
    (h0.trans_lt (hw.pos _ (h.subset_box _ _ b.2.2))) _ q.2.1 (ht ▸ q.2.2)
  refine ⟨hm, (cone_of_mem hw q).trans ?_⟩
  have e : (nearHomeo hw (coneHomeo q).1).1 =
      glue h (⟨b.1, setRadial i q.1.1 b.2.1, hm⟩ : Pieces P (i : ℕ)) := by
    refine space_ext h ?_ ?_
    · exact (congrArg Space.idx hb).trans (glue_setRadial _ b hm).1.symm
    · exact (congrArg (fun a : Space h (i : ℕ) => setRadial i q.1.1 a.point) hb).trans
        (glue_setRadial _ b hm).2.symm
  rw [e, squash_glue]
  rfl

/-- Off the vertex the map is an open embedding. -/
theorem isOpenEmbedding_cone :
    IsOpenEmbedding fun q : ↥(coneSet h i w ∩ {q | 0 < q.1}) => cone hw q := by
  let f : ↥(coneSet h i w ∩ {q | 0 < q.1}) → coneSet h i w := fun q => ⟨q.1, q.2.1⟩
  have hf : IsOpenEmbedding f := by
    have ho : IsOpen {q : coneSet h i w | 0 < q.1.1} := isOpen_lt continuous_const (by fun_prop)
    let e : ↥(coneSet h i w ∩ {q | 0 < q.1}) ≃ₜ {q : coneSet h i w | 0 < q.1.1} :=
      { toFun := fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩
        invFun := fun q => ⟨q.1.1, q.1.2, q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  let g : ↥(coneSet h i w ∩ {q | 0 < q.1}) → offSet h (i : ℕ) k := fun q =>
    ⟨(nearHomeo hw (coneHomeo (f q)).1).1, nearHomeo_mem_offSet hw q.2.2⟩
  have hg : IsOpenEmbedding g := .of_comp g (isOpen_offSet h).isOpenEmbedding_subtypeVal
    ((isOpenEmbedding_nearHomeo hw).comp hf)
  convert (isOpenEmbedding_squash h i.is_lt.le).comp hg using 1
  exact funext fun q => cone_of_mem hw (f q)

omit hw in
/-- Collapsing one codimension and then the deeper ones. -/
theorem squash_collapse (a : Space h (i : ℕ)) :
    squash h (Nat.succ_le_of_lt i.is_lt) (collapse h i a) = squash h i.is_lt.le a := by
  obtain ⟨b, rfl⟩ := glue_surjective h a
  rw [collapse_glue, squash_glue, squash_glue]
  rfl

omit hw in
/-- Collapsing one codimension keeps the deeper radial coordinates. -/
theorem radialOn_collapse {i' : Fin k} (hi : i < i') (a : Space h (i : ℕ)) :
    radialOn h i' (collapse h i a) = radialOn h i' a :=
  radialOn_glue h (Nat.succ_le_of_lt hi) (widen i (repr h a))

/-- With the open stratum, which is not covered where the wall has empty fibres, the cone is a
quotient map onto an open set. -/
theorem isQuotientMap_cone :
    IsOpen (Set.range (Sum.elim (fun q : coneSet h i w => cone hw q) (openStratum h i.succ))) ∧
      IsQuotientMap (Set.rangeFactorization
        (Sum.elim (fun q : coneSet h i w => cone hw q) (openStratum h i.succ))) := by
  let g : coneSet h i w ⊕ OpenPoints P i.succ → (Ioc (0 : ℝ) 1 × Wall h i) ⊕ P i.succ :=
    Sum.map (fun q => (paramHomeo hw).symm (coneHomeo q).1) Subtype.val
  let f := Sum.elim (collarMap hw) fun y : P i.succ =>
    (⟨stratum h i y, stratum_mem_collarSet y⟩ : collarSet h i w)
  let ι : collarSet h i w → Space h k := fun b => squash h (Nat.succ_le_of_lt i.is_lt) b.1
  let V : Set (collarSet h i w) := {b | b.1 ∈ offSet h ((i : ℕ) + 1) k}
  have hidx : ∀ y : OpenPoints P i.succ, stratum h i y.1 ∈ offSet h ((i : ℕ) + 1) k :=
    fun y => y.2
  have e : Sum.elim (fun q : coneSet h i w => cone hw q) (openStratum h i.succ) = ι ∘ f ∘ g := by
    funext q
    rcases q with q | y
    · simp only [Sum.elim_inl, Function.comp_apply, g, f, ι, Sum.map_inl, collarMap,
        Homeomorph.apply_symm_apply, squash_collapse, cone_of_mem hw q]
    · exact (squash_of_mem_offSet h _ (hidx y)).symm
  rw [e]
  refine isQuotientMap_rangeFactorization_of_isOpenEmbedding (V := V) ?_ (isQuotientMap_collar hw)
    ?_ ?_
  · have h1 : IsOpenEmbedding fun q : coneSet h i w => (paramHomeo hw).symm (coneHomeo q).1 :=
      (paramHomeo hw).symm.isOpenEmbedding.comp isOpenEmbedding_coneHomeo
    have h2 := isOpenEmbedding_openPoints (P := P) i.succ
    exact .of_continuous_injective_isOpenMap (h1.continuous.sumMap h2.continuous)
      (h1.injective.sumMap h2.injective) (h1.isOpenMap.sumMap h2.isOpenMap)
  · have hV : IsOpen V := (isOpen_offSet h).preimage continuous_subtype_val
    let v : V → offSet h ((i : ℕ) + 1) k := fun b => ⟨b.1.1, b.2⟩
    have hv' : IsOpenEmbedding (Subtype.val ∘ v) :=
      (isOpen_collarSet hw).isOpenEmbedding_subtypeVal.comp hV.isOpenEmbedding_subtypeVal
    have hv : IsOpenEmbedding v := .of_comp v (isOpen_offSet h).isOpenEmbedding_subtypeVal hv'
    have hs := (isOpenEmbedding_squash h (Nat.succ_le_of_lt i.is_lt)).comp hv
    have e' : V.domRestrict ι = (fun a : offSet h ((i : ℕ) + 1) k =>
      squash h (Nat.succ_le_of_lt i.is_lt) a.1) ∘ v := rfl
    rw [e']
    exact hs
  · ext x
    rcases x with ⟨t, z⟩ | y
    · have hz : ∀ i' > i, radialOn h i' (collarMap hw (t, z)).1 = radialOn h i' z.1 := fun i' hi =>
        (radialOn_collapse hi _).trans (radialOn_nearHomeo_of_ne hw hi.ne' _)
      constructor
      · rintro ⟨q | y, e⟩
        · have e' : (coneHomeo q).1 = paramHomeo hw (t, z) :=
            (paramHomeo hw).symm_apply_eq.1 (Sum.inl_injective e)
          obtain rfl : q.1.2.1 = z := congrArg (fun p : domainSet h i w => p.1.2) e'
          exact fun i' hi _ => hz i' (Nat.lt_of_succ_le hi) ▸ q.1.2.2 i' (Nat.lt_of_succ_le hi)
        · exact absurd e (by simp [g])
      · intro hx
        refine ⟨Sum.inl (coneHomeo.symm ⟨paramHomeo hw (t, z), fun i' hi => ?_⟩), ?_⟩
        · exact hz i' hi ▸ hx i' (Nat.succ_le_of_lt hi) i'.is_lt
        · simp [g]
    · constructor
      · rintro ⟨q | y', e⟩
        · exact absurd e (by simp [g])
        · obtain rfl := Sum.inr_injective e
          exact hidx y'
      · exact fun hx => ⟨Sum.inr ⟨y, hx⟩, rfl⟩

omit hw in
/-- A smaller height is a collar height. -/
theorem IsCollarHeight.mono {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hε : IsCollarHeight (P := P) (B := B) i ε) (hc : ContinuousOn w B) (hpos : ∀ q ∈ B, 0 < w q)
    (hle : ∀ q, w q ≤ ε q) : IsCollarHeight (P := P) (B := B) i w :=
  ⟨hc, hpos, fun j hj x hx hr a h0 ha =>
    hε.free j hj x hx (hr.trans_le (hle _)) a h0 (ha.trans_le (hle _))⟩

end CobordismSingularities.ConeSpace
