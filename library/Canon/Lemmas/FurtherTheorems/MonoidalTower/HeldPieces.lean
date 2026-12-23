import Canon.Lemmas.FurtherTheorems.MonoidalTower.GapPieces
import Canon.Tangle.Higher.Point
import Canon.Lemmas.FurtherTheory.BordismLooping.ShiftedTuples

/-!
# Pieces of bordisms held between the intervals

The pieces of a bordism in the gaps of an empty direction determine it up to a path: they can be
held at fixed heights in the gaps, and a bordism whose pieces are squeezed to these heights, while
the old height becomes a coordinate of `ℝ^∞`, moves through such bordisms.

## Main definitions

* `FurtherTheorems.MonoidalTower.holdMap n d k m K`: the pieces, held at heights in the gaps.
* `FurtherTheorems.MonoidalTower.mixMap n d k m K`: the motion of the pieces towards these heights.

## Main results

* `FurtherTheorems.MonoidalTower.isWeakEquivalence_gapMap`
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord HigherBord.PBordGamma FurtherTheory
open HigherTangle Function
open scoped ContDiff

namespace FurtherTheorems.MonoidalTower

variable {n d k l m a : ℕ}

/-- The point `4 c` lies in the gap `c` between the standard intervals. -/
theorem inGap_standardIntervals (c : Fin a) (s : ExtSimplex l) :
    (standardIntervals a l).InGap c s (4 * (c : ℕ)) := by
  constructor <;> simp only [standardIntervals, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
    Nat.cast_one] <;> linarith

/-- A gap between intervals that move from given ones to other ones. -/
theorem inGap_conv {I J : IntSimplex a l} {c : Fin a} {s : ExtSimplex l} {t t' : ℝ}
    (w : Fin (l + 1) → ℝ) (h : I.InGap c s t) (h' : J.InGap c s t') :
    (IntSimplex.conv w I J).InGap c s
      ((1 - ExtSimplex.stepTime w s) * t + ExtSimplex.stepTime w s * t') :=
  ⟨IsPBordTuple.lt_of_convex (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      h.1 h'.1,
    IsPBordTuple.lt_of_convex (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      h.2 h'.2⟩

/-- A point with a new first direction, held there at the height `c`. -/
noncomputable def holdPoint (c : ℝ) : TotalInf d l → TotalInf (d + 1) l :=
  move (fun _ => 0) (fun _ => 0) fun y => Fin.cons c y.1

/-- The point held at the height `c`. -/
theorem holdPoint_apply (c : ℝ) (x : TotalInf d l) :
    holdPoint c x = (x.1, Fin.cons c x.2.1, x.2.2) :=
  Prod.ext ((congrArg (fun t => shiftPath t _ _) (ExtSimplex.stepTime_zero _)).trans
    (shiftPath_zero _ _)) rfl

/-- A smooth function in front of smooth coordinates. -/
theorem contDiff_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {g : E → Fin d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun y => (Fin.cons (f y) (g y) : Fin (d + 1) → ℝ) :=
  contDiff_pi.2 fun i => by
    induction i using Fin.cases with
    | zero => exact hf
    | succ i => exact (contDiff_apply ℝ ℝ i).comp hg

/-- Bordisms held at a height between the intervals of a new first direction. -/
theorem IsBordism.hold {K : Fin (d + (k + 1)) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {M : Set (TotalInf (d + k) l)} (h : IsBordism n (fun i : Fin (d + k) => I i.succ) M)
    (hM : AvoidsNew (fun i : Fin (d + k) => I i.succ) M) {c : ℝ}
    (hc : ∀ s, ∃ g, (I 0).InGap g s c) : IsBordism n I (holdPoint c '' M) := by
  have hQ : ContDiff ℝ ∞ fun y : (Fin (d + k) → ℝ) × (Fin (l + 1) → ℝ) =>
      (Fin.cons c y.1 : Fin (d + k + 1) → ℝ) := contDiff_cons contDiff_const contDiff_fst
  refine h.move (k' := k + 1) (I' := I) hM (fun j => ⟨rfl, rfl⟩) (fun _ => 0) contDiff_const hQ
    (fun y j => rfl) (fun x hx i hi => ?_) ⟨0, fun _ _ => abs_zero.le⟩
    (fun x _ u hu _ => funext fun i => ?_) fun x _ y _ _ hQ _ => funext fun i => congrFun hQ i.succ
  · induction i using Fin.cases with
    | zero => exact hc _
    | succ i => exact (h.existsUnique_inGap hM hx (Nat.lt_of_succ_lt_succ hi)).exists
  · refine congrFun ((fderiv_apply_of_line hQ (v := Fin.cons 0 u) fun τ => ?_).symm.trans hu) i.succ
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp

/-- The position of a point that moves, in the first direction, towards the height `c`. -/
noncomputable def mixPosition (w : Fin (l + 1) → ℝ) (c : ℝ)
    (y : (Fin (d + 1) → ℝ) × (Fin (l + 1) → ℝ)) : Fin (d + 1) → ℝ :=
  Fin.cons ((1 - step w y.2) * y.1 0 + step w y.2 * c) (Fin.tail y.1)

/-- A point that moves, in the first direction, towards the height `c`, while the squashed first
coordinate becomes one of `ℝ^∞`. -/
noncomputable def mixPoint (w : Fin (l + 1) → ℝ) (c : ℝ) :
    TotalInf (d + 1) l → TotalInf (d + 1) l :=
  move w squashFirst (mixPosition w c)

/-- The position in the course of the motion is smooth. -/
theorem contDiff_mixPosition (w : Fin (l + 1) → ℝ) (c : ℝ) :
    ContDiff ℝ ∞ (mixPosition (d := d) w c) := by
  have hw : ContDiff ℝ ∞ fun y : (Fin (d + 1) → ℝ) × (Fin (l + 1) → ℝ) => step w y.2 :=
    (contDiff_step w).comp contDiff_snd
  exact contDiff_cons (((contDiff_const.sub hw).mul ((contDiff_apply ℝ ℝ 0).comp contDiff_fst)).add
    (hw.mul contDiff_const))
      (contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ i.succ).comp contDiff_fst)

/-- Two points that lie at one place after the motion lay at one place. -/
theorem eq_of_mixPosition_eq {w : Fin (l + 1) → ℝ} {c : ℝ} {x y : (Fin (d + 1) → ℝ) × ExtSimplex l}
    (hs : x.2 = y.2) (h : mixPosition w c (x.1, x.2.1) = mixPosition w c (y.1, y.2.1))
    (h0 : ExtSimplex.stepTime w x.2 = 0 ∨
      squashFirst (x.1, x.2.1) = squashFirst (y.1, y.2.1)) : x.1 = y.1 := by
  funext i
  induction i using Fin.cases with
  | zero =>
    rcases h0 with h0 | h0
    · have h1 := congrFun h 0
      have h2 : ExtSimplex.stepTime w y.2 = 0 := hs ▸ h0
      change (1 - ExtSimplex.stepTime w x.2) * x.1 0 + ExtSimplex.stepTime w x.2 * c =
        (1 - ExtSimplex.stepTime w y.2) * y.1 0 + ExtSimplex.stepTime w y.2 * c at h1
      rw [h0, h2] at h1
      linarith
    · exact squash_injective h0
  | succ i => exact congrFun h i.succ

/-- The motion commutes with the maps of extended simplices. -/
theorem map_mixPoint {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ) (c : ℝ)
    (y : TotalInf (d + 1) l') :
    TotalInf.map f (mixPoint (w ∘ f) c y) = mixPoint w c (TotalInf.map f y) := by
  have h := (ExtSimplex.stepTime_map f w y.2.2).symm
  refine Prod.ext (congrArg (fun t => shiftPath t (squash (y.2.1 0)) y.1) h) (Prod.ext ?_ rfl)
  exact congrArg (fun t => (Fin.cons ((1 - t) * y.2.1 0 + t * c) (Fin.tail y.2.1) :
    Fin (d + 1) → ℝ)) h

/-- The motion starts at the identity. -/
theorem mixPoint_zero (c : ℝ) (x : TotalInf (d + 1) l) : mixPoint (fun _ => 0) c x = x := by
  have h : ExtSimplex.stepTime (fun _ => 0) x.2.2 = 0 := ExtSimplex.stepTime_zero _
  refine Prod.ext ((congrArg (fun t => shiftPath t (squash (x.2.1 0)) x.1) h).trans
    (shiftPath_zero _ _)) (Prod.ext ((congrArg (fun t => (Fin.cons ((1 - t) * x.2.1 0 + t * c)
      (Fin.tail x.2.1) : Fin (d + 1) → ℝ)) h).trans ?_) rfl)
  rw [sub_zero, one_mul, zero_mul, add_zero]
  exact Fin.cons_self_tail _

/-- The motion ends at the height `c`. -/
theorem mixPoint_one (c : ℝ) (x : TotalInf (d + 1) l) :
    mixPoint (fun _ => 1) c x = holdPoint c (gapPoint x) := by
  have h : ExtSimplex.stepTime (fun _ => 1) x.2.2 = 1 := ExtSimplex.stepTime_one _
  rw [gapPoint_apply, holdPoint_apply]
  refine Prod.ext ((congrArg (fun t => shiftPath t (squash (x.2.1 0)) x.1) h).trans
    (shiftPath_one _ _)) (Prod.ext ((congrArg (fun t => (Fin.cons ((1 - t) * x.2.1 0 + t * c)
      (Fin.tail x.2.1) : Fin (d + 1) → ℝ)) h).trans ?_) rfl)
  rw [sub_self, zero_mul, one_mul, zero_add]

/-- The intervals of the first direction move towards the standard ones. -/
noncomputable def mixIntervals {K : Fin (d + 1) → ℕ} (w : Fin (l + 1) → ℝ)
    (I : ∀ i, IntSimplex (K i) l) : ∀ i, IntSimplex (K i) l :=
  Fin.cons (IntSimplex.conv w (I 0) (standardIntervals _ _)) (Fin.tail I)

/-- The piece of a bordism in a gap of the first direction, in the course of the motion. -/
theorem IsBordism.mix {K : Fin (d + (k + 1)) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {M : Set (TotalInf (d + (k + 1)) l)} (h : IsBordism n I M) (hM : AvoidsNew (k := k + 1) I M)
    {c : Fin (K 0)} (hc : M ⊆ gapPart (I 0) c) (w : Fin (l + 1) → ℝ) :
    IsBordism n (mixIntervals w I) (mixPoint w (4 * (c : ℕ)) '' M) := by
  have hQ := contDiff_mixPosition (d := d + k) w (4 * (c : ℕ))
  refine h.move (k' := k + 1) (I' := mixIntervals w I) hM (fun j => ⟨rfl, rfl⟩) w
    contDiff_squashFirst hQ (fun y j => rfl) (fun x hx i hi => ?_)
    ⟨1, fun x _ => abs_squashFirst_le _⟩ (fun x hx u hu hu0 => funext fun i => ?_)
    fun x _ y _ hs hQ hP => eq_of_mixPosition_eq hs hQ hP
  · induction i using Fin.cases with
    | zero => exact ⟨c, inGap_conv w (hc hx) (inGap_standardIntervals c _)⟩
    | succ i => exact (h.existsUnique_inGap hM hx (i := i.succ) hi).exists
  · have hu' := (fderiv_apply_of_line hQ (x := (x.2.1, x.2.2.1)) (u := (u, 0))
      (v := Fin.cons ((1 - step w x.2.2.1) * u 0) (Fin.tail u)) fun τ => ?_).symm.trans hu
    · induction i using Fin.cases with
      | zero =>
        rcases hu0 with hu0 | hu0
        · have h1 := congrFun hu' 0
          change (1 - ExtSimplex.stepTime w x.2.2) * u 0 = 0 at h1
          rwa [hu0, sub_zero, one_mul] at h1
        · exact fderiv_squashFirst _ u hu0
      | succ i => exact congrFun hu' i.succ
    · funext i
      induction i using Fin.cases with
      | zero =>
        simp [mixPosition]
        ring
      | succ i => simp [mixPosition, Fin.tail]

/-- A point lies in at most one gap. -/
theorem inGap_unique {I : IntSimplex a l} {c c' : Fin a} {s : ExtSimplex l} {t : ℝ}
    (h : I.InGap c s t) (h' : I.InGap c' s t) : c = c' :=
  (I.existsUnique_inGap (inGap_mem_box h).1 (inGap_mem_box h).2 (inGap_not_mem h)).unique h h'

/-- Two points held at one place are one point, held at one height. -/
theorem eq_of_holdPoint_eq {c c' : ℝ} {x y : TotalInf d l} (h : holdPoint c x = holdPoint c' y) :
    c = c' ∧ x = y := by
  rw [holdPoint_apply, holdPoint_apply, Prod.mk.injEq, Prod.mk.injEq, Fin.cons_inj] at h
  exact ⟨h.2.1.1, Prod.ext h.1 (Prod.ext h.2.1.2 h.2.2)⟩

section

variable {K : (Fin (d + (k + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The standard intervals in the first direction in front of given ones. -/
noncomputable def holdIntervals (q : (((delooping (emptyGamma n d k)).obj m).obj K).obj L)
    (i : Fin (d + (k + 1))) : IntSimplex (K.unop i).len L.unop.len :=
  Fin.cons (α := fun i : Fin (d + k + 1) => IntSimplex (K.unop i).len L.unop.len)
    (standardIntervals _ _) (intervals q.1) i

/-- The entries of a tuple with a pair of indices, the first telling the height. -/
noncomputable def holdTotal (q : (((delooping (emptyGamma n d k)).obj m).obj K).obj L) (β : Fin m) :
    Set (TotalInf (d + (k + 1)) L.unop.len) :=
  ⋃ c : Fin (K.unop 0).len, holdPoint (4 * (c : ℕ)) '' total q.1 (finProdFinEquiv (c, β))

/-- The entries held at heights in the gaps form a tuple of disjoint bordisms. -/
theorem isPBordTuple_hold (q : (((delooping (emptyGamma n d k)).obj m).obj K).obj L) :
    IsPBordTuple n (holdIntervals q) (holdTotal q) := by
  have hdisj : ∀ (c c' : Fin (K.unop 0).len) (β β' : Fin m), (c, β) ≠ (c', β') →
      Disjoint (holdPoint (4 * (c : ℕ)) '' total q.1 (finProdFinEquiv (c, β)))
        (holdPoint (4 * (c' : ℕ)) '' total q.1 (finProdFinEquiv (c', β'))) := by
    refine fun c c' β β' hne => Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    obtain ⟨-, rfl⟩ := eq_of_holdPoint_eq he
    exact Set.disjoint_left.1 (q.1.2.2 fun h => hne (finProdFinEquiv.injective h)) hx hx'
  refine isPBordTuple_iff.2 ⟨fun β => IsBordism.iUnion (fun c => ?_) fun c c' hne =>
    hdisj c c' β β fun h => hne (congrArg Prod.fst h), fun β β' hne => ?_⟩
  · exact IsBordism.hold (I := holdIntervals q) (isBordism_total q.1 _) (q.2 _) fun s =>
      ⟨c, inGap_standardIntervals c s⟩
  · exact Set.disjoint_iUnion_left.2 fun c => Set.disjoint_iUnion_right.2 fun c' =>
      hdisj c c' β β' fun h => hne (congrArg Prod.snd h)

/-- The tuples with pairs of indices, held at heights in the gaps of a new first direction. -/
noncomputable def holdTuple (q : (((delooping (emptyGamma n d k)).obj m).obj K).obj L) :
    (((emptyGamma n d (k + 1)).obj m).obj K).obj L :=
  ⟨⟨(holdIntervals q, holdTotal q), isPBordTuple_hold q⟩, by
    intro β x hx i hi j
    obtain ⟨c, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    rw [holdPoint_apply]
    induction i using Fin.cases with
    | zero => exact inGap_not_mem (inGap_standardIntervals c y.2.2) j
    | succ i => exact q.2 _ y hy i (Nat.lt_of_succ_lt_succ hi) j⟩

/-- The pieces of the entries of a tuple in the gaps of the first direction, moving towards heights
there. -/
noncomputable def mixTotal (w : Fin (L.unop.len + 1) → ℝ)
    (p : (((emptyGamma n d (k + 1)).obj m).obj K).obj L) (β : Fin m) :
    Set (TotalInf (d + (k + 1)) L.unop.len) :=
  ⋃ c : Fin (K.unop 0).len, mixPoint (d := d + k) w (4 * (c : ℕ)) '' (total p.1 β ∩
    gapPart (intervals p.1 0) c)

/-- The pieces form a tuple of disjoint bordisms in the course of the motion. -/
theorem isPBordTuple_mix (w : Fin (L.unop.len + 1) → ℝ)
    (p : (((emptyGamma n d (k + 1)).obj m).obj K).obj L) :
    IsPBordTuple n (mixIntervals (d := d + k) w (intervals p.1))
      (mixTotal (d := d) (k := k) w p) := by
  have hdisj : ∀ (c c' : Fin (K.unop 0).len) (β β' : Fin m), (c, β) ≠ (c', β') →
      Disjoint (mixPoint (d := d + k) w (4 * (c : ℕ)) '' (total p.1 β ∩
          gapPart (intervals p.1 0) c))
        (mixPoint (d := d + k) w (4 * (c' : ℕ)) '' (total p.1 β' ∩
          gapPart (intervals p.1 0) c')) := by
    refine fun c c' β β' hne => Set.disjoint_left.2 ?_
    rintro _ ⟨x, ⟨hx, hc⟩, rfl⟩ ⟨x', ⟨hx', hc'⟩, he⟩
    have h0 : (mixPoint (d := d + k) w (4 * (c' : ℕ)) x').2 = (mixPoint w (4 * (c : ℕ)) x).2 :=
      congrArg Prod.snd he
    obtain rfl : c' = c := inGap_unique (inGap_conv w hc' (inGap_standardIntervals c' _))
      (Eq.mpr (congrArg₂ (fun s t => (IntSimplex.conv w (intervals p.1 0)
        (standardIntervals _ _)).InGap c s t)
        (congrArg (fun q : (Fin (d + k + 1) → ℝ) × ExtSimplex L.unop.len => q.2) h0 :)
        (congrArg (fun q : (Fin (d + k + 1) → ℝ) × ExtSimplex L.unop.len => q.1 0) h0 :))
          (inGap_conv w hc (inGap_standardIntervals c _)))
    obtain ⟨h1, h2, h3, h4⟩ := eq_of_move_eq ((isBordism_total p.1 _).exists_eq_zero hx')
      ((isBordism_total p.1 _).exists_eq_zero hx) he
    obtain rfl : x' = x := Prod.ext h1 (Prod.ext (eq_of_mixPosition_eq h2 h3 h4) h2)
    exact Set.disjoint_left.1 (p.1.2.2 fun h => hne (Prod.ext rfl h)) hx hx'
  refine isPBordTuple_iff.2 ⟨fun β => IsBordism.iUnion (fun c => ?_) fun c c' hne =>
    hdisj c c' β β fun h => hne (congrArg Prod.fst h), fun β β' hne => ?_⟩
  · exact ((isBordism_total p.1 β).inter_gapPart (fun x hx j => p.2 _ x hx 0 (Nat.succ_pos k) j)
      c).mix (fun x hx => p.2 β x hx.1) Set.inter_subset_right w
  · exact Set.disjoint_iUnion_left.2 fun c => Set.disjoint_iUnion_right.2 fun c' =>
      hdisj c c' β β' fun h => hne (congrArg Prod.snd h)

/-- A tuple whose pieces in the gaps of the first direction move towards heights there. -/
noncomputable def mixTuple (w : Fin (L.unop.len + 1) → ℝ)
    (p : (((emptyGamma n d (k + 1)).obj m).obj K).obj L) :
    (((emptyGamma n d (k + 1)).obj m).obj K).obj L :=
  ⟨⟨(mixIntervals (d := d + k) w (intervals p.1), mixTotal w p), isPBordTuple_mix w p⟩, by
    intro β x hx i hi j
    obtain ⟨c, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    induction i using Fin.cases with
    | zero => exact inGap_not_mem (inGap_conv w hy.2 (inGap_standardIntervals c y.2.2)) j
    | succ i => exact p.2 β y hy.1 i.succ hi j⟩

variable (n d k m K)

/-- The tuples with pairs of indices, held at heights in the gaps of a new first direction. -/
noncomputable def holdMap : ((delooping (emptyGamma n d k)).obj m).obj K ⟶
    ((emptyGamma n d (k + 1)).obj m).obj K where
  app L := TypeCat.ofHom holdTuple
  naturality L L' f := by
    ext q : 3
    refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
    · induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl
    · refine (Set.iUnion_congr fun c => ?_).trans Set.preimage_iUnion.symm
      refine image_preimage_map f.unop.toOrderHom (F := holdPoint (4 * (c : ℕ)))
        (G := holdPoint (4 * (c : ℕ))) (fun y => ?_) (fun _ => rfl) (fun _ => rfl)
        (total q.1 (finProdFinEquiv (c, β)))
      rw [holdPoint_apply, holdPoint_apply]
      rfl

/-- The motion of the pieces of tuples in the gaps of the first direction. -/
noncomputable def mixMap : Δ[1] ⊗ ((emptyGamma n d (k + 1)).obj m).obj K ⟶
    ((emptyGamma n d (k + 1)).obj m).obj K where
  app L := TypeCat.ofHom fun q => mixTuple (edgeValues q.1) q.2
  naturality L L' f := by
    ext q : 3
    refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
    · induction i using Fin.cases with
      | zero => exact (IntSimplex.conv_spatial f.unop.toOrderHom (edgeValues q.1)
          (intervals q.2.1 0) (standardIntervals _ _)).symm
      | succ i => rfl
    · refine (Set.iUnion_congr fun c => ?_).trans Set.preimage_iUnion.symm
      refine image_preimage_map f.unop.toOrderHom
        (F := mixPoint (d := d + k) (edgeValues q.1) (4 * (c : ℕ)))
        (G := mixPoint (d := d + k) (edgeValues q.1 ∘ f.unop.toOrderHom) (4 * (c : ℕ)))
        (fun y => ?_) (fun _ => rfl) (fun _ => rfl)
        (total q.2.1 β ∩ gapPart (intervals q.2.1 0) c)
      exact map_mixPoint f.unop.toOrderHom (edgeValues q.1) _ y

/-- The motion starts at the identity. -/
theorem incl_zero_mixMap : pathSpace.incl _ 0 ≫ mixMap n d k m K = 𝟙 _ := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_
  have hc : edgeValues ((pathSpace.incl _ 0).app L p).1 = fun _ => 0 :=
    funext fun _ => Nat.cast_zero
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
  · change mixIntervals (d := d + k) (edgeValues ((pathSpace.incl _ 0).app L p).1)
      (intervals p.1) i = intervals p.1 i
    induction i using Fin.cases with
    | zero => exact IntSimplex.conv_eq_left (fun j => congrFun hc j) _ _
    | succ i => rfl
  · change mixTotal (edgeValues ((pathSpace.incl _ 0).app L p).1) p β = total p.1 β
    rw [hc]
    ext x
    refine Set.mem_iUnion.trans ⟨?_, fun hx => ?_⟩
    · rintro ⟨c, y, hy, rfl⟩
      rw [mixPoint_zero]
      exact hy.1
    · obtain ⟨c, hxc, -⟩ := (isBordism_total p.1 _).existsUnique_inGap (p.2 _) hx (i := 0)
        (Nat.succ_pos k)
      exact ⟨c, x, ⟨hx, hxc⟩, mixPoint_zero _ x⟩

/-- The motion ends at the pieces, held at heights in the gaps. -/
theorem incl_one_mixMap : pathSpace.incl _ 1 ≫ mixMap n d k m K =
    ((gapMap n d k).app m).app K ≫ holdMap n d k m K := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_
  have hc : edgeValues ((pathSpace.incl _ 1).app L p).1 = fun _ => 1 :=
    funext fun _ => Nat.cast_one
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
  · change mixIntervals (d := d + k) (edgeValues ((pathSpace.incl _ 1).app L p).1)
      (intervals p.1) i = holdIntervals (gapTuple p) i
    induction i using Fin.cases with
    | zero => exact IntSimplex.conv_eq_right (fun j => congrFun hc j) _ _
    | succ i => rfl
  · change mixTotal (edgeValues ((pathSpace.incl _ 1).app L p).1) p β = holdTotal (gapTuple p) β
    rw [hc]
    refine Set.iUnion_congr fun c => ?_
    change _ = holdPoint (4 * (c : ℕ)) '' (gapPoint ''
      (total p.1 (finProdFinEquiv.symm (finProdFinEquiv (c, β))).2 ∩
        gapPart (intervals p.1 0) (finProdFinEquiv.symm (finProdFinEquiv (c, β))).1))
    rw [Equiv.symm_apply_apply, Set.image_image]
    exact Set.image_congr fun x _ => mixPoint_one _ x

end

section

variable {K : (Fin (d + k) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- Tuples of bordisms, each moved towards its shift by its own constant. -/
theorem isPBordTuple_shiftEach (w : Fin (L.unop.len + 1) → ℝ) (c : Fin m → ℝ)
    (q : (((emptyGamma n d k).obj m).obj K).obj L) :
    IsPBordTuple n (intervals q.1) fun γ => shiftSet w (c γ) (total q.1 γ) := by
  refine isPBordTuple_iff.2 ⟨fun γ => ?_, fun γ γ' hne => Set.disjoint_left.2 ?_⟩
  · obtain ⟨r, σ, hI, hM⟩ := isBordism_total q.1 γ
    obtain ⟨τ, hτI, hτM⟩ := σ.exists_shiftSet w (c γ)
    exact ⟨r + 1, τ, hτI.trans hI, hτM.trans (congrArg _ hM)⟩
  · rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    obtain ⟨h1, h2, h3, -⟩ := eq_of_move_eq (w := w) (P := fun _ => c γ') (P' := fun _ => c γ)
      (Q := fun y => y.1) (Q' := fun y => y.1) ((isBordism_total q.1 _).exists_eq_zero hx')
      ((isBordism_total q.1 _).exists_eq_zero hx) he
    obtain rfl : x' = x := Prod.ext h1 (Prod.ext h3 h2)
    exact Set.disjoint_left.1 (q.1.2.2 hne) hx hx'

variable (n k K)

/-- The motion of tuples of bordisms, each towards its shift by its own constant. -/
noncomputable def shiftEach (c : Fin m → ℝ) : Δ[1] ⊗ ((emptyGamma n d k).obj m).obj K ⟶
    ((emptyGamma n d k).obj m).obj K where
  app L := TypeCat.ofHom fun q => ⟨⟨(intervals q.2.1, fun γ => shiftSet (edgeValues q.1) (c γ)
    (total q.2.1 γ)), isPBordTuple_shiftEach (edgeValues q.1) c q.2⟩, by
      rintro γ _ ⟨x, hx, rfl⟩ i hi j
      exact q.2.2 γ x hx i hi j⟩
  naturality L L' f := by
    ext q : 3
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun γ =>
      (preimage_map_shiftSet f.unop.toOrderHom (edgeValues q.1) (c γ) _).symm)))

/-- The motion starts at the identity. -/
theorem incl_zero_shiftEach (c : Fin m → ℝ) : pathSpace.incl _ 0 ≫ shiftEach n k K c = 𝟙 _ := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun γ => ?_)))
  exact (congrArg (fun w => shiftSet w (c γ) (total p.1 γ)) (funext fun _ => Nat.cast_zero)).trans
    (shiftSet_zero (c γ) _)

end

section

variable (n d k m : ℕ) (K : (Fin (d + (k + 1)) → SimplexCategory)ᵒᵖ)

/-- The piece in a gap of a tuple held at heights in the gaps is a shifted entry. -/
theorem gapPoint_image_holdTotal {L : SimplexCategoryᵒᵖ}
    (q : (((delooping (emptyGamma n d k)).obj m).obj K).obj L) (γ : Fin ((K.unop 0).len * m)) :
    gapPoint (d := d + k) '' (holdTotal (d := d) (k := k) q (finProdFinEquiv.symm γ).2 ∩
        gapPart (standardIntervals _ _) (finProdFinEquiv.symm γ).1) =
      shiftSet (fun _ => 1) (squash (4 * ((finProdFinEquiv.symm γ).1 : ℕ))) (total q.1 γ) := by
  obtain ⟨⟨c, β⟩, rfl⟩ := finProdFinEquiv.surjective γ
  have happ : ∀ x : TotalInf (d + k) L.unop.len, gapPoint (holdPoint (4 * ((c : ℕ) : ℝ)) x) =
      (shiftInf (squash (4 * (c : ℕ))) x.1, x.2) := fun x => by
    rw [gapPoint_apply, holdPoint_apply]
    rfl
  rw [shiftSet_one, Equiv.symm_apply_apply]
  ext y
  constructor
  · rintro ⟨_, ⟨hx, hxc⟩, rfl⟩
    obtain ⟨c', x, hx', rfl⟩ := Set.mem_iUnion.1 hx
    rw [holdPoint_apply] at hxc
    obtain rfl : c = c' := inGap_unique hxc (inGap_standardIntervals c' _)
    exact ⟨x, hx', (happ x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨holdPoint (4 * (c : ℕ)) x, ⟨Set.mem_iUnion.2 ⟨c, x, hx, rfl⟩, ?_⟩, happ x⟩
    rw [holdPoint_apply]
    exact inGap_standardIntervals c _

/-- Held at heights in gaps and cut into pieces, the entries of a tuple are shifted. -/
theorem holdMap_comp_gapMap : holdMap n d k m K ≫ ((gapMap n d k).app m).app K =
    pathSpace.incl _ 1 ≫ shiftEach n k (op fun j => K.unop j.succ)
      fun γ : Fin ((K.unop 0).len * m) => squash (4 * ((finProdFinEquiv.symm γ).1 : ℕ)) := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun q => ?_
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun γ => ?_)))
  exact (gapPoint_image_holdTotal n d k m K q γ).trans
    (congrArg (fun w => shiftSet w _ (total q.1 γ)) (funext fun _ => Nat.cast_one)).symm

/-- **The pieces in the gaps of the first direction**: at every level the map from the bordisms that
are empty over the intervals of `k + 1` new directions to the delooping of those with one direction
less is a weak homotopy equivalence. -/
theorem isWeakEquivalence_gapMap : IsWeakEquivalence (((gapMap n d k).app m).app K) := by
  refine isWeakEquivalence_of_homotopyInverse _ (holdMap n d k m K) ?_ ?_
  · rw [← incl_one_mixMap, ← mk_incl_comp_eq, incl_zero_mixMap]
  · exact ((congrArg HomotopyClass.mk (holdMap_comp_gapMap n d k m K)).trans
      (mk_incl_comp_eq _).symm).trans (congrArg HomotopyClass.mk (incl_zero_shiftEach n k _ _))

end

end FurtherTheorems.MonoidalTower
