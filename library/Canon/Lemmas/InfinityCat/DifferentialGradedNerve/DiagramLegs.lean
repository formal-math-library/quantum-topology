import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.DiagramCocone

/-!
# Cocones given by their legs, and twisted differentials

A family of legs to an object `T`, one for each simplex of the shape of a diagram, determines the
values of candidate simplices with last vertex `T`.  They form a cocone as soon as each leg
satisfies its equation.  If the legs satisfy it for the differential twisted by an endomorphism
`D` of degree `-1`, then twisting twice annihilates them: `D ∘ D` composes to zero with every leg.

## Main definitions and results

* `InfinityCat.DGNerve.coneValue`: the values determined by legs.
* `InfinityCat.DGNerve.exists_topCocone`: legs satisfying their equations give a cocone.
* `InfinityCat.DGNerve.rhs_coneValue_eq_zero`: degenerate simplices have prescription zero.
* `InfinityCat.DGNerve.comp_comp_leg_eq_zero`: twisting twice annihilates the legs.
-/

universe w v u t

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
  {K : SSet.{max u v}} {q : K ⟶ dgNerve k C} {T : C}

/-- The vertices of a simplex of the shape and one further vertex. -/
def topObj (T : C) {a : ℕ} (x : Simplex k C a) (w : Fin (a + 1 + 1)) : C :=
  if h : (w : ℕ) < a + 1 then x.obj ⟨w, h⟩ else T

/-- The new vertex is `T`. -/
theorem topObj_last (T : C) {a : ℕ} (x : Simplex k C a) : topObj T x (Fin.last _) = T :=
  dif_neg (lt_irrefl _)

/-- The old vertices are those of the simplex. -/
theorem topObj_castSucc (T : C) {a : ℕ} (x : Simplex k C a) (w : Fin (a + 1)) :
    topObj T x w.castSucc = x.obj w :=
  dif_pos w.isLt

/-- An old vertex, read among the old ones. -/
def oldVertex {a : ℕ} (w : Fin (a + 1 + 1)) : Fin (a + 1) := ⟨min w a, by omega⟩

/-- Reading an old vertex among the old ones changes nothing. -/
theorem castSucc_oldVertex {a : ℕ} {w : Fin (a + 1 + 1)} (hw : (w : ℕ) < a + 1) :
    (oldVertex w).castSucc = w :=
  Fin.ext (min_eq_left (Nat.lt_succ_iff.1 hw))

/-- An old vertex read among the old ones. -/
theorem oldVertex_castSucc {a : ℕ} (w : Fin (a + 1)) : oldVertex w.castSucc = w :=
  Fin.ext (min_eq_left w.is_le)

/-- Reading old vertices is monotone. -/
theorem monotone_oldVertex (a : ℕ) : Monotone (oldVertex (a := a)) := fun _ _ h =>
  Fin.mk_le_mk.2 (min_le_min_right a (Fin.le_def.1 h))

/-- The map of vertices listing a first entry and further ones above it. -/
def tupleHom {a m : ℕ} (i : Fin (a + 1)) (e : Fin m → Fin (a + 1)) (he : Monotone e)
    (hie : ∀ t, i ≤ e t) : Fin (m + 1) →o Fin (a + 1) :=
  ⟨Fin.cases i e, fun u w h => by
    induction u using Fin.cases with
    | zero =>
      induction w using Fin.cases with
      | zero => exact le_rfl
      | succ w => exact hie w
    | succ u =>
      induction w using Fin.cases with
      | zero => exact absurd h (not_le.2 (Fin.succ_pos u))
      | succ w => exact he (Fin.succ_le_succ_iff.1 h)⟩

/-- The face of a simplex of the shape on a first entry and further ones. -/
def tupleFace {K : SSet.{t}} {a m : ℕ} (κ : K _⦋a⦌) (i : Fin (a + 1)) (e : Fin m → Fin (a + 1)) (he : Monotone e)
    (hie : ∀ t, i ≤ e t) : K _⦋m⦌ :=
  K.map (X := op ⦋a⦌) (Y := op ⦋m⦌) (SimplexCategory.mkHom (tupleHom i e he hie)).op κ

variable (q) in
/-- The first vertex of a face is the first entry. -/
theorem obj_tupleFace {a m : ℕ} (κ : K _⦋a⦌) (i : Fin (a + 1)) (e : Fin m → Fin (a + 1))
    (he : Monotone e) (hie : ∀ t, i ≤ e t) :
    (q.app (op ⦋m⦌) (tupleFace κ i e he hie)).obj 0 = (q.app (op ⦋a⦌) κ).obj i := by
  rw [tupleFace, NatTrans.naturality_apply]
  rfl

/-- Faces depend only on the entries. -/
theorem tupleFace_congr {K : SSet.{t}} {a m : ℕ} {κ κ' : K _⦋a⦌} (hκ : κ = κ') {i i' : Fin (a + 1)} (hi : i = i')
    {e e' : Fin m → Fin (a + 1)} (hee : e = e') (he : Monotone e) (he' : Monotone e')
    (hie : ∀ t, i ≤ e t) (hie' : ∀ t, i' ≤ e' t) :
    tupleFace κ i e he hie = tupleFace κ' i' e' he' hie' := by
  subst hκ hi hee; rfl

open Classical in
/-- The values determined by legs: those of the diagram on tuples of old vertices, the legs of
the faces on tuples ending at the new vertex. -/
def coneValue (q : K ⟶ dgNerve k C)
    (L : ∀ (a : ℕ) (κ : K _⦋a⦌), (hom (k := k) ((q.app (op ⦋a⦌) κ).obj 0) T).X (a : ℤ))
    {a : ℕ} (κ : K _⦋a⦌) (m : ℕ) (i j : Fin (a + 1 + 1)) (c : Fin m → Fin (a + 1 + 1)) :
    (hom (k := k) (topObj T (q.app (op ⦋a⦌) κ) i) (topObj T (q.app (op ⦋a⦌) κ) j)).X (m : ℤ) :=
  if h : (i : ℕ) < a + 1 ∧ (j : ℕ) < a + 1 then
    cast (congrArg₂ (fun U V => ((hom (k := k) U V).X (m : ℤ) : Type v))
      ((topObj_castSucc T _ _).symm.trans (congrArg _ (castSucc_oldVertex h.1)))
      ((topObj_castSucc T _ _).symm.trans (congrArg _ (castSucc_oldVertex h.2))))
      ((q.app (op ⦋a⦌) κ).rawValue m (oldVertex i) (oldVertex j) (oldVertex ∘ c))
  else if h : ((i : ℕ) < a + 1 ∧ j = Fin.last _) ∧ IsChain i j c ∧ ∀ t, (c t : ℕ) < a + 1 then
    cast (congrArg₂ (fun U V => ((hom (k := k) U V).X (m : ℤ) : Type v))
      ((obj_tupleFace q _ _ _ _ _).trans
        ((topObj_castSucc T _ _).symm.trans (congrArg _ (castSucc_oldVertex h.1.1))))
      ((topObj_last T _).symm.trans (congrArg _ h.1.2.symm)))
      (L m (tupleFace κ (oldVertex i) (oldVertex ∘ c) ((monotone_oldVertex a).comp h.2.1.mono)
        fun t => monotone_oldVertex a (h.2.1.left_le t)))
  else if h : i = j ∧ m = 0 then
    cast (congrArg₂ (fun V (l : ℤ) =>
        ((hom (k := k) (topObj T (q.app (op ⦋a⦌) κ) i) V).X l : Type v))
      (congrArg _ h.1) (by rw [h.2]; rfl))
      (EnrichedDGCategory.id (k := k) (topObj T (q.app (op ⦋a⦌) κ) i))
  else 0

variable {L : ∀ (a : ℕ) (κ : K _⦋a⦌), (hom (k := k) ((q.app (op ⦋a⦌) κ).obj 0) T).X (a : ℤ)}
  {a m : ℕ}

/-- The values on tuples of old vertices are those of the diagram. -/
theorem coneValue_castSucc (κ : K _⦋a⦌) (i j : Fin (a + 1)) (e : Fin m → Fin (a + 1)) :
    HEq (coneValue q L κ m i.castSucc j.castSucc (Fin.castSucc ∘ e))
      ((q.app (op ⦋a⦌) κ).rawValue m i j e) := by
  rw [coneValue, dif_pos ⟨i.isLt, j.isLt⟩]
  refine (cast_heq _ _).trans (rawValue_heq rfl rfl ?_ ?_ fun t => ?_)
  all_goals exact oldVertex_castSucc _

/-- The values on tuples ending at the new vertex are the legs of the faces. -/
theorem coneValue_last (κ : K _⦋a⦌) (i : Fin (a + 1)) (e : Fin m → Fin (a + 1)) (he : Monotone e)
    (hie : ∀ t, i ≤ e t) :
    HEq (coneValue q L κ m i.castSucc (Fin.last _) (Fin.castSucc ∘ e))
      (L m (tupleFace κ i e he hie)) := by
  rw [coneValue, dif_neg fun h => lt_irrefl _ h.2,
    dif_pos ⟨⟨i.isLt, rfl⟩, ⟨Fin.le_last _, fun _ _ h => he h, hie, fun _ => Fin.le_last _⟩,
      fun t => (e t).isLt⟩]
  refine (cast_heq _ _).trans (congr_arg_heq (L m) (tupleFace_congr rfl ?_ (funext fun t => ?_) _ _ _ _))
  all_goals exact oldVertex_castSucc _

/-- The value on the full tuple is the leg. -/
theorem coneValue_midChain (κ : K _⦋a⦌) :
    HEq (coneValue q L κ a 0 (Fin.last _) (midChain a)) (L a κ) := by
  have h : tupleFace κ 0 (fun t : Fin a => (⟨t + 1, by omega⟩ : Fin (a + 1)))
      (fun _ _ h => Fin.mk_le_mk.2 (Nat.succ_le_succ h)) (fun _ => Fin.zero_le _) = κ := by
    unfold tupleFace
    refine Eq.trans (congrArg (fun f : ⦋a⦌ ⟶ ⦋a⦌ => K.map f.op κ) ?_) (K.map_id_apply (op ⦋a⦌) κ)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun w => ?_))
    induction w using Fin.cases with
    | zero => rfl
    | succ w => exact Fin.ext rfl
  exact (coneValue_last (L := L) κ 0 _ _ _).trans (congr_arg_heq (L a) h)

/-- The values on tuples through the new vertex to itself are identities or zero. -/
theorem coneValue_last_last (κ : K _⦋a⦌) (c : Fin (m + 1) → Fin (a + 1 + 1)) :
    coneValue q L κ (m + 1) (Fin.last _) (Fin.last _) c = 0 := by
  rw [coneValue, dif_neg fun h => lt_irrefl _ h.1, dif_neg fun h => lt_irrefl _ h.1.1,
    dif_neg fun h => Nat.succ_ne_zero m h.2]

/-- The value on the constant tuple at the new vertex is the identity. -/
theorem coneValue_last_last_zero (κ : K _⦋a⦌) (c : Fin 0 → Fin (a + 1 + 1)) :
    coneValue q L κ 0 (Fin.last _) (Fin.last _) c =
      EnrichedDGCategory.id (k := k) (topObj T (q.app (op ⦋a⦌) κ) (Fin.last _)) := by
  rw [coneValue, dif_neg fun h => lt_irrefl _ h.1, dif_neg fun h => lt_irrefl _ h.1.1,
    dif_pos ⟨rfl, rfl⟩]
  rfl

/-- The values on the tuples that meet the new vertex before their end are zero. -/
theorem coneValue_mem (κ : K _⦋a⦌) (i : Fin (a + 1)) (c : Fin m → Fin (a + 1 + 1))
    (hc : ∃ t, c t = Fin.last _) : coneValue q L κ m i.castSucc (Fin.last _) c = 0 := by
  rw [coneValue, dif_neg fun h => lt_irrefl _ h.2,
    dif_neg fun h => hc.elim fun t ht => absurd (h.2.2 t) (by simp [ht]),
    dif_neg fun h => (Fin.castSucc_lt_last i).ne h.1]

/-- A vertex of the enlarged simplex is new or old. -/
theorem eq_last_or_eq_castSucc (w : Fin (a + 1 + 1)) :
    w = Fin.last _ ∨ ∃ w' : Fin (a + 1), w = w'.castSucc :=
  (eq_or_ne w (Fin.last _)).imp_right fun h => (Fin.exists_castSucc_eq.2 h).imp fun _ e => e.symm

/-- Entries not meeting the new vertex are old. -/
theorem exists_comp_castSucc_eq {c : Fin m → Fin (a + 1 + 1)} (hc : ¬ ∃ t, c t = Fin.last _) :
    ∃ e : Fin m → Fin (a + 1), Fin.castSucc ∘ e = c :=
  ⟨fun t => (Fin.exists_castSucc_eq.2 fun h => hc ⟨t, h⟩).choose,
    funext fun t => (Fin.exists_castSucc_eq.2 fun h => hc ⟨t, h⟩).choose_spec⟩

/-- The vertices of the values are natural. -/
theorem topObj_extendLast {b : ℕ} (κ : K _⦋a⦌) (f : Fin (b + 1) →o Fin (a + 1))
    (w : Fin (b + 1 + 1)) :
    topObj T (q.app (op ⦋b⦌) (K.map (X := op ⦋a⦌) (Y := op ⦋b⦌)
        (SimplexCategory.mkHom f).op κ)) w =
      topObj T (q.app (op ⦋a⦌) κ) (extendLast f w) := by
  obtain rfl | ⟨w, rfl⟩ := eq_last_or_eq_castSucc w
  · rw [extendLast_last]
    exact (topObj_last _ _).trans (topObj_last _ _).symm
  · rw [extendLast_castSucc]
    refine (topObj_castSucc _ _ _).trans (Eq.trans ?_ (topObj_castSucc _ _ _).symm)
    exact congrFun (congrArg Simplex.obj (NatTrans.naturality_apply q
      (SimplexCategory.mkHom f).op κ)) w

/-- The values are natural in the simplex of the shape. -/
theorem coneValue_extendLast {b : ℕ} (κ : K _⦋a⦌) (f : Fin (b + 1) →o Fin (a + 1))
    {i j : Fin (b + 1 + 1)} {c : Fin m → Fin (b + 1 + 1)} (hc : IsChain i j c) :
    HEq (coneValue q L κ m (extendLast f i) (extendLast f j) (extendLast f ∘ c))
      (coneValue q L (K.map (X := op ⦋a⦌) (Y := op ⦋b⦌) (SimplexCategory.mkHom f).op κ) m i j c) := by
  have hnat : q.app (op ⦋b⦌) (K.map (X := op ⦋a⦌) (Y := op ⦋b⦌) (SimplexCategory.mkHom f).op κ) =
      (q.app (op ⦋a⦌) κ).map f := NatTrans.naturality_apply _ _ _
  obtain rfl | ⟨j, rfl⟩ := eq_last_or_eq_castSucc j
  · obtain rfl | ⟨i, rfl⟩ := eq_last_or_eq_castSucc i
    · rw [extendLast_last]
      obtain _ | m := m
      · rw [coneValue_last_last_zero, coneValue_last_last_zero]
        exact congr_arg_heq (fun X => EnrichedDGCategory.id (k := k) X)
          ((topObj_last _ _).trans (topObj_last _ _).symm)
      · rw [coneValue_last_last, coneValue_last_last]
        exact zero_heq ((topObj_last _ _).trans (topObj_last _ _).symm)
          ((topObj_last _ _).trans (topObj_last _ _).symm) rfl
    · rw [extendLast_last, extendLast_castSucc]
      by_cases hm : ∃ t, c t = Fin.last _
      · obtain ⟨t, ht⟩ := hm
        rw [coneValue_mem κ (f i) _ ⟨t, (congrArg (extendLast f) ht).trans (extendLast_last f)⟩,
          coneValue_mem _ i c ⟨t, ht⟩]
        exact zero_heq
          ((congrArg (topObj T _) (extendLast_castSucc f i).symm).trans
            (topObj_extendLast (T := T) κ f i.castSucc).symm)
          ((topObj_last _ _).trans (topObj_last _ _).symm) rfl
      obtain ⟨e, rfl⟩ := exists_comp_castSucc_eq hm
      rw [show extendLast f ∘ (Fin.castSucc ∘ e) = Fin.castSucc ∘ (f ∘ e) from
        funext fun t => extendLast_castSucc f (e t)]
      refine (coneValue_last κ (f i) (f ∘ e) (f.monotone.comp fun _ _ h => hc.mono h)
        fun t => f.monotone (hc.left_le t)).trans ?_
      refine HEq.trans (congr_arg_heq (L m) ?_) (coneValue_last _ i e (fun _ _ h => hc.mono h)
        fun t => hc.left_le t).symm
      unfold tupleFace
      rw [← Functor.map_comp_apply, ← op_comp]
      congr 3
      refine congrArg Quiver.Hom.op ?_
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun w => ?_))
      induction w using Fin.cases with
      | zero => rfl
      | succ w => rfl
  · obtain rfl | ⟨i, rfl⟩ := eq_last_or_eq_castSucc i
    · exact absurd hc.le (not_le.2 (Fin.castSucc_lt_last j))
    obtain ⟨e, rfl⟩ := exists_comp_castSucc_eq (c := c) fun ⟨t, ht⟩ =>
      (Fin.castSucc_lt_last j).not_ge (ht ▸ hc.le_right t)
    rw [extendLast_castSucc, extendLast_castSucc, show extendLast f ∘ (Fin.castSucc ∘ e) =
      Fin.castSucc ∘ (f ∘ e) from funext fun t => extendLast_castSucc f (e t)]
    refine (coneValue_castSucc κ _ _ _).trans (HEq.trans ?_ (coneValue_castSucc _ i j e).symm)
    refine (heq_of_eq (rawValue_map _ f ⟨hc.le, hc.mono, hc.left_le, hc.le_right⟩)).symm.trans ?_
    exact rawValue_heq hnat.symm rfl rfl rfl fun _ => rfl

/-- The values on the tuples that do not increase strictly are forced once the legs of the
degenerate simplices vanish. -/
theorem coneValue_eq_zero (hdeg : ∀ (a : ℕ) (κ : K _⦋a⦌), κ ∈ K.degenerate a → L a κ = 0)
    (κ : K _⦋a⦌) {i j : Fin (a + 1 + 1)} {c : Fin (m + 1) → Fin (a + 1 + 1)} (hc : IsChain i j c)
    (hs : ¬ IsStrictChain i j c) : coneValue q L κ (m + 1) i j c = 0 := by
  obtain rfl | ⟨j, rfl⟩ := eq_last_or_eq_castSucc j
  · obtain rfl | ⟨i, rfl⟩ := eq_last_or_eq_castSucc i
    · exact coneValue_last_last κ c
    · by_cases hm : ∃ t, c t = Fin.last _
      · exact coneValue_mem κ i c hm
      obtain ⟨e, rfl⟩ := exists_comp_castSucc_eq hm
      refine eq_of_heq ((coneValue_last κ i e (fun _ _ h => hc.mono h) hc.left_le).trans ?_)
      rw [hdeg]
      · exact zero_heq ((obj_tupleFace q _ _ _ _ _).trans (topObj_castSucc T _ _).symm)
          (topObj_last T _).symm rfl
      obtain ⟨p, hp⟩ : ∃ p : Fin (m + 1), tupleHom i e (fun _ _ h => hc.mono h) hc.left_le
          p.castSucc = tupleHom i e (fun _ _ h => hc.mono h) hc.left_le p.succ := by
        by_contra hne
        refine hs ?_
        have hmono : StrictMono (tupleHom i e (fun _ _ h => hc.mono h) hc.left_le) :=
          Fin.strictMono_iff_lt_succ.2 fun p => lt_of_le_of_ne
            ((tupleHom i e _ _).monotone Fin.castSucc_lt_succ.le) fun h => hne ⟨p, h⟩
        exact ⟨Fin.castSucc_lt_last i, fun u w h => hmono (Fin.succ_lt_succ_iff.2 h),
          fun t => hmono (Fin.succ_pos t), fun t => Fin.castSucc_lt_last _⟩
      rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
      refine ⟨p, tupleFace κ i (fun t => tupleHom i e (fun _ _ h => hc.mono h) hc.left_le
        (p.succ.succAbove t.succ)) (fun u w h => (tupleHom i e _ _).monotone
          ((Fin.strictMono_succAbove _).monotone (Fin.succ_le_succ_iff.2 h)))
          (fun t => (tupleHom i e (fun _ _ h => hc.mono h) hc.left_le).monotone (Fin.zero_le _)), ?_⟩
      unfold tupleFace
      refine (K.map_comp_apply _ _ κ).symm.trans ?_
      rw [← op_comp]
      congr 3
      refine congrArg Quiver.Hom.op ?_
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun w => ?_))
      have key : ∀ w, tupleHom i e (fun _ _ h => hc.mono h) hc.left_le
          (p.succ.succAbove (p.predAbove w)) =
            tupleHom i e (fun _ _ h => hc.mono h) hc.left_le w := fun w => by
        rcases eq_or_ne w p.succ with rfl | hw
        · rw [Fin.predAbove_succ_self, Fin.succAbove_succ_self]
          exact hp
        · rw [Fin.succ_succAbove_predAbove hw]
      refine Eq.trans ?_ (key w)
      show Fin.cases i _ (p.predAbove w) = tupleHom i e (fun _ _ h => hc.mono h) hc.left_le
        (p.succ.succAbove (p.predAbove w))
      generalize p.predAbove w = r
      induction r using Fin.cases with
      | zero => rw [Fin.succ_succAbove_zero]; rfl
      | succ r => rfl
  · obtain rfl | ⟨i, rfl⟩ := eq_last_or_eq_castSucc i
    · exact absurd hc.le (not_le.2 (Fin.castSucc_lt_last j))
    obtain ⟨e, rfl⟩ := exists_comp_castSucc_eq (c := c) fun ⟨t, ht⟩ =>
      (Fin.castSucc_lt_last j).not_ge (ht ▸ hc.le_right t)
    refine eq_of_heq ((coneValue_castSucc κ i j e).trans (HEq.trans ?_
      (zero_heq (topObj_castSucc T (q.app (op ⦋a⦌) κ) i).symm
        (topObj_castSucc T (q.app (op ⦋a⦌) κ) j).symm rfl)))
    refine heq_of_eq ((q.app (op ⦋a⦌) κ).valueAt_eq_zero (m := m + 1) (i := i) (j := j) (c := e) rfl rfl
      (.inr (Nat.succ_ne_zero m))
      fun h => hs ?_)
    exact ⟨Fin.castSucc_lt_castSucc_iff.2 h.lt, fun _ _ e => Fin.castSucc_lt_castSucc_iff.2
      (h.strictMono e), fun t => Fin.castSucc_lt_castSucc_iff.2 (h.left_lt t),
      fun t => Fin.castSucc_lt_castSucc_iff.2 (h.lt_right t)⟩

/-- The value on a tuple of old vertices satisfies its equation. -/
theorem boundaryEq_coneValue_castSucc (κ : K _⦋a⦌) {i j : Fin (a + 1)} {e : Fin m → Fin (a + 1)}
    (he : IsChain i j e) :
    BoundaryEq (coneValue q L κ) m i.castSucc j.castSucc (Fin.castSucc ∘ e) :=
  (boundaryEq_pullback (g := coneValue q L κ) (f := (q.app (op ⦋a⦌) κ).rawValue) Fin.castSucc
    (fun w => (topObj_castSucc T _ w).symm) (S := fun _ => True)
    (fun _ i' j' c' _ _ => coneValue_castSucc κ i' j' c') he trivial fun _ => trivial).2
    ((q.app (op ⦋a⦌) κ).boundaryEq_rawValue he)

/-- The face map of a strictly increasing tuple of old vertices carries its full tuple to it. -/
theorem extendLast_tupleHom (i : Fin (a + 1)) (e : Fin m → Fin (a + 1)) (he : Monotone e)
    (hie : ∀ t, i ≤ e t) :
    extendLast (tupleHom i e he hie) 0 = i.castSucc ∧
      extendLast (tupleHom i e he hie) ∘ midChain m = Fin.castSucc ∘ e :=
  ⟨extendLast_castSucc (tupleHom i e he hie) 0, funext fun t =>
    (congrArg (extendLast (tupleHom i e he hie)) (Fin.ext rfl :
      midChain m t = (t.succ).castSucc)).trans (extendLast_castSucc _ _)⟩

/-- Legs satisfying their equations, zero on degenerate simplices, form a cocone. -/
theorem exists_topCocone (hdeg : ∀ (a : ℕ) (κ : K _⦋a⦌), κ ∈ K.degenerate a → L a κ = 0)
    (heq : ∀ (a : ℕ) (κ : K _⦋a⦌), BoundaryEq (coneValue q L κ) a 0 (Fin.last _) (midChain a)) :
    ∃ c : TopCocone q T, ∀ (a : ℕ) (κ : K _⦋a⦌), HEq (c.leg κ) (L a κ) := by
  have hall : ∀ {a : ℕ} (κ : K _⦋a⦌) {m : ℕ} {i j : Fin (a + 1 + 1)}
      {c : Fin m → Fin (a + 1 + 1)}, IsStrictChain i j c → BoundaryEq (coneValue q L κ) m i j c := by
    intro a κ m i j c hs
    obtain rfl | ⟨j, rfl⟩ := eq_last_or_eq_castSucc j
    · obtain rfl | ⟨i, rfl⟩ := eq_last_or_eq_castSucc i
      · exact absurd hs.lt (lt_irrefl _)
      obtain ⟨e, rfl⟩ := exists_comp_castSucc_eq (c := c) fun ⟨t, ht⟩ => (hs.lt_right t).ne ht
      have he : Monotone e := fun _ _ h => hs.isChain.mono h
      obtain ⟨h₀, h₁⟩ := extendLast_tupleHom i e he hs.isChain.left_le
      have := (boundaryEq_pullback (g := coneValue q L κ)
        (extendLast (tupleHom i e he hs.isChain.left_le)) (fun w => topObj_extendLast κ _ w)
        (S := fun _ => True) (fun _ _ _ _ hc _ => coneValue_extendLast κ _ hc)
        (isChain_midChain m) trivial fun _ => trivial).2 (heq m _)
      rw [h₀, h₁, extendLast_last] at this
      exact this
    · obtain rfl | ⟨i, rfl⟩ := eq_last_or_eq_castSucc i
      · exact absurd hs.lt (not_lt.2 (Fin.castSucc_lt_last j).le)
      obtain ⟨e, rfl⟩ := exists_comp_castSucc_eq (c := c) fun ⟨t, ht⟩ =>
        (Fin.castSucc_lt_last j).not_gt (ht ▸ hs.lt_right t)
      exact boundaryEq_coneValue_castSucc κ ⟨hs.isChain.le, hs.isChain.mono, hs.isChain.left_le,
        hs.isChain.le_right⟩
  let x : ∀ {a : ℕ}, K _⦋a⦌ → Simplex k C (a + 1) := fun {a} κ =>
    { obj := topObj T (q.app (op ⦋a⦌) κ)
      f := fun m i j c _ => coneValue q L κ m i j c
      f_self := fun i c h => by
        obtain rfl | ⟨i, rfl⟩ := eq_last_or_eq_castSucc i
        · exact coneValue_last_last_zero κ c
        obtain rfl : c = Fin.castSucc ∘ Fin.elim0 := funext fun t => t.elim0
        refine eq_of_heq ((coneValue_castSucc κ i i Fin.elim0).trans ?_)
        refine (heq_of_eq ((Simplex.rawValue_eq _ ⟨le_rfl, fun t => t.elim0, fun t => t.elim0,
          fun t => t.elim0⟩).trans (Simplex.f_self _ _ _ _))).trans ?_
        exact congr_arg_heq (fun V => EnrichedDGCategory.id (k := k) V) (topObj_castSucc T _ i).symm
      f_eq_zero := fun m i j c h hs => coneValue_eq_zero hdeg κ h hs
      d_f_zero := fun i j c h hs => hall κ hs
      d_f_succ := fun m i j c h hs => hall κ hs }
  refine ⟨{ simplex := x, last := fun κ => topObj_last T _, map_castSucc := fun {a} κ => ?_,
            map_extendLast := fun {a b} f κ => ?_ }, fun a κ => ?_⟩
  · refine Simplex.ext_rawValue (funext (topObj_castSucc T _)) fun m i j c h => ?_
    exact ((heq_of_eq (rawValue_map (x κ) _ h)).trans (heq_of_eq ((x κ).rawValue_eq (h.map _)))).trans
      (coneValue_castSucc κ i j c)
  · refine Simplex.ext_rawValue (funext fun w => (topObj_extendLast κ f w).symm) fun m i j c h => ?_
    exact ((heq_of_eq (rawValue_map (x κ) _ h)).trans (heq_of_eq ((x κ).rawValue_eq (h.map _)))).trans
      ((coneValue_extendLast κ f h).trans (heq_of_eq ((x _).rawValue_eq h).symm))
  · exact (valueAt_heq _ _ _ _).trans ((heq_of_eq ((x κ).rawValue_eq (isChain_midChain a))).trans
      (coneValue_midChain κ))

/-- The prescription on a tuple with an immediate repetition vanishes, for values that vanish on
such tuples and are identities on constant ones. -/
theorem rhs_eq_zero_of_repeat {N : ℕ} {X : Fin (N + 1) → C}
    {g : ∀ (m : ℕ) (i j : Fin (N + 1)), (Fin m → Fin (N + 1)) →
      (hom (k := k) (X i) (X j)).X (m : ℤ)}
    (hz : ∀ (m : ℕ) (i j : Fin (N + 1)) (c : Fin (m + 1) → Fin (N + 1)), IsChain i j c →
      ¬ IsStrictChain i j c → g (m + 1) i j c = 0)
    (hid : ∀ (i : Fin (N + 1)) (c : Fin 0 → Fin (N + 1)),
      g 0 i i c = EnrichedDGCategory.id (k := k) (X i))
    {m : ℕ} {i j : Fin (N + 1)} {c : Fin (m + 1) → Fin (N + 1)} (h : IsChain i j c)
    (hrep : c 0 = i ∨ ∃ r : Fin m, c r.castSucc = c r.succ) : rhs g m i j c = 0 := by
  have hz' : ∀ {l : ℕ} {a b : Fin (N + 1)} {e : Fin l → Fin (N + 1)}, IsChain a b e → 0 < l →
      ¬ IsStrictChain a b e → g l a b e = 0 := by
    rintro (_ | l) a b e he hl hn
    · exact absurd hl (lt_irrefl _)
    · exact hz l a b e he hn
  rcases hrep with h0 | ⟨r, hr⟩
  · subst h0
    refine Finset.sum_eq_zero fun t _ => smul_eq_zero_of_right _ ?_
    induction t using Fin.cases with
    | zero =>
      refine sub_eq_zero.2 ?_
      have key : ∀ (l : ℕ) (u : Fin l → Fin (N + 1)) (hl : l = m),
          (∀ s : Fin l, u s = c ((0 : Fin (m + 1)).succAbove (Fin.cast hl s))) →
            g m (c 0) j (c ∘ (0 : Fin (m + 1)).succAbove) =
              two g (show l + 0 = m by omega) (c 0) (c 0) j u (lowerPart c 0) := by
        rintro l u rfl hu
        unfold two
        erw [hid]
        exact (congrArg (g l (c 0) j) (funext fun s => (hu s).symm)).trans
          (EnrichedDGCategory.comp_id (k := k) (l : ℤ) _).symm
      refine (key (m - ((0 : Fin (m + 1)) : ℕ)) (upperPart c 0) rfl fun s => ?_)
      exact congrArg c (Fin.ext (by
        rw [succAbove_val]
        show (0 : ℕ) + 1 + (s : ℕ) = _
        simp only [skip, Fin.val_zero, Nat.not_lt_zero, if_false]
        show 0 + 1 + (s : ℕ) = (s : ℕ) + 1
        omega))
    | succ t =>
      have hm : 0 < m := t.pos
      have e0 : t.succ.succAbove (⟨0, by omega⟩ : Fin m) = 0 := by
        refine Fin.ext ?_; rw [succAbove_val]; simp [skip]
      rw [hz' (h.delete _) (by omega) fun hs => (hs.left_lt ⟨0, by omega⟩).ne
          (congrArg c e0).symm]
      unfold two
      erw [hz' (h.lower t.succ) (Nat.succ_pos _) fun hs => (hs.left_lt ⟨0, Nat.succ_pos _⟩).ne rfl,
        map_zero, sub_zero]
  have hrr : (r : ℕ) + 1 < m + 1 := by omega
  unfold rhs
  rw [← Finset.sum_subset (Finset.subset_univ {r.castSucc, r.succ}) fun t _ ht => ?_,
    Finset.sum_pair (Fin.castSucc_lt_succ (i := r)).ne]
  · have hsign : ((m + 1 - (r.castSucc : ℕ) : ℕ) : ℤ).negOnePow =
        -(((m + 1 - (r.succ : ℕ) : ℕ) : ℤ).negOnePow) := by
      rw [← Int.negOnePow_succ]
      congr 1
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    have hu : two g (show m - (r.castSucc : ℕ) + (r.castSucc : ℕ) = m by simp) i
        (c r.castSucc) j (upperPart c r.castSucc) (lowerPart c r.castSucc) = 0 := by
      unfold two
      rw [hz' (h.upper _) (by simp) fun hs => (hs.left_lt ⟨0, by simp⟩).ne
        (hr.trans (congrArg c (Fin.ext (by simp)))), map_zero, LinearMap.zero_apply]
    have hl : two g (show m - (r.succ : ℕ) + (r.succ : ℕ) = m by simp) i
        (c r.succ) j (upperPart c r.succ) (lowerPart c r.succ) = 0 := by
      unfold two
      rw [hz' (h.lower _) (by simp) fun hs => (hs.lt_right ⟨r, by simp⟩).ne
        ((congrArg c (Fin.ext rfl)).trans hr), map_zero]
    have hdel : c ∘ r.castSucc.succAbove = c ∘ r.succ.succAbove := by
      funext s
      rcases eq_or_ne s r with rfl | hs
      · simp only [Function.comp_apply, Fin.succAbove_castSucc_self, Fin.succAbove_succ_self, hr]
      · refine congrArg c (Fin.ext ?_)
        have : (s : ℕ) ≠ r := fun e => hs (Fin.ext e)
        simp only [succAbove_val, skip, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
    erw [hu, hl, sub_zero, sub_zero, hdel, hsign, Units.neg_smul, neg_add_cancel]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    have h1 : (t : ℕ) ≠ r := fun e => ht.1 (Fin.ext e)
    have h2 : (t : ℕ) ≠ r + 1 := fun e => ht.2 (Fin.ext e)
    obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq (x := r.castSucc) (y := t) (Ne.symm ht.1)
    obtain ⟨s', hs'⟩ := Fin.exists_succAbove_eq (x := r.succ) (y := t) (Ne.symm ht.2)
    have hss : s < s' := (Fin.strictMono_succAbove t).lt_iff_lt.1
      (by rw [hs, hs']; exact Fin.castSucc_lt_succ)
    refine smul_eq_zero_of_right _ ?_
    rw [hz' (h.delete _) (by omega) fun e => (e.strictMono hss).ne
      (by simp only [Function.comp_apply, hs, hs', hr]), zero_sub, neg_eq_zero]
    unfold two
    rcases Nat.lt_or_gt_of_ne h1 with hlt | hgt
    · erw [hz' (h.upper t) (by omega) fun e => (e.strictMono (show
          (⟨(r : ℕ) - t - 1, by omega⟩ : Fin (m - t)) < ⟨r - t, by omega⟩ from
            Fin.mk_lt_mk.2 (by omega))).ne
          ((congrArg c (Fin.ext (by simp; omega))).trans (hr.trans
            (congrArg c (Fin.ext (by simp; omega))))), map_zero, LinearMap.zero_apply]
    · erw [hz' (h.lower t) (by omega) fun e => (e.strictMono (show
          (⟨r, hgt⟩ : Fin (t : ℕ)) < ⟨r + 1, by omega⟩ from Fin.mk_lt_mk.2 (by omega))).ne
          ((congrArg c (Fin.ext rfl)).trans (hr.trans (congrArg c (Fin.ext rfl)))), map_zero]

/-- The prescription on the full tuple of a degenerate simplex vanishes. -/
theorem rhs_coneValue_eq_zero (hdeg : ∀ (a : ℕ) (κ : K _⦋a⦌), κ ∈ K.degenerate a → L a κ = 0)
    (κ : K _⦋m + 1⦌) (hκ : κ ∈ K.degenerate (m + 1)) :
    rhs (coneValue q L κ) m 0 (Fin.last _) (midChain (m + 1)) = 0 := by
  rw [SSet.degenerate_eq_iUnion_range_σ] at hκ
  obtain ⟨p, l, rfl⟩ : ∃ p : Fin (m + 1), ∃ l, K.σ p l = κ := by simpa using hκ
  let F := extendLast (SimplexCategory.σ p).toOrderHom
  have hF : ∀ w : Fin (m + 1 + 1), F w.castSucc = (p.predAbove w).castSucc := fun w =>
    extendLast_castSucc _ w
  refine eq_of_heq ((rhs_pullback (g := coneValue q L l) (f := coneValue q L (K.σ p l)) F
    (fun w => topObj_extendLast l (SimplexCategory.σ p).toOrderHom w) (S := fun _ => True)
    (fun _ _ _ _ hc _ => coneValue_extendLast l _ hc) (isChain_midChain (m + 1)) trivial
    fun _ => trivial).symm.trans ?_)
  rw [rhs_eq_zero_of_repeat (fun _ _ _ _ hc hs => coneValue_eq_zero hdeg l hc hs) (fun i c => ?hid)
    ((isChain_midChain (m + 1)).map F) ?hrep]
  · exact zero_heq (topObj_extendLast l _ _).symm (topObj_extendLast l _ _).symm rfl
  case hid =>
    obtain rfl | ⟨i, rfl⟩ := eq_last_or_eq_castSucc i
    · exact coneValue_last_last_zero l c
    obtain rfl : c = Fin.castSucc ∘ Fin.elim0 := funext fun t => t.elim0
    refine eq_of_heq ((coneValue_castSucc l i i Fin.elim0).trans ?_)
    refine (heq_of_eq ((Simplex.rawValue_eq _ ⟨le_rfl, fun t => t.elim0, fun t => t.elim0,
      fun t => t.elim0⟩).trans (Simplex.f_self _ _ _ _))).trans ?_
    exact congr_arg_heq (fun V => EnrichedDGCategory.id (k := k) V) (topObj_castSucc T _ i).symm
  case hrep =>
    have hat : ∀ t : Fin (m + 1), midChain (m + 1) t = t.succ.castSucc := fun t => Fin.ext rfl
    rcases Nat.eq_zero_or_pos (p : ℕ) with hp | hp
    · refine .inl ?_
      show F (midChain (m + 1) 0) = F (0 : Fin (m + 1 + 1)).castSucc
      obtain rfl : p = 0 := Fin.ext hp
      rw [hat, hF, hF, Fin.predAbove_succ_self]
      exact congrArg _ (Fin.predAbove_castSucc_self 0).symm
    · refine .inr ⟨⟨(p : ℕ) - 1, by omega⟩, ?_⟩
      show F (midChain (m + 1) _) = F (midChain (m + 1) _)
      rw [hat, hat, hF, hF, show (⟨(p : ℕ) - 1, by omega⟩ : Fin m).castSucc.succ = p.castSucc from
        Fin.ext (show (p : ℕ) - 1 + 1 = p by omega),
        show (⟨(p : ℕ) - 1, by omega⟩ : Fin m).succ.succ = p.succ from
          Fin.ext (show (p : ℕ) - 1 + 1 + 1 = p + 1 by omega),
        Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]

end InfinityCat.DGNerve
