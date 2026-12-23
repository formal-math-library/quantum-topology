/-
Capping a circle is injective.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.CapInverse
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.CapMem

/-!
# Capping is injective

Uncapping a capped stable surface gives the surface up to its sign.

## Main results

* `FurtherNotions.CircleCap.exists_uncap_cap`: uncapping a capped surface.
* `FurtherNotions.CircleCap.cap_injective`: capping is injective.
-/

universe w u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList
  FurtherTheory.Costello

variable {L : Type u} {K : Type w} [Field K] [CharZero K] {d : ℤ} {α β X : OpenClosedBoundary L}
  {b : L}

section Front

variable {Q : Type*} [AddCommGroup Q] {pre M : CellList α β}

/-- Reading the disc with the slot `a`, if it is in front. -/
theorem pull_onDisc_cons {a : ℕ} {la : Option L} {A : List (ℕ × Option L)}
    (hs : (CellList.slots (disc ((a, la) :: A) :: M)).Nodup)
    (G : List (ℕ × Option L) → CellList α β → Q) :
    pull d (onDisc fun w l => after a (fun A => G A l) w) (disc ((a, la) :: A) :: M) = G A M := by
  simp only [CellList.slots, List.flatMap_cons, List.map_append, List.nodup_append] at hs
  rw [pull_cons_eq fun y hy l' => onDisc_after_eq_zero (fun h => ?_) _ _]
  · exact onDisc_after_cons hs.1 _ _
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    exact hs.2.2 _ (by simp [word]) _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, hy, hz⟩)) rfl

/-- Reading the edge at the slot `a`, if it is in front. -/
theorem pull_onEdge_cons {a c : ℕ} (he : ((edge a c :: M).flatMap ends).Nodup)
    {T : ℕ → ℕ → CellList α β → Q} (hT : ∀ a' c' l, a' ≠ a → T a' c' l = 0) :
    pull d (onEdge d T) (edge a c :: M) = T a c M := by
  simp only [List.flatMap_cons, ends, List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, not_or] at he
  rw [pull_cons_eq, onEdge, hT c a M (Ne.symm he.1.1), smul_zero, add_zero]
  intro y hy l
  cases y with
  | edge a' c' =>
    have h : a' ≠ a ∧ c' ≠ a := by
      constructor <;> rintro rfl <;> exact he.1.2 (List.mem_flatMap.2 ⟨_, hy, by simp [ends]⟩)
    rw [onEdge, hT _ _ _ h.1, hT _ _ _ h.2, smul_zero, add_zero]
  | _ => rfl

/-- Reading the outgoing interval, if it is in front. -/
theorem pull_onOut_cons {o : Fin β.numOpen} {s : ℕ} (h : CellList.IsNodal (openOut o s :: M))
    (T : ℕ → CellList α β → Q) : pull d (onOut o T) (openOut o s :: M) = T s M := by
  have hn := h.openOut_perm.nodup_iff.2 (List.nodup_finRange _)
  simp only [List.filterMap_cons, openOutIndex, List.map_cons, List.nodup_cons] at hn
  rw [pull_cons_eq, onOut, if_pos rfl]
  intro y hy l
  cases y with
  | openOut o' a =>
    refine if_neg ?_
    rintro rfl
    exact hn.1 (List.mem_map.2 ⟨(o', a), List.mem_filterMap.2 ⟨_, hy, rfl⟩, rfl⟩)
  | _ => rfl

/-- The slots of the last items of a surface. -/
theorem nodup_slots_of_append (h : CellList.IsNodal (pre ++ M)) : (CellList.slots M).Nodup := by
  have := h.nodup_slots
  simp only [CellList.slots, List.flatMap_append, List.map_append] at this
  exact this.of_append_right

/-- The ends of the last items of a surface. -/
theorem nodup_ends_of_append (h : CellList.IsNodal (pre ++ M)) : (M.flatMap ends).Nodup := by
  have := h.ends_perm.nodup_iff.2 h.nodup_slots
  rw [List.flatMap_append] at this
  exact this.of_append_right

/-- The order of the items changes values by a sign. -/
theorem exists_units_smul_perm {l l' : CellList α β} (p : l.Perm l') :
    ∀ {f : CellList α β → Q}, (∀ n, IsKoszul d n f) → ∃ u : ℤˣ, f l = u • f l' := by
  induction p with
  | nil => exact fun _ => ⟨1, (one_smul _ _).symm⟩
  | cons x _ ih => exact fun hf => ih fun n => (hf (n + 1)).cons x
  | swap x y l => exact fun hf => ⟨_, (hf _).exchange [] l y x rfl⟩
  | trans _ _ ih ih' =>
    intro f hf
    obtain ⟨u, hu⟩ := ih hf
    obtain ⟨u', hu'⟩ := ih' hf
    exact ⟨u * u', by rw [hu, hu', mul_smul]⟩

/-- The first slot of a disc changes values by a sign. -/
theorem exists_units_smul_rotate {f : CellList α β → Q} (hf : ∀ n, IsKoszul d n f)
    (pre post : CellList α β) (v v' : List (ℕ × Option L)) :
    ∃ u : ℤˣ, f (pre ++ disc (v ++ v') :: post) = u • f (pre ++ disc (v' ++ v) :: post) := by
  induction v generalizing v' with
  | nil => exact ⟨1, by simp⟩
  | cons q v ih =>
    obtain ⟨u, hu⟩ := ih (v' ++ [q])
    refine ⟨(((v ++ v').length + 1 - 3 : ℕ) : ℤ).negOnePow * u, ?_⟩
    rw [List.cons_append, (hf _).rotate pre post q (v ++ v') rfl, List.append_assoc, hu,
      List.append_assoc, List.singleton_append, ← mul_smul]

end Front

section Values

variable {v x y p q : ℕ} {w : ℕ × Option L} {P B R : List (ℕ × Option L)}
  {post : CellList α (X.union (circleBoundary L))}

omit [CharZero K] in
/-- Uncapping, if the interval and its disc are in front. -/
theorem uncap_cons {lv : Option L} {x y : ℕ × Option L} {M : CellList α (X.union (capInterval b))}
    (h : CellList.IsNodal
      (openOut (capSlot X b) v :: disc ((v, lv) :: x :: (B ++ [y])) :: M)) :
    uncap K d α X b (openOut (capSlot X b) v :: disc ((v, lv) :: x :: (B ++ [y])) :: M) =
      uncapEdge K d α X b x B y.1 M := by
  rw [uncap, pull_onOut_cons h, pull_onDisc_cons (nodup_slots_of_append (pre := [_]) h)
    (uncapDisc K d α X b)]
  simp [uncapDisc]

omit [CharZero K] in
/-- Uncapping, if the disc of the interval is joined to another disc. -/
theorem uncap_of_joined {lv lp : Option L} {x y : ℕ × Option L} {A : List (ℕ × Option L)}
    {M : CellList α (X.union (capInterval b))} (h : CellList.IsNodal
      (openOut (capSlot X b) v :: disc ((v, lv) :: x :: (B ++ [y])) :: edge x.1 p ::
        disc ((p, lp) :: A) :: M)) (hp : p ≠ y.1) :
    uncap K d α X b (openOut (capSlot X b) v :: disc ((v, lv) :: x :: (B ++ [y])) :: edge x.1 p ::
      disc ((p, lp) :: A) :: M) = uncapTriangle K d α X b B y.1 A M := by
  rw [uncap_cons h, uncapEdge, pull_onEdge_cons (nodup_ends_of_append (pre := [_, _]) h)
    fun a' c' l ha => if_neg ha, if_pos rfl, if_neg hp]
  exact pull_onDisc_cons (nodup_slots_of_append (pre := [_, _, _]) h)
    (uncapTriangle K d α X b B y.1)

omit [CharZero K] in
/-- Uncapping, if the disc of the interval is joined to itself. -/
theorem uncap_of_loop {lv : Option L} {x y : ℕ × Option L}
    {M : CellList α (X.union (capInterval b))} (h : CellList.IsNodal
      (openOut (capSlot X b) v :: disc ((v, lv) :: x :: (B ++ [y])) :: edge x.1 y.1 :: M)) :
    uncap K d α X b (openOut (capSlot X b) v :: disc ((v, lv) :: x :: (B ++ [y])) ::
      edge x.1 y.1 :: M) =
        uncapValue K d α X b (x :: B) (disc [(y.1, x.2)] :: edge x.1 y.1 :: M) := by
  rw [uncap_cons h, uncapEdge, pull_onEdge_cons (nodup_ends_of_append (pre := [_, _]) h)
    fun a' c' l ha => if_neg ha, if_pos rfl, if_pos rfl]

omit [CharZero K] in
/-- The value at a triangle, if its other edge is in front. -/
theorem uncapTriangle_cons {q w : ℕ × Option L} {M : CellList α (X.union (capInterval b))}
    (he : ((edge y q.1 :: M).flatMap ends).Nodup) :
    uncapTriangle K d α X b B y [q, w] (edge y q.1 :: M) = uncapValue K d α X b (w :: B) M := by
  rw [uncapTriangle, pull_onEdge_cons he fun a' c' l ha => if_neg fun h => ha h.1,
    if_pos ⟨rfl, rfl⟩]

omit [CharZero K] in
/-- The value at items beside the interval. -/
theorem uncapValue_map_besideInterval (W : List (ℕ × Option L))
    (hpost : ∀ z ∈ post, z.annulusIndex = none) :
    uncapValue K d α X b W (post.map (besideInterval X b)) =
      chainClass K d (annulus (capCircle X) W :: post) := by
  rw [uncapValue, List.map_map]
  congr 2
  exact (List.map_congr_left fun z hz => besideCircle_besideInterval (hpost z hz)).trans
    (List.map_id _)

omit [CharZero K] in
/-- Uncapping a term of a capped surface reads its second disc. -/
theorem exists_uncap_capTerm (h : (capTerm X b v x y p q w P B R post).IsNodal) (hp : p ≠ y) :
    ∃ u : ℤˣ, uncap K d α X b (capTerm X b v x y p q w P B R post) =
      u • uncapTriangle K d α X b B y ((q, lastBrane (w :: (P ++ B))) :: (R ++ w :: P))
        (edge y q :: post.map (besideInterval X b)) := by
  let D : Item α (X.union (capInterval b)) :=
    disc ((v, some b) :: (x, lastBrane (w :: P)) :: (B ++ [(y, some b)]))
  let T : CellList α (X.union (capInterval b)) := edge y q :: post.map (besideInterval X b)
  let A : List (ℕ × Option L) := (p, some b) :: (q, lastBrane (w :: (P ++ B))) :: R
  have e : (capTerm X b v x y p q w P B R post).Perm
      ([openOut (capSlot X b) v, D, edge x p] ++ disc ((w :: P) ++ A) :: T) :=
    (List.perm_middle (l₁ := [D, disc ((w :: P) ++ A), edge x p, edge y q])).trans
      (.cons _ (.cons _ (.swap _ _ _)))
  obtain ⟨u, hu⟩ := exists_units_smul_perm e (isKoszul_uncap (K := K) (d := d))
  obtain ⟨u', hu'⟩ := exists_units_smul_rotate (isKoszul_uncap (K := K) (d := d) (α := α) (X := X)
    (b := b)) [openOut (capSlot X b) v, D, edge x p] T (w :: P) A
  have h₁ : CellList.IsNodal
      ([openOut (capSlot X b) v, D, edge x p] ++ disc (A ++ w :: P) :: T) :=
    (h.of_perm e).rotate_append
  refine ⟨u * u', ?_⟩
  rw [hu, hu', mul_smul]
  exact congrArg (u • u' • ·) (uncap_of_joined (x := (x, _)) (y := (y, _)) h₁ hp)

omit [CharZero K] in
/-- Uncapping kills the terms of a capped surface but the first one. -/
theorem uncap_capTerm_eq_zero (hPR : P ++ R ≠ [])
    (h : (capTerm X b v x y p q w P B R post).IsNodal) (hp : p ≠ y) :
    uncap K d α X b (capTerm X b v x y p q w P B R post) = 0 := by
  obtain ⟨u, hu⟩ := exists_uncap_capTerm (K := K) (d := d) h hp
  have hA : (R ++ w :: P).length ≠ 1 := by
    have := List.length_pos_iff.2 hPR
    simp only [List.length_append, List.length_cons] at this ⊢
    omega
  rw [hu]
  match R ++ w :: P, hA with
  | [], _ | _ :: _ :: _, _ => exact smul_zero u

omit [CharZero K] in
/-- **Uncapping the first term** of a capped surface gives the surface. -/
theorem exists_uncap_capTerm_nil (hpost : ∀ z ∈ post, z.annulusIndex = none)
    (h : (capTerm X b v x y p q w [] B [] post).IsNodal) (hp : p ≠ y) :
    ∃ u : ℤˣ, uncap K d α X b (capTerm X b v x y p q w [] B [] post) =
      u • chainClass K d (annulus (capCircle X) (w :: B) :: post) := by
  obtain ⟨u, hu⟩ := exists_uncap_capTerm (K := K) (d := d) h hp
  refine ⟨u, ?_⟩
  rw [hu, ← uncapValue_map_besideInterval (b := b) _ hpost]
  refine congrArg (u • ·) (uncapTriangle_cons (q := (q, _)) ?_)
  have he := nodup_ends_of_append (pre := [_, _, _]) h
  simp only [List.flatMap_cons, ends, List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, not_or] at he ⊢
  exact ⟨⟨he.1.1, he.1.2.2⟩, he.2.1.2, he.2.2.2⟩

omit [CharZero K] in
/-- **Uncapping one disc** around the interval gives a surface with a unit at the marked point. -/
theorem exists_uncap_loop {lv lx ly : Option L} (hpost : ∀ z ∈ post, z.annulusIndex = none)
    (h : CellList.IsNodal (disc ((v, lv) :: (x, lx) :: (B ++ [(y, ly)])) :: edge x y ::
      openOut (capSlot X b) v :: post.map (besideInterval X b))) :
    ∃ u : ℤˣ, uncap K d α X b (disc ((v, lv) :: (x, lx) :: (B ++ [(y, ly)])) :: edge x y ::
      openOut (capSlot X b) v :: post.map (besideInterval X b)) = u • chainClass K d
        (annulus (capCircle X) ((x, lx) :: B) :: disc [(y, lx)] :: edge x y :: post) := by
  have e := List.perm_middle (a := openOut (capSlot X b) v) (l₁ := [disc ((v, lv) :: (x, lx) ::
    (B ++ [(y, ly)])), edge x y]) (l₂ := post.map (besideInterval (α := α) X b))
  obtain ⟨u, hu⟩ := exists_units_smul_perm e (isKoszul_uncap (K := K) (d := d))
  refine ⟨u, ?_⟩
  rw [← uncapValue_map_besideInterval (b := b) _ (by simpa [annulusIndex])]
  exact hu.trans (congrArg (u • ·) (uncap_of_loop (x := (x, lx)) (y := (y, ly)) (h.of_perm e)))

end Values

section Rename

/-- Renaming slots that do not occur in an item. -/
theorem mapSlots_eq_self {f : ℕ → ℕ} (z : Item α β) (hw : ∀ a ∈ z.word.map Prod.fst, f a = a)
    (he : ∀ a ∈ z.ends, f a = a) : z.mapSlots f = z :=
  (mapSlots_congr z (g := id) hw he).trans (by cases z <;> simp [mapSlots])

omit [CharZero K] in
/-- The slots of a unit at the marked point of the circle may be renamed. -/
theorem chainClass_rename_unit {w u x y : ℕ} {lw : Option L} {B : List (ℕ × Option L)}
    {T : CellList α (X.union (circleBoundary L))} (hl : CellList.IsNodal
      (annulus (capCircle X) ((w, lw) :: B) :: disc [(u, lw)] :: edge w u :: T))
    (hs : (x :: y :: CellList.slots
      (annulus (capCircle X) ((w, lw) :: B) :: disc [(u, lw)] :: edge w u :: T)).Nodup) :
    chainClass K d (annulus (capCircle X) ((x, lw) :: B) :: disc [(y, lw)] :: edge x y :: T) =
      chainClass K d (annulus (capCircle X) ((w, lw) :: B) :: disc [(u, lw)] :: edge w u :: T) := by
  set l : CellList α (X.union (circleBoundary L)) :=
    annulus (capCircle X) ((w, lw) :: B) :: disc [(u, lw)] :: edge w u :: T with hl'
  let σ : Equiv.Perm ℕ := Equiv.swap w x * Equiv.swap u y
  have he := hl.ends_perm.nodup_iff.2 hl.nodup_slots
  have hn := hl.nodup_slots
  rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at hs
  have hσ {a : ℕ} (ha : a ∈ l.slots) (h₁ : a ≠ w) (h₂ : a ≠ u) : σ a = a := by
    have h₃ : a ≠ x := fun h => hs.1.2 (h ▸ ha)
    have h₄ : a ≠ y := fun h => hs.2.1 (h ▸ ha)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h₂ h₄,
      Equiv.swap_apply_of_ne_of_ne h₁ h₃]
  have hw : w ∈ l.slots := by simp [hl', CellList.slots, word]
  simp only [hl', CellList.slots, List.flatMap_cons, word, List.map_append, List.map_cons,
    List.nil_append, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or,
    ends, List.nodup_append] at hn he
  have hyw : w ≠ y := fun h => hs.2.1 (h ▸ hw)
  have hσw : σ w = x := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hn.1.2.1 hyw, Equiv.swap_apply_left]
  have hσu : σ u = y := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hyw.symm (Ne.symm hs.1.1)]
  have hB : B.map (Prod.map σ id) = B := by
    refine (List.map_congr_left fun z hz => ?_).trans (List.map_id B)
    have hz' : z.1 ∈ B.map Prod.fst := List.mem_map_of_mem hz
    refine Prod.ext (hσ (CellList.mem_slots.2 ⟨_, List.mem_cons_self, List.mem_cons_of_mem _ hz'⟩)
      (fun h => hn.1.1 (h ▸ hz')) (hn.2.2.2 _ hz' u (.inl rfl))) rfl
  have hT : T.map (mapSlots σ) = T := by
    refine (List.map_congr_left fun z hz => ?_).trans (List.map_id T)
    have hz' : z ∈ l := by simp [hl', hz]
    refine mapSlots_eq_self z (fun a ha => ?_) fun a ha => ?_
    · have h : a ∈ (T.flatMap word).map Prod.fst := CellList.mem_slots.2 ⟨z, hz, ha⟩
      exact hσ (CellList.mem_slots.2 ⟨z, hz', ha⟩) (fun e => hn.1.2.2 (e ▸ h))
        fun e => hn.2.2.1.1 (e ▸ h)
    · have h : a ∈ T.flatMap ends := List.mem_flatMap.2 ⟨z, hz, ha⟩
      exact hσ (hl.end_mem_slots hz' ha) (fun e => he.1.2 (e ▸ h)) fun e => he.2.1 (e ▸ h)
  refine Eq.trans (congrArg _ ?_) (chainClass_map_mapSlots σ l)
  simp [hl', mapSlots, hσw, hσu, hB, hT]

end Rename

/-- **Uncapping a capped stable surface** gives the surface, up to its sign. -/
theorem exists_uncap_cap (hX : X.numClosed = 0) :
    ∃ G : SurfaceChains K d α (X.union (capInterval b)) →ₗ[K]
        SurfaceChains K d α (X.union (circleBoundary L)),
      ∀ l : CellList α (X.union (circleBoundary L)), l.IsNodal → l.IsStable →
        ∃ u : ℤˣ, G (cap K d α X b (chainClass K d l)) = u • chainClass K d l := by
  obtain ⟨G, hG⟩ := exists_linearMap (K := K) (isKoszul_uncap (K := K) (d := d) (α := α) (X := X)
    (b := b)) fun l σ => uncap_map σ l
  refine ⟨G, fun l hl hst => ?_⟩
  obtain ⟨w, rest, post, h, hu⟩ := exists_annulus_front (K := K) (d := d) hl
  obtain ⟨s, hs⟩ := h.chainClass_eq
  have hl' := h.right
  have hst' := h.isStable_iff.1 hst
  obtain ⟨v, x, y, p, q, hn⟩ := exists_fresh_five hl'.nodup_slots
  have hp : p ≠ y := fun h => by simp [h] at hn
  have hann := annulusIndex_eq_none hX hl'
  obtain ⟨u₁, h₁⟩ := exists_cap_sub_mem (K := K) (d := d) (b := b) hX hl' hst' hu hn
    (S := LinearMap.ker G) fun P B R hPR h hst => by
      rw [LinearMap.mem_ker, hG _ h hst, uncap_capTerm_eq_zero hPR h hp]
  have h₂ := (cap_annulus (K := K) (d := d) (b := b) hX hl' hn).1 [] rest [] (by simp)
  have h₃ : ∃ t : ℤˣ, G (chainClass K d (capTerm X b v x y p q w [] rest [] post)) =
      t • chainClass K d (annulus (capCircle X) (w :: rest) :: post) := by
    rcases hu with hu | ⟨u, lu, T, rfl⟩
    · rw [hG _ h₂ (isStable_capTerm (P := []) (R := []) hX (by simpa using hl')
        (by simpa using hst') hu (by simpa using hn))]
      exact exists_uncap_capTerm_nil hann h₂ hp
    · obtain ⟨h₃, t, ht⟩ := upToSign_capTerm_unit (K := K) (d := d) (fun h => by simp [h] at hn) h₂
      obtain rfl : w.2 = lu := hl'.unit_label_eq (a := w.1) (b := u) (by simp) (by simp)
        List.mem_cons_self (by simp [word])
      have hn' := hn.sublist
        ((((List.sublist_append_right [p, q] _).cons_cons _).cons_cons _).cons_cons _)
      obtain ⟨t', ht'⟩ := exists_uncap_loop (K := K) (d := d) (fun z hz => hann z (by simp [hz])) h₃
      refine ⟨t * t', ?_⟩
      rw [ht, map_smul, hG _ h₃ (isStable_loop hX hl' hst' hn'), ht',
        chainClass_rename_unit hl' hn'.of_cons, mul_smul]
      exact chains_unit_smul t _
  obtain ⟨t, ht⟩ := h₃
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h₁
  refine ⟨u₁ * t, ?_⟩
  rw [hs, map_smul, map_smul, h₁, map_zsmul_unit, ht, smul_smul]
  exact smul_comm _ _ _

/-- **Capping is injective.** -/
theorem cap_injective (hX : X.numClosed = 0) : Function.Injective (cap K d α X b) := by
  obtain ⟨G, hG⟩ := exists_uncap_cap (K := K) (d := d) (α := α) (b := b) hX
  let T := G.comp (cap K d α X b)
  have hT (x : SurfaceChains K d α (X.union (circleBoundary L))) : T (T x) = x := by
    refine sub_eq_zero.1 (LinearMap.mem_ker.1 (mem_of_forall_isStable
      (S := LinearMap.ker (T.comp T - LinearMap.id)) (fun l hl hst => ?_) x))
    obtain ⟨u, hu⟩ := hG l hl hst
    have hu' : T (chainClass K d l) = u • chainClass K d l := hu
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, hu',
      map_zsmul_unit, hu', smul_smul, Int.units_mul_self, one_smul, sub_self]
  intro x y h
  rw [← hT x, ← hT y]
  exact congrArg (fun z => T (G z)) h

end FurtherNotions.CircleCap
