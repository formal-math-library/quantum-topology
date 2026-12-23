/-
The terms of a capped surface.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.CapStrips

/-!
# Capping a surface

Gluing the annulus to the circle of a surface `annulus _ (w :: rest) :: post` gives a signed sum
over `rest = P ++ B ++ R`.  In a term the disc of the new interval has the block `B`, and a disc
next to it has the other slots of the circle.

## Main definitions

* `FurtherNotions.CircleCap.capTerm`: the terms.

## Main results

* `FurtherNotions.CircleCap.cap_annulus`: the capped surface is the term of `P = R = []` up to sign and
  the other terms.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList

variable {L : Type u} {K : Type w} [Field K] [CharZero K] {d : ℤ} {α β X : OpenClosedBoundary L}
  {b : L}

/-- A term of the capped surface: the annulus with the word `w :: P ++ B ++ R` becomes a disc with
the interval `v` and the block `B`, and a disc with the other slots, joined at two nodes. -/
def capTerm (X : OpenClosedBoundary L) (b : L) (v x y p q : ℕ) (w : ℕ × Option L)
    (P B R : List (ℕ × Option L)) (post : CellList α (X.union (circleBoundary L))) :
    CellList α (X.union (capInterval b)) :=
  disc ((v, some b) :: (x, lastBrane (w :: P)) :: (B ++ [(y, some b)])) ::
    disc (w :: (P ++ (p, some b) :: (q, lastBrane (w :: (P ++ B))) :: R)) ::
      edge x p :: edge y q :: openOut (capSlot X b) v :: post.map (besideInterval X b)

/-- Renaming the slots of a term. -/
theorem capTerm_rename (f : ℕ → ℕ) (v x y p q : ℕ) (w : ℕ × Option L)
    (P B R : List (ℕ × Option L)) (post : CellList α (X.union (circleBoundary L))) :
    (capTerm X b v x y p q w P B R post).map (mapSlots f) =
      capTerm X b (f v) (f x) (f y) (f p) (f q) (Prod.map f id w) (P.map (Prod.map f id))
        (B.map (Prod.map f id)) (R.map (Prod.map f id)) (post.map (mapSlots f)) := by
  have hb (z : CellItem L _ _ _ _) : mapSlots f (besideInterval (α := α) X b z) =
      besideInterval X b (mapSlots f z) := by
    cases z <;> first | rfl | exact apply_dite (mapSlots f) _ _ _
  have ht : (post.map (besideInterval X b)).map (mapSlots f) =
      (post.map (mapSlots f)).map (besideInterval X b) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun z _ => hb z
  have h₁ := lastBrane_map f (w :: P)
  have h₂ := lastBrane_map f (w :: (P ++ B))
  rw [List.map_cons] at h₁
  rw [List.map_cons, List.map_append] at h₂
  rw [capTerm, capTerm, ← ht, h₁, h₂]
  generalize post.map (besideInterval X b) = post'
  simp [mapSlots]

omit [CharZero K] in
/-- A signed sum of terms, all of which but one lie in a submodule. -/
theorem exists_signedSum_sub_mem {ι Y M : Type*} [AddCommGroup M] [Module K M] (f : Y → M)
    {S : Submodule K M} (F : ι → Y) {i₀ : ι} : ∀ {D : List ι} {ts : List (ℤ × Y)}, D.Nodup →
      i₀ ∈ D → ts.map Prod.snd = D.map F → (∀ i ∈ D, i ≠ i₀ → f (F i) ∈ S) →
        ∃ u : ℤˣ, signedSum K f ts - u • f (F i₀) ∈ S := by
  have rest : ∀ {D : List ι} {ts : List (ℤ × Y)}, ts.map Prod.snd = D.map F →
      (∀ i ∈ D, f (F i) ∈ S) → signedSum K f ts ∈ S := by
    intro D
    induction D with
    | nil =>
      intro ts h _
      obtain rfl := List.map_eq_nil_iff.1 h
      simp
    | cons i D ih =>
      intro ts h hS
      obtain ⟨t, ts, rfl, h₁, h₂⟩ := List.map_eq_cons_iff.1 h
      rw [signedSum_cons, h₁]
      exact add_mem (S.smul_mem _ (hS i (by simp))) (ih h₂ fun j hj => hS j (by simp [hj]))
  intro D
  induction D with
  | nil => simp
  | cons i D ih =>
    intro ts hD hi h hS
    obtain ⟨t, ts, rfl, h₁, h₂⟩ := List.map_eq_cons_iff.1 h
    rw [List.nodup_cons] at hD
    rw [signedSum_cons, h₁]
    by_cases hii : i = i₀
    · subst hii
      refine ⟨t.1.negOnePow, ?_⟩
      rw [Int.cast_smul_eq_zsmul, ← Units.smul_def, add_sub_cancel_left]
      exact rest h₂ fun j hj => hS j (by simp [hj]) fun e => hD.1 (e ▸ hj)
    · obtain ⟨u, hu⟩ := ih hD.2 ((List.mem_cons.1 hi).resolve_left (Ne.symm hii)) h₂
        fun j hj => hS j (by simp [hj])
      refine ⟨u, ?_⟩
      rw [add_sub_assoc]
      exact add_mem (S.smul_mem _ (hS i (by simp) hii)) hu

/-- A surface with one outgoing circle has one annulus. -/
theorem annulusIndex_eq_none (hX : X.numClosed = 0) {w : List (ℕ × Option L)}
    {post : CellList α (X.union (circleBoundary L))}
    (hl : CellList.IsNodal (annulus (capCircle X) w :: post)) :
    ∀ z ∈ post, z.annulusIndex = none := by
  intro z hz
  have h : (post.filterMap annulusIndex).length + 1 = X.numClosed + 1 :=
    hl.annulus_perm.length_eq.trans List.length_finRange
  rw [hX, Nat.add_right_cancel_iff, List.length_eq_zero_iff] at h
  cases hc : z.annulusIndex with
  | none => rfl
  | some c =>
    have : c ∈ post.filterMap annulusIndex := List.mem_filterMap.2 ⟨z, hz, hc⟩
    simp [h] at this

/-- Beside the interval the words are the same. -/
theorem flatMap_word_besideInterval (post : CellList α (X.union (circleBoundary L))) :
    (post.map (besideInterval X b)).flatMap word = post.flatMap word := by
  rw [List.flatMap_map]
  exact List.flatMap_congr fun z _ => by
    cases z <;> first | rfl | (rw [besideInterval]; split <;> rfl)

/-- The slots of a term. -/
theorem slots_capTerm (v x y p q : ℕ) (w : ℕ × Option L) (P B R : List (ℕ × Option L))
    (post : CellList α (X.union (circleBoundary L))) :
    (capTerm X b v x y p q w P B R post).slots.Perm (v :: x :: y :: p :: q ::
      CellList.slots (annulus (capCircle X) (w :: (P ++ B ++ R)) :: post)) := by
  have e : CellList.slots (capTerm X b v x y p q w P B R post) = v :: x :: (B.map Prod.fst ++
      y :: w.1 :: (P.map Prod.fst ++ p :: q :: (R.map Prod.fst ++ CellList.slots post))) := by
    rw [CellList.slots, CellList.slots, ← flatMap_word_besideInterval (b := b)]
    simp [capTerm, word]
  have e' : CellList.slots (annulus (capCircle X) (w :: (P ++ B ++ R)) :: post) = w.1 ::
      (P.map Prod.fst ++ (B.map Prod.fst ++ (R.map Prod.fst ++ CellList.slots post))) := by
    simp [CellList.slots, word]
  rw [e, e']
  refine .cons _ (.cons _ (List.perm_iff_count.2 fun a => ?_))
  simp only [List.count_append, List.count_cons]
  ring

omit [CharZero K] in
/-- Renaming the slots of a surface. -/
theorem isNodal_rename {l : CellList α β} (hl : l.IsNodal) {g : ℕ → ℕ}
    (hg : ∀ a ∈ l.slots, ∀ b ∈ l.slots, g a = g b → a = b) :
    chainClass K d (l.map (mapSlots g)) = chainClass K d l ∧
      CellList.IsNodal (l.map (mapSlots g)) := by
  refine ⟨chainClass_map_mapSlots_of_injOn hl hg, ?_⟩
  obtain ⟨τ, hτ⟩ := exists_perm_of_injOn l.slots hg
  have h : l.map (mapSlots τ) = l.map (mapSlots g) := List.map_congr_left fun x hx =>
    mapSlots_congr x (fun a ha => hτ a (mem_slots.2 ⟨x, hx, ha⟩))
      fun a ha => hτ a (hl.end_mem_slots hx ha)
  exact h ▸ hl.map_slots τ

/-- The slots of the first cell in a composite with the annulus. -/
def outer (n : ℕ) : ℕ := 4 * n + 2

/-- The slots of a renamed list. -/
theorem slots_map_mapSlots (f : ℕ → ℕ) (l : CellList α β) :
    CellList.slots (l.map (mapSlots f)) = l.slots.map f := by
  rw [CellList.slots, CellList.slots, List.flatMap_map, List.map_flatMap, List.map_flatMap,
    List.map_flatMap]
  refine List.flatMap_congr fun z _ => ?_
  cases z <;> simp [mapSlots, word]

omit [CharZero K] in
/-- The slots of a term may be chosen. -/
theorem chainClass_capTerm_outer {v x y p q : ℕ} {w : ℕ × Option L} {P B R : List (ℕ × Option L)}
    {post : CellList α (X.union (circleBoundary L))} (hs : (v :: x :: y :: p :: q ::
      CellList.slots (annulus (capCircle X) (w :: (P ++ B ++ R)) :: post)).Nodup)
    (h : (capTerm X b 3 7 11 19 23 (w.map outer id) (P.map (Prod.map outer id))
      (B.map (Prod.map outer id)) (R.map (Prod.map outer id))
        (post.map (mapSlots outer))).IsNodal) :
    chainClass K d (capTerm X b 3 7 11 19 23 (w.map outer id) (P.map (Prod.map outer id))
        (B.map (Prod.map outer id)) (R.map (Prod.map outer id)) (post.map (mapSlots outer))) =
      chainClass K d (capTerm X b v x y p q w P B R post) ∧
        (capTerm X b v x y p q w P B R post).IsNodal := by
  let g : ℕ → ℕ := fun n => if n = 3 then v else if n = 7 then x else if n = 11 then y else
    if n = 19 then p else if n = 23 then q else (n - 2) / 4
  have hg (n : ℕ) : g (outer n) = n := by
    simp only [g, outer]
    split_ifs <;> omega
  have hmap (l : List (ℕ × Option L)) : (l.map (Prod.map outer id)).map (Prod.map g id) = l := by
    rw [List.map_map]
    exact (List.map_congr_left fun z _ => (Prod.ext (hg z.1) rfl :
      (Prod.map g id ∘ Prod.map outer id) z = id z)).trans (List.map_id _)
  have hpost : (post.map (mapSlots outer)).map (mapSlots g) = post := by
    rw [List.map_map]
    refine (List.map_congr_left fun z _ => ?_).trans (List.map_id _)
    have : g ∘ outer = id := funext hg
    rw [Function.comp_apply, mapSlots_mapSlots, this]
    cases z <;> simp [mapSlots]
  have hren : (capTerm X b 3 7 11 19 23 (w.map outer id) (P.map (Prod.map outer id))
      (B.map (Prod.map outer id)) (R.map (Prod.map outer id)) (post.map (mapSlots outer))).map
        (mapSlots g) = capTerm X b v x y p q w P B R post := by
    have hw : Prod.map g id (w.map outer id) = w := Prod.ext (hg w.1) rfl
    rw [capTerm_rename, hmap, hmap, hmap, hpost, hw]
    rfl
  obtain ⟨e, h'⟩ := isNodal_rename (K := K) (d := d) h (g := g) fun a ha c hc hac => by
    refine List.inj_on_of_nodup_map ?_ ha hc hac
    have h₁ : CellList.slots ((capTerm X b 3 7 11 19 23 (w.map outer id) (P.map (Prod.map outer id))
        (B.map (Prod.map outer id)) (R.map (Prod.map outer id)) (post.map (mapSlots outer))).map
          (mapSlots g)) = _ := slots_map_mapSlots g _
    rw [hren] at h₁
    exact h₁ ▸ (slots_capTerm v x y p q w P B R post).nodup_iff.2 hs
  rw [hren] at e h'
  exact ⟨e.symm, h'⟩

/-- The terms of the composite with the annulus. -/
theorem map_snd_glueTerms_capUnion (hX : X.numClosed = 0) {w : ℕ × Option L}
    {rest : List (ℕ × Option L)} {post l : CellList α (X.union (circleBoundary L))}
    (hl' : l = (annulus (capCircle X) (w :: rest) :: post).map (mapSlots (2 * · + 1)))
    (hl : l.IsNodal) : (glueTerms d l (capUnion X b)).map Prod.snd =
      (distributions [true, true, true] rest).map fun D =>
        (capSide α X b (w.map (2 * ·) id) (D.map (List.map (Prod.map (2 * ·) id)))).filterMap
          lowerItem ++ l.filterMap (glueLeftItem (inSlot (capUnion X b))) := by
  have hR : (capUnion X b).IsNodal := (isNodal_idCell X).disjointUnion (isNodal_capCell b)
  have hW : pairWord l (capCircle X) = (w.map (2 * ·) id :: rest.map (Prod.map (2 * ·) id)).map
      (Prod.map quadRight id) := by
    have hq (a : ℕ) : quadRight (2 * a) = 2 * (2 * a + 1) := by simp only [quadRight]; omega
    have h : annulusWord l (capCircle X) = (w :: rest).map (Prod.map (2 * · + 1) id) := by
      simp [annulusWord, hl', mapSlots, annulusIndex, word]
    rw [pairWord, h, ← List.map_cons, List.map_map, List.map_map]
    exact List.map_congr_left fun z _ => Prod.ext (hq z.1).symm rfl
  have heven : ∀ z ∈ w.map (2 * ·) id :: rest.map (Prod.map (2 * ·) id), Even z.1 := by
    rw [← List.map_cons]
    intro z hz
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hz
    exact even_two_mul _
  have hg := map_snd_glueRight_capUnion (α := α) (d := d) (b := b) hX hW heven
  rw [distributions_map, List.map_map] at hg
  have ht := congrArg (List.map Prod.snd) (glueTerms_eq d hl hR)
  rw [List.map_map] at ht
  have ht' := congrArg (List.map fun g => g.filterMap lowerItem ++
    l.filterMap (glueLeftItem (inSlot (capUnion X b)))) hg
  rw [List.map_map, List.map_map] at ht'
  exact ht.trans ht'

/-- The items of a term of the composite. -/
theorem filterMap_capSide (hX : X.numClosed = 0) (w : ℕ × Option L) (P B R : List (ℕ × Option L)) :
    (capSide α X b (w.map (2 * ·) id) ([P, B, R].map (List.map (Prod.map (2 * ·) id)))).filterMap
        (lowerItem (α := α) (β := X.union (circleBoundary L)) (γ := X.union (capInterval b))) =
      idStrips α X b ++ capBlocks α X b (w.map outer id) (P.map (Prod.map outer id))
        (B.map (Prod.map outer id)) (R.map (Prod.map outer id)) := by
  have hq (z : ℕ × Option L) : (Prod.map (2 * ·) id z).map quadRight id = z.map outer id :=
    Prod.ext (by simp only [quadRight, outer, Prod.map_fst]; omega) rfl
  have hq' (A : List (ℕ × Option L)) :
      (A.map (Prod.map (2 * ·) id)).map (Prod.map quadRight id) = A.map (Prod.map outer id) := by
    rw [List.map_map]
    exact List.map_congr_left fun z _ => hq z
  have h := lower_capSide (α := α) (b := b) hX (w.map (2 * ·) id) (P.map (Prod.map (2 * ·) id))
    (B.map (Prod.map (2 * ·) id)) (R.map (Prod.map (2 * ·) id))
  rwa [hq, hq', hq', hq'] at h

omit [CharZero K] in
/-- **A term of the composite** without the strips of the identity. -/
theorem chainClass_capSide (hX : X.numClosed = 0) {w : ℕ × Option L} {P B R : List (ℕ × Option L)}
    {post l : CellList α (X.union (circleBoundary L))} (hpost : ∀ z ∈ post, z.annulusIndex = none)
    (hl' : l = (annulus (capCircle X) (w :: (P ++ B ++ R)) :: post).map (mapSlots (2 * · + 1)))
    (hl : l.IsNodal) {v x y p q : ℕ} (hs : (v :: x :: y :: p :: q ::
      CellList.slots (annulus (capCircle X) (w :: (P ++ B ++ R)) :: post)).Nodup)
    {m : CellList α (X.union (capInterval b))} (hm' : m = (capSide α X b (w.map (2 * ·) id)
      ([P, B, R].map (List.map (Prod.map (2 * ·) id)))).filterMap lowerItem ++
        l.filterMap (glueLeftItem (inSlot (capUnion X b)))) (hm : m.IsNodal) :
    chainClass K d m = chainClass K d (capTerm X b v x y p q w P B R post) ∧
      (capTerm X b v x y p q w P B R post).IsNodal := by
  rw [filterMap_capSide hX, List.append_assoc] at hm'
  obtain ⟨e₁, h₁⟩ := chainClass_absorb_identity (K := K) (d := d) _ hl (hm' ▸ hm)
  have h₂ : (l.filter fun x => x.annulusIndex.isNone).map
      (fun x => besideInterval X b (x.mapSlots (2 * ·))) =
        (post.map (mapSlots outer)).map (besideInterval X b) := by
    have h : l.filter (fun x => x.annulusIndex.isNone) = post.map (mapSlots (2 * · + 1)) := by
      rw [hl', List.map_cons, List.filter_cons_of_neg (by simp [mapSlots, annulusIndex])]
      refine List.filter_eq_self.2 fun z hz => ?_
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
      have := hpost z' hz'
      cases z' <;> simp_all [mapSlots, annulusIndex]
    have h' : (2 * · : ℕ → ℕ) ∘ (2 * · + 1) = outer := funext fun n => by
      simp only [outer, Function.comp_apply]; omega
    rw [h, List.map_map, List.map_map]
    refine List.map_congr_left fun z _ => ?_
    rw [Function.comp_apply, Function.comp_apply, mapSlots_mapSlots, h']
  rw [h₂] at e₁ h₁
  obtain ⟨e₂, h₃⟩ := chainClass_capTerm_outer (K := K) (d := d) hs h₁
  exact ⟨(congrArg (chainClass K d) hm').trans (e₁.trans e₂), h₃⟩

/-- **The capped surface**, up to the terms with further slots beside the disc of the interval. -/
theorem cap_annulus (hX : X.numClosed = 0) {w : ℕ × Option L} {rest : List (ℕ × Option L)}
    {post : CellList α (X.union (circleBoundary L))}
    (hl : CellList.IsNodal (annulus (capCircle X) (w :: rest) :: post)) {v x y p q : ℕ}
    (hs : (v :: x :: y :: p :: q ::
      CellList.slots (annulus (capCircle X) (w :: rest) :: post)).Nodup) :
    (∀ P B R, P ++ B ++ R = rest → (capTerm X b v x y p q w P B R post).IsNodal) ∧
      ∀ S : Submodule K (SurfaceChains K d α (X.union (capInterval b))),
        (∀ P B R, P ++ B ++ R = rest → P ++ R ≠ [] →
          chainClass K d (capTerm X b v x y p q w P B R post) ∈ S) →
        ∃ u : ℤˣ, cap K d α X b (chainClass K d (annulus (capCircle X) (w :: rest) :: post)) -
          u • chainClass K d (capTerm X b v x y p q w [] rest [] post) ∈ S := by
  have hpost := annulusIndex_eq_none hX hl
  obtain ⟨l, hl'⟩ : ∃ l, l = (annulus (capCircle X) (w :: rest) :: post).map
    (mapSlots (2 * · + 1)) := ⟨_, rfl⟩
  obtain ⟨e₀, h₀⟩ := isNodal_rename (K := K) (d := d) hl (g := (2 * · + 1)) fun a _ c _ h => by
    simpa using h
  rw [← hl'] at e₀ h₀
  have hR : (capUnion X b).IsNodal := (isNodal_idCell X).disjointUnion (isNodal_capCell b)
  have hcap : cap K d α X b (chainClass K d (annulus (capCircle X) (w :: rest) :: post)) =
      signedSum K (chainClass K d) (glueTerms d l (capUnion X b)) := by
    rw [← e₀, cap, LinearMap.flip_apply, surfaceId, unionChains_chainClass,
      glueChain_chainClass h₀ hR]
    rfl
  obtain ⟨F, hF⟩ : ∃ F : List (List (ℕ × Option L)) → CellList α (X.union (capInterval b)),
    F = fun D => (capSide α X b (w.map (2 * ·) id)
      (D.map (List.map (Prod.map (2 * ·) id)))).filterMap lowerItem ++
        l.filterMap (glueLeftItem (inSlot (capUnion X b))) := ⟨_, rfl⟩
  have hterms : (glueTerms d l (capUnion X b)).map Prod.snd =
      (distributions [true, true, true] rest).map F := by
    rw [hF]
    exact map_snd_glueTerms_capUnion hX hl' h₀
  have key (P B R) (h : P ++ B ++ R = rest) :
      chainClass K d (F [P, B, R]) = chainClass K d (capTerm X b v x y p q w P B R post) ∧
        (capTerm X b v x y p q w P B R post).IsNodal := by
    have hm : F [P, B, R] ∈ (glueTerms d l (capUnion X b)).map Prod.snd :=
      hterms ▸ List.mem_map_of_mem (mem_distributions.2 ⟨by simp [FitsRoom], by simpa using h⟩)
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hm
    subst h
    exact chainClass_capSide hX hpost hl' h₀ hs (congrFun hF _) (e ▸ isNodal_glueTerms h₀ hR d ht)
  refine ⟨fun P B R h => (key P B R h).2, fun S hS => ?_⟩
  obtain ⟨u, hu⟩ := exists_signedSum_sub_mem (K := K) (chainClass K d) (S := S) F
    (i₀ := [[], rest, []]) (nodup_distributions _ _)
    (mem_distributions.2 ⟨by simp [FitsRoom], by simp⟩) hterms fun D hD hne => by
      obtain ⟨hfit, hflat⟩ := mem_distributions.1 hD
      match D, hfit with
      | [P, B, R], _ =>
        have hPBR : P ++ B ++ R = rest := by simpa using hflat
        rw [(key P B R hPBR).1]
        refine hS P B R hPBR fun h => hne ?_
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h
        simpa using hPBR
  refine ⟨u, ?_⟩
  rw [hcap, ← (key [] rest [] (by simp)).1]
  exact hu

end FurtherNotions.CircleCap

end
