/-
Labels of the pieces from rings and corners.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetSlots

/-!
# Labels of the pieces from rings and corners

Rings on the edges and chains on the corners whose words round the roots are matched and whose
corners couple dual gaps give a label to every gap, the same on adjacent gaps, and junctions that
fit these labels.  So they carry labels of the pieces and junctions at the entries of the curves,
and only one such.

## Main results

* `LatticeConjectures.Modular.exists_entryJunctions_of_matched`: the labels and junctions.
* `LatticeConjectures.Modular.CarriesJunctions.eq_of_carries`: their uniqueness.
-/

namespace LatticeConjectures.Modular

open CombinatorialMapB FusionTheory

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {act : P → Bool} {dir : E → D}
  {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {lab : P → M}

/-- A label seen twice in a sheet is the label. -/
theorem sheetLabel_sheetLabel (top : Bool) (a : M) :
    sheetLabel T top (sheetLabel T top a) = a := by
  cases top <;> simp [sheetLabel, T.dual_dual]

/-- A label is determined by how a sheet sees it. -/
theorem sheetLabel_injective (top : Bool) : Function.Injective (sheetLabel T top) :=
  Function.Involutive.injective (sheetLabel_sheetLabel top)

/-- The place in an open vertex of a point of its hexagon. -/
theorem slotPoint_mem_vertexWord (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir) {r : D}
    (hr : Γ.IsRoot dir r) {y : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r) :
    (bif decide (dir (Γ.edge r) = r) then joinPoint else id) y ∈
      vertexWord L act dir r (decide (dir (Γ.edge r) = r)) y.2.2.1 := by
  rw [vertexWord_eq (L := L) (act := act) hdir hr (by simp) y.2.2.1, selectPoints_eq_self hact]
  exact List.mem_map_of_mem (mem_hexagonWord.2 ⟨hy, rfl⟩)

variable [Fintype V] [Fintype E] [Fintype P]

/-- **The labels and junctions carried are determined** by the rings and corners. -/
theorem CarriesJunctions.eq_of_carries (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir)
    (hL : L.IsCellulation) {X : NetStates L act dir T lab} {m m' : Quot L.AreAdjacent → M}
    {J J' : Γ.SidePoint L.mid L.corner → Junction T}
    (hX : CarriesJunctions L act dir lab X m J) (hX' : CarriesJunctions L act dir lab X m' J')
    (hfit : FitsPieces L lab m J) (hfit' : FitsPieces L lab m' J') (hmid : MidsFlip L J)
    (hmid' : MidsFlip L J') : m = m' ∧ J = J' := by
  have hJ : J = J' := by
    funext y
    obtain ⟨r, ⟨hrv, hr⟩, -⟩ := hdir.existsUnique_isRoot L.trivalent (Γ.vert y.1)
    have hmem := slotPoint_mem_vertexWord hact hdir hr hrv.symm
    have h := hX.hasJunctions_wordChain hdir hmid ⟨r, hr⟩
    have h' := hX'.hasJunctions_wordChain hdir hmid' ⟨r, hr⟩
    have e : slotJunction L J (decide (dir (Γ.edge r) = r))
          ((bif decide (dir (Γ.edge r) = r) then joinPoint else id) y) =
        slotJunction L J' (decide (dir (Γ.edge r) = r))
          ((bif decide (dir (Γ.edge r) = r) then joinPoint else id) y) := by
      generalize y.2.2.1 = t at hmem
      cases t
      · exact Option.some.inj ((h.1 _ hmem).symm.trans (h'.1 _ hmem))
      · exact Option.some.inj ((h.2 _ hmem).symm.trans (h'.2 _ hmem))
    rw [slotJunction_slotPoint hmid, slotJunction_slotPoint hmid'] at e
    cases hb : decide (dir (Γ.edge r) = r)
    · simpa [hb] using e
    · simp only [hb, cond_true] at e
      simpa [Junction.flip_flip] using congrArg Junction.flip e
  refine ⟨?_, hJ⟩
  have hrim : ∀ d, m (rimPiece L d) = m' (rimPiece L d) := by
    intro d
    by_cases hd : dir (Γ.edge d) = d
    · have h := (hX.1 (Γ.edge d)).1.symm.trans (hX'.1 (Γ.edge d)).1
      rwa [hd] at h
    · have h := (hX.1 (Γ.edge d)).2.1.symm.trans (hX'.1 (Γ.edge d)).2.1
      rwa [hdir.dir_edge_eq_flip hd, Γ.flip_flip] at h
  funext c
  induction c using Quot.ind with
  | _ g =>
    change m (gapPiece L g) = m' (gapPiece L g)
    rcases eq_gapBefore_or_last L g with ⟨x, rfl⟩ | h
    · have e := (hfit x).2.2.symm.trans ((congrArg (fun f => (f x).2.2.1) hJ).trans (hfit' x).2.2)
      exact sheetLabel_injective (T := T) x.2.2.1 e
    · obtain ⟨d, _ | _, t, i⟩ := g <;> rw [h]
      · rw [gapPiece_mid_last L hL]; exact hrim d
      · rw [gapPiece_corner_last L hL]; exact hrim _

omit [Fintype V] [Fintype E] [Fintype P] in
/-- The words round the roots give a junction at every point. -/
theorem exists_wordJunctions (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir)
    (X : NetStates L act dir T lab) :
    ∃ J : Γ.SidePoint L.mid L.corner → Junction T, ∀ r : {r // Γ.IsRoot dir r},
      let S := fun z =>
        bif decide (dir (Γ.edge r.1) = r.1) then Junction.flip (J (joinPoint z)) else J z
      HasJunctions (bottomWordChain L act dir lab r.1 _ X.1 (X.2 r)) S ∧
        HasJunctions (topWordChain L act dir lab r.1 _ X.1 (X.2 r)) S := by
  let word : {r // Γ.IsRoot dir r} → Bool → Γ.SidePoint L.mid L.corner → Option (Junction T) :=
    fun r t => bif t then junctionAt (topWordChain L act dir lab r.1 _ X.1 (X.2 r))
      else junctionAt (bottomWordChain L act dir lab r.1 _ X.1 (X.2 r))
  have hex : ∀ (r : {r // Γ.IsRoot dir r}) (t : Bool) z,
      z ∈ vertexWord L act dir r.1 (decide (dir (Γ.edge r.1) = r.1)) t →
        ∃ J, word r t z = some J := by
    intro r t z hz
    cases t <;> exact exists_junctionAt _ hz
  have hinv : ∀ (out : Bool) (y : Γ.SidePoint L.mid L.corner),
      (bif out then joinPoint else id) ((bif out then joinPoint else id) y) = y := by
    intro out y
    cases out
    · rfl
    · exact joinPoint_joinPoint y
  have hP : ∀ y : Γ.SidePoint L.mid L.corner, ∃ Jy, ∀ r : {r // Γ.IsRoot dir r},
      Γ.vert r.1 = Γ.vert y.1 →
        word r y.2.2.1 ((bif decide (dir (Γ.edge r.1) = r.1) then joinPoint else id) y) =
          some (bif decide (dir (Γ.edge r.1) = r.1) then Junction.flip Jy else Jy) := by
    intro y
    obtain ⟨r, ⟨hrv, hr⟩, -⟩ := hdir.existsUnique_isRoot L.trivalent (Γ.vert y.1)
    obtain ⟨Jz, hJz⟩ := hex ⟨r, hr⟩ _ _ (slotPoint_mem_vertexWord hact hdir hr hrv.symm)
    refine ⟨bif decide (dir (Γ.edge r) = r) then Jz.flip else Jz, fun r' hr' => ?_⟩
    obtain rfl : r' = ⟨r, hr⟩ :=
      Subtype.ext (hdir.isRoot_unique L.trivalent (hr'.trans hrv.symm) r'.2 hr)
    rw [hJz]
    cases decide (dir (Γ.edge r) = r)
    · rfl
    · simp [Junction.flip_flip]
  choose J hJ using hP
  let S₀ : {r // Γ.IsRoot dir r} → Γ.SidePoint L.mid L.corner → Junction T := fun r z =>
    bif decide (dir (Γ.edge r.1) = r.1) then Junction.flip (J (joinPoint z)) else J z
  have hS₀ : ∀ r t z, z ∈ vertexWord L act dir r.1 (decide (dir (Γ.edge r.1) = r.1)) t →
      word r t z = some (S₀ r z) := by
    intro r t z hz
    rw [vertexWord_eq (L := L) (act := act) hdir r.2 (by simp) t, selectPoints_eq_self hact] at hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨hv, rfl⟩ := mem_hexagonWord.1 hy
    rw [hJ y r hv.symm]
    dsimp only [S₀]
    cases decide (dir (Γ.edge r.1) = r.1)
    · rfl
    · simp only [cond_true, joinPoint_joinPoint]
  exact ⟨J, fun r => ⟨hS₀ r false, hS₀ r true⟩⟩

omit [Fintype V] [Fintype E] [Fintype P] in
/-- The junctions round the roots are those of the rings, seen from the end of the edge. -/
theorem junctionAt_ring (hdir : Γ.IsBranching dir)
    {X : NetStates L act dir T lab} {J : Γ.SidePoint L.mid L.corner → Junction T}
    (hJ : ∀ r : {r // Γ.IsRoot dir r},
      let S := fun z =>
        bif decide (dir (Γ.edge r.1) = r.1) then Junction.flip (J (joinPoint z)) else J z
      HasJunctions (bottomWordChain L act dir lab r.1 _ X.1 (X.2 r)) S ∧
        HasJunctions (topWordChain L act dir lab r.1 _ X.1 (X.2 r)) S)
    (d : D) (t : Bool) {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ bundleWord L act dir (Γ.edge d) t) :
    (bif t then junctionAt (X.1 (Γ.edge d)).2.2.2 else junctionAt (X.1 (Γ.edge d)).2.2.1) x =
      some (if dir (Γ.edge d) = d then J x else Junction.flip (J (joinPoint x))) := by
  let S₀ : {r // Γ.IsRoot dir r} → Γ.SidePoint L.mid L.corner → Junction T := fun r z =>
    bif decide (dir (Γ.edge r.1) = r.1) then Junction.flip (J (joinPoint z)) else J z
  have hj : Function.Injective (joinPoint (Γ := Γ) (mid := L.mid) (corner := L.corner)) :=
    Function.Involutive.injective joinPoint_joinPoint
  have hb := fun r : {r // Γ.IsRoot dir r} =>
    (hasJunctions_sheetChain _ hj (nodup_vertexWord (L := L) (act := act) hdir r.2 false)
      _ _ _ _ _ _ (S₀ r)).1 (hJ r).1
  have ht := fun r : {r // Γ.IsRoot dir r} =>
    (hasJunctions_sheetChain _ hj (nodup_vertexWord (L := L) (act := act) hdir r.2 true)
      _ _ _ _ _ _ (S₀ r)).1 (hJ r).2
  let ring : E → Bool → Γ.SidePoint L.mid L.corner → Option (Junction T) := fun e t =>
    bif t then junctionAt (X.1 e).2.2.2 else junctionAt (X.1 e).2.2.1
  change ring (Γ.edge d) t x = _
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := hdir.existsUnique_isRoot L.trivalent (Γ.vert d)
  obtain ⟨bR, -, bA, -, bB, -⟩ := hb ⟨r, hr⟩
  obtain ⟨tR, -, tA, -, tB, -⟩ := ht ⟨r, hr⟩
  have hroot : ∀ x ∈ bundleWord L act dir (Γ.edge r) t, ring (Γ.edge r) t x =
      some (if dir (Γ.edge r) = r then J x else Junction.flip (J (joinPoint x))) := by
    intro x hx
    have h : (ring (Γ.edge r) t x).map Junction.flip = some (S₀ ⟨r, hr⟩ (joinPoint x)) := by
      cases t
      · exact bR x hx
      · exact tR x hx
    obtain ⟨K, hK, hK'⟩ := Option.map_eq_some_iff.1 h
    rw [hK, ← K.flip_flip, hK']
    dsimp only [S₀]
    by_cases ho : dir (Γ.edge r) = r
    · simp [ho, joinPoint_joinPoint, Junction.flip_flip]
    · simp [ho]
  have hA : ∀ x ∈ bundleWord L act dir (Γ.edge (Γ.firstLeg dir r)) t,
      ring (Γ.edge (Γ.firstLeg dir r)) t x = some (S₀ ⟨r, hr⟩ x) := by
    intro x hx
    cases t
    · exact bA x hx
    · exact tA x hx
  have hB : ∀ x ∈ bundleWord L act dir (Γ.edge (Γ.secondLeg dir r)) t,
      ring (Γ.edge (Γ.secondLeg dir r)) t x = some (S₀ ⟨r, hr⟩ x) := by
    intro x hx
    cases t
    · exact bB x hx
    · exact tB x hx
  simp only [S₀] at hA hB
  rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq hrv.symm with rfl | rfl | rfl
  · exact hroot x hx
  · by_cases ho : dir (Γ.edge r) = r
    · simp only [CombinatorialMapB.firstLeg, if_pos ho] at hA
      simp [hA x hx, ho, hr.1.1 ho]
    · have h1 : dir (Γ.edge (Γ.rot r)) = Γ.rot r := not_not.1 fun h => ho (hr.1.2 h)
      simp only [CombinatorialMapB.secondLeg, if_neg ho] at hB
      simp [hB x hx, ho, h1]
  · by_cases ho : dir (Γ.edge r) = r
    · simp only [CombinatorialMapB.secondLeg, if_pos ho] at hB
      simp [hB x hx, ho, hr.2.1 ho]
    · have h2 : dir (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) :=
        not_not.1 fun h => ho (hr.2.2 h)
      simp only [CombinatorialMapB.firstLeg, if_neg ho] at hA
      simp [hA x hx, ho, h2]

omit [Fintype V] [Fintype E] [Fintype P] in
/-- Junctions that are those of the rings at both ends of every edge flip across middles. -/
theorem midsFlip_of_junctionAt_ring (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir)
    {X : NetStates L act dir T lab} {J : Γ.SidePoint L.mid L.corner → Junction T}
    (hends : ∀ d t x, x ∈ bundleWord L act dir (Γ.edge d) t →
      (bif t then junctionAt (X.1 (Γ.edge d)).2.2.2 else junctionAt (X.1 (Γ.edge d)).2.2.1) x =
        some (if dir (Γ.edge d) = d then J x else Junction.flip (J (joinPoint x)))) :
    MidsFlip L J := by
  have key : ∀ x : Γ.SidePoint L.mid L.corner, x.2.1 = false → dir (Γ.edge x.1) = x.1 →
      J (joinPoint x) = Junction.flip (J x) := by
    intro x hx hd
    have hmem : x ∈ bundleWord L act dir (Γ.edge x.1) x.2.2.1 := by
      rw [bundleWord, selectPoints_eq_self hact, edgeWord, mem_sideWord]
      exact ⟨hd.symm, hx, rfl⟩
    have hne : dir (Γ.edge (Γ.flip x.1)) ≠ Γ.flip x.1 := by
      rw [Γ.edge_flip_apply, hd]
      exact (Γ.flip_ne x.1).symm
    have h := hends (Γ.flip x.1) x.2.2.1
    rw [Γ.edge_flip_apply] at h
    have h' := hends x.1 x.2.2.1 x hmem
    rw [if_pos hd] at h'
    have e := Option.some.inj (h'.symm.trans (h x hmem))
    rw [if_neg (Γ.edge_flip_apply x.1 ▸ hne)] at e
    rw [e, Junction.flip_flip]
  intro x hx
  by_cases hd : dir (Γ.edge x.1) = x.1
  · exact key x hx hd
  · obtain ⟨d, _ | _, t, i⟩ := x
    · have h := key (joinPoint ⟨d, false, t, i⟩) rfl (by
        change dir (Γ.edge (Γ.flip d)) = Γ.flip d
        rw [Γ.edge_flip_apply]
        exact hdir.dir_edge_eq_flip hd)
      rw [joinPoint_joinPoint] at h
      rw [h, Junction.flip_flip]
    · exact absurd hx (by simp)

omit [Fintype V] [Fintype E] [Fintype P] in
/-- Rings and corners have a junction at every point, and the same seen from the other end of a
middle. -/
theorem exists_junctions (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir)
    (X : NetStates L act dir T lab) :
    ∃ J : Γ.SidePoint L.mid L.corner → Junction T, MidsFlip L J ∧
      (∀ x, (J x).1 = pointLabel L lab x) ∧
      (∀ e, HasJunctions (X.1 e).2.2.1 J ∧ HasJunctions (X.1 e).2.2.2 J) ∧
      ∀ r : {r // Γ.IsRoot dir r},
        let out := decide (dir (Γ.edge r.1) = r.1)
        let S := slotJunction L J out
        (HasJunctions (X.2 r).1.1 S ∧ HasJunctions (X.2 r).1.2 S ∧
          HasJunctions (X.2 r).2.1.1 S ∧ HasJunctions (X.2 r).2.1.2 S ∧
            HasJunctions (X.2 r).2.2.1 S ∧ HasJunctions (X.2 r).2.2.2 S) ∧
        HasJunctions (bottomWordChain L act dir lab r.1 out X.1 (X.2 r)) S ∧
        HasJunctions (topWordChain L act dir lab r.1 out X.1 (X.2 r)) S := by
  obtain ⟨J, hJ⟩ := exists_wordJunctions hact hdir X
  let S₀ : {r // Γ.IsRoot dir r} → Γ.SidePoint L.mid L.corner → Junction T := fun r z =>
    bif decide (dir (Γ.edge r.1) = r.1) then Junction.flip (J (joinPoint z)) else J z
  have hj : Function.Injective (joinPoint (Γ := Γ) (mid := L.mid) (corner := L.corner)) :=
    Function.Involutive.injective joinPoint_joinPoint
  have hb := fun r : {r // Γ.IsRoot dir r} =>
    (hasJunctions_sheetChain _ hj (nodup_vertexWord (L := L) (act := act) hdir r.2 false)
      _ _ _ _ _ _ (S₀ r)).1 (hJ r).1
  have ht := fun r : {r // Γ.IsRoot dir r} =>
    (hasJunctions_sheetChain _ hj (nodup_vertexWord (L := L) (act := act) hdir r.2 true)
      _ _ _ _ _ _ (S₀ r)).1 (hJ r).2
  have hends := fun d t x hx => junctionAt_ring hdir hJ d t (x := x) hx
  have hmid : MidsFlip L J := midsFlip_of_junctionAt_ring hact hdir hends
  have htail : ∀ e t, ∀ x ∈ bundleWord L act dir e t,
      (bif t then junctionAt (X.1 e).2.2.2 else junctionAt (X.1 e).2.2.1) x = some (J x) := by
    intro e t x hx
    have h := hends (dir e) t
    rw [hdir.1 e] at h
    simpa using h x hx
  refine ⟨J, hmid, fun y => ?_, fun e => ⟨htail e false, htail e true⟩, fun r => ?_⟩
  · obtain ⟨r, ⟨hrv, hr⟩, -⟩ := hdir.existsUnique_isRoot L.trivalent (Γ.vert y.1)
    have h1 : (bif decide (dir (Γ.edge r) = r) then Junction.flip (J y) else J y).1 =
        pointLabel L lab ((bif decide (dir (Γ.edge r) = r) then joinPoint else id) y) := by
      have h := slotPoint_mem_vertexWord hact hdir hr hrv.symm
      generalize y.2.2.1 = t at h
      have h' : (S₀ ⟨r, hr⟩ ((bif decide (dir (Γ.edge r) = r) then joinPoint else id) y)).1 =
          pointLabel L lab ((bif decide (dir (Γ.edge r) = r) then joinPoint else id) y) := by
        cases t
        · exact fst_of_junctionAt ((hJ ⟨r, hr⟩).1 _ h)
        · exact fst_of_junctionAt ((hJ ⟨r, hr⟩).2 _ h)
      revert h'
      dsimp only [S₀]
      cases decide (dir (Γ.edge r) = r)
      · exact id
      · simp only [cond_true, joinPoint_joinPoint, imp_self]
    revert h1
    cases decide (dir (Γ.edge r) = r)
    · exact id
    · intro h1
      change opposite (J y).1 = pointLabel L lab (joinPoint y) at h1
      rw [pointLabel_joinPoint] at h1
      simpa [opposite, Prod.ext_iff] using h1
  · intro out S
    have hcorner : ∀ (i : Fin 3) (t : Bool), ∀ x ∈ cornerSheet L act r.1 out i t, S₀ r x = S x := by
      intro i t x hx
      have hc : x.2.1 = true := by
        unfold cornerSheet cornerWord at hx
        rw [selectPoints_eq_self hact] at hx
        cases t
        · exact (mem_sideWord.1 hx).2.1
        · rw [cond_true, map_joinPoint_sideWord] at hx
          exact (mem_sideWord.1 hx).2.1
      simp only [S₀, S, slotJunction, hc, Bool.true_and]
      rfl
    have hS : ∀ {i : Fin 3} {t : Bool} {g h : M}
        {c : Chain T (pointLabel L lab) (cornerSheet L act r.1 out i t) g h},
        HasJunctions c (S₀ r) → HasJunctions c S := fun hc x hx => by
      rw [hc x hx, hcorner _ _ x hx]
    obtain ⟨-, b0, -, b1, -, b2⟩ := hb r
    obtain ⟨-, t0, -, t1, -, t2⟩ := ht r
    have hword : ∀ t, ∀ z ∈ vertexWord L act dir r.1 out t, S₀ r z = S z := by
      intro t z hz
      rw [vertexWord_eq (L := L) (act := act) hdir r.2 (by simp [out]) t,
        selectPoints_eq_self hact] at hz
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
      dsimp only [S]
      rw [slotJunction_slotPoint hmid]
      simp only [S₀, out]
      cases decide (dir (Γ.edge r.1) = r.1)
      · rfl
      · simp only [cond_true, joinPoint_joinPoint]
    exact ⟨⟨hS b0, hS t0, hS b1, hS t1, hS b2, hS t2⟩, fun z hz => ((hJ r).1 z hz).trans
      (congrArg some (hword false z hz)),
      fun z hz => ((hJ r).2 z hz).trans (congrArg some (hword true z hz))⟩

omit [Fintype V] [Fintype E] [Fintype P] in
/-- A side whose junctions follow one another between two labels numbers its gaps. -/
theorem exists_sideGaps {J : Γ.SidePoint L.mid L.corner → Junction T} {d : D} {c t : Bool}
    {a b : M} (hp : IsGapPath (fun x => (J x).2.1) (fun x => (J x).2.2.1)
      (sideWord L d c t false) (sheetLabel T t a) (sheetLabel T t b)) :
    ∃ G : Fin (Γ.sidePoints L.mid L.corner d c t + 1) → M, G 0 = b ∧ G (Fin.last _) = a ∧
      ∀ i, (J ⟨d, c, t, i⟩).2.1 = sheetLabel T t (G i.succ) ∧
        (J ⟨d, c, t, i⟩).2.2.1 = sheetLabel T t (G i.castSucc) := by
  have hr := hp.reverse
  rw [reverse_sideWord] at hr
  obtain ⟨G, h0, hlast, hl, hr⟩ := hr.exists_gaps
  refine ⟨fun i => sheetLabel T t (G i), ?_, ?_, fun i => ?_⟩
  · simp [h0, sheetLabel_sheetLabel]
  · simp [hlast, sheetLabel_sheetLabel]
  · simp only [sheetLabel_sheetLabel]
    exact ⟨hr i, hl i⟩

omit [Fintype V] [Fintype E] [Fintype P] in
/-- Where the words round the roots are matched, partners have flipped junctions. -/
theorem junction_chord_eq_flip (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir)
    {X : NetStates L act dir T lab} {J : Γ.SidePoint L.mid L.corner → Junction T}
    (hmid : MidsFlip L J)
    (hroot : ∀ r : {r // Γ.IsRoot dir r},
      let out := decide (dir (Γ.edge r.1) = r.1)
      HasJunctions (bottomWordChain L act dir lab r.1 out X.1 (X.2 r)) (slotJunction L J out) ∧
        HasJunctions (topWordChain L act dir lab r.1 out X.1 (X.2 r)) (slotJunction L J out))
    (hmatch : ∀ r : {r // Γ.IsRoot dir r},
      let out := decide (dir (Γ.edge r.1) = r.1)
      Matched (vertexChord L out) (bottomWordChain L act dir lab r.1 out X.1 (X.2 r)) ∧
        Matched (vertexChord L out) (topWordChain L act dir lab r.1 out X.1 (X.2 r)))
    (y : Γ.SidePoint L.mid L.corner) : J (L.chord y) = Junction.flip (J y) := by
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := hdir.existsUnique_isRoot L.trivalent (Γ.vert y.1)
  have hmem := slotPoint_mem_vertexWord hact hdir hr hrv.symm
  have hmem' := slotPoint_mem_vertexWord hact hdir hr (y := L.chord y)
    ((L.chord_vert y).trans hrv.symm)
  rw [L.chord_sheet] at hmem'
  obtain ⟨hwb, hwt⟩ := hroot ⟨r, hr⟩
  set out := decide (dir (Γ.edge r) = r) with hout
  have hvc : vertexChord L out ((bif out then joinPoint else id) y) =
      (bif out then joinPoint else id) (L.chord y) := by
    cases out
    · rfl
    · exact congrArg (fun z => joinPoint (L.chord z)) (joinPoint_joinPoint y)
  have e : slotJunction L J out ((bif out then joinPoint else id) (L.chord y)) =
      Junction.flip (slotJunction L J out ((bif out then joinPoint else id) y)) := by
    generalize y.2.2.1 = t at hmem hmem'
    cases t
    · have h := (hmatch ⟨r, hr⟩).1 _ hmem
      rw [hvc, hwb _ hmem, hwb _ hmem'] at h
      exact Option.some.inj h
    · have h := (hmatch ⟨r, hr⟩).2 _ hmem
      rw [hvc, hwt _ hmem, hwt _ hmem'] at h
      exact Option.some.inj h
  rw [slotJunction_slotPoint hmid, slotJunction_slotPoint hmid] at e
  cases hb : out
  · simpa [hb] using e
  · simp only [hb, cond_true] at e
    simpa [Junction.flip_flip] using congrArg Junction.flip e

omit [Fintype V] [Fintype E] [Fintype P] in
/-- Where the corners couple, the junctions of a corner point and of its partner in the other
sheet lead between dual gaps. -/
theorem junction_dual_of_couplingProduct_ne_zero (hact : ∀ p, act p = true)
    (hdir : Γ.IsBranching dir) {u : Junction T → Junction T → ℂ}
    (hzero : ∀ Jb Jt : Junction T, ¬(Jb.2.1 = T.dual Jt.2.1 ∧ Jb.2.2.1 = T.dual Jt.2.2.1) →
      u Jb Jt = 0)
    {X : NetStates L act dir T lab} {J : Γ.SidePoint L.mid L.corner → Junction T}
    (hmid : MidsFlip L J)
    (hcorner : ∀ r : {r // Γ.IsRoot dir r},
      let S := slotJunction L J (decide (dir (Γ.edge r.1) = r.1))
      HasJunctions (X.2 r).1.1 S ∧ HasJunctions (X.2 r).1.2 S ∧
        HasJunctions (X.2 r).2.1.1 S ∧ HasJunctions (X.2 r).2.1.2 S ∧
          HasJunctions (X.2 r).2.2.1 S ∧ HasJunctions (X.2 r).2.2.2 S)
    (hcoup : ∀ r : {r // Γ.IsRoot dir r},
      let out := decide (dir (Γ.edge r.1) = r.1)
      couplingProduct joinPoint u (cornerSheet L act r.1 out 0 false) (X.2 r).1.1 (X.2 r).1.2 ≠ 0 ∧
        couplingProduct joinPoint u (cornerSheet L act r.1 out 1 false) (X.2 r).2.1.1
          (X.2 r).2.1.2 ≠ 0 ∧
          couplingProduct joinPoint u (cornerSheet L act r.1 out 2 false) (X.2 r).2.2.1
            (X.2 r).2.2.2 ≠ 0)
    {y : Γ.SidePoint L.mid L.corner} (hyc : y.2.1 = true) (hyt : y.2.2.1 = false) :
    (J y).2.1 = T.dual (J (joinPoint y)).2.1 ∧ (J y).2.2.1 = T.dual (J (joinPoint y)).2.2.1 := by
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := hdir.existsUnique_isRoot L.trivalent (Γ.vert y.1)
  set out := decide (dir (Γ.edge r) = r) with hout
  obtain ⟨b0, t0, b1, t1, b2, t2⟩ := hcorner ⟨r, hr⟩
  obtain ⟨c0, c1, c2⟩ := hcoup ⟨r, hr⟩
  have key : ∀ (o : Bool) (i : Fin 3) {g h g' h' : M}
      (cb : Chain T (pointLabel L lab) (cornerSheet L act r o i false) g h)
      (ct : Chain T (pointLabel L lab) (cornerSheet L act r o i true) g' h'),
      HasJunctions cb (slotJunction L J o) → HasJunctions ct (slotJunction L J o) →
      couplingProduct joinPoint u (cornerSheet L act r o i false) cb ct ≠ 0 →
      y.1 = wordCorner Γ r o i →
      (J y).2.1 = T.dual (J (joinPoint y)).2.1 ∧
        (J y).2.2.1 = T.dual (J (joinPoint y)).2.2.1 := by
    intro o i g h g' h' cb ct hb ht hne hy
    obtain ⟨d, c, t, k⟩ := y
    obtain rfl : c = true := hyc
    obtain rfl : t = false := hyt
    have hx : (bif o then joinPoint else id) (⟨d, true, false, k⟩ : Γ.SidePoint L.mid L.corner) ∈
        cornerSheet L act r o i false := by
      rw [cornerSheet, cond_false, cornerWord, selectPoints_eq_self hact]
      refine mem_sideWord.2 ?_
      cases o <;> exact ⟨hy, rfl, rfl⟩
    have hx' := List.mem_map_of_mem (f := joinPoint) hx
    by_contra hcon
    refine hne (List.prod_eq_zero (List.mem_map.2 ⟨_, hx, ?_⟩))
    rw [hb _ hx, ht _ hx']
    refine hzero _ _ ?_
    rw [slotJunction_slotPoint hmid]
    cases o
    · exact hcon
    · intro hd
      apply hcon
      obtain ⟨h1, h2⟩ := hd
      exact ⟨h2, h1⟩
  rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq hrv.symm with e | e | e
  all_goals cases hb : out
  · exact key _ 2 _ _ b2 t2 c2 (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 0 _ _ b0 t0 c0 (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 1 _ _ b1 t1 c1 (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 1 _ _ b1 t1 c1 (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 0 _ _ b0 t0 c0 (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 2 _ _ b2 t2 c2 (by dsimp only; rw [← hout, hb, e]; rfl)

omit [Fintype V] [Fintype E] [Fintype P] in
/-- The junctions on a middle follow one another between the labels at its ends. -/
theorem isGapPath_middle (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir)
    {X : NetStates L act dir T lab} {J : Γ.SidePoint L.mid L.corner → Junction T}
    (hmid : MidsFlip L J)
    (hring : ∀ e, HasJunctions (X.1 e).2.2.1 J ∧ HasJunctions (X.1 e).2.2.2 J) {ρ : D → M}
    (hg : ∀ e, (X.1 e).1 = ρ (dir e)) (hh : ∀ e, (X.1 e).2.1 = ρ (Γ.flip (dir e)))
    (d : D) (t : Bool) :
    IsGapPath (fun x => (J x).2.1) (fun x => (J x).2.2.1) (sideWord L d false t false)
      (sheetLabel T t (ρ d)) (sheetLabel T t (ρ (Γ.flip d))) := by
  have hchain : ∀ e, IsGapPath (fun x => (J x).2.1) (fun x => (J x).2.2.1)
      (edgeWord L dir e t) (sheetLabel T t (ρ (dir e)))
      (sheetLabel T t (ρ (Γ.flip (dir e)))) := by
    intro e
    rw [← hg e, ← hh e, ← selectPoints_eq_self hact (edgeWord L dir e t)]
    cases t
    · exact (hring e).1.isGapPath (nodup_bundleWord e false)
    · exact (hring e).2.isGapPath (nodup_bundleWord e true)
  by_cases hd : dir (Γ.edge d) = d
  · have h := hchain (Γ.edge d)
    rwa [edgeWord, hd] at h
  · have hf := hdir.dir_edge_eq_flip hd
    have h := ((hchain (Γ.edge d)).congr_fun
      (lf' := (fun x => (J x).2.2.1) ∘ joinPoint) (rt' := (fun x => (J x).2.1) ∘ joinPoint)
      (fun x hx => ?_) fun x hx => ?_).map_points.reverse
    · rw [map_joinPoint_edgeWord, reverse_sideWord, hf, Γ.flip_flip] at h
      exact h
    · simp only [Function.comp_apply]
      rw [hmid x (mem_sideWord.1 hx).2.1]
      rfl
    · simp only [Function.comp_apply]
      rw [hmid x (mem_sideWord.1 hx).2.1]
      rfl

omit [Fintype V] [Fintype E] [Fintype P] in
/-- The junctions on a corner follow one another between the labels at its ends. -/
theorem isGapPath_corner (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir)
    {X : NetStates L act dir T lab} {J : Γ.SidePoint L.mid L.corner → Junction T}
    (hcorner : ∀ r : {r // Γ.IsRoot dir r},
      let S := slotJunction L J (decide (dir (Γ.edge r.1) = r.1))
      HasJunctions (X.2 r).1.1 S ∧ HasJunctions (X.2 r).1.2 S ∧
        HasJunctions (X.2 r).2.1.1 S ∧ HasJunctions (X.2 r).2.1.2 S ∧
          HasJunctions (X.2 r).2.2.1 S ∧ HasJunctions (X.2 r).2.2.2 S) {ρ : D → M}
    (hg : ∀ e, (X.1 e).1 = ρ (dir e)) (hh : ∀ e, (X.1 e).2.1 = ρ (Γ.flip (dir e)))
    (d : D) (t : Bool) :
    IsGapPath (fun x => (J x).2.1) (fun x => (J x).2.2.1) (sideWord L d true t false)
      (sheetLabel T t (ρ (Γ.flip (Γ.rot d)))) (sheetLabel T t (ρ d)) := by
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := hdir.existsUnique_isRoot L.trivalent (Γ.vert d)
  obtain ⟨l0, r0, l1, r1, l2, r2⟩ :=
    cornerEnds (L := L) (act := act) (lab := lab) hdir hr ρ X.1 hg hh
  obtain ⟨b0, t0, b1, t1, b2, t2⟩ := hcorner ⟨r, hr⟩
  set out := decide (dir (Γ.edge r) = r) with hout
  have key : ∀ (o : Bool) (i : Fin 3) {g h : M}
      (ch : Chain T (pointLabel L lab) (cornerSheet L act r o i t) g h),
      HasJunctions ch (slotJunction L J o) →
      g = sheetLabel T t (ρ (bif o then wordCorner Γ r o i
        else Γ.flip (Γ.rot (wordCorner Γ r o i)))) →
      h = sheetLabel T t (ρ (bif o then Γ.flip (Γ.rot (wordCorner Γ r o i))
        else wordCorner Γ r o i)) →
      d = wordCorner Γ r o i →
      IsGapPath (fun x => (J x).2.1) (fun x => (J x).2.2.1) (sideWord L d true t false)
        (sheetLabel T t (ρ (Γ.flip (Γ.rot d)))) (sheetLabel T t (ρ d)) := by
    intro o i g h ch hch hg' hh' hd
    subst hd hg' hh'
    have hp := hch.isGapPath (nodup_cornerSheet _ _ _ _)
    have hlist : cornerSheet L act r o i t =
        sideWord L (wordCorner Γ r o i) true (bif o then !t else t) o := by
      rw [cornerSheet, cornerWord, selectPoints_eq_self hact]
      cases t <;> cases o <;> simp [map_joinPoint_sideWord]
    rw [hlist] at hp
    clear hlist hch ch l0 r0 l1 r1 l2 r2 b0 t0 b1 t1 b2 t2
    cases o
    · refine hp.congr_fun (fun x _ => ?_) fun x _ => ?_ <;>
        obtain ⟨_, _ | _, _, _⟩ := x <;> rfl
    · have h := (hp.congr_fun (lf' := (fun x => (J x).2.2.1) ∘ joinPoint)
        (rt' := (fun x => (J x).2.1) ∘ joinPoint) (fun x hx => ?_)
        fun x hx => ?_).map_points.reverse
      · rw [map_joinPoint_sideWord, reverse_sideWord] at h
        cases t <;> exact h
      · obtain ⟨_, cx, _, _⟩ := x
        obtain rfl : cx = true := (mem_sideWord.1 hx).2.1
        rfl
      · obtain ⟨_, cx, _, _⟩ := x
        obtain rfl : cx = true := (mem_sideWord.1 hx).2.1
        rfl
  rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq hrv.symm with e | e | e
  all_goals cases hb : out
  all_goals cases t
  · exact key _ 2 _ b2 (congrArg T.dual l2) (congrArg T.dual r2)
      (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 2 _ t2 l2 r2 (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 0 _ b0 (congrArg T.dual l0) (congrArg T.dual r0)
      (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 0 _ t0 l0 r0 (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 1 _ b1 (congrArg T.dual l1) (congrArg T.dual r1)
      (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 1 _ t1 l1 r1 (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 1 _ b1 (congrArg T.dual l1) (congrArg T.dual r1)
      (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 1 _ t1 l1 r1 (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 0 _ b0 (congrArg T.dual l0) (congrArg T.dual r0)
      (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 0 _ t0 l0 r0 (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 2 _ b2 (congrArg T.dual l2) (congrArg T.dual r2)
      (by dsimp only; rw [← hout, hb, e]; rfl)
  · exact key _ 2 _ t2 l2 r2 (by dsimp only; rw [← hout, hb, e]; rfl)

omit [Fintype V] [Fintype E] [Fintype P] in
/-- Labels of the gaps that the junctions lead between are the same on joined gaps. -/
theorem gapLabel_joinGap {J : Γ.SidePoint L.mid L.corner → Junction T} (hmid : MidsFlip L J)
    (hdual : ∀ y : Γ.SidePoint L.mid L.corner, y.2.1 = true → y.2.2.1 = false →
      (J y).2.1 = T.dual (J (joinPoint y)).2.1 ∧ (J y).2.2.1 = T.dual (J (joinPoint y)).2.2.1)
    {ℓ : L.Gap → M} (hafter : ∀ x, (J x).2.1 = sheetLabel T x.2.2.1 (ℓ (gapAfter L x)))
    (hbefore : ∀ x, (J x).2.2.1 = sheetLabel T x.2.2.1 (ℓ (gapBefore L x))) {ρ : D → M}
    (hlast : ∀ d c t, ℓ ⟨d, c, t, Fin.last _⟩ = ρ (bif c then Γ.flip (Γ.rot d) else d))
    (hfirst : ∀ d c t, ℓ ⟨d, c, t, 0⟩ = ρ (bif c then d else Γ.flip d)) (g : L.Gap) :
    ℓ (L.joinGap g) = ℓ g := by
  rcases eq_gapBefore_or_last L g with ⟨x, rfl⟩ | h
  · rw [joinGap_gapBefore]
    obtain ⟨d, _ | _, t, i⟩ := x
    · simp only [Bool.false_eq_true, if_false]
      refine sheetLabel_injective (T := T) t ?_
      have h1 := hafter (joinPoint ⟨d, false, t, i⟩)
      rw [hmid ⟨d, false, t, i⟩ rfl] at h1
      exact h1.symm.trans (hbefore ⟨d, false, t, i⟩)
    · simp only [if_true]
      have hb := hbefore ⟨d, true, t, i⟩
      have hb' := hbefore (joinPoint ⟨d, true, t, i⟩)
      cases t
      · rw [(hdual ⟨d, true, false, i⟩ rfl rfl).2, hb'] at hb
        simp only [joinPoint, sheetLabel, Bool.not_false, cond_true, cond_false] at hb
        exact (T.dual_dual _).symm.trans ((congrArg T.dual hb).trans (T.dual_dual _))
      · have hd := (hdual ⟨d, true, false, i⟩ rfl rfl).2
        rw [show joinPoint (⟨d, true, false, i⟩ : Γ.SidePoint L.mid L.corner) =
          ⟨d, true, true, i⟩ from rfl, hb] at hd
        rw [show joinPoint (⟨d, true, true, i⟩ : Γ.SidePoint L.mid L.corner) =
          ⟨d, true, false, i⟩ from rfl, hd] at hb'
        simp only [sheetLabel, cond_true, cond_false] at hb'
        exact (T.dual_dual _).symm.trans ((congrArg T.dual hb'.symm).trans (T.dual_dual _))
  · obtain ⟨d, _ | _, t, i⟩ := g <;> rw [h]
    · rw [joinGap_mid_last, hfirst, hlast]
      simp [Γ.flip_flip]
    · rw [joinGap_corner]
      exact (hlast d true (!t)).trans (hlast d true t).symm

open Classical in
/-- **Rings and corners that are matched and couple dual gaps carry labels of the pieces and
junctions at the entries.** -/
theorem exists_entryJunctions_of_matched (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir)
    (hL : L.IsCellulation) {u : Junction T → Junction T → ℂ}
    (hzero : ∀ Jb Jt : Junction T, ¬(Jb.2.1 = T.dual Jt.2.1 ∧ Jb.2.2.1 = T.dual Jt.2.2.1) →
      u Jb Jt = 0)
    (X : NetStates L act dir T lab)
    (hmatch : ∀ r : {r // Γ.IsRoot dir r},
      let out := decide (dir (Γ.edge r.1) = r.1)
      Matched (vertexChord L out) (bottomWordChain L act dir lab r.1 out X.1 (X.2 r)) ∧
        Matched (vertexChord L out) (topWordChain L act dir lab r.1 out X.1 (X.2 r)))
    (hcoup : ∀ r : {r // Γ.IsRoot dir r},
      let out := decide (dir (Γ.edge r.1) = r.1)
      couplingProduct joinPoint u (cornerSheet L act r.1 out 0 false) (X.2 r).1.1 (X.2 r).1.2 ≠ 0 ∧
        couplingProduct joinPoint u (cornerSheet L act r.1 out 1 false) (X.2 r).2.1.1
          (X.2 r).2.1.2 ≠ 0 ∧
          couplingProduct joinPoint u (cornerSheet L act r.1 out 2 false) (X.2 r).2.2.1
            (X.2 r).2.2.2 ≠ 0) :
    ∃ (m : Quot L.AreAdjacent → M) (K : entryJunctions L T lab m),
      CarriesJunctions L act dir lab X m (junctionOf K) ∧ MidsFlip L (junctionOf K) := by
  obtain ⟨J, hmid, hpl, hring, hroot⟩ := exists_junctions hact hdir X
  -- partners have flipped junctions
  have hchord := junction_chord_eq_flip hact hdir hmid (fun r => (hroot r).2) hmatch
  -- corners couple dual gaps
  have hdual := fun y hyc hyt => junction_dual_of_couplingProduct_ne_zero hact hdir hzero hmid
    (fun r => (hroot r).1) hcoup (y := y) hyc hyt
  -- the labels at the ends of the sides
  let ρ : D → M := fun d =>
    if dir (Γ.edge d) = d then (X.1 (Γ.edge d)).1 else (X.1 (Γ.edge d)).2.1
  have hg : ∀ e, (X.1 e).1 = ρ (dir e) := fun e => by simp only [ρ]; rw [hdir.1 e, if_pos rfl]
  have hh : ∀ e, (X.1 e).2.1 = ρ (Γ.flip (dir e)) := fun e => by
    simp only [ρ]
    rw [Γ.edge_flip_apply, hdir.1 e, if_neg (Γ.flip_ne (dir e)).symm]
  have hside : ∀ (d : D) (c t : Bool),
      IsGapPath (fun x => (J x).2.1) (fun x => (J x).2.2.1) (sideWord L d c t false)
        (sheetLabel T t (ρ (bif c then Γ.flip (Γ.rot d) else d)))
        (sheetLabel T t (ρ (bif c then d else Γ.flip d))) := by
    intro d c t
    cases c
    · exact isGapPath_middle hact hdir hmid hring hg hh d t
    · exact isGapPath_corner hact hdir (fun r => (hroot r).1) hg hh d t
  choose G hG0 hGlast hG using fun d c t => exists_sideGaps (hside d c t)
  -- the label of a gap, the same on adjacent gaps
  let ℓ : L.Gap → M := fun g => G g.1 g.2.1 g.2.2.1 g.2.2.2
  have hafter : ∀ x, (J x).2.1 = sheetLabel T x.2.2.1 (ℓ (gapAfter L x)) :=
    fun ⟨d, c, t, i⟩ => (hG d c t i).1
  have hbefore : ∀ x, (J x).2.2.1 = sheetLabel T x.2.2.1 (ℓ (gapBefore L x)) :=
    fun ⟨d, c, t, i⟩ => (hG d c t i).2
  have hlast : ∀ d c t, ℓ ⟨d, c, t, Fin.last _⟩ = ρ (bif c then Γ.flip (Γ.rot d) else d) :=
    hGlast
  have hfirst : ∀ d c t, ℓ ⟨d, c, t, 0⟩ = ρ (bif c then d else Γ.flip d) := hG0
  have hjoin := gapLabel_joinGap hmid hdual hafter hbefore hlast hfirst
  have hadj : ∀ a b, L.AreAdjacent a b → ℓ a = ℓ b := by
    rintro a b (rfl | ⟨d, t, rfl, rfl⟩ | ⟨d, t, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · exact (hjoin a).symm
    · rw [hlast, hfirst]; rfl
    · rw [hlast, hfirst]; rfl
    · change ℓ (gapAfter L x) = ℓ (gapBefore L (L.chord x))
      refine sheetLabel_injective (T := T) x.2.2.1 ?_
      have h := hbefore (L.chord x)
      rw [hchord, L.chord_sheet] at h
      exact (hafter x).symm.trans h
  -- the junctions at the entries
  set m : Quot L.AreAdjacent → M := Quot.lift ℓ hadj
  choose K hK using fun x : EntryPoint L => exists_step_eq (q := pointLabel L lab x.1)
    (g := sheetLabel T x.1.2.2.1 (m (gapPiece L (gapAfter L x.1))))
    (h := sheetLabel T x.1.2.2.1 (m (gapPiece L (gapBefore L x.1))))
    (J x.1) (hpl x.1) (hafter x.1) (hbefore x.1)
  have hJK : junctionOf K = J := by
    funext x
    by_cases hx : (sideFace L x).2 = true
    · rw [junctionOf, dif_pos hx]
      exact hK ⟨x, hx⟩
    · rw [junctionOf, dif_neg hx]
      refine (congrArg Junction.flip (hK ⟨L.chord x, sideFace_chord_of_not_entry L hx⟩)).trans ?_
      rw [hchord, Junction.flip_flip]
  refine ⟨m, K, ⟨fun e => ⟨?_, ?_, ?_, ?_⟩, fun r => ?_⟩, hJK ▸ hmid⟩
  · rw [← gapPiece_mid_last L hL (dir e) false]
    exact (hg e).trans (hlast (dir e) false false).symm
  · rw [← gapPiece_mid_last L hL (Γ.flip (dir e)) false]
    exact (hh e).trans (hlast (Γ.flip (dir e)) false false).symm
  · exact hJK ▸ (hring e).1
  · exact hJK ▸ (hring e).2
  · exact hJK ▸ (hroot r).1

end LatticeConjectures.Modular
