/-
The piece on which a further curve lies.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.PieceGenus
import Canon.FurtherNotions.BoundaryStrings.Subsystem

/-!
# The piece on which a further curve lies

A family `K` of disjoint curves on the boundary surface of the thickened one-skeleton contains the
curves of another family `L`. Each point of `K` then lies in a gap between the points of `L`, and a
curve of `K` that is not in `L` stays on one piece of the surface cut along `L`.

## Main definitions

* `FurtherNotions.BoundaryStrings.IsGapAt`: a gap contains a point.

## Main results

* `FurtherNotions.BoundaryStrings.exists_isGapAt`: each point lies in a gap.
* `FurtherNotions.BoundaryStrings.IsSubsystem.eq`: the points of `L` are found in one way only.
* `FurtherNotions.BoundaryStrings.exists_gap_iterate`: the gaps along a further curve are on one piece.
* `FurtherNotions.BoundaryStrings.exists_isSubsystem_forall_mem`: so are those along a path on it.
-/

namespace FurtherNotions.BoundaryStrings

open CombinatorialMapB LatticeConjectures FurtherNotions.WalkerWang Equiv

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P Q : Type*} {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q}

/-- Two gaps of one hexagon that are inside the same chords belong to one region. -/
theorem sameCycle_of_isInside_iff {g g' : L.Gap} (hv : Γ.vert g'.1 = Γ.vert g.1)
    (ht : g'.2.2.1 = g.2.2.1) (h : ∀ z, IsInside L z g' → IsInside L z g) :
    (cutTurn L).SameCycle g g' := by
  classical
  have : Finite V := Finite.of_surjective Γ.vert Γ.vert_surjective
  let base : V → Bool → L.Gap := fun v t => if v = Γ.vert g.1 ∧ t = g.2.2.1 then g else
    ⟨Function.surjInv Γ.vert_surjective v, false, t, 0⟩
  have hg (v t) (hv : v = Γ.vert g.1) (ht : t = g.2.2.1) : base v t = g := if_pos ⟨hv, ht⟩
  have hbase (v t) : Γ.vert (base v t).1 = v ∧ (base v t).2.2.1 = t := by
    by_cases e : v = Γ.vert g.1 ∧ t = g.2.2.1
    · rw [hg v t e.1 e.2]
      exact ⟨e.1.symm, e.2.symm⟩
    · rw [show base v t = _ from if_neg e]
      exact ⟨Function.surjInv_eq Γ.vert_surjective v, rfl⟩
  obtain ⟨k, hk⟩ := (bijective_regionGap L base hbase).2 (Quotient.mk _ g')
  have hk := Quotient.exact hk
  have hkv : Γ.vert (regionGap L base k).1 = Γ.vert g.1 :=
    (apply_eq_of_sameCycle (g := fun a : L.Gap => Γ.vert a.1) (vert_cutTurn L) hk).trans hv
  have hkt : (regionGap L base k).2.2.1 = g.2.2.1 :=
    (apply_eq_of_sameCycle (g := fun a : L.Gap => a.2.2.1) (sheet_cutTurn L) hk).trans ht
  rcases k with ⟨v, t⟩ | ⟨z, hz⟩
  · change (cutTurn L).SameCycle (base v t) g' at hk
    rwa [hg v t ((hbase v t).1.symm.trans hkv) ((hbase v t).2.symm.trans hkt)] at hk
  · refine absurd (h z ?_) ?_
    · exact (iff_of_eq (apply_eq_of_sameCycle (g := fun a => IsInside L z a)
        (fun a => propext (isInside_cutTurn L z a)) hk)).1
          ((isInside_gapAfter L z z).2 ⟨rfl, rfl, Or.inl rfl⟩)
    · have : ¬ IsInside L z (base (Γ.vert z.1) z.2.2.1) := hz
      rwa [hg (Γ.vert z.1) z.2.2.1 hkv hkt] at this

/-- Whether one place comes before another depends on their numbers only if both are on one side. -/
theorem placeKey_lt_iff (hΓ : Γ.IsTrivalent) {r d d' : D} {c c' : Bool} {m m' n n' : ℕ}
    (hd : Γ.vert d = Γ.vert r) (hd' : Γ.vert d' = Γ.vert r)
    (h : d = d' → c = c' → (m < m' ↔ n < n')) :
    placeKey Γ r d c m < placeKey Γ r d' c' m' ↔ placeKey Γ r d c n < placeKey Γ r d' c' n' := by
  have h1 := hΓ.rot_ne r
  have h2 := hΓ.rot_rot_ne r
  have h3 := hΓ.rot_rot_ne_rot r
  unfold placeKey
  rw [key_lt_iff, key_lt_iff]
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with e | e | e <;>
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd' with e' | e' | e' <;> subst e e' <;>
    simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3] at h ⊢ <;> grind

variable {f : ∀ d c top, Fin (Γ.sidePoints L.mid L.corner d c top) ↪o
    Fin (Γ.sidePoints K.mid K.corner d c top)}

/-- The gap `i` on the side of the point `x` contains this point. -/
def IsGapAt (f : ∀ d c top, Fin (Γ.sidePoints L.mid L.corner d c top) ↪o
    Fin (Γ.sidePoints K.mid K.corner d c top)) (x : Γ.SidePoint K.mid K.corner)
    (i : Fin (Γ.sidePoints L.mid L.corner x.1 x.2.1 x.2.2.1 + 1)) : Prop :=
  ∀ j, f _ _ _ j < x.2.2.2 ↔ j.castSucc < i

/-- The place of a gap among the points of `L` is that of its points among the points of `K`. -/
theorem gapKey_lt_pointKey_iff {x : Γ.SidePoint K.mid K.corner} {i} (hi : IsGapAt f x i) {r : D}
    {w : Γ.SidePoint L.mid L.corner} (hx : Γ.vert x.1 = Γ.vert r) (hw : Γ.vert w.1 = Γ.vert r)
    (ht : w.2.2.1 = x.2.2.1) :
    (gapKey L r ⟨x.1, x.2.1, x.2.2.1, i⟩ < pointKey L r w ↔
        gapKey K r (gapBefore K x) < pointKey K r (mapPoint f w)) ∧
      (pointKey L r w < gapKey L r ⟨x.1, x.2.1, x.2.2.1, i⟩ ↔
        pointKey K r (mapPoint f w) < gapKey K r (gapBefore K x)) := by
  obtain ⟨d, c, t, k⟩ := x
  obtain ⟨d', c', t', j⟩ := w
  dsimp only at ht hi hx hw i
  subst ht
  constructor
  · refine placeKey_lt_iff K.trivalent hx hw fun e e' => ?_
    subst e e'
    have := hi j
    simp only [mapPoint, gapBefore, Fin.lt_def, Fin.val_castSucc] at this ⊢
    omega
  · refine placeKey_lt_iff K.trivalent hw hx fun e e' => ?_
    subst e e'
    have := hi j
    simp only [mapPoint, gapBefore, Fin.lt_def, Fin.val_castSucc] at this ⊢
    omega

/-- The points of `L` keep their order. -/
theorem pointKey_lt_pointKey_iff {r : D} {w z : Γ.SidePoint L.mid L.corner}
    (hw : Γ.vert w.1 = Γ.vert r) (hz : Γ.vert z.1 = Γ.vert r) (ht : w.2.2.1 = z.2.2.1) :
    pointKey L r w < pointKey L r z ↔
      pointKey K r (mapPoint f w) < pointKey K r (mapPoint f z) := by
  refine placeKey_lt_iff K.trivalent hw hz fun e e' => ?_
  have := mapPoint_lt_mapPoint f e e' ht
  omega

/-- A gap is inside a chord of `L` exactly when the points in it are. -/
theorem isInside_iff {x : Γ.SidePoint K.mid K.corner} {i} (hi : IsGapAt f x i)
    (hchord : ∀ x, mapPoint f (L.chord x) = K.chord (mapPoint f x))
    (z : Γ.SidePoint L.mid L.corner) :
    IsInside L z ⟨x.1, x.2.1, x.2.2.1, i⟩ ↔ IsInside K (mapPoint f z) (gapBefore K x) := by
  by_cases hv : Γ.vert x.1 = Γ.vert z.1
  swap
  · exact iff_of_false (fun h => hv h.1) fun h => hv h.1
  by_cases ht : x.2.2.1 = z.2.2.1
  swap
  · exact iff_of_false (fun h => ht h.2.1) fun h => ht h.2.1
  have hz := gapKey_lt_pointKey_iff hi hv (w := z) rfl ht.symm
  have hy := gapKey_lt_pointKey_iff hi hv (L.chord_vert z) ((L.chord_sheet z).trans ht.symm)
  have h := pointKey_lt_pointKey_iff (f := f) (L.chord_vert z) (z := z) rfl (L.chord_sheet z)
  rw [isInside_iff_cyclic L z.1 z _ rfl hv ht,
    isInside_iff_cyclic K z.1 (mapPoint f z) _ rfl hv ht, ← hchord]
  unfold CyclicOrdered SBtw.sbtw LT.toSBtw
  dsimp only
  rw [hz.2, hy.1, h]

/-- Each point of `K` lies in a gap of `L`. -/
theorem exists_isGapAt (f : ∀ d c top, Fin (Γ.sidePoints L.mid L.corner d c top) ↪o
    Fin (Γ.sidePoints K.mid K.corner d c top)) (x : Γ.SidePoint K.mid K.corner) :
    ∃ i, IsGapAt f x i := by
  obtain ⟨d, c, t, k⟩ := x
  by_cases h : ∃ j, ¬ f d c t j < k
  · obtain ⟨j, hj, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin _)) _ h
    exact ⟨j.castSucc, fun j' => ⟨fun h' => Fin.castSucc_lt_castSucc_iff.2 (lt_of_not_ge fun e =>
      hj (((f d c t).monotone e).trans_lt h')), fun h' => by_contra fun e =>
        hmin j' e (Fin.castSucc_lt_castSucc_iff.1 h')⟩⟩
  · push Not at h
    exact ⟨Fin.last _, fun j => iff_of_true (h j) (Fin.castSucc_lt_last j)⟩

/-- The gaps of the two ends of a chord of `K` that is none of `L` are on one piece. -/
theorem piece_chord (hchord : ∀ x, mapPoint f (L.chord x) = K.chord (mapPoint f x))
    {x : Γ.SidePoint K.mid K.corner} (hx : ∀ y, mapPoint f y ≠ x) {i j} (hi : IsGapAt f x i)
    (hj : IsGapAt f (K.chord x) j) : Quot.mk L.AreAdjacent ⟨x.1, x.2.1, x.2.2.1, i⟩ =
      Quot.mk L.AreAdjacent ⟨(K.chord x).1, (K.chord x).2.1, (K.chord x).2.2.1, j⟩ := by
  refine (apply_eq_of_sameCycle (g := fun a : L.Gap => Quot.mk L.AreAdjacent a)
    (fun a => (piece_cutTurn L _ a).2 rfl) (sameCycle_of_isInside_iff (K.chord_vert x)
      (K.chord_sheet x) fun z h => ?_))
  rw [isInside_iff hi hchord]
  rw [isInside_iff hj hchord] at h
  rw [← isInside_gapNext, gapNext_gapBefore, isInside_gapAfter]
  obtain ⟨hv, ht, -, h⟩ := (isInside_gapBefore K _ _).1 h
  refine ⟨hv, ht, Or.inr (h.lt_of_ne fun e => ?_)⟩
  have := eq_of_arcPosition_eq K hv (K.chord_vert _) (ht.trans (K.chord_sheet _).symm) e
  exact hx z (K.chord.injective this).symm

/-- A point lies in one gap only. -/
theorem IsGapAt.eq {x : Γ.SidePoint K.mid K.corner} {i j} (hi : IsGapAt f x i)
    (hj : IsGapAt f x j) : i = j := by
  have h (k : Fin _) : k.castSucc < i ↔ k.castSucc < j := (hi k).symm.trans (hj k)
  refine Fin.ext (le_antisymm ?_ ?_)
  · by_contra! e
    exact (lt_irrefl _ ((h ⟨j, by omega⟩).1 e))
  · by_contra! e
    exact (lt_irrefl _ ((h ⟨i, by omega⟩).2 e))

/-- The gap of a point on the other side is the other side of its gap. -/
theorem exists_joinGap (hjoin : ∀ x, mapPoint f (joinPoint x) = joinPoint (mapPoint f x)) :
    ∀ {x : Γ.SidePoint K.mid K.corner}, (∀ y, mapPoint f y ≠ x) → ∀ {i}, IsGapAt f x i →
      ∃ j, IsGapAt f (joinPoint x) j ∧ L.joinGap ⟨x.1, x.2.1, x.2.2.1, i⟩ =
        ⟨(joinPoint x).1, (joinPoint x).2.1, (joinPoint x).2.2.1, j⟩
  | ⟨d, true, t, k⟩, _, i, hi => by
    refine ⟨i, fun j => ?_, rfl⟩
    have h : (f d true (!t) j : ℕ) = f d true t j :=
      congrArg (fun y : Γ.SidePoint K.mid K.corner => (y.2.2.2 : ℕ)) (hjoin ⟨d, true, t, j⟩)
    exact (iff_of_eq (congrArg (· < (k : ℕ)) h)).trans (hi j)
  | ⟨d, false, t, k⟩, hx, i, hi => by
    refine ⟨_, fun j => ?_, rfl⟩
    have hn : L.mid (Γ.edge (Γ.flip d)) t = L.mid (Γ.edge d) t :=
      congrArg (fun e => L.mid e t) (Γ.edge_flip_apply d)
    change Fin (L.mid (Γ.edge (Γ.flip d)) t) at j
    change Fin (K.mid (Γ.edge d) t) at k
    change Fin (L.mid (Γ.edge d) t + 1) at i
    let j₀ : Fin (L.mid (Γ.edge d) t) := Fin.rev (Fin.cast hn j)
    have hj : Fin.cast hn.symm j₀.rev = j := Fin.ext (by simp [j₀])
    have h : (f (Γ.flip d) false t j : ℕ) = K.mid (Γ.edge d) t - (f d false t j₀ + 1) := by
      have := congrArg (fun y : Γ.SidePoint K.mid K.corner => (y.2.2.2 : ℕ))
        (hjoin ⟨d, false, t, j₀⟩)
      rw [← hj]
      exact this.trans (Fin.val_rev _)
    have h₀ : (f d false t j₀ : ℕ) < k ↔ (j₀ : ℕ) < i := hi j₀
    have hk : (f d false t j₀ : ℕ) ≠ k := fun e => hx ⟨d, false, t, j₀⟩
      (congrArg (fun k => (⟨d, false, t, k⟩ : Γ.SidePoint K.mid K.corner)) (Fin.ext e))
    have hlt : (f d false t j₀ : ℕ) < K.mid (Γ.edge d) t := (f d false t j₀).isLt
    have hj₀ : (j₀ : ℕ) = L.mid (Γ.edge d) t - (j + 1) := by simp [j₀]
    have := k.isLt
    have := i.isLt
    have := j.isLt
    change (f (Γ.flip d) false t j : ℕ) < K.mid (Γ.edge d) t - (k + 1) ↔
      (j : ℕ) < L.mid (Γ.edge d) t + 1 - (i + 1)
    omega

variable {ι : P → Q}

/-- A curve of `K` that passes no point of `L` goes on so. -/
theorem mapPoint_ne_next (h : IsSubsystem ι L K f) {x : Γ.SidePoint K.mid K.corner}
    (hx : ∀ y, mapPoint f y ≠ x) (y) : mapPoint f y ≠ K.next x := fun e =>
  hx (L.chord (joinPoint y)) (by
    rw [h.1, h.2.1, e, PlaquetteCurves.next, joinPoint_joinPoint, K.chord_chord])

/-- A curve that is not in `L` starts at no point of `L`. -/
theorem mapPoint_ne_start (h : IsSubsystem ι L K f) {q : Q} (hq : ∀ p, ι p ≠ q) (y) :
    mapPoint f y ≠ K.start q := fun e => by
  obtain ⟨p, ⟨n, hn⟩, -⟩ := L.cover y
  refine hq p ((K.cover (K.start q)).unique ⟨n, ?_⟩ ⟨0, Or.inl rfl⟩)
  have hs := (semiconj_mapPoint h.1 h.2.1).iterate_right n (L.start p)
  rw [h.2.2] at hs
  refine hn.imp (fun hn => ?_) fun hn => ?_
  · exact hs.symm.trans ((congrArg _ hn).trans e)
  · exact hs.symm.trans ((congrArg _ hn).trans ((h.1 y).trans (congrArg _ e)))

/-- The points of `L` are found among those of `K` in one way only. -/
theorem IsSubsystem.eq {f' : ∀ d c top, Fin (Γ.sidePoints L.mid L.corner d c top) ↪o
    Fin (Γ.sidePoints K.mid K.corner d c top)} (h : IsSubsystem ι L K f)
    (h' : IsSubsystem ι L K f') : f = f' := by
  have hs (p n) : mapPoint f (L.next^[n] (L.start p)) = mapPoint f' (L.next^[n] (L.start p)) := by
    rw [(semiconj_mapPoint h.1 h.2.1).iterate_right n _, h.2.2,
      (semiconj_mapPoint h'.1 h'.2.1).iterate_right n _, h'.2.2]
  have hy (y) : mapPoint f y = mapPoint f' y := by
    obtain ⟨p, ⟨n, hn | hn⟩, -⟩ := L.cover y
    · exact hn ▸ hs p n
    · have := hs p n
      rw [show L.next^[n] (L.start p) = L.chord y from hn, h.1, h'.1] at this
      exact K.chord.injective this
  funext d c t
  ext j
  exact congrArg (fun y : Γ.SidePoint K.mid K.corner => (y.2.2.2 : ℕ)) (hy ⟨d, c, t, j⟩)

/-- **A curve that is not in `L` stays on its piece of the surface cut along `L`.** -/
theorem exists_gap_iterate (h : IsSubsystem ι L K f) {x : Γ.SidePoint K.mid K.corner}
    (hx : ∀ y, mapPoint f y ≠ x) {i} (hi : IsGapAt f x i) (n : ℕ) :
    ∃ j, IsGapAt f (K.next^[n] x) j ∧ Quot.mk L.AreAdjacent ⟨_, _, _, j⟩ =
      Quot.mk L.AreAdjacent ⟨x.1, x.2.1, x.2.2.1, i⟩ := by
  induction n generalizing x with
  | zero => exact ⟨i, hi, rfl⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := exists_isGapAt f (K.chord x)
    obtain ⟨j, hj, hkj⟩ := exists_joinGap h.2.1 (x := K.chord x)
      (fun y e => hx (L.chord y) (by rw [h.1, e, K.chord_chord])) hk
    obtain ⟨l, hl, hlj⟩ := ih (mapPoint_ne_next h hx) hj
    refine ⟨l, hl, hlj.trans ?_⟩
    rw [piece_chord h.1 hx hi hk]
    exact (Quot.sound (r := L.AreAdjacent) (Or.inl hkj.symm)).symm

/-- A path along a curve that is not in `L` lies on a piece in `o` if it starts there. -/
theorem exists_isSubsystem_forall_mem (o : Set (Quot L.AreAdjacent)) (h : IsSubsystem ι L K f)
    {q : Q} (hq : ∀ p, ι p ≠ q) {i} (hi : IsGapAt f (K.start q) i)
    (ho : Quot.mk L.AreAdjacent ⟨_, _, _, i⟩ ∈ o) {l : List (Γ.SidePoint K.mid K.corner)} {m : ℕ}
    (hl : l = List.iterate K.next (K.start q) m) :
    ∃ f, IsSubsystem ι L K f ∧ ∀ x ∈ l, ∃ j, IsGapAt f x j ∧
      Quot.mk L.AreAdjacent ⟨x.1, x.2.1, x.2.2.1, j⟩ ∈ o := by
  refine ⟨f, h, fun x hx => ?_⟩
  obtain ⟨n, -, rfl⟩ := List.mem_iterate.1 (hl ▸ hx)
  obtain ⟨j, hj, hji⟩ := exists_gap_iterate h (mapPoint_ne_start h hq) hi n
  exact ⟨j, hj, hji ▸ ho⟩

end FurtherNotions.BoundaryStrings
