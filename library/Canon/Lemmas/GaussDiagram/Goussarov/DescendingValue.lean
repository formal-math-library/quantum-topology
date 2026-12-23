import Canon.Lemmas.GaussDiagram.Descending.Resolution
import Canon.Lemmas.GaussDiagram.Descending.Unique
import Canon.Lemmas.GaussDiagram.Goussarov.Renaming
import Canon.Lemmas.GaussDiagram.Goussarov.Skein

/-!
# The values on descending drawings

A descending drawing shows a descending singular long knot: no double point other than a chord
end lies on an interval before a left chord end, and at every crossing the branch met first is
above.  Descending singular long knots with the same signed chord diagram are isotopic, so an
invariant of long knots has the same value on descending drawings with the same chord diagram.

## Main definitions and results

* `GaussWord.Drawing.IsChordData`: the chords of a drawing, numbered by their first parameters.
* `GaussWord.Drawing.value_descending`: descending drawings with one chord diagram have one value.
-/

open scoped ContDiff
open Diagram Knot Descending

namespace GaussWord

namespace Drawing

variable {k : ℕ}

/-- The chords of a drawing, numbered by their first parameters: the parameters `τ`, the names `a`
and the signs `s`. -/
structure IsChordData (d : Drawing) (τ : ChordTimes k) (a : Fin k → ℕ) (s : Fin k → ℤˣ) :
    Prop where
  /-- The first point of a chord. -/
  mem_left : ∀ i, (τ.L i, ⟨a i, none, s i⟩) ∈ d.pts
  /-- The second point of a chord. -/
  mem_right : ∀ i, (τ.R i, ⟨a i, none, s i⟩) ∈ d.pts
  /-- Different numbers are different chords. -/
  injective : Function.Injective a
  /-- All chords are numbered. -/
  image_eq : Finset.univ.image a = chd d.word

variable {d : Drawing} {τ : ChordTimes k} {a : Fin k → ℕ} {s : Fin k → ℤˣ}

/-- A point of a chord is at one of its two parameters. -/
theorem IsChordData.exists_of_none (hc : d.IsChordData τ a s) {p : ℝ × Pt} (hp : p ∈ d.pts)
    (hk : p.2.kind = none) : ∃ i, p.2.name = a i ∧ (p.1 = τ.L i ∨ p.1 = τ.R i) := by
  have hmem : p.2.name ∈ chd d.word := mem_chd.2 ⟨p.2, List.mem_map_of_mem hp, hk, rfl⟩
  rw [← hc.image_eq] at hmem
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
  refine ⟨i, hi.symm, ?_⟩
  rcases eq_of_name (hc.mem_left i) (hc.mem_right i) hp (τ.lt i).ne rfl hi with rfl | rfl <;> simp

/-- The product of the signs of the chords. -/
theorem IsChordData.chordSign_eq (hc : d.IsChordData τ a s) :
    d.chordSign = ∏ i, (s i : ℤ) := by
  rw [chordSign, ← hc.image_eq, Finset.prod_image hc.injective.injOn]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmem : ⟨a i, none, s i⟩ ∈ d.word := List.mem_map_of_mem (hc.mem_left i)
  cases hf : d.word.find? fun x => x.name = a i with
  | none => exact absurd (List.find?_eq_none.1 hf _ hmem) (by simp)
  | some x =>
    have hx : x.name = a i := by simpa using List.find?_some hf
    simp [d.isValid.sign_eq (List.mem_of_find?_eq_some hf) hmem hx]

/-- In a word with all arrows rightward the standard resolution has the branch met first above. -/
theorem stdOver_of_allRight (h : AllRight d.word) {p q : ℝ × Pt} (hp : p ∈ d.pts) (hq : q ∈ d.pts)
    (e : p.2.name = q.2.name) (hlt : p.1 < q.1) : d.stdOver p.2.name = true := by
  suffices p.2.kind ≠ some true by simp [stdOver_eq hp hq e hlt, this]
  intro hk
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
  obtain ⟨x, hx, hxn⟩ := mem_names.1
    (h (A.map Prod.snd) p.2 (B.map Prod.snd) (by simp [word, hAB]) hk)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  have hrp : r.1 < p.1 := by
    have hs := d.sorted
    rw [hAB, List.map_append, List.pairwise_append] at hs
    exact hs.2.2 r.1 (List.mem_map_of_mem hr) p.1 (by simp)
  rcases eq_of_name hp hq (hAB ▸ List.mem_append_left _ hr) hlt.ne e hxn.symm with rfl | rfl <;>
    linarith

/-- In a descending drawing no arrow has a point on the interval before a left chord end. -/
theorem IsChordData.not_mem_Ico (hd : IsDescending d.word) (hc : d.IsChordData τ a s)
    {u : ℝ × Pt} (hu : u ∈ d.pts) (hk : u.2.kind ≠ none) (M : ℝ) (i : Fin k) :
    u.1 ∉ Set.Ico (τ.prev M i) (τ.L i) := by
  rintro ⟨hu₁, hu₂⟩
  obtain ⟨A, B, hAB⟩ := List.append_of_mem (hc.mem_left i)
  have hs := d.sorted
  rw [hAB, List.map_append, List.pairwise_append, List.map_cons, List.pairwise_cons] at hs
  obtain ⟨hsA, ⟨hsB, -⟩, hsAB⟩ := hs
  have huA : u ∈ A := by
    rw [hAB] at hu
    rcases List.mem_append.1 hu with h | h
    · exact h
    rcases List.mem_cons.1 h with rfl | h
    · exact absurd rfl hk
    · exact absurd (hsB u.1 (List.mem_map_of_mem h)) (not_lt.2 hu₂.le)
  obtain rfl | ⟨pre, x, rfl⟩ := List.eq_nil_or_concat A
  · simp at huA
  rw [List.concat_eq_append] at hAB huA hsA hsAB
  have hx : x ∈ d.pts := hAB ▸ by simp
  have hux : u.1 ≤ x.1 := by
    rcases List.mem_append.1 huA with h | h
    · rw [List.map_append, List.pairwise_append] at hsA
      exact (hsA.2.2 u.1 (List.mem_map_of_mem h) x.1 (by simp)).le
    · rw [List.mem_singleton.1 h]
  have hxL : x.1 < τ.L i := hsAB x.1 (by simp) (τ.L i) (by simp)
  have hxk : x.2.kind ≠ none := fun e => by
    obtain ⟨j, -, hj⟩ := hc.exists_of_none hx e
    have hxe : x.1 ∈ τ.ends := τ.mem_ends.2 ⟨j, hj⟩
    have hle := τ.le_prev (M := M) hxe hxL
    rw [eq_of_fst_eq hu hx (by linarith)] at hk
    exact hk e
  refine hd.2 ⟨pre.map Prod.snd, x.2, ⟨a i, none, s i⟩, B.map Prod.snd, ?_, hxk, rfl, fun hn => ?_⟩
  · simp [word, hAB]
  obtain ⟨y, hy, hyn⟩ := mem_names.1 hn
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
  have hrL : r.1 < τ.L i := hsAB r.1 (List.mem_map_of_mem (List.mem_append_left _ hr)) (τ.L i)
    (by simp)
  rcases eq_of_name (hc.mem_left i) (hc.mem_right i) (hAB ▸ by simp [hr] : r ∈ d.pts) (τ.lt i).ne
    rfl hyn.symm with rfl | rfl
  · exact lt_irrefl _ hrL
  · exact lt_asymm (τ.lt i) hrL

/-- A descending drawing shows a descending singular long knot. -/
theorem exists_descendingLift (hd : IsDescending d.word) (hc : d.IsChordData τ a s) :
    ∃ (M η : ℝ) (p : ℝ → ℝ × ℝ) (z : ℝ → ℝ),
      IsDescPlane τ (fun i => ((s i : ℤ) : ℝ)) M η p ∧
      IsDescendingLift τ (fun i => ((s i : ℤ) : ℝ)) M p z ∧
      ∀ (ov : Fin k → Bool) (J : Finset ℕ), (∀ i, ov i = decide (a i ∉ J)) → J ⊆ chd d.word →
        ∀ K, IsResolved ⟨τ, p, z⟩ ov K → d.IsLift (d.resolveOver J) K := by
  classical
  obtain ⟨z, hz, hzS, Rz, hRz⟩ := exists_smooth_interpolation (d.pts.map Prod.fst).toFinset
    fun u => if ∃ p ∈ d.pts, ∃ q ∈ d.pts, p.2.name = q.2.name ∧ p.1 < q.1 ∧ p.2.kind ≠ none ∧
      p.1 = u then 1 else 0
  have hmem : ∀ p ∈ d.pts, p.1 ∈ (d.pts.map Prod.fst).toFinset := fun p hp => by
    simpa using ⟨p.2, hp⟩
  have hz0 : ∀ p ∈ d.pts, p.2.kind = none → z p.1 = 0 := fun p hp hk => by
    rw [hzS _ (hmem p hp), if_neg]
    rintro ⟨p', hp', q', -, -, -, hk', e⟩
    exact hk' (eq_of_fst_eq hp' hp e ▸ hk)
  have hzA : ∀ p ∈ d.pts, ∀ q ∈ d.pts, p.2.name = q.2.name → p.1 < q.1 → p.2.kind ≠ none →
      z p.1 = 1 ∧ z q.1 = 0 := by
    refine fun p hp q hq e hlt hk => ⟨?_, ?_⟩
    · rw [hzS _ (hmem p hp), if_pos ⟨p, hp, q, hq, e, hlt, hk, rfl⟩]
    · rw [hzS _ (hmem q hq), if_neg]
      rintro ⟨p', hp', q', hq', e', hlt', -, eu⟩
      obtain rfl := eq_of_fst_eq hp' hq eu
      rcases eq_of_name hp hq hq' hlt.ne e (e.trans e') with rfl | rfl <;> linarith
  obtain ⟨R, hR⟩ := d.eq_line
  obtain ⟨Mp, hMp⟩ : ∃ Mp, ∀ u ∈ (d.pts.map Prod.fst).toFinset, |u| ≤ Mp :=
    ⟨∑ u ∈ (d.pts.map Prod.fst).toFinset, |u|, fun u hu =>
      Finset.single_le_sum (f := fun u : ℝ => |u|) (fun u _ => abs_nonneg u) hu⟩
  set M := max (max R Rz) (max Mp 0) + 2 with hM
  have hMR : R ≤ M := by linarith [le_max_left R Rz, le_max_left (max R Rz) (max Mp 0)]
  have hMz : Rz ≤ M := by linarith [le_max_right R Rz, le_max_left (max R Rz) (max Mp 0)]
  have hMb : ∀ p ∈ d.pts, |p.1| + 2 ≤ M := fun p hp => by
    linarith [hMp _ (hmem p hp), le_max_left Mp 0, le_max_right (max R Rz) (max Mp 0)]
  have hwithin : τ.Within M :=
    ⟨by linarith [le_max_right Mp 0, le_max_right (max R Rz) (max Mp 0)], fun i =>
      ⟨by linarith [hMb _ (hc.mem_left i), neg_abs_le (τ.L i)],
        by linarith [hMb _ (hc.mem_right i), le_abs_self (τ.R i)]⟩⟩
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ p ∈ d.pts, ∀ q ∈ d.pts, p.1 < q.1 → p.1 + δ ≤ q.1 := by
    set T := insert (1 : ℝ) (((((d.pts.map Prod.fst).toFinset ×ˢ (d.pts.map Prod.fst).toFinset)
      ).filter fun x => x.1 < x.2).image fun x => x.2 - x.1) with hT
    refine ⟨T.min' (Finset.insert_nonempty _ _), (Finset.lt_min'_iff _ _).2 fun x hx => ?_,
      fun p hp q hq hlt => ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact one_pos
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact sub_pos.2 (Finset.mem_filter.1 hy).2
    · have h : T.min' (Finset.insert_nonempty _ _) ≤ q.1 - p.1 := Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(p.1, q.1),
          Finset.mem_filter.2 ⟨Finset.mk_mem_product (hmem p hp) (hmem q hq), hlt⟩, rfl⟩))
      linarith
  set η := min δ 1 / 2 with hη
  have hη0 : 0 < η := half_pos (lt_min hδ0 one_pos)
  have hηδ : η < δ := by linarith [min_le_left δ 1]
  have hη1 : η < 1 := by linarith [min_le_right δ 1]
  -- only chord ends are prohibited double points
  have hfree : ∀ p ∈ d.pts, p.1 ∈ τ.prohibited M η → p.2.kind = none := by
    intro p hp hpro
    by_contra hk
    have hb := abs_le.1 (show |p.1| ≤ M - 2 by linarith [hMb p hp])
    have hne : ∀ q ∈ d.pts, q.2.kind = none → η < |p.1 - q.1| := fun q hq hqk => by
      rcases lt_trichotomy p.1 q.1 with h | h | h
      · rw [abs_of_neg (sub_neg.2 h)]
        linarith [hδ p hp q hq h]
      · exact absurd (eq_of_fst_eq hp hq h ▸ hqk) hk
      · rw [abs_of_pos (sub_pos.2 h)]
        linarith [hδ q hq p hp h]
    rcases hpro with h | h | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · linarith
    · linarith
    · have hiL := lt_abs.1 (hne _ (hc.mem_left i) rfl)
      refine hc.not_mem_Ico hd hp hk M i ⟨?_, by rcases hiL with h | h <;> simp at h ⊢ <;> linarith⟩
      by_contra hlt
      rw [not_le] at hlt
      rcases τ.prev_eq_or M i with e | ⟨e, -⟩
      · linarith
      · obtain ⟨j, e | e⟩ := τ.mem_ends.1 e
        · rcases lt_abs.1 (hne _ (hc.mem_left j) rfl) with h | h <;> simp at h <;> linarith
        · rcases lt_abs.1 (hne _ (hc.mem_right j) rfl) with h | h <;> simp at h <;> linarith
    · rcases lt_abs.1 (hne _ (hc.mem_right i) rfl) with h | h <;> simp at h <;> linarith
  let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))
  let p : ℝ → ℝ × ℝ := fun t => ℓ (d.curve t)
  have hp : ContDiff ℝ ∞ p := ℓ.contDiff.comp d.contDiff
  have hpd : ∀ t, deriv p t = (deriv d.curve t 0, deriv d.curve t 1) := fun t =>
    (ℓ.hasFDerivAt.comp_hasDerivAt t ((d.contDiff.differentiable (by simp)) t).hasDerivAt).deriv
  have hplane : ∀ t, toPlane (p t) = d.curve t := fun t => by
    ext i
    fin_cases i <;> simp [toPlane, p, ℓ]
  have hpne : ∀ t, deriv p t ≠ 0 := fun t h0 => d.deriv_ne_zero t <| by
    rw [hpd, Prod.mk_eq_zero] at h0
    ext i
    fin_cases i <;> simp [h0.1, h0.2]
  have hmeet : ∀ {t u}, t ≠ u → p t = p u →
      ∃ x ∈ d.pts, ∃ y ∈ d.pts, x.1 = t ∧ y.1 = u ∧ x.2.name = y.2.name := fun {t u} hne e =>
    (d.meet t u hne).1 (by rw [← hplane, e, hplane])
  have hpair : ∀ x ∈ d.pts, ∀ y ∈ d.pts, x.1 ≠ y.1 → x.2.name = y.2.name → x.2.kind = none →
      IsPair τ x.1 y.1 := by
    intro x hx y hy hne e hk
    obtain ⟨i, hxi, hxe⟩ := hc.exists_of_none hx hk
    refine ⟨i, ?_⟩
    rcases eq_of_name (hc.mem_left i) (hc.mem_right i) hy (τ.lt i).ne rfl (hxi.symm.trans e) with
      rfl | rfl <;> rcases hxe with hxe | hxe <;> simp_all
  have heq : ∀ i, p (τ.L i) = p (τ.R i) := fun i => congrArg ℓ
    ((d.meet _ _ (τ.lt i).ne).2 ⟨_, hc.mem_left i, _, hc.mem_right i, rfl, rfl, rfl⟩)
  have hsign : ∀ i, 0 < ((s i : ℤ) : ℝ) * det2 (deriv p (τ.L i)) (deriv p (τ.R i)) := fun i => by
    simpa [det2, planeDet, hpd, firstSign] using
      d.sign_det _ (hc.mem_left i) _ (hc.mem_right i) rfl (τ.lt i)
  have haxis : ∀ t, M ≤ |t| → p t = (t, 0) := fun t ht => by
    simp [p, ℓ, hR t (hMR.trans ht)]
  refine ⟨M, η, p, z, ⟨hp, hη0, hwithin, haxis, heq, hsign, fun t ht u e => ?_, fun t _ => hpne t⟩,
    ⟨hp, hz, hwithin, fun t ht => ⟨haxis t ht, hRz t (hMz.trans ht)⟩,
      fun i => ⟨heq i, by rw [hz0 _ (hc.mem_left i) rfl, hz0 _ (hc.mem_right i) rfl]⟩,
      hsign, fun t u htu e => ?_, fun t => .inl (hpne t)⟩, ?_⟩
  · rcases eq_or_ne u t with rfl | hne
    · exact .inl rfl
    obtain ⟨x, hx, y, hy, rfl, rfl, hn⟩ := hmeet hne.symm e.symm
    exact .inr (hpair x hx y hy hne.symm hn (hfree x hx ht))
  · obtain ⟨x, hx, y, hy, rfl, rfl, hn⟩ := hmeet htu.ne e
    by_cases hk : x.2.kind = none
    · exact .inl (hpair x hx y hy htu.ne hn hk)
    · refine .inr ?_
      rw [(hzA x hx y hy hn htu hk).1, (hzA x hx y hy hn htu hk).2]
      exact one_pos
  · intro ov J hov hJ K hK
    refine ⟨fun t => (hK.proj_eq t).trans (hplane t), fun x hx y hy hn hlt => ?_⟩
    by_cases hk : x.2.kind = none
    · obtain ⟨i, hxi, hxe⟩ := hc.exists_of_none hx hk
      have h : x.1 = τ.L i ∧ y.1 = τ.R i := by
        obtain ⟨j, hj⟩ := hpair x hx y hy hlt.ne hn hk
        rcases hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have : x = (τ.L j, ⟨a j, none, s j⟩) := eq_of_fst_eq hx (hc.mem_left j) e1
          obtain rfl : i = j := hc.injective (hxi.symm.trans (congrArg (·.2.name) this))
          exact ⟨e1, e2⟩
        · linarith [τ.lt j]
      have hb := hK.pair i
      simp only [resolveOver, stdOver_of_allRight hd.1 hx hy hn hlt]
      simp only [hxi, h.1, h.2]
      rw [hov i] at hb
      by_cases hiJ : a i ∈ J <;> simpa [hiJ] using hb
    · have hnJ : x.2.name ∉ J := fun hxJ => hk <| by
        obtain ⟨w, hw, hwk, hwn⟩ := mem_chd.1 (hJ hxJ)
        exact (d.isValid.kind_none_iff hw (List.mem_map_of_mem hx) hwn).1 hwk
      have hz' := hzA x hx y hy hn hlt hk
      have hlt' := hK.lt_of_lt y.1 x.1
        (congrArg ℓ ((d.meet _ _ hlt.ne').2 ⟨y, hy, x, hx, rfl, rfl, hn.symm⟩))
        (show z y.1 < z x.1 by rw [hz'.1, hz'.2]; exact one_pos)
      simpa [resolveOver, stdOver_of_allRight hd.1 hx hy hn hlt, hnJ] using hlt'

/-- The chord ends of a drawing in their order, along the chord diagram of its word. -/
theorem exists_skelTimes (d : Drawing) {l : List Pt} (h : skel d.word = l) :
    ∃ t : Fin l.length → ℝ, StrictMono t ∧ (∀ j, (t j, l[j]) ∈ d.pts) ∧
      ∀ p ∈ d.pts, p.2.kind = none → ∃ j, l[j] = p.2 ∧ t j = p.1 := by
  subst h
  set c := d.pts.filter fun p => p.2.kind.isNone
  have hl : skel d.word = c.map Prod.snd := by
    simp [skel, word, c, List.filter_map, Function.comp_def]
  have hlen : (skel d.word).length = c.length := by simp [hl]
  have hget : ∀ j : Fin (skel d.word).length,
      (skel d.word)[j] = (c[(j : ℕ)]'(hlen ▸ j.2)).2 := fun j => by simp [hl]
  refine ⟨fun j => (c[(j : ℕ)]'(hlen ▸ j.2)).1, fun i j hij => ?_, fun j => ?_, fun p hp hk => ?_⟩
  · have hs : (c.map Prod.fst).Pairwise (· < ·) := d.sorted.sublist (List.filter_sublist.map _)
    have := List.pairwise_iff_getElem.1 hs i j (by simp [← hlen]) (by simp [← hlen]) hij
    rwa [List.getElem_map, List.getElem_map] at this
  · rw [hget]
    exact (List.mem_filter.1 (List.getElem_mem (hlen ▸ j.2 : (j : ℕ) < c.length))).1
  · have hpc : p ∈ c := List.mem_filter.2 ⟨hp, by simp [hk]⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hpc
    exact ⟨⟨j, hlen ▸ hj⟩, (hget _).trans (congrArg Prod.snd e), congrArg Prod.fst e⟩

/-- Two drawings whose chord diagrams differ by a renaming have chords in the same order with the
same signs. -/
theorem exists_chordData (d d' : Drawing) (hr : Renamed (skel d.word) (skel d'.word)) :
    ∃ (k : ℕ) (τ τ' : ChordTimes k) (a a' : Fin k → ℕ) (s : Fin k → ℤˣ),
      d.IsChordData τ a s ∧ d'.IsChordData τ' a' s ∧ τ.SameOrder τ' := by
  classical
  obtain ⟨σ, hσ⟩ := hr
  set l := skel d.word with hl
  obtain ⟨t, ht, htm, htc⟩ := d.exists_skelTimes hl.symm
  obtain ⟨t₂, ht₂, htm₂, -⟩ := d'.exists_skelTimes hσ
  let cst : Fin l.length → Fin (l.map (rename σ)).length := Fin.cast (by simp)
  have hget₂ : ∀ j, (t₂ (cst j), rename σ l[j]) ∈ d'.pts := fun j => by
    simpa [cst] using htm₂ (cst j)
  have hmono₂ : StrictMono fun j => t₂ (cst j) := fun i j h => ht₂ (by simpa [cst] using h)
  -- the first point of each chord, and its partner
  set F : Finset (Fin l.length) :=
    Finset.univ.filter fun j => ∀ i < j, l[i].name ≠ l[j].name with hF
  have hnone : ∀ j : Fin l.length, l[j].kind = none := fun j => by
    have := (List.mem_filter.1 (List.getElem_mem j.2 : l[j] ∈ skel d.word)).2
    simpa using this
  have hfirst : ∀ j ∈ F, ∃ j', j < j' ∧ l[j'].name = l[j].name := by
    intro j hj
    obtain ⟨p, hp, q, hq, hpn, hqn, hlt⟩ :=
      d.exists_first (name_mem_names (List.mem_map_of_mem (htm j) : l[j] ∈ d.word))
    have hk : ∀ r ∈ d.pts, r.2.name = l[j].name → r.2.kind = none := fun r hr e =>
      (d.isValid.kind_none_iff (List.mem_map_of_mem hr) (List.mem_map_of_mem (htm j)) e).2 (hnone j)
    obtain ⟨jq, hjq, hjqt⟩ := htc q hq (hk q hq hqn)
    obtain ⟨jp, hjp, hjpt⟩ := htc p hp (hk p hp hpn)
    refine ⟨jq, ?_, by rw [hjq, hqn]⟩
    rcases eq_of_name hp hq (htm j) hlt.ne (hpn.trans hqn.symm) (hpn.trans rfl) with e | e
    · have e' : t j = p.1 := congrArg Prod.fst e
      exact ht.lt_iff_lt.1 (by rw [e', hjqt]; exact hlt)
    · have e' : t j = q.1 := congrArg Prod.fst e
      have hjp' : jp < j := ht.lt_iff_lt.1 (by rw [e', hjpt]; exact hlt)
      exact absurd (by rw [hjp, hpn]) ((Finset.mem_filter.1 hj).2 jp hjp')
  let lp : Fin F.card ↪o Fin l.length := F.orderEmbOfFin rfl
  have hlpF : ∀ i, lp i ∈ F := fun i => F.orderEmbOfFin_mem rfl i
  choose rp hrp hrpn using fun i => hfirst _ (hlpF i)
  have hninj : Function.Injective fun i => l[lp i].name := fun i j e => by
    rcases lt_trichotomy (lp i) (lp j) with h | h | h
    · exact absurd e ((Finset.mem_filter.1 (hlpF j)).2 _ h)
    · exact lp.injective h
    · exact absurd e.symm ((Finset.mem_filter.1 (hlpF i)).2 _ h)
  have hrl : ∀ i j, rp i ≠ lp j := fun i j e =>
    (Finset.mem_filter.1 (hlpF j)).2 (lp i) (e ▸ hrp i) (e ▸ (hrpn i).symm)
  have hrinj : Function.Injective rp := fun i j e => hninj <| by
    show l[lp i].name = l[lp j].name
    rw [← hrpn i, ← hrpn j, e]
  let mk : ∀ {u : Fin l.length → ℝ}, StrictMono u → ChordTimes F.card := fun {u} hu =>
    { L := fun i => u (lp i)
      R := fun i => u (rp i)
      lt := fun i => hu (hrp i)
      mono := hu.comp lp.strictMono
      R_ne_L := fun i j e => hrl i j (hu.injective e)
      R_injective := hu.injective.comp hrinj }
  have hsame : ∀ i, (⟨l[lp i].name, none, l[lp i].sign⟩ : Pt) = l[lp i] ∧ l[rp i] = l[lp i] := by
    intro i
    have e1 : (⟨l[lp i].name, none, l[lp i].sign⟩ : Pt) = l[lp i] :=
      congrArg (fun o => (⟨l[lp i].name, o, l[lp i].sign⟩ : Pt)) (hnone (lp i)).symm
    refine ⟨e1, ?_⟩
    have := d.isValid.sign_eq (List.mem_map_of_mem (htm (rp i)))
      (List.mem_map_of_mem (htm (lp i))) (hrpn i)
    calc l[rp i] = ⟨l[rp i].name, none, l[rp i].sign⟩ :=
          congrArg (fun o => (⟨l[rp i].name, o, l[rp i].sign⟩ : Pt)) (hnone (rp i))
      _ = _ := by rw [hrpn i, this, e1]
  have himage : Finset.univ.image (fun i => l[lp i].name) = chd d.word := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_chd]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨l[lp i], List.mem_map_of_mem (htm (lp i)), hnone _, rfl⟩
    · rintro ⟨x, hx, hk, rfl⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, hj, -⟩ := htc p hp hk
      have hne : (Finset.univ.filter fun i : Fin l.length => l[i].name = p.2.name).Nonempty :=
        ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Pt.name hj⟩⟩
      obtain ⟨hm, hmin⟩ := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2,
        Finset.min'_le (s := Finset.univ.filter fun i : Fin l.length => l[i].name = p.2.name)
      have hmF :
          (Finset.univ.filter fun i : Fin l.length => l[i].name = p.2.name).min' hne ∈ F := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi e => ?_⟩
        exact absurd (hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, e.trans hm⟩)) (not_le.2 hi)
      obtain ⟨i, hi⟩ : ∃ i, lp i = _ := by
        rw [← Finset.mem_coe, ← F.range_orderEmbOfFin rfl] at hmF
        exact hmF
      exact ⟨i, (congrArg (fun m : Fin l.length => l[m].name) hi).trans hm⟩
  refine ⟨F.card, mk ht, mk hmono₂, fun i => l[lp i].name, fun i => σ l[lp i].name,
    fun i => l[lp i].sign, ⟨fun i => ?_, fun i => ?_, hninj, himage⟩,
    ⟨fun i => ?_, fun i => ?_, σ.injective.comp hninj, ?_⟩, fun i j => ?_, fun i j => ?_⟩
  · rw [(hsame i).1]; exact htm (lp i)
  · rw [(hsame i).1, ← (hsame i).2]; exact htm (rp i)
  · have := hget₂ (lp i)
    rwa [rename, hnone] at this
  · have := hget₂ (rp i)
    rwa [(hsame i).2, rename, hnone] at this
  · have hchd : ∀ w : List Pt, chd w = names (skel w) := fun _ => rfl
    rw [hchd d'.word, hσ, names_map_rename, ← hchd, ← himage, Finset.image_image]
    rfl
  · simp [mk, ht.lt_iff_lt, hmono₂.lt_iff_lt]
  · simp [mk, ht.lt_iff_lt, hmono₂.lt_iff_lt]

variable {A : Type*} [AddCommGroup A]

/-- The value of an invariant on a drawing, summed over the sets of numbers of its chords. -/
theorem IsChordData.value_eq (hc : d.IsChordData τ a s) {v : LongKnot → A}
    (hv : ∀ K K' : LongKnot, K.Isotopic K' → v K = v K') (L : Finset (Fin k) → LongKnot)
    (hL : ∀ J, d.IsLift (d.resolveOver (J.image a)) (L J)) :
    d.value v = (∏ i, (s i : ℤ)) • ∑ J : Finset (Fin k), (-1 : ℤ) ^ J.card • v (L J) := by
  classical
  have hpre : ∀ J : Finset (Fin k), (Finset.univ.filter fun i => a i ∈ J.image a) = J := fun J => by
    ext i; simp [hc.injective.eq_iff]
  rw [value_eq_of_isLift hv (fun J => L (Finset.univ.filter fun i => a i ∈ J)) fun J hJ => ?_,
    hc.chordSign_eq]
  · refine congrArg _ ?_
    rw [← hc.image_eq, Finset.powerset_image, Finset.sum_image
      (Finset.image_injective hc.injective).injOn, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hpre, Finset.card_image_of_injective _ hc.injective]
  · convert hL (Finset.univ.filter fun i => a i ∈ J) using 2
    rw [← hc.image_eq] at hJ
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hb => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hJ hb)
      exact ⟨i, hb, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi

/-- **Descending drawings with the same chord diagram have the same value.** -/
theorem value_descending {v : LongKnot → A}
    (hv : ∀ K K' : LongKnot, K.Isotopic K' → v K = v K') (d d' : Drawing)
    (h : IsDescending d.word) (h' : IsDescending d'.word)
    (hr : Renamed (skel d.word) (skel d'.word)) : d.value v = d'.value v := by
  classical
  obtain ⟨k, τ, τ', a, a', s, hc, hc', ho⟩ := exists_chordData d d' hr
  obtain ⟨M, η, p, z, hp, hz, hlift⟩ := exists_descendingLift h hc
  obtain ⟨M', η', q, z', hq, hz', hlift'⟩ := exists_descendingLift h' hc'
  have hiso := isotopic_of_descending hp hq hz hz' ho
  let ov : Finset (Fin k) → Fin k → Bool := fun J i => decide (i ∉ J)
  choose K hK using fun J => exists_isResolved hz.isSingularLong (ov J)
  choose K' hK' using fun J => exists_isResolved hz'.isSingularLong (ov J)
  have hov : ∀ {b : Fin k → ℕ}, Function.Injective b → ∀ J i,
      ov J i = decide (b i ∉ J.image b) := fun hb J i => by simp [ov, hb.eq_iff]
  have hsub : ∀ (e : Drawing) (b : Fin k → ℕ), Finset.univ.image b = chd e.word →
      ∀ J : Finset (Fin k), J.image b ⊆ chd e.word := fun e b he J =>
    he ▸ Finset.image_subset_image (Finset.subset_univ J)
  rw [hc.value_eq hv K fun J => hlift _ _ (hov hc.injective J) (hsub d a hc.image_eq J) _ (hK J),
    hc'.value_eq hv K' fun J =>
      hlift' _ _ (hov hc'.injective J) (hsub d' a' hc'.image_eq J) _ (hK' J)]
  refine congrArg _ (Finset.sum_congr rfl fun J _ => congrArg _ ?_)
  exact (apply_eq_of_isotopic hv hiso).2 M hz.isSingularLong (ov J) (K J) (K' J) (hK J) (hK' J)

end Drawing

end GaussWord
