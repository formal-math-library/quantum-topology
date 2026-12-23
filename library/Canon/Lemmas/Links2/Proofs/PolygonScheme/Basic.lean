/-
Polygons glued with shifts in the proofs, and the official polygonal presentations with voltages.
-/
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Separated
import Canon.Published2.PolygonalPresentation

/-!
# Polygons glued with shifts

The schemes `Canon.PolygonScheme` of the proofs are families of polygons with signed letters on
their sides and an element of a group for each letter.  Those whose polygons all have sides are the
official polygonal presentations with voltages, `Published2.VoltagePresentation`.

The realisation of a scheme glues only sides with inverse signed letters, and the official derived
surface also glues sides with the same signed letter.  The two spaces agree exactly for the schemes
in which a signed letter that is on two sides has its inverse on a side.

## Main definitions and results

* `Published2.Links.PolygonScheme.equiv`: the schemes.
* `Published2.Links.PolygonScheme.weight_eq_sideVoltage`: the shifts through the sides.
* `Published2.Links.PolygonScheme.glue_derived_iff`: the gluing relations.
* `Published2.Links.PolygonScheme.isHomeomorph_toDerived_iff`: the realisations.
-/

noncomputable section

open Set Metric Canon

namespace Published2.Links.PolygonScheme

variable {ι α G : Type*} [Group G] {P : Canon.PolygonScheme ι α G}

/-- The official polygonal presentation with voltages of a scheme whose polygons have sides. -/
def toVoltage (P : Canon.PolygonScheme ι α G) (h : ∀ i, P.word i ≠ []) :
    VoltagePresentation ι α G :=
  ⟨⟨P.word, h⟩, P.shift⟩

/-- **Schemes of polygons are official presentations with voltages**: the schemes of the proofs
whose polygons all have sides are the official polygonal presentations with voltages. -/
def equiv : {P : Canon.PolygonScheme ι α G // ∀ i, P.word i ≠ []} ≃ VoltagePresentation ι α G where
  toFun P := toVoltage P.1 P.2
  invFun S := ⟨⟨S.word, S.voltage⟩, S.word_ne_nil⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (h : ∀ i, P.word i ≠ [])

/-- **The change of sheet through a side is the official voltage of its signed letter.** -/
theorem weight_eq_sideVoltage (a : α × Bool) : P.weight a = (toVoltage P h).sideVoltage a := rfl

/-- The sides of the official derived presentation are sides of the scheme on the sheets. -/
theorem exists_isSide (s : (toVoltage P h).derived.Side) :
    ∃ a, P.IsSide s.1.1 s.2 a ∧
      s.label = ((a.1, if a.2 then s.1.2 else s.1.2 * P.weight a), a.2) ∧
      ∀ t, s.point t = ⟨s.1, polygonPoint (P.word s.1.1).length (s.2 + t)⟩ := by
  have hs : (s.2 : ℕ) < (P.word s.1.1).length := s.2.2.trans_eq (List.length_map _)
  refine ⟨(P.word s.1.1)[s.2], List.getElem?_eq_getElem hs, List.getElem_map _, fun t => ?_⟩
  simp only [PolygonalPresentation.Side.point, polygonPoint, VoltagePresentation.derived,
    List.length_map]
  rfl

/-- Every side of the scheme on a sheet is one of the official derived presentation. -/
theorem exists_side {i : ι} {k : ℕ} {a : α × Bool} (hk : P.IsSide i k a) (g : G) :
    ∃ s : (toVoltage P h).derived.Side,
      s.label = ((a.1, if a.2 then g else g * P.weight a), a.2) ∧
      ∀ t, s.point t = ⟨(i, g), polygonPoint (P.word i).length (k + t)⟩ := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨b, hb, hl, hp⟩ := exists_isSide h ⟨(i, g), ⟨k, hlt.trans_eq (List.length_map _).symm⟩⟩
  obtain rfl : a = b := Option.some_injective _ (hk.symm.trans hb)
  exact ⟨_, hl, hp⟩

/-- **The gluing relations**: the official derived presentation glues the pairs of points that the
scheme glues, on sides with inverse signed letters, and besides the corresponding points of sides
with the same signed letter on one sheet. -/
theorem glue_derived_iff {x y : Σ _ : ι × G, closedBall (0 : ℂ) 1} :
    (toVoltage P h).derived.Glue x y ↔ P.Glue ⟨x.1.swap, x.2⟩ ⟨y.1.swap, y.2⟩ ∨
      ∃ g i j k l a, ∃ t ∈ Icc (0 : ℝ) 1, P.IsSide i k a ∧ P.IsSide j l a ∧
        x = ⟨(i, g), polygonPoint (P.word i).length (k + t)⟩ ∧
        y = ⟨(j, g), polygonPoint (P.word j).length (l + t)⟩ := by
  constructor
  · rintro (⟨⟨⟨i, g⟩, k⟩, ⟨⟨j, g'⟩, l⟩, hs, t, ht⟩ | ⟨⟨⟨i, g⟩, k⟩, ⟨⟨j, g'⟩, l⟩, hs, t, ht⟩) <;>
      obtain ⟨⟨a, u⟩, ha, hk, hp⟩ := exists_isSide h ⟨(i, g), k⟩ <;>
      obtain ⟨⟨b, v⟩, hb, hl, hq⟩ := exists_isSide h ⟨(j, g'), l⟩ <;>
      rw [hk, hl] at hs <;>
      simp only [Prod.mk.injEq] at hs <;>
      obtain ⟨⟨rfl, hg⟩, rfl⟩ := hs
    · obtain rfl : g = g' := by
        cases u <;> simpa using hg
      exact .inr ⟨g, i, j, k, l, (a, u), t, ht, ha, hb, hp t, hq t⟩
    · obtain rfl : g * P.weight (a, !v) = g' := by
        cases v
        · simpa [Canon.PolygonScheme.weight, eq_mul_inv_iff_mul_eq] using hg
        · simpa [Canon.PolygonScheme.weight, eq_comm] using hg
      refine .inl ⟨g, i, j, k, l, (a, !v), t, ha, ?_, ht, ?_, ?_⟩
      · rwa [flipSide, Bool.not_not]
      · rw [hp]
        rfl
      · rw [hq]
        rfl
  · rintro (⟨g, i, j, k, l, a, t, hk, hl, ht, hx, hy⟩ | ⟨g, i, j, k, l, a, t, ht, hk, hl, rfl, rfl⟩)
    · let e : (Σ _ : G × ι, closedBall (0 : ℂ) 1) → Σ _ : ι × G, closedBall (0 : ℂ) 1 :=
        fun z => ⟨z.1.swap, z.2⟩
      obtain rfl : x = ⟨(i, g), _⟩ := congrArg e hx
      obtain rfl : y = ⟨(j, g * P.weight a), _⟩ := congrArg e hy
      obtain ⟨s, hs, hp⟩ := exists_side h hk g
      obtain ⟨s', hs', hp'⟩ := exists_side h hl (g * P.weight a)
      rw [← hp, ← hp']
      refine .inverse s s' ?_ t ht
      rw [hs, hs']
      obtain ⟨a, _ | _⟩ := a <;> simp [flipSide, Canon.PolygonScheme.weight]
    · obtain ⟨s, hs, hp⟩ := exists_side h hk g
      obtain ⟨s', hs', hp'⟩ := exists_side h hl g
      rw [← hp, ← hp']
      exact .same s s' (hs.trans hs'.symm) t ht

/-- A scheme **glues its repeated sides** if the inverse of a signed letter that is on two different
sides is on a side too: all sides with the letter are then glued to that one. -/
def GluesRepeats (P : Canon.PolygonScheme ι α G) : Prop :=
  ∀ ⦃i j k l a⦄, P.IsSide i k a → P.IsSide j l a →
    (i = j ∧ k = l) ∨ ∃ i' k', P.IsSide i' k' (flipSide a)

/-- The natural map from the realisation of a scheme to the official derived surface: it is the
identity of the polygons on the sheets. -/
def toDerived : P.Realisation → (toVoltage P h).derived.Realisation :=
  Quot.map (fun x => ⟨x.1.swap, x.2⟩) fun _ _ hxy => (glue_derived_iff h).2 (.inl hxy)

/-- The midpoint of a side of a polygon lies on no other side. -/
theorem eq_of_polygonPoint_half {n k k' : ℕ} (hk : k < n) (hk' : k' < n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (he : polygonPoint n (k + 1 / 2) = polygonPoint n (k' + t)) :
    k = k' := by
  obtain ⟨m, hm⟩ := (polygonPoint_eq_polygonPoint_iff (by omega)).1 he
  have h1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have h2 : (k' : ℝ) + 1 ≤ n := by exact_mod_cast hk'
  have h3 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h4 : (0 : ℝ) ≤ k' := k'.cast_nonneg
  obtain rfl : m = 0 := by
    by_contra hm0
    rcases lt_or_gt_of_ne hm0 with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [ht.2]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hgt
      nlinarith [ht.1]
  have h5 : ((k : ℤ) : ℝ) < ((k' : ℤ) : ℝ) + 1 := by
    push_cast at hm ⊢
    linarith [ht.2]
  have h6 : ((k' : ℤ) : ℝ) < ((k : ℤ) : ℝ) + 1 := by
    push_cast at hm ⊢
    linarith [ht.1]
  norm_cast at h5 h6
  omega

/-- If the inverse of the signed letter of a side is on no side, then the midpoint of the side is
glued to no other point. -/
theorem not_glue_half {i : ι} {k : ℕ} {a : α × Bool} (hk : P.IsSide i k a)
    (ha : ∀ i' k', ¬ P.IsSide i' k' (flipSide a)) (g : G) (x : Σ _ : G × ι, closedBall (0 : ℂ) 1) :
    ¬ P.Glue ⟨(g, i), polygonPoint (P.word i).length (k + 1 / 2)⟩ x ∧
      ¬ P.Glue x ⟨(g, i), polygonPoint (P.word i).length (k + 1 / 2)⟩ := by
  have hlt : ∀ {j l b}, P.IsSide j l b → l < (P.word j).length := fun hj =>
    (List.getElem?_eq_some_iff.1 hj).choose
  have key : ∀ {g' : G} {i' : ι} {k' : ℕ} {b : α × Bool} {s : ℝ}, P.IsSide i' k' b →
      s ∈ Icc (0 : ℝ) 1 → (⟨(g, i), polygonPoint (P.word i).length (k + 1 / 2)⟩ :
        Σ _ : G × ι, closedBall (0 : ℂ) 1) = ⟨(g', i'), polygonPoint (P.word i').length (k' + s)⟩ →
      a = b := fun {g' i' k' b s} hk' hs hx => by
    obtain rfl : i = i' := congrArg (fun x => x.1.2) hx
    obtain rfl := eq_of_polygonPoint_half (hlt hk) (hlt hk') hs
      (congrArg (fun x : Σ _ : G × ι, closedBall (0 : ℂ) 1 => x.2) hx)
    exact Option.some_injective _ (hk.symm.trans hk')
  constructor
  · rintro ⟨g', i', j, k', l, b, s, hk', hl, hs, hx, -⟩
    exact ha _ _ (key hk' hs hx ▸ hl)
  · rintro ⟨g', j, i', l, k', b, s, hl, hk', hs, -, hx⟩
    refine ha j l ?_
    rwa [key hk' ⟨by linarith [hs.2], by linarith [hs.1]⟩ hx, flipSide_flipSide]

/-- **The realisation of a scheme is the official derived surface** exactly when the scheme glues
its repeated sides. -/
theorem isHomeomorph_toDerived_iff : IsHomeomorph (toDerived h) ↔ GluesRepeats P := by
  constructor
  · intro hT i j k l a hk hl
    by_contra! hne
    obtain ⟨s, hs, hp⟩ := exists_side h hk 1
    obtain ⟨s', hs', hp'⟩ := exists_side h hl 1
    have h1 : P.pt 1 i (polygonPoint (P.word i).length (k + 1 / 2)) =
        P.pt 1 j (polygonPoint (P.word j).length (l + 1 / 2)) := hT.injective <| by
      have := PolygonalPresentation.Glue.same s s' (hs.trans hs'.symm) (1 / 2) (by norm_num)
      rw [hp, hp'] at this
      exact Quot.sound this
    let F : P.Realisation → Prop := Quot.lift
      (fun x => x = ⟨(1, i), polygonPoint (P.word i).length (k + 1 / 2)⟩) fun x y hxy =>
        propext ⟨fun hx => ((not_glue_half hk hne.2 1 y).1 (hx ▸ hxy)).elim,
          fun hy => ((not_glue_half hk hne.2 1 x).2 (hy ▸ hxy)).elim⟩
    have h2 : F (P.pt 1 j (polygonPoint (P.word j).length (l + 1 / 2))) := h1 ▸ rfl
    obtain rfl : j = i := congrArg (fun x => x.1.2) h2
    exact hne.1 rfl (eq_of_polygonPoint_half (List.getElem?_eq_some_iff.1 hk).choose
      (List.getElem?_eq_some_iff.1 hl).choose (by norm_num)
      (congrArg (fun x : Σ _ : G × ι, closedBall (0 : ℂ) 1 => x.2) h2).symm)
  · intro hP
    let e : P.Realisation ≃ₜ (toVoltage P h).derived.Realisation :=
      { toFun := toDerived h
        invFun := Quot.lift (fun x => P.pt x.1.2 x.1.1 x.2) fun x y hxy => by
          obtain hxy | ⟨g, i, j, k, l, a, t, ht, hk, hl, rfl, rfl⟩ := (glue_derived_iff h).1 hxy
          · exact Quot.sound hxy
          · obtain ⟨rfl, rfl⟩ | ⟨i', k', hk'⟩ := hP hk hl
            · rfl
            · exact (P.pt_eq_of_isSide hk hk' ht g).trans (P.pt_eq_of_isSide hl hk' ht g).symm
        left_inv := fun x => by
          obtain ⟨g, i, z, rfl⟩ := P.exists_pt_eq x
          rfl
        right_inv := fun x => by
          induction x using Quot.ind with
          | mk x => rfl
        continuous_toFun := P.continuous_iff.2 fun g i => continuous_quot_mk.comp
          (continuous_sigmaMk (σ := fun _ : ι × G => closedBall (0 : ℂ) 1) (i := (i, g)))
        continuous_invFun := continuous_quot_lift _
          (continuous_sigma fun x => P.continuous_pt x.2 x.1) }
    exact e.isHomeomorph

end Published2.Links.PolygonScheme
