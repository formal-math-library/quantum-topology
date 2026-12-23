/-
The colourings of a `gl₃` foam and of the foam of Khovanov that it becomes.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovColourSum
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovImage
import Canon.Lemmas.LinkPoly.FoamEvaluation.SinglePigment

/-!
# Colourings of `gl₃` foams and of Khovanov's foams

A colouring by three pigments gives a facet of thickness one a pigment and one of thickness two all
pigments but one.  These single pigments are a colouring of the foam without thicknesses, and every
such colouring arises from one of the `gl₃` foam.

## Main results

* `GlFoam.Colouring.thinColouringEquiv`: the correspondence of the colourings.
* `GlFoam.Colouring.eulerChar_pairSurface`: the surfaces of two colours.
-/

namespace GlFoam

open Triangulation LinkPoly.FoamEvaluation

variable {α : Type} [DecidableEq α] {F : Foam α}

namespace Foam

variable {T : ℕ} (e : Fin T ≃ {t // F.thinSign t ≠ 0})

/-- Three thin triangles meet at an edge exactly when it is a binding of thicknesses `1`, `1`,
`2`. -/
theorem isBinding_thinVertex_iff (h3 : ∀ f, F.thickness f ≤ 3) (s : Fin T × Fin 3) :
    IsBinding (F.thinVertex e) s ↔
      ∃ d, F.IsThinBinding d ∧ edge F.vertex d = edge F.vertex (thinSide e s) := by
  constructor
  · intro hs
    rcases thinVertex_cases e h3 s with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨⟨d, hd, h0, he⟩, -, -⟩
    · unfold IsBinding IsBoundary at *
      omega
    · unfold IsBinding Triangulation.IsRegular at *
      omega
    · rcases thinSign_of_thick h3 hd with h | h
      · exact ⟨d, ⟨hd, h⟩, he⟩
      · omega
  · rintro ⟨d, ⟨hd, h0, h1, h2⟩, he⟩
    unfold IsBinding
    rw [card_sidesAlong_thinVertex, ← sidesAlong_congr he, Finset.filter_true_of_mem]
    · exact hd.1
    · intro x hx
      rw [(sidesAlong_of_binding hd.1).2.2.2] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> omega

/-- Two thin triangles on one edge come from a regular edge or from a binding with a facet of
thickness three. -/
theorem cases_of_edge_eq (h3 : ∀ f, F.thickness f ≤ 3) {u u' : F.Side} (hne : u ≠ u')
    (he : edge F.vertex u' = edge F.vertex u) (hu : F.thinSign u.1 ≠ 0)
    (hu' : F.thinSign u'.1 ≠ 0) :
    (Triangulation.IsRegular F.vertex u ∧
      ¬ ∃ d, F.IsThinBinding d ∧ edge F.vertex d = edge F.vertex u) ∨
      (∃ d, IsThick F.vertex F.prev d ∧ F.thinSign d.1 = 0 ∧
        ((u = F.prev d ∧ u' = F.prev (F.prev d)) ∨ (u' = F.prev d ∧ u = F.prev (F.prev d))) ∧
          ¬ ∃ d, F.IsThinBinding d ∧ edge F.vertex d = edge F.vertex u) ∨
        ∃ d, F.IsThinBinding d ∧ edge F.vertex d = edge F.vertex u ∧
          (u = d ∨ u = F.prev d ∨ u = F.prev (F.prev d)) ∧
            (u' = d ∨ u' = F.prev d ∨ u' = F.prev (F.prev d)) := by
  have hle := F.sides_le u
  have h2 : 2 ≤ (sidesAlong F.vertex u).card := by
    rw [← Finset.card_pair hne]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_sidesAlong_self _
    · exact mem_sidesAlong.2 he
  rcases (by omega : (sidesAlong F.vertex u).card = 2 ∨ (sidesAlong F.vertex u).card = 3) with h | h
  · refine Or.inl ⟨h, ?_⟩
    rintro ⟨d, hd, hde⟩
    have hb := hd.1.1
    unfold IsBinding at hb
    rw [sidesAlong_congr hde] at hb
    omega
  · obtain ⟨d, ⟨hd, hde⟩, huniq⟩ := existsUnique_thick h
    have hmem : ∀ x : F.Side, edge F.vertex x = edge F.vertex u →
        x = d ∨ x = F.prev d ∨ x = F.prev (F.prev d) := fun x hx => by
      have := mem_sidesAlong.2 (hx.trans hde.symm)
      rw [(sidesAlong_of_binding hd.1).2.2.2] at this
      simpa using this
    rcases thinSign_of_thick h3 hd with h' | ⟨h0, h'⟩
    · exact Or.inr (Or.inr ⟨d, ⟨hd, h'⟩, hde, hmem u rfl, hmem u' he⟩)
    · refine Or.inr (Or.inl ⟨d, hd, h0, ?_, ?_⟩)
      · have n1 : u ≠ d := fun h => hu (h ▸ h0)
        have n2 : u' ≠ d := fun h => hu' (h ▸ h0)
        rcases (hmem u rfl).resolve_left n1 with h1 | h1 <;>
          rcases (hmem u' he).resolve_left n2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact absurd (h1.trans h2.symm) hne
      · rintro ⟨d', hd', hde'⟩
        obtain rfl := huniq d' ⟨hd'.1, hde'⟩
        have := hd'.2.1
        omega

end Foam

open Foam

namespace Colouring

variable {F : Foam ((ℝ × ℝ) × ℝ)} (c : Colouring 3 F)

/-- The pigments of a triangle from its single one. -/
theorem pigments_eq_of_thinSign (t : Fin F.numTriangles) :
    (F.thinSign t = 1 → c.pigments t = {c.thinColour t}) ∧
      (F.thinSign t = -1 → c.pigments t = {c.thinColour t}ᶜ) := by
  have hc : (c.pigments t).card = F.thickness (F.facet t) := c.2.1 _
  have key : ∀ A : Finset (Fin 3), (A.card = 1 → A = {singlePigment A}) ∧
      (A.card = 2 → A = {singlePigment A}ᶜ) := by decide
  unfold thinSign
  constructor
  · intro h
    refine (key _).1 ?_
    split_ifs at h <;> omega
  · intro h
    refine (key _).2 ?_
    split_ifs at h
    omega

/-- The single pigments are a colouring of the foam without thicknesses. -/
theorem isColouring_thinColour (h3 : ∀ f, F.thickness f ≤ 3) {T : ℕ}
    (e : Fin T ≃ {t // F.thinSign t ≠ 0}) :
    KhovanovFoam.IsColouring (F.thinVertex e) fun t => c.thinColour (e t).1 := by
  intro s s' hne he
  rw [isBinding_thinVertex_iff e h3]
  have hne' : thinSide e s ≠ thinSide e s' := fun h => hne (thinSide_injective e h)
  rw [edge_thinVertex, edge_thinVertex] at he
  change (_ → c.thinColour (thinSide e s').1 = c.thinColour (thinSide e s).1) ∧
    (_ → c.thinColour (thinSide e s').1 ≠ c.thinColour (thinSide e s).1)
  have h1 : ∀ A B : Finset (Fin 3), Disjoint A B → A ≠ ∅ → B ≠ ∅ → A ∪ B = Finset.univ →
      singlePigment A = singlePigment B := by decide
  have h2 : ∀ A B : Finset (Fin 3), Disjoint A B → A.card = 1 → B.card = 1 →
      singlePigment (A ∪ B) ≠ singlePigment A ∧ singlePigment (A ∪ B) ≠ singlePigment B ∧
        singlePigment A ≠ singlePigment B := by decide
  rcases cases_of_edge_eq h3 hne' he (thinSign_thinSide e s) (thinSign_thinSide e s') with
    ⟨hr, hn⟩ | ⟨d, hd, h0, hu, hn⟩ | ⟨d, hd, hde, hu, hu'⟩
  · exact ⟨fun _ => congrArg singlePigment (c.pigments_eq_of_regular hr he), fun h => absurd h hn⟩
  · refine ⟨fun _ => ?_, fun h => absurd h hn⟩
    have hcard : (c.pigments d.1).card = 3 := by
      rw [show (c.pigments d.1).card = F.thickness (F.facet d.1) from c.2.1 _]
      have := h3 (F.facet d.1)
      have := F.thickness_pos (F.facet d.1)
      unfold thinSign at h0
      split_ifs at h0 <;> omega
    have hA : ∀ t, c.pigments t ≠ ∅ := fun t h => by
      have h' : (c.pigments t).card = F.thickness (F.facet t) := c.2.1 _
      rw [h, Finset.card_empty] at h'
      exact (F.thickness_pos (F.facet t)).ne h'
    have := h1 _ _ (c.disjoint_pigments_thin hd) (hA _) (hA _)
      ((c.2.2 d hd).trans (Finset.eq_univ_of_card _ hcard))
    rcases hu with ⟨hu, hu'⟩ | ⟨hu', hu⟩ <;> rw [hu, hu']
    · exact this.symm
    · exact this
  · refine ⟨fun hr => ?_, fun _ => ?_⟩
    · have hb := (isBinding_thinVertex_iff e h3 s).2 ⟨d, hd, hde⟩
      unfold IsBinding Triangulation.IsRegular at *
      omega
    · have hcard : ∀ t, F.thinSign t = 1 → (c.pigments t).card = 1 := fun t ht => by
        rw [(c.pigments_eq_of_thinSign t).1 ht, Finset.card_singleton]
      have := h2 _ _ (c.disjoint_pigments_thin hd.1) (hcard _ hd.2.2.1) (hcard _ hd.2.2.2)
      have hD : c.pigments (F.prev d).1 ∪ c.pigments (F.prev (F.prev d)).1 = c.pigments d.1 :=
        c.2.2 d hd.1
      rw [hD] at this
      obtain ⟨a1, a2, a3⟩ := this
      unfold thinColour
      rcases hu with hu | hu | hu <;> rcases hu' with hu' | hu' | hu' <;> rw [hu, hu'] <;>
        first
          | exact absurd (hu.trans hu'.symm) hne'
          | assumption
          | (apply Ne.symm; assumption)

variable {T : ℕ} (e : Fin T ≃ {t // F.thinSign t ≠ 0})

/-- The pigments of a triangle that belong to single pigments of the thin triangles. -/
noncomputable def pigmentsOfSingle (k : Fin T → Fin 3) (t : Fin F.numTriangles) : Finset (Fin 3) :=
  if h : F.thinSign t = 0 then Finset.univ
  else if F.thinSign t = 1 then {k (e.symm ⟨t, h⟩)} else {k (e.symm ⟨t, h⟩)}ᶜ

theorem pigmentsOfSingle_thinSide (k : Fin T → Fin 3) (s : Fin T × Fin 3) :
    pigmentsOfSingle e k (thinSide e s).1 =
      if F.thinSign (thinSide e s).1 = 1 then {k s.1} else {k s.1}ᶜ := by
  have h : e.symm ⟨(thinSide e s).1, thinSign_thinSide e s⟩ = s.1 := e.symm_apply_apply s.1
  rw [pigmentsOfSingle, dif_neg (thinSign_thinSide e s), h]

/-- The number of these pigments is the thickness. -/
theorem card_pigmentsOfSingle (h3 : ∀ f, F.thickness f ≤ 3) (k : Fin T → Fin 3)
    (t : Fin F.numTriangles) : (pigmentsOfSingle e k t).card = F.thickness (F.facet t) := by
  have h0 := F.thickness_pos (F.facet t)
  have h3 := h3 (F.facet t)
  unfold pigmentsOfSingle
  split_ifs with h1 h2 <;> unfold thinSign at * <;> split_ifs at * <;>
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton, Finset.card_compl] <;>
    omega

/-- The pigments agree across a regular edge. -/
theorem pigmentsOfSingle_of_regular (h3 : ∀ f, F.thickness f ≤ 3) {k : Fin T → Fin 3}
    (hk : KhovanovFoam.IsColouring (F.thinVertex e) k) {u u' : F.Side}
    (hr : Triangulation.IsRegular F.vertex u) (he : edge F.vertex u' = edge F.vertex u) :
    pigmentsOfSingle e k u'.1 = pigmentsOfSingle e k u.1 := by
  have hs := thinSign_of_regular hr he
  by_cases h0 : F.thinSign u.1 = 0
  · rw [pigmentsOfSingle, pigmentsOfSingle, dif_pos h0, dif_pos (hs.trans h0)]
  obtain ⟨s, rfl⟩ := exists_thinSide e h0
  obtain ⟨s', rfl⟩ := exists_thinSide e (hs ▸ h0 : F.thinSign u'.1 ≠ 0)
  rw [pigmentsOfSingle_thinSide, pigmentsOfSingle_thinSide, hs]
  by_cases hne : s = s'
  · rw [hne]
  have hr' : Triangulation.IsRegular (F.thinVertex e) s := by
    rcases thinVertex_cases e h3 s with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨⟨d, hd, -, hde⟩, -, -⟩
    · unfold IsBoundary Triangulation.IsRegular at *
      omega
    · exact h
    · have hb := hd.1
      unfold IsBinding Triangulation.IsRegular at *
      rw [sidesAlong_congr hde] at hb
      omega
  rw [(hk s s' hne (by rw [edge_thinVertex, edge_thinVertex, he])).1 hr']

/-- At a binding the pigments of the thick facet are those of the two thin ones. -/
theorem pigmentsOfSingle_of_thick (h3 : ∀ f, F.thickness f ≤ 3) {k : Fin T → Fin 3}
    (hk : KhovanovFoam.IsColouring (F.thinVertex e) k) {d : F.Side}
    (hd : IsThick F.vertex F.prev d) :
    pigmentsOfSingle e k (F.prev d).1 ∪ pigmentsOfSingle e k (F.prev (F.prev d)).1 =
      pigmentsOfSingle e k d.1 := by
  obtain ⟨n1, n2, n3, -⟩ := sidesAlong_of_binding hd.1
  have e1 := edge_prev hd.1
  have e2 := (edge_prev (isBinding_prev hd.1)).trans e1
  rcases thinSign_of_thick h3 hd with h | ⟨h0, h⟩
  · obtain ⟨a, ha⟩ := exists_thinSide e (s := d) (by omega)
    obtain ⟨b, hb⟩ := exists_thinSide e (s := F.prev d) (by omega)
    obtain ⟨c, hc⟩ := exists_thinSide e (s := F.prev (F.prev d)) (by omega)
    have hbind : ∀ x : Fin T × Fin 3, edge F.vertex (thinSide e x) = edge F.vertex d →
        IsBinding (F.thinVertex e) x := fun x hx =>
      (isBinding_thinVertex_iff e h3 x).2 ⟨d, ⟨hd, h⟩, hx.symm⟩
    have hab := (hk a b (fun e => n1 (by rw [← hb, ← ha, e])) (by
      rw [edge_thinVertex, edge_thinVertex, ha, hb, e1])).2 (hbind a (by rw [ha]))
    have hac := (hk a c (fun e => n2 (by rw [← hc, ← ha, e])) (by
      rw [edge_thinVertex, edge_thinVertex, ha, hc, e2])).2 (hbind a (by rw [ha]))
    have hbc := (hk b c (fun e => n3 (by rw [← hc, ← hb, e])) (by
      rw [edge_thinVertex, edge_thinVertex, hb, hc, e1, e2])).2 (hbind b (by rw [hb, e1]))
    rw [← hc, ← hb, ← ha, pigmentsOfSingle_thinSide, pigmentsOfSingle_thinSide,
      pigmentsOfSingle_thinSide, ha, hb, hc, if_pos h.2.1, if_pos h.2.2, if_neg (by omega)]
    have key : ∀ x y z : Fin 3, y ≠ x → z ≠ x → z ≠ y → ({y} ∪ {z} : Finset (Fin 3)) = {x}ᶜ := by
      decide
    exact key _ _ _ hab hac hbc
  · obtain ⟨b, hb⟩ := exists_thinSide e (s := F.prev d) (by omega)
    obtain ⟨c, hc⟩ := exists_thinSide e (s := F.prev (F.prev d)) (by omega)
    have hreg : Triangulation.IsRegular (F.thinVertex e) b := by
      rcases thinVertex_cases e h3 b with ⟨h', -⟩ | ⟨-, h', -⟩ | ⟨⟨d', hd', h0', hde⟩, -, -⟩
      · have hbd := isBinding_prev hd.1
        rw [hb] at h'
        unfold IsBoundary IsBinding at *
        omega
      · exact h'
      · obtain ⟨x, -, hx⟩ := existsUnique_thick hd.1
        obtain rfl : d = d' := (hx d ⟨hd, rfl⟩).trans
          (hx d' ⟨hd', by rw [hde, hb, e1]⟩).symm
        omega
    have hbc := (hk b c (fun e => n3 (by rw [← hc, ← hb, e])) (by
      rw [edge_thinVertex, edge_thinVertex, hb, hc, e1, e2])).1 hreg
    have hd0 : pigmentsOfSingle e k d.1 = Finset.univ := dif_pos h0
    rw [hd0, ← hc, ← hb, pigmentsOfSingle_thinSide, pigmentsOfSingle_thinSide, hb, hc, hbc]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1, if_neg (by omega), Finset.union_compl]
    · rw [if_neg (by omega), if_pos h2, Finset.union_comm, Finset.union_compl]

/-- **The colourings of a foam** with thicknesses at most three by three pigments are those of the
foam of Khovanov that it becomes. -/
noncomputable def thinColouringEquiv (h3 : ∀ f, F.thickness f ≤ 3) :
    Colouring 3 F ≃ {k // KhovanovFoam.IsColouring (F.thinVertex e) k} where
  toFun c := ⟨fun t => c.thinColour (e t).1, c.isColouring_thinColour h3 e⟩
  invFun k := ⟨Quot.lift (pigmentsOfSingle e k.1) fun t t' ⟨_, i, j, he, hr⟩ =>
      (pigmentsOfSingle_of_regular e h3 k.2 (u := (t, i)) (u' := (t', j)) hr he.symm).symm,
    fun f => by induction f using Quot.ind with | _ t => exact card_pigmentsOfSingle e h3 k.1 t,
    fun _ hs => pigmentsOfSingle_of_thick e h3 k.2 hs⟩
  left_inv c := by
    refine Subtype.ext (funext fun f => ?_)
    induction f using Quot.ind with | _ t => ?_
    show pigmentsOfSingle e (fun t => c.thinColour (e t).1) t = c.pigments t
    unfold pigmentsOfSingle
    split_ifs with h0 h1
    · refine (Finset.eq_univ_of_card _ ?_).symm
      rw [show (c.pigments t).card = F.thickness (F.facet t) from c.2.1 _,
        ← card_pigmentsOfSingle e h3 (fun _ => 0) t, pigmentsOfSingle, dif_pos h0]
      rfl
    · beta_reduce
      rw [e.apply_symm_apply]
      exact ((c.pigments_eq_of_thinSign t).1 h1).symm
    · beta_reduce
      rw [e.apply_symm_apply]
      refine ((c.pigments_eq_of_thinSign t).2 ?_).symm
      unfold thinSign at h0 h1 ⊢
      split_ifs at h0 h1 ⊢ <;> simp_all
  right_inv k := by
    refine Subtype.ext (funext fun t => ?_)
    show singlePigment (pigmentsOfSingle e k.1 (e t).1) = k.1 t
    have key : ∀ x : Fin 3, singlePigment {x} = x ∧ singlePigment {x}ᶜ = x := by decide
    have h : e.symm ⟨(e t).1, (e t).2⟩ = t := e.symm_apply_apply t
    rw [pigmentsOfSingle, dif_neg (e t).2, h]
    split_ifs
    · exact (key _).1
    · exact (key _).2

end Colouring

/-- The Euler characteristic of some thin triangles. -/
theorem Foam.eulerChar_thinVertex {T : ℕ} (e : Fin T ≃ {t // F.thinSign t ≠ 0})
    (A : Finset (Fin T)) :
    eulerChar (F.thinVertex e) A = eulerChar F.vertex (A.image fun t => (e t).1) := by
  have hinj : Function.Injective fun t => (e t).1 := Subtype.val_injective.comp e.injective
  have h1 : ((A ×ˢ Finset.univ).image fun s => tail (F.thinVertex e) s) =
      ((A.image fun t => (e t).1) ×ˢ Finset.univ).image fun s => tail F.vertex s := by
    choose σ hσ using exists_perm_thinVertex e
    ext v
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists, tail]
    constructor
    · rintro ⟨t, k, ht, rfl⟩
      exact ⟨(e t).1, σ t k, ⟨t, ht, rfl⟩, by rw [hσ]; rfl⟩
    · rintro ⟨_, k, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, (σ t).symm k, ht, by rw [hσ]; simp⟩
  have h2 : ((A ×ˢ Finset.univ).image fun s => edge (F.thinVertex e) s) =
      ((A.image fun t => (e t).1) ×ˢ Finset.univ).image fun s => edge F.vertex s := by
    ext v
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨thinSide e s, ⟨s.1, hs, rfl⟩, (edge_thinVertex e s).symm⟩
    · rintro ⟨u, ⟨t, ht, htu⟩, rfl⟩
      obtain ⟨s, rfl⟩ := exists_thinSide e (s := u) (htu ▸ (e t).2)
      obtain rfl : t = s.1 := hinj htu
      exact ⟨s, ht, edge_thinVertex e s⟩
  rw [eulerChar, eulerChar, h1, h2, Finset.card_image_of_injective _ hinj]

namespace Colouring

/-- The surface of two single pigments is the bichrome surface. -/
theorem eulerChar_pairSurface {F : Foam ((ℝ × ℝ) × ℝ)} (c : Colouring 3 F) {T : ℕ}
    (e : Fin T ≃ {t // F.thinSign t ≠ 0}) {i j : Fin 3} (hij : i ≠ j) :
    eulerChar (F.thinVertex e)
        (KhovanovFoam.pairSurface (fun t => c.thinColour (e t).1) i j) =
      eulerChar F.vertex (c.bichrome i j) := by
  rw [eulerChar_thinVertex]
  congr 1
  have key : ∀ (A : Finset (Fin 3)) (i j : Fin 3), i ≠ j → A ≠ ∅ → A ≠ Finset.univ →
      ((singlePigment A = i ∨ singlePigment A = j) ↔ ¬ (i ∈ A ↔ j ∈ A)) := by decide
  ext t
  simp only [KhovanovFoam.pairSurface, bichrome, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := (thinSign_ne_zero_iff c _).1 (e t).2
    exact (key _ i j hij h1 h2).1 ht
  · intro ht
    have hA : c.pigments t ≠ ∅ ∧ c.pigments t ≠ Finset.univ :=
      ⟨fun h => ht (by simp [h]), fun h => ht (by simp [h])⟩
    refine ⟨e.symm ⟨t, (thinSign_ne_zero_iff c t).2 hA⟩, ?_, by simp⟩
    rw [e.apply_symm_apply]
    exact (key _ i j hij hA.1 hA.2).2 ht

end Colouring

end GlFoam
