/-
The parity of the positive circles of two pigments.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeSign

/-!
# The parity of the positive circles

In a closed coloured foam let some triangles of the surface of a pigment `i` be selected so that
the selection ends exactly at the positive circles of `i` and `j`.  Then its Euler characteristic
has the parity of the number of these circles.

The surface of `j` cuts space into regions with heights, one more on the side to which the surface
is oriented.  The triangles with an odd height on their lower side are such a selection, so the
sign of a coloured foam can be read off Euler characteristics.

* `GlFoam.Foam.IsUnitCycle.iff_of_vertex`: a property that is kept across the edges at a vertex.
* `GlFoam.Colouring.eulerChar_emod_two_of_positive`: the parity for a selection.
* `GlFoam.Colouring.IsLowerHeight`: heights on the lower sides of the triangles, with
  `GlFoam.Colouring.IsLowerHeight.eulerChar_odd_emod_two`.
-/

namespace GlFoam

open Triangulation LinkPoly.FoamEvaluation

variable {α : Type} [DecidableEq α] {F : Foam α}

/-- A property of the triangles of the surface of a unit cycle that is kept across the edges at a
vertex is shared by all of them that have the vertex. -/
theorem Foam.IsUnitCycle.iff_of_vertex (hF : F.IsClosed) {w : Fin F.numTriangles → ℤ}
    (hw : F.IsUnitCycle w) (P : Fin F.numTriangles → Prop) {v : α}
    (hP : ∀ r r' : F.Side, edge F.vertex r' = edge F.vertex r → v ∈ edge F.vertex r →
      w r.1 ≠ 0 → w r'.1 ≠ 0 → (P r.1 ↔ P r'.1))
    {t t' : Fin F.numTriangles} {k k' : Fin 3} (ht : w t ≠ 0) (ht' : w t' ≠ 0)
    (hv : F.vertex t k = v) (hv' : F.vertex t' k' = v) : P t ↔ P t' := by
  let q := Foam.IsUnitCycle.orientedVertex F w
  have corner : ∀ (t : Fin F.numTriangles) (k : Fin 3) (ht : w t ≠ 0), F.vertex t k = v →
      q ⟨t, ht⟩ (if 0 < w t then k else -k) = v := fun t k ht hv => by
    simp only [q, Foam.IsUnitCycle.orientedVertex]
    split_ifs <;> simp [hv]
  have key : ∀ x y : {t // w t ≠ 0} × Fin 3, CornerAdj q x y → q x.1 x.2 = v →
      (P x.1.1 ↔ P y.1.1) := by
    intro x y hxy hx
    have side : ∀ (z : {t // w t ≠ 0} × Fin 3) (u : α),
        q z.1 (z.2 + 1) = u ∨ q z.1 (z.2 + 2) = u →
        ∃ r : F.Side, r.1 = z.1.1 ∧ edge F.vertex r = s(q z.1 z.2, u) := by
      rintro ⟨t, k⟩ u (rfl | rfl)
      · refine ⟨Foam.IsUnitCycle.underlyingSide F w (t, k), rfl, ?_⟩
        rw [Foam.edge_eq_dir w]
        exact congrArg (fun z : α × α => s(z.1, z.2))
          (Foam.IsUnitCycle.triSide_orientedVertex (t, k)).symm
      · refine ⟨Foam.IsUnitCycle.underlyingSide F w (t, k + 2), rfl, ?_⟩
        rw [Foam.edge_eq_dir w]
        refine (congrArg (fun z : α × α => s(z.1, z.2))
          (Foam.IsUnitCycle.triSide_orientedVertex (t, k + 2)).symm).trans ?_
        simp [triSide, q, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, Sym2.eq_swap]
    obtain ⟨u, h1, h2⟩ : ∃ u, (q x.1 (x.2 + 1) = u ∨ q x.1 (x.2 + 2) = u) ∧
        (q y.1 (y.2 + 1) = u ∨ q y.1 (y.2 + 2) = u) := by
      rcases hxy.2 with h | h | h | h
      exacts [⟨_, Or.inl rfl, Or.inl h.symm⟩, ⟨_, Or.inl rfl, Or.inr h.symm⟩,
        ⟨_, Or.inr rfl, Or.inl h.symm⟩, ⟨_, Or.inr rfl, Or.inr h.symm⟩]
    obtain ⟨r, hr1, hr⟩ := side x u h1
    obtain ⟨r', hr1', hr'⟩ := side y u h2
    rw [← hxy.1] at hr'
    have := hP r r' (hr'.trans hr.symm) (by rw [hr, hx]; exact Sym2.mem_mk_left _ _)
      (by rw [hr1]; exact x.1.2) (by rw [hr1']; exact y.1.2)
    rwa [hr1, hr1'] at this
  have iff : ∀ {x y}, Relation.EqvGen (CornerAdj q) x y → q x.1 x.2 = v →
      (P x.1.1 ↔ P y.1.1) := by
    intro x y h
    induction h with
    | rel x y h => exact key x y h
    | refl x => exact fun _ => Iff.rfl
    | symm x y h ih => exact fun hy => (ih ((start_eq_of_eqvGen_cornerAdj h).symm.trans hy)).symm
    | trans x y z h1 _ ih1 ih2 =>
      exact fun hx => (ih1 hx).trans (ih2 ((start_eq_of_eqvGen_cornerAdj h1).trans hx))
  exact iff (Foam.IsUnitCycle.link_connected hF hw (⟨t, ht⟩, _) (⟨t', ht'⟩, _)
    ((corner t k ht hv).trans (corner t' k' ht' hv').symm)) (corner t k ht hv)

namespace Colouring

variable {N : ℕ} (c : Colouring N F) {i j : Fin N}

/-- **The parity of the positive circles.**  If a selection of triangles of the surface of `i`
ends exactly at the positive circles of `i` and `j`, its Euler characteristic has the parity of
their number. -/
theorem eulerChar_emod_two_of_positive (hF : F.IsClosed) {A : Finset (Fin F.numTriangles)}
    (hA : A ⊆ c.monochrome i)
    (hb : ∀ r r' : F.Side, r ≠ r' → edge F.vertex r' = edge F.vertex r →
      i ∈ c.pigments r.1 → i ∈ c.pigments r'.1 → ((r.1 ∈ A ↔ r'.1 ∉ A) ↔
        ∃ s, c.IsCircleSide i j s ∧ c.IsPositiveSide i j s ∧ edge F.vertex s = edge F.vertex r)) :
    eulerChar F.vertex A % 2 = (c.positiveCircleCount i j : ℤ) % 2 := by
  classical
  have hL := c.circlesLocal hF i j
  have hw := c.isUnitCycle_indicator i
  have hind : ∀ t, c.indicator i t ≠ 0 ↔ i ∈ c.pigments t := fun t => by simp [indicator]
  have hAi : ∀ {t}, t ∈ A → i ∈ c.pigments t := fun ht => by
    simpa [monochrome] using hA ht
  have hdir : ∀ s : F.Side, s.1 ∈ A →
      F.dirTail (c.indicator i) s = tail F.vertex s ∧
        F.dirHead (c.indicator i) s = head F.vertex s := fun s hs => by
    simp [Foam.dirTail, Foam.dirHead, indicator, hAi hs]
  -- the two sides of the surface at a positive circle
  have thin : ∀ d, c.IsCircleSide i j d → c.IsPositiveSide i j d →
      i ∈ c.pigments d.1 ∧ j ∈ c.pigments d.1 ∧ j ∉ c.pigments (F.prev (F.prev d)).1 ∧
      (d.1 ∈ A ↔ (F.prev (F.prev d)).1 ∉ A) ∧ ∀ r : F.Side, edge F.vertex r = edge F.vertex d →
        i ∈ c.pigments r.1 → r = d ∨ r = F.prev (F.prev d) := by
    intro d hd hp
    have hi := c.mem_pigments_thick hd.1 i
    have hj := c.mem_pigments_thick hd.1 j
    have hdis := c.disjoint_pigments_thin hd.1
    obtain ⟨-, hne, -, hall⟩ := Foam.sidesAlong_of_binding hd.1.1
    have he := (Foam.edge_prev (Foam.isBinding_prev hd.1.1)).trans (Foam.edge_prev hd.1.1)
    refine ⟨hi.2 (Or.inr hp.2), hj.2 (Or.inl hp.1), Finset.disjoint_left.1 hdis hp.1,
      (hb d _ hne.symm he (hi.2 (Or.inr hp.2)) hp.2).2 ⟨d, hd, hp, rfl⟩, fun r hr hir => ?_⟩
    have hm := Foam.mem_sidesAlong.2 hr
    rw [hall] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | rfl | h
    · exact Or.inl h
    · exact absurd hp.2 (Finset.disjoint_left.1 hdis hir)
    · exact Or.inr h
  have hcirc : ∀ s, Foam.IsUnitCycle.IsPartBoundary F A s →
      ∃ d, (c.IsCircleSide i j d ∧ c.IsPositiveSide i j d) ∧ edge F.vertex d = edge F.vertex s := by
    rintro s ⟨hs, honly⟩
    obtain ⟨r, hne, hr0, he, -⟩ :=
      Foam.IsUnitCycle.exists_partner hF hw (s := s) ((hind _).2 (hAi hs))
    have hrA : r.1 ∉ A := fun h => hne (honly r he h)
    obtain ⟨d, h1, h2, h3⟩ := (hb s r hne.symm he (hAi hs) ((hind _).1 hr0)).1
      ⟨fun _ => hrA, fun _ => hs⟩
    exact ⟨d, ⟨h1, h2⟩, h3⟩
  -- the selection stays on one side of a circle
  have along : ∀ d d', c.IsCircleSide i j d → c.IsPositiveSide i j d → c.IsCircleSide i j d' →
      c.IsPositiveSide i j d' → tail F.vertex d = head F.vertex d' → (d.1 ∈ A ↔ d'.1 ∈ A) := by
    intro d d' hd hp hd' hp' hv
    obtain ⟨i₁, j₁, -⟩ := thin d hd hp
    obtain ⟨i₂, j₂, -⟩ := thin d' hd' hp'
    have key := Foam.IsUnitCycle.iff_of_vertex hF hw (fun t => t ∈ A ↔ j ∈ c.pigments t)
      (v := tail F.vertex d) (fun r r' he hvr hr hr' => ?_) ((hind _).2 i₁) ((hind _).2 i₂)
      (k := d.2) (k' := d'.2 + 1) rfl hv.symm
    · simpa [j₁, j₂] using key
    rw [hind] at hr hr'
    rcases eq_or_ne r r' with rfl | hne
    · rfl
    have hb' := hb r r' hne he hr hr'
    by_cases hex : ∃ s, c.IsCircleSide i j s ∧ c.IsPositiveSide i j s ∧
        edge F.vertex s = edge F.vertex r
    · have h1 := hb'.2 hex
      obtain ⟨s, hs, hps, hes⟩ := hex
      obtain ⟨-, jt, jf, -, hall⟩ := thin s hs hps
      rcases hall r hes.symm hr with rfl | rfl <;>
        rcases hall r' (he.trans hes.symm) hr' with rfl | rfl
      · exact absurd rfl hne
      · simp only [jt, jf]; tauto
      · simp only [jt, jf]; tauto
      · exact absurd rfl hne
    · have h1 := mt hb'.1 hex
      have h2 : j ∈ c.pigments r.1 ↔ j ∈ c.pigments r'.1 := by
        by_contra hj
        obtain ⟨s, hs, hes⟩ := c.exists_circleSide_of_edge hF he (Or.inl hr) (Or.inl hr')
          fun h => hj h.2
        refine hex ⟨s, hs, ?_, hes⟩
        rw [← hes] at hvr
        rcases Sym2.mem_iff.1 hvr with h | h
        · rwa [← hL.tail_inj d s hd hs h]
        · rwa [← hL.head_inj d' s hd' hs (hv.symm.trans h)]
      tauto
  have ends : ∀ s s', Foam.IsUnitCycle.IsPartBoundary F A s →
      Foam.IsUnitCycle.IsPartBoundary F A s' →
      tail F.vertex s = tail F.vertex s' ∨ head F.vertex s = head F.vertex s' → s = s' := by
    intro s s' hs hs' e
    obtain ⟨d, ⟨hd, hp⟩, he⟩ := hcirc s hs
    obtain ⟨d', ⟨hd', hp'⟩, he'⟩ := hcirc s' hs'
    obtain ⟨-, -, -, h1, h2⟩ := thin d hd hp
    obtain ⟨-, -, -, h1', h2'⟩ := thin d' hd' hp'
    obtain ⟨-, -, t₀, t₁⟩ := Foam.ends_of_thick hd.1
    obtain ⟨-, -, t₀', t₁'⟩ := Foam.ends_of_thick hd'.1
    have a := hs.1
    have a' := hs'.1
    rcases h2 s he.symm (hAi a) with rfl | rfl <;> rcases h2' s' he'.symm (hAi a') with rfl | rfl
    · exact e.elim (hL.tail_inj s s' hd hd') (hL.head_inj s s' hd hd')
    · rw [t₀', t₁'] at e
      rcases e with e | e
      · exact absurd a' (h1'.1 ((along s d' hd hp hd' hp' e).1 a))
      · exact absurd a' (h1'.1 ((along d' s hd' hp' hd hp e.symm).2 a))
    · rw [t₀, t₁] at e
      rcases e with e | e
      · exact absurd a (h1.1 ((along s' d hd' hp' hd hp e.symm).1 a'))
      · exact absurd a (h1.1 ((along d s' hd hp hd' hp' e).2 a'))
    · rw [t₀, t₁, t₀', t₁'] at e
      obtain rfl : d = d' := e.elim (hL.head_inj d d' hd hd') (hL.tail_inj d d' hd hd')
      rfl
  rw [Foam.IsUnitCycle.eulerChar_emod_two_part hF hw A (fun t ht => (hind t).2 (hAi ht))
    (fun s s' hs hs' e => ?_) (fun s s' hs hs' e => ?_), c.positiveCircleCount_eq_classCard hF]
  · choose d hd hde using hcirc
    let e : {s // Foam.IsUnitCycle.IsPartBoundary F A s} ≃
        {s // c.IsCircleSide i j s ∧ c.IsPositiveSide i j s} :=
      Equiv.ofBijective (fun s => ⟨d s.1 s.2, hd _ _⟩)
        ⟨fun s s' h => Subtype.ext (s.2.2 s'.1 (by
            rw [← hde s.1 s.2, ← hde s'.1 s'.2]
            exact congrArg (fun x => edge F.vertex x.1) h.symm) s'.2.1).symm, fun x => by
          obtain ⟨-, -, -, hiff, hall⟩ := thin x.1 x.2.1 x.2.2
          have h2 := (Foam.edge_prev (Foam.isBinding_prev x.2.1.1.1)).trans
            (Foam.edge_prev x.2.1.1.1)
          have hs : ∃ s, Foam.IsUnitCycle.IsPartBoundary F A s ∧
              edge F.vertex s = edge F.vertex x.1 := by
            by_cases h : x.1.1 ∈ A
            · refine ⟨x.1, ⟨h, fun r he hr => (hall r he (hAi hr)).resolve_right ?_⟩, rfl⟩
              rintro rfl
              exact hiff.1 h hr
            · refine ⟨_, ⟨not_not.1 (mt hiff.2 h), fun r he hr =>
                (hall r (he.trans h2) (hAi hr)).resolve_left ?_⟩, h2⟩
              rintro rfl
              exact h hr
          obtain ⟨s, hs, he⟩ := hs
          obtain ⟨q, -, hq⟩ := Foam.existsUnique_thick x.2.1.1.1
          exact ⟨⟨s, hs⟩, Subtype.ext ((hq _ ⟨(hd s hs).1.1, (hde s hs).trans he⟩).trans
            (hq _ ⟨x.2.1.1, rfl⟩).symm)⟩⟩
    refine congrArg (fun n : ℕ => (n : ℤ) % 2) (Nat.card_congr (Quot.congr e fun x y => ?_))
    show (∃ v, v ∈ edge F.vertex x.1 ∧ v ∈ edge F.vertex y.1) ↔
      ∃ v, v ∈ edge F.vertex (d x.1 x.2) ∧ v ∈ edge F.vertex (d y.1 y.2)
    rw [hde, hde]
  · rw [(hdir s hs.1).1, (hdir s' hs'.1).1] at e
    exact ends s s' hs hs' (Or.inl e)
  · rw [(hdir s hs.1).2, (hdir s' hs'.1).2] at e
    exact ends s s' hs hs' (Or.inr e)

/-- Heights of the surface of `j` on the lower sides of the triangles.  In the cyclic order at a
binding the lower sides of the thick triangle and the next one face each other, and the last one
is higher by the surface of `j` that comes before it. -/
structure IsLowerHeight (j : Fin N) (η : Fin F.numTriangles → ℤ) : Prop where
  facet : ∀ t t', RegularAdj F.vertex t t' → η t = η t'
  next : ∀ s, IsThick F.vertex F.prev s → η (F.prev s).1 = η s.1
  last : ∀ s, IsThick F.vertex F.prev s →
    η (F.prev (F.prev s)).1 = η s.1 + if j ∈ c.pigments (F.prev s).1 then 1 else 0

variable {c} in
/-- **Positive circles and heights.**  The part of the surface of `i` with an odd height of `j` on
its lower side has the parity of the number of positive circles of `i` and `j`. -/
theorem IsLowerHeight.eulerChar_odd_emod_two (hF : F.IsClosed) {η : Fin F.numTriangles → ℤ}
    (h : c.IsLowerHeight j η) (i : Fin N) :
    eulerChar F.vertex ((c.monochrome i).filter fun t => Odd (η t)) % 2 =
      (c.positiveCircleCount i j : ℤ) % 2 := by
  refine c.eulerChar_emod_two_of_positive hF (Finset.filter_subset _ _) fun r r' hne he hr hr' => ?_
  have hm : ∀ t, i ∈ c.pigments t →
      (t ∈ (c.monochrome i).filter (fun t => Odd (η t)) ↔ Odd (η t)) := fun t ht => by
    simp [monochrome, ht]
  rw [hm _ hr, hm _ hr']
  rcases hF.regular_or_binding r with hreg | hbind
  · have hne' : r.1 ≠ r'.1 := fun e => hne (Foam.eq_of_edge_eq e he.symm)
    rw [h.facet r.1 r'.1 ⟨hne', r.2, r'.2, he.symm, hreg⟩]
    refine ⟨fun h' => absurd h' (by tauto), ?_⟩
    rintro ⟨s, hs, -, hes⟩
    have h3 : (sidesAlong F.vertex s).card = 3 := hs.1.1
    rw [Foam.sidesAlong_congr hes, show (sidesAlong F.vertex r).card = 2 from hreg] at h3
    omega
  · obtain ⟨d, ⟨hd, hde⟩, huniq⟩ := Foam.existsUnique_thick hbind
    have hdis := c.disjoint_pigments_thin hd
    have mem : ∀ x : F.Side, edge F.vertex x = edge F.vertex r →
        x = d ∨ x = F.prev d ∨ x = F.prev (F.prev d) := fun x hx => by
      have := Foam.mem_sidesAlong.2 (hx.trans hde.symm)
      rw [(Foam.sidesAlong_of_binding hd.1).2.2.2] at this
      simpa using this
    have hex : (∃ s, c.IsCircleSide i j s ∧ c.IsPositiveSide i j s ∧
        edge F.vertex s = edge F.vertex r) ↔ c.IsPositiveSide i j d := by
      refine ⟨?_, fun hp => ⟨d, ⟨hd, Or.inr hp⟩, hp, hde⟩⟩
      rintro ⟨s, hs, hp, hes⟩
      rwa [← huniq s ⟨hs.1, hes⟩]
    rw [hex]
    have h1 := h.next d hd
    have h2 := h.last d hd
    have hno : i ∈ c.pigments (F.prev d).1 → i ∉ c.pigments (F.prev (F.prev d)).1 :=
      fun h' => Finset.disjoint_left.1 hdis h'
    unfold IsPositiveSide
    rcases mem r rfl with rfl | rfl | rfl <;> rcases mem r' he with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [h1]
      exact ⟨fun h' => absurd h' (by tauto), fun h' => absurd h'.2 (hno hr')⟩
    · rw [h2, Int.odd_iff, Int.odd_iff]
      by_cases hj : j ∈ c.pigments (F.prev r).1 <;>
        simp only [hj, hr', if_true, if_false, and_true, iff_true, iff_false] <;> omega
    · rw [h1]
      exact ⟨fun h' => absurd h' (by tauto), fun h' => absurd h'.2 (hno hr)⟩
    · exact absurd rfl hne
    · exact absurd hr' (hno hr)
    · rw [h2, Int.odd_iff, Int.odd_iff]
      by_cases hj : j ∈ c.pigments (F.prev r').1 <;>
        simp only [hj, hr, if_true, if_false, and_true, iff_true, iff_false] <;> omega
    · exact absurd hr (hno hr')
    · exact absurd rfl hne

end Colouring

end GlFoam
