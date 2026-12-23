import Canon.Bridge.Proofs.Diagram.TangleCode
import Canon.Lemmas.Tangle.PresentsErase
import Canon.Lemmas.Tangle.TrianglePerm

/-!
# The components of a tangle and of its code

`Canon.UnorientedVirtualTangleDiagram.numComponents` counts the components that a tangle code draws,
arcs and circles together.  Officially a tangle with `k` arcs and `l` circles is a `TangleB k l`,
and `TangleB.PD.Presents` says that a code is read off its plane diagram.  Such a code has `k + l`
components.  For codes of virtual links, without ends, see
`Canon/Lemmas/Links2/Proofs/VirtualTangle/Circles.lean`.

The proof follows the tangle: the darts of the code sit on its components, and walking along a
component from one crossing to the next reaches every dart on it.

## Main results

* `Published2.Links.VirtualTangle.rel_iff_comp_eq`: two darts lie on one strand of the code exactly
  when they sit on one component of the tangle.
* `Published2.Links.VirtualTangle.numComponents_eq_of_presents`: the numbers of components agree.
-/

open Canon Set

namespace Published2.Links.VirtualTangle

section Marking

variable {a b k l : ℕ} {P : TangleB.RawPD a b} {o : P.Orientation} {T : TangleB k l}
  {comp : P.Dart → Fin k ⊕ Fin l} {par : P.Dart → ℝ}

open TangleB.RawPD

/-- The two ends of an arc of a code lie on one component of the tangle. -/
theorem comp_edge (hm : P.IsMarking o T comp par) (d : P.Dart) : comp (P.edge d) = comp d := by
  cases hd : o.out d
  · obtain ⟨_, _, h, _⟩ := hm.exists_edge (d := P.edge d) (by rw [o.out_edge, hd]; rfl)
    rw [P.edge_edge] at h
    exact h.symm
  · obtain ⟨_, _, h, _⟩ := hm.exists_edge hd
    exact h

/-- Darts at one point of the tangle lie on one strand. -/
theorem rel_of_markPoint_eq (hm : P.IsMarking o T comp par) {d d' : P.Dart}
    (h : markPoint T comp par d = markPoint T comp par d') :
    generatedSetoid P.edge (Sum.map P.opp id) d d' := by
  rcases d with x | p <;> rcases d' with y | q
  · rcases hm.eq_or_eq_opp_of_markPoint_eq h with h | h
    · exact h ▸ .refl _
    · exact .symm _ _ (.rel _ _ (Or.inr h.symm))
  · exact absurd (h ▸ hm.proj_markPoint_mem_crossings x) (hm.proj_markPoint_inr_notMem_crossings q)
  · exact absurd (h ▸ hm.proj_markPoint_mem_crossings y) (hm.proj_markPoint_inr_notMem_crossings p)
  · obtain ⟨e, -, -, ho, he, -⟩ := hm.exists_endPoint p
    obtain ⟨e', -, -, ho', he', -⟩ := hm.exists_endPoint q
    obtain rfl : e = e' := T.endPoint_injective (by rw [← he, ← he', h])
    rw [hm.eq_of_markPoint_eq h (ho.trans ho'.symm)]

/-- An end point dart that sits on the component of a dart `d`, at a later parameter, sits at the
final point of an arc. -/
theorem eq_one_of_lt (hm : P.IsMarking o T comp par) {d : P.Dart} {p : Fin a ⊕ Fin b} {u : ℝ}
    (hp : markPoint T comp par (Sum.inr p) = T.curve (comp d) u) (hu : par d < u)
    (hu1 : ∀ i, comp d = Sum.inl i → u ≤ 1) : ∃ i, comp d = Sum.inl i ∧ u = 1 := by
  obtain ⟨e, hc, hpar, -, -, -⟩ := hm.exists_endPoint p
  have hdom : u ∈ TangleB.familyDomain (comp d) := by
    have hpd := (hm.2.1 d).1
    generalize comp d = x at hu1
    rcases x with i | j
    · exact ⟨by linarith, hu1 i rfl⟩
    · exact mem_univ _
  obtain ⟨h1, h2⟩ := T.curve_eq_imp (hm.par_mem_familyDomain (Sum.inr p)) hdom hp
  rw [hc] at h1 h2
  refine ⟨e.1, h1.symm, ?_⟩
  have h2' : par (Sum.inr p) = u := h2
  rw [hpar] at h2'
  have := (hm.2.1 d).1
  cases he : e.2 <;> simp [he] at h2' <;> linarith

/-- **Walking along a component.**  A dart that sits later on the component of a dart `d` along
which the tangle runs out is reached from `d` along the arcs and straight across the crossings. -/
theorem rel_of_le (hm : P.IsMarking o T comp par) {d e : P.Dart} (hd : o.out d = true) {u : ℝ}
    (he : markPoint T comp par e = T.curve (comp d) u) (hu : par d ≤ u)
    (hu1 : ∀ i, comp d = Sum.inl i → u ≤ 1) :
    generatedSetoid P.edge (Sum.map P.opp id) d e := by
  obtain ⟨ε, hε, hstep⟩ := hm.exists_step
  have key : ∀ (n : ℕ) (d : P.Dart) (u : ℝ), o.out d = true →
      markPoint T comp par e = T.curve (comp d) u → par d ≤ u →
      (∀ i, comp d = Sum.inl i → u ≤ 1) → u - par d ≤ n * ε →
      generatedSetoid P.edge (Sum.map P.opp id) d e := by
    intro n
    induction n with
    | zero =>
      intro d u _ he hu _ hn
      obtain rfl : u = par d := le_antisymm (by simpa using hn) hu
      exact rel_of_markPoint_eq hm he.symm
    | succ n ih =>
      intro d u hd he hu hu1 hn
      rcases eq_or_lt_of_le hu with rfl | hlt
      · exact rel_of_markPoint_eq hm he.symm
      obtain ⟨δ, hδ, hc, hpt, harc, hfree⟩ := hstep d hd
      have hδu : par d + δ ≤ u := by
        by_contra hcon
        rw [not_le] at hcon
        have hnot := hfree (u - par d) ⟨by linarith, by linarith⟩
        rw [add_sub_cancel, ← he] at hnot
        rcases e with x | p
        · exact hnot (hm.proj_markPoint_mem_crossings x)
        · obtain ⟨i, hi, rfl⟩ := eq_one_of_lt hm he hlt hu1
          exact absurd (harc i hi) (not_le.2 hcon)
      have hrel : generatedSetoid P.edge (Sum.map P.opp id) d (P.edge d) := .rel _ _ (Or.inl rfl)
      rcases hq : P.edge d with x | p
      · have hcomp : comp (Sum.inl (P.opp x)) = comp d := (hm.1 x).1.trans (hq ▸ hc)
        have hout : o.out (Sum.inl (P.opp x)) = true := by
          rw [o.out_opp, ← hq, o.out_edge, hd]
          rfl
        have hdom : par d + δ ∈ TangleB.familyDomain (comp d) := by
          have hpd := (hm.2.1 d).1
          generalize comp d = y at harc
          rcases y with i | j
          · exact ⟨by linarith, harc i rfl⟩
          · exact mem_univ _
        have hs := (T.curve_eq_imp (hm.par_mem_familyDomain _) hdom
          ((hm.markPoint_opp x).trans (hq ▸ hpt))).2
        rw [hcomp] at hs
        refine .trans _ _ _ (hq ▸ hrel) (.trans _ _ _
          (.rel (Sum.inl x) (Sum.inl (P.opp x)) (Or.inr rfl))
          (ih (Sum.inl (P.opp x)) (par (Sum.inl (P.opp x)) + (u - (par d + δ))) hout ?_ ?_ ?_ ?_))
        · rw [hcomp, T.curve_eq_of_sameParam (hs.add_right _), add_sub_cancel, he]
        · linarith
        · intro i hi
          rw [hcomp] at hi
          rw [hi] at hs
          have hs' : par (Sum.inl (P.opp x)) = par d + δ := hs
          rw [hs', add_sub_cancel]
          exact hu1 i hi
        · push_cast at hn
          linarith
      · rw [hq] at hpt
        obtain ⟨i, hi, h1⟩ := eq_one_of_lt hm hpt (by linarith) harc
        obtain rfl : u = par d + δ := le_antisymm ((hu1 i hi).trans h1.ge) hδu
        exact .trans _ _ _ hrel (rel_of_markPoint_eq hm (hq ▸ hpt.trans he.symm))
  obtain ⟨n, hn⟩ := exists_nat_ge ((u - par d) / ε)
  exact key n d u hd he hu hu1 (by rwa [div_le_iff₀ hε] at hn)

/-- Every component that is an arc has a dart at its initial point, along which it runs out. -/
theorem exists_start (hm : P.IsMarking o T comp par) (i : Fin k) :
    ∃ s : P.Dart, comp s = Sum.inl i ∧ par s = 0 ∧ o.out s = true := by
  have h0 : ∃ p : Fin a ⊕ Fin b, markPoint T comp par (Sum.inr p) = T.endPoint (i, false) := by
    obtain ⟨-, -, -, h | h⟩ := T.endPoint_mem_endLines (i, false)
    · obtain ⟨q, hq⟩ := hm.2.2.2.2.2.2.2.2.1 _ h
      exact ⟨Sum.inl q, hq⟩
    · obtain ⟨q, hq⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1 _ h
      exact ⟨Sum.inr q, hq⟩
  obtain ⟨p, hp⟩ := h0
  obtain ⟨e, hc, hpar, ho, he, -⟩ := hm.exists_endPoint p
  obtain rfl : e = (i, false) := T.endPoint_injective (he.symm.trans hp)
  exact ⟨Sum.inr p, hc, hpar, ho⟩

/-- **Two darts lie on one strand of a code exactly when they sit on one component of the
tangle.** -/
theorem rel_iff_comp_eq (hm : P.IsMarking o T comp par) (d e : P.Dart) :
    generatedSetoid P.edge (Sum.map P.opp id) d e ↔ comp d = comp e := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact (comp_edge hm x).symm
      · rcases x with x | p
        · exact (hm.1 x).1.symm
        · rfl
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  · intro h
    rcases hd : comp d with i | j
    · obtain ⟨s, hs, hs0, hso⟩ := exists_start hm i
      have key : ∀ x, comp x = Sum.inl i → generatedSetoid P.edge (Sum.map P.opp id) s x :=
        fun x hx => rel_of_le hm hso (u := par x) (by rw [hs, ← hx]; rfl)
          (hs0.le.trans (hm.2.1 x).1) fun _ _ => (hm.2.1 x).2
      exact .trans _ _ _ (.symm _ _ (key d hd)) (key e (h ▸ hd))
    · have main : ∀ x, comp x = Sum.inr j → o.out x = true →
          generatedSetoid P.edge (Sum.map P.opp id) x e := fun x hx ho => by
        refine rel_of_le hm ho (u := par e + 1) ?_ ?_ fun i hi => by simp [hx] at hi
        · rw [hx, ← hd, h]
          refine T.curve_eq_of_sameParam ?_
          rw [← h, hd]
          exact ⟨-1, by push_cast; ring⟩
        · linarith [(hm.2.1 x).2, (hm.2.1 e).1]
      rcases d with x | p
      · by_cases ho : o.out (Sum.inl x) = true
        · exact main _ hd ho
        · refine .trans _ _ _ (.rel (Sum.inl x) (Sum.inl (P.opp x)) (Or.inr rfl))
            (main _ ((hm.1 x).1.trans hd) ?_)
          rw [o.out_opp]
          simpa using ho
      · obtain ⟨e', hc, -⟩ := hm.exists_endPoint p
        simp [hd] at hc

/-- A closed component has a dart exactly when it passes through a crossing. -/
theorem exists_comp_eq_inr_iff (hm : P.IsMarking o T comp par) (hT : T.HasGenericProjection)
    (j : Fin l) : (∃ d, comp d = Sum.inr j) ↔ ∃ t, TangleB.proj (T.circle j t) ∈ T.crossings := by
  constructor
  · rintro ⟨x | p, hd⟩
    · refine ⟨par (Sum.inl x), ?_⟩
      have h := hm.proj_markPoint_mem_crossings x
      unfold markPoint at h
      rwa [hd] at h
    · obtain ⟨e, hc, -⟩ := hm.exists_endPoint p
      simp [hd] at hc
  · rintro ⟨t, ht⟩
    have hdom : t ∈ TangleB.familyDomain (a := k) (c := l) (Sum.inr j) := mem_univ t
    obtain ⟨d, hd, -⟩ :=
      hm.exists_markPoint_eq hT (T.curve_mem_carrier_of_mem_familyDomain hdom) ht true
    exact ⟨Sum.inl d, (T.curve_eq_imp (hm.par_mem_familyDomain _) hdom hd).1⟩

end Marking

/-- **The components of a tangle are those of its code**: if a code is read off the plane diagram of
a tangle with `k` arcs and `l` circles, it has `k + l` components. -/
theorem numComponents_eq_of_presents {a b k l : ℕ} {P : TangleB.PD a b} {o : P.Orientation}
    {T : TangleB k l} (h : P.Presents o T) : P.toUnoriented.numComponents = k + l := by
  obtain ⟨hT, comp, par, hm'⟩ := h
  have hm : P.toRaw.IsMarking o.toRaw T comp par := hm'
  have hopp : ∀ x, P.placeMap (P.toUnoriented.opposite x) = Sum.map P.opp id (P.placeMap x) := by
    rintro (⟨c, i⟩ | p)
    · exact congrArg Sum.inl (Prod.ext rfl (add_right_comm _ _ _))
    · rfl
  have hinj : Function.Injective (Sum.map P.opp id : P.Dart → P.Dart) :=
    Sum.map_injective.2 ⟨fun x y h => Prod.ext (show (P.opp x).1 = (P.opp y).1 by rw [h])
      (add_right_cancel (show (P.opp x).2 = (P.opp y).2 by rw [h])), Function.injective_id⟩
  have hcard : numClassesUnder P.toUnoriented.edge P.toUnoriented.opposite =
      Nat.card {x : Fin k ⊕ Fin l // ∃ d, comp d = x} := by
    refine (numClassesUnder_congr P.placeMap P.placeMap_edge_toUnoriented hopp).trans
      ((numClassesUnder_eq_card_quotient (Function.Involutive.injective P.edge_edge) hinj).trans ?_)
    refine Nat.card_eq_of_bijective (Quotient.lift (fun d => ⟨comp d, d, rfl⟩) fun d e hde =>
      Subtype.ext ((rel_iff_comp_eq hm d e).1 hde)) ⟨fun p q hpq => ?_, ?_⟩
    · induction p using Quotient.inductionOn with | _ d => ?_
      induction q using Quotient.inductionOn with | _ e => ?_
      exact Quotient.sound ((rel_iff_comp_eq hm d e).2 (congrArg Subtype.val hpq))
    · rintro ⟨x, d, rfl⟩
      exact ⟨Quotient.mk _ d, rfl⟩
  have hloops : P.loops = Nat.card {x : Fin k ⊕ Fin l // ¬ ∃ d, comp d = x} := by
    refine (hm.2.2.2.2.2.2.2.2.2.2.2.2.2).trans (Nat.card_eq_of_bijective
      (fun j => ⟨Sum.inr j.1, fun hd => ?_⟩) ⟨fun i j hij => ?_, ?_⟩)
    · obtain ⟨t, ht⟩ := (exists_comp_eq_inr_iff hm hT j.1).1 hd
      exact j.2 t ht
    · exact Subtype.ext (Sum.inr_injective (congrArg Subtype.val hij))
    · rintro ⟨i | j, hx⟩
      · obtain ⟨s, hs, -⟩ := exists_start hm i
        exact absurd ⟨s, hs⟩ hx
      · exact ⟨⟨j, fun t ht => hx ((exists_comp_eq_inr_iff hm hT j).2 ⟨t, ht⟩)⟩, rfl⟩
  classical
  refine (congrArg₂ (· + ·) hcard hloops).trans ?_
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _), Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

end Published2.Links.VirtualTangle
