/-
The value of an oriented link diagram computed by switching its crossings towards a descending
diagram: curls, faces with two sides and triangles.
-/
import Canon.Lemmas.Diagram.TriangleOriented
import Canon.Lemmas.Diagram.TrianglePlanar
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.SmoothedErase
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.TriangleSmoothings
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.DescentRotate
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.MarkingErase
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.MarkingFlip

/-!
# The value computed by switching crossings and the Reidemeister moves

Under the properties `LinkPoly.Descent.InvariantUpTo` of the diagrams with fewer crossings, the
value `LinkPoly.Descent.descentValue` computed with any marking of a planar diagram

* with a curl is the value of the diagram with the curl erased
  (`LinkPoly.Descent.descentValue_curl`);
* with a face with two sides whose strands lie in two layers is the value of the diagram with
  the two crossings erased (`LinkPoly.Descent.descentValue_bigon`);
* with a triangle whose strands lie in three layers is the value, for a suitable marking, of the
  diagram with a strand moved across the triangle (`LinkPoly.Descent.descentValue_flip`).

In each case the bad crossings away from the move are switched first, by the skein relation; then
the few crossings of the move are compared by hand, a smoothing at one of them being either a
diagram of the same kind with fewer crossings or a diagram that splits off an unknotted
component.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace Descent

open _root_.Diagram PD FurtherProofs.RationalSurgery.Diagram.PD

variable {R : Type*} [CommRing R]

/-- The two passages through the crossing of a curl follow each other. -/
theorem curl_arriving {D : PD} (o : D.Orientation) {d : D.Dart} (hd : D.edge d = D.rot d) :
    ∃ p q : D.Dart, p ≠ q ∧ q.1 = p.1 ∧ p.1 = d.1 ∧ o.out p = false ∧ o.out q = false ∧
      nextPass D p = q := by
  have h12 : ∀ i : ZMod 4, i + 2 ≠ i + 1 := by decide
  have h30 : ∀ i : ZMod 4, i + 1 + 2 ≠ i := by decide
  cases h : o.out d
  · have h1 : o.out (D.rot d) = true := by rw [← hd, o.out_edge, h]; rfl
    refine ⟨D.opp (D.rot d), d, fun hpq => h30 d.2 (congrArg Prod.snd hpq), rfl, rfl, ?_, h, ?_⟩
    · rw [o.out_opp, h1]; rfl
    · rw [nextPass_apply, D.opp_opp, ← hd, D.edge_edge]
  · have h1 : o.out (D.rot d) = false := by rw [← hd, o.out_edge, h]; rfl
    refine ⟨D.opp d, D.rot d, fun hpq => h12 d.2 (congrArg Prod.snd hpq), rfl, rfl, ?_, h1, ?_⟩
    · rw [o.out_opp, h]; rfl
    · rw [nextPass_apply, D.opp_opp, hd]

section Curl

variable {a : Rˣ} {z δ : R} {n : ℕ}

/-- The value of the code with crossings erased, when no other crossing is bad. -/
theorem homflyValue_erased (L : InvariantUpTo a z δ n) {X Y : Σ D : PD, D.Orientation}
    (hX : X.1.IsPlanar) (hXn : X.1.numCrossings ≤ n) {cs : List Y.1.Crossing} (hcs : cs.Nodup)
    (he : Y.1.ErasesCarrying cs X.1 Y.2.out X.2.out) {t : Y.1.Dart → ℕ} (ht : IsMarking Y t)
    (hgood : ∀ c, c ∉ cs → ¬ IsBad Y t c) :
    homflyValue a z δ X = δ ^ (Y.1.numComponentsB - 1) := by
  have hc := he.numComponents_eq hcs
  obtain ⟨f, r, hvia, hout⟩ := he
  have hout' : ∀ d, Y.2.out (relabelDart f r d) = X.2.out d := fun d => hout d.1 d.2
  have hm := IsMarking.of_erasesVia hcs hvia hout' ht
  rw [← L.marking X hX hXn _ hm, descentValue_of_forall_not_isBad a z δ _ _ _ fun x hx =>
    hgood (f x) (fun hmem => (hvia.2.2.1 (f x)).mp hmem x rfl)
      ((isBad_of_erasesVia hvia hout' t x).mp hx), hc]

/-- The number of crossings of a code and of the code with the crossings of a list erased. -/
theorem numCrossings_of_erasesCarrying {X Y : Σ D : PD, D.Orientation} {cs : List Y.1.Crossing}
    (hcs : cs.Nodup) (he : Y.1.ErasesCarrying cs X.1 Y.2.out X.2.out) :
    Y.1.numCrossings = X.1.numCrossings + cs.length := by
  obtain ⟨f, r, hvia, -⟩ := he
  exact numCrossings_eq_add_length hcs hvia.2.1 hvia.2.2.1

/-- For every marking, the value of a diagram with a curl is the value of the
diagram with the curl erased. -/
theorem descentValue_curl (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (L : InvariantUpTo a z δ n) :
    ∀ (k : ℕ) (X Y : Σ D : PD, D.Orientation) (t : Y.1.Dart → ℕ) (d : Y.1.Dart),
      ((badSet Y t).erase d.1).card = k → X.1.IsPlanar → Y.1.IsPlanar →
      Y.1.numCrossings = n + 1 → IsMarking Y t → Y.1.edge d = Y.1.rot d →
      Y.1.ErasesCarrying [d.1] X.1 Y.2.out X.2.out →
      descentValue a z δ (homflyValue a z δ) Y t = homflyValue a z δ X := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro X Y t d hk hX hY hn ht hd he
    have hXn : X.1.numCrossings ≤ n := by
      have := numCrossings_of_erasesCarrying (List.nodup_singleton _) he
      simp only [List.length_singleton] at this
      omega
    by_cases hex : ∃ y, y ≠ d.1 ∧ IsBad Y t y
    · obtain ⟨y, hy, hyb⟩ := hex
      obtain ⟨x, hsign, hesw, d', hd', hesm⟩ := curl_switched_smoothed hd he y hy
      have hcard : ((badSet (switched Y y) t).erase d.1).card < k := by
        rw [badSet_switched hyb, Finset.erase_right_comm, ← hk]
        exact Finset.card_erase_lt_of_mem (Finset.mem_erase.mpr ⟨hy, mem_badSet.mpr hyb⟩)
      have e1 := ih _ hcard (switched X x) (switched Y y) t d rfl (isPlanar_switched hX x)
        (isPlanar_switched hY y) hn (isMarking_switched ht y) hd hesw
      have e2 : homflyValue a z δ (smoothed X x) = homflyValue a z δ (smoothed Y y) :=
        L.curl _ _ (IsPlanar.smoothed hX x) (IsPlanar.smoothed hY y)
          (numCrossings_smoothed hn y).le d' hd' hesm
      rw [descentValue_skein L hY hn ht y, e1, ← e2, L.skein X hX hXn x, hsign]
    · have hgood : ∀ c, c ≠ d.1 → ¬ IsBad Y t c := fun c hc hb => hex ⟨c, hc, hb⟩
      have hval := homflyValue_erased L hX hXn (List.nodup_singleton _) he ht
        (fun c hc => hgood c (by simpa using hc))
      rw [hval]
      by_cases hb : IsBad Y t d.1
      · obtain ⟨p, q, hpq, hq1, hp1, hpo, hqo, hnext⟩ := curl_arriving Y.2 hd
        have hcyc : (nextPass Y.1).SameCycle p q := hnext ▸ sameCycle_nextPass_self Y.1 p
        have hsm := homflyValue_smoothed_of_sameCycle L hY hn ht hpq hq1 hpo hqo hcyc
          (Or.inr (Or.inr hnext)) (hp1 ▸ hgood)
        rw [hp1] at hsm
        rw [descentValue_of_unique_isBad a z δ _ Y t d.1 hb hgood, hsm, coeff_identity hδ]
      · exact descentValue_of_forall_not_isBad a z δ _ Y t fun c hc => by
          by_cases hcd : c = d.1
          · exact hb (hcd ▸ hc)
          · exact hgood c hcd hc

/-- Two pairs of consecutive passages, the first pair met in the order early, late at two
crossings and the second pair in the opposite order: then all four passages lie on one
component, and the time falls between the passages of one pair. -/
theorem IsMarking.mixed_aux {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} (ht : IsMarking X t)
    {A B : X.1.Dart} (hA : X.2.out A = false) (hB : X.2.out B = false) (h1 : A ≠ B)
    (h2 : A ≠ nextPass X.1 B) (h3 : nextPass X.1 A ≠ B)
    {a₁ a₂ b₁ b₂ : X.1.Dart}
    (ha : (a₁ = A ∧ a₂ = nextPass X.1 A) ∨ (a₁ = nextPass X.1 A ∧ a₂ = A))
    (hb : (b₁ = B ∧ b₂ = nextPass X.1 B) ∨ (b₁ = nextPass X.1 B ∧ b₂ = B))
    (hlt₁ : t a₁ < t b₁) (hlt₂ : t b₂ < t a₂) :
    (nextPass X.1).SameCycle a₂ b₂ ∧
      ((∀ j, (nextPass X.1).SameCycle a₂ j → t j ≤ t a₂) ∨
        (∀ j, (nextPass X.1).SameCycle b₂ j → t b₂ ≤ t j)) := by
  have hA' : X.2.out (nextPass X.1 A) = false := (out_nextPass X.2 A).trans hA
  have hB' : X.2.out (nextPass X.1 B) = false := (out_nextPass X.2 B).trans hB
  have hAA : (nextPass X.1).SameCycle A (nextPass X.1 A) := sameCycle_nextPass_self X.1 A
  have hBB : (nextPass X.1).SameCycle B (nextPass X.1 B) := sameCycle_nextPass_self X.1 B
  have hne : t A ≠ t B := fun h => h1 (ht.injective _ _ hA hB h)
  -- the four passages lie on one component unless the two pairs are separated in time
  have hsame : (∀ j, (nextPass X.1).SameCycle A j → t (nextPass X.1 A) ≤ t j ∧ t j ≤ t A) ∨
      (∀ j, (nextPass X.1).SameCycle B j → t (nextPass X.1 B) ≤ t j ∧ t j ≤ t B) →
      (nextPass X.1).SameCycle A B := by
    intro _
    by_contra hcon
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have key := ht.separated A B hA hB hcon hlt
      have : t a₂ < t b₂ := by
        rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact key _ _ hAA hBB
        · exact key _ _ hAA (Equiv.Perm.SameCycle.refl _ _)
        · exact key _ _ (Equiv.Perm.SameCycle.refl _ _) hBB
        · exact key _ _ (Equiv.Perm.SameCycle.refl _ _) (Equiv.Perm.SameCycle.refl _ _)
      exact absurd hlt₂ (not_lt.mpr this.le)
    · have key := ht.separated B A hB hA (fun h => hcon h.symm) hlt
      have : t b₁ < t a₁ := by
        rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact key _ _ (Equiv.Perm.SameCycle.refl _ _) (Equiv.Perm.SameCycle.refl _ _)
        · exact key _ _ hBB (Equiv.Perm.SameCycle.refl _ _)
        · exact key _ _ (Equiv.Perm.SameCycle.refl _ _) hAA
        · exact key _ _ hBB hAA
      exact absurd hlt₁ (not_lt.mpr this.le)
  have hab : (nextPass X.1).SameCycle A B → (nextPass X.1).SameCycle a₂ b₂ := by
    intro h
    have e1 : (nextPass X.1).SameCycle a₂ A := by
      rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hAA.symm
      · exact Equiv.Perm.SameCycle.refl _ _
    have e2 : (nextPass X.1).SameCycle B b₂ := by
      rcases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hBB
      · exact Equiv.Perm.SameCycle.refl _ _
    exact (e1.trans h).trans e2
  by_cases hrA : t A < t (nextPass X.1 A)
  · by_cases hrB : t B < t (nextPass X.1 B)
    · -- both pairs rise: they are separated in time, which is excluded
      exfalso
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have k1 := ht.next_lt_of_lt hA hB hrA hlt h3
        have : t a₂ < t b₂ := by
          rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact k1.trans hrB
          · exact k1
          · exact hlt.trans hrB
          · exact hlt
        exact absurd hlt₂ (not_lt.mpr this.le)
      · have k1 := ht.next_lt_of_lt hB hA hrB hlt (fun h => h2 h.symm)
        have : t b₁ < t a₁ := by
          rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact hlt
          · exact k1
          · exact hlt.trans hrA
          · exact k1.trans hrA
        exact absurd hlt₁ (not_lt.mpr this.le)
    · have hB2 := fun j hj => ht.le_of_not_lt hB hrB (j := j) hj
      have hAB := hsame (Or.inr hB2)
      refine ⟨hab hAB, Or.inr ?_⟩
      rcases hb with ⟨-, hb2⟩ | ⟨-, hb2⟩
      · intro j hj
        rw [hb2] at hj ⊢
        exact (hB2 j (hBB.trans hj)).1
      · -- `b₂ = B` is the last passage, but `a₂` is later
        exfalso
        have : (nextPass X.1).SameCycle B a₂ := by
          rcases ha with ⟨-, ha2⟩ | ⟨-, ha2⟩
          · rw [ha2]; exact hAB.symm.trans hAA
          · rw [ha2]; exact hAB.symm
        rw [hb2] at hlt₂
        exact absurd hlt₂ (not_lt.mpr (hB2 _ this).2)
  · have hA2 := fun j hj => ht.le_of_not_lt hA hrA (j := j) hj
    have hAB := hsame (Or.inl hA2)
    refine ⟨hab hAB, Or.inl ?_⟩
    rcases ha with ⟨ha1, -⟩ | ⟨-, ha2⟩
    · -- `a₁ = A` is the last passage, but `b₁` is later
      exfalso
      have : (nextPass X.1).SameCycle A b₁ := by
        rcases hb with ⟨hb1, -⟩ | ⟨hb1, -⟩
        · rw [hb1]; exact hAB
        · rw [hb1]; exact hAB.trans hBB
      rw [ha1] at hlt₁
      exact absurd hlt₁ (not_lt.mpr (hA2 _ this).2)
    · intro j hj
      rw [ha2] at hj ⊢
      exact (hA2 j hj).2

/-- The form of `IsMarking.mixed_aux` in which the two pairs of consecutive passages are given
without saying which passage comes first. -/
theorem IsMarking.mixed {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} (ht : IsMarking X t)
    {o₁ o₂ w₁ w₂ : X.1.Dart} (ho₁ : X.2.out o₁ = false) (ho₂ : X.2.out o₂ = false)
    (hw₁ : X.2.out w₁ = false) (hw₂ : X.2.out w₂ = false)
    (hO : nextPass X.1 o₁ = o₂ ∨ nextPass X.1 o₂ = o₁)
    (hW : nextPass X.1 w₁ = w₂ ∨ nextPass X.1 w₂ = w₁)
    (h11 : o₁ ≠ w₁) (h12 : o₁ ≠ w₂) (h21 : o₂ ≠ w₁) (h22 : o₂ ≠ w₂)
    (hlt₁ : t o₁ < t w₁) (hlt₂ : t w₂ < t o₂) :
    (nextPass X.1).SameCycle o₂ w₂ ∧
      ((∀ j, (nextPass X.1).SameCycle o₂ j → t j ≤ t o₂) ∨
        (∀ j, (nextPass X.1).SameCycle w₂ j → t w₂ ≤ t j)) := by
  rcases hO with hO | hO <;> rcases hW with hW | hW
  · exact ht.mixed_aux (A := o₁) (B := w₁) ho₁ hw₁ h11 (hW ▸ h12) (hO ▸ h21)
      (Or.inl ⟨rfl, hO.symm⟩) (Or.inl ⟨rfl, hW.symm⟩) hlt₁ hlt₂
  · exact ht.mixed_aux (A := o₁) (B := w₂) ho₁ hw₂ h12 (hW ▸ h11) (hO ▸ h22)
      (Or.inl ⟨rfl, hO.symm⟩) (Or.inr ⟨hW.symm, rfl⟩) hlt₁ hlt₂
  · exact ht.mixed_aux (A := o₂) (B := w₁) ho₂ hw₁ h21 (hW ▸ h22) (hO ▸ h11)
      (Or.inr ⟨hO.symm, rfl⟩) (Or.inl ⟨rfl, hW.symm⟩) hlt₁ hlt₂
  · exact ht.mixed_aux (A := o₂) (B := w₂) ho₂ hw₂ h22 (hW ▸ h21) (hO ▸ h12)
      (Or.inr ⟨hO.symm, rfl⟩) (Or.inr ⟨hW.symm, rfl⟩) hlt₁ hlt₂

end Curl

/-- The two passages at the ends of an arc. -/
theorem side_arriving {D : PD} (o : D.Orientation) {x y : D.Dart} (h : D.edge x = y) :
    ∃ i i' : D.Dart, o.out i = false ∧ o.out i' = false ∧ nextPass D i = i' ∧
      ((i = D.opp x ∧ i' = y) ∨ (i = D.opp y ∧ i' = x)) := by
  have hy : o.out y = !o.out x := by rw [← h, o.out_edge]
  cases hx : o.out x
  · refine ⟨D.opp y, x, ?_, hx, ?_, Or.inr ⟨rfl, rfl⟩⟩
    · rw [o.out_opp, hy, hx]; rfl
    · rw [nextPass_apply, D.opp_opp, ← h, D.edge_edge]
  · refine ⟨D.opp x, y, ?_, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · rw [o.out_opp, hx]; rfl
    · rw [hy, hx]; rfl
    · rw [nextPass_apply, D.opp_opp, h]

/-- The four passages at the two crossings of a face with two sides: `αu`, `αv` on the strand
along the side from `rot u` to `v`, and `βu`, `βv` on the strand along the other side. -/
theorem bigon_arriving {D : PD} (o : D.Orientation) {u v : D.Dart}
    (h₁ : D.edge (D.rot u) = v) (h₂ : D.edge (D.rot v) = u) :
    ∃ αu αv βu βv : D.Dart, o.out αu = false ∧ o.out αv = false ∧ o.out βu = false ∧
      o.out βv = false ∧ αu.1 = u.1 ∧ αv.1 = v.1 ∧ βu.1 = u.1 ∧ βv.1 = v.1 ∧
      D.isOver αu = !D.isOver u ∧ D.isOver αv = D.isOver v ∧ D.isOver βu = D.isOver u ∧
      D.isOver βv = !D.isOver v ∧ (nextPass D αu = αv ∨ nextPass D αv = αu) ∧
      (nextPass D βu = βv ∨ nextPass D βv = βu) := by
  obtain ⟨i, i', hi, hi', hn, hc⟩ := side_arriving o h₁
  obtain ⟨j, j', hj, hj', hm, hd⟩ := side_arriving o h₂
  have r1 : D.isOver (D.opp (D.rot u)) = !D.isOver u := by rw [isOver_opp]; exact D.isOver_rot _ _
  have r2 : D.isOver (D.rot u) = !D.isOver u := D.isOver_rot _ _
  have r3 : D.isOver (D.opp (D.rot v)) = !D.isOver v := by rw [isOver_opp]; exact D.isOver_rot _ _
  have r4 : D.isOver (D.rot v) = !D.isOver v := D.isOver_rot _ _
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, _, _, _, hi, hi', hj', hj, rfl, rfl, rfl, rfl, r1, rfl, rfl, r3, Or.inl hn, Or.inr hm⟩
  · exact ⟨_, _, _, _, hi, hi', hj, hj', rfl, rfl, rfl, rfl, r1, rfl, isOver_opp D u, r4,
      Or.inl hn, Or.inl hm⟩
  · exact ⟨_, _, _, _, hi', hi, hj', hj, rfl, rfl, rfl, rfl, r2, isOver_opp D v, rfl, r3,
      Or.inr hn, Or.inr hm⟩
  · exact ⟨_, _, _, _, hi', hi, hj, hj', rfl, rfl, rfl, rfl, r2, isOver_opp D v, isOver_opp D u, r4,
      Or.inr hn, Or.inl hm⟩

section Bigon

variable {a : Rˣ} {z δ : R} {n : ℕ}

/-- The smoothing of the bad one of two crossings met by two pairs of consecutive passages in
opposite orders, in a diagram without other bad crossings. -/
theorem homflyValue_smoothed_of_mixed (L : InvariantUpTo a z δ n) {X : Σ D : PD, D.Orientation}
    (hX : X.1.IsPlanar) (hn : X.1.numCrossings = n + 1) {t : X.1.Dart → ℕ} (ht : IsMarking X t)
    {o₁ o₂ w₁ w₂ : X.1.Dart} (ho₁ : X.2.out o₁ = false) (ho₂ : X.2.out o₂ = false)
    (hw₁ : X.2.out w₁ = false) (hw₂ : X.2.out w₂ = false)
    (hO : nextPass X.1 o₁ = o₂ ∨ nextPass X.1 o₂ = o₁)
    (hW : nextPass X.1 w₁ = w₂ ∨ nextPass X.1 w₂ = w₁)
    (h11 : o₁ ≠ w₁) (h12 : o₁ ≠ w₂) (h21 : o₂ ≠ w₁) (h22 : o₂ ≠ w₂) (hcr : w₂.1 = o₂.1)
    (hlt₁ : t o₁ < t w₁) (hlt₂ : t w₂ < t o₂) (hgood : ∀ c, c ≠ o₂.1 → ¬ IsBad X t c) :
    homflyValue a z δ (smoothed X o₂.1) = δ ^ X.1.numComponentsB := by
  obtain ⟨hcyc, hmax | hmin⟩ := ht.mixed ho₁ ho₂ hw₁ hw₂ hO hW h11 h12 h21 h22 hlt₁ hlt₂
  · exact homflyValue_smoothed_of_sameCycle L hX hn ht h22 hcr ho₂ hw₂ hcyc (Or.inr (Or.inl hmax))
      hgood
  · have := homflyValue_smoothed_of_sameCycle L hX hn ht (Ne.symm h22) hcr.symm hw₂ ho₂ hcyc.symm
      (Or.inl hmin) (hcr ▸ hgood)
    rw [hcr] at this
    exact this

/-- For every marking, the value of a diagram with a face with
two sides, the same strand on top at both crossings, is the value of the diagram with the two
crossings erased. -/
theorem descentValue_bigon (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (L : InvariantUpTo a z δ n) :
    ∀ (k : ℕ) (X Y : Σ D : PD, D.Orientation) (t : Y.1.Dart → ℕ) (u v : Y.1.Dart),
      (((badSet Y t).erase u.1).erase v.1).card = k → X.1.IsPlanar → Y.1.IsPlanar →
      Y.1.numCrossings = n + 1 → IsMarking Y t → u.1 ≠ v.1 → Y.1.edge (Y.1.rot u) = v →
      Y.1.edge (Y.1.rot v) = u → Y.1.isOver u ≠ Y.1.isOver v →
      Y.1.ErasesCarrying [u.1, v.1] X.1 Y.2.out X.2.out →
      descentValue a z δ (homflyValue a z δ) Y t = homflyValue a z δ X := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro X Y t u v hk hX hY hn ht huv h₁ h₂ hov he
    have hnd : [u.1, v.1].Nodup := by simp [huv]
    have hXn : X.1.numCrossings ≤ n := by
      have := numCrossings_of_erasesCarrying hnd he
      simp only [List.length_cons, List.length_nil] at this
      omega
    by_cases hex : ∃ y, y ≠ u.1 ∧ y ≠ v.1 ∧ IsBad Y t y
    · obtain ⟨y, hyu, hyv, hyb⟩ := hex
      obtain ⟨x, hsign, hesw, a', b', hab', h₁', h₂', hov', hesm⟩ :=
        bigon_switched_smoothed huv h₁ h₂ hov he y hyu hyv
      have hcard : (((badSet (switched Y y) t).erase u.1).erase v.1).card < k := by
        rw [badSet_switched hyb, Finset.erase_right_comm (a := y) (b := u.1),
          Finset.erase_right_comm (a := y) (b := v.1), ← hk]
        exact Finset.card_erase_lt_of_mem (Finset.mem_erase.mpr ⟨hyv,
          Finset.mem_erase.mpr ⟨hyu, mem_badSet.mpr hyb⟩⟩)
      have hov2 : (switched Y y).1.isOver u ≠ (switched Y y).1.isOver v := by
        have e1 : (switched Y y).1.isOver u = Y.1.isOver u := if_neg (fun h => hyu h.symm)
        have e2 : (switched Y y).1.isOver v = Y.1.isOver v := if_neg (fun h => hyv h.symm)
        rw [e1, e2]
        exact hov
      have e1 := ih _ hcard (switched X x) (switched Y y) t u v rfl (isPlanar_switched hX x)
        (isPlanar_switched hY y) hn (isMarking_switched ht y) huv h₁ h₂ hov2 hesw
      have e2 : homflyValue a z δ (smoothed X x) = homflyValue a z δ (smoothed Y y) :=
        L.bigon _ _ (IsPlanar.smoothed hX x) (IsPlanar.smoothed hY y)
          (numCrossings_smoothed hn y).le a' b' hab' h₁' h₂' hov' hesm
      rw [descentValue_skein L hY hn ht y, e1, ← e2, L.skein X hX hXn x, hsign]
    · have hgood : ∀ c, c ≠ u.1 → c ≠ v.1 → ¬ IsBad Y t c := fun c hc hc' hb =>
        hex ⟨c, hc, hc', hb⟩
      have hval := homflyValue_erased L hX hXn hnd he ht
        (fun c hc => hgood c (fun h => hc (by simp [h])) (fun h => hc (by simp [h])))
      rw [hval]
      obtain ⟨αu, αv, βu, βv, hαu, hαv, hβu, hβv, cαu, cαv, cβu, cβv, lαu, lαv, lβu, lβv, hα, hβ⟩ :=
        bigon_arriving Y.2 h₁ h₂
      -- the labels
      have hvu : Y.1.isOver v = !Y.1.isOver u := by
        revert hov
        cases Y.1.isOver u <;> cases Y.1.isOver v <;> simp
      have lβv' : Y.1.isOver βv = Y.1.isOver u := by rw [lβv, hvu, Bool.not_not]
      have lαv' : Y.1.isOver αv = !Y.1.isOver u := by rw [lαv, hvu]
      -- distinctness
      have dαβu : αu ≠ βu := fun h => by
        rw [h, lβu] at lαu
        cases hq : Y.1.isOver u <;> simp [hq] at lαu
      have dαβv : αv ≠ βv := fun h => by
        rw [h, lβv'] at lαv'
        cases hq : Y.1.isOver u <;> simp [hq] at lαv'
      have dαuβv : αu ≠ βv := fun h => huv (by rw [← cαu, h, cβv])
      have dαvβu : αv ≠ βu := fun h => huv (by rw [← cβu, ← h, cαv])
      -- the two crossings
      have Bu : IsBad Y t u.1 ↔ if Y.1.isOver u then t αu < t βu else t βu < t αu := by
        have := isBad_iff_of_arriving (t := t) hβu hαu (cαu.trans cβu.symm)
          (by rw [lαu, lβu])
        rw [cβu, lβu] at this
        exact this
      have Bv : IsBad Y t v.1 ↔ if Y.1.isOver u then t αv < t βv else t βv < t αv := by
        have := isBad_iff_of_arriving (t := t) hβv hαv (cαv.trans cβv.symm)
          (by rw [lαv', lβv'])
        rw [cβv, lβv'] at this
        exact this
      have neu : t αu ≠ t βu := fun h => dαβu (ht.injective _ _ hαu hβu h)
      have nev : t αv ≠ t βv := fun h => dαβv (ht.injective _ _ hαv hβv h)
      by_cases hbu : IsBad Y t u.1
      · by_cases hbv : IsBad Y t v.1
        · -- both bad
          have hsum := sign_add_sign_of_bigon Y.1 Y.2 u v h₁ h₂ hov
          have hsv : Y.1.sign Y.2 v.1 = -Y.1.sign Y.2 u.1 := by omega
          have hW : homflyValue a z δ (smoothed Y u.1) =
              homflyValue a z δ (smoothed (switched Y u.1) v.1) := by
            rcases bigon_smoothings hY huv h₁ h₂ hov with hiso | ⟨Z, d₁, d₂, hZ, hd₁, he₁, hd₂, he₂⟩
            · exact L.iso _ _ (IsPlanar.smoothed hY u.1) (numCrossings_smoothed hn u.1).le hiso
            · exact (L.curl Z _ hZ (IsPlanar.smoothed hY u.1) (numCrossings_smoothed hn u.1).le
                d₁ hd₁ he₁).symm.trans
                (L.curl Z _ hZ (IsPlanar.smoothed (isPlanar_switched hY u.1) v.1)
                  (numCrossings_smoothed (X := switched Y u.1) hn v.1).le d₂ hd₂ he₂)
          have hsw : descentValue a z δ (homflyValue a z δ) (switched Y u.1) t =
              coeffSwitch a (-Y.1.sign Y.2 u.1) * δ ^ (Y.1.numComponentsB - 1) +
                coeffSmooth a z (-Y.1.sign Y.2 u.1) *
                  homflyValue a z δ (smoothed (switched Y u.1) v.1) := by
            have hb' : IsBad (switched Y u.1) t v.1 :=
              (isBad_switched_of_ne (fun h => huv h.symm)).mpr hbv
            have := descentValue_of_unique_isBad a z δ (homflyValue a z δ) (switched Y u.1) t v.1
              hb' (fun c hc hb => by
                by_cases hcu : c = u.1
                · rw [hcu] at hb
                  exact not_isBad_switched_self hbu hb
                · exact hgood c hcu hc ((isBad_switched_of_ne (X := Y) (t := t) hcu).mp hb))
            rw [sign_switched_of_ne Y (fun h => huv h.symm), hsv] at this
            exact this
          rw [descentValue_skein L hY hn ht u.1, hsw, ← hW]
          have k1 := coeffSwitch_neg_mul a (Y.1.sign Y.2 u.1)
          have k2 := coeffSwitch_mul_coeffSmooth_neg a z (Y.1.sign Y.2 u.1)
          linear_combination δ ^ (Y.1.numComponentsB - 1) * k1 +
            homflyValue a z δ (smoothed Y u.1) * k2
        · -- `u` bad, `v` not bad
          have hg : ∀ c, c ≠ u.1 → ¬ IsBad Y t c := fun c hc hb => by
            by_cases hcv : c = v.1
            · exact hbv (hcv ▸ hb)
            · exact hgood c hc hcv hb
          have hsm : homflyValue a z δ (smoothed Y u.1) = δ ^ Y.1.numComponentsB := by
            cases hs : Y.1.isOver u
            · rw [hs] at Bu Bv
              simp only [Bool.false_eq_true, if_false] at Bu Bv
              have h1 : t αv < t βv := lt_of_le_of_ne (not_lt.mp (fun h => hbv (Bv.mpr h))) nev
              have := homflyValue_smoothed_of_mixed L hY hn ht hαv hαu hβv hβu
                (hα.symm) (hβ.symm) dαβv dαvβu dαuβv dαβu (cβu.trans cαu.symm) h1 (Bu.mp hbu)
                (cαu ▸ hg)
              rw [cαu] at this
              exact this
            · rw [hs] at Bu Bv
              simp only [if_true] at Bu Bv
              have h1 : t βv < t αv :=
                lt_of_le_of_ne (not_lt.mp (fun h => hbv (Bv.mpr h))) (Ne.symm nev)
              have := homflyValue_smoothed_of_mixed L hY hn ht hβv hβu hαv hαu
                (hβ.symm) (hα.symm) (Ne.symm dαβv) (Ne.symm dαuβv) (Ne.symm dαvβu)
                (Ne.symm dαβu) (cαu.trans cβu.symm) h1 (Bu.mp hbu) (cβu ▸ hg)
              rw [cβu] at this
              exact this
          rw [descentValue_of_unique_isBad a z δ _ Y t u.1 hbu hg, hsm, coeff_identity hδ]
      · by_cases hbv : IsBad Y t v.1
        · -- `v` bad, `u` not bad
          have hg : ∀ c, c ≠ v.1 → ¬ IsBad Y t c := fun c hc hb => by
            by_cases hcu : c = u.1
            · exact hbu (hcu ▸ hb)
            · exact hgood c hcu hc hb
          have hsm : homflyValue a z δ (smoothed Y v.1) = δ ^ Y.1.numComponentsB := by
            cases hs : Y.1.isOver u
            · rw [hs] at Bu Bv
              simp only [Bool.false_eq_true, if_false] at Bu Bv
              have h1 : t αu < t βu := lt_of_le_of_ne (not_lt.mp (fun h => hbu (Bu.mpr h))) neu
              have := homflyValue_smoothed_of_mixed L hY hn ht hαu hαv hβu hβv
                hα hβ dαβu dαuβv dαvβu dαβv (cβv.trans cαv.symm) h1 (Bv.mp hbv) (cαv ▸ hg)
              rw [cαv] at this
              exact this
            · rw [hs] at Bu Bv
              simp only [if_true] at Bu Bv
              have h1 : t βu < t αu :=
                lt_of_le_of_ne (not_lt.mp (fun h => hbu (Bu.mpr h))) (Ne.symm neu)
              have := homflyValue_smoothed_of_mixed L hY hn ht hβu hβv hαu hαv
                hβ hα (Ne.symm dαβu) (Ne.symm dαvβu) (Ne.symm dαuβv)
                (Ne.symm dαβv) (cαv.trans cβv.symm) h1 (Bv.mp hbv) (cβv ▸ hg)
              rw [cβv] at this
              exact this
          rw [descentValue_of_unique_isBad a z δ _ Y t v.1 hbv hg, hsm, coeff_identity hδ]
        · exact descentValue_of_forall_not_isBad a z δ _ Y t fun c hc => by
            by_cases hcu : c = u.1
            · exact hbu (hcu ▸ hc)
            · by_cases hcv : c = v.1
              · exact hbv (hcv ▸ hc)
              · exact hgood c hcu hcv hc

end Bigon

/-! ### The three sides of a triangle -/

/-- No dart on a side of a triangle is opposite to a dart on a side of the triangle. -/
theorem triangle_sides_disjoint {D : PD} {u v w : D.Dart} (huv : u.1 ≠ v.1) (hvw : v.1 ≠ w.1)
    (huw : u.1 ≠ w.1) :
    ∀ x ∈ [D.rot u, v, D.rot v, w, D.rot w, u], ∀ y ∈ [D.rot u, v, D.rot v, w, D.rot w, u],
      x ≠ D.opp y := by
  have k1 : ∀ i : ZMod 4, i ≠ i + 2 := by decide
  have k2 : ∀ i : ZMod 4, i ≠ i + 1 + 2 := by decide
  have k3 : ∀ i : ZMod 4, i + 1 ≠ i + 2 := by decide
  intro x hx y hy h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
  have hc : x.1 = y.1 := by rw [h]; rfl
  have hi : x.2 = y.2 + 2 := by rw [h]; rfl
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact huv hc | exact huv hc.symm | exact hvw hc | exact hvw hc.symm | exact huw hc
      | exact huw hc.symm | exact k1 _ hi | exact k2 _ hi | exact k3 _ hi

/-- No passage that begins a side of a triangle follows such a passage. -/
theorem triangle_first_passages {D : PD} {u v w : D.Dart} (huv : u.1 ≠ v.1) (hvw : v.1 ≠ w.1)
    (huw : u.1 ≠ w.1) (h₁ : D.edge (D.rot u) = v) (h₂ : D.edge (D.rot v) = w)
    (h₃ : D.edge (D.rot w) = u) :
    ∀ i ∈ [D.opp (D.rot u), D.opp v, D.opp (D.rot v), D.opp w, D.opp (D.rot w), D.opp u],
      ∀ j ∈ [D.opp (D.rot u), D.opp v, D.opp (D.rot v), D.opp w, D.opp (D.rot w), D.opp u],
        nextPass D i ≠ j := by
  have hT : ∀ i ∈ [D.opp (D.rot u), D.opp v, D.opp (D.rot v), D.opp w, D.opp (D.rot w), D.opp u],
      nextPass D i ∈ [D.rot u, v, D.rot v, w, D.rot w, u] := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [nextPass_apply, D.opp_opp, h₁]; simp
    · rw [nextPass_apply, D.opp_opp, ← h₁, D.edge_edge]; simp
    · rw [nextPass_apply, D.opp_opp, h₂]; simp
    · rw [nextPass_apply, D.opp_opp, ← h₂, D.edge_edge]; simp
    · rw [nextPass_apply, D.opp_opp, h₃]; simp
    · rw [nextPass_apply, D.opp_opp, ← h₃, D.edge_edge]; simp
  have hS : ∀ j ∈ [D.opp (D.rot u), D.opp v, D.opp (D.rot v), D.opp w, D.opp (D.rot w), D.opp u],
      ∃ y ∈ [D.rot u, v, D.rot v, w, D.rot w, u], j = D.opp y := by
    intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨_, by simp, rfl⟩
  intro i hi j hj h
  obtain ⟨y, hy, rfl⟩ := hS j hj
  exact triangle_sides_disjoint huv hvw huw _ (hT i hi) y hy h

/-- The two passages along the side of a face that leaves the crossing of `u` at the dart after
`u` and ends at `v`: the first passage `i`, and the passages `pu`, `pv` at the two crossings. -/
theorem side_passages {D : PD} (o : D.Orientation) {u v : D.Dart} (h : D.edge (D.rot u) = v) :
    ∃ i pu pv : D.Dart, o.out i = false ∧ (i = D.opp (D.rot u) ∨ i = D.opp v) ∧
      ((pu = i ∧ pv = nextPass D i) ∨ (pu = nextPass D i ∧ pv = i)) ∧
      pu.1 = u.1 ∧ pv.1 = v.1 ∧ D.isOver pu = !D.isOver u ∧ D.isOver pv = D.isOver v := by
  obtain ⟨i, i', hi, -, hn, hc⟩ := side_arriving o h
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, D.opp (D.rot u), _, hi, Or.inl rfl, Or.inl ⟨rfl, hn.symm⟩, rfl, rfl,
      by rw [isOver_opp]; exact D.isOver_rot _ _, rfl⟩
  · exact ⟨_, D.rot u, D.opp _, hi, Or.inr rfl, Or.inr ⟨hn.symm, rfl⟩, rfl, rfl,
      D.isOver_rot _ _, isOver_opp D _⟩

/-- Two pairs of consecutive passages along which the time rises are not interleaved. -/
theorem IsMarking.block {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} (ht : IsMarking X t)
    {A B : X.1.Dart} (hA : X.2.out A = false) (hB : X.2.out B = false)
    (hrA : t A < t (nextPass X.1 A)) (hrB : t B < t (nextPass X.1 B)) (h1 : A ≠ B)
    (h2 : A ≠ nextPass X.1 B) (h3 : nextPass X.1 A ≠ B) {x y : X.1.Dart}
    (hx : x = A ∨ x = nextPass X.1 A) (hy : y = B ∨ y = nextPass X.1 B) :
    t x < t y ↔ t A < t B := by
  have hne : t A ≠ t B := fun h => h1 (ht.injective _ _ hA hB h)
  constructor
  · intro hxy
    by_contra hcon
    have hlt : t B < t A := lt_of_le_of_ne (not_lt.mp hcon) (Ne.symm hne)
    have k := ht.next_lt_of_lt hB hA hrB hlt (fun h => h2 h.symm)
    have : t y < t x := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hlt
      · exact k
      · exact hlt.trans hrA
      · exact k.trans hrA
    exact absurd hxy (not_lt.mpr this.le)
  · intro hlt
    have k := ht.next_lt_of_lt hA hB hrA hlt h3
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hlt
    · exact hlt.trans hrB
    · exact k
    · exact k.trans hrB

/-- Whether the crossing at which two sides of a face meet is bad, in terms of the times of the
first passages along the two sides, when the time rises along both. -/
theorem isBad_corner {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} (ht : IsMarking X t)
    {v i pu pv j qv qw : X.1.Dart} (hi : X.2.out i = false)
    (hri : t i < t (nextPass X.1 i))
    (hP : (pu = i ∧ pv = nextPass X.1 i) ∨ (pu = nextPass X.1 i ∧ pv = i))
    (hj : X.2.out j = false) (hrj : t j < t (nextPass X.1 j))
    (hQ : (qv = j ∧ qw = nextPass X.1 j) ∨ (qv = nextPass X.1 j ∧ qw = j))
    (hpv : pv.1 = v.1) (hqv : qv.1 = v.1) (hpvo : X.1.isOver pv = X.1.isOver v)
    (hqvo : X.1.isOver qv = !X.1.isOver v) (h11 : pu ≠ qv) (h12 : pu ≠ qw) (h22 : pv ≠ qw) :
    IsBad X t v.1 ↔ if X.1.isOver v then t j < t i else t i < t j := by
  have hi' : X.2.out (nextPass X.1 i) = false := (out_nextPass X.2 i).trans hi
  have hj' : X.2.out (nextPass X.1 j) = false := (out_nextPass X.2 j).trans hj
  have h21 : pv ≠ qv := fun h => by
    rw [h, hqvo] at hpvo
    cases hq : X.1.isOver v <;> simp [hq] at hpvo
  have hpo : X.2.out pv = false := by
    rcases hP with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have hqo : X.2.out qv = false := by
    rcases hQ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have B := isBad_iff_of_arriving (t := t) hpo hqo (hqv.trans hpv.symm) (by rw [hqvo, hpvo])
  rw [hpv, hpvo] at B
  have e1 : i = pu ∨ i = pv := by
    rcases hP with ⟨h, -⟩ | ⟨-, h⟩
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have e1' : nextPass X.1 i = pu ∨ nextPass X.1 i = pv := by
    rcases hP with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  have e2 : j = qv ∨ j = qw := by
    rcases hQ with ⟨h, -⟩ | ⟨-, h⟩
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have e2' : nextPass X.1 j = qv ∨ nextPass X.1 j = qw := by
    rcases hQ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  have d : ∀ x y : X.1.Dart, (x = pu ∨ x = pv) → (y = qv ∨ y = qw) → x ≠ y := by
    intro x y hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> assumption
  have hx : pv = i ∨ pv = nextPass X.1 i := by
    rcases hP with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr h
    · exact Or.inl h
  have hy : qv = j ∨ qv = nextPass X.1 j := by
    rcases hQ with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have b1 : t pv < t qv ↔ t i < t j :=
    ht.block hi hj hri hrj (d _ _ e1 e2) (d _ _ e1 e2') (d _ _ e1' e2) hx hy
  have b2 : t qv < t pv ↔ t j < t i :=
    ht.block hj hi hrj hri (d _ _ e1 e2).symm (d _ _ e1' e2).symm (d _ _ e1 e2').symm hy hx
  rw [B]
  cases X.1.isOver v
  · simp only [Bool.false_eq_true, if_false]
    exact b1
  · simp only [if_true]
    exact b2

/-- The three sides of a triangle along which the time rises have times `τ₁`, `τ₂`, `τ₃` which
decide which corners are bad. -/
theorem triangle_times {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} (ht : IsMarking X t)
    {u v w : X.1.Dart} (huv : u.1 ≠ v.1) (hvw : v.1 ≠ w.1) (huw : u.1 ≠ w.1)
    (h₁ : X.1.edge (X.1.rot u) = v) (h₂ : X.1.edge (X.1.rot v) = w)
    (h₃ : X.1.edge (X.1.rot w) = u)
    (hw : ∀ i ∈ [X.1.opp (X.1.rot u), X.1.opp v, X.1.opp (X.1.rot v), X.1.opp w,
      X.1.opp (X.1.rot w), X.1.opp u], X.2.out i = false → t i < t (nextPass X.1 i)) :
    ∃ τ₁ τ₂ τ₃ : ℕ,
      (IsBad X t u.1 ↔ if X.1.isOver u then τ₁ < τ₃ else τ₃ < τ₁) ∧
      (IsBad X t v.1 ↔ if X.1.isOver v then τ₂ < τ₁ else τ₁ < τ₂) ∧
      (IsBad X t w.1 ↔ if X.1.isOver w then τ₃ < τ₂ else τ₂ < τ₃) := by
  obtain ⟨i₁, p₁u, p₁v, hi₁, hm₁, hP₁, c₁u, c₁v, l₁u, l₁v⟩ := side_passages X.2 h₁
  obtain ⟨i₂, p₂v, p₂w, hi₂, hm₂, hP₂, c₂v, c₂w, l₂v, l₂w⟩ := side_passages X.2 h₂
  obtain ⟨i₃, p₃w, p₃u, hi₃, hm₃, hP₃, c₃w, c₃u, l₃w, l₃u⟩ := side_passages X.2 h₃
  have r₁ : t i₁ < t (nextPass X.1 i₁) := hw i₁ (by rcases hm₁ with h | h <;> simp [h]) hi₁
  have r₂ : t i₂ < t (nextPass X.1 i₂) := hw i₂ (by rcases hm₂ with h | h <;> simp [h]) hi₂
  have r₃ : t i₃ < t (nextPass X.1 i₃) := hw i₃ (by rcases hm₃ with h | h <;> simp [h]) hi₃
  refine ⟨t i₁, t i₂, t i₃, ?_, ?_, ?_⟩
  · exact isBad_corner ht hi₃ r₃ hP₃ hi₁ r₁ hP₁ c₃u c₁u l₃u l₁u
      (fun h => huw (c₁u.symm.trans ((congrArg Prod.fst h).symm.trans c₃w)))
      (fun h => hvw (c₁v.symm.trans ((congrArg Prod.fst h).symm.trans c₃w)))
      (fun h => huv (c₃u.symm.trans ((congrArg Prod.fst h).trans c₁v)))
  · exact isBad_corner ht hi₁ r₁ hP₁ hi₂ r₂ hP₂ c₁v c₂v l₁v l₂v
      (fun h => huv (c₁u.symm.trans ((congrArg Prod.fst h).trans c₂v)))
      (fun h => huw (c₁u.symm.trans ((congrArg Prod.fst h).trans c₂w)))
      (fun h => hvw (c₁v.symm.trans ((congrArg Prod.fst h).trans c₂w)))
  · exact isBad_corner ht hi₂ r₂ hP₂ hi₃ r₃ hP₃ c₂w c₃w l₂w l₃w
      (fun h => hvw (c₂v.symm.trans ((congrArg Prod.fst h).trans c₃w)))
      (fun h => huv (c₃u.symm.trans ((congrArg Prod.fst h).symm.trans c₂v)))
      (fun h => huw (c₃u.symm.trans ((congrArg Prod.fst h).symm.trans c₂w)))

/-- Among the bad corners of a triangle whose strands lie in three layers, one is the crossing
of two strands in adjacent layers. -/
theorem exists_bad_corner {x y w : Bool} {τ₁ τ₂ τ₃ : ℕ} {Ba Bb Bc : Prop}
    (hleg : ¬ (x = y ∧ y = w)) (ha : Ba ↔ if x then τ₁ < τ₃ else τ₃ < τ₁)
    (hb : Bb ↔ if y then τ₂ < τ₁ else τ₁ < τ₂) (hc : Bc ↔ if w then τ₃ < τ₂ else τ₂ < τ₃)
    (h : Ba ∨ Bb ∨ Bc) : (Ba ∧ y ≠ w) ∨ (Bb ∧ w ≠ x) ∨ (Bc ∧ x ≠ y) := by
  rw [ha, hb, hc] at h ⊢
  cases x <;> cases y <;> cases w <;> simp at hleg h ⊢ <;> omega

section Flip

variable {a : Rˣ} {z δ : R} {n : ℕ}

/-- The value computed on a diagram with its arcs carried along by a permutation depends on the
permutation only. -/
theorem descentValue_conjEdge_congr (a : Rˣ) (z δ : R) (Q : (Σ D : PD, D.Orientation) → R)
    (X : Σ D : PD, D.Orientation) {ρ ρ' : Equiv.Perm X.1.Dart} (h : ρ = ρ')
    (hρ : ∀ d, X.2.out (ρ d) = X.2.out d) (hρ' : ∀ d, X.2.out (ρ' d) = X.2.out d)
    (t : X.1.Dart → ℕ) :
    descentValue a z δ Q ⟨X.1.conjEdge ρ, X.2.conjEdge ρ hρ⟩ (t ∘ ρ) =
      descentValue a z δ Q ⟨X.1.conjEdge ρ', X.2.conjEdge ρ' hρ'⟩ (t ∘ ρ') := by
  subst h
  rfl

/-- The step of the comparison of a diagram with the diagram flipped at a triangle: a bad
crossing is switched on both sides. -/
theorem descentValue_flipped_step (L : InvariantUpTo a z δ n) {X : Σ D : PD, D.Orientation}
    {t : X.1.Dart → ℕ} {u v w : X.1.Dart} {h₁ : X.1.edge (X.1.rot u) = v}
    {h₂ : X.1.edge (X.1.rot v) = w} {h₃ : X.1.edge (X.1.rot w) = u} (hX : X.1.IsPlanar)
    (hn : X.1.numCrossings = n + 1) (ht : IsMarking X t) (huv : u.1 ≠ v.1) (hvw : v.1 ≠ w.1)
    (huw : u.1 ≠ w.1) (y : X.1.Crossing)
    (hsm : homflyValue a z δ (smoothed (flipped X h₁ h₂ h₃) y) =
      homflyValue a z δ (smoothed X y))
    (ih : descentValue a z δ (homflyValue a z δ) (flipped (switched X y) h₁ h₂ h₃)
        (t ∘ X.1.trianglePerm u v w) =
      descentValue a z δ (homflyValue a z δ) (switched X y) t) :
    descentValue a z δ (homflyValue a z δ) (flipped X h₁ h₂ h₃) (t ∘ X.1.trianglePerm u v w) =
      descentValue a z δ (homflyValue a z δ) X t := by
  have hs : IsMarking (flipped X h₁ h₂ h₃) (t ∘ X.1.trianglePerm u v w) :=
    IsMarking.flipped huv hvw huw h₁ h₂ h₃ ht
  have hFp : (flipped X h₁ h₂ h₃).1.IsPlanar :=
    (isPlanar_flipTriangle_iff huv hvw huw h₁ h₂ h₃).mpr hX
  have e1 := descentValue_skein L hX hn ht y
  have e2 := descentValue_skein L hFp hn hs y
  have e3 : descentValue a z δ (homflyValue a z δ) (switched (flipped X h₁ h₂ h₃) y)
      (t ∘ X.1.trianglePerm u v w) =
      descentValue a z δ (homflyValue a z δ) (switched X y) t := ih
  have hsign : (flipped X h₁ h₂ h₃).1.sign (flipped X h₁ h₂ h₃).2 y = X.1.sign X.2 y := rfl
  rw [e3, hsm, hsign] at e2
  exact e2.trans e1.symm

/-- The smoothings of a corner of a triangle before and after the flip have the same value. -/
theorem homflyValue_smoothed_corner (L : InvariantUpTo a z δ n) {X : Σ D : PD, D.Orientation}
    {u v w : X.1.Dart} {h₁ : X.1.edge (X.1.rot u) = v} {h₂ : X.1.edge (X.1.rot v) = w}
    {h₃ : X.1.edge (X.1.rot w) = u} (hX : X.1.IsPlanar) (hn : X.1.numCrossings = n + 1)
    (huv : u.1 ≠ v.1) (hvw : v.1 ≠ w.1) (huw : u.1 ≠ w.1)
    (hov : X.1.isOver v ≠ X.1.isOver w) :
    homflyValue a z δ (smoothed (flipped X h₁ h₂ h₃) u.1) =
      homflyValue a z δ (smoothed X u.1) := by
  have hFp : (flipped X h₁ h₂ h₃).1.IsPlanar :=
    (isPlanar_flipTriangle_iff huv hvw huw h₁ h₂ h₃).mpr hX
  have hS : (smoothed X u.1).1.IsPlanar := IsPlanar.smoothed hX u.1
  have hS' : (smoothed (flipped X h₁ h₂ h₃) u.1).1.IsPlanar := IsPlanar.smoothed hFp u.1
  have hSn : (smoothed X u.1).1.numCrossings ≤ n := (numCrossings_smoothed hn u.1).le
  have hSn' : (smoothed (flipped X h₁ h₂ h₃) u.1).1.numCrossings ≤ n :=
    (numCrossings_smoothed (X := flipped X h₁ h₂ h₃) hn u.1).le
  rcases triangle_smoothings hX huv hvw huw h₁ h₂ h₃ hov with hiso |
    ⟨Z, p, q, p', q', hZ, hpq, e₁, e₂, ho, he, hpq', e₁', e₂', ho', he'⟩
  · exact (L.iso _ _ hS hSn hiso).symm
  · exact (L.bigon Z _ hZ hS' hSn' p' q' hpq' e₁' e₂' ho' he').symm.trans
      (L.bigon Z _ hZ hS hSn p q hpq e₁ e₂ ho he)

/-- For a marking whose times rise along the three sides of a triangle with strands in three
layers, the diagram flipped at the triangle, with the times carried along, has the same value. -/
theorem descentValue_flipped (L : InvariantUpTo a z δ n) :
    ∀ (k : ℕ) (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ) (u v w : X.1.Dart)
      (h₁ : X.1.edge (X.1.rot u) = v) (h₂ : X.1.edge (X.1.rot v) = w)
      (h₃ : X.1.edge (X.1.rot w) = u), (badSet X t).card = k → X.1.IsPlanar →
      X.1.numCrossings = n + 1 → IsMarking X t → u.1 ≠ v.1 → v.1 ≠ w.1 → u.1 ≠ w.1 →
      ¬ (X.1.isOver u = X.1.isOver v ∧ X.1.isOver v = X.1.isOver w) →
      (∀ i ∈ [X.1.opp (X.1.rot u), X.1.opp v, X.1.opp (X.1.rot v), X.1.opp w,
        X.1.opp (X.1.rot w), X.1.opp u], X.2.out i = false → t i < t (nextPass X.1 i)) →
      descentValue a z δ (homflyValue a z δ) (flipped X h₁ h₂ h₃) (t ∘ X.1.trianglePerm u v w) =
        descentValue a z δ (homflyValue a z δ) X t := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro X t u v w h₁ h₂ h₃ hk hX hn ht huv hvw huw hleg hw
    have hB : ∀ y, IsBad (flipped X h₁ h₂ h₃) (t ∘ X.1.trianglePerm u v w) y ↔ IsBad X t y :=
      isBad_flipped huv hvw huw h₁ h₂ h₃ ht hw
    by_cases hex : ∃ y, y ≠ u.1 ∧ y ≠ v.1 ∧ y ≠ w.1 ∧ IsBad X t y
    · -- a bad crossing away from the triangle
      obtain ⟨y, hyu, hyv, hyw, hyb⟩ := hex
      have eu : (switched X y).1.isOver u = X.1.isOver u := if_neg (fun h => hyu h.symm)
      have ev : (switched X y).1.isOver v = X.1.isOver v := if_neg (fun h => hyv h.symm)
      have ew : (switched X y).1.isOver w = X.1.isOver w := if_neg (fun h => hyw h.symm)
      refine descentValue_flipped_step L hX hn ht huv hvw huw y ?_
        (ih _ (hk ▸ card_badSet_switched hyb) (switched X y) t u v w h₁ h₂ h₃ rfl
          (isPlanar_switched hX y) hn (isMarking_switched ht y) huv hvw huw
          (by rw [eu, ev, ew]; exact hleg) hw)
      obtain ⟨u', v', w', h₁', h₂', h₃', huv', hvw', huw', lu, lv, lw, hiso⟩ :=
        triangle_smoothed huv hvw huw h₁ h₂ h₃ y hyu hyv hyw
      have hSp : (smoothed X y).1.IsPlanar := IsPlanar.smoothed hX y
      have hSn : (smoothed X y).1.numCrossings ≤ n := (numCrossings_smoothed hn y).le
      have f1 : homflyValue a z δ (smoothed X y) =
          homflyValue a z δ (flipped (smoothed X y) h₁' h₂' h₃') :=
        L.flip _ hSp hSn u' v' w' h₁' h₂' h₃' huv' hvw' huw' (by rw [lu, lv, lw]; exact hleg)
      have f2 : homflyValue a z δ (flipped (smoothed X y) h₁' h₂' h₃') =
          homflyValue a z δ (smoothed (flipped X h₁ h₂ h₃) y) :=
        L.iso _ _ ((isPlanar_flipTriangle_iff huv' hvw' huw' h₁' h₂' h₃').mpr hSp) hSn hiso
      exact (f1.trans f2).symm
    · by_cases hnb : ∀ y, ¬ IsBad X t y
      · -- no bad crossing
        rw [descentValue_of_forall_not_isBad a z δ _ X t hnb,
          descentValue_of_forall_not_isBad a z δ _ (flipped X h₁ h₂ h₃) _
            (fun y hy => hnb y ((hB y).mp hy))]
        exact congrArg (fun m => δ ^ (m - 1)) (numComponents_flipTriangle X.1 huv hvw huw)
      · -- a bad corner
        have hcor : IsBad X t u.1 ∨ IsBad X t v.1 ∨ IsBad X t w.1 := by
          by_contra hcon
          refine hnb fun y hy => hex ⟨y, fun h => hcon (Or.inl (h ▸ hy)),
            fun h => hcon (Or.inr (Or.inl (h ▸ hy))), fun h => hcon (Or.inr (Or.inr (h ▸ hy))), hy⟩
        obtain ⟨τ₁, τ₂, τ₃, Ba, Bb, Bc⟩ := triangle_times ht huv hvw huw h₁ h₂ h₃ hw
        have hvu : v.1 ≠ u.1 := fun h => huv h.symm
        have hwv : w.1 ≠ v.1 := fun h => hvw h.symm
        have hwu : w.1 ≠ u.1 := fun h => huw h.symm
        rcases exists_bad_corner hleg Ba Bb Bc hcor with ⟨hb, hov⟩ | ⟨hb, hov⟩ | ⟨hb, hov⟩
        · -- the corner `u`
          have eu : (switched X u.1).1.isOver v = X.1.isOver v := if_neg hvu
          have ev : (switched X u.1).1.isOver w = X.1.isOver w := if_neg hwu
          exact descentValue_flipped_step L hX hn ht huv hvw huw u.1
            (homflyValue_smoothed_corner L hX hn huv hvw huw hov)
            (ih _ (hk ▸ card_badSet_switched hb) (switched X u.1) t u v w h₁ h₂ h₃ rfl
              (isPlanar_switched hX u.1) hn (isMarking_switched ht u.1) huv hvw huw
              (fun h => hov (by rw [← eu, ← ev]; exact h.2)) hw)
        · -- the corner `v`: the triangle is read from `v`
          have ew : (switched X v.1).1.isOver w = X.1.isOver w := if_neg hwv
          have eu : (switched X v.1).1.isOver u = X.1.isOver u := if_neg huv
          have hw' : ∀ i ∈ [X.1.opp (X.1.rot v), X.1.opp w, X.1.opp (X.1.rot w), X.1.opp u,
              X.1.opp (X.1.rot u), X.1.opp v], X.2.out i = false → t i < t (nextPass X.1 i) :=
            fun i hi => hw i (by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
              rcases hi with h | h | h | h | h | h <;> simp [h])
          have key := descentValue_flipped_step L (h₁ := h₂) (h₂ := h₃) (h₃ := h₁) hX hn ht hvw
            hwu hvu v.1 (homflyValue_smoothed_corner L hX hn hvw hwu hvu hov)
            (ih _ (hk ▸ card_badSet_switched hb) (switched X v.1) t v w u h₂ h₃ h₁ rfl
              (isPlanar_switched hX v.1) hn (isMarking_switched ht v.1) hvw hwu hvu
              (fun h => hov (by rw [← ew, ← eu]; exact h.2)) hw')
          exact (descentValue_conjEdge_congr a z δ _ X
            (X.1.trianglePerm_rotate huv hvw huw).symm (X.2.out_trianglePerm h₁ h₂ h₃)
            (X.2.out_trianglePerm h₂ h₃ h₁) t).trans key
        · -- the corner `w`: the triangle is read from `w`
          have eu : (switched X w.1).1.isOver u = X.1.isOver u := if_neg huw
          have ev : (switched X w.1).1.isOver v = X.1.isOver v := if_neg hvw
          have hw' : ∀ i ∈ [X.1.opp (X.1.rot w), X.1.opp u, X.1.opp (X.1.rot u), X.1.opp v,
              X.1.opp (X.1.rot v), X.1.opp w], X.2.out i = false → t i < t (nextPass X.1 i) :=
            fun i hi => hw i (by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
              rcases hi with h | h | h | h | h | h <;> simp [h])
          have key := descentValue_flipped_step L (h₁ := h₃) (h₂ := h₁) (h₃ := h₂) hX hn ht hwu
            huv hwv w.1 (homflyValue_smoothed_corner L hX hn hwu huv hwv hov)
            (ih _ (hk ▸ card_badSet_switched hb) (switched X w.1) t w u v h₃ h₁ h₂ rfl
              (isPlanar_switched hX w.1) hn (isMarking_switched ht w.1) hwu huv hwv
              (fun h => hov (by rw [← eu, ← ev]; exact h.2)) hw')
          exact (descentValue_conjEdge_congr a z δ _ X
            ((X.1.trianglePerm_rotate huv hvw huw).symm.trans
              (X.1.trianglePerm_rotate hvw hwu hvu).symm) (X.2.out_trianglePerm h₁ h₂ h₃)
            (X.2.out_trianglePerm h₃ h₁ h₂) t).trans key

/-- For every marking of a diagram with a triangle whose strands lie in
three layers, the diagram flipped at the triangle has a marking that gives the same value. -/
theorem descentValue_flip (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (L : InvariantUpTo a z δ n)
    {X : Σ D : PD, D.Orientation} (hX : X.1.IsPlanar) (hn : X.1.numCrossings = n + 1)
    {t : X.1.Dart → ℕ} (ht : IsMarking X t) {u v w : X.1.Dart}
    (h₁ : X.1.edge (X.1.rot u) = v) (h₂ : X.1.edge (X.1.rot v) = w)
    (h₃ : X.1.edge (X.1.rot w) = u) (huv : u.1 ≠ v.1) (hvw : v.1 ≠ w.1) (huw : u.1 ≠ w.1)
    (hleg : ¬ (X.1.isOver u = X.1.isOver v ∧ X.1.isOver v = X.1.isOver w)) :
    ∃ s : X.1.Dart → ℕ, IsMarking (flipped X h₁ h₂ h₃) s ∧
      descentValue a z δ (homflyValue a z δ) (flipped X h₁ h₂ h₃) s =
        descentValue a z δ (homflyValue a z δ) X t := by
  obtain ⟨t', ht', hv, hr⟩ := exists_marking_rise_list hδ L hX hn ht _
    (triangle_first_passages huv hvw huw h₁ h₂ h₃)
  exact ⟨t' ∘ X.1.trianglePerm u v w, IsMarking.flipped huv hvw huw h₁ h₂ h₃ ht',
    (descentValue_flipped L _ X t' u v w h₁ h₂ h₃ rfl hX hn ht' huv hvw huw hleg hr).trans hv⟩

end Flip

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
