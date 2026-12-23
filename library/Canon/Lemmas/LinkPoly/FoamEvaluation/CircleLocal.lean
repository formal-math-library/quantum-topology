/-
The circles of two pigments at a vertex of a coloured closed foam.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkDarts

/-!
# Circles of two pigments at a vertex

The bindings at which two pigments part, as thick sides, are directed from the head to the tail of
the thick side. At every vertex at most one of them comes in and at most one goes out, one does if
the other does, and then both have the same sign. So they form circles and the circles are
uniformly signed, as the source's lemma on monochrome and bichrome surfaces says.

* `GlFoam.Colouring.circleSide_eq_of_point_eq`: at most one in and at most one out.
* `GlFoam.Colouring.exists_circleSide_succ`, `GlFoam.Colouring.exists_circleSide_pred`.
* `GlFoam.Colouring.isPositiveSide_succ_iff`: consecutive bindings have one sign.
-/

namespace GlFoam

open Triangulation Foam

variable {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}

namespace Colouring

variable (c : Colouring N F) {i j : Fin N}

/-- The darts at a vertex. -/
def dartsAt (F : Foam α) (v : α) : Finset F.Dart :=
  Finset.univ.filter fun d => dartPoint F.vertex d = v

open scoped Classical in
/-- The thick darts at a vertex whose side lies on a circle of the two pigments. -/
noncomputable def circleDarts (i j : Fin N) (v : α) : Finset F.Dart :=
  (dartsAt F v).filter fun d => c.IsCircleSide i j d.1

/-- A sum over the darts at a vertex that cancels at every corner is zero. -/
theorem sum_dartsAt_eq_zero {M : Type*} [AddCommGroup M] (v : α) (a : F.Dart → M)
    (h : ∀ d, dartPoint F.vertex d = v → a d + a (otherCorner d) = 0) :
    ∑ d ∈ dartsAt F v, a d = 0 :=
  Finset.sum_involution (fun d _ => otherCorner d)
    (fun d hd => h d (Finset.mem_filter.1 hd).2)
    (fun d _ _ he => dartNode_otherCorner_ne d (congrArg dartNode he))
    (fun d hd => by simpa [dartsAt, dartPoint_otherCorner] using hd)
    (fun d _ => otherCorner_otherCorner d)

open scoped Classical in
/-- A sum over the darts at a vertex that cancels at every point of the link off the circles of
two pigments is the sum at the points on the circles. -/
theorem sum_dartsAt_eq_sum_circleDarts (hF : F.IsClosed) {M : Type*} [AddCommGroup M] (v : α)
    (a : F.Dart → M)
    (hreg : ∀ d e, dartPoint F.vertex d = v → Triangulation.IsRegular F.vertex d.1 →
      e ∈ dartsWith d → e ≠ d → e.2 = !d.2 → a d + a e = 0)
    (hbind : ∀ s b, dartPoint F.vertex (s, b) = v → IsThick F.vertex F.prev s →
      ¬ c.IsCircleSide i j s →
      a (s, b) + (a (F.prev s, !b) + a (F.prev (F.prev s), !b)) = 0) :
    ∑ d ∈ dartsAt F v, a d = ∑ d ∈ c.circleDarts i j v,
      (a d + (a (F.prev d.1, !d.2) + a (F.prev (F.prev d.1), !d.2))) := by
  have hgroup : ∀ s b, IsThick F.vertex F.prev s → ∑ e ∈ dartsWith (s, b), a e =
      a (s, b) + (a (F.prev s, !b) + a (F.prev (F.prev s), !b)) := by
    intro s b hs
    obtain ⟨h1, h2, h3, -⟩ := sidesAlong_of_binding hs.1
    rw [dartsWith_of_thick hs b, Finset.sum_insert (by simp [h1.symm, h2.symm]),
      Finset.sum_pair (by simp [h3.symm])]
  have hfib : ∀ d, dartPoint F.vertex d = v →
      (dartsAt F v).filter (fun e => dartNode e = dartNode d) = dartsWith d := by
    intro d hd
    ext e
    simp [dartsAt, mem_dartsWith, hd]
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun d (hd : d ∈ dartsAt F v) => Finset.mem_image_of_mem dartNode hd)]
  have hinj : ∀ d ∈ c.circleDarts i j v, ∀ d' ∈ c.circleDarts i j v,
      dartNode d = dartNode d' → d = d' := by
    intro d hd d' hd' h
    simp only [circleDarts, Finset.mem_filter, dartsAt, Finset.mem_univ, true_and] at hd hd'
    have he : edge F.vertex d'.1 = edge F.vertex d.1 := by
      rw [edge_eq, edge_eq, hd.1, hd'.1, h]
    obtain ⟨x, -, hx⟩ := existsUnique_thick hd.2.1.1
    exact dart_ext ((hx d.1 ⟨hd.2.1, rfl⟩).trans (hx d'.1 ⟨hd'.2.1, he⟩).symm)
      (hd.1.trans hd'.1.symm)
  have hsub : (c.circleDarts i j v).image dartNode ⊆ (dartsAt F v).image dartNode :=
    Finset.image_subset_image (Finset.filter_subset _ _)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [circleDarts, Finset.mem_filter, dartsAt, Finset.mem_univ, true_and] at hd
    rw [hfib d hd.1, hgroup d.1 d.2 hd.2.1]
  · intro z hz hzn
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hz
    have hdv := (Finset.mem_filter.1 hd).2
    rw [hfib d hdv]
    rcases dartsWith_cases hF d with ⟨e, hr, hne, he2, heq⟩ | ⟨s, b, hs, hm, -⟩
    · rw [heq, Finset.sum_pair (fun h => hne (by rw [h]))]
      exact hreg d e hdv hr (by rw [heq]; simp) (fun h => hne (by rw [h])) he2
    · obtain ⟨h1, h2⟩ := mem_dartsWith.1 hm
      have heq : dartsWith d = dartsWith (s, b) := by
        ext e
        simp only [mem_dartsWith, h1, h2]
      rw [heq, hgroup s b hs]
      refine hbind s b (h1.trans hdv) hs fun hc => hzn ?_
      rw [← h2]
      exact Finset.mem_image_of_mem dartNode (by simp [circleDarts, dartsAt, h1.trans hdv, hc])

/-- The sign of a dart: one when its side starts at its point. -/
def dartSign (d : F.Dart) : ℤ := if d.2 then 1 else -1

/-- A circle side carries both pigments, and each of them on one thin side. -/
theorem pigments_of_circleSide {s : F.Side} (hs : c.IsCircleSide i j s) :
    i ∈ c.pigments s.1 ∧ j ∈ c.pigments s.1 ∧
      ((i ∈ c.pigments (F.prev s).1 ∧ i ∉ c.pigments (F.prev (F.prev s)).1 ∧
          j ∉ c.pigments (F.prev s).1 ∧ j ∈ c.pigments (F.prev (F.prev s)).1) ∨
        (i ∉ c.pigments (F.prev s).1 ∧ i ∈ c.pigments (F.prev (F.prev s)).1 ∧
          j ∈ c.pigments (F.prev s).1 ∧ j ∉ c.pigments (F.prev (F.prev s)).1)) := by
  obtain ⟨ht, h⟩ := hs
  have hd := Finset.disjoint_left.1 (c.disjoint_pigments_thin ht)
  rw [c.mem_pigments_thick ht, c.mem_pigments_thick ht]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl h1, Or.inr h2, Or.inl ⟨h1, hd h1, fun h => hd h h2, h2⟩⟩
  · exact ⟨Or.inr h2, Or.inl h1, Or.inr ⟨fun h => hd h h2, h2, h1, hd h1⟩⟩

/-- Off the circles the pigments at a binding avoid parting. -/
theorem not_parted {s : F.Side} (hs : IsThick F.vertex F.prev s) (h : ¬ c.IsCircleSide i j s) :
    ¬ (i ∈ c.pigments (F.prev s).1 ∧ j ∈ c.pigments (F.prev (F.prev s)).1) ∧
      ¬ (j ∈ c.pigments (F.prev s).1 ∧ i ∈ c.pigments (F.prev (F.prev s)).1) :=
  ⟨fun h' => h ⟨hs, Or.inl h'⟩, fun h' => h ⟨hs, Or.inr h'⟩⟩

/-- As many circle bindings come into a vertex as go out of it. -/
theorem card_circleDarts_eq (hF : F.IsClosed) (v : α) :
    ((c.circleDarts i j v).filter (fun d => d.2 = true)).card =
      ((c.circleDarts i j v).filter (fun d => ¬ d.2 = true)).card := by
  classical
  let u : Fin F.numTriangles → ℤ :=
    fun t => if i ∈ c.pigments t ∧ j ∉ c.pigments t then 1 else 0
  let a : F.Dart → ℤ := fun d => dartSign d * u d.1.1
  have h0 : ∑ d ∈ dartsAt F v, a d = 0 := by
    refine sum_dartsAt_eq_zero v a fun d _ => ?_
    show dartSign d * u d.1.1 + dartSign (otherCorner d) * u (otherCorner d).1.1 = 0
    rw [otherCorner_fst, ← add_mul, dartSign, dartSign, otherCorner_snd]
    cases d.2 <;> simp
  rw [c.sum_dartsAt_eq_sum_circleDarts (i := i) (j := j) hF v a ?_ ?_] at h0
  · have h1 : ∀ d ∈ c.circleDarts i j v,
        a d + (a (F.prev d.1, !d.2) + a (F.prev (F.prev d.1), !d.2)) = -dartSign d := by
      intro d hd
      obtain ⟨hi, hj, h⟩ := c.pigments_of_circleSide (Finset.mem_filter.1 hd).2
      rcases h with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> cases hb : d.2 <;>
        simp [a, u, dartSign, *]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter_add_sum_filter_not _
      (fun d : F.Dart => d.2 = true)] at h0
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) (fun d hd => by
        simp [dartSign, (Finset.mem_filter.1 hd).2]),
      Finset.sum_congr rfl (s₁ := (c.circleDarts i j v).filter fun d => ¬ d.2 = true)
        (g := fun _ => (1 : ℤ)) (fun d hd => by simp [dartSign, (Finset.mem_filter.1 hd).2]),
      Finset.sum_const, Finset.sum_const] at h0
    simp only [nsmul_eq_mul, mul_neg, mul_one] at h0
    omega
  · intro d e _ hr he _ h2
    have hp := c.pigments_eq_of_regular hr (mem_dartsWith_iff.1 he).1
    simp only [a, u, dartSign, hp, h2]
    split_ifs <;> cases hd : d.2 <;> simp_all
  · intro s b _ hs hn
    obtain ⟨n1, n2⟩ := c.not_parted hs hn
    have hd := Finset.disjoint_left.1 (c.disjoint_pigments_thin hs)
    simp only [a, u, dartSign, c.mem_pigments_thick hs]
    by_cases hi1 : i ∈ c.pigments (F.prev s).1 <;>
      by_cases hi2 : i ∈ c.pigments (F.prev (F.prev s)).1 <;>
      by_cases hj1 : j ∈ c.pigments (F.prev s).1 <;>
      by_cases hj2 : j ∈ c.pigments (F.prev (F.prev s)).1 <;>
      cases b <;> simp_all

/-- Two circle bindings that both come into a vertex, or both leave it, are one: branch points
of its link that are joined through no further branch point look opposite ways. -/
theorem circleSide_eq_of_point_eq (hF : F.IsClosed) {s s' : F.Side} (b : Bool)
    (hs : c.IsCircleSide i j s) (hs' : c.IsCircleSide i j s')
    (h : dartPoint F.vertex (s, b) = dartPoint F.vertex (s', b)) : s = s' := by
  classical
  by_contra hne
  let v := dartPoint F.vertex (s, b)
  let u : Fin F.numTriangles → ℤ := fun t =>
    if i ∈ c.pigments t then (if j ∈ c.pigments t then -1 else 1)
    else (if j ∈ c.pigments t then 1 else 0)
  let g : F.Dart → ℤ := fun d => dartSign d * u d.1.1
  let τ : ℤ := if b then -1 else 1
  have hsides : ∀ x, c.IsCircleSide i j x → ∀ e ∈ dartsWith (x, b), g e = τ := by
    intro x hx e he
    rw [dartsWith_of_thick hx.1] at he
    obtain ⟨hi, hj, hp⟩ := c.pigments_of_circleSide hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      rcases hp with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      cases b <;> simp [g, u, τ, dartSign, *]
  let z : neighbours F.vertex v := ⟨dartNode (s, b), dartNode_mem_neighbours _⟩
  let z' : neighbours F.vertex v :=
    ⟨dartNode (s', b), by rw [show v = _ from h]; exact dartNode_mem_neighbours _⟩
  have hzz : z ≠ z' := by
    intro hz
    have he : edge F.vertex s' = edge F.vertex s := by
      have e1 := edge_eq (s, b)
      have e2 := edge_eq (s', b)
      rw [← h, ← show dartNode (s, b) = dartNode (s', b) from congrArg Subtype.val hz] at e2
      exact e2.trans e1.symm
    obtain ⟨x, -, hx⟩ := existsUnique_thick hs.1.1
    exact hne ((hx s ⟨hs.1, rfl⟩).trans (hx s' ⟨hs'.1, he⟩).symm)
  have hbr : ∀ (d : F.Dart), dartPoint F.vertex d = v → ∀ y : neighbours F.vertex v,
      (y : α) = dartNode d → IsBinding F.vertex d.1 →
      y ∈ branchPoints (linkGraph F.vertex v) := by
    intro d hd
    rw [← hd]
    intro y hy hb
    exact (mem_branchPoints_iff hF d hy).2 hb
  obtain ⟨-, -, -, -, hjoin⟩ := isInteriorLink_of_closed hF (s, b)
  obtain ⟨p₀, hp₀⟩ := hjoin z (hbr (s, b) rfl z rfl hs.1.1) z'
    (hbr (s', b) h.symm z' rfl hs'.1.1) hzz
  have key : ∀ {y w : neighbours F.vertex v} (p : (linkGraph F.vertex v).Walk y w),
      p.IsPath → y ≠ w →
      (∀ x ∈ p.support, x ≠ y → x ∈ branchPoints (linkGraph F.vertex v) → x = w) →
      (∀ d : F.Dart, dartPoint F.vertex d = v → dartNode d = y →
        (∃ x ∈ p.support, x ≠ y ∧ (x : α) = dartNode (otherCorner d)) → g d = τ) →
      ∃ d : F.Dart, dartPoint F.vertex d = v ∧ dartNode d = w ∧ g d = -τ := by
    intro y w p
    induction p with
    | nil => intro _ h; exact absurd rfl h
    | @cons y x w hadj q ih =>
      intro hpath hyw hclean hg
      obtain ⟨d, hdv, hdy, hdx⟩ := exists_dart_of_adj hadj
      obtain ⟨hq, hyq⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hpath
      have hxy : x ≠ y := hadj.ne'
      have hd1 : g d = τ := hg d hdv hdy ⟨x, by simp, hxy, hdx.symm⟩
      have hd2 : g (otherCorner d) = -τ := by
        rw [← hd1]
        show dartSign (otherCorner d) * u (otherCorner d).1.1 = -(dartSign d * u d.1.1)
        rw [otherCorner_fst, dartSign, dartSign, otherCorner_snd]
        cases d.2 <;> simp
      have hov : dartPoint F.vertex (otherCorner d) = v := by rw [dartPoint_otherCorner, hdv]
      by_cases hxw : x = w
      · exact ⟨_, hov, hxw ▸ hdx, hd2⟩
      refine ih hq hxw (fun x' hx' _ hb => hclean x' (by simp [hx'])
        (fun e => hyq (e ▸ hx')) hb) fun e hev hex hthird => ?_
      have hreg : Triangulation.IsRegular F.vertex (otherCorner d).1 :=
        (hF.regular_or_binding _).resolve_right fun hb =>
          hxw (hclean x (by simp) hxy (hbr _ hov x hdx.symm hb))
      obtain ⟨d', hd'ne, hd'b, heq⟩ := dartsWith_of_regular hreg
      have hm : e ∈ dartsWith (otherCorner d) :=
        mem_dartsWith.2 ⟨hev.trans hov.symm, hex.trans hdx.symm⟩
      rw [heq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · obtain ⟨x', hx', -, hx'n⟩ := hthird
        rw [otherCorner_otherCorner, hdy] at hx'n
        exact absurd ((Subtype.ext hx'n : x' = y) ▸ hx') hyq
      · have hd'm : e ∈ dartsWith (otherCorner d) := by rw [heq]; simp
        have hu : u e.1.1 = u (otherCorner d).1.1 := by
          simp only [u, c.pigments_eq_of_regular hreg (mem_dartsWith_iff.1 hd'm).1]
        have : g e = -g (otherCorner d) := by
          simp only [g, dartSign, hd'b, hu]
          cases (otherCorner d).2 <;> simp
        rw [this, hd2, neg_neg]
  obtain ⟨d, hdv, hdz, hdg⟩ := key p₀.bypass p₀.bypass_isPath hzz
    (fun x hx hxy hb => (hp₀ x (p₀.support_bypass_subset_support hx) hb).resolve_left hxy)
    (fun d hdv hdy _ => hsides s hs d (mem_dartsWith.2 ⟨hdv, hdy⟩))
  have := hsides s' hs' d (mem_dartsWith.2 ⟨hdv.trans h, hdz⟩)
  rw [hdg] at this
  cases b <;> simp [τ] at this

/-- The binding after a circle binding. -/
theorem exists_circleSide_succ (hF : F.IsClosed) {s : F.Side} (hs : c.IsCircleSide i j s) :
    ∃ s', c.IsCircleSide i j s' ∧ head F.vertex s' = tail F.vertex s := by
  classical
  have h : 0 < ((c.circleDarts i j (tail F.vertex s)).filter (fun d => d.2 = true)).card :=
    Finset.card_pos.2 ⟨(s, true), Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, hs⟩, rfl⟩⟩
  rw [c.card_circleDarts_eq hF] at h
  obtain ⟨⟨s', b⟩, hd⟩ := Finset.card_pos.1 h
  simp only [circleDarts, dartsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  obtain ⟨⟨hp, hc⟩, hb⟩ := hd
  refine ⟨s', hc, ?_⟩
  simpa [dartPoint, show b = false by simpa using hb] using hp

/-- The binding before a circle binding. -/
theorem exists_circleSide_pred (hF : F.IsClosed) {s : F.Side} (hs : c.IsCircleSide i j s) :
    ∃ s', c.IsCircleSide i j s' ∧ tail F.vertex s' = head F.vertex s := by
  classical
  have h : 0 < ((c.circleDarts i j (head F.vertex s)).filter (fun d => ¬ d.2 = true)).card :=
    Finset.card_pos.2 ⟨(s, false), Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, hs⟩, Bool.false_ne_true⟩⟩
  rw [← c.card_circleDarts_eq hF] at h
  obtain ⟨⟨s', b⟩, hd⟩ := Finset.card_pos.1 h
  simp only [circleDarts, dartsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  obtain ⟨⟨hp, hc⟩, hb⟩ := hd
  refine ⟨s', hc, ?_⟩
  simpa [dartPoint, show b = true from hb] using hp

/-- The parity count at a binding where two pigments do not part: `A`, `B` say that the first
pigment is on the one or the other thin facet, `C`, `D` the same of the second. -/
theorem parted_binding_sum (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (b : Bool) (q : ZMod 2) (h1 : A → B → False) (h2 : C → D → False) (h3 : ¬ (A ∧ D))
    (h4 : ¬ (C ∧ B)) :
    (if (A ∨ B ↔ C ∨ D) then 0 else q + if (A ∨ B) ∧ b = false then 1 else 0) +
      ((if (A ↔ C) then 0
        else (q + if b = true then (if A ∨ B then 1 else 0) + if B then 1 else 0
              else if A ∨ B then 1 else 0) + if A ∧ (!b) = false then 1 else 0) +
        if (B ↔ D) then 0
        else (q + if b = true then (if A ∨ B then 1 else 0)
              else (if A ∨ B then 1 else 0) + if A then 1 else 0) +
          if B ∧ (!b) = false then 1 else 0) = 0 := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;>
    cases b <;> simp_all <;> grind

/-- The two circle bindings at a vertex have one sign. -/
theorem isPositiveSide_succ_iff (hF : F.IsClosed) {s s' : F.Side}
    (hs : c.IsCircleSide i j s) (hs' : c.IsCircleSide i j s')
    (h : head F.vertex s' = tail F.vertex s) :
    c.IsPositiveSide i j s ↔ c.IsPositiveSide i j s' := by
  classical
  have hright : (i ∈ c.pigments (F.prev s).1 ↔ i ∈ c.pigments (F.prev s').1) := by
    let v := tail F.vertex s
    obtain ⟨f, hf⟩ := exists_sector hF (c.isUnitCycle_indicator i).toIsCycleWeight v
    let a : F.Dart → ZMod 2 := fun d =>
      if (i ∈ c.pigments d.1.1 ↔ j ∈ c.pigments d.1.1) then 0
      else f d + if i ∈ c.pigments d.1.1 ∧ d.2 = false then 1 else 0
    have hturn : ∀ d e, dartPoint F.vertex d = v → TurnsTo F.vertex F.prev d e →
        f e = f d + if i ∈ c.pigments d.1.1 then 1 else 0 := by
      intro d e hd he
      rw [(hf d hd).2 e he, indicator]
      split_ifs <;> simp
    have hgroup : ∀ x b, dartPoint F.vertex (x, b) = v → IsThick F.vertex F.prev x →
        f (F.prev x, !b) = f (x, b) +
          (if b then (if i ∈ c.pigments x.1 then 1 else 0) +
              (if i ∈ c.pigments (F.prev (F.prev x)).1 then 1 else 0)
            else (if i ∈ c.pigments x.1 then 1 else 0)) ∧
        f (F.prev (F.prev x), !b) = f (x, b) +
          (if b then (if i ∈ c.pigments x.1 then 1 else 0)
            else (if i ∈ c.pigments x.1 then 1 else 0) +
              (if i ∈ c.pigments (F.prev x).1 then 1 else 0)) := by
      intro x b hx hth
      obtain ⟨a1, a2, a3, a4⟩ := ends_of_thick hth
      have e1 := edge_prev hth.1
      have e2 := (edge_prev (isBinding_prev hth.1)).trans e1
      have hA := (dartPoint_not a1 a2 b).trans hx
      have hB := (dartPoint_not a3 a4 b).trans hx
      have k1 := not_isThick_prev hth
      have k2 := not_isThick_prev_prev hth
      have hb2 := isBinding_prev hth.1
      have hb3 := isBinding_prev hb2
      cases b
      · have t1 := hturn (x, false) (F.prev x, true) hx
          ⟨hA.trans hx.symm, e1, fun _ => Or.inl ⟨rfl, by simpa using hth⟩,
            fun h' => absurd hth.1 h'⟩
        have t2 := hturn (F.prev x, true) (F.prev (F.prev x), true) hA
          ⟨hB.trans hA.symm, e2.trans e1.symm, fun _ => Or.inl ⟨rfl, by simpa using k1⟩,
            fun h' => absurd hb2 h'⟩
        simp only [Bool.not_false, Bool.false_eq_true, if_false]
        exact ⟨t1, by rw [t2, t1]; exact add_assoc _ _ _⟩
      · have t1 := hturn (x, true) (F.prev (F.prev x), false) hx
          ⟨hB.trans hx.symm, e2, fun _ => Or.inr ⟨rfl, by simpa using hth⟩,
            fun h' => absurd hth.1 h'⟩
        have t2 := hturn (F.prev (F.prev x), false) (F.prev x, false) hB
          ⟨hA.trans hB.symm, e1.trans e2.symm,
            fun _ => Or.inr ⟨by rw [(F.prev_of_binding x hth.1).2.2],
              by simpa using k2⟩,
            fun h' => absurd hb3 h'⟩
        simp only [Bool.not_true, if_true]
        exact ⟨by rw [t2, t1]; exact add_assoc _ _ _, t1⟩
    have h0 : ∑ d ∈ dartsAt F v, a d = 0 := by
      refine sum_dartsAt_eq_zero v a fun d hd => ?_
      have ho := (hf d hd).1
      rw [indicator] at ho
      have : a (otherCorner d) = a d := by
        simp only [a, otherCorner_fst, ho, otherCorner_snd]
        by_cases hi : i ∈ c.pigments d.1.1 <;> by_cases hj : j ∈ c.pigments d.1.1 <;>
          cases d.2 <;> simp [hi, hj, add_assoc, CharTwo.add_self_eq_zero]
      rw [this, CharTwo.add_self_eq_zero]
    rw [c.sum_dartsAt_eq_sum_circleDarts (i := i) (j := j) hF v a ?_ ?_] at h0
    · have h1 : ∀ d ∈ c.circleDarts i j v,
          a d + (a (F.prev d.1, !d.2) + a (F.prev (F.prev d.1), !d.2)) =
            if i ∈ c.pigments (F.prev d.1).1 then 1 else 0 := by
        intro d hd
        obtain ⟨hdv, hc⟩ := Finset.mem_filter.1 hd
        obtain ⟨hi, hj, hp⟩ := c.pigments_of_circleSide hc
        obtain ⟨g1, g2⟩ := hgroup d.1 d.2 (Finset.mem_filter.1 hdv).2 hc.1
        simp only [a, g1, g2]
        rcases hp with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> cases hb : d.2 <;>
          simp [hi, hj, a1, a2, a3, a4] <;> grind
      have hK : c.circleDarts i j v = {(s, true), (s', false)} := by
        ext ⟨x, b⟩
        simp only [circleDarts, dartsAt, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hx, hc⟩
          cases b
          · exact Or.inr ⟨c.circleSide_eq_of_point_eq hF false hc hs'
              (hx.trans (by simp [dartPoint, v, h])), rfl⟩
          · exact Or.inl ⟨c.circleSide_eq_of_point_eq hF true hc hs
              (hx.trans (by simp [dartPoint, v])), rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨by simp [dartPoint, v], hs⟩
          · exact ⟨by simp [dartPoint, v, h], hs'⟩
      rw [Finset.sum_congr rfl h1, hK, Finset.sum_pair (by simp)] at h0
      by_cases hi : i ∈ c.pigments (F.prev s).1 <;>
        by_cases hi' : i ∈ c.pigments (F.prev s').1 <;> simp [hi, hi'] at h0 ⊢
    · intro d e hd hr he hne h2
      obtain ⟨x, hx, -⟩ := turnsTo_total hF d
      obtain ⟨hxm, hxd⟩ := turnsTo_regular hr hx
      obtain ⟨y, hy1, -, heq⟩ := dartsWith_of_regular hr
      rw [heq] at hxm he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxm he
      obtain rfl := (he.resolve_left hne).trans (hxm.resolve_left hxd).symm
      have hp := c.pigments_eq_of_regular hr (mem_dartsWith_iff.1 (turnsTo_regular hr hx).1).1
      have : a e = a d := by
        simp only [a, hp, hturn d e hd hx, h2]
        by_cases hi : i ∈ c.pigments d.1.1 <;> by_cases hj : j ∈ c.pigments d.1.1 <;>
          cases d.2 <;> simp [hi, hj, add_assoc, CharTwo.add_self_eq_zero]
      rw [this, CharTwo.add_self_eq_zero]
    · intro x b hx hth hn
      obtain ⟨g1, g2⟩ := hgroup x b hx hth
      obtain ⟨n1, n2⟩ := c.not_parted hth hn
      have hdA := fun (k : Fin N) (hk : k ∈ c.pigments (F.prev x).1) =>
        Finset.disjoint_left.1 (c.disjoint_pigments_thin hth) hk
      have hdi : i ∈ c.pigments (F.prev x).1 → i ∈ c.pigments (F.prev (F.prev x)).1 → False :=
        hdA i
      have hdj : j ∈ c.pigments (F.prev x).1 → j ∈ c.pigments (F.prev (F.prev x)).1 → False :=
        hdA j
      simp only [a, g1, g2, c.mem_pigments_thick hth]
      exact parted_binding_sum _ _ _ _ b (f (x, b)) hdi hdj n1 n2
  obtain ⟨-, -, hp⟩ := c.pigments_of_circleSide hs
  obtain ⟨-, -, hp'⟩ := c.pigments_of_circleSide hs'
  unfold IsPositiveSide
  tauto

end Colouring

end GlFoam
