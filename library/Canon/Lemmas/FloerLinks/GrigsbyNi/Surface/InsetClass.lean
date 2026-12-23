/-
Lemmas only: the inset of a curve along fans at its vertices is in the class of the curve.
-/
import Canon.Lemmas.FloerLinks.Detection.Refinement.Curve
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Detour

/-!
# The class of the inset of a curve

Let a fan of neighbours run at every vertex of a curve from the edge it comes by to the edge it
leaves by, as the squares of a surface with this boundary do.  In the lattice refined three times
the curve is three points a vertex.  These are exchanged, vertex by vertex, for the detours, and
then the two points left on every edge are cut off by a push backwards.  What remains is the
inset of the curve: the detours one after the other, and it is in the class of the curve.

## Main results

* `FloerLinks.GrigsbyNi.hasCurveClass_inset`
-/

open scoped Manifold
open Grid.Cubical PolyLink

namespace FloerLinks.GrigsbyNi

open FloerLinks.Detection (HasCurveClass edgePoint edgePoint_zero edgePoint_self scaled
  refinedCurve refinedNext mem_refinedCurve refinedNext_edgePoint)

variable {n : ℕ} {S : Finset Vertex} {next : Equiv.Perm Vertex} {L : Knot.Link 𝓘(ℝ, R3) R3 n}
  {l l' : List Vertex} {r : Vertex → Vertex → Prop}

/-- Successive vertices of a list, read on. -/
theorem forall_zip_iff_isChain : ∀ (t : List Vertex) (x y : Vertex),
    (∀ e ∈ (x :: t).zip (t ++ [y]), r e.1 e.2) ↔ (x :: t ++ [y]).IsChain r
  | [], x, y => by simp
  | a :: t, x, y => by
    simp only [List.cons_append, List.zip_cons_cons, List.forall_mem_cons, List.isChain_cons_cons]
    rw [forall_zip_iff_isChain t a y]
    simp

/-- Successive vertices round a list are a chain back to the first. -/
theorem forall_rotate_iff_isChain (x : Vertex) (t : List Vertex) :
    (∀ e ∈ (x :: t).zip ((x :: t).rotate 1), r e.1 e.2) ↔ (x :: t ++ [x]).IsChain r := by
  rw [List.rotate_cons_succ, List.rotate_zero]
  exact forall_zip_iff_isChain t x x

/-- Rotated lists stay rotated when each vertex is replaced by a block. -/
theorem isRotated_flatMap (f : Vertex → List Vertex) (h : l ~r l') :
    l.flatMap f ~r l'.flatMap f := by
  obtain ⟨k, rfl⟩ := h
  rw [← List.rotate_mod]
  rcases l.eq_nil_or_concat' with rfl | ⟨a, b, hab⟩
  · simp
  have hk : k % l.length ≤ l.length := (Nat.mod_lt _ (by simp [hab])).le
  rw [List.rotate_eq_drop_append_take hk, List.flatMap_append]
  conv_lhs => rw [← List.take_append_drop (k % l.length) l, List.flatMap_append]
  exact List.isRotated_append

/-- Blocks along a cycle of successors form a cycle when they do so inside and at the joints. -/
theorem forall_rotate_flatMap {next' : Equiv.Perm Vertex} {f : Vertex → List Vertex}
    (hl : ∀ e ∈ l.zip (l.rotate 1), next e.1 = e.2) (hne : ∀ v ∈ l, f v ≠ [])
    (hin : ∀ v ∈ l, (f v).IsChain fun x y => next' x = y)
    (hout : ∀ v ∈ l, ∀ x ∈ (f v).getLast?, ∀ y ∈ (f (next v)).head?, next' x = y) :
    ∀ e ∈ (l.flatMap f).zip ((l.flatMap f).rotate 1), next' e.1 = e.2 := by
  rcases l with _ | ⟨v, t⟩
  · simp
  obtain ⟨a, as, has⟩ := List.exists_cons_of_ne_nil (hne v (by simp))
  rw [List.flatMap_cons, has, List.cons_append,
    forall_rotate_iff_isChain (r := fun x y => next' x = y)]
  have key : (((v :: t).map f ++ [[a]]).flatten).IsChain fun x y => next' x = y := by
    have h0 : [] ∉ (v :: t).map f ++ [[a]] := by simpa using hne
    rw [List.isChain_flatten h0]
    refine ⟨fun b hb => ?_, ?_⟩
    · rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hb
        exact hin u hu
      · rw [List.mem_singleton] at hb
        simp [hb]
    have hch := (forall_rotate_iff_isChain (r := fun a b => next a = b) v t).1 hl
    have htwo : ((v :: t ++ [v]).map f).IsChain fun b b' =>
        ∀ x ∈ b.getLast?, ∀ y ∈ b'.head?, next' x = y := by
      rw [List.isChain_map]
      refine hch.imp_of_mem_imp fun u w hu _ (e : next u = w) => e ▸ hout u ?_
      simpa [or_comm] using hu
    rw [List.map_append, List.map_singleton] at htwo
    rw [List.isChain_append] at htwo ⊢
    refine ⟨htwo.1, List.IsChain.singleton _, fun b hb b' hb' => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
    subst hb'
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    exact htwo.2.2 b hb (f v) rfl x hx y (by rw [has]; simp [hy])
  simpa [List.flatMap_def, has] using key

/-- A cycle of successors is determined by any of its vertices. -/
theorem isRotated_of_common {x : Vertex} (hl : l.Nodup) (hl' : l'.Nodup)
    (h : ∀ e ∈ l.zip (l.rotate 1), next e.1 = e.2)
    (h' : ∀ e ∈ l'.zip (l'.rotate 1), next e.1 = e.2) (hx : x ∈ l) (hx' : x ∈ l') : l ~r l' := by
  have key : ∀ l : List Vertex, l.Nodup → (∀ e ∈ l.zip (l.rotate 1), next e.1 = e.2) → x ∈ l →
      ∃ t, l ~r x :: t ∧ next^[t.length + 1] x = x ∧
        ∀ r, (hr : r < t.length + 1) → (x :: t)[r] = next^[r] x ∧ (next^[r] x = x → r = 0) := by
    intro l hl h hx
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
    have hrot : (s ++ x :: t) ~r x :: (t ++ s) := List.isRotated_append
    have hstep : ∀ r, (hr : r < (x :: (t ++ s)).length) → next (x :: (t ++ s))[r] =
        (x :: (t ++ s))[(r + 1) % (x :: (t ++ s)).length]'(Nat.mod_lt _ (by simp)) := fun r hr =>
      h (_, _) ((mem_zip_rotate_of_isRotated hrot).2 (List.mem_iff_getElem.2
        ⟨r, by simpa using hr, by rw [List.getElem_zip, List.getElem_rotate]⟩))
    have hget : ∀ r, (hr : r < (t ++ s).length + 1) → (x :: (t ++ s))[r] = next^[r] x := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        intro hr
        rw [Function.iterate_succ_apply', ← ih (by omega), hstep r (by simp at hr ⊢; omega)]
        simp only [List.length_cons, Nat.mod_eq_of_lt hr]
    refine ⟨t ++ s, hrot, ?_, fun r hr => ⟨hget r hr, fun e => ?_⟩⟩
    · rw [Function.iterate_succ_apply', ← hget _ (Nat.lt_succ_self _), hstep _ (by simp)]
      simp
    · by_contra hr0
      have := (hrot.nodup_iff.1 hl).getElem_inj_iff (hi := by simpa using hr) (hj := Nat.succ_pos _)
        |>.1 ((hget r hr).trans (e.trans (List.getElem_cons_zero ..).symm))
      exact hr0 this
  obtain ⟨t, ht, hp, hg⟩ := key l hl h hx
  obtain ⟨t', ht', hp', hg'⟩ := key l' hl' h' hx'
  have hlen : t.length = t'.length := by
    rcases lt_trichotomy t.length t'.length with hlt | heq | hgt
    · exact absurd ((hg' _ (by omega)).2 hp) (by omega)
    · exact heq
    · exact absurd ((hg _ (by omega)).2 hp') (by omega)
  have : x :: t = x :: t' := List.ext_getElem (by simp [hlen]) fun r h₁ h₂ => by
    rw [(hg r (by simpa using h₁)).1, (hg' r (by simpa using h₂)).1]
  exact (this ▸ ht).trans ht'.symm

/-- The three points of the refined curve at a vertex. -/
def refinedBlock (next : Equiv.Perm Vertex) (v : Vertex) : List Vertex :=
  [edgePoint 3 v (next.symm v) 1, scaled 3 v, edgePoint 3 v (next v) 1]

/-- The refined curve runs along the blocks of the cycles of the curve. -/
theorem exists_refinedBlocks (hc : IsCurve S next) (hL : HasCurveClass S next L) :
    ∃ (Q : Fin n → List Vertex) (P : Fin n → List Vertex), IsLatticeLink P ∧
      Knot.IsRoundedBy (latticeLink P) L ∧
      (∀ i, P i ~r (Q i).flatMap (refinedBlock next)) ∧ (∀ i, (Q i).Nodup) ∧
      (∀ i, ∀ e ∈ (Q i).zip ((Q i).rotate 1), next e.1 = e.2) ∧
      ∀ v, v ∈ S ↔ ∃ i, v ∈ Q i := by
  classical
  obtain ⟨P₀, hP₀, hS₀, hnext₀, -⟩ := id hL
  set S₁ := refinedCurve 3 S next
  set next₁ := refinedNext 3 hc
  have hS₁ : ∀ x, x ∈ S₁ ↔ ∃ a ∈ S, ∃ j < 3, x = edgePoint 3 a (next a) j :=
    fun _ => mem_refinedCurve
  have hstep : ∀ a ∈ S, ∀ j < 3,
      next₁ (edgePoint 3 a (next a) j) = edgePoint 3 a (next a) (j + 1) :=
    fun a ha j hj => refinedNext_edgePoint hc ha hj
  obtain ⟨P₁, hP₁, hP₁S, hP₁n, hP₁L⟩ :=
    hL.refine (M := 3) (by omega) (S' := S₁) hS₁ hstep
  have hin : ∀ i v, v ∈ P₀ i → v ∈ S := fun i v hv => (hS₀ v).2 ⟨i, hv⟩
  have hpre : ∀ {v}, v ∈ S → next.symm v ∈ S ∧
      edgePoint 3 v (next.symm v) 1 = edgePoint 3 (next.symm v) v 2 := fun {v} hv =>
    ⟨(hc.mem _).2 (by simpa using hv), (edgePoint_three_two _ _).symm⟩
  -- the blocks of a cycle of the curve are a cycle of the refined curve
  have hcyc : ∀ i, ∀ e ∈ ((P₀ i).flatMap (refinedBlock next)).zip
      (((P₀ i).flatMap (refinedBlock next)).rotate 1), next₁ e.1 = e.2 := fun i => by
    refine forall_rotate_flatMap (hnext₀ i) (fun v _ => by simp [refinedBlock]) (fun v hv => ?_)
      fun v hv x hx y hy => ?_
    · have hvS := hin i v hv
      have h₀ := hstep _ (hpre hvS).1 2 (by omega)
      have h₁ := hstep v hvS 0 (by omega)
      rw [Equiv.apply_symm_apply, ← (hpre hvS).2, edgePoint_self] at h₀
      rw [edgePoint_zero] at h₁
      simp [refinedBlock, h₀, h₁]
    · simp only [refinedBlock, List.getLast?_cons_cons, List.getLast?_singleton, List.head?_cons,
        Option.mem_def, Option.some.injEq] at hx hy
      rw [← hx, ← hy, Equiv.symm_apply_apply, hstep v (hin i v hv) 1 (by omega),
        edgePoint_three_two]
  -- the vertices of the blocks
  have hblock : ∀ x, (∃ v ∈ S, x ∈ refinedBlock next v) ↔ x ∈ S₁ := fun x => by
    rw [hS₁]
    constructor
    · rintro ⟨v, hv, hx⟩
      simp only [refinedBlock, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · refine ⟨next.symm v, (hpre hv).1, 2, by omega, ?_⟩
        rw [Equiv.apply_symm_apply]
        exact (hpre hv).2
      · exact ⟨v, hv, 0, by omega, (edgePoint_zero _ _ _).symm⟩
      · exact ⟨v, hv, 1, by omega, rfl⟩
    · rintro ⟨a, ha, j, hj, rfl⟩
      interval_cases j
      · exact ⟨a, ha, by simp [refinedBlock, edgePoint_zero]⟩
      · exact ⟨a, ha, by simp [refinedBlock]⟩
      · exact ⟨next a, (hc.mem a).1 ha, by simp [refinedBlock, edgePoint_three_two]⟩
  have hbox : ∀ v ∈ S, ∀ x ∈ refinedBlock next v, IsInBox v x := fun v hv x hx => by
    simp only [refinedBlock, List.mem_cons, List.not_mem_nil, or_false] at hx
    have := hc.adjacent _ (hpre hv).1
    rw [Equiv.apply_symm_apply] at this
    rcases hx with rfl | rfl | rfl
    exacts [isInBox_edgePoint this.symm, isInBox_scaled v,
      isInBox_edgePoint (hc.adjacent v hv)]
  have hnodup : ∀ i, ((P₀ i).flatMap (refinedBlock next)).Nodup := fun i => by
    rw [List.nodup_flatMap]
    refine ⟨fun v hv => ?_, (hP₀.nodup i).imp_of_mem fun {v w} hv hw hne x hx hx' =>
      hne ((hbox v (hin i v hv) x hx).unique (hbox w (hin i w hw) x hx'))⟩
    have hvS := hin i v hv
    have hadj := hc.adjacent _ (hpre hvS).1
    rw [Equiv.apply_symm_apply] at hadj
    have hne : next.symm v ≠ next v := fun e => hc.not_back v hvS (by
      rw [← e, Equiv.apply_symm_apply])
    simp [refinedBlock, edgePoint_one_ne hadj.symm, edgePoint_one_inj, hne,
      (edgePoint_one_ne (hc.adjacent v hvS)).symm]
  -- every component of the refined curve follows one of them
  have hmatch : ∀ i, ∃ k, P₁ i ~r (P₀ k).flatMap (refinedBlock next) := fun i => by
    obtain ⟨x, t, hxt⟩ := List.exists_cons_of_ne_nil (l := P₁ i)
      fun e => by simpa [e] using hP₁.three_le i
    have hx : x ∈ P₁ i := by simp [hxt]
    obtain ⟨v, hv, hxv⟩ := (hblock x).2 ((hP₁S x).2 ⟨i, hx⟩)
    obtain ⟨k, hk⟩ := (hS₀ v).1 hv
    exact ⟨k, isRotated_of_common (hP₁.nodup i) (hnodup k) (hP₁n i) (hcyc k) hx
      (List.mem_flatMap.2 ⟨v, hk, hxv⟩)⟩
  choose σ hσ using hmatch
  refine ⟨fun i => P₀ (σ i), P₁, hP₁, hP₁L, hσ, fun i => hP₀.nodup _, fun i => hnext₀ _,
    fun v => ⟨fun hv => ?_, fun ⟨i, hi⟩ => hin _ v hi⟩⟩
  obtain ⟨i, hi⟩ := (hP₁S (scaled 3 v)).1 ((hblock _).1 ⟨v, hv, by simp [refinedBlock]⟩)
  obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.1 ((hσ i).mem_iff.1 hi)
  obtain rfl := (isInBox_scaled v).unique (hbox w (hin _ w hw) _ hxw)
  exact ⟨i, hw⟩

/-- A rotated lattice link is in the same class. -/
theorem isRoundedBy_of_isRotated {P P' : Fin n → List Vertex}
    (h : Knot.IsRoundedBy (latticeLink P) L) (hrot : ∀ i, P i ~r P' i) :
    Knot.IsRoundedBy (latticeLink P') L :=
  h.of_isRotated fun i => (hrot i).map _

/-- Two points between `x` and `y` are cut off by a push backwards. -/
theorem exists_cut {P : Fin n → List Vertex} (hP : IsLatticeLink P)
    (hL : Knot.IsRoundedBy (latticeLink P) L) (i : Fin n) {x p q y : Vertex} {rest : List Vertex}
    (hrot : P i ~r x :: p :: q :: y :: rest) (hxy : Adjacent x y) (h3 : 1 ≤ rest.length) :
    IsLatticeLink (Function.update P i (x :: y :: rest)) ∧
      Knot.IsRoundedBy (latticeLink (Function.update P i (x :: y :: rest))) L := by
  set P₁ := Function.update P i (x :: p :: q :: y :: rest) with hP₁
  have hrot₁ : ∀ j, P j ~r P₁ j := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simpa [hP₁] using hrot
    · rw [hP₁, Function.update_of_ne hj]
  have h₁ := isLatticeLink_of_isRotated hP hrot₁
  have hnd := hrot.nodup_iff.1 (hP.nodup i)
  have hadj := fun e he => hP.adjacent i e ((mem_zip_rotate_of_isRotated hrot).2 he)
  simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.zip_cons_cons,
    List.mem_cons] at hadj
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hxp, hxq, hxy', hxr⟩, ⟨hpq, hpy, hpr⟩, ⟨hqy, hqr⟩, hyr, hr⟩ := hnd
  set P₂ := Function.update P i (x :: y :: rest) with hP₂
  have hsub : ∀ j v, v ∈ P₂ j → v ∈ P j := fun j v hv => by
    rcases eq_or_ne j i with rfl | hj
    · rw [hP₂, Function.update_self] at hv
      rw [hrot.mem_iff]
      simp only [List.mem_cons] at hv ⊢
      tauto
    · rwa [hP₂, Function.update_of_ne hj] at hv
  have h₂ : IsLatticeLink P₂ := by
    refine ⟨fun j => ?_, fun j => ?_, fun j k hjk v hj hk =>
      hP.disjoint j k hjk v (hsub j v hj) (hsub k v hk), fun j => ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simpa [hP₂] using h3
      · simpa [hP₂, hj] using hP.three_le j
    · rcases eq_or_ne j i with rfl | hj
      · simp [hP₂, hxy', hxr, hyr, hr]
      · simpa [hP₂, hj] using hP.nodup j
    · rcases eq_or_ne j i with rfl | hj
      · simp only [hP₂, Function.update_self, List.rotate_cons_succ, List.rotate_zero,
          List.cons_append, List.zip_cons_cons, List.mem_cons]
        rintro e (rfl | he)
        exacts [hxy, hadj e (.inr (.inr (.inr he)))]
      · simpa [hP₂, hj] using hP.adjacent j
  have hpush : IsSquarePush P₂ P₁ := by
    refine ⟨i, x, y, p, q, rest, by rw [hP₂, Function.update_self],
      ⟨hxy, hadj (x, p) (.inl rfl), hadj (p, q) (.inr (.inl rfl)),
        hadj (q, y) (.inr (.inr (.inl rfl))), hxq, hpy⟩, fun j => ?_, by simp [hP₁, hP₂]⟩
    rcases eq_or_ne j i with rfl | hj
    · simp [hP₂, Ne.symm hxp, hpy, hpr, Ne.symm hxq, hqy, hqr]
    · rw [hP₂, Function.update_of_ne hj]
      exact ⟨fun e => hP.disjoint j i hj p e (hrot.mem_iff.2 (by simp)),
        fun e => hP.disjoint j i hj q e (hrot.mem_iff.2 (by simp))⟩
  exact ⟨h₂, (h₂.isRoundedBy_iff_of_reflTransGen (.single hpush)).2.2
    (isRoundedBy_of_isRotated hL hrot₁)⟩

/-- Moving the first point of every block to the end of the block before rotates the list. -/
theorem isRotated_shift (g : Vertex → List Vertex) (A : Vertex → Vertex)
    (hl : ∀ e ∈ l.zip (l.rotate 1), next e.1 = e.2) :
    l.flatMap (fun v => A v :: g v) ~r l.flatMap (fun v => g v ++ [A (next v)]) := by
  rcases l with _ | ⟨x, t⟩
  · simp
  have key : ∀ (t : List Vertex) (x y : Vertex),
      (x :: t ++ [y]).IsChain (fun a b => next a = b) →
      (x :: t).flatMap (fun v => A v :: g v) ++ [A y] =
        A x :: (x :: t).flatMap (fun v => g v ++ [A (next v)]) := by
    intro t
    induction t with
    | nil =>
      intro x y h
      simp only [List.cons_append, List.nil_append, List.isChain_pair] at h
      simp [h]
    | cons a t ih =>
      intro x y h
      simp only [List.cons_append, List.isChain_cons_cons] at h
      rw [List.flatMap_cons, List.append_assoc, ih a y (by simpa using h.2)]
      simp [h.1]
  have h := key t x x ((forall_rotate_iff_isChain x t).1 hl)
  simp only [List.flatMap_cons, List.cons_append, List.cons.injEq, true_and] at h
  rw [List.flatMap_cons, List.flatMap_cons, ← h, List.cons_append]
  exact List.isRotated_append (l := [A x]) (l' := g x ++ t.flatMap fun v => A v :: g v)

/-- The detour of a fan is not empty. -/
theorem fanDetour_ne_nil {v : Vertex} {N : List Vertex} (h : 2 ≤ N.length) :
    fanDetour v N ≠ [] := by
  rcases N with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  all_goals simp [fanDetour] at *

/-- **The inset of a curve is in its class.** -/
theorem hasCurveClass_inset {S' : Finset Vertex} {next' : Equiv.Perm Vertex}
    {N : Vertex → List Vertex} (hc : IsCurve S next) (hL : HasCurveClass S next L)
    (hfan : ∀ v ∈ S, IsFanAt v (N v) ∧ (N v).head? = some (next.symm v) ∧
      (N v).getLast? = some (next v))
    (hstrip : ∀ v ∈ S, ∀ x ∈ (fanDetour v (N v)).getLast?,
      ∀ y ∈ (fanDetour (next v) (N (next v))).head?, Adjacent x y)
    (hS' : ∀ x, x ∈ S' ↔ ∃ v ∈ S, x ∈ fanDetour v (N v))
    (hin : ∀ v ∈ S, (fanDetour v (N v)).IsChain fun x y => next' x = y)
    (hout : ∀ v ∈ S, ∀ x ∈ (fanDetour v (N v)).getLast?,
      ∀ y ∈ (fanDetour (next v) (N (next v))).head?, next' x = y) :
    HasCurveClass S' next' L := by
  classical
  obtain ⟨Q, P, hP, hPL, hPQ, hQn, hQs, hQS⟩ := exists_refinedBlocks hc hL
  let D : Vertex → List Vertex := fun v => fanDetour v (N v)
  let A : Vertex → Vertex := fun v => edgePoint 3 v (next.symm v) 1
  let Z : Vertex → Vertex := fun v => edgePoint 3 v (next v) 1
  have hQin : ∀ i v, v ∈ Q i → v ∈ S := fun i v hv => (hQS v).2 ⟨i, hv⟩
  -- the cycles are disjoint and have three vertices
  have hQd : ∀ i j v, v ∈ Q i → v ∈ Q j → i = j := fun i j v hi hj => by
    by_contra hij
    exact hP.disjoint i j hij (scaled 3 v)
      ((hPQ i).mem_iff.2 (List.mem_flatMap.2 ⟨v, hi, by simp [refinedBlock]⟩))
      ((hPQ j).mem_iff.2 (List.mem_flatMap.2 ⟨v, hj, by simp [refinedBlock]⟩))
  have hhead : ∀ i v, v ∈ Q i → ∃ w u q, Q i ~r v :: w :: u :: q ∧ next v = w ∧
      v ∉ w :: u :: q := fun i v hv => by
    obtain ⟨s, t, hst⟩ := List.append_of_mem hv
    have hrot : Q i ~r v :: (t ++ s) := hst ▸ List.isRotated_append
    have hnx := fun e he => hQs i e ((mem_zip_rotate_of_isRotated hrot).2 he)
    have hnd := hrot.nodup_iff.1 (hQn i)
    have hnot := hc.not_back v (hQin i v hv)
    rcases hts : t ++ s with _ | ⟨w, _ | ⟨u, q⟩⟩ <;> rw [hts] at hrot hnx hnd
    · exact absurd (by simp [hnx (v, v) (by simp)]) hnot
    · exact absurd (by simp [hnx (v, w) (by simp), hnx (w, v) (by simp)]) hnot
    · exact ⟨w, u, q, hrot, hnx (v, w) (by simp), (List.nodup_cons.1 hnd).1⟩
  -- the corners exchanged one after the other
  let B : Finset Vertex → Vertex → List Vertex := fun T v =>
    if v ∈ T then A v :: (D v ++ [Z v]) else refinedBlock next v
  have hB : ∀ T ⊆ S, ∃ P', IsLatticeLink P' ∧ Knot.IsRoundedBy (latticeLink P') L ∧
      ∀ i, P' i ~r (Q i).flatMap (B T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have he : B ∅ = refinedBlock next := funext fun v => by simp [B]
      exact ⟨P, hP, hPL, by rw [he]; exact hPQ⟩
    | insert v T hvT ih =>
      intro hT
      rw [Finset.insert_subset_iff] at hT
      obtain ⟨P', hP', hL', hi'⟩ := ih hT.2
      obtain ⟨i, hvi⟩ := (hQS v).1 hT.1
      obtain ⟨w, u, q, hQv, -, hvq⟩ := hhead i v hvi
      obtain ⟨hN, hN₀, hN₁⟩ := hfan v hT.1
      obtain ⟨a, b, l, hab⟩ : ∃ a b l, N v = a :: b :: l := by
        rcases h : N v with _ | ⟨a, _ | ⟨b, l⟩⟩
        all_goals have := hN.two_le; simp [h] at this ⊢
      rw [hab] at hN
      obtain rfl : a = next.symm v := by simpa [hab] using hN₀
      have hlast : (b :: l).getLast (by simp) = next v := by
        simpa [hab, List.getLast?_eq_getLast_of_ne_nil] using hN₁
      have hrot : P' i ~r A v :: scaled 3 v ::
          edgePoint 3 v ((b :: l).getLast (by simp)) 1 :: (w :: u :: q).flatMap (B T) := by
        refine (hi' i).trans ?_
        have := isRotated_flatMap (B T) hQv
        simpa [hlast, B, hvT, refinedBlock, A] using this
      obtain ⟨P'', hP'', hL'', hne, hi''⟩ := exists_detour i l (next.symm v) b hN P' hP' hL' _ hrot
        fun y hy j hyj => by
          obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.1 ((hi' j).mem_iff.1 hyj)
          have hzS := hQin j z hz
          obtain ⟨hzN, hz₀, hz₁⟩ := hfan z hzS
          have hends : IsInBox z (A z) ∧ IsInBox z (Z z) :=
            ⟨isInBox_edgePoint (hzN.adjacent (List.mem_of_mem_head? hz₀)),
              isInBox_edgePoint (hzN.adjacent (List.mem_of_getLast? hz₁))⟩
          have hbox : IsInBox z y := by
            simp only [B] at hyz
            split at hyz
            · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hyz
              rcases hyz with rfl | h | rfl
              exacts [hends.1, hzN.isInBox h, hends.2]
            · simp only [refinedBlock, List.mem_cons, List.not_mem_nil, or_false] at hyz
              rcases hyz with rfl | rfl | rfl
              exacts [hends.1, isInBox_scaled z, hends.2]
          obtain rfl := (hN.isInBox hy).unique hbox
          obtain ⟨h₁, h₂, h₃⟩ := hN.notMem_ends hy
          rw [hlast] at h₃
          simp only [B, if_neg hvT, refinedBlock, List.mem_cons, List.not_mem_nil, or_false] at hyz
          rcases hyz with e | e | e
          exacts [h₂ e, h₁ e, h₃ e]
      refine ⟨P'', hP'', hL'', fun j => ?_⟩
      have hcongr : ∀ q : List Vertex, v ∉ q → q.flatMap (B (insert v T)) = q.flatMap (B T) :=
        fun q hq => List.flatMap_congr fun z hz => by
          have : z ≠ v := fun e => hq (e ▸ hz)
          simp [B, this]
      rcases eq_or_ne j i with rfl | hji
      · refine hi''.trans ?_
        refine List.IsRotated.trans ?_ (isRotated_flatMap (B (insert v T)) hQv).symm
        rw [List.flatMap_cons (x := v), hcongr _ hvq, hlast]
        simp [B, A, Z, D, hab, List.IsRotated.refl]
      · rw [hne j hji, hcongr _ fun hj => hji (hQd j i v hj hvi)]
        exact hi' j
  obtain ⟨P₁, hP₁, hL₁, hi₁⟩ := hB S subset_rfl
  -- the points left on the edges cut off one pair after the other
  let C : Finset Vertex → Vertex → List Vertex := fun T v =>
    D v ++ if v ∈ T then [] else [Z v, A (next v)]
  have hD : ∀ v ∈ S, ∃ d x, D v = d ++ [x] ∧ ∀ m : List Vertex, ∃ y m', D v ++ m = y :: m' ∧
      y ∈ (D v).head? ∧ m'.length + 1 = (D v).length + m.length := fun v hv => by
    have h := fanDetour_ne_nil (v := v) (hfan v hv).1.two_le
    obtain ⟨d, x, hdx⟩ := (D v).eq_nil_or_concat'.resolve_left h
    obtain ⟨y, t, hyt⟩ := List.exists_cons_of_ne_nil (l := D v) h
    exact ⟨d, x, hdx, fun m => ⟨y, t ++ m, by simp [hyt], by simp [hyt], by simp [hyt]; omega⟩⟩
  have hC : ∀ T ⊆ S, ∃ P', IsLatticeLink P' ∧ Knot.IsRoundedBy (latticeLink P') L ∧
      ∀ i, P' i ~r (Q i).flatMap (C T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine fun _ => ⟨P₁, hP₁, hL₁, fun i => (hi₁ i).trans ?_⟩
      have e : (Q i).flatMap (B S) = (Q i).flatMap fun v => A v :: (D v ++ [Z v]) :=
        List.flatMap_congr fun v hv => by simp [B, hQin i v hv]
      have e' : (Q i).flatMap (C ∅) = (Q i).flatMap fun v => D v ++ [Z v] ++ [A (next v)] :=
        List.flatMap_congr fun v _ => by simp [C]
      rw [e, e']
      exact isRotated_shift _ _ (hQs i)
    | insert v T hvT ih =>
      intro hT
      rw [Finset.insert_subset_iff] at hT
      obtain ⟨P', hP', hL', hi'⟩ := ih hT.2
      obtain ⟨i, hvi⟩ := (hQS v).1 hT.1
      obtain ⟨w, u, q, hQv, hw, hvq⟩ := hhead i v hvi
      have hwS : w ∈ S := hw ▸ (hc.mem v).1 hT.1
      obtain ⟨d, x, hdx, -⟩ := hD v hT.1
      obtain ⟨y, m, hym, hy, hlen⟩ := (hD w hwS).choose_spec.choose_spec.2
        ((if w ∈ T then [] else [Z w, A (next w)]) ++ (u :: q).flatMap (C T))
      have hu : D u ≠ [] := fanDetour_ne_nil
        (hfan u (hQin i u (hQv.mem_iff.2 (by simp)))).1.two_le
      have h3 : 1 ≤ (m ++ d).length := by
        have := List.length_pos_iff.2 (fanDetour_ne_nil (v := w) (hfan w hwS).1.two_le)
        simp only [D] at hu
        have := List.length_pos_iff.2 hu
        simp only [List.length_append, List.flatMap_cons, C, D] at hlen ⊢
        omega
      have hrot : P' i ~r x :: Z v :: A (next v) :: y :: (m ++ d) := by
        refine (hi' i).trans ((isRotated_flatMap (C T) hQv).trans ?_)
        have e : (v :: w :: u :: q).flatMap (C T) = d ++ (x :: Z v :: A (next v) :: y :: m) := by
          rw [← hym]
          simp [C, hvT, hdx]
        rw [e]
        exact List.isRotated_append
      have hxy : Adjacent x y := hstrip v hT.1 x
        (show x ∈ (D v).getLast? by rw [hdx]; simp) y (hw ▸ hy)
      obtain ⟨hP'', hL''⟩ := exists_cut hP' hL' i hrot hxy h3
      refine ⟨_, hP'', hL'', fun j => ?_⟩
      have hcongr : ∀ q : List Vertex, v ∉ q → q.flatMap (C (insert v T)) = q.flatMap (C T) :=
        fun q hq => List.flatMap_congr fun z hz => by
          have : z ≠ v := fun e => hq (e ▸ hz)
          simp [C, this]
      rcases eq_or_ne j i with rfl | hji
      · rw [Function.update_self]
        refine List.IsRotated.trans ?_ (isRotated_flatMap (C (insert v T)) hQv).symm
        have e : (v :: w :: u :: q).flatMap (C (insert v T)) = d ++ (x :: y :: m) := by
          rw [List.flatMap_cons, hcongr _ hvq, ← hym]
          simp [C, hdx]
        rw [e]
        exact List.isRotated_append (l := x :: y :: m) (l' := d)
      · rw [Function.update_of_ne hji, hcongr _ fun hj => hji (hQd j i v hj hvi)]
        exact hi' j
  obtain ⟨P₂, hP₂, hL₂, hi₂⟩ := hC S subset_rfl
  have hfin : ∀ i, (Q i).flatMap (C S) = (Q i).flatMap D := fun i =>
    List.flatMap_congr fun v hv => by simp [C, hQin i v hv]
  refine ⟨P₂, hP₂, fun x => ?_, fun i e he => ?_, hL₂⟩
  · rw [hS']
    constructor
    · rintro ⟨v, hv, hx⟩
      obtain ⟨i, hi⟩ := (hQS v).1 hv
      exact ⟨i, (hi₂ i).mem_iff.2 (hfin i ▸ List.mem_flatMap.2 ⟨v, hi, hx⟩)⟩
    · rintro ⟨i, hx⟩
      obtain ⟨v, hv, hxv⟩ := List.mem_flatMap.1 (hfin i ▸ (hi₂ i).mem_iff.1 hx)
      exact ⟨v, hQin i v hv, hxv⟩
  · refine forall_rotate_flatMap (hQs i)
      (fun v hv => fanDetour_ne_nil (hfan v (hQin i v hv)).1.two_le)
      (fun v hv => hin v (hQin i v hv)) (fun v hv => hout v (hQin i v hv)) e ?_
    exact hfin i ▸ (mem_zip_rotate_of_isRotated (hi₂ i)).1 he

end FloerLinks.GrigsbyNi
