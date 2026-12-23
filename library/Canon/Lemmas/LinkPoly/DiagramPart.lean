/-
The weighted sums of a link diagram, a part of which is smoothed first.
-/
import Canon.Lemmas.LinkPoly.EndMatching

/-!
# A part of a diagram in the sum by joining ends

The sum `RefinedNotions.EndMatching.total` over the smoothings of a diagram can be taken in two steps,
first at the crossings of a part of the diagram and then at the others.  Of the curves inside the
part only the number of circles and the matching of the end points of the part matter for the
second step.

## Main definitions and results

* `RefinedNotions.EndMatching.totalWith`: the sum over the smoothings of a part, for a given value of
  each matching that is left.
* `RefinedNotions.EndMatching.total_append`: the sum over a diagram in two steps.
* `RefinedNotions.EndMatching.glueAll_perm`: the order in which ends are joined does not matter.
* `RefinedNotions.EndMatching.totalWith_glueAll`: ends of a part may be joined before or after the
  crossings are smoothed.
* `RefinedNotions.EndMatching.totalWith_sumMap`: two parts side by side.
* `RefinedNotions.EndMatching.exists_part`: what the rest of a diagram sees of a part.
-/

namespace RefinedNotions.EndMatching

open StateSweep

section Glue

variable {X C R : Type*} [DecidableEq X]

/-- Joining two lists of pairs one after the other. -/
theorem glueAll_append (ps qs : List (X × X)) (M : X → X) :
    glueAll M (ps ++ qs) = glueAll (glueAll M ps) qs := by
  induction ps generalizing M with
  | nil => rfl
  | cons p r ih => rw [List.cons_append, glueAll, ih, glueAll]

omit [DecidableEq X] in
/-- Two free ends of one path are partners. -/
theorem IsMatching.eq_of_rel {E : Setoid X} {A : Set X} {M : X → X} (h : IsMatching E A M) {z w : X}
    (hz : z ∈ A) (hw : w ∈ A) (hne : w ≠ z) (hzw : E z w) : M z = w :=
  (((h.rel z hz w hw).1 hzw).resolve_left hne).symm

/-- Joining ends depends only on the pairs, not on their order. -/
theorem glueAll_perm {M : X → X} (hM : ∀ z, M (M z) = z) (hne : ∀ z, M z ≠ z)
    {ps qs : List (X × X)} (hpq : ps.Perm qs) (hnd : (endsOf ps).Nodup) :
    closed M ps = closed M qs ∧
      ∀ z ∉ endsOf ps, glueAll M ps z ∉ endsOf ps ∧ glueAll M qs z = glueAll M ps z := by
  have key : ∀ (Y : Type _) [Finite Y] [DecidableEq Y] {M : Y → Y}, (∀ z, M (M z) = z) →
      (∀ z, M z ≠ z) → ∀ {ps qs : List (Y × Y)}, ps.Perm qs → (endsOf ps).Nodup →
        closed M ps = closed M qs ∧
          ∀ z ∉ endsOf ps, glueAll M ps z ∉ endsOf ps ∧ glueAll M qs z = glueAll M ps z := by
    intro Y _ _ M hM hne ps qs hpq hnd
    have hp : (endsOf qs).Perm (endsOf ps) := (hpq.flatMap_right _).symm
    obtain ⟨h1, c1⟩ := (isMatching_pairsOf hM hne).glueAll ps hnd fun _ _ => trivial
    obtain ⟨h2, c2⟩ := (isMatching_pairsOf hM hne).glueAll qs (hp.nodup_iff.2 hnd)
      fun _ _ => trivial
    have hle : ∀ {ps qs : List (Y × Y)}, ps.Perm qs →
        join (pairsOf M hM) ps ≤ join (pairsOf M hM) qs := fun {ps qs} hpq => by
      obtain ⟨h1, h2⟩ := (join_le_iff (T := join (pairsOf M hM) qs) qs).1 le_rfl
      exact (join_le_iff _).2 ⟨h1, fun p hp => h2 p (hpq.mem_iff.1 hp)⟩
    rw [le_antisymm (hle hpq.symm) (hle hpq)] at h2 c2
    refine ⟨?_, fun z hz => ?_⟩
    · have := hpq.length_eq
      omega
    · have hz1 : z ∈ Set.univ \ {x | x ∈ endsOf ps} := ⟨trivial, hz⟩
      have hw := h1.mem z hz1
      exact ⟨hw.2, h2.eq_of_rel ⟨trivial, fun h => hz (hp.mem_iff.1 h)⟩
        ⟨trivial, fun h => hw.2 (hp.mem_iff.1 h)⟩ (h1.ne z hz1)
        ((h1.rel z hz1 _ hw).2 (Or.inr rfl))⟩
  -- only finitely many ends matter
  have hfin : ∀ z, closed M ps = closed M qs ∧
      (z ∉ endsOf ps → glueAll M ps z ∉ endsOf ps ∧ glueAll M qs z = glueAll M ps z) := fun z => by
    let S : Finset X :=
      insert z (insert (M z) ((endsOf ps).toFinset ∪ (endsOf ps).toFinset.image M))
    have hS : ∀ x ∈ S, M x ∈ S := fun x hx => by
      simp only [S, Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
        Finset.mem_image] at hx ⊢
      rcases hx with rfl | rfl | hx | ⟨y, hy, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (hM _)
      · exact Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ((hM y).symm ▸ hy)))
    have hzS : z ∈ S := Finset.mem_insert_self _ _
    let g : X → S := fun x => if hx : x ∈ S then ⟨x, hx⟩ else ⟨z, hzS⟩
    have hg : ∀ x ∈ S, (g x : X) = x := fun x hx => by simp [g, hx]
    have hps : ∀ rs : List (X × X), (∀ x ∈ endsOf rs, x ∈ S) →
        renamed (fun x : S => (x : X)) (renamed g rs) = rs := fun rs hrs => by
      simp only [renamed, List.map_map]
      refine (List.map_congr_left fun p hp => ?_).trans (List.map_id rs)
      have h1 : p.1 ∈ endsOf rs := List.mem_flatMap.2 ⟨p, hp, by simp⟩
      have h2 : p.2 ∈ endsOf rs := List.mem_flatMap.2 ⟨p, hp, by simp⟩
      exact Prod.ext (hg _ (hrs _ h1)) (hg _ (hrs _ h2))
    have hp : (endsOf qs).Perm (endsOf ps) := (hpq.flatMap_right _).symm
    have h1 := hps ps fun x hx => by simp [S, hx]
    have h2 := hps qs fun x hx => by simp [S, hp.mem_iff.1 hx]
    let M' : S → S := fun x => ⟨M x, hS x x.2⟩
    have hends : endsOf ps = (endsOf (renamed g ps)).map fun x : S => (x : X) := by
      conv_lhs => rw [← h1]
      simp [renamed, endsOf, List.flatMap_map, List.map_flatMap]
    have h3 := glueAll_renamed (M := M') (N := M) Subtype.val_injective fun _ => rfl
    obtain ⟨c1, c2⟩ := key S (M := M') (fun x => Subtype.ext (hM x))
      (fun x hx => hne x (congrArg Subtype.val hx)) (hpq.map fun p => (g p.1, g p.2))
      (List.Nodup.of_map _ (hends ▸ hnd))
    have c3 := (h3 (renamed g ps)).2
    have c4 := (h3 (renamed g qs)).2
    rw [h1] at c3
    rw [h2] at c4
    refine ⟨by rw [c3, c4]; exact c1, fun hz => ?_⟩
    have c5 := (h3 (renamed g ps)).1 ⟨z, hzS⟩
    have c6 := (h3 (renamed g qs)).1 ⟨z, hzS⟩
    rw [h1] at c5
    rw [h2] at c6
    obtain ⟨d1, d2⟩ := c2 ⟨z, hzS⟩ fun h => hz (hends ▸ List.mem_map.2 ⟨_, h, rfl⟩)
    refine ⟨fun h => d1 ?_, c6.trans ((congrArg Subtype.val d2).trans c5.symm)⟩
    rw [hends, c5] at h
    obtain ⟨y, hy, hyz⟩ := List.mem_map.1 h
    exact Subtype.ext hyz ▸ hy
  refine ⟨?_, fun z hz => (hfin z).2 hz⟩
  rcases ps with _ | ⟨p, r⟩
  · rw [hpq.nil_eq]
  · exact (hfin p.1).1

/-- Joining arcs of which only one end is joined: no circle closes, and the other ends become
partners. -/
theorem glueAll_short (ps : List (X × X)) {M : X → X} (hnd : (endsOf ps).Nodup)
    (hM : Set.InjOn M {x | x ∈ endsOf ps}) (hM' : ∀ x ∈ endsOf ps, M x ∉ endsOf ps) :
    closed M ps = 0 ∧
      (∀ p ∈ ps, glueAll M ps (M p.1) = M p.2 ∧ glueAll M ps (M p.2) = M p.1) ∧
        ∀ z, (∀ x ∈ endsOf ps, M x ≠ z) → glueAll M ps z = M z := by
  induction ps generalizing M with
  | nil => exact ⟨rfl, by simp, fun _ _ => rfl⟩
  | cons p r ih =>
    have hends : endsOf (p :: r) = p.1 :: p.2 :: endsOf r := rfl
    have hr : ∀ q ∈ r, q.1 ∈ endsOf r ∧ q.2 ∈ endsOf r := fun q hq =>
      ⟨List.mem_flatMap.2 ⟨q, hq, by simp⟩, List.mem_flatMap.2 ⟨q, hq, by simp⟩⟩
    rw [hends] at hnd hM hM' ⊢
    simp only [List.nodup_cons, List.mem_cons, not_or, forall_eq_or_imp] at hnd hM'
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hnd
    obtain ⟨⟨-, h5, h6⟩, ⟨h7, -, h8⟩, h9⟩ := hM'
    have hsame : ∀ x ∈ endsOf r, glue M p.1 p.2 x = M x := fun x hx => by
      simp only [glue]
      split_ifs with h h'
      · exact (h6 (h ▸ hx)).elim
      · exact (h8 (h' ▸ hx)).elim
      · rfl
    obtain ⟨c1, c2, c3⟩ := ih (M := glue M p.1 p.2) h4
      (fun x hx y hy hxy => hM (by simp [show x ∈ endsOf r from hx])
        (by simp [show y ∈ endsOf r from hy]) (by rwa [hsame x hx, hsame y hy] at hxy))
      (fun x hx => by rw [hsame x hx]; exact (h9 x hx).2.2)
    have hne : ∀ x ∈ endsOf r, M x ≠ M p.1 ∧ M x ≠ M p.2 := fun x hx =>
      ⟨fun h => h2 (hM (by simp [hx]) (by simp) h ▸ hx),
        fun h => h3 (hM (by simp [hx]) (by simp) h ▸ hx)⟩
    have h12 : M p.2 ≠ M p.1 := fun h => h1 (hM (by simp) (by simp) h).symm
    refine ⟨?_, ?_, fun z hz => ?_⟩
    · rw [closed, if_neg h5, c1]
    · simp only [List.mem_cons, forall_eq_or_imp]
      refine ⟨⟨?_, ?_⟩, fun q hq => ?_⟩
      · rw [glueAll, c3 _ fun x hx => (hsame x hx).trans_ne (hne x hx).1]
        simp [glue]
      · rw [glueAll, c3 _ fun x hx => (hsame x hx).trans_ne (hne x hx).2]
        simp [glue, h12]
      · have := c2 q hq
        rwa [hsame _ (hr q hq).1, hsame _ (hr q hq).2] at this
    · simp only [List.mem_cons, forall_eq_or_imp] at hz
      rw [glueAll, c3 z fun x hx => (hsame x hx).trans_ne (hz.2.2 x hx)]
      simp [glue, hz.1.symm, hz.2.1.symm]

/-- No circle closes when each pair has an end whose partner is not joined. -/
theorem closed_eq_zero (ps : List (X × X)) {M : X → X} (hM : ∀ p ∈ ps, M p.1 ∉ endsOf ps)
    (hM' : ∀ p ∈ ps, ∀ x ∈ endsOf ps, M x ≠ p.1) : closed M ps = 0 := by
  induction ps generalizing M with
  | nil => rfl
  | cons p r ih =>
    have hends : endsOf (p :: r) = p.1 :: p.2 :: endsOf r := rfl
    have hr : ∀ q ∈ r, q.1 ∈ endsOf r := fun q hq => List.mem_flatMap.2 ⟨q, hq, by simp⟩
    rw [hends] at hM hM'
    simp only [List.mem_cons, not_or, forall_eq_or_imp] at hM hM'
    rw [closed, if_neg hM.1.2.1, zero_add]
    refine ih (fun q hq => ?_) fun q hq x hx => ?_
    · have h1 := hM.2 q hq
      have h2 := hM'.2 q hq
      have h3 := hM.1.2.2
      have h4 := hr q hq
      simp only [glue]
      split_ifs with h h'
      · exact (h3 (h ▸ h4)).elim
      · exact (h2.2.1 h'.symm).elim
      · exact h1.2.2
    · have h1 := hM'.2 q hq
      have h2 := hM.1.2.2
      have h3 := hr q hq
      simp only [glue]
      split_ifs with h h'
      · exact h1.2.1
      · exact fun h => h2 (h ▸ h3)
      · exact h1.2.2 x hx

/-- Joining ends in a set depends only on the matching of this set. -/
theorem glueAll_congr (ps : List (X × X)) {U : Set X} (hps : ∀ x ∈ endsOf ps, x ∈ U) {M N : X → X}
    (hM : ∀ z ∈ U, M z ∈ U) (hMN : ∀ z ∈ U, N z = M z) :
    closed N ps = closed M ps ∧ (∀ z ∈ U, glueAll M ps z ∈ U) ∧
      ∀ z ∈ U, glueAll N ps z = glueAll M ps z := by
  induction ps generalizing M N with
  | nil => exact ⟨rfl, hM, hMN⟩
  | cons p r ih =>
    have hends : endsOf (p :: r) = p.1 :: p.2 :: endsOf r := rfl
    rw [hends] at hps
    have h1 := hps p.1 (by simp)
    have h2 := hps p.2 (by simp)
    obtain ⟨e1, e2, e3⟩ := ih (fun x hx => hps x (by simp [hx])) (M := glue M p.1 p.2)
      (N := glue N p.1 p.2)
      (fun z hz => by
        simp only [glue]
        split_ifs
        exacts [hM _ h2, hM _ h1, hM _ hz])
      (fun z hz => by simp only [glue, hMN _ h1, hMN _ h2, hMN _ hz])
    exact ⟨by rw [closed, closed, e1, hMN _ h1], e2, e3⟩

variable [CommSemiring R]

/-- The weighted sum depends only on the matching of a set that holds all ends to be joined. -/
theorem total_congr (δ : R) (cs : List ((R × List (X × X)) × (R × List (X × X)))) {U : Set X}
    (hcs : ∀ c ∈ cs, ∀ x, x ∈ endsOf c.1.2 ∨ x ∈ endsOf c.2.2 → x ∈ U) {M N : X → X}
    (hM : ∀ z ∈ U, M z ∈ U) (hMN : ∀ z ∈ U, N z = M z) : total δ N cs = total δ M cs := by
  induction cs generalizing M N with
  | nil => rfl
  | cons c r ih =>
    obtain ⟨a1, a2, a3⟩ := glueAll_congr c.1.2 (fun x hx => hcs c (by simp) x (Or.inl hx)) hM hMN
    obtain ⟨b1, b2, b3⟩ := glueAll_congr c.2.2 (fun x hx => hcs c (by simp) x (Or.inr hx)) hM hMN
    have hr := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    rw [total, total, a1, b1, ih hr a2 a3, ih hr b2 b3]

/-- The weighted sum over the choices at the crossings of a part of a diagram, where `f` gives the
value of the matching that is left: the part enters the whole only through this sum. -/
def totalWith (δ : R) (f : (X → X) → R) :
    (X → X) → List ((R × List (X × X)) × (R × List (X × X))) → R
  | M, [] => f M
  | M, c :: r =>
    c.1.1 * δ ^ closed M c.1.2 * totalWith δ f (glueAll M c.1.2) r +
      c.2.1 * δ ^ closed M c.2.2 * totalWith δ f (glueAll M c.2.2) r

/-- The sum over all choices, at once. -/
theorem totalWith_eq_sum [DecidableEq C] (δ : R) (f : (X → X) → R) (w : C → Bool → R)
    (pairs : C → Bool → List (X × X)) {cs : List C} (hcs : cs.Nodup) (M : X → X) :
    totalWith δ f M (cs.map fun c => ((w c false, pairs c false), (w c true, pairs c true))) =
      ∑ T ∈ cs.toFinset.powerset, (∏ c ∈ cs.toFinset, w c (decide (c ∈ T))) *
        δ ^ closed M (cs.flatMap fun c => pairs c (decide (c ∈ T))) *
          f (glueAll M (cs.flatMap fun c => pairs c (decide (c ∈ T)))) := by
  induction cs generalizing M with
  | nil => simp [glueAll, closed, totalWith]
  | cons c cs ih =>
    obtain ⟨hc, hnd⟩ := List.nodup_cons.1 hcs
    have hc' : c ∉ cs.toFinset := by simpa using hc
    have hne : ∀ a ∈ cs, a ≠ c := fun a ha h => hc (h ▸ ha)
    rw [List.toFinset_cons, Finset.sum_powerset_insert hc', List.map_cons, totalWith, ih hnd,
      ih hnd, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun T hT => ?_
    · have hT' : c ∉ T := fun h => hc' (Finset.mem_powerset.1 hT h)
      rw [Finset.prod_insert hc', List.flatMap_cons, closed_append, glueAll_append, pow_add]
      simp only [hT', decide_false]
      ring
    · have e1 : cs.flatMap (fun a => pairs a (decide (a ∈ insert c T))) =
          cs.flatMap fun a => pairs a (decide (a ∈ T)) := by
        simp only [List.flatMap]
        congr 1
        exact List.map_congr_left fun a ha => by simp [hne a ha]
      have e2 : ∏ a ∈ cs.toFinset, w a (decide (a ∈ insert c T)) =
          ∏ a ∈ cs.toFinset, w a (decide (a ∈ T)) :=
        Finset.prod_congr rfl fun a ha => by simp [hne a (by simpa using ha)]
      rw [Finset.prod_insert hc', List.flatMap_cons, closed_append, glueAll_append, pow_add, e1, e2]
      simp only [Finset.mem_insert_self, decide_true]
      ring

/-- The sum over the crossings of two parts, one after the other. -/
theorem totalWith_append (δ : R) (f : (X → X) → R)
    (cs ds : List ((R × List (X × X)) × (R × List (X × X)))) (M : X → X) :
    totalWith δ f M (cs ++ ds) = totalWith δ (fun N => totalWith δ f N ds) M cs := by
  induction cs generalizing M with
  | nil => rfl
  | cons c r ih => rw [List.cons_append, totalWith, ih, ih, totalWith]

/-- **Ends of a part that are joined from the beginning may as well be joined at the end.** -/
theorem totalWith_glueAll [DecidableEq C] (δ : R) (f : (X → X) → R) (w : C → Bool → R)
    (pairs : C → Bool → List (X × X)) {cs : List C} (hcs : cs.Nodup) {K : X → X}
    (hK : ∀ z, K (K z) = z) (hKne : ∀ z, K z ≠ z) {A B : List (X × X)}
    (hB : closed (glueAll K A) B = 0)
    (hnd : ∀ s : C → Bool, (endsOf (A ++ (B ++ cs.flatMap fun c => pairs c (s c)))).Nodup)
    (hf : ∀ (s : C → Bool) (M N : X → X),
      (∀ z ∉ endsOf (A ++ (B ++ cs.flatMap fun c => pairs c (s c))), M z = N z) → f M = f N) :
    totalWith δ f (glueAll K (A ++ B))
        (cs.map fun c => ((w c false, pairs c false), (w c true, pairs c true))) =
      totalWith δ (fun N => δ ^ closed N B * f (glueAll N B)) (glueAll K A)
        (cs.map fun c => ((w c false, pairs c false), (w c true, pairs c true))) := by
  rw [totalWith_eq_sum _ _ _ _ hcs, totalWith_eq_sum _ _ _ _ hcs]
  refine Finset.sum_congr rfl fun T _ => ?_
  set J := cs.flatMap fun c => pairs c (decide (c ∈ T))
  obtain ⟨h1, h2⟩ := glueAll_perm hK hKne (List.perm_append_comm.append_left A :
    (A ++ (B ++ J)).Perm (A ++ (J ++ B))) (hnd fun c => decide (c ∈ T))
  simp only [closed_append, glueAll_append, hB, zero_add] at h1 h2 ⊢
  rw [add_left_cancel h1, pow_add, hf (fun c => decide (c ∈ T)) _ _ fun z hz => (h2 z hz).2.symm]
  ring

/-- **A diagram cut in two.** The choices at the first crossings leave matchings, from which the
sum over the choices at the others goes on. -/
theorem total_append (δ : R) (cs ds : List ((R × List (X × X)) × (R × List (X × X)))) (M : X → X) :
    total δ M (cs ++ ds) = totalWith δ (fun N => total δ N ds) M cs := by
  induction cs generalizing M with
  | nil => rfl
  | cons c r ih => rw [List.cons_append, total, ih, ih, totalWith]

/-- A factor at each crossing comes out of the sum. -/
theorem total_mul_left (δ : R) (u : C → R) (w : C → Bool → R)
    (pairs : C → Bool → List (X × X)) (cs : List C) (M : X → X) :
    total δ M (cs.map fun c => ((u c * w c false, pairs c false), (u c * w c true, pairs c true))) =
      (cs.map u).prod *
        total δ M (cs.map fun c => ((w c false, pairs c false), (w c true, pairs c true))) := by
  induction cs generalizing M with
  | nil => simp [total]
  | cons c cs ih =>
    rw [List.map_cons, total, ih, ih, List.map_cons, List.prod_cons, List.map_cons, total]
    ring

end Glue

section Side

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- Joining ends of one of two diagrams side by side. -/
theorem glueAll_sumMap_inl (M : X → X) (N : Y → Y) (ps : List (X × X)) :
    glueAll (Sum.map M N) (renamed .inl ps) = Sum.map (glueAll M ps) N := by
  induction ps generalizing M with
  | nil => rfl
  | cons p r ih =>
    show glueAll (glue (Sum.map M N) (.inl p.1) (.inl p.2)) (renamed .inl r) = _
    have : glue (Sum.map M N) (.inl p.1) (.inl p.2) = Sum.map (glue M p.1 p.2) N := by
      funext z
      rcases z with z | z <;>
        simp only [glue, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq, if_false]
      split_ifs <;> rfl
    rw [this, ih, glueAll]

/-- Joining ends of the other one of two diagrams side by side. -/
theorem glueAll_sumMap_inr (M : X → X) (N : Y → Y) (ps : List (Y × Y)) :
    glueAll (Sum.map M N) (renamed .inr ps) = Sum.map M (glueAll N ps) := by
  induction ps generalizing N with
  | nil => rfl
  | cons p r ih =>
    show glueAll (glue (Sum.map M N) (.inr p.1) (.inr p.2)) (renamed .inr r) = _
    have : glue (Sum.map M N) (.inr p.1) (.inr p.2) = Sum.map M (glue N p.1 p.2) := by
      funext z
      rcases z with z | z <;>
        simp only [glue, Sum.map_inl, Sum.map_inr, Sum.inr.injEq, reduceCtorEq, if_false]
      split_ifs <;> rfl
    rw [this, ih, glueAll]

/-- The sum over two parts side by side is a sum over the one and then over the other. -/
theorem totalWith_sumMap {R : Type*} [CommSemiring R] (δ : R) (F : (X ⊕ Y → X ⊕ Y) → R)
    (M : X → X) (N : Y → Y)
    (cs : List ((R × List (X × X)) × (R × List (X × X))))
    (ds : List ((R × List (Y × Y)) × (R × List (Y × Y)))) :
    totalWith δ F (Sum.map M N)
        ((cs.map fun c => ((c.1.1, renamed .inl c.1.2), (c.2.1, renamed .inl c.2.2))) ++
          ds.map fun c => ((c.1.1, renamed .inr c.1.2), (c.2.1, renamed .inr c.2.2))) =
      totalWith δ (fun M' => totalWith δ (fun N' => F (Sum.map M' N')) N ds) M cs := by
  have hl : ∀ (M : X → X) (N : Y → Y) (ps : List (X × X)),
      closed (Sum.map M N) (renamed .inl ps) = closed M ps := fun M N ps =>
    (glueAll_renamed (M := M) (N := Sum.map M N) Sum.inl_injective (fun _ => rfl) ps).2
  have hr : ∀ (M : X → X) (N : Y → Y) (ps : List (Y × Y)),
      closed (Sum.map M N) (renamed .inr ps) = closed N ps := fun M N ps =>
    (glueAll_renamed (M := N) (N := Sum.map M N) Sum.inr_injective (fun _ => rfl) ps).2
  induction cs generalizing M with
  | nil =>
    simp only [List.map_nil, List.nil_append, totalWith]
    induction ds generalizing N with
    | nil => rfl
    | cons c r ih =>
      simp only [List.map_cons, totalWith, hr, glueAll_sumMap_inr, ih]
  | cons c r ih =>
    simp only [List.map_cons, List.cons_append, totalWith, hl, glueAll_sumMap_inl, ih]

end Side

section Part

variable {I P Y R : Type*} [Finite I] [Fintype P] [Finite Y] [DecidableEq I] [DecidableEq P]
  [DecidableEq Y] [CommSemiring R]

/-- **A part of a diagram.** The arcs `M` of the part join the ends `I` at its crossings and its end
points `P`, the arcs `N` of the whole join the ends `Y` at all crossings; an arc of the part between
two crossings is an arc of the whole.  Of the curves inside the part only the circles and the
matching `κ` of the end points matter for the whole. -/
theorem exists_part (δ : R) {M : I ⊕ P → I ⊕ P} (hM : ∀ z, M (M z) = z) (hMne : ∀ z, M z ≠ z)
    {g : P → I} (hg : ∀ p, M (.inr p) = .inl (g p)) {N : Y → Y} (hN : ∀ z, N (N z) = z)
    (hNne : ∀ z, N z ≠ z) {φ : I → Y} (hφ : Function.Injective φ)
    (hMN : ∀ x y, M (.inl x) = .inl y → N (φ x) = φ y)
    {cs : List ((R × List (Y × Y)) × (R × List (Y × Y)))}
    (hcs : ∀ c ∈ cs, ∀ y, y ∈ endsOf c.1.2 ∨ y ∈ endsOf c.2.2 → ∀ x, φ x ≠ y) :
    ∃ F : (P → P) → R, ∀ (ps : List (I × I)) (κ : P → P), (endsOf ps).Nodup →
      (∀ x, x ∈ endsOf ps) → (∀ p, glueAll M (renamed .inl ps) (.inr p) = .inr (κ p)) →
        δ ^ closed N (renamed φ ps) * total δ (glueAll N (renamed φ ps)) cs =
          δ ^ closed M (renamed .inl ps) * F κ := by
  have hg' : ∀ p, M (.inl (g p)) = .inr p := fun p => by rw [← hg, hM]
  have hgi : Function.Injective g := fun p q hpq => Sum.inr_injective (by rw [← hg', hpq, hg'])
  -- the part beside the whole, and the pairs that join them
  let K : (I ⊕ P) ⊕ Y → (I ⊕ P) ⊕ Y := Sum.map M N
  have hK : ∀ z, K (K z) = z := by
    rintro (z | y)
    · exact congrArg Sum.inl (hM z)
    · exact congrArg Sum.inr (hN y)
  have hKne : ∀ z, K z ≠ z := by
    rintro (z | y) hz
    · exact hMne z (Sum.inl_injective hz)
    · exact hNne y (Sum.inr_injective hz)
  let B : List (((I ⊕ P) ⊕ Y) × ((I ⊕ P) ⊕ Y)) :=
    (Finset.univ : Finset P).toList.map fun p => (.inl (.inr p), .inr (φ (g p)))
  have hB : ∀ z, z ∈ endsOf B ↔ ∃ p, z = .inl (.inr p) ∨ z = .inr (φ (g p)) := fun z => by
    simp [B, endsOf, List.flatMap_map]
  have hBnd : (endsOf B).Nodup := by
    rw [endsOf, List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun p _ => by simp, (Finset.nodup_toList _).imp fun {p q} hpq => ?_⟩
    simp [Function.onFun, hpq.symm, hφ.eq_iff, hgi.eq_iff]
  have hB0 : closed K B = 0 := by
    refine closed_eq_zero B (fun q hq => ?_) fun q hq z hz => ?_
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
      simp [hB, K, hg]
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
      obtain ⟨q, rfl | rfl⟩ := (hB z).1 hz <;> simp [K, hg]
  -- the ends of the whole in their new places
  let μ : Y → (I ⊕ P) ⊕ Y := Function.extend φ (fun x => .inl (.inl x)) .inr
  have hμφ : ∀ x, μ (φ x) = .inl (.inl x) := hφ.extend_apply _ _
  have hμ' : ∀ y, (∀ x, φ x ≠ y) → μ y = .inr y := fun y hy =>
    Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hy x hx
  have hμ : Function.Injective μ := fun y z hyz => by
    by_cases hy : ∃ x, φ x = y <;> by_cases hz : ∃ x, φ x = z
    · obtain ⟨x, rfl⟩ := hy
      obtain ⟨x', rfl⟩ := hz
      rw [hμφ, hμφ] at hyz
      rw [Sum.inl_injective (Sum.inl_injective hyz)]
    · obtain ⟨x, rfl⟩ := hy
      rw [hμφ, hμ' z (not_exists.1 hz)] at hyz
      cases hyz
    · obtain ⟨x, rfl⟩ := hz
      rw [hμφ, hμ' y (not_exists.1 hy)] at hyz
      cases hyz
    · rw [hμ' y (not_exists.1 hy), hμ' z (not_exists.1 hz)] at hyz
      exact Sum.inr_injective hyz
  have hKB : ∀ y, glueAll K B (μ y) = μ (N y) := fun y => by
    set E := join (pairsOf K hK) B
    obtain ⟨hE, hEB⟩ := (join_le_iff (T := E) B).1 le_rfl
    have hEK : ∀ z, E z (K z) := fun z => hE (Or.inr rfl)
    have hfree : ∀ y, μ y ∈ Set.univ \ {z | z ∈ endsOf B} := fun y => by
      refine ⟨trivial, fun hy => ?_⟩
      obtain ⟨p, hp⟩ := (hB _).1 hy
      by_cases h : ∃ x, φ x = y
      · obtain ⟨x, rfl⟩ := h
        simp [hμφ] at hp
      · rw [hμ' y (not_exists.1 h)] at hp
        simp only [reduceCtorEq, Sum.inr.injEq, false_or] at hp
        exact h ⟨_, hp.symm⟩
    -- an end that is not on an arc inside the part is joined to its old place
    have hold : ∀ y, (∀ x x', φ x = y → M (.inl x) ≠ .inl x') → E (μ y) (.inr y) := fun y hy => by
      by_cases h : ∃ x, φ x = y
      · obtain ⟨x, rfl⟩ := h
        rcases hx : M (.inl x) with x' | p
        · exact (hy x x' rfl hx).elim
        · have h1 := hEK (.inl (.inl x))
          have h2 := hEB (.inl (.inr p), .inr (φ (g p))) (List.mem_map.2 ⟨p, by simp, rfl⟩)
          have h3 : g p = x := Sum.inl_injective (by rw [← hg, ← hx, hM])
          rw [hμφ]
          simp only [K, Sum.map_inl, hx, h3] at h1 h2
          exact E.trans' h1 h2
      · rw [hμ' y (not_exists.1 h)]
    refine ((isMatching_pairsOf hK hKne).glueAll B hBnd fun _ _ => trivial).1.eq_of_rel (hfree y)
      (hfree _) (fun h => hNne y (hμ h)) ?_
    by_cases hy : ∃ x x', φ x = y ∧ M (.inl x) = .inl x'
    · obtain ⟨x, x', rfl, hx⟩ := hy
      rw [hMN x x' hx, hμφ, hμφ, ← hx]
      exact hEK (.inl (.inl x))
    · push Not at hy
      refine E.trans' (hold y hy) (E.trans' (hEK (.inr y)) (E.symm' (hold (N y) ?_)))
      intro x x' hx hxx
      refine hy x' x ?_ (by rw [← hxx, hM])
      rw [← hMN x x' hxx, hx, hN]
  let K' : (P → P) → (I ⊕ P) ⊕ Y → (I ⊕ P) ⊕ Y := fun κ => Sum.map (Sum.map id κ) N
  let cs' : List ((R × List (((I ⊕ P) ⊕ Y) × ((I ⊕ P) ⊕ Y))) ×
      (R × List (((I ⊕ P) ⊕ Y) × ((I ⊕ P) ⊕ Y)))) :=
    cs.map fun c => ((c.1.1, renamed μ c.1.2), (c.2.1, renamed μ c.2.2))
  have hcs' : ∀ c ∈ cs', ∀ z, z ∈ endsOf c.1.2 ∨ z ∈ endsOf c.2.2 →
      ∃ y, (∀ x, φ x ≠ y) ∧ z = .inr y := fun c hc z hz => by
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
    have key : ∀ qs : List (Y × Y), z ∈ endsOf (renamed μ qs) → ∃ y ∈ endsOf qs, z = μ y :=
      fun qs hz => by
        obtain ⟨q, hq, hz⟩ := List.mem_flatMap.1 hz
        obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨_, List.mem_flatMap.2 ⟨q, hq', by simp⟩, rfl⟩
        · exact ⟨_, List.mem_flatMap.2 ⟨q, hq', by simp⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ := hz.imp (key _) (key _)
    · have := hcs c hc' y (Or.inl hy)
      exact ⟨y, this, hμ' y this⟩
    · have := hcs c hc' y (Or.inr hy)
      exact ⟨y, this, hμ' y this⟩
  refine ⟨fun κ => δ ^ closed (K' κ) B * total δ (glueAll (K' κ) B) cs', fun ps κ hnd hall hκ => ?_⟩
  set J : List (((I ⊕ P) ⊕ Y) × ((I ⊕ P) ⊕ Y)) := renamed (fun x => .inl (.inl x)) ps with hJ
  have hJμ : renamed μ (renamed φ ps) = J := by simp [renamed, hμφ, J]
  have hJM : renamed .inl (renamed .inl ps) = J := by simp [renamed, J]
  have hends : endsOf J = (endsOf ps).map fun x => .inl (.inl x) := by
    simp [J, renamed, endsOf, List.flatMap_map, List.map_flatMap]
  have hJe : ∀ z, z ∈ endsOf J ↔ ∃ x, z = .inl (.inl x) := fun z => by
    simp [hends, hall, eq_comm]
  have hsplit : ∀ ps qs : List (((I ⊕ P) ⊕ Y) × ((I ⊕ P) ⊕ Y)),
      endsOf (ps ++ qs) = endsOf ps ++ endsOf qs := fun ps qs => List.flatMap_append
  have hBJ : (endsOf (B ++ J)).Nodup := by
    rw [hsplit]
    refine hBnd.append ?_ fun z hz hz' => ?_
    · rw [hends]
      exact hnd.map fun x y hxy => Sum.inl_injective (Sum.inl_injective hxy)
    · obtain ⟨x, rfl⟩ := (hJe z).1 hz'
      simp [hB] at hz
  obtain ⟨c1, c2⟩ := glueAll_perm hK hKne (List.perm_append_comm : (B ++ J).Perm (J ++ B)) hBJ
  -- what the curves inside the part leave
  have hKJ : ∀ z, (∀ x, z ≠ .inl (.inl x)) → glueAll K J z = K' κ z := by
    rintro ((x | p) | y) hz
    · exact (hz x rfl).elim
    · rw [← hJM, glueAll_sumMap_inl, Sum.map_inl, hκ]
      rfl
    · rw [← hJM, glueAll_sumMap_inl]
      rfl
  have hU : ∀ z, (∀ x, z ≠ .inl (.inl x)) → ∀ x, K' κ z ≠ .inl (.inl x) := by
    rintro ((x | p) | y) hz
    · exact (hz x rfl).elim
    · simp [K']
    · simp [K']
  obtain ⟨d1, d2, d3⟩ := glueAll_congr B (U := {z | ∀ x, z ≠ .inl (.inl x)})
    (fun z hz x hx => by simp [hx, hB] at hz) hU hKJ
  have e1 : closed N (renamed φ ps) = closed (glueAll K B) J := by
    rw [← hJμ, (glueAll_renamed hμ hKB _).2]
  have e2 : closed M (renamed .inl ps) = closed K J := by
    rw [← hJM, (glueAll_renamed (M := M) (N := K) Sum.inl_injective (fun _ => rfl) _).2]
  have e3 : total δ (glueAll N (renamed φ ps)) cs = total δ (glueAll (K' κ) B) cs' := by
    have h1 : total δ (glueAll (glueAll K J) B) cs' = total δ (glueAll (K' κ) B) cs' := by
      refine total_congr δ cs' (fun c hc z hz => ?_) d2 d3
      obtain ⟨y, -, rfl⟩ := hcs' c hc z hz
      exact fun x hx => by cases hx
    have h2 : total δ (glueAll K (J ++ B)) cs' = total δ (glueAll K (B ++ J)) cs' := by
      refine total_congr δ cs' (U := {z | z ∉ endsOf (B ++ J)}) (fun c hc z hz => ?_)
        (fun z hz => (c2 z hz).1) fun z hz => (c2 z hz).2
      obtain ⟨y, hy, rfl⟩ := hcs' c hc z hz
      simp [hsplit, hB, hJe, fun p => (hy (g p)).symm]
    rw [← h1, ← glueAll_append, h2, glueAll_append, ← hJμ]
    exact (total_renamed hμ δ cs (glueAll_renamed hμ hKB _).1).symm
  rw [closed_append, closed_append, hB0, zero_add, ← e1, ← e2, d1] at c1
  rw [c1, pow_add, e3, mul_assoc]

end Part

end RefinedNotions.EndMatching
