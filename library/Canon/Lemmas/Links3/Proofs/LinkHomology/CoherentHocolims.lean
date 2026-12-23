import Canon.Lemmas.HomotopyCoherent.HocolimReduce
import Canon.Lemmas.Links3.Proofs.LinkHomology.CoherentDiagrams
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.FunctorIso
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimNormalForm

/-!
# Homotopy colimits on a partially ordered set

The homotopy colimit of a homotopy coherent diagram on a poset is glued in the proofs from one piece
for every strictly decreasing chain, officially from one piece for every sequence of morphisms.  The
two spaces are homeomorphic, and the homeomorphism carries the maps that strictly natural maps of
the diagrams induce in the proofs to the official ones.

## Main definitions and results

* `hocolimEquiv`: the homotopy colimits.
* `hocolimEquiv_hocolimMap`: the map that a strictly natural map induces.
* `hocolimHomeomorph_trans`: the homeomorphism that a strictly natural homeomorphism induces.
-/

open CategoryTheory HomotopyCoherentDiagram OrderDual
open Canon.LinkHomology (IsListIn IsChainBetween ChainBelow)
open Published3.Links.CoherentDiagrams
open scoped unitInterval

namespace Published3.Links.CoherentHocolims

variable {P : Type} [PartialOrder P] {x y z : Pᵒᵈ}

section Lift

variable (D : Canon.LinkHomology.HomotopyCoherentDiagram P)

/-- The piece of the homotopy colimit of the proofs for a sequence of morphisms: the piece of the
chain of its objects, at their times. -/
noncomputable def cell (p : Quiver.Path x y) : C((ℕ → I) × D.space (ofDual x), D.Hocolim) :=
  let e := exists_list p (· < ofDual x)
  (D.cellClass ⟨ofDual x, _, _, e.choose_spec.choose_spec.1⟩).comp
    ⟨fun q => (fun i => time q.1 (e.choose_spec.choose i) p, q.2),
      (continuous_pi fun _ => (continuous_time _ p).comp continuous_fst).prodMk continuous_snd⟩

/-- The piece of a sequence of morphisms is that of every chain which contains all the elements of a
time different from `1`. -/
theorem cell_eq (p : Quiver.Path x y) {m : ℕ} {c : Fin m → P} (hc : IsListIn (· < ofDual x) c)
    (T : P → I) (t : ℕ → I) (hT : ∀ v, v < ofDual x → T v = time t v p)
    (hcp : ∀ v, v < ofDual x → T v ≠ 1 → v ∈ Set.range c) (a : D.space (ofDual x)) :
    cell D p (t, a) = D.cellClass ⟨ofDual x, m, c, hc⟩ (T ∘ c, a) := by
  have e := exists_list p (· < ofDual x)
  have he := e.choose_spec.choose_spec
  have key : (fun i => time t (e.choose_spec.choose i) p) = T ∘ e.choose_spec.choose :=
    funext fun i => (hT _ (he.1.1 i)).symm
  refine (congrArg (fun s => D.cellClass ⟨_, _, _, he.1⟩ (s, a)) key).trans ?_
  refine Canon.LinkHomology.HomotopyCoherentDiagram.cellClass_eq_of_times he.1 hc T
    (fun i hi => hcp _ (he.1.1 i) hi)
    (fun i hi => (he.2 _).2 ⟨by_contra fun hv => hi ?_, hc.1 i⟩) a
  rw [hT _ (hc.1 i), time_eq_one t p hv]

/-- Sequences of morphisms with the same times have the same piece. -/
theorem cell_congr {p : Quiver.Path x y} {p' : Quiver.Path x z} {t t' : ℕ → I}
    (hT : ∀ v, v < ofDual x → time t v p = time t' v p') (a : D.space (ofDual x)) :
    cell D p (t, a) = cell D p' (t', a) := by
  have e := exists_list p' (· < ofDual x)
  exact cell_eq D p e.choose_spec.choose_spec.1 (fun v => time t' v p') t
    (fun v hv => (hT v hv).symm)
    (fun v h₁ hv => (e.choose_spec.choose_spec.2 v).2
      ⟨by_contra fun hv' => hv (time_eq_one t' p' hv'), h₁⟩) a

/-- The piece of a sequence depends on one parameter for every morphism. -/
theorem cell_extendSeq (p : Quiver.Path x y) (t : ℕ → I) (a : D.space (ofDual x)) :
    cell D p (extendSeq fun j : Fin p.length => t j, a) = cell D p (t, a) :=
  cell_congr D (fun v _ => time_congr v p fun _ hj => extendSeq_restrict t hj) a

/-- Where the time of a member of a chain is `0`, the point moves to that member. -/
theorem cellClass_zero {u v : P} {m : ℕ} {c : Fin m → P} (hc : IsListIn (· < u) c)
    (i : Fin m) (hv : c i = v) (T : P → I) (hT : T v = 0)
    (hb : IsChainBetween u (c ∘ Fin.castLE i.isLt.le) v)
    (ha : IsListIn (· < v) fun j : Fin (m - (i + 1)) => c ⟨i + 1 + j, by omega⟩)
    (a : D.space u) : D.cellClass ⟨u, m, c, hc⟩ (T ∘ c, a) =
      D.cellClass ⟨v, _, _, ha⟩ (T ∘ fun j : Fin (m - (i + 1)) => c ⟨i + 1 + j, by omega⟩,
        D.map hb (T ∘ c ∘ Fin.castLE i.isLt.le, a)) := by
  subst hv
  exact Quot.sound (.inr (.inl ⟨⟨u, m, c, hc⟩, i, T ∘ c, a, hT, rfl, rfl⟩))

/-- Where a parameter is `0`, the point moves to the object there. -/
theorem cell_zero (p : Quiver.Path x y) (q : Quiver.Path y z) (t : ℕ → I)
    (a : D.space (ofDual x)) (ht : t (p.length - 1) = 0) :
    cell D (p.comp q) (t, a) =
      cell D q (fun j => t (p.length + j), (diagram D).map p (fun j => t j, a)) := by
  by_cases hp : ofDual y < ofDual x
  swap
  · obtain rfl := eq_of_path p hp
    refine (cell_congr D (fun v hv => time_comp_right t p q hv) a).trans ?_
    exact congrArg (fun b => cell D q (_, b)) (diagramMap_self D p _ a).symm
  obtain ⟨m, c, hc, hcp⟩ := exists_list (p.comp q) (· < ofDual x)
  obtain ⟨i, hi⟩ := (hcp (ofDual y)).2 ⟨objects_comp p q ▸ .inr (time_last p hp.ne).1, hp⟩
  let T : P → I := fun v => time t v (p.comp q)
  have hT : T (ofDual y) = 0 := by
    rw [show T (ofDual y) = _ from time_comp t _ p q, (time_last p hp.ne).2 t ht, zero_mul]
  have hTc (v) (h₁ : v < ofDual x) (h : T v ≠ 1) : v ∈ Set.range c :=
    (hcp v).2 ⟨by_contra fun hv => h (time_eq_one t _ hv), h₁⟩
  have hb : IsChainBetween (ofDual x) (c ∘ Fin.castLE i.isLt.le) (ofDual y) :=
    hi ▸ ChainBelow.isChainBetween_take ⟨_, m, c, hc⟩ i
  have ha : IsListIn (· < ofDual y) fun j : Fin (m - (i + 1)) => c ⟨i + 1 + j, by omega⟩ :=
    hi ▸ (ChainBelow.drop ⟨_, m, c, hc⟩ i).2.2.2
  have hm : (diagram D).map p (fun j => t j, a) = D.map hb (T ∘ c ∘ Fin.castLE i.isLt.le, a) :=
    (diagramMap_of_lt D p hp t a).trans <| chainMap_eq D p hp hb T t
      (fun v _ hv => time_comp_left t p q hv) (fun v h₁ h₂ h =>
        mem_range_before hc.2 i (hTc v h₁ h) (hi ▸ h₂)) a
  rw [hm, cell_eq D _ hc T t (fun _ _ => rfl) hTc a, cellClass_zero D hc i hi T hT hb ha]
  exact (cell_eq D q ha T _ (fun v hv => time_comp_right t p q hv) (fun v h₁ h =>
    mem_range_after hc.2 i (hTc v (h₁.trans hp) h) (hi ▸ h₁)) _).symm

/-- The pieces of the sequences of morphisms respect the official identifications. -/
theorem cell_eq_of_rel : ∀ c c', HocolimRel (diagram D) c c' →
    Hocolim.cellsLift (Canon.LinkHomology.HomotopyCoherentDiagram.Hocolim.basePoint D)
      (fun _ _ p t a => cell D p (extendSeq t, a)) c =
    Hocolim.cellsLift (Canon.LinkHomology.HomotopyCoherentDiagram.Hocolim.basePoint D)
      (fun _ _ p t a => cell D p (extendSeq t, a)) c' := by
  refine Hocolim.cellsLift_eq_of_hocolimRel _ _ _ (fun q t a => ?_) (fun p f q t a => ?_)
    (fun p f q t a ht => ?_) (fun p f g q t a ht => ?_) (fun p f t a ht => ?_) fun p t => ?_
  · rw [cell_extendSeq, cell_extendSeq D q (skip 0 t)]
    exact cell_congr D (fun v hv => time_id_first t hv.ne q) a
  · rw [cell_extendSeq, cell_extendSeq D _ (merge p.length t)]
    exact cell_congr D (fun v _ => time_id_later t v p f q) a
  · rw [cell_extendSeq, cell_extendSeq D q fun j => t (p.length + 1 + j)]
    exact cell_zero D (p.cons f) q t a ht
  · rw [cell_extendSeq, cell_extendSeq D _ (skip p.length t)]
    exact cell_congr D (fun v _ => time_one t v p f g q ht) a
  · rw [cell_extendSeq, cell_extendSeq]
    exact cell_congr D (fun v _ => by rw [time, ht, ite_self, mul_one]) a
  · exact D.cellClass_base _ _

/-- The map from the official homotopy colimit to that of the proofs. -/
noncomputable def hocolimLift : C((Hocolim (diagram D)).right, D.Hocolim) where
  toFun := Hocolim.lift (diagram D) _ _ (cell_eq_of_rel D)
  continuous_toFun := Hocolim.continuous_lift _ _ _ _ fun _ _ p => (cell D p).continuous.comp
    ((continuous_extendSeq.comp continuous_fst).prodMk continuous_snd)

/-- The piece of a chain is the image of the piece of the sequence of morphisms through it. -/
theorem exists_hocolimLift_eq (C : ChainBelow P) :
    ∃ (y : Pᵒᵈ) (p : Quiver.Path (toDual C.top) y), ∀ (t : Fin C.length → I) (a : D.space C.top),
      hocolimLift D (Hocolim.mk (diagram D) p (fun j => extendSeq t j) a) =
        D.cellClass C (t, a) := by
  obtain ⟨u, m, c, hc⟩ := C
  obtain ⟨y, p, -, -, ho, ht⟩ := exists_path c hc
  refine ⟨y, p, fun t a => (cell_extendSeq D p (extendSeq t) a).trans ?_⟩
  refine (cell_eq D p hc (fun v => time (extendSeq t) v p) _ (fun _ _ => rfl)
    (fun v _ h => ho ▸ by_contra fun h' => h (time_eq_one _ p h')) a).trans ?_
  exact congrArg (fun s => D.cellClass ⟨u, m, c, hc⟩ (s, a)) (funext fun i =>
    (ht _ i).trans (extendSeq_of_lt t i.2))

end Lift

section Reduced

/-- A morphism that is no identity ends at a smaller element. -/
theorem lt_of_noIdentity {p : Quiver.Path x y} {f : y ⟶ z} (h : Burnside.NoIdentity (p.cons f)) :
    ofDual z < ofDual y :=
  lt_of_le_of_ne (leOfHom f) fun e => ((Burnside.noIdentity_cons p f).1 h).2
    (ofDual.injective e).symm (Subsingleton.elim _ _)

/-- The time of the last object of a sequence without identities is the last parameter. -/
theorem time_last_of_noIdentity (t : ℕ → I) {p : Quiver.Path x y} {f : y ⟶ z}
    (h : Burnside.NoIdentity (p.cons f)) : time t (ofDual z) p = 1 ∧
      time t (ofDual z) (p.cons f) = t p.length := by
  have h₁ : time t (ofDual z) p = 1 :=
    time_eq_one t p fun hz => (lt_of_noIdentity h).not_ge (le_of_mem_objects p hz).1
  exact ⟨h₁, by rw [time, h₁, if_pos rfl, one_mul]⟩

/-- A sequence without identities and its parameters are determined by the times, if no parameter is
`1`. -/
theorem path_eq_of_times {t t' : ℕ → I} {y : Pᵒᵈ} (p : Quiver.Path x y) :
    ∀ {y' : Pᵒᵈ} (p' : Quiver.Path x y'), Burnside.NoIdentity p → Burnside.NoIdentity p' →
      (∀ j < p.length, t j ≠ 1) → (∀ j < p'.length, t' j ≠ 1) →
      (∀ v, v < ofDual x → time t v p = time t' v p') →
      (⟨y, p⟩ : Σ y, Quiver.Path x y) = ⟨y', p'⟩ ∧ ∀ j < p.length, t j = t' j := by
  induction p with
  | nil =>
    intro y' p' _ hp' _ ht' h
    cases p' with
    | nil => exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | cons p' f' =>
      have := h _ ((lt_of_noIdentity hp').trans_le (le_of_path p'))
      rw [(time_last_of_noIdentity t' hp').2] at this
      exact absurd this.symm (ht' _ (Nat.lt_succ_self _))
  | @cons b c p f ih =>
    intro y' p' hp hp' ht ht' h
    have hc := (lt_of_noIdentity hp).trans_le (le_of_path p)
    cases p' with
    | nil =>
      have := h _ hc
      rw [(time_last_of_noIdentity t hp).2] at this
      exact absurd this (ht _ (Nat.lt_succ_self _))
    | @cons b' _ p' f' =>
      have hc' := (lt_of_noIdentity hp').trans_le (le_of_path p')
      have h₁ : ofDual y' ≤ ofDual c := by
        by_contra hn
        refine ht _ (Nat.lt_succ_self _) ?_
        rw [← (time_last_of_noIdentity t hp).2, h _ hc]
        exact time_eq_one t' _ fun hm => hn (le_of_mem_objects _ hm).1
      have h₂ : ofDual c ≤ ofDual y' := by
        by_contra hn
        refine ht' _ (Nat.lt_succ_self _) ?_
        rw [← (time_last_of_noIdentity t' hp').2, ← h _ hc']
        exact time_eq_one t _ fun hm => hn (le_of_mem_objects _ hm).1
      obtain rfl : c = y' := ofDual.injective (le_antisymm h₂ h₁)
      have hlast : t p.length = t' p'.length := by
        rw [← (time_last_of_noIdentity t hp).2, h _ hc, (time_last_of_noIdentity t' hp').2]
      obtain ⟨e, he⟩ := ih p' ((Burnside.noIdentity_cons p f).1 hp).1
        ((Burnside.noIdentity_cons p' f').1 hp').1 (fun j hj => ht j (Nat.lt_succ_of_lt hj))
        (fun j hj => ht' j (Nat.lt_succ_of_lt hj)) fun v hv => by
          by_cases hvc : v = ofDual c
          · rw [hvc, (time_last_of_noIdentity t hp).1, (time_last_of_noIdentity t' hp').1]
          · have := h v hv
            rwa [time, time, if_neg hvc, if_neg hvc, mul_one, mul_one] at this
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      obtain rfl := eq_of_heq e
      refine ⟨by rw [Subsingleton.elim f f'], fun j hj => ?_⟩
      rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
      · exact he j hj
      · exact hlast

/-- If the parameters lie strictly between `0` and `1`, no time is `0`, and the times of the objects
are not `1`. -/
theorem time_ne {t : ℕ → I} (p : Quiver.Path x y) (ht : ∀ j < p.length, 0 < t j ∧ t j < 1)
    {v : P} : time t v p ≠ 0 ∧ (v ∈ objects p → time t v p ≠ 1) := by
  induction p with
  | nil => exact ⟨one_ne_zero, fun h => absurd h (Set.notMem_empty v)⟩
  | @cons b c p f ih =>
    obtain ⟨h₀, h₁⟩ := ih fun j hj => ht j (Nat.lt_succ_of_lt hj)
    obtain ⟨h₂, h₃⟩ := ht p.length (Nat.lt_succ_self _)
    rw [time]
    split_ifs with h
    · exact ⟨mul_ne_zero h₀ h₂.ne', fun _ e => h₃.ne (le_antisymm unitInterval.le_one'
        (e ▸ unitInterval.mul_le_right))⟩
    · rw [mul_one]
      exact ⟨h₀, fun hv => h₁ (hv.resolve_left h)⟩

variable (D : Canon.LinkHomology.HomotopyCoherentDiagram P)

/-- The points of the official homotopy colimit other than the base point have representatives
without identities, with parameters strictly between `0` and `1`. -/
theorem exists_reduced (z : (Hocolim (diagram D)).right) : z = (Hocolim (diagram D)).pt ∨
    ∃ (x y : Pᵒᵈ) (p : Quiver.Path x y) (t : ℕ → I) (a : D.space (ofDual x)),
      Burnside.NoIdentity p ∧ (∀ j < p.length, 0 < t j ∧ t j < 1) ∧ a ≠ D.base (ofDual x) ∧
        z = Hocolim.mk (diagram D) p (fun j => t j) a := by
  induction z using Hocolim.induction_on (diagram D) with
  | base => exact .inl rfl
  | mk p t a =>
    rcases Hocolim.exists_reduced (diagram D) (fun _ => Set.univ) (fun _ _ _ _ => trivial) p t a
      with h | ⟨x, y, p', t', a', hp, ht, ha, h, -⟩
    · exact .inl h
    · refine .inr ⟨x, y, p', extendSeq t', a', hp, fun j hj => ?_, ha, h.trans ?_⟩
      · rw [extendSeq_of_lt t' hj]
        exact ht _
      · exact congrArg (fun s => Hocolim.mk (diagram D) p' s a')
          (funext fun j => (extendSeq_of_lt t' j.2).symm)

/-- The image of such a representative is a reduced point of the homotopy colimit of the proofs. -/
theorem exists_hocolimLift_mk (p : Quiver.Path x y) {t : ℕ → I}
    (ht : ∀ j < p.length, 0 < t j ∧ t j < 1) {a : D.space (ofDual x)}
    (ha : a ≠ D.base (ofDual x)) : ∃ (m : ℕ) (c : Fin m → P) (hc : IsListIn (· < ofDual x) c),
      (∀ v, v ∈ Set.range c ↔ v ∈ objects p ∧ v < ofDual x) ∧
      D.IsReduced (.inl ⟨⟨ofDual x, m, c, hc⟩, fun i => time t (c i) p, a⟩) ∧
      hocolimLift D (Hocolim.mk (diagram D) p (fun j => t j) a) =
        Quot.mk _ (.inl ⟨⟨ofDual x, m, c, hc⟩, fun i => time t (c i) p, a⟩) := by
  obtain ⟨m, c, hc, h⟩ := exists_list p (· < ofDual x)
  refine ⟨m, c, hc, h, ⟨fun i => ?_, ha⟩, (cell_extendSeq D p t a).trans ?_⟩
  · exact ⟨(time_ne p ht).1, (time_ne p ht).2 ((h _).1 ⟨i, rfl⟩).1⟩
  · exact cell_eq D p hc (fun v => time t v p) t (fun _ _ => rfl) (fun v hv hv' =>
      (h v).2 ⟨by_contra fun h' => hv' (time_eq_one t p h'), hv⟩) a

/-- The map of the homotopy colimits is injective. -/
theorem injective_hocolimLift : Function.Injective (hocolimLift D) := by
  intro z z' h
  rcases exists_reduced D z with rfl | ⟨x, y, p, t, a, hp, ht, ha, rfl⟩ <;>
    rcases exists_reduced D z' with rfl | ⟨x', y', p', t', a', hp', ht', ha', rfl⟩
  · rfl
  · obtain ⟨m, c, hc, -, hr, e⟩ := exists_hocolimLift_mk D p' ht' ha'
    exact nomatch D.eq_of_mk_eq (a := .inr PUnit.unit) trivial hr (h.trans e)
  · obtain ⟨m, c, hc, -, hr, e⟩ := exists_hocolimLift_mk D p ht ha
    exact nomatch D.eq_of_mk_eq (b := .inr PUnit.unit) hr trivial (e.symm.trans h)
  · obtain ⟨m, c, hc, hm, hr, e⟩ := exists_hocolimLift_mk D p ht ha
    obtain ⟨m', c', hc', hm', hr', e'⟩ := exists_hocolimLift_mk D p' ht' ha'
    have key := Sum.inl.inj (D.eq_of_mk_eq hr hr' (e.symm.trans (h.trans e')))
    obtain ⟨hC, hta⟩ := Sigma.mk.inj key
    obtain ⟨hx, hC⟩ := Sigma.mk.inj hC
    obtain rfl := ofDual.injective hx
    obtain ⟨rfl, hC⟩ := Sigma.mk.inj (eq_of_heq hC)
    obtain rfl := congrArg Subtype.val (eq_of_heq hC)
    obtain ⟨htt, rfl⟩ := Prod.mk.inj (eq_of_heq hta)
    obtain ⟨hpp, htt'⟩ := path_eq_of_times p p' hp hp' (fun j hj => (ht j hj).2.ne)
      (fun j hj => (ht' j hj).2.ne) fun v hv => by
        by_cases hvc : v ∈ Set.range c
        · obtain ⟨i, rfl⟩ := hvc
          exact congrFun htt i
        · rw [time_eq_one t p fun h => hvc ((hm v).2 ⟨h, hv⟩),
            time_eq_one t' p' fun h => hvc ((hm' v).2 ⟨h, hv⟩)]
    obtain ⟨rfl, hpp⟩ := Sigma.mk.inj hpp
    obtain rfl := eq_of_heq hpp
    exact congrArg (fun s => Hocolim.mk (diagram D) p s a) (funext fun j => htt' j j.2)

end Reduced

section Equiv

variable (D : Canon.LinkHomology.HomotopyCoherentDiagram P)

/-- The map of the homotopy colimits is surjective. -/
theorem surjective_hocolimLift : Function.Surjective (hocolimLift D) := by
  refine Quot.ind ?_
  rintro (⟨C, t, a⟩ | _)
  · obtain ⟨y, p, hp⟩ := exists_hocolimLift_eq D C
    exact ⟨_, hp t a⟩
  · exact ⟨(Hocolim (diagram D)).pt, rfl⟩

/-- **Homotopy colimits.**  The homotopy colimit of a diagram on a poset is the official one of its
official diagram. -/
noncomputable def hocolimEquiv : (Hocolim (diagram D)).right ≃ₜ D.Hocolim where
  toEquiv := Equiv.ofBijective (hocolimLift D)
    ⟨injective_hocolimLift D, surjective_hocolimLift D⟩
  continuous_toFun := (hocolimLift D).continuous
  continuous_invFun := by
    refine (isQuotientMap_quot_mk (r := D.CellRel)).continuous_iff.2
      (continuous_sum_dom.2 ⟨continuous_sigma fun C => ?_, continuous_of_const fun _ _ => rfl⟩)
    obtain ⟨y, p, hp⟩ := exists_hocolimLift_eq D C
    have h : Continuous fun q : (Fin C.length → I) × D.space C.top =>
        Hocolim.mk (diagram D) p (fun j => extendSeq q.1 j) q.2 :=
      (Hocolim.continuous_mk (diagram D) p).comp ((continuous_pi fun j => (continuous_apply _).comp
        (continuous_extendSeq.comp continuous_fst)).prodMk continuous_snd)
    exact h.congr fun q => (Equiv.eq_symm_apply (Equiv.ofBijective (hocolimLift D)
      ⟨injective_hocolimLift D, surjective_hocolimLift D⟩)).2 (hp q.1 q.2)

variable {D} {E : Canon.LinkHomology.HomotopyCoherentDiagram P}

/-- **Maps of homotopy colimits.**  A strictly natural map induces the official map of the official
homotopy colimits. -/
theorem hocolimEquiv_hocolimMap (f : D.Hom E) (z : (Hocolim (diagram D)).right) :
    hocolimEquiv E (hocolimMap (homEquiv f) z) = f.hocolimMap (hocolimEquiv D z) := by
  induction z using Hocolim.induction_on (diagram D) with
  | base => rfl
  | mk p t a => rfl

/-- **Homeomorphisms of homotopy colimits.**  A strictly natural family of homeomorphisms induces
the official homeomorphism of the official homotopy colimits. -/
theorem hocolimHomeomorph_trans (φ : ∀ x, D.space x ≃ₜ E.space x)
    (hbase : ∀ x, φ x (D.base x) = E.base x)
    (hmap : ∀ {x y : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween x c y) (t : Fin m → I)
      (p : D.space x), φ y (D.map hc (t, p)) = E.map hc (t, φ x p)) :
    (hocolimHomeomorph (homEquiv ⟨fun x => (φ x : C(D.space x, E.space x)), hbase,
        fun hc t p => (hmap hc t p).symm⟩) fun x => (φ (ofDual x)).isHomeomorph).trans
      (hocolimEquiv E) = (hocolimEquiv D).trans
        (Canon.LinkHomology.HomotopyCoherentDiagram.hocolimCongr φ hbase hmap) :=
  Homeomorph.ext fun z => by
    induction z using Hocolim.induction_on (diagram D) with
    | base => rfl
    | mk p t a => rfl

end Equiv

end Published3.Links.CoherentHocolims
