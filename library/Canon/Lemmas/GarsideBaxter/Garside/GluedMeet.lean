import Canon.Lemmas.GarsideBaxter.Garside.GluedGerm

/-!
# Meets in a completed germ

Divisibility in a completed germ is old divisibility on old elements and componentwise
divisibility on factored ones. It has meets as soon as the old germ has three properties: meets
with every element that is not the complement of a horizontal one, a greatest horizontal divisor
of such an element, and, in each component, a greatest common divisor inside the component of two
complements of elements without a common multiple there.

* `GarsideBaxter.PreGerm.Horizontal.exists_coord_meet`: meets in a doubled component.
* `GarsideBaxter.PreGerm.Horizontal.exists_factor_meet`: meets in the factored part.
* `GarsideBaxter.PreGerm.Horizontal.exists_gluedMul_meet`: meets in the completed germ.
-/

namespace GarsideBaxter

namespace PreGerm

variable {P : Type*} {G : PreGerm P}

/-- A left complement divides a left complement exactly when the complemented elements divide
each other on the right in the opposite direction. -/
theorem pre_lc_lc_iff {a b : P} : G.Pre (G.lc a) (G.lc b) ↔ ∃ x, G.IsMul x b a := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, h⟩ := G.assoc.1 ⟨_, hx, G.lc_mul b⟩
    exact ⟨x, G.cancel_left h (G.lc_mul a) ▸ hy⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, h⟩ := G.assoc.2 ⟨_, hx, G.lc_mul a⟩
    exact ⟨x, lc_eq h ▸ hy⟩

/-- An element divides a left complement exactly when the complemented element divides its right
complement on the right. -/
theorem pre_lc_iff {a b : P} : G.Pre a (G.lc b) ↔ ∃ x, G.IsMul x b (G.rc a) := by
  rw [← pre_lc_lc_iff, lc_rc]

/-- An element divides a left complement exactly when the complemented element can be multiplied
by its conjugate. -/
theorem pre_lc_iff_exists_mul {a b : P} :
    G.Pre a (G.lc b) ↔ ∃ c, G.IsMul b (G.conj a) c := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := pre_lc_iff.1 h
    exact ⟨G.rc x, (rc_mul_conj hx).1⟩
  · rintro ⟨c, hc⟩
    obtain ⟨y, hy, h⟩ := G.assoc.2 ⟨c, hc, G.lc_mul c⟩
    refine pre_lc_iff.2 ⟨G.lc c, ?_⟩
    have : G.lc (G.conj a) = y := lc_eq h
    rwa [← this, PreGerm.conj, lc_rc] at hy

namespace Horizontal

variable {ι : Type*} {H : G.Horizontal ι}

/-- Divisibility of horizontal elements is componentwise. -/
theorem pre_iff_comp {a c : P} (ha : a ∈ H.carrier) (hc : c ∈ H.carrier) :
    G.Pre a c ↔ ∀ i, G.Pre (H.comp i a) (H.comp i c) := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact ⟨H.comp i x, (H.mul_iff ha (H.right_mem hx hc) hc).1 hx i⟩
  · intro h
    choose x hx using h
    obtain ⟨b, hb, he⟩ := H.combine x fun i => (fixed_comp i hc).right (hx i)
    exact ⟨b, (H.mul_iff ha hb hc).2 fun i => (he i).symm ▸ hx i⟩

/-! ### The doubled components as subsets of the old germ -/

variable (G) in
/-- The old element that a pair of a degree and a component element stands for. -/
noncomputable def pairValue (x : Bool × P) : P := bif x.1 then G.lc x.2 else x.2

/-- Divisibility in a doubled component is old divisibility. -/
theorem exists_dMul_iff {i : ι} {x y : Bool × P} (hx : H.Fixed i x.2) (hy : H.Fixed i y.2) :
    (∃ z, H.Fixed i z.2 ∧ DMul G x z y) ↔ G.Pre (pairValue G x) (pairValue G y) := by
  obtain ⟨_ | _, a⟩ := x <;> obtain ⟨_ | _, b⟩ := y <;> dsimp only at hx hy <;>
    simp only [pairValue, cond_false, cond_true]
  · constructor
    · rintro ⟨⟨_ | _, c⟩, hc, h⟩ <;> simp only [DMul, Bool.false_eq_true, true_and,
        false_and] at h
      exact ⟨c, h⟩
    · rintro ⟨c, h⟩
      exact ⟨(false, c), hy.right h, rfl, h⟩
  · constructor
    · rintro ⟨⟨_ | _, c⟩, hc, h⟩ <;> simp only [DMul, Bool.true_eq_false, true_and,
        false_and] at h
      exact pre_lc_iff_exists_mul.2 ⟨c, h⟩
    · intro h
      obtain ⟨c, hc⟩ := pre_lc_iff_exists_mul.1 h
      exact ⟨(true, c), hy.mul hc hx.conj, rfl, hc⟩
  · constructor
    · rintro ⟨⟨_ | _, c⟩, hc, h⟩ <;> simp [DMul] at h
    · rintro ⟨c, h⟩
      exact absurd (H.left_mem h hy.1) fun h' => H.rc_not_mem h' (by rw [rc_lc]; exact hx.1)
  · constructor
    · rintro ⟨⟨_ | _, c⟩, hc, h⟩ <;> simp only [DMul, true_and] at h
      exact pre_lc_lc_iff.2 ⟨c, h⟩
    · intro h
      obtain ⟨c, hc⟩ := pre_lc_lc_iff.1 h
      exact ⟨(false, c), hx.left hc, rfl, hc⟩

/-- Componentwise divisibility in the factored part. -/
theorem exists_fMul_iff {f g : H.Factor} :
    (∃ h, H.FMul f h g) ↔
      ∀ i, G.Pre (pairValue G (H.coord i f)) (pairValue G (H.coord i g)) := by
  constructor
  · rintro ⟨h, hh⟩ i
    exact (exists_dMul_iff (fixed_coord i f) (fixed_coord i g)).1 ⟨_, fixed_coord i h, hh i⟩
  · intro h
    choose z hz hm using fun i => (exists_dMul_iff (fixed_coord i f) (fixed_coord i g)).2 (h i)
    obtain ⟨k, hk⟩ := exists_coord z hz
    exact ⟨k, fun i => (hk i).symm ▸ hm i⟩

/-- A divisor has a smaller degree in every component. -/
theorem deg_eq_false_of_exists_fMul {f g : H.Factor} (h : ∃ k, H.FMul f k g) {i : ι}
    (hg : g.1 i = false) : f.1 i = false := by
  obtain ⟨k, hk⟩ := h
  have := (hk.deg i).2
  rw [hg] at this
  exact (Bool.or_eq_false_iff.1 this.symm).1

/-! ### Divisibility in the completed germ -/

variable [Nonempty ι]

/-- Divisibility between factored elements is componentwise. -/
theorem exists_gluedMul_ofFactor_iff {f g : H.Factor} :
    (∃ q, H.GluedMul (H.ofFactor f) q (H.ofFactor g)) ↔ ∃ h, H.FMul f h g := by
  refine ⟨?_, fun ⟨h, e⟩ => ⟨_, gluedMul_of_fMul e⟩⟩
  rintro ⟨q, ⟨a, b, c, hf, rfl, hg, e⟩ | ⟨f', h, g', hf, rfl, hg, e⟩⟩
  · have hb : b ∈ H.carrier ∨ G.rc b ∈ H.carrier := by
      rcases inl_mem_range_ofFactor.1 ⟨g, hg⟩ with hc | hc
      · exact Or.inl (H.right_mem e hc)
      · rcases inl_mem_range_ofFactor.1 ⟨f, hf⟩ with ha | ha
        · exact Or.inr (H.mul_mem (rc_mul_conj e).2 hc (H.conj_mem_iff.2 ha))
        · exact Or.inl (H.left_mem (rc_mul_conj e).1 ha)
    obtain ⟨k, hk⟩ := inl_mem_range_ofFactor.2 hb
    obtain ⟨h, hh, e'⟩ := fMul_of_isMul e hf hk
    obtain rfl := ofFactor_injective (hh.trans hg.symm)
    exact ⟨k, e'⟩
  · obtain rfl := ofFactor_injective hf
    obtain rfl := ofFactor_injective hg
    exact ⟨h, e⟩

/-- A divisor of an old element that is no complement of a horizontal one is old. -/
theorem exists_inl_of_gluedMul {a : P} (ha : G.rc a ∉ H.carrier) {e q : H.Glued}
    (h : H.GluedMul e q (Sum.inl a)) : ∃ x, e = Sum.inl x ∧ G.Pre x a := by
  obtain ⟨x, b, c, rfl, rfl, hc, e'⟩ | ⟨f, k, g, rfl, rfl, hg, e'⟩ := h
  · exact ⟨x, rfl, b, (Sum.inl_injective hc).symm ▸ e'⟩
  · obtain ⟨hσ, -⟩ | ⟨-, hu⟩ := ofFactor_eq_inl.1 hg.symm
    · have hf : f.1 = fun _ => false :=
        funext fun i => deg_eq_false_of_exists_fMul ⟨k, e'⟩ (congrFun hσ i)
      have hk : k.1 = fun _ => false := funext fun i => by
        have := (e'.deg i).2
        rw [congrFun hσ i] at this
        exact (Bool.or_eq_false_iff.1 this.symm).2
      have hfi : H.ofFactor f = Sum.inl (f.2 : P) := ofFactor_eq_inl.2 (Or.inl ⟨hf, rfl⟩)
      exact ⟨_, hfi, _, isMul_of_fMul e' hfi (ofFactor_eq_inl.2 (Or.inl ⟨hk, rfl⟩)) hg.symm⟩
    · exact absurd (by rw [← hu, rc_lc]; exact g.2.2) ha

omit [Nonempty ι] in
/-- A divisor of a new element is factored. -/
theorem mem_range_of_gluedMul_inr {g : {f : H.Factor // ¬IsDiag f}} {e q : H.Glued}
    (h : H.GluedMul e q (Sum.inr g)) : e ∈ Set.range H.ofFactor := by
  obtain ⟨-, -, c, -, -, hc, -⟩ | ⟨f, -, -, rfl, -, -, -⟩ := h
  · exact absurd hc Sum.inr_ne_inl
  · exact ⟨f, rfl⟩

/-- An old element dividing a new one is horizontal. -/
theorem mem_carrier_of_gluedMul_inr {g : {f : H.Factor // ¬IsDiag f}} {x : P} {q : H.Glued}
    (h : H.GluedMul (Sum.inl x) q (Sum.inr g)) : x ∈ H.carrier := by
  obtain ⟨f, hf⟩ := mem_range_of_gluedMul_inr h
  obtain ⟨-, hu⟩ | ⟨hσ, -⟩ := ofFactor_eq_inl.1 hf
  · exact hu ▸ f.2.2
  · rw [← hf, ← ofFactor_of_not_isDiag g.2] at h
    obtain ⟨k, hk⟩ := exists_gluedMul_ofFactor_iff.1 ⟨q, h⟩
    exact absurd (fun i j => by
      have hi := (hk.deg i).2
      have hj := (hk.deg j).2
      simp only [hσ, Bool.true_or] at hi hj
      rw [hi, hj]) g.2

/-! ### Meets -/

variable (hswap : ∀ a c : P, G.Pre a c ↔ ∃ x, G.IsMul x a c)
variable (hA : ∀ a : P, G.rc a ∉ H.carrier → ∀ b, ∃ d, G.Pre d a ∧ G.Pre d b ∧
  ∀ e, G.Pre e a → G.Pre e b → G.Pre e d)
variable (hB : ∀ a : P, G.rc a ∉ H.carrier → ∃ h ∈ H.carrier, G.Pre h a ∧
  ∀ h' ∈ H.carrier, G.Pre h' a → G.Pre h' h)
variable (hC : ∀ i g g', H.Fixed i g → H.Fixed i g' →
  (∀ j, H.Fixed i j → G.Pre g j → ¬G.Pre g' j) →
  ∃ a, H.Fixed i a ∧ G.Pre a (G.lc g) ∧ G.Pre a (G.lc g') ∧
    ∀ b, H.Fixed i b → G.Pre b (G.lc g) → G.Pre b (G.lc g') → G.Pre b a)

include hswap hA hC in
omit [Nonempty ι] in
/-- Meets in a doubled component. -/
theorem exists_coord_meet (i : ι) {x y : Bool × P} (hx : H.Fixed i x.2) (hy : H.Fixed i y.2) :
    ∃ z : Bool × P, H.Fixed i z.2 ∧ G.Pre (pairValue G z) (pairValue G x) ∧
      G.Pre (pairValue G z) (pairValue G y) ∧
      ∀ w : Bool × P, H.Fixed i w.2 → G.Pre (pairValue G w) (pairValue G x) →
        G.Pre (pairValue G w) (pairValue G y) → G.Pre (pairValue G w) (pairValue G z) := by
  have hlc : ∀ {a b : P}, G.Pre (G.lc a) (G.lc b) ↔ G.Pre b a := fun {a b} =>
    pre_lc_lc_iff.trans (hswap b a).symm
  have hbot : ∀ a u, H.Fixed i a → ∃ z : Bool × P, H.Fixed i z.2 ∧ G.Pre (pairValue G z) a ∧
      G.Pre (pairValue G z) u ∧ ∀ w : Bool × P, G.Pre (pairValue G w) a →
        G.Pre (pairValue G w) u → G.Pre (pairValue G w) (pairValue G z) := fun a u ha => by
    obtain ⟨d, hd, hd', hmax⟩ := hA a (H.rc_not_mem ha.1) u
    obtain ⟨q, hq⟩ := hd
    exact ⟨(false, d), ha.left hq, ⟨q, hq⟩, hd', fun w => hmax _⟩
  obtain ⟨_ | _, g⟩ := x
  · obtain ⟨z, h1, h2, h3, h4⟩ := hbot g (pairValue G y) hx
    exact ⟨z, h1, h2, h3, fun w _ => h4 w⟩
  obtain ⟨_ | _, g'⟩ := y
  · obtain ⟨z, h1, h2, h3, h4⟩ := hbot g' (G.lc g) hy
    exact ⟨z, h1, h3, h2, fun w _ ha hb => h4 w hb ha⟩
  dsimp only at hx hy
  simp only [pairValue, cond_true]
  by_cases hj : ∃ j, H.Fixed i j ∧ G.Pre g j ∧ G.Pre g' j
  · classical
    have hn : ∃ n j, H.Fixed i j ∧ G.Pre g j ∧ G.Pre g' j ∧ G.len j = n := by
      obtain ⟨j, h1, h2, h3⟩ := hj
      exact ⟨_, j, h1, h2, h3, rfl⟩
    obtain ⟨j, hjf, hgj, hgj', hlen⟩ := Nat.find_spec hn
    have hmin : ∀ u, G.Pre g u → G.Pre g' u → G.Pre j u := fun u hu hu' => by
      obtain ⟨d, hd, hd', hmax⟩ := hA j (H.rc_not_mem hjf.1) u
      obtain ⟨q, hq⟩ := hd
      have hfd := hjf.left hq
      have hle : G.len j ≤ G.len d :=
        hlen ▸ Nat.find_min' hn ⟨d, hfd, hmax g hgj hu, hmax g' hgj' hu', rfl⟩
      exact Pre.eq_of_len_le ⟨q, hq⟩ hle ▸ hd'
    refine ⟨(true, j), hjf, hlc.2 hgj, hlc.2 hgj', ?_⟩
    rintro ⟨_ | _, b⟩ hb h h' <;> simp only [cond_false, cond_true] at h h' ⊢
    · exact pre_lc_iff.2 ((hswap _ _).1 (hmin _ ((hswap _ _).2 (pre_lc_iff.1 h))
        ((hswap _ _).2 (pre_lc_iff.1 h'))))
    · exact hlc.2 (hmin b (hlc.1 h) (hlc.1 h'))
  · obtain ⟨a, ha, hag, hag', hmax⟩ := hC i g g' hx hy fun j h1 h2 h3 => hj ⟨j, h1, h2, h3⟩
    refine ⟨(false, a), ha, hag, hag', ?_⟩
    rintro ⟨_ | _, b⟩ hb h h' <;> simp only [cond_false, cond_true] at h h' ⊢
    · exact hmax b hb h h'
    · exact absurd ⟨b, hb, hlc.1 h, hlc.1 h'⟩ hj

include hswap hA hC in
omit [Nonempty ι] in
/-- Meets in the factored part. -/
theorem exists_factor_meet (f g : H.Factor) :
    ∃ m : H.Factor, (∃ h, H.FMul m h f) ∧ (∃ h, H.FMul m h g) ∧
      ∀ e : H.Factor, (∃ h, H.FMul e h f) → (∃ h, H.FMul e h g) → ∃ h, H.FMul e h m := by
  choose z hz h1 h2 h3 using fun i =>
    exists_coord_meet hswap hA hC i (fixed_coord i f) (fixed_coord i g)
  obtain ⟨m, hm⟩ := exists_coord z hz
  exact ⟨m, exists_fMul_iff.2 fun i => by rw [hm i]; exact h1 i,
    exists_fMul_iff.2 fun i => by rw [hm i]; exact h2 i, fun e he he' =>
      exists_fMul_iff.2 fun i => by
        rw [hm i]
        exact h3 i _ (fixed_coord i e) (exists_fMul_iff.1 he i) (exists_fMul_iff.1 he' i)⟩

include hswap hA hB hC in
/-- Meets of an old element that is no complement of a horizontal one. -/
theorem exists_gluedMul_meet_inl {a : P} (ha : G.rc a ∉ H.carrier) (q : H.Glued) :
    ∃ d, (∃ x, H.GluedMul d x (Sum.inl a)) ∧ (∃ y, H.GluedMul d y q) ∧
      ∀ e, (∃ x, H.GluedMul e x (Sum.inl a)) → (∃ y, H.GluedMul e y q) →
        ∃ z, H.GluedMul e z d := by
  have hinl : ∀ {u v : P}, G.Pre u v → ∃ x, H.GluedMul (Sum.inl u) x (Sum.inl v) :=
    fun ⟨x, hx⟩ => ⟨Sum.inl x, gluedMul_inl_iff.2 ⟨_, rfl, hx⟩⟩
  obtain b | g := q
  · obtain ⟨d, hd, hd', hmax⟩ := hA a ha b
    refine ⟨Sum.inl d, hinl hd, hinl hd', fun e ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
    obtain ⟨u, rfl, hu⟩ := exists_inl_of_gluedMul ha hx
    obtain ⟨w, -, hw⟩ := gluedMul_inl_inl_right_iff.1 hy
    exact hinl (hmax u hu ⟨w, hw⟩)
  obtain ⟨b, hb, hba, hbmax⟩ := hB a ha
  obtain ⟨m, hmb, hmg, hmax⟩ := exists_factor_meet hswap hA hC (fun _ => false, ⟨b, hb⟩) g.1
  obtain ⟨σ, u⟩ := m
  obtain rfl : σ = fun _ => false := funext fun i => deg_eq_false_of_exists_fMul hmb rfl
  have hg := ofFactor_of_not_isDiag g.2
  obtain ⟨k, hk⟩ := exists_gluedMul_ofFactor_iff.2 hmb
  rw [ofFactor_false, ofFactor_false] at hk
  obtain ⟨w, -, hw⟩ := gluedMul_inl_inl_right_iff.1 hk
  refine ⟨Sum.inl (u : P), hinl (Pre.trans ⟨w, hw⟩ hba), ?_, fun e ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  · rw [← ofFactor_false u, ← hg]
    exact exists_gluedMul_ofFactor_iff.2 hmg
  · obtain ⟨v, rfl, hv⟩ := exists_inl_of_gluedMul ha hx
    have hvH := mem_carrier_of_gluedMul_inr hy
    rw [← ofFactor_false ⟨v, hvH⟩, ← hg] at hy
    rw [← ofFactor_false u, ← ofFactor_false ⟨v, hvH⟩]
    refine exists_gluedMul_ofFactor_iff.2 (hmax _ (exists_gluedMul_ofFactor_iff.1 ?_)
      (exists_gluedMul_ofFactor_iff.1 ⟨y, hy⟩))
    simp only [ofFactor_false]
    exact hinl (hbmax v hvH hv)

include hswap hA hB hC in
/-- **Meets in a completed germ.** -/
theorem exists_gluedMul_meet (p q : H.Glued) :
    ∃ d, (∃ x, H.GluedMul d x p) ∧ (∃ y, H.GluedMul d y q) ∧
      ∀ e, (∃ x, H.GluedMul e x p) → (∃ y, H.GluedMul e y q) → ∃ z, H.GluedMul e z d := by
  by_cases hp : ∃ a, p = Sum.inl a ∧ G.rc a ∉ H.carrier
  · obtain ⟨a, rfl, ha⟩ := hp
    exact exists_gluedMul_meet_inl hswap hA hB hC ha q
  by_cases hq : ∃ a, q = Sum.inl a ∧ G.rc a ∉ H.carrier
  · obtain ⟨a, rfl, ha⟩ := hq
    obtain ⟨d, h1, h2, h3⟩ := exists_gluedMul_meet_inl hswap hA hB hC ha p
    exact ⟨d, h2, h1, fun e he he' => h3 e he' he⟩
  have hfac : ∀ r : H.Glued, (¬∃ a, r = Sum.inl a ∧ G.rc a ∉ H.carrier) →
      r ∈ Set.range H.ofFactor := by
    rintro (a | g) h
    · exact inl_mem_range_ofFactor.2 (Or.inr (not_not.1 fun h' => h ⟨a, rfl, h'⟩))
    · exact ⟨g.1, ofFactor_of_not_isDiag g.2⟩
  obtain ⟨f, rfl⟩ := hfac p hp
  obtain ⟨g, rfl⟩ := hfac q hq
  obtain ⟨m, hmf, hmg, hmax⟩ := exists_factor_meet hswap hA hC f g
  refine ⟨H.ofFactor m, exists_gluedMul_ofFactor_iff.2 hmf, exists_gluedMul_ofFactor_iff.2 hmg,
    fun e ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  by_cases he : e ∈ Set.range H.ofFactor
  · obtain ⟨k, rfl⟩ := he
    exact exists_gluedMul_ofFactor_iff.2 (hmax k (exists_gluedMul_ofFactor_iff.1 ⟨x, hx⟩)
      (exists_gluedMul_ofFactor_iff.1 ⟨y, hy⟩))
  obtain ⟨u, rfl⟩ : ∃ u, e = Sum.inl u := by
    obtain u | k := e
    · exact ⟨u, rfl⟩
    · exact absurd ⟨k.1, ofFactor_of_not_isDiag k.2⟩ he
  rw [inl_mem_range_ofFactor, not_or] at he
  have key : ∀ (r : H.Factor) (z : H.Glued), H.GluedMul (Sum.inl u) z (H.ofFactor r) →
      r.1 = (fun _ => true) ∧ G.Pre u (G.lc (r.2 : P)) := by
    intro r z hz
    by_cases hd : IsDiag r
    · have hr : H.ofFactor r = Sum.inl (H.diagValue r) := by rw [ofFactor, dif_pos hd]
      rw [hr] at hz
      obtain ⟨b, -, hb⟩ := gluedMul_inl_inl_right_iff.1 hz
      obtain ⟨-, hv⟩ | ⟨hσ, hv⟩ := ofFactor_eq_inl.1 hr
      · exact absurd (H.left_mem hb (hv ▸ r.2.2)) he.1
      · exact ⟨hσ, b, hv.symm ▸ hb⟩
    · rw [ofFactor_of_not_isDiag hd] at hz
      exact absurd (mem_carrier_of_gluedMul_inr hz) he.1
  obtain ⟨hf, huf⟩ := key f x hx
  obtain ⟨hg, hug⟩ := key g y hy
  -- the greatest horizontal divisor of the complement bounds both elements
  obtain ⟨h, hh, hhu, hhmax⟩ := hB (G.rc u) fun h' => he.1 (H.conj_mem_iff.1 h')
  have hle : ∀ r : H.Factor, r.1 = (fun _ => true) → G.Pre u (G.lc (r.2 : P)) →
      ∃ k, H.FMul (fun _ => true, ⟨h, hh⟩) k r := fun r hr hur => by
    refine exists_fMul_iff.2 fun i => ?_
    have h1 : G.Pre (r.2 : P) h := hhmax _ r.2.2 ((hswap _ _).2 (pre_lc_iff.1 hur))
    have h2 := (pre_iff_comp r.2.2 hh).1 h1 i
    simp only [coord, hr, pairValue, cond_true]
    exact pre_lc_lc_iff.2 ((hswap _ _).1 h2)
  have hm := hmax _ (hle f hf huf) (hle g hg hug)
  obtain ⟨σ, v⟩ := m
  obtain rfl : σ = fun _ => true := funext fun i => by
    obtain ⟨k, hk⟩ := hm
    simpa using (hk.deg i).2
  obtain ⟨k, hk⟩ := exists_gluedMul_ofFactor_iff.2 hm
  rw [ofFactor_true, ofFactor_true] at hk
  obtain ⟨w, -, hw⟩ := gluedMul_inl_inl_right_iff.1 hk
  obtain ⟨s, hs⟩ := Pre.trans (pre_lc_iff.2 ((hswap _ _).1 hhu)) ⟨w, hw⟩
  rw [ofFactor_true]
  exact ⟨Sum.inl s, gluedMul_inl_iff.2 ⟨_, rfl, hs⟩⟩

end Horizontal

end PreGerm

end GarsideBaxter
