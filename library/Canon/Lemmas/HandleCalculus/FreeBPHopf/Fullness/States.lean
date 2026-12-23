/-
Morphisms of handlebodies with empty target as composites of the handles.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Fullness.Pure

/-!
# Morphisms to the empty handlebody

Read from the bottom, a Kirby diagram between identity diagrams stays the tangle of a morphism
made of handles followed by a braid: minima add units, maxima integrals or products after the
braid is brought to its first two strands, and dotted unknots are actions of integral elements.
At the empty top the braid is trivial.

## Main definitions

* `HandleCalculus.Strands.IsState`: a generated morphism followed by a braid of the strands after
  some whole pairs.

## Main results

* `HandleCalculus.Strands.of_target_zero`: every morphism to genus zero has the property.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat Kirby.HandlebodyCat

namespace HandleCalculus.Strands

variable {W : MorphismProperty HandlebodyCat} {n p N N' : ℕ}

/-- The tangle of a morphism with the property followed by a braid after `p` pairs. -/
def IsState (W : MorphismProperty HandlebodyCat) (p : ℕ) {n N : ℕ} (u : Tang (2 * n) N) : Prop :=
  ∃ (m : ℕ) (h : 2 * p + 2 * m + 0 = N) (f : (HandlebodyCat.mk n) ⟶ ⟨p + m⟩), W f ∧
    ∃ b : Tang (2 * m) (2 * m), IsBraid b ∧
      u = tangle f ≫ place (2 * p) 0 b (N := 2 * (p + m)) (by omega) h

theorem isState_of_absorbed (hW : ContainsHandles W) {k : ℕ}
    {f : (HandlebodyCat.mk n) ⟶ ⟨k⟩} (hf : W f) {m M : ℕ} {q : Tang (2 * k) (2 * p + M + 0)}
    (hq : Absorbed W q) {b : Tang M m} (hb : IsBraid b) (h : 2 * p + m + 0 = N) :
    IsState W p (tangle f ≫ q ≫ place (2 * p) 0 b rfl h) := by
  obtain rfl := hb.ends_eq
  obtain ⟨a, a', ha, ha', g, hg, e⟩ := hq
  obtain rfl : a = k := by omega
  obtain ⟨j, rfl⟩ : ∃ j, a' = p + j := ⟨a' - p, by omega⟩
  obtain rfl : M = 2 * j := by omega
  refine ⟨j, h, f ≫ g, hW.comp hf hg, b, hb, ?_⟩
  simp only [castEnds_self, Category.id_comp] at e
  rw [tangle_comp, ← tangle_comp_idClass f, Category.assoc, ← Category.assoc (idClass _) q, e]
  simp only [Category.assoc, castEnds_comp_place]
  rw [← Category.assoc (idClass a) (tangle g),
    show idClass a ≫ tangle g = tangle g from idClass_comp_tangle g]

theorem IsState.comp_braid {u : Tang (2 * n) N} (hu : IsState W p u)
    {M M' : ℕ} {c : Tang M M'} (hc : IsBraid c) (h : 2 * p + M + 0 = N)
    (h' : 2 * p + M' + 0 = N') : IsState W p (u ≫ place (2 * p) 0 c h h') := by
  obtain ⟨m, hm, f, hf, b, hb, rfl⟩ := hu
  obtain rfl : M = 2 * m := by omega
  obtain rfl := hc.ends_eq
  refine ⟨m, h', f, hf, b ≫ c, hb.comp hc, ?_⟩
  rw [Category.assoc, place_comp]

theorem IsState.comp_braid_zero {u : Tang (2 * n) N}
    (hu : IsState W 0 u) {c : Tang N N'} (hc : IsBraid c) : IsState W 0 (u ≫ c) := by
  have := hu.comp_braid hc (N' := N') (by omega) (by omega)
  simpa only [Nat.mul_zero, place_zero, castEnds_self, Category.comp_id, Category.id_comp]
    using this

theorem isState_idClass (hW : ContainsHandles W) (n : ℕ) : IsState W 0 (idClass n) := by
  refine ⟨n, by omega, eqToHom (congrArg HandlebodyCat.mk (Nat.zero_add n).symm), hW.of_eq _,
    𝟙 _, .refl rfl, ?_⟩
  rw [tangle_eqToHom, place_id, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem mulTang_eq : mulTang = place 1 1 capTang (N := 4) (N' := 2) rfl rfl := by
  refine eq_of_heq (HEq.trans ?_ (place_heq capTang rfl rfl).symm)
  rw [mulTang, mulTangle, KirbyTangleCat.associator_eq, KirbyTangleCat.associator_eq, eqToIso.hom,
    eqToIso.inv, KirbyTangleCat.leftUnitor_eq, eqToIso.hom, eqToHom_comp_heq_iff]
  refine HEq.trans ?_ (whisker_assoc_heq strand strand capOne).symm
  refine whiskerLeft_heq rfl rfl rfl ?_
  rw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

/-- A crossing of the second and third strands before a maximum of the first two. -/
theorem sigma_comp_cap :
    place 1 1 (sigma true) (N := 4) (N' := 4) rfl rfl ≫ place 0 2 capTang (N' := 2) rfl rfl =
      place 0 2 (sigma false) (N := 4) (N' := 4) rfl rfl ≫ place 1 1 capTang rfl rfl := by
  have h := xing_natural_right capTang 1
  rw [xing_zero_right, show xing 1 2 = xing 1 (1 + 1) from rfl, xing_add_right] at h
  have h2 := congrArg (fun t => place 0 1 t (N := 4) (N' := 2) rfl rfl) h
  rw [← place_comp (M := 2) _ _ _ (by omega), ← place_comp (M := 4) _ _ _ (by omega),
    ← place_comp (M := 4) _ _ _ (by omega), place_castEnds, place_place, place_place, place_place,
    castEnds_self, Category.comp_id] at h2
  simp only [place_place, Nat.add_zero, Nat.zero_add, Category.assoc] at h2
  rw [h2, ← Category.assoc (place 0 2 (sigma false) _ _), show xing 1 1 = sigma true from rfl,
    place_comp, show sigma false ≫ sigma true = 𝟙 _ from sigma_comp_not false, place_id,
    castEnds_self, Category.id_comp]

theorem place_cup_eq (L R : ℕ) (h : L + 0 + R = N) (h' : L + 2 + R = N') :
    place L R cupTang h h' = place 0 (L + R) cupTang (N' := 2 + N) (by omega) (by omega) ≫
      place 0 R (xing 2 L) (by omega) (by omega) := by
  have e := congrArg (fun t => place 0 R (a := 0 + L) (b := L + 2) t (N := N) (N' := N')
    (by omega) (by omega)) (xing_natural_left cupTang L)
  rw [← place_comp (M := 2 + N) _ _ _ (by omega), ← place_comp (M := N) _ _ _ (by omega),
    xing_zero_left, place_castEnds, place_place, place_place, castEnds_self,
    Category.id_comp] at e
  simp only [Nat.add_zero, Nat.zero_add] at e
  exact e.symm

theorem place_cap_eq (L R : ℕ) (h : L + 2 + R = N) (h' : L + 0 + R = N') :
    place L R capTang h h' = place 0 R (xing L 2) (N' := N) (by omega) (by omega) ≫
      place 0 (L + R) capTang (by omega) (by omega) := by
  have e := congrArg (fun t => place 0 R (a := L + 2) (b := 0 + L) t (N := N) (N' := N')
    (by omega) (by omega)) (xing_natural_right capTang L)
  rw [← place_comp (M := N') _ _ _ (by omega), ← place_comp (M := N) _ _ _ (by omega),
    xing_zero_right, place_castEnds, place_place, place_place, castEnds_self,
    Category.comp_id] at e
  simp only [Nat.add_zero, Nat.zero_add] at e
  exact e

theorem actAt_one_eq (k : ℕ) : actAt 1 k 0 (N := 1 + k) (by omega) =
    place 2 0 (xingInv k 1) (N := 2 + (1 + k)) (N' := 2 + (k + 1)) (by omega) (by omega) ≫
      place 0 1 (act k) (N' := k + 1) (by omega) (by omega) ≫ xing k 1 := by
  have h := xingInv_natural_left (act k) 1
  rw [xingInv_add_left 2 k 1] at h
  have e₁ := congrArg (· ≫ xing k 1) h
  simp only [Category.assoc, xingInv_comp_xing, Category.comp_id] at e₁
  rw [actAt, e₁]
  simp only [Nat.add_zero]
  rw [← Category.assoc, place_comp, xing_comp_xingInv, place_id, ← Category.assoc,
    castEnds_comp_place]

theorem absorbed_of_eq_place (hW : ContainsHandles W) {a a' L R l r : ℕ} {t : Tang a a'}
    (ht : Absorbed W t) (hl : L = 2 * l) (hr : R = 2 * r) {q : Tang N N'} (h : L + a + R = N)
    (h' : L + a' + R = N') (e : q = place L R t h h') : Absorbed W q :=
  e ▸ ht.placed hW hl hr h h'

/-- A pair acting on the first strand after whole pairs. -/
theorem IsState.comp_act_one (hW : ContainsHandles W) {R : ℕ} {u : Tang (2 * n) N}
    (hu : IsState W (p + 1) u) (h : 2 * p + (2 + 1) + R = N) (h' : 2 * p + 1 + R = N') :
    IsState W p (u ≫ place (2 * p) R (act 1) h h') := by
  obtain ⟨m, hm, f, hf, b, hb, rfl⟩ := hu
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨w, hw, e⟩ := hb.exists_mem_later
  rw [castEnds_self, Category.comp_id] at e
  obtain ⟨q, hq, v, hv, rfl⟩ := exists_front hW rfl (Nat.succ_pos m) hw
  obtain ⟨c, hc, ec⟩ := exists_isBraid_of_mem_later (m := 1) (M := 2 * m + 1) (by omega) hv
  subst e
  rw [tangOf_mul, ec, Category.assoc,
    ← place_comp (L := 2 * (p + 1)) (R := 0) (M := 2 * (p + 1 + (m + 1))) _ _ _ (by omega),
    place_place,
    Category.assoc]
  have hc' : place (2 * p) R (act 1) (N := 2 * (p + 1 + (m + 1))) (N' := 2 * p + (2 * (m + 1)) + 0)
      (by omega) (by omega) ≫ place (2 * p) 0 (place 1 0 c (N := 2 * (m + 1)) (by omega) rfl)
        (N' := N') rfl (by have := hc.ends_eq; omega) =
      place (2 * (p + 1) + 1) (0 + 0) c (by omega) (by omega) ≫ place (2 * p) R (act 1) h h' := by
    rw [place_place]
    exact place_comm _ _ 0 (by omega) (by omega) (by omega) (by omega) _ _ _ _ _
  rw [← hc', ← Category.assoc (place (2 * (p + 1)) 0 (tangOf q) _ _)]
  refine isState_of_absorbed hW hf ?_ ((IsBraid.placed hc _ _)) _
  refine (hq.placed hW (l := p + 1) (r := 0) rfl rfl _ _).comp hW
    (absorbed_of_eq_place hW (absorbed_action hW) (L := 2 * p) (R := 2 * m) (l := p)
      (r := m) rfl rfl
      (by omega) (by omega) ?_)
  rw [actionTang_eq, place_place]
  exact place_congr (by omega) (by omega) rfl rfl HEq.rfl _ _

/-- A pair acting on any number of strands after whole pairs. -/
theorem IsState.comp_act (hW : ContainsHandles W) : ∀ (k : ℕ) {n p N N' R : ℕ}
    {u : Tang (2 * n) N}, IsState W (p + 1) u → ∀ (h : 2 * p + (2 + k) + R = N)
    (h' : 2 * p + k + R = N'), IsState W p (u ≫ place (2 * p) R (act k) h h')
  | 0, n, p, N, N', R, u, hu, h, h' => by
    obtain ⟨m, hm, f, hf, b, hb, rfl⟩ := hu
    obtain rfl : R = 2 * m := by omega
    rw [act_zero, Category.assoc]
    have hc := place_comm (L := 2 * p) (R := 2 * m) (L' := 2 * p) (R' := 0) (L'' := 2 * (p + 1))
      (R'' := 2 * m) (N := 2 * (p + 1 + m)) (N₁ := 2 * p + 2 * m + 0) (N' := N') (N₂ := N)
      counitTang b 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    rw [← hc]
    exact isState_of_absorbed hW hf ((absorbed_counitTangle hW).placed hW rfl rfl _ _) hb _
  | k + 1, n, p, N, N', R, u, hu, h, h' => by
    suffices ∀ j, j = 1 + k → ∀ (h₁ : 2 * p + (2 + j) + R = N) (h₁' : 2 * p + j + R = N'),
        IsState W p (u ≫ place (2 * p) R (act j) h₁ h₁') from this _ (Nat.add_comm k 1) h h'
    rintro _ rfl h₁ h₁'
    rw [act_add,
      ← place_comp (L := 2 * p) (R := R) (M := 2 * (p + 1 + 1) + (1 + k + R) + 0) _ _ _ (by omega),
      ← place_comp (L := 2 * p) (R := R) (M := N) _ _ _ (by omega),
      place_place, place_place, place_place, actAt_one_eq,
      ← place_comp (L := 2 * p + 2) (R := 0 + R) (M := 2 * (p + 1 + 1) + (k + 1 + R) + 0) _ _ _
        (by omega),
      ← place_comp (L := 2 * p + 2) (R := 0 + R) (M := N) _ _ _ (by omega),
      place_place, place_place, ← Category.assoc u]
    simp only [Category.assoc]
    rw [← Category.assoc u]
    have hu₁ : IsState W (p + 1 + 1) (u ≫ place (2 * p + 0) (1 + k + R) comulTang
        (N' := 2 * (p + 1 + 1) + (1 + k + R) + 0) (by omega) (by omega)) := by
      obtain ⟨m, hm, f, hf, b, hb, rfl⟩ := hu
      have hc := place_comm (L := 2 * p + 0) (R := 2 * m) (L' := 2 * (p + 1 + 1)) (R' := 0)
        (L'' := 2 * (p + 1)) (R'' := 2 * m) (N := 2 * (p + 1 + m))
        (N₁ := 2 * (p + 1 + 1) + 2 * m + 0) (N' := 2 * (p + 1 + 1) + (1 + k + R) + 0) (N₂ := N)
        comulTang b 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      rw [Category.assoc, show place (2 * p + 0) (1 + k + R) comulTang (N := N) _ _ =
        place (2 * p + 0) (2 * m) comulTang (N' := 2 * (p + 1 + 1) + (1 + k + R) + 0) (by omega)
          (by omega) from place_congr rfl (by omega) rfl rfl HEq.rfl _ _, ← hc]
      exact isState_of_absorbed hW hf ((absorbed_comulT hW).placed hW rfl rfl _ _) hb _
    have hu₂ := hu₁.comp_braid ((isBraid_xingInv k 1).placed (L := 0) (R := R) rfl rfl)
      (N' := 2 * (p + 1 + 1) + (k + 1 + R) + 0) (by omega) (by omega)
    rw [place_place] at hu₂
    have hu₃ := IsState.comp_act hW k (p := p + 1) (R := 1 + R) (N' := N) hu₂ (by omega) (by omega)
    have hu₄ := hu₃.comp_braid ((isBraid_xing k 1).placed (L := 0) (R := R) rfl rfl) (N' := N)
      (by omega) (by omega)
    rw [place_place] at hu₄
    have hu₅ := hu₄.comp_act_one hW (R := k + R) (N' := N') (by omega) (by omega)
    simp only [Category.assoc, Nat.add_zero, Nat.zero_add, Nat.mul_add, Nat.mul_one,
      Nat.add_assoc] at hu₅ ⊢
    exact hu₅

theorem IsState.comp_cup (hW : ContainsHandles W) {L R : ℕ} {u : Tang (2 * n) N}
    (hu : IsState W 0 u) (h : L + 0 + R = N) (h' : L + 2 + R = N') :
    IsState W 0 (u ≫ place L R cupTang h h') := by
  rw [place_cup_eq L R h h', ← Category.assoc]
  refine IsState.comp_braid_zero ?_ ((isBraid_xing 2 L).placed _ _)
  obtain ⟨m, hm, f, hf, b, hb, rfl⟩ := hu
  obtain rfl : N = 2 * m := by omega
  rw [Category.assoc]
  have hc : place 0 (2 * m) cupTang (N := 2 * (0 + m)) (N' := 2 * 0 + (2 + 2 * m) + 0)
      (by omega) (by omega) ≫ place (2 * 0) 0 (place 2 0 b (N := 2 + 2 * m) rfl rfl)
        (N' := 2 + 2 * m) rfl (by omega) =
      place (2 * 0) 0 b (by omega) hm ≫ place 0 (L + R) cupTang (by omega) (by omega) := by
    rw [place_place, place_comm (L'' := 2 * 0) (R'' := 2 * m) (N₂ := 2 * m) cupTang b 0
      (by omega) (by omega) (by omega) (by omega) _ _ _ _ (by omega)]
    congr 1
    exact place_congr rfl (by omega) rfl rfl HEq.rfl _ _
  rw [← hc]
  exact isState_of_absorbed hW hf
    ((absorbed_cupOne hW).placed hW (l := 0) rfl rfl _ _) (hb.placed _ _) _

theorem IsState.comp_cap (hW : ContainsHandles W) {L R : ℕ} {u : Tang (2 * n) N}
    (hu : IsState W 0 u) (h : L + 2 + R = N) (h' : L + 0 + R = N') :
    IsState W 0 (u ≫ place L R capTang h h') := by
  rw [place_cap_eq L R h h', ← Category.assoc]
  have hu' := hu.comp_braid_zero ((isBraid_xing L 2).placed (L := 0) (R := R) (N := N)
    (N' := N) (by omega) (by omega))
  generalize u ≫ place 0 R (xing L 2) _ _ = u' at hu'
  obtain ⟨m, hm, f, hf, b, hb, rfl⟩ := hu'
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨w, hw, e⟩ := hb.exists_mem_later
  rw [castEnds_self, Category.comp_id] at e
  obtain ⟨q, hq, v, hv, hwv⟩ := exists_front_two hW rfl (Nat.succ_pos m) hw
  obtain ⟨c, hc, ec⟩ := exists_isBraid_of_mem_later (m := 2) (M := 2 * m) (by omega) hv
  subst e
  have hq' := hq.placed hW (L := 2 * 0) (R := 0) (l := 0) (r := 0) (N := 2 * (0 + (m + 1)))
    (N' := 2 * (m + 1)) rfl rfl (by omega) (by omega)
  have hcomm : ∀ (x : Tang (2 * (m + 1)) (2 * (m + 1))), Absorbed W (x ≫
      place 0 (2 * m) capTang (N' := 2 * 0 + 2 * m + 0) (by omega) (by omega)) →
      IsState W 0 ((tangle f ≫ place (2 * 0) 0 (tangOf q ≫ x ≫ tangOf v) (N := 2 * (0 + (m + 1)))
        (by omega) hm) ≫
        place 0 (L + R) capTang (N := N) (N' := N') (by omega) (by omega)) := by
    intro x hx
    obtain rfl : N = 2 * (m + 1) := by omega
    have hcc : place 0 (2 * m) capTang (N := 2 * (m + 1)) (N' := 2 * 0 + 2 * m + 0)
        (by omega) (by omega) ≫ place (2 * 0) 0 c rfl (by omega) =
        place (2 * 0) 0 (tangOf v) hm hm ≫ place 0 (L + R) capTang (N' := N') (by omega)
          (by omega) := by
      rw [ec, place_place, place_comm (L'' := 2) (R'' := 2 * m) (N₂ := 2 * (m + 1)) capTang c 0
        (by omega) (by omega) (by omega) (by omega) _ _ _ _ (by omega)]
      congr 1
      exact place_congr rfl (by omega) rfl rfl HEq.rfl _ _
    rw [← place_comp (M := 2 * (m + 1)) _ _ _ (by omega),
      ← place_comp (M := 2 * (m + 1)) _ _ _ (by omega)]
    simp only [Category.assoc]
    rw [← hcc, show place (2 * 0) 0 x hm hm = x by simp [place_zero]]
    have := isState_of_absorbed hW hf (hq'.comp hW hx) hc (N := N') (p := 0) (by omega)
    simpa only [Category.assoc] using this
  rcases hwv with e | ⟨h4, e⟩
  · have := hcomm (𝟙 _) (by
      rw [Category.id_comp]
      exact (absorbed_capOne hW).placed hW (l := 0) (r := m) rfl rfl _ _)
    rw [e, tangOf_mul]
    simpa only [Category.id_comp] using this
  · obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [e, tangOf_mul, tangOf_mul, Category.assoc (tangOf q)]
    refine hcomm _ ?_
    rw [tangOf_gen (R := 1 + 2 * m) (by omega)]
    have hs : Absorbed W (place 0 2 (sigma false) (N := 4) (N' := 4) rfl rfl ≫ mulTang) :=
      ((absorbed_crossing hW).2.placed hW (l := 0) (r := 1) rfl rfl _ _).comp hW
        (absorbed_mulTangle hW)
    rw [mulTang_eq, ← sigma_comp_cap] at hs
    refine absorbed_of_eq_place hW hs (L := 0) (R := 2 * m) (l := 0) (r := m) rfl rfl
      (by omega) (by omega) ?_
    rw [← place_comp (M := 2 * (m + 1 + 1)) _ _ _ (by omega), place_place, place_place]
    congr 1
    exact place_congr rfl (by omega) rfl rfl HEq.rfl _ _

/-- The dotted unknot around `k` strands. -/
abbrev ringTang (k : ℕ) : Tang k k :=
  ringAt ⟨k⟩

theorem ringTang_eq (k : ℕ) :
    ringTang k = place 0 k cointegralTang (N := k) (N' := 2 + k) (by omega) (by omega) ≫ act k := by
  refine (eq_of_heq (HEq.trans (comp_heq_comp (congrArg KirbyTangleCat.mk (Nat.zero_add k).symm)
    rfl rfl (place_left_heq _ _ _) HEq.rfl) ?_)).symm
  simp only [cointegralTang, act]
  rw [cointegralTangle_action, KirbyTangleCat.leftUnitor_eq, eqToIso.hom, eqToHom_comp_heq_iff]

theorem place_ring_eq (L k : ℕ) :
    place L 0 (ringTang k) (N := L + k) (N' := L + k) rfl rfl =
      xing L k ≫ place 0 L (ringTang k) (by omega) (by omega) ≫ xingInv L k := by
  rw [← reassoc_of% (xing_natural_right (ringTang k) L), xing_comp_xingInv, Category.comp_id]

theorem IsState.comp_ring (hW : ContainsHandles W) {L R k : ℕ} {u : Tang (2 * n) N}
    (hu : IsState W 0 u) (h : L + k + R = N) (h' : L + k + R = N') :
    IsState W 0 (u ≫ place L R (ringTang k) h h') := by
  obtain rfl : N = N' := h.symm.trans h'
  have e : place L R (ringTang k) h h' = place 0 R (xing L k) (N' := N) (by omega) (by omega) ≫
      place 0 (L + R) (ringTang k) (N' := N) (by omega) (by omega) ≫
        place 0 R (xingInv L k) (by omega) (by omega) := by
    have e₁ := congrArg (fun t => place 0 R t (N := N) (N' := N) (by omega) (by omega))
      (place_ring_eq L k)
    rw [← place_comp (M := N) _ _ _ (by omega), ← place_comp (M := N) _ _ _ (by omega),
      place_place, place_place] at e₁
    simp only [Nat.add_zero, Nat.zero_add] at e₁
    exact e₁
  rw [e, ← Category.assoc, ← Category.assoc]
  refine IsState.comp_braid_zero ?_ ((isBraid_xingInv L k).placed _ _)
  have hu' := hu.comp_braid_zero ((isBraid_xing L k).placed (L := 0) (R := R) (N := N)
    (N' := N) (by omega) (by omega))
  generalize u ≫ place 0 R (xing L k) _ _ = u' at hu'
  obtain ⟨m, hm, f, hf, b, hb, rfl⟩ := hu'
  rw [ringTang_eq, ← place_comp (M := 2 + N) _ _ _ (by omega), place_place, ← Category.assoc]
  refine IsState.comp_act hW k (p := 0) ?_ _ _
  obtain rfl : N = 2 * m := by omega
  rw [Category.assoc]
  have hc : place 0 (2 * m) cointegralTang (N := 2 * (0 + m)) (N' := 2 * (0 + 1) + 2 * m + 0)
      (by omega) (by omega) ≫ place (2 * (0 + 1)) 0 b (N' := 2 + 2 * m) rfl (by omega) =
      place (2 * 0) 0 b (by omega) hm ≫
        place (0 + 0) (k + (L + R)) cointegralTang (by omega) (by omega) := by
    rw [place_comm (L'' := 2 * 0) (R'' := 2 * m) (N₂ := 2 * m) cointegralTang b 0
      (by omega) (by omega) (by omega) (by omega) _ _ _ _ (by omega)]
    congr 1
    exact place_congr rfl (by omega) rfl rfl HEq.rfl _ _
  rw [← hc]
  exact isState_of_absorbed hW hf
    ((absorbed_cointegralTangle hW).placed hW (l := 0) rfl rfl _ _) hb _

theorem IsState.comp_diagram (hW : ContainsHandles W) {a a' : ℕ} (D : KirbyDiagram a a') :
    ∀ {n N N' L R : ℕ} {u : Tang (2 * n) N}, IsState W 0 u → ∀ (h : L + a + R = N)
      (h' : L + a' + R = N'), IsState W 0 (u ≫ place L R (homMk D) h h') := by
  induction D with
  | id a =>
    intro n N N' L R u hu h h'
    rw [homMk_id, place_id]
    exact hu.comp_braid_zero (.refl _)
  | comp f g ihf ihg =>
    intro n N N' L R u hu h h'
    rename_i a b c
    rw [homMk_comp, ← place_comp (M := L + b + R) _ _ _ (by omega), ← Category.assoc]
    exact ihg (ihf hu _ _) _ _
  | tensor f g ihf ihg =>
    intro n N N' L R u hu h h'
    rename_i a b c d
    have e : homMk (f.tensor g) = place 0 c (homMk f) (N := a + c) (N' := b + c) (by omega)
        (by omega) ≫ place b 0 (homMk g) (N' := b + d) rfl rfl := by
      rw [eq_of_heq (place_left_heq (homMk f) _ _), eq_of_heq (place_right_heq (homMk g) _ _)]
      exact (tensorHom_homMk f g).symm.trans (tensorHom_def _ _)
    rw [e, ← place_comp (M := L + (b + c) + R) _ _ _ (by omega), place_place, place_place,
      ← Category.assoc]
    exact ihg (ihf hu _ _) _ _
  | crossing a b =>
    intro n N N' L R u hu h h'
    exact hu.comp_braid_zero ((isBraid_xing a b).placed (p := xing a b) h h')
  | crossingInv a b =>
    intro n N N' L R u hu h h'
    exact hu.comp_braid_zero ((isBraid_xingInv a b).placed (p := xingInv a b) h h')
  | cup =>
    intro n N N' L R u hu h h'
    exact hu.comp_cup hW h h'
  | cap =>
    intro n N N' L R u hu h h'
    exact hu.comp_cap hW h h'
  | ring k =>
    intro n N N' L R u hu h h'
    exact hu.comp_ring hW h h'

/-- Every morphism to the empty handlebody has the property. -/
theorem of_target_zero (hW : ContainsHandles W) {n : ℕ}
    (p : (HandlebodyCat.mk n) ⟶ ⟨0⟩) : W p := by
  obtain ⟨D, hD⟩ := homMk_surjective (tangle p)
  have hs := (isState_idClass hW n).comp_diagram hW D (L := 0) (R := 0) (N' := 2 * 0)
    (Nat.zero_add _) rfl
  rw [hD, place_zero, castEnds_self, castEnds_self, Category.id_comp, Category.comp_id,
    show idClass n ≫ tangle p = tangle p from idClass_comp_tangle p] at hs
  obtain ⟨m, hm, f, hf, b, hb, e⟩ := hs
  obtain rfl : m = 0 := by omega
  rw [hb.eq_castEnds rfl (by omega), castEnds_self, place_id, castEnds_self,
    Category.comp_id] at e
  exact (hom_ext e : p = f) ▸ hf

end HandleCalculus.Strands
