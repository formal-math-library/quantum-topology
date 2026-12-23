/-
Lemmas only: a ring of signed faces round the eight octants leaves a sink on one of its sides.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Acute
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sinks of signed faces round a vertex

At a vertex every face between two octants has a crossing sign `δ o p`, from the octant `o` across
the plane `p`, which is `0` where no square is.  If weights `σ` on some faces have the signs `δ` and
no total round any of the six edges at the vertex, they are the differences of a height of the
octants.  Of the octants of greatest and of least height one set has at most four, so it holds no
loop but the one round a single edge.  Hence some union `Z` of octants is left or entered across
every face that it meets, all in one direction, and has no face inside
(`FloerLinks.Lattice.exists_octant_sink`).
-/

namespace FloerLinks.Lattice

open Grid.Cubical

/-- Weights of the faces round a vertex with no total round any edge are differences of a
height. -/
theorem exists_octant_height {σ : Octant → Plane → ℤ} (hσ : ∀ o p, σ (o.flip p) p = -σ o p)
    (hloop : ∀ (o : Octant) (f g : Plane), f ≠ g →
      σ o f + σ (o.flip f) g + σ ((o.flip f).flip g) f + σ (o.flip g) g = 0) :
    ∃ φ : Octant → ℤ, ∀ o p, φ (o.flip p) = φ o + σ o p := by
  refine ⟨fun o => (if o.1 then σ (false, false, false) .yz else 0) +
    (if o.2.1 then σ (o.1, false, false) .xz else 0) +
      (if o.2.2 then σ (o.1, o.2.1, false) .xy else 0), ?_⟩
  have k₁ := hloop (false, false, false) .yz .xz (by decide)
  have k₂ := hloop (false, false, false) .yz .xy (by decide)
  have k₃ := hloop (false, false, false) .xz .xy (by decide)
  have k₄ := hloop (false, false, true) .yz .xz (by decide)
  have k₅ := hloop (false, true, false) .yz .xy (by decide)
  have k₆ := hloop (true, false, false) .xz .xy (by decide)
  have := hσ (false, false, false) .yz
  have := hσ (false, false, false) .xz
  have := hσ (false, false, false) .xy
  have := hσ (true, false, false) .xz
  have := hσ (true, false, false) .xy
  have := hσ (false, true, false) .yz
  have := hσ (false, true, false) .xy
  have := hσ (false, false, true) .yz
  have := hσ (false, false, true) .xz
  have := hσ (true, true, false) .xy
  have := hσ (true, false, true) .xz
  have := hσ (false, true, true) .yz
  simp only [Octant.flip, Bool.not_false] at *
  rintro ⟨a, b, c⟩ p
  cases a <;> cases b <;> cases c <;> cases p <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true] <;>
    linarith

set_option synthInstance.maxSize 512 in
/-- A set of at most four octants that is not those on one side of a plane has a member with at
most one neighbour in it. -/
theorem exists_leaf_octant : ∀ Y : Finset Octant, Y.Nonempty → Y.card ≤ 4 →
    (∀ s, Y ≠ Finset.univ.filter fun o => o.side .xy = s) →
    (∀ s, Y ≠ Finset.univ.filter fun o => o.side .xz = s) →
    (∀ s, Y ≠ Finset.univ.filter fun o => o.side .yz = s) →
    ∃ o ∈ Y, (o.flip .xy ∉ Y ∧ o.flip .xz ∉ Y) ∨ (o.flip .xy ∉ Y ∧ o.flip .yz ∉ Y) ∨
      (o.flip .xz ∉ Y ∧ o.flip .yz ∉ Y) := by
  decide +kernel

/-- Signs on the faces inside a small set of octants that holds no loop are differences. -/
theorem exists_height_of_small {δ : Octant → Plane → ℤ} (hδ : ∀ o p, δ (o.flip p) p = -δ o p)
    {X : Finset Octant} (hX : X.card ≤ 4)
    (hnot : ∀ p s, X ≠ Finset.univ.filter fun o => o.side p = s) :
    ∀ Y ⊆ X, ∃ h : Octant → ℤ, ∀ o ∈ Y, ∀ p, o.flip p ∈ Y → h (o.flip p) = h o + δ o p := by
  intro Y
  induction Y using Finset.strongInduction with
  | H Y ih =>
    intro hYX
    rcases Y.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, by simp⟩
    have hle := (Finset.card_le_card hYX).trans hX
    have hside : ∀ p s, Y ≠ Finset.univ.filter fun o : Octant => o.side p = s := fun p s e => by
      have h4 : (Finset.univ.filter fun o : Octant => o.side p = s).card = 4 := by
        cases p <;> cases s <;> rfl
      exact hnot p s ((Finset.eq_of_subset_of_card_le hYX (by rw [e, h4]; exact hX)).symm.trans e)
    obtain ⟨o, ho, hleaf⟩ := exists_leaf_octant Y hne hle (hside _) (hside _) (hside _)
    have hone : ∀ p q, o.flip p ∈ Y → o.flip q ∈ Y → p = q := fun p q hp hq => by
      rcases hleaf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases p <;> cases q <;>
        first
          | rfl
          | exact absurd hp h₁
          | exact absurd hp h₂
          | exact absurd hq h₁
          | exact absurd hq h₂
    obtain ⟨h, hh⟩ := ih (Y.erase o) (Finset.erase_ssubset ho)
      ((Finset.erase_subset _ _).trans hYX)
    have hflip : ∀ p, o.flip p ≠ o := fun p e => by
      have := congrArg (fun b : Octant => b.side p) e
      simp at this
    obtain ⟨v, hv⟩ : ∃ v : ℤ, ∀ p, o.flip p ∈ Y → h (o.flip p) = v + δ o p := by
      by_cases hex : ∃ p, o.flip p ∈ Y
      · obtain ⟨q, hq⟩ := hex
        exact ⟨h (o.flip q) - δ o q, fun p hp => by rw [hone p q hp hq]; ring⟩
      · exact ⟨0, fun p hp => absurd ⟨p, hp⟩ hex⟩
    refine ⟨Function.update h o v, fun x hx p hxp => ?_⟩
    rcases eq_or_ne x o with rfl | hxo
    · rw [Function.update_self, Function.update_of_ne (hflip p)]
      exact hv p hxp
    rcases eq_or_ne (x.flip p) o with e | hne'
    · rw [e, Function.update_self, Function.update_of_ne hxo]
      have hx' : x = o.flip p := by rw [← e, Octant.flip_flip]
      have := hv p (hx' ▸ hx)
      rw [← hx'] at this
      have hd := hδ o p
      rw [← hx'] at hd
      linarith
    · rw [Function.update_of_ne hne', Function.update_of_ne hxo]
      exact hh x (Finset.mem_erase.2 ⟨hxo, hx⟩) p (Finset.mem_erase.2 ⟨hne', hxp⟩)

/-- On a loop of four signs with both values some stretch is entered at both its ends. -/
theorem exists_loop_sink : ∀ d : Fin 4 → Fin 3, (∃ i, d i = 1) → (∃ i, d i = 2) →
    ∃ m : Fin 4 → Bool, (∃ i, m i = true) ∧ ∀ i, (m i = true → m (i + 1) = true → d i = 0) ∧
      (m i = true → m (i + 1) = false → d i = 2) ∧
      (m i = false → m (i + 1) = true → d i = 1) := by
  decide +kernel

variable {δ σ : Octant → Plane → ℤ}

/-- **A sink round one edge.**  If the octants on one side of a plane carry no weight inside, are
left across it and hold both signs round the edge, some of them form a sink. -/
theorem exists_sink_of_side (hδ : ∀ o p, δ (o.flip p) p = -δ o p)
    (hδu : ∀ o p, δ o p = 0 ∨ δ o p = 1 ∨ δ o p = -1) {r : Plane} {s : Bool}
    (hin : ∀ b : Octant, b.side r = s → ∀ q, (b.flip q).side r = s → σ b q = 0)
    (hout : ∀ b : Octant, b.side r = s → ∀ q, (b.flip q).side r ≠ s → σ b q ≠ 0 ∧ δ b q < 0)
    (hnode : ∀ (o : Octant) (r f g : Plane), f ≠ r → g ≠ r → f ≠ g → δ o f ≠ 0 →
      (∀ b : Octant, b.side r = o.side r → σ b r ≠ 0 ∧ ∀ q, q ≠ r → σ b q = 0) →
      (δ o f = 1 ∨ δ (o.flip f) g = 1 ∨ δ ((o.flip f).flip g) f = 1 ∨ δ (o.flip g) g = 1) ∧
      (δ o f = -1 ∨ δ (o.flip f) g = -1 ∨ δ ((o.flip f).flip g) f = -1 ∨ δ (o.flip g) g = -1))
    {o : Octant} (ho : o.side r = s) {f : Plane} (hfr : f ≠ r) (hf : δ o f ≠ 0) :
    ∃ Z : Finset Octant, Z.Nonempty ∧
      ∀ o ∈ Z, ∀ p, (o.flip p ∈ Z → δ o p = 0) ∧ (o.flip p ∉ Z → δ o p < 0) := by
  obtain ⟨g, hgr, hfg⟩ : ∃ g, g ≠ r ∧ f ≠ g := by
    cases r <;> cases f <;> first
      | exact absurd rfl hfr
      | exact ⟨.xy, by decide, by decide⟩
      | exact ⟨.xz, by decide, by decide⟩
      | exact ⟨.yz, by decide, by decide⟩
  have hr : ∀ {q}, q ≠ r → ∀ b : Octant, (b.flip q).side r = b.side r := fun hq b =>
    b.side_flip_of_ne hq.symm
  have hplane : ∀ q, q = r ∨ q = f ∨ q = g := by
    intro q
    revert hfr hgr hfg
    cases r <;> cases f <;> cases g <;> cases q <;> decide
  have hstay : ∀ b : Octant, b.side r = s → ∀ q, q ≠ r → σ b q = 0 := fun b hb q hq =>
    hin b hb q ((hr hq b).trans hb)
  have hleave : ∀ b : Octant, b.side r = s → σ b r ≠ 0 ∧ δ b r < 0 := fun b hb =>
    hout b hb r (by simp [hb])
  obtain ⟨hpos, hneg⟩ :=
    hnode o r f g hfr hgr hfg hf fun b hb =>
      ⟨(hleave b (hb.trans ho)).1, hstay b (hb.trans ho)⟩
  -- the four octants in their cyclic order and the signs between them
  let a : Fin 4 → Octant := ![o, o.flip f, (o.flip f).flip g, o.flip g]
  let pl : Fin 4 → Plane := ![f, g, f, g]
  have ha : ∀ i, (a i).side r = s := fun i => by
    fin_cases i <;> simp [a, hr hfr, hr hgr, ho]
  have hswap : (o.flip g).flip f = (o.flip f).flip g := by
    obtain ⟨x, y, z⟩ := o
    revert hfg
    cases f <;> cases g <;> intro hfg <;> first | exact absurd rfl hfg | rfl
  have hcomm : ((o.flip f).flip g).flip f = o.flip g := by rw [← hswap, Octant.flip_flip]
  have hnext : ∀ i, (a i).flip (pl i) = a (i + 1) := fun i => match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => hcomm
    | 3 => o.flip_flip g
  let d : Fin 4 → Fin 3 := fun i =>
    if δ (a i) (pl i) = 1 then 1 else if δ (a i) (pl i) = -1 then 2 else 0
  have hd : ∀ i, (d i = 1 ↔ δ (a i) (pl i) = 1) ∧ (d i = 2 ↔ δ (a i) (pl i) = -1) ∧
      (d i = 0 ↔ δ (a i) (pl i) = 0) := fun i => by
    simp only [d]
    rcases hδu (a i) (pl i) with e | e | e <;> simp [e]
  have hp₁ : ∃ i, d i = 1 := by
    rcases hpos with e | e | e | e
    exacts [⟨0, (hd 0).1.2 e⟩, ⟨1, (hd 1).1.2 e⟩, ⟨2, (hd 2).1.2 e⟩, ⟨3, (hd 3).1.2 e⟩]
  have hp₂ : ∃ i, d i = 2 := by
    rcases hneg with e | e | e | e
    exacts [⟨0, (hd 0).2.1.2 e⟩, ⟨1, (hd 1).2.1.2 e⟩, ⟨2, (hd 2).2.1.2 e⟩, ⟨3, (hd 3).2.1.2 e⟩]
  obtain ⟨m, ⟨i₀, hi₀⟩, hm⟩ := exists_loop_sink d hp₁ hp₂
  have hinj : Function.Injective a := fun i j e => by
    have hf' := congrArg (fun b : Octant => b.side f) e
    have hg' := congrArg (fun b : Octant => b.side g) e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | simp [a, Octant.side_flip_of_ne _ hfg, Octant.side_flip_of_ne _ hfg.symm] at hf' hg'
  have hadj : ∀ i p, (a i).flip p = a (i + 1) ∧ p = pl i ∨
      (a i).flip p = a (i - 1) ∧ p = pl (i - 1) ∨ p = r := fun i p => by
    rcases hplane p with e | e | e <;> rw [e]
    · exact .inr (.inr rfl)
    · exact match i with
        | 0 => .inl ⟨rfl, rfl⟩
        | 1 => .inr (.inl ⟨o.flip_flip f, rfl⟩)
        | 2 => .inl ⟨hcomm, rfl⟩
        | 3 => .inr (.inl ⟨hswap, rfl⟩)
    · exact match i with
        | 0 => .inr (.inl ⟨rfl, rfl⟩)
        | 1 => .inl ⟨rfl, rfl⟩
        | 2 => .inr (.inl ⟨Octant.flip_flip _ g, rfl⟩)
        | 3 => .inl ⟨o.flip_flip g, rfl⟩
  refine ⟨(Finset.univ.filter fun i => m i = true).image a,
    ⟨a i₀, Finset.mem_image_of_mem a (by simpa using hi₀)⟩, ?_⟩
  intro b hb p
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hZ : ∀ j, a j ∈ (Finset.univ.filter fun i => m i = true).image a ↔ m j = true := fun j => by
    simp [hinj.eq_iff]
  have hpred : ∀ i : Fin 4, i - 1 + 1 = i := by decide
  rcases hadj i p with ⟨e, rfl⟩ | ⟨e, rfl⟩ | rfl
  · rw [e, hZ]
    refine ⟨fun h => (hd i).2.2.1 ((hm i).1 hi h), fun h => ?_⟩
    rw [(hd i).2.1.1 ((hm i).2.1 hi (by simpa using h))]
    norm_num
  · have hback : δ (a i) (pl (i - 1)) = -δ (a (i - 1)) (pl (i - 1)) := by
      have := hnext (i - 1)
      rw [hpred] at this
      rw [← hδ, this]
    rw [e, hZ, hback]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [(hd _).2.2.1 ((hm (i - 1)).1 h (by rwa [hpred])), neg_zero]
    · rw [(hd _).1.1 ((hm (i - 1)).2.2 (by simpa using h) (by rwa [hpred]))]
      norm_num
  · refine ⟨fun h => ?_, fun _ => (hleave _ (ha i)).2⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    have := ha j
    rw [hj] at this
    simp [ha i] at this

/-- **A sink of one side.**  The octants of greatest height, if at most four, hold one. -/
theorem exists_sink_of_top (hδ : ∀ o p, δ (o.flip p) p = -δ o p)
    (hδu : ∀ o p, δ o p = 0 ∨ δ o p = 1 ∨ δ o p = -1)
    (hsign : ∀ o p, σ o p ≠ 0 → 0 < σ o p * δ o p)
    (hnode : ∀ (o : Octant) (r f g : Plane), f ≠ r → g ≠ r → f ≠ g → δ o f ≠ 0 →
      (∀ b : Octant, b.side r = o.side r → σ b r ≠ 0 ∧ ∀ q, q ≠ r → σ b q = 0) →
      (δ o f = 1 ∨ δ (o.flip f) g = 1 ∨ δ ((o.flip f).flip g) f = 1 ∨ δ (o.flip g) g = 1) ∧
      (δ o f = -1 ∨ δ (o.flip f) g = -1 ∨ δ ((o.flip f).flip g) f = -1 ∨ δ (o.flip g) g = -1))
    {φ : Octant → ℤ} (hφ : ∀ o p, φ (o.flip p) = φ o + σ o p) {M : ℤ} (hM : ∀ o, φ o ≤ M)
    {X : Finset Octant} (hXmem : ∀ o, o ∈ X ↔ φ o = M) (hne : X.Nonempty) (hcard : X.card ≤ 4) :
    ∃ Z : Finset Octant, Z.Nonempty ∧
      ∀ o ∈ Z, ∀ p, (o.flip p ∈ Z → δ o p = 0) ∧ (o.flip p ∉ Z → δ o p < 0) := by
  -- the faces at the border of `X` all point inwards, those inside carry no weight
  have hin : ∀ o ∈ X, ∀ p, o.flip p ∈ X → σ o p = 0 := fun o ho p hp => by
    have := hφ o p
    rw [(hXmem o).1 ho, (hXmem _).1 hp] at this
    linarith
  have hout : ∀ o ∈ X, ∀ p, o.flip p ∉ X → σ o p ≠ 0 ∧ δ o p < 0 := fun o ho p hp => by
    have h₁ := hφ o p
    have h₂ := hM (o.flip p)
    have h₃ : φ (o.flip p) ≠ M := fun e => hp ((hXmem _).2 e)
    rw [(hXmem o).1 ho] at h₁
    have hneg : σ o p < 0 := by omega
    refine ⟨hneg.ne, ?_⟩
    rcases hδu o p with e | e | e <;> have := hsign o p hneg.ne <;> rw [e] at this ⊢ <;> omega
  by_cases hside : ∀ p s, X ≠ Finset.univ.filter fun o => o.side p = s
  · -- no loop: the greatest of a height inside
    obtain ⟨h, hh⟩ := exists_height_of_small hδ hcard hside X subset_rfl
    obtain ⟨o₀, ho₀, hmax⟩ := X.exists_max_image h hne
    refine ⟨X.filter fun o => h o = h o₀, ⟨o₀, Finset.mem_filter.2 ⟨ho₀, rfl⟩⟩, fun o ho p => ?_⟩
    obtain ⟨hoX, ho⟩ := Finset.mem_filter.1 ho
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨hpX, hp⟩ := Finset.mem_filter.1 hp
      have := hh o hoX p hpX
      omega
    by_cases hpX : o.flip p ∈ X
    · have := hh o hoX p hpX
      have := hmax _ hpX
      have : h (o.flip p) ≠ h o₀ := fun e => hp (Finset.mem_filter.2 ⟨hpX, e⟩)
      omega
    · exact (hout o hoX p hpX).2
  -- the loop round one edge
  push Not at hside
  obtain ⟨r, s, rfl⟩ := hside
  have hmem : ∀ o : Octant, o ∈ Finset.univ.filter (fun o : Octant => o.side r = s) ↔
      o.side r = s := fun o => by simp
  simp only [hmem] at hin hout
  by_cases hex : ∀ o : Octant, o.side r = s → ∀ p, p ≠ r → δ o p = 0
  · refine ⟨_, hne, fun o ho p => ⟨fun hp => hex o ((hmem o).1 ho) p fun e => ?_,
      fun hp => (hout o ((hmem o).1 ho) p fun e => hp ((hmem _).2 e)).2⟩⟩
    subst e
    simp [(hmem o).1 ho] at hp
  push Not at hex
  obtain ⟨o, ho, f, hfr, hf⟩ := hex
  exact exists_sink_of_side hδ hδu hin hout hnode ho hfr hf

/-- **A sink on one side of a ring.**  Weights with the signs of the faces and no total round any
edge leave a union of octants with no face inside and every face at its border crossed one
way. -/
theorem exists_octant_sink (hδ : ∀ o p, δ (o.flip p) p = -δ o p)
    (hδu : ∀ o p, δ o p = 0 ∨ δ o p = 1 ∨ δ o p = -1)
    (hσ : ∀ o p, σ (o.flip p) p = -σ o p) (hsign : ∀ o p, σ o p ≠ 0 → 0 < σ o p * δ o p)
    (hloop : ∀ (o : Octant) (f g : Plane), f ≠ g →
      σ o f + σ (o.flip f) g + σ ((o.flip f).flip g) f + σ (o.flip g) g = 0)
    (hnode : ∀ (o : Octant) (r f g : Plane), f ≠ r → g ≠ r → f ≠ g → δ o f ≠ 0 →
      (∀ b : Octant, b.side r = o.side r → σ b r ≠ 0 ∧ ∀ q, q ≠ r → σ b q = 0) →
      (δ o f = 1 ∨ δ (o.flip f) g = 1 ∨ δ ((o.flip f).flip g) f = 1 ∨ δ (o.flip g) g = 1) ∧
      (δ o f = -1 ∨ δ (o.flip f) g = -1 ∨ δ ((o.flip f).flip g) f = -1 ∨ δ (o.flip g) g = -1))
    (hne : ∃ o p, σ o p ≠ 0) :
    ∃ (Z : Finset Octant) (η : ℤ), Z.Nonempty ∧ (η = 1 ∨ η = -1) ∧
      ∀ o ∈ Z, ∀ p, (o.flip p ∈ Z → δ o p = 0) ∧ (o.flip p ∉ Z → δ o p = η) := by
  obtain ⟨φ, hφ⟩ := exists_octant_height hσ hloop
  obtain ⟨top, -, htop⟩ := Finset.univ.exists_max_image φ Finset.univ_nonempty
  obtain ⟨low, -, hlow⟩ := Finset.univ.exists_min_image φ Finset.univ_nonempty
  obtain ⟨o₁, p₁, h₁⟩ := hne
  have hlt : φ low < φ top := by
    have := htop o₁ (Finset.mem_univ _)
    have := htop (o₁.flip p₁) (Finset.mem_univ _)
    have := hlow o₁ (Finset.mem_univ _)
    have := hlow (o₁.flip p₁) (Finset.mem_univ _)
    have := hφ o₁ p₁
    omega
  set A := Finset.univ.filter fun o => φ o = φ top with hA
  set B := Finset.univ.filter fun o => φ o = φ low with hB
  have hsmall : A.card ≤ 4 ∨ B.card ≤ 4 := by
    have hdisj : Disjoint A B := Finset.disjoint_left.2 fun o ha hb => by
      simp only [hA, hB, Finset.mem_filter] at ha hb
      omega
    have h8 : (Finset.univ : Finset Octant).card = 8 := rfl
    have := Finset.card_le_card (Finset.subset_univ (A ∪ B))
    rw [Finset.card_union_of_disjoint hdisj, h8] at this
    omega
  rcases hsmall with hs | hs
  · obtain ⟨Z, hZ, h⟩ := exists_sink_of_top hδ hδu hsign hnode hφ
      (fun o => htop o (Finset.mem_univ o)) (X := A) (by simp [hA]) ⟨top, by simp [hA]⟩ hs
    refine ⟨Z, -1, hZ, .inr rfl, fun o ho p => ⟨(h o ho p).1, fun hp => ?_⟩⟩
    have := (h o ho p).2 hp
    rcases hδu o p with e | e | e <;> omega
  · obtain ⟨Z, hZ, h⟩ := exists_sink_of_top (δ := fun o p => -δ o p) (σ := fun o p => -σ o p)
      (fun o p => by simp only [hδ]) (fun o p => by rcases hδu o p with e | e | e <;> simp [e])
      (fun o p h => by simpa using hsign o p (by simpa using h))
      (fun o r f g a b c d e => by
        obtain ⟨hp, hm⟩ := hnode o r f g a b c (by simpa using d) fun x hx => by simpa using e x hx
        simp only [neg_eq_iff_eq_neg, neg_neg]
        exact ⟨hm, hp⟩)
      (φ := fun o => -φ o) (fun o p => by simp only [hφ]; ring) (M := -φ low)
      (fun o => neg_le_neg (hlow o (Finset.mem_univ o))) (X := B) (by simp [hB])
      ⟨low, by simp [hB]⟩ hs
    refine ⟨Z, 1, hZ, .inl rfl, fun o ho p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
    · simpa using (h o ho p).1 hp
    · have := (h o ho p).2 hp
      rcases hδu o p with e | e | e <;> omega

end FloerLinks.Lattice
