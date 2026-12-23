import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.Induced
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.Model

/-!
# The words of the presentation on the standard surface

A word in the twists of the configuration is paired with the automorphism it induces on the loops,
which is the same word in the chain action. Through this the words that name twists carry the
circle round the first two holes to the circles they name.

## Main definitions

* `FurtherProofs.DInvariant.Surface.Wajnryb.holesMover`: the element that carries `c 0` to the
  curve round the first holes.
* `FurtherProofs.DInvariant.Canon.StandardSurface.TwistPairs`: the twists with the automorphisms
  they induce.

## Main results

* `FurtherProofs.DInvariant.Canon.StandardSurface.exists_twistPairs`
* `FurtherProofs.DInvariant.Canon.StandardSurface.TwistPairs.holes`: the curves round the first
  holes. -/

noncomputable section

open Set Function

open scoped Manifold ContDiff

open Canon.CharacterVariety.HandlebodyDensity

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface.Wajnryb

variable {G : Type*} [Group G]

/-- The element that carries `c 0` to the curve round the first `j` holes. -/
def holesMover (x : ℕ → G) : ℕ → G
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | j + 3 =>
    let y : ℕ → G := fun a =>
      if a = 0 then holesWord x (j + 2) else if a = 1 then holesWord x (j + 1) else x (2 * j + a)
    widenMover y * holesMover x (j + 2)

/-- The twist about the curve round the first holes is a conjugate of `x 0` by the mover. -/
theorem holesWord_eq_conj (x : ℕ → G) : ∀ j, 2 ≤ j →
    holesWord x j = holesMover x j * x 0 * (holesMover x j)⁻¹
  | 0, h => absurd h (by norm_num)
  | 1, h => absurd h (by norm_num)
  | 2, _ => by simp [holesWord, holesMover]
  | j + 3, _ => by
    have ih := holesWord_eq_conj x (j + 2) (by omega)
    rw [holesWord, holesMover]
    conv_lhs => arg 1; arg 2; rw [ih]
    simp only [mul_inv_rev, mul_assoc]

/-- The mover of the curves round the first holes commutes with homomorphisms. -/
theorem map_holesMover {H : Type*} [Group H] {x : ℕ → G} (f : G →* H) :
    ∀ j, f (holesMover x j) = holesMover (f ∘ x) j
  | 0 => by simp [holesMover]
  | 1 => by simp [holesMover]
  | 2 => by simp [holesMover]
  | j + 3 => by
    have h1 := map_holesMover (x := x) f (j + 2)
    have h2 := map_holesWord (x := x) f (j + 2)
    have h3 := map_holesWord (x := x) f (j + 1)
    simp [holesMover, widenMover, h1, h2, h3]

/-- The element that carries `c 0` to a curve of the lantern commutes with homomorphisms. -/
theorem map_widenMover {H : Type*} [Group H] {x : ℕ → G} (f : G →* H) :
    f (widenMover x) = widenMover (f ∘ x) := by
  simp [widenMover]

end FurtherProofs.DInvariant.Surface.Wajnryb

namespace FurtherProofs.DInvariant.Canon.StandardSurface

open _root_.Canon _root_.Canon.StandardSurface

open FurtherProofs.DInvariant

open HandlebodyProfile RegularFunction

open _root_.Surface (Wajnryb.IsChainAction Wajnryb.IsBlockAction)

variable {g i j i' j' : ℕ}

variable (g) in
/-- The pairs of a homeomorphism and an automorphism it induces on the loops. -/
@[reducible] def pairGroup : Subgroup (_root_.Surface.homeoGroup (leftOrientation g)
    (∅ : Set (Surface g)) × MulAut (LoopGroup g)) :=
  (closedOriented g).inducedPairs (MonoidHom.id (LoopGroup g)) bijective_id

variable (g) in
/-- The class of a pair. -/
def pairClass : pairGroup g →* _root_.Surface.HomeoMod (leftOrientation g) (∅ : Set (Surface g)) :=
  (QuotientGroup.mk' _).comp ((MonoidHom.fst _ _).comp (pairGroup g).subtype)

variable (g) in
/-- The automorphism of a pair. -/
def pairAut : pairGroup g →* MulAut (LoopGroup g) :=
  (MonoidHom.snd _ _).comp (pairGroup g).subtype

/-- The product of the loops round consecutive holes. -/
def roundLoop (g i j : ℕ) : LoopGroup g :=
  (prefixProd (loops g).x i)⁻¹ * prefixProd (loops g).x j

/-- The loop round consecutive holes is not trivial. -/
theorem roundLoop_ne_one (h : i < j) (hj : j ≤ g) : roundLoop g i j ≠ 1 := by
  obtain ⟨f, hf⟩ := exists_commHom (g := g) (fun _ => Multiplicative.ofAdd (1 : ℤ)) fun _ => 1
  have hP : ∀ l ≤ g, f (prefixProd (loops g).x l) = Multiplicative.ofAdd (l : ℤ) := fun l hl => by
    induction l with
    | zero => rw [prefixProd_zero, map_one]; rfl
    | succ l ih =>
      rw [prefixProd_succ, map_mul, ih (by omega), (hf l hl).1, ← ofAdd_add]
      push_cast
      rfl
  intro he
  have h1 := congrArg (Multiplicative.toAdd ∘ f) he
  simp only [Function.comp_apply, roundLoop, map_mul, map_inv, map_one, hP i (h.le.trans hj),
    hP j hj, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one] at h1
  omega

/-- The loop round the first two holes. -/
theorem roundLoop_two (g : ℕ) : roundLoop g 0 2 = (loops g).x 0 * (loops g).x 1 := by
  rw [roundLoop, prefixProd_succ, prefixProd_succ, prefixProd_zero, one_mul, inv_one, one_mul]

/-- The curve of a round circle represents the inverse of its loop. -/
theorem exists_roundCurve (h : i < j) (hj : j ≤ g) :
    ∃ a : SimpleClosedCurve (𝓡 2) (Surface g), a.range = roundCircle g i j ∧
      LoopRepresents a.toFun (roundLoop g i j)⁻¹ :=
  ⟨rangeCurve g h hj, range_rangeCurve h hj, loopRepresents_rangeCurve h hj⟩

/-- A diffeomorphism fixing the base point carries a curve to one of the image class. -/
theorem exists_imageCurve (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hb : φ (base g) = base g)
    (a : SimpleClosedCurve (𝓡 2) (Surface g)) {u : LoopGroup g} (ha : LoopRepresents a.toFun u) :
    ∃ b : SimpleClosedCurve (𝓡 2) (Surface g), b.range = φ '' a.range ∧
      LoopRepresents b.toFun (loopAction φ hb u) :=
  ⟨a.mapDiffeomorph φ, range_comp φ a.toFun, ha.mapOfEq ⟨φ, φ.continuous⟩ hb⟩

/-- A conjugate of the image of a loop gives one of the image of its inverse. -/
theorem isConj_inv_of_isConj {π : Type*} [Group π] {u v : π} (h : IsConj u v) :
    IsConj u⁻¹ v⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨c, by rw [← hc]; group⟩

/-- **Round circles are carried as their loops.** -/
theorem isotopic_image_roundCircle (h : i < j) (hj : j ≤ g) (h' : i' < j') (hj' : j' ≤ g)
    (q : pairGroup g)
    (hq : IsConj (pairAut g q (roundLoop g i j)) (roundLoop g i' j')) :
    _root_.Surface.IsotopicWithCompactSupport
      ((q.1.1 : Surface g ≃ₜ Surface g) '' roundCircle g i j) (roundCircle g i' j') := by
  obtain ⟨a, har, ha⟩ := exists_roundCurve h hj
  obtain ⟨b, hbr, hb⟩ := exists_roundCurve h' hj'
  rw [← har, ← hbr]
  refine Surface.isotopic_image_of_induces (leftOrientation g) q.2 a b ha hb (.inl ?_)
    (inv_ne_one.2 (roundLoop_ne_one h hj))
  rw [map_inv]
  exact isConj_inv_of_isConj hq

variable (g) in
/-- The twists of the configuration with the automorphisms that they induce, indexed periodically
as the generators of the presentation. -/
structure TwistPairs where
  /-- The pairs. -/
  pair : ℕ → pairGroup g
  /-- The index matters up to the number of generators. -/
  pair_mod : ∀ n, pair n = pair (n % (2 * g + 1))
  /-- They are the left-handed twists. -/
  isLeftDehnTwist : ∀ n ≤ 2 * g,
    _root_.Surface.IsLeftDehnTwist (leftOrientation g) (stdCurve g n) (pairClass g (pair n))
  /-- They act as a chain. -/
  isChainAction : _root_.Surface.Wajnryb.IsChainAction g (loops g) (pairAut g ∘ pair)

/-- The twists with their automorphisms. -/
theorem exists_twistPairs (hg : 2 ≤ g) : Nonempty (TwistPairs g) := by
  obtain ⟨F, a, hF, ha⟩ := exists_chainTwists hg
  let p : ℕ → pairGroup g := fun n => ⟨(F (n % (2 * g + 1)), a (n % (2 * g + 1))),
    (hF _ (Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega)))).2⟩
  have hm : ∀ n ≤ 2 * g, n % (2 * g + 1) = n := fun n hn => Nat.mod_eq_of_lt (by omega)
  have he : ∀ n ≤ 2 * g, (pairAut g ∘ p) n = a n := fun n hn => by
    simp [p, pairAut, hm n hn]
  refine ⟨⟨p, fun n => Subtype.ext (by simp [p]), fun n hn => ?_, ?_⟩⟩
  · show _root_.Surface.IsLeftDehnTwist _ _ (QuotientGroup.mk (F (n % (2 * g + 1))))
    rw [hm n hn]
    exact (hF n hn).1
  · exact
      { s_top := ha.s_top
        odd_x := fun k hk l hl => by rw [he _ (by omega)]; exact ha.odd_x k hk l hl
        odd_s := fun k hk l hl => by rw [he _ (by omega)]; exact ha.odd_s k hk l hl
        even_x := fun k hk l hl => by rw [he _ (by omega)]; exact ha.even_x k hk l hl
        even_s := fun k hk l hl => by rw [he _ (by omega)]; exact ha.even_s k hk l hl
        zero_x := fun l hl => by rw [he _ (by omega)]; exact ha.zero_x l hl
        zero_s := fun l hl => by rw [he _ (by omega)]; exact ha.zero_s l hl }

namespace TwistPairs

variable (D : TwistPairs g)

/-- The twists. -/
def twist : ℕ → _root_.Surface.HomeoMod (leftOrientation g) (∅ : Set (Surface g)) :=
  pairClass g ∘ D.pair

/-- The twist round consecutive holes as a pair. -/
theorem exists_roundPair (h : i < j) (hj : j ≤ g) :
    ∃ q : pairGroup g,
      _root_.Surface.IsLeftDehnTwist (leftOrientation g) (roundCircle g i j) (pairClass g q) ∧
      (∀ l, pairAut g q ((loops g).x l) = if i ≤ l ∧ l < j then
          (roundLoop g i j)⁻¹ * (loops g).x l * roundLoop g i j else (loops g).x l) ∧
      ∀ l, pairAut g q ((loops g).s l) =
        if i ≤ l ∧ l < j then (loops g).s l * roundLoop g i j else (loops g).s l := by
  obtain ⟨F, a, h1, h2, hx, hs⟩ := exists_roundTwist h hj
  exact ⟨⟨(F, a), h2⟩, h1, hx, hs⟩

/-- A round twist fixes the product of the loops before a hole that is at its end or beyond. -/
theorem round_prefix {q : pairGroup g} {l : ℕ} (hl : j ≤ l)
    (hx : ∀ l, pairAut g q ((loops g).x l) = if 0 ≤ l ∧ l < j then
      (roundLoop g 0 j)⁻¹ * (loops g).x l * roundLoop g 0 j else (loops g).x l) :
    pairAut g q (prefixProd (loops g).x l) = prefixProd (loops g).x l := by
  have key : ∀ m ≤ j, pairAut g q (prefixProd (loops g).x m) =
      (roundLoop g 0 j)⁻¹ * prefixProd (loops g).x m * roundLoop g 0 j := fun m hm => by
    induction m with
    | zero => rw [prefixProd_zero, map_one, mul_one, inv_mul_cancel]
    | succ m ih =>
      rw [prefixProd_succ, map_mul, ih (by omega), hx m, if_pos ⟨Nat.zero_le m, hm⟩]
      group
  induction l, hl using Nat.le_induction with
  | base =>
    have e : roundLoop g 0 j = prefixProd (loops g).x j := by
      rw [roundLoop, prefixProd_zero, inv_one, one_mul]
    rw [key j le_rfl, e, inv_mul_cancel, one_mul]
  | succ l hl ih => rw [prefixProd_succ, map_mul, ih, hx l, if_neg (by omega)]

/-- The twists over the gaps and round the holes fix the products of the loops before them. -/
theorem chain_prefix {k l : ℕ} (hk : k < g) (hl : l ≤ k) :
    pairAut g (D.pair (2 * k + 1)) (prefixProd (loops g).x l) = prefixProd (loops g).x l ∧
      pairAut g (D.pair (2 * k + 2)) (prefixProd (loops g).x l) = prefixProd (loops g).x l := by
  induction l with
  | zero => simp only [prefixProd_zero, map_one, and_self]
  | succ l ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e1 := D.isChainAction.odd_x k hk l (by omega)
    have e2 := D.isChainAction.even_x k hk l (by omega)
    rw [if_neg (by omega), if_neg (by omega)] at e2
    simp only [Function.comp_apply] at e1 e2
    rw [prefixProd_succ, map_mul, map_mul, h1, h2, e1, e2]
    exact ⟨rfl, rfl⟩

/-- The twists round two neighbouring numbers of first holes and the chain after them form a
block. -/
theorem isBlockAction (hj : j + 3 ≤ g) {q q' : pairGroup g}
    (hx : ∀ l, pairAut g q ((loops g).x l) = if 0 ≤ l ∧ l < j + 2 then
      (roundLoop g 0 (j + 2))⁻¹ * (loops g).x l * roundLoop g 0 (j + 2) else (loops g).x l)
    (hs : ∀ l, pairAut g q ((loops g).s l) = if 0 ≤ l ∧ l < j + 2 then
      (loops g).s l * roundLoop g 0 (j + 2) else (loops g).s l)
    (hx' : ∀ l, pairAut g q' ((loops g).x l) = if 0 ≤ l ∧ l < j + 1 then
      (roundLoop g 0 (j + 1))⁻¹ * (loops g).x l * roundLoop g 0 (j + 1) else (loops g).x l)
    (hs' : ∀ l, pairAut g q' ((loops g).s l) = if 0 ≤ l ∧ l < j + 1 then
      (loops g).s l * roundLoop g 0 (j + 1) else (loops g).s l) :
    _root_.Surface.Wajnryb.IsBlockAction (fun a =>
        if a = 0 then pairAut g q else if a = 1 then pairAut g q'
        else pairAut g (D.pair (2 * j + a)))
      (prefixProd (loops g).x (j + 1)) ((loops g).x (j + 1)) ((loops g).x (j + 2))
      ((loops g).s j) ((loops g).s (j + 1)) ((loops g).s (j + 2)) ((loops g).s (j + 3)) := by
  have h := D.isChainAction
  have e2 : roundLoop g 0 (j + 2) = prefixProd (loops g).x (j + 1) * (loops g).x (j + 1) := by
    rw [roundLoop, prefixProd_zero, inv_one, one_mul, prefixProd_succ]
  have e1 : roundLoop g 0 (j + 1) = prefixProd (loops g).x (j + 1) := by
    rw [roundLoop, prefixProd_zero, inv_one, one_mul]
  have q1 : pairAut g q' (prefixProd (loops g).x (j + 1)) = prefixProd (loops g).x (j + 1) :=
    round_prefix le_rfl hx'
  have q0m : pairAut g q (prefixProd (loops g).x (j + 1)) = (roundLoop g 0 (j + 2))⁻¹ *
      prefixProd (loops g).x (j + 1) * roundLoop g 0 (j + 2) := by
    have hb : pairAut g q (prefixProd (loops g).x (j + 2)) = prefixProd (loops g).x (j + 2) :=
      round_prefix le_rfl hx
    have hxj := hx (j + 1)
    rw [if_pos ⟨Nat.zero_le _, Nat.lt_succ_self _⟩] at hxj
    rw [prefixProd_succ _ (j + 1), map_mul, hxj, ← eq_mul_inv_iff_mul_eq] at hb
    rw [hb, e2]
    group
  obtain ⟨m1, -⟩ := D.chain_prefix (k := j + 1) (l := j + 1) (by omega) le_rfl
  obtain ⟨m3, m4⟩ := D.chain_prefix (k := j + 2) (l := j + 1) (by omega) (by omega)
  obtain ⟨-, m5⟩ := D.chain_prefix (k := j + 1) (l := j + 1) (by omega) le_rfl
  have m2 : pairAut g (D.pair (2 * j + 2)) (prefixProd (loops g).x (j + 1)) =
      prefixProd (loops g).x (j + 1) * (((loops g).s j)⁻¹ * (loops g).s (j + 1)) := by
    have e := h.even_x j (by omega) j (by omega)
    rw [if_pos rfl] at e
    simp only [Function.comp_apply] at e
    rw [prefixProd_succ, map_mul, (D.chain_prefix (k := j) (l := j) (by omega) le_rfl).2, e]
    simp only [mul_assoc]
  have hs3 : ∀ f : MulAut (LoopGroup g),
      (j + 3 < g → f ((loops g).s (j + 3)) = (loops g).s (j + 3)) →
      f ((loops g).s (j + 3)) = (loops g).s (j + 3) := fun f hf => by
    rcases hj.lt_or_eq with hlt | heq
    · exact hf hlt
    · rw [heq, h.s_top, map_one]
  have hod : ∀ k < j + 3, pairAut g (D.pair (2 * k + 1)) ((loops g).s (j + 3)) =
      (loops g).s (j + 3) := fun k hk => hs3 _ fun h3 => by
    simpa [show j + 3 ≠ k by omega] using h.odd_s k (by omega) (j + 3) h3
  have hev : ∀ k < j + 3, pairAut g (D.pair (2 * k + 2)) ((loops g).s (j + 3)) =
      (loops g).s (j + 3) := fun k hk => hs3 _ fun h3 => h.even_s k (by omega) (j + 3) h3
  have o := h.odd_x
  have os := h.odd_s
  have v := h.even_x
  have vs := h.even_s
  simp only [Function.comp_apply] at o os v vs
  constructor <;>
    simp [show 2 * j + 3 = 2 * (j + 1) + 1 by ring, show 2 * j + 5 = 2 * (j + 2) + 1 by ring,
      show 2 * j + 4 = 2 * (j + 1) + 2 by ring, show 2 * j + 6 = 2 * (j + 2) + 2 by ring,
      hx, hs, hx', hs', e1, q1, q0m, m1, m2, m3, m4, m5,
      hod (j + 1) (by omega), hod (j + 2) (by omega), hev j (by omega), hev (j + 1) (by omega),
      hev (j + 2) (by omega),
      o (j + 1) (by omega) (j + 1) (by omega), o (j + 1) (by omega) (j + 2) (by omega),
      o (j + 2) (by omega) (j + 1) (by omega), o (j + 2) (by omega) (j + 2) (by omega),
      os (j + 1) (by omega) j (by omega), os (j + 1) (by omega) (j + 1) (by omega),
      os (j + 1) (by omega) (j + 2) (by omega), os (j + 2) (by omega) j (by omega),
      os (j + 2) (by omega) (j + 1) (by omega), os (j + 2) (by omega) (j + 2) (by omega),
      v j (by omega) (j + 1) (by omega), v j (by omega) (j + 2) (by omega),
      v (j + 1) (by omega) (j + 1) (by omega), v (j + 1) (by omega) (j + 2) (by omega),
      v (j + 2) (by omega) (j + 1) (by omega), v (j + 2) (by omega) (j + 2) (by omega),
      vs j (by omega) j (by omega), vs j (by omega) (j + 1) (by omega),
      vs j (by omega) (j + 2) (by omega), vs (j + 1) (by omega) j (by omega),
      vs (j + 1) (by omega) (j + 1) (by omega), vs (j + 1) (by omega) (j + 2) (by omega),
      vs (j + 2) (by omega) j (by omega), vs (j + 2) (by omega) (j + 1) (by omega),
      vs (j + 2) (by omega) (j + 2) (by omega), e2]

/-- A representative of a class carries a curve as any other does. -/
theorem isotopic_image_of_pairClass {C C' : Set (Surface g)} {q : pairGroup g}
    (hq : _root_.Surface.IsotopicWithCompactSupport ((q.1.1 : Surface g ≃ₜ Surface g) '' C) C')
    {h : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g))}
    (hh : QuotientGroup.mk h = pairClass g q) :
    _root_.Surface.IsotopicWithCompactSupport ((h : Surface g ≃ₜ Surface g) '' C) C' :=
  (Surface.isotopic_image_of_mk_eq hh C).trans hq

/-- **The curves round the first holes.** The word of the twist round the first holes is that
twist, and its mover carries the circle round two holes to the circle round them. -/
theorem holes (hg : 2 ≤ g) : ∀ j, 1 ≤ j → j ≤ g →
    _root_.Surface.IsLeftDehnTwist (leftOrientation g) (roundCircle g 0 j)
        (_root_.Surface.Wajnryb.holesWord D.twist j) ∧
      (2 ≤ j → ∀ h : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)),
        QuotientGroup.mk h = Surface.Wajnryb.holesMover D.twist j →
        _root_.Surface.IsotopicWithCompactSupport
          ((h : Surface g ≃ₜ Surface g) '' roundCircle g 0 2) (roundCircle g 0 j))
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, hj => by
    refine ⟨?_, fun h => absurd h (by norm_num)⟩
    have h1 := D.isLeftDehnTwist 1 (by omega)
    rw [show stdCurve g 1 = rimCircle g 0 from stdCurve_odd g 0] at h1
    exact h1.of_isotopic (isotopic_roundCircle_rimCircle (by omega)).symm
  | 2, _, hj => by
    refine ⟨D.isLeftDehnTwist 0 (by omega), fun _ h hh => ?_⟩
    refine isotopic_image_of_pairClass (q := 1) ?_ (hh.trans (map_one _).symm)
    show _root_.Surface.IsotopicWithCompactSupport (id '' roundCircle g 0 2) _
    rw [image_id]
    exact .refl _
  | j + 3, _, hj => by
    obtain ⟨h2, h2m⟩ := holes hg (j + 2) (by omega) (by omega)
    obtain ⟨h1, -⟩ := holes hg (j + 1) (by omega) (by omega)
    obtain ⟨q, hq, hqx, hqs⟩ := exists_roundPair (g := g) (show 0 < j + 2 by omega) (by omega)
    obtain ⟨q', hq', hqx', hqs'⟩ := exists_roundPair (g := g) (show 0 < j + 1 by omega) (by omega)
    have hB := D.isBlockAction hj hqx hqs hqx' hqs'
    set y : ℕ → pairGroup g := fun a =>
      if a = 0 then q else if a = 1 then q' else D.pair (2 * j + a) with hy
    set z : ℕ → _root_.Surface.HomeoMod (leftOrientation g) (∅ : Set (Surface g)) := fun a =>
      if a = 0 then _root_.Surface.Wajnryb.holesWord D.twist (j + 2)
      else if a = 1 then _root_.Surface.Wajnryb.holesWord D.twist (j + 1)
      else D.twist (2 * j + a) with hz
    have hval : pairClass g ∘ y = z := funext fun a => by
      simp only [Function.comp_apply, hy, hz]
      split_ifs
      · exact hq.eq (Sg := closedOriented g) h2
      · exact hq'.eq (Sg := closedOriented g) h1
      · rfl
    have haut : pairAut g ∘ y = fun a => if a = 0 then pairAut g q else
        if a = 1 then pairAut g q' else pairAut g (D.pair (2 * j + a)) := funext fun a => by
      simp only [Function.comp_apply, hy]
      split_ifs <;> rfl
    set M := _root_.Surface.Wajnryb.widenMover y with hM
    have hMc : pairClass g M = _root_.Surface.Wajnryb.widenMover z := by
      rw [hM, Surface.Wajnryb.map_widenMover, hval]
    have hconj : IsConj (pairAut g M (roundLoop g 0 (j + 2))) (roundLoop g 0 (j + 3)) := by
      have e : ∀ m, roundLoop g 0 m = prefixProd (loops g).x m := fun m => by
        rw [roundLoop, prefixProd_zero, inv_one, one_mul]
      rw [e, e, hM, Surface.Wajnryb.map_widenMover, haut, prefixProd_succ _ (j + 2),
        prefixProd_succ _ (j + 1), hB.widenMover_apply]
      exact (isConj_iff.2 ⟨_, rfl⟩).symm
    have hM2 : _root_.Surface.IsotopicWithCompactSupport
        ((M.1.1 : Surface g ≃ₜ Surface g) '' roundCircle g 0 (j + 2)) (roundCircle g 0 (j + 3)) :=
      isotopic_image_roundCircle (by omega) (by omega) (by omega) hj M hconj
    refine ⟨?_, fun _ h hh => ?_⟩
    · have hw : _root_.Surface.Wajnryb.holesWord D.twist (j + 3) = pairClass g M *
          _root_.Surface.Wajnryb.holesWord D.twist (j + 2) * (pairClass g M)⁻¹ := by
        rw [hMc, hz, _root_.Surface.Wajnryb.holesWord]
      rw [hw]
      exact (h2.conj M.1.1).of_isotopic hM2
    · obtain ⟨h₀, hh₀⟩ :=
        QuotientGroup.mk_surjective (Surface.Wajnryb.holesMover D.twist (j + 2))
      have hm : (QuotientGroup.mk h : _root_.Surface.HomeoMod (leftOrientation g)
          (∅ : Set (Surface g))) = QuotientGroup.mk (M.1.1 * h₀) := by
        rw [hh, QuotientGroup.mk_mul, hh₀, Surface.Wajnryb.holesMover]
        exact congrArg (· * _) hMc.symm
      refine (Surface.isotopic_image_of_mk_eq hm _).trans (.trans ?_ hM2)
      have h3 := (h2m (by omega) h₀ hh₀).image_of_isOpenEmbedding
        (M.1.1 : Surface g ≃ₜ Surface g).isOpenEmbedding
      rwa [image_image] at h3

end TwistPairs

end FurtherProofs.DInvariant.Canon.StandardSurface

end
