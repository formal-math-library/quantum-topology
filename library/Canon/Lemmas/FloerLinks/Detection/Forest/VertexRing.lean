/-
Lemmas only: no ring of dual arrows round a vertex at which every sector sees both signs.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.OctantSink
import Canon.Lemmas.FloerLinks.Detection.Forest.Plan
import Canon.Lemmas.FloerLinks.Detection.Tongue.BothSigns
import Canon.Lemmas.FloerLinks.Detection.Tongue.FinalSectors
import Canon.Lemmas.FloerLinks.Detection.Tongue.Invariant

/-!
# No ring round a vertex

A ring of dual arrows across edges with one common end `u` counts each of its squares so that
nothing is left round any edge at `u`.  The sink on one of its sides is then a sector that sees one
sign, unless a square runs from the ring to the curve inside; such a square would be a third one of
level `0` on an edge off the curve.  So in a ready state with at most three squares at each edge in
which every sector at `u` sees both signs there is no such ring
(`FloerLinks.Detection.TongueState.IsReady.not_ring_at`).
-/

open Grid.Cubical Relation Finset

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace SameSector)

variable {ι : Type*} {sq : ι → Square} {τ : ι → ℤˣ} {u v w : Vertex}

/-- How an octant sees a face of its: `1` from the negative side, `-1` from the positive one and
`0` where the face is another square. -/
def crossing (sq : ι → Square) (τ : ι → ℤˣ) (v : Vertex) (t : ι) (o : Lattice.Octant)
    (p : Plane) : ℤ :=
  if sq t = octantFace v o p then if o.side p == (sq t).negSide (τ t) then 1 else -1 else 0

/-- Crossing backwards. -/
theorem crossing_flip (t : ι) (o : Lattice.Octant) (p : Plane) :
    crossing sq τ v t (o.flip p) p = -crossing sq τ v t o p := by
  simp only [crossing, Lattice.octantFace_flip, Lattice.Octant.side_flip_self]
  cases o.side p <;> cases (sq t).negSide (τ t) <;> split_ifs <;> simp_all

/-- The crossing is a sign or zero. -/
theorem crossing_cases (t : ι) (o : Lattice.Octant) (p : Plane) :
    crossing sq τ v t o p = 0 ∨ crossing sq τ v t o p = 1 ∨ crossing sq τ v t o p = -1 := by
  unfold crossing
  split_ifs <;> simp

/-- The crossing is zero exactly off the face. -/
theorem crossing_ne_zero_iff (t : ι) (o : Lattice.Octant) (p : Plane) :
    crossing sq τ v t o p ≠ 0 ↔ sq t = octantFace v o p := by
  unfold crossing
  split_ifs <;> simp [*]

/-- The crossing of a face read off its sign on an edge. -/
theorem crossing_eq_edgeSign {t : ι} {a : Lattice.Octant} {p r : Plane} (hp : p ≠ r)
    (ht : sq t = octantFace v a p) :
    crossing sq τ v t a p =
      -(edgeSign sq τ t v (axisStep v r (a.side r)) * octantOrientation a * planeTurn r p) := by
  rw [crossing, if_pos ht, side_beq_negSide hp ht]
  have hE : edgeSign sq τ t v (axisStep v r (a.side r)) = 1 ∨
      edgeSign sq τ t v (axisStep v r (a.side r)) = -1 := by
    rw [edgeSign, ht]
    rcases boundary_octantFace_units (v := v) hp a with e | e <;> rw [e] <;>
      rcases Int.units_eq_one_or (τ t) with e' | e' <;> simp [e']
  have hpar : octantOrientation a = 1 ∨ octantOrientation a = -1 :=
    (by decide +kernel : ∀ a, octantOrientation a = 1 ∨ octantOrientation a = -1) a
  have hturn : planeTurn r p = 1 ∨ planeTurn r p = -1 := by
    cases r <;> cases p <;> simp [planeTurn]
  rcases hE with e | e <;> rcases hpar with e' | e' <;> rcases hturn with e'' | e'' <;>
    simp [e, e', e'']

/-- **Round an edge the crossings add up to the sign on it.** -/
theorem crossing_loop (t : ι) (o : Lattice.Octant) {r f g : Plane} (hf : f ≠ r) (hg : g ≠ r)
    (hfg : f ≠ g) :
    crossing sq τ v t o f + crossing sq τ v t (o.flip f) g +
        crossing sq τ v t ((o.flip f).flip g) f + crossing sq τ v t (o.flip g) g =
      -(octantOrientation o * planeTurn r f) * edgeSign sq τ t v (axisStep v r (o.side r)) := by
  have hside : ∀ (a : Lattice.Octant) (q : Plane), q ≠ r → (a.flip q).side r = a.side r :=
    fun a q hq => a.side_flip_of_ne hq.symm
  have hturn : planeTurn r g = -planeTurn r f := by
    revert hf hg hfg
    cases r <;> cases f <;> cases g <;> decide
  have hswap : (o.flip g).flip f = (o.flip f).flip g := by
    obtain ⟨x, y, z⟩ := o
    revert hfg
    cases f <;> cases g <;> intro hfg <;> first | exact absurd rfl hfg | rfl
  have hdf : octantFace v ((o.flip f).flip g) f ≠ octantFace v o f := by
    rw [← hswap, Lattice.octantFace_flip]
    exact octantFace_flip_ne v o hfg.symm
  have hdg : octantFace v (o.flip f) g ≠ octantFace v (o.flip g) g := by
    rw [Lattice.octantFace_flip]
    exact octantFace_flip_ne v o hfg
  have hpl : ∀ a b, octantFace v a f ≠ octantFace v b g := fun a b e => hfg <| by
    rw [← Lattice.plane_octantFace v a f, e, Lattice.plane_octantFace]
  have hoff : ∀ {a : Lattice.Octant} {p : Plane}, sq t ≠ octantFace v a p →
      crossing sq τ v t a p = 0 := fun h => if_neg h
  by_cases h₁ : sq t = octantFace v o f
  · rw [hoff (a := o.flip f) (p := g) (by rw [h₁]; exact hpl _ _),
      hoff (a := (o.flip f).flip g) (p := f) (by rw [h₁]; exact hdf.symm),
      hoff (a := o.flip g) (p := g) (by rw [h₁]; exact hpl _ _), crossing_eq_edgeSign hf h₁]
    ring
  by_cases h₂ : sq t = octantFace v (o.flip f) g
  · rw [hoff h₁, hoff (a := (o.flip f).flip g) (p := f) (by rw [h₂]; exact (hpl _ _).symm),
      hoff (a := o.flip g) (p := g) (by rw [h₂]; exact hdg),
      crossing_eq_edgeSign hg h₂, hside _ _ hf, octantOrientation_flip, hturn]
    ring
  by_cases h₃ : sq t = octantFace v ((o.flip f).flip g) f
  · rw [hoff h₁, hoff h₂, hoff (a := o.flip g) (p := g) (by rw [h₃]; exact hpl _ _),
      crossing_eq_edgeSign hf h₃,
      hside _ _ hg, hside _ _ hf, octantOrientation_flip, octantOrientation_flip]
    ring
  by_cases h₄ : sq t = octantFace v (o.flip g) g
  · rw [hoff h₁, hoff h₂, hoff h₃, crossing_eq_edgeSign hg h₄, hside _ _ hg, octantOrientation_flip,
      hturn]
    ring
  rw [hoff h₁, hoff h₂, hoff h₃, hoff h₄]
  by_cases hE : edgeSign sq τ t v (axisStep v r (o.side r)) = 0
  · rw [hE]
    ring
  obtain ⟨a, ha, hp, e⟩ := exists_face_of_boundary_ne_zero (right_ne_zero_of_mul hE)
  have hp' : (sq t).plane = f ∨ (sq t).plane = g := by
    revert hp
    generalize (sq t).plane = q
    revert hf hg hfg
    cases r <;> cases f <;> cases g <;> cases q <;> decide
  rcases eq_or_eq_of_side_eq hf hg hfg o a ha with ea | ea | ea | ea <;>
    rcases hp' with k | k <;> rw [k, ea] at e
  · exact absurd e h₁
  · exact absurd (e.trans (Lattice.octantFace_flip v o g).symm) h₄
  · exact absurd (e.trans (Lattice.octantFace_flip v o f)) h₁
  · exact absurd e h₂
  · exact absurd (e.trans (by rw [← hswap, Lattice.octantFace_flip])) h₃
  · exact absurd e h₄
  · exact absurd e h₃
  · exact absurd (e.trans (Lattice.octantFace_flip v _ g)) h₂

/-- A square has two sides at a vertex. -/
theorem eq_or_eq_of_boundary_ne_zero {s : Square} {x : Vertex} (hv : s.boundary u v ≠ 0)
    (hw : s.boundary u w ≠ 0) (hx : s.boundary u x ≠ 0) (hne : v ≠ w) : x = v ∨ x = w := by
  refine or_iff_not_imp_left.2 fun hxv => ?_
  have hsum : ∀ {y}, s.boundary u y ≠ 0 → v ≠ y → v.translate y = s.base.translate s.top := by
    intro y hy hvy
    rcases Int.emod_two_eq u.level with hu | hu
    · exact (s.add_eq_of_boundary_ne_zero hu hu hv hy).2 hvy
    · have hv' := (s.side_of_boundary_ne_zero hv).1
      have hy' := (s.side_of_boundary_ne_zero hy).1
      exact (s.add_eq_of_boundary_ne_zero (u := v) (v := u) (u' := y) (v' := u) (by omega)
        (by omega) (by rw [boundary_swap]; exact neg_ne_zero.2 hv)
        (by rw [boundary_swap]; exact neg_ne_zero.2 hy)).1 hvy
  have := (hsum hx fun e => hxv e.symm).trans (hsum hw hne).symm
  simp only [Vertex.translate, Vertex.ext_iff] at this ⊢
  omega

/-- A cycle of a relation repeats for ever. -/
theorem exists_periodic_of_transGen {α : Type*} {R : α → α → Prop} {a : α}
    (h : TransGen R a a) :
    ∃ (N : ℕ) (c : ℕ → α), 0 < N ∧ c 0 = a ∧ (∀ i, c (i + N) = c i) ∧
      ∀ i, R (c i) (c (i + 1)) := by
  obtain ⟨N, c, hN, hc₀, hcN, hstep⟩ := exists_seq_of_transGen h
  refine ⟨N, fun i => c (i % N), hN, by simp [hc₀], fun i => by simp, fun i => ?_⟩
  have hmod : (i + 1) % N = (i % N + 1) % N := (Nat.mod_add_mod i N 1).symm
  simp only [hmod]
  have h := hstep _ (Nat.mod_lt i hN)
  rcases (Nat.mod_lt i hN).nat_succ_le.lt_or_eq with h' | h'
  · rwa [Nat.mod_eq_of_lt h']
  · have e : i % N + 1 = N := h'
    rw [e, Nat.mod_self, hc₀, ← hcN]
    rwa [e] at h

variable [Fintype ι] {b : TongueState ι}

open Classical in
/-- **No third square of level `0`** at an edge off the curve that two squares share with opposite
signs, none of a lower level. -/
theorem TongueState.IsReady.false_of_three (hb : b.IsReady sq)
    (hthree : (Finset.univ.filter fun t => (sq t).boundary u w ≠ 0).card ≤ 3) {x c c' : ι}
    (hc : curveChain b.S b.next u w = 0) (hx : b.lev x = 0) (hxw : (sq x).boundary u w ≠ 0)
    (hlow : ∀ r, b.lev r < b.lev c → (sq r).boundary u w = 0) (hlev : b.lev c = b.lev c')
    (hcw : edgeSign sq b.τ c u w ≠ 0) (hsum : edgeSign sq b.τ c' u w = -edgeSign sq b.τ c u w)
    (hxc : x ≠ c) (hxc' : x ≠ c') : False := by
  have h0 : b.lev c = 0 := by
    by_contra h0
    exact hxw (hlow x (by omega))
  have hcc : c ≠ c' := fun e => by rw [← e] at hsum; omega
  have hset : ({x, c, c'} : Finset ι) = Finset.univ.filter fun t => (sq t).boundary u w ≠ 0 := by
    refine eq_of_subset_of_card_le ?_ (hthree.trans ?_)
    · simp only [insert_subset_iff, singleton_subset_iff, mem_filter, mem_univ, true_and]
      exact ⟨hxw, right_ne_zero_of_mul (a := (b.τ _ : ℤ)) hcw,
        right_ne_zero_of_mul (a := (b.τ _ : ℤ)) (hsum.trans_ne (neg_ne_zero.2 hcw))⟩
    · rw [card_insert_of_notMem (by simp [hxc, hxc']), card_pair hcc]
  have hbd := hb.boundary u w
  rw [hc, ← sum_subset (s₁ := {x, c, c'}) ?_ ?_, sum_insert (by simp [hxc, hxc']), sum_pair hcc,
    hsum, add_neg_cancel, add_zero] at hbd
  · exact mul_ne_zero (Units.ne_zero _) hxw hbd
  · simp only [insert_subset_iff, singleton_subset_iff, mem_filter, mem_univ, true_and]
    exact ⟨hx, h0, hlev ▸ h0⟩
  · intro t _ ht
    rw [hset, mem_filter] at ht
    simp only [mem_univ, true_and, not_not] at ht
    simp [edgeSign, ht]

open Classical in
/-- At an edge of squares off the curve two squares run against each other. -/
theorem TongueState.IsReady.exists_against (hb : b.IsReady sq) {e : ι}
    (hc : curveChain b.S b.next u w = 0) (he : edgeSign sq b.τ e u w ≠ 0) :
    ∀ s : ℤ, (s = 1 ∨ s = -1) → ∃ t, edgeSign sq b.τ t u w = s := by
  intro s hs
  have hex : ∃ m t, b.lev t = m ∧ (sq t).boundary u w ≠ 0 :=
    ⟨_, e, rfl, right_ne_zero_of_mul he⟩
  obtain ⟨t, ht, htw⟩ := Nat.find_spec hex
  have hbal := hb.balanced (Nat.find hex) u w hc fun r' hr' =>
    by_contra fun hne => Nat.find_min hex hr' ⟨r', rfl, hne⟩
  by_contra hno
  push Not at hno
  have htE : edgeSign sq b.τ t u w ≠ 0 := mul_ne_zero (Units.ne_zero _) htw
  have hsame : ∀ x ∈ Finset.univ.filter fun r => b.lev r = Nat.find hex,
      0 ≤ edgeSign sq b.τ x u w * -s := fun x _ => by
    rcases edgeSign_cases (sq := sq) (τ := b.τ) x u w with k | k | k <;>
      rcases hs with rfl | rfl <;> have := hno x <;> rw [k] at * <;> norm_num at *
  have h0 := (sum_eq_zero_iff_of_nonneg hsame).1 (by rw [← sum_mul, hbal, zero_mul]) t
    (mem_filter.2 ⟨mem_univ t, ht⟩)
  rcases mul_eq_zero.1 h0 with k | k
  · exact htE k
  · omega

/-- A crossing of a given sign in a loop at which a square has one. -/
theorem exists_crossing_eq (hsq : Function.Injective sq) (o : Lattice.Octant) {r f g : Plane}
    (hf : f ≠ r) (hg : g ≠ r) (hfg : f ≠ g)
    (hex : ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ∃ t, edgeSign sq τ t u (axisStep u r (o.side r)) = s) {val : ℤ} (hval : val = 1 ∨ val = -1) :
    ∑ t, crossing sq τ u t o f = val ∨ ∑ t, crossing sq τ u t (o.flip f) g = val ∨
      ∑ t, crossing sq τ u t ((o.flip f).flip g) f = val ∨
        ∑ t, crossing sq τ u t (o.flip g) g = val := by
  have hK : -(octantOrientation o * planeTurn r f) = 1 ∨ -(octantOrientation o * planeTurn r f) = -1 := by
    rcases (by decide +kernel : ∀ a, octantOrientation a = 1 ∨ octantOrientation a = -1) o with k | k <;>
      cases r <;> cases f <;> simp [k, planeTurn]
  obtain ⟨x, hx⟩ := hex (-(octantOrientation o * planeTurn r f) * val)
    (by rcases hK with k | k <;> rcases hval with e | e <;> simp [k, e])
  have hsum := crossing_loop (v := u) (sq := sq) (τ := τ) x o hf hg hfg
  rw [hx, ← mul_assoc, show -(octantOrientation o * planeTurn r f) *
    -(octantOrientation o * planeTurn r f) = 1 by rcases hK with k | k <;> simp [k], one_mul] at hsum
  have key : ∀ a p, crossing sq τ u x a p = val → ∑ t, crossing sq τ u t a p = val :=
    fun a p k => by
      have hne : crossing sq τ u x a p ≠ 0 := by omega
      rw [Finset.sum_eq_single_of_mem x (mem_univ x) fun y _ hy => by_contra fun e => hy
        (hsq (((crossing_ne_zero_iff y a p).1 e).trans
          ((crossing_ne_zero_iff x a p).1 hne).symm)), k]
  have := crossing_cases (sq := sq) (τ := τ) (v := u) x o f
  have := crossing_cases (sq := sq) (τ := τ) (v := u) x (o.flip f) g
  have := crossing_cases (sq := sq) (τ := τ) (v := u) x ((o.flip f).flip g) f
  have := crossing_cases (sq := sq) (τ := τ) (v := u) x (o.flip g) g
  exact (show _ ∨ _ ∨ _ ∨ _ by omega : crossing sq τ u x o f = val ∨
    crossing sq τ u x (o.flip f) g = val ∨ crossing sq τ u x ((o.flip f).flip g) f = val ∨
    crossing sq τ u x (o.flip g) g = val).imp (key _ _)
      (Or.imp (key _ _) (Or.imp (key _ _) (key _ _)))

omit [Fintype ι] in
/-- A square entered and left across two edges at `u` has no other side there. -/
theorem edgeSign_of_two_sides {t : ι} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (x : Vertex)
    (h₁ : edgeSign sq τ t u v = -ε) (h₂ : edgeSign sq τ t u w = ε) :
    edgeSign sq τ t u x = ε * ((if x = w then 1 else 0) - if x = v then 1 else 0) := by
  have hne : v ≠ w := fun e => by rw [e, h₂] at h₁; omega
  rcases eq_or_ne x v with rfl | hxv
  · rw [h₁, if_neg hne, if_pos rfl]
    ring
  rcases eq_or_ne x w with rfl | hxw
  · rw [h₂, if_pos rfl, if_neg hne.symm]
    ring
  rw [if_neg hxw, if_neg hxv, sub_zero, mul_zero, edgeSign]
  by_contra hx
  rcases eq_or_eq_of_boundary_ne_zero
    (right_ne_zero_of_mul (a := (τ _ : ℤ)) (h₁.trans_ne (by omega)))
    (right_ne_zero_of_mul (a := (τ _ : ℤ)) (h₂.trans_ne (by omega)))
    (right_ne_zero_of_mul hx) hne with e | e
  exacts [hxv e, hxw e]

open Classical in
/-- **No ring round a vertex.**  In a ready state with at most three squares at every edge there
is no cycle of dual arrows across edges at a vertex where no sector sees one sign. -/
theorem TongueState.IsReady.not_ring_at (hb : b.IsReady sq) (hsq : Function.Injective sq)
    (hthree : ∀ x y, (Finset.univ.filter fun t => (sq t).boundary x y ≠ 0).card ≤ 3)
    (hsigns : ∀ o, ¬SeesOneSign sq b.τ u o) (t₀ : ι) :
    ¬TransGen (fun t t' => b.lev t = b.lev t' ∧ ∃ w, curveChain b.S b.next u w = 0 ∧
      (∀ r, b.lev r < b.lev t → (sq r).boundary u w = 0) ∧
      edgeSign sq b.τ t u w = (if u.level % 2 = 0 then 1 else -1) ∧
      edgeSign sq b.τ t' u w = -(if u.level % 2 = 0 then 1 else -1)) t₀ t₀ := by
  intro hcyc
  obtain ⟨N, c, hN, -, hper, hstep⟩ := exists_periodic_of_transGen hcyc
  set ε : ℤ := if u.level % 2 = 0 then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by simp only [ε]; split_ifs <;> simp
  choose hlev w hcurve hlow hout hin using hstep
  have hwN : w N = w 0 := by
    have h₁ := hin (N - 1)
    have h₂ := hout N
    have h₃ := hout 0
    rw [show N - 1 + 1 = N by omega] at h₁
    rw [show c N = c 0 by simpa using hper 0] at h₁ h₂
    have := edgeSign_of_two_sides hε (w 0) h₁ h₂
    rw [h₃] at this
    by_contra hne
    rw [if_neg (Ne.symm hne)] at this
    split_ifs at this <;> omega
  -- weights and signs of the faces
  set δ : Lattice.Octant → Plane → ℤ := fun o p => ∑ t, crossing sq b.τ u t o p
  set σ : Lattice.Octant → Plane → ℤ := fun o p =>
    ∑ i ∈ range N, crossing sq b.τ u (c (i + 1)) o p
  have hδeq : ∀ {t o p}, sq t = octantFace u o p → δ o p = crossing sq b.τ u t o p :=
    fun {t o p} ht => Finset.sum_eq_single_of_mem t (mem_univ t) fun x _ hx =>
      by_contra fun e => hx (hsq (((crossing_ne_zero_iff x o p).1 e).trans ht.symm))
  have hpos : ∀ o p i, i ∈ range N → sq (c (i + 1)) = octantFace u o p →
      0 < σ o p * δ o p := fun o p i hi he => by
    rw [sum_mul]
    refine sum_pos' (fun j _ => ?_)
      ⟨i, hi, by rw [hδeq he]; exact mul_self_pos.2 ((crossing_ne_zero_iff _ _ _).2 he)⟩
    by_cases hj : crossing sq b.τ u (c (j + 1)) o p = 0
    · simp [hj]
    · rw [hδeq ((crossing_ne_zero_iff _ _ _).1 hj)]
      exact mul_self_nonneg _
  have hσne : ∀ {o p}, σ o p ≠ 0 ↔ ∃ i ∈ range N, sq (c (i + 1)) = octantFace u o p := by
    intro o p
    refine ⟨fun h => (exists_ne_zero_of_sum_ne_zero h).imp fun i hi =>
      ⟨hi.1, (crossing_ne_zero_iff _ _ _).1 hi.2⟩, fun ⟨i, hi, he⟩ h0 => ?_⟩
    have := hpos o p i hi he
    rw [h0, zero_mul] at this
    exact lt_irrefl _ this
  have hperiod : ∀ i, ∃ j ∈ range N, c i = c (j + 1) := fun i => by
    have hmod : ∀ n, c n = c (n % N) := fun n => by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases Nat.lt_or_ge n N with h | h
        · rw [Nat.mod_eq_of_lt h]
        · rw [show n = n - N + N by omega, hper, Nat.add_mod_right]
          exact ih _ (by omega)
    refine ⟨(i + (N - 1)) % N, mem_range.2 (Nat.mod_lt _ hN), ?_⟩
    rw [hmod i, hmod (_ + 1), Nat.mod_add_mod, show i + (N - 1) + 1 = i + N by omega,
      Nat.add_mod_right]
  obtain ⟨Z, η, ⟨o₀, ho₀⟩, hη, hZ⟩ := Lattice.exists_octant_sink (δ := δ) (σ := σ)
    (fun o p => by simp only [δ, crossing_flip, sum_neg_distrib])
    (fun o p => by
      by_cases h : ∀ t, crossing sq b.τ u t o p = 0
      · exact .inl (sum_eq_zero fun t _ => h t)
      · push Not at h
        obtain ⟨t, ht⟩ := h
        rw [hδeq ((crossing_ne_zero_iff _ _ _).1 ht)]
        exact crossing_cases t o p)
    (fun o p => by simp only [σ, crossing_flip, sum_neg_distrib])
    (fun o p h => (hσne.1 h).elim fun i hi => hpos o p i hi.1 hi.2)
    (fun o f g hfg => by
      obtain ⟨r, hfr, hgr⟩ : ∃ r, f ≠ r ∧ g ≠ r := by
        cases f <;> cases g <;> first
          | exact absurd rfl hfg
          | exact ⟨.xy, by decide, by decide⟩
          | exact ⟨.xz, by decide, by decide⟩
          | exact ⟨.yz, by decide, by decide⟩
      simp only [σ, ← sum_add_distrib]
      rw [sum_congr rfl fun i _ => (crossing_loop (c (i + 1)) o hfr hgr hfg).trans
        (congrArg _ (edgeSign_of_two_sides hε _ (hin i) (hout (i + 1)))), ← mul_sum, ← mul_sum,
        sum_range_sub (fun i => if axisStep u r (o.side r) = w i then (1 : ℤ) else 0), hwN]
      ring)
    (fun o r f g hfr hgr hfg hδne hall => by
      obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero hδne
      rw [crossing_ne_zero_iff] at he
      set n := axisStep u r (o.side r)
      have hen : edgeSign sq b.τ e u n ≠ 0 := mul_ne_zero (Units.ne_zero _) (by
        rw [he]
        rcases boundary_octantFace_units (v := u) hfr o with k | k <;> rw [k] <;> norm_num)
      by_cases hc : curveChain b.S b.next u n = 0
      · exact ⟨exists_crossing_eq hsq o hfr hgr hfg (hb.exists_against hc hen) (.inl rfl),
          exists_crossing_eq hsq o hfr hgr hfg (hb.exists_against hc hen) (.inr rfl)⟩
      -- a square of level 0 from the curve to the ring
      exfalso
      obtain ⟨x, hx, hxn⟩ := exists_ne_zero_of_sum_ne_zero ((hb.boundary u n).trans_ne hc)
      obtain ⟨a, ha, hap, hxa⟩ := exists_face_of_boundary_ne_zero (right_ne_zero_of_mul hxn)
      obtain ⟨q, hqr, hqp⟩ : ∃ q, q ≠ r ∧ q ≠ (sq x).plane := by
        revert hap
        generalize (sq x).plane = p
        cases r <;> cases p <;> intro hap <;> first
          | exact absurd rfl hap
          | exact ⟨.xy, by decide, by decide⟩
          | exact ⟨.xz, by decide, by decide⟩
          | exact ⟨.yz, by decide, by decide⟩
      obtain ⟨hσr, hσq⟩ := hall a ha
      obtain ⟨i, -, hi⟩ := hσne.1 hσr
      have hstep : ∀ s, s ≠ q →
          (octantFace u a s).boundary u (axisStep u q (a.side q)) ≠ 0 := fun s hs => by
        rcases boundary_octantFace_units (v := u) hs a with k | k <;> rw [k] <;> norm_num
      have hxq : (sq x).boundary u (axisStep u q (a.side q)) ≠ 0 := by
        rw [hxa]
        exact hstep _ hqp.symm
      have hne' : ∀ j, x ≠ c j := fun j k => by
        obtain ⟨j', hj', hk⟩ := hperiod j
        exact hσne.2 ⟨j', hj', by rw [← hk, ← k]; exact hxa⟩ (hσq _ hap)
      obtain ⟨j, hj⟩ : ∃ j, w j = axisStep u q (a.side q) := by
        have h := edgeSign_of_two_sides hε (axisStep u q (a.side q)) (hin i) (hout (i + 1))
        by_contra hno
        push Not at hno
        rw [if_neg fun e => hno _ e.symm, if_neg fun e => hno _ e.symm, sub_zero, mul_zero] at h
        exact mul_ne_zero (Units.ne_zero _) (by rw [hi]; exact hstep _ hqr.symm) h
      rw [← hj] at hxq
      exact hb.false_of_three (hthree u (w j)) (hcurve j) (mem_filter.1 hx).2 hxq (hlow j)
        (hlev j) (by rw [hout j]; omega) (by rw [hin j, hout j]) (hne' _) (hne' _))
    (by
      have hb₁ : (sq (c 1)).boundary u (w 1) ≠ 0 :=
        right_ne_zero_of_mul (a := (b.τ _ : ℤ)) ((hout 1).trans_ne (by omega))
      obtain ⟨r, d, hd⟩ := exists_axisStep_eq (adjacent_of_boundary_ne_zero hb₁)
      obtain ⟨a, -, -, ha⟩ := exists_face_of_boundary_ne_zero (hd ▸ hb₁)
      exact ⟨a, _, hσne.2 ⟨0, mem_range.2 hN, ha⟩⟩)
  -- the sink is a sector that sees one sign
  refine hsigns o₀ ⟨decide (η = 1), fun o' p t hs ht => ?_⟩
  have hmemZ : o' ∈ Z := by
    clear ht
    induction hs with
    | refl => exact ho₀
    | @tail a b' _ hab ih =>
      obtain ⟨q, hq, rfl⟩ := hab
      by_contra hout'
      have := (hZ a ih q).2 hout'
      obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero (this.trans_ne (by omega))
      exact hq ⟨x, (crossing_ne_zero_iff _ _ _).1 hx⟩
  have hd := hδeq ht
  have hne := (crossing_ne_zero_iff (τ := b.τ) t o' p).2 ht
  rw [crossing, if_pos ht] at hd hne
  have := (hZ o' hmemZ p).2 fun hmem => hne ((hd.symm.trans ((hZ o' hmemZ p).1 hmem)))
  rw [this] at hd
  rcases hη with rfl | rfl <;>
    cases hbool : (o'.side p == (sq t).negSide (b.τ t)) <;> simp [hbool] at hd ⊢

end FloerLinks.Detection
