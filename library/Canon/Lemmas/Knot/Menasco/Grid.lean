/-
Flat planes in the cover of the square complex of a link diagram: labels and switches.
-/
import Canon.Lemmas.Knot.Menasco.SquareCover
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Relation
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Planes of squares over a link diagram

In the square complex of an alternating diagram the corners at either vertex are the arcs of the
diagram, so that every corner has a mate at the other vertex between the same two edges, and a
square is a crossing.  A plane of squares in the universal cover is given by the corner at the
lower left of each square.  A vertex of the plane is facial when two opposite squares at it are
one crossing; this can happen in two ways.  If two neighbouring vertices are facial in different
ways, the regions of one colour are all bigons.

## Main definitions

* `Knot.Menasco.ArcData`: a square complex with the pairing of the corners at its two vertices,
  the walks round the regions, and the separation by closed curves through four regions;
* `Knot.Menasco.Grid`: a plane of squares.

## Main results

* `Knot.Menasco.Grid.necklace_of_switch`: two neighbouring vertices that are facial in different
  ways make all regions of one colour bigons.
-/

namespace Knot.Menasco

variable {H V K : Type*}

/-- A closed curve through the regions `a`, `b`, `a'`, `b'` has two sides: `s` is constant on a
crossing and changes along an arc just when the arc is crossed by the curve. -/
structure IsSideFunction (S : SquareData H V K) (mate : K → K) (a a' : H) (b b' : V)
    (s : K → Bool) : Prop where
  apply_nb : ∀ k, s (S.nb k) = s k
  apply_nw : ∀ k, s (S.nw k) = s k
  apply_mate : ∀ k, s (mate k) = s k ↔ ¬((S.wh k = a ∨ S.wh k = a') ∧ (S.bl k = b ∨ S.bl k = b'))

/-- The square complex of a connected prime alternating diagram on the sphere. -/
structure ArcData (H V K : Type*) extends SquareData H V K where
  /-- The corner at the other vertex between the same edges: the other end of the arc. -/
  mate : K → K
  mate_mate : ∀ k, mate (mate k) = k
  side_mate : ∀ k, side (mate k) = !side k
  wh_mate : ∀ k, wh (mate k) = wh k
  bl_mate : ∀ k, bl (mate k) = bl k
  /-- The crossings are not nugatory. -/
  wh_nb_ne : ∀ k, wh (nb k) ≠ wh k
  /-- The crossings are not nugatory. -/
  bl_nw_ne : ∀ k, bl (nw k) ≠ bl k
  /-- The corners at a white region form one walk. -/
  walk_wh : ∀ k k', wh k = wh k' → Relation.ReflTransGen (fun x y => y = nw x ∨ y = mate x) k k'
  /-- The corners at a black region form one walk. -/
  walk_bl : ∀ k k', bl k = bl k' → Relation.ReflTransGen (fun x y => y = nb x ∨ y = mate x) k k'
  /-- The diagram is connected. -/
  walk : ∀ k k', Relation.ReflTransGen (fun x y => y = nb x ∨ y = nw x ∨ y = mate x) k k'
  /-- A closed curve through four regions separates. -/
  exists_side : ∀ c₁ c₂ c₃ c₄, wh c₁ = wh c₄ → wh c₂ = wh c₃ → bl c₁ = bl c₂ → bl c₃ = bl c₄ →
    wh c₁ ≠ wh c₂ → bl c₁ ≠ bl c₃ →
    ∃ s, IsSideFunction toSquareData mate (wh c₁) (wh c₂) (bl c₁) (bl c₃) s

namespace ArcData

variable (S : ArcData H V K)

/-- Exchange of the two colours. -/
def transpose : ArcData V H K where
  side := S.side
  wh := S.bl
  bl := S.wh
  nb := S.nw
  nw := S.nb
  nb_nb := S.nw_nw
  nw_nw := S.nb_nb
  nb_nw k := (S.nb_nw k).symm
  bl_nb := S.wh_nw
  wh_nw := S.bl_nb
  side_nb := S.side_nw
  side_nw := S.side_nb
  ext k k' h h' h'' := S.ext k k' h h'' h'
  mate := S.mate
  mate_mate := S.mate_mate
  side_mate := S.side_mate
  wh_mate := S.bl_mate
  bl_mate := S.wh_mate
  wh_nb_ne := S.bl_nw_ne
  bl_nw_ne := S.wh_nb_ne
  walk_wh := S.walk_bl
  walk_bl := S.walk_wh
  walk k k' := Relation.ReflTransGen.mono (fun _ _ h => or_left_comm.1 h) _ _ (S.walk k k')
  exists_side c₁ c₂ c₃ c₄ h14 h23 h12 h34 ha hb := by
    obtain ⟨s, h⟩ := S.exists_side c₁ c₄ c₃ c₂ h12 h34.symm h14 h23.symm
      (fun e => hb (e.trans h34.symm)) (fun e => ha (e.trans h23.symm))
    exact ⟨s, h.apply_nw, h.apply_nb, fun k => (h.apply_mate k).trans (not_congr ⟨fun e =>
      ⟨e.2.imp id (·.trans h23.symm), e.1.imp id (·.trans h34.symm)⟩, fun e =>
      ⟨e.2.imp id (·.trans h34), e.1.imp id (·.trans h23)⟩⟩)⟩

/-- All black regions are bigons. -/
def BlackBigons : Prop := ∀ k, S.mate (S.nb k) = S.nb (S.mate k)

/-- The regions of one colour are all bigons. -/
def IsNecklace : Prop := S.BlackBigons ∨ S.transpose.BlackBigons

theorem IsNecklace.of_transpose (h : S.transpose.IsNecklace) : S.IsNecklace :=
  h.symm

/-- A statement that is passed on along the walks round a black region holds on the region. -/
theorem forall_of_bl {p : K → Prop} {k₀ : K} (h₀ : p k₀)
    (h : ∀ k, S.bl k = S.bl k₀ → p k → p (S.nb k) ∧ p (S.mate k)) {k : K}
    (hk : S.bl k = S.bl k₀) : p k := by
  have key : ∀ k', Relation.ReflTransGen (fun x y => y = S.nb x ∨ y = S.mate x) k₀ k' →
      S.bl k' = S.bl k₀ ∧ p k' := by
    intro k' hr
    induction hr with
    | refl => exact ⟨rfl, h₀⟩
    | tail _ e ih =>
      rcases e with rfl | rfl
      · exact ⟨(S.bl_nb _).trans ih.1, (h _ ih.1 ih.2).1⟩
      · exact ⟨(S.bl_mate _).trans ih.1, (h _ ih.1 ih.2).2⟩
  exact (key k (S.walk_bl k₀ k hk.symm)).2

/-- A chain of bigons that closes up is the whole diagram. -/
theorem blackBigons_of_chain [Finite K] {A : K}
    (h : ∀ n : ℕ, S.nb ((fun c => S.mate (S.nb (S.nw c)))^[n + 1] A) =
      S.mate (S.nw ((fun c => S.mate (S.nb (S.nw c)))^[n] A))) : S.BlackBigons := by
  set f : K → K := fun c => S.mate (S.nb (S.nw c))
  have hf : Function.Injective f := fun x y e => by
    have := congrArg (fun c => S.nw (S.nb (S.mate c))) e
    simpa [f, S.mate_mate, S.nb_nb, S.nw_nw] using this
  obtain ⟨m, hm, hA⟩ : ∃ m, 0 < m ∧ f^[m] A = A := by
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => f^[n] A
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm e.symm (by omega)
    refine ⟨j - i, by omega, ?_⟩
    have e' : f^[i] (f^[j - i] A) = f^[i] A := by
      rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
      exact e.symm
    exact hf.iterate i e'
  have hsucc : ∀ n, f^[n + 1] A = S.mate (S.nb (S.nw (f^[n] A))) := fun n =>
    Function.iterate_succ_apply' f n A
  have hpred : ∀ n, ∃ j, f^[j + 1] A = f^[n] A := fun n =>
    ⟨n + (m - 1), by rw [show n + (m - 1) + 1 = n + m by omega, Function.iterate_add_apply, hA]⟩
  -- the corners of the crossings of the chain
  have key : ∀ c, ∃ n, c = f^[n] A ∨ c = S.nb (f^[n] A) ∨ c = S.nw (f^[n] A) ∨
      c = S.nb (S.nw (f^[n] A)) := by
    intro c
    have hc := S.walk A c
    induction hc with
    | refl => exact ⟨0, .inl rfl⟩
    | tail _ e ih =>
      obtain ⟨n, hn⟩ := ih
      rcases e with rfl | rfl | rfl
      · refine ⟨n, ?_⟩
        rcases hn with rfl | rfl | rfl | rfl <;> simp [S.nb_nb]
      · refine ⟨n, ?_⟩
        rcases hn with rfl | rfl | rfl | rfl <;> simp [S.nw_nw, S.nb_nw]
      · obtain ⟨j, hj⟩ := hpred n
        rcases hn with rfl | rfl | rfl | rfl
        · exact ⟨j, .inr (.inr (.inr (by rw [← hj, hsucc, S.mate_mate])))⟩
        · exact ⟨j, .inr (.inr (.inl (by rw [← hj, h, S.mate_mate])))⟩
        · exact ⟨n + 1, .inr (.inl (h n).symm)⟩
        · exact ⟨n + 1, .inl (hsucc n).symm⟩
  intro c
  obtain ⟨n, hn⟩ := key c
  obtain ⟨j, hj⟩ := hpred n
  rcases hn with rfl | rfl | rfl | rfl
  · rw [← hj, h, S.mate_mate, hsucc, S.mate_mate, S.nb_nb]
  · rw [S.nb_nb, ← hj, h, S.mate_mate, hsucc, S.mate_mate]
  · rw [← h, S.nb_nb]
    exact (hsucc n).symm
  · rw [S.nb_nb, ← h, hsucc]

variable {S} {a a' : H} {b b' : V} {s : K → Bool}
  (hs : IsSideFunction S.toSquareData S.mate a a' b b' s)
include hs

/-- A black region that the curve misses lies on one side. -/
theorem side_eq_of_bl {k k' : K} (h : S.bl k' = S.bl k) (hb : S.bl k ≠ b) (hb' : S.bl k ≠ b') :
    s k' = s k :=
  S.forall_of_bl (p := fun c => s c = s k) rfl (fun c hc e =>
    ⟨(hs.apply_nb c).trans e, ((hs.apply_mate c).2 fun he => by
      rw [hc] at he
      exact he.2.elim hb hb').trans e⟩) h

/-- A white region that the curve misses lies on one side. -/
theorem side_eq_of_wh {k k' : K} (h : S.wh k' = S.wh k) (ha : S.wh k ≠ a) (ha' : S.wh k ≠ a') :
    s k' = s k :=
  side_eq_of_bl (S := S.transpose) (a := b) (a' := b') (b := a) (b' := a')
    ⟨hs.apply_nw, hs.apply_nb, fun c => (hs.apply_mate c).trans (not_congr and_comm)⟩ h ha ha'

/-- Across an arc that the curve crosses the side changes. -/
theorem side_mate_eq_not {k : K} (hw : S.wh k = a ∨ S.wh k = a') (hb : S.bl k = b ∨ S.bl k = b') :
    s (S.mate k) = !s k :=
  Bool.eq_not_iff.2 fun e => (hs.apply_mate k).1 e ⟨hw, hb⟩

/-- Two corners at one vertex where the curve passes through a black region lie on different
sides. -/
theorem side_eq_not_of_bl [Finite K] {c c' : K} (hsd : S.side c' = S.side c)
    (hbl : S.bl c' = S.bl c) (hb : S.bl c = b ∨ S.bl c = b') (hw : S.wh c = a)
    (hw' : S.wh c' = a') : s c' = !s c := by
  by_contra hne
  have he : s c' = s c := by simpa using hne
  -- along the walk from `c` no crossed arc can be met
  let f : K → K := fun k => S.mate (S.nb k)
  have hf : Function.Injective f := fun x y e => by
    have := congrArg (fun k => S.nb (S.mate k)) e
    simpa [f, S.mate_mate, S.nb_nb] using this
  have hbm : ∀ k, S.bl (f k) = S.bl k := fun k => (S.bl_mate _).trans (S.bl_nb k)
  have hsm : ∀ k, S.side (f k) = S.side k := fun k => by
    simp only [f, S.side_mate, S.side_nb, Bool.not_not]
  have hcross : ∀ k, S.bl k = S.bl c → S.side k = (!S.side c) → s k = s c →
      ¬((S.wh k = a ∨ S.wh k = a') ∧ (S.bl k = b ∨ S.bl k = b')) := by
    rintro k hkb hks hk ⟨h1 | h1, -⟩
    · have : k = S.mate c := S.ext _ _ (hks.trans (S.side_mate c).symm)
        (h1.trans (hw.symm.trans (S.wh_mate c).symm)) (hkb.trans (S.bl_mate c).symm)
      rw [this, side_mate_eq_not hs (.inl hw) hb] at hk
      exact Bool.not_ne_self _ hk
    · have : k = S.mate c' := S.ext _ _ (hks.trans (by rw [S.side_mate, hsd]))
        (h1.trans (hw'.symm.trans (S.wh_mate c').symm))
        (hkb.trans (hbl.symm.trans (S.bl_mate c').symm))
      rw [this, side_mate_eq_not hs (.inr hw') (hbl ▸ hb), he] at hk
      exact Bool.not_ne_self _ hk
  have hrun : ∀ n, S.bl (f^[n] c) = S.bl c ∧ S.side (f^[n] c) = S.side c ∧ s (f^[n] c) = s c := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih =>
      obtain ⟨e1, e2, e3⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨(hbm _).trans e1, (hsm _).trans e2, ?_⟩
      exact ((hs.apply_mate _).2 (hcross _ ((S.bl_nb _).trans e1) (by rw [S.side_nb, e2])
        ((hs.apply_nb _).trans e3))).trans ((hs.apply_nb _).trans e3)
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => f^[n] c
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm e.symm (by omega)
  have e' : f^[i] (f^[j - i] c) = f^[i] c := by
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact e.symm
  have hret := hf.iterate i e'
  rw [show j - i = (j - i - 1) + 1 by omega, Function.iterate_succ_apply'] at hret
  obtain ⟨e1, e2, e3⟩ := hrun (j - i - 1)
  have hk : S.nb (f^[j - i - 1] c) = S.mate c :=
    (S.mate_mate _).symm.trans (congrArg S.mate hret)
  refine hcross _ ((S.bl_nb _).trans e1) (by rw [S.side_nb, e2]) ((hs.apply_nb _).trans e3) ?_
  rw [hk, S.wh_mate, S.bl_mate]
  exact ⟨.inl hw, hb⟩

/-- Two corners at one vertex where the curve passes through a white region lie on different
sides. -/
theorem side_eq_not_of_wh [Finite K] {c c' : K} (hsd : S.side c' = S.side c)
    (hwh : S.wh c' = S.wh c) (hw : S.wh c = a ∨ S.wh c = a') (hb : S.bl c = b)
    (hb' : S.bl c' = b') : s c' = !s c :=
  side_eq_not_of_bl (S := S.transpose) (a := b) (a' := b') (b := a) (b' := a')
    ⟨hs.apply_nw, hs.apply_nb, fun k => (hs.apply_mate k).trans (not_congr and_comm)⟩ hsd hwh hw
    hb hb'

/-- If the curve enters and leaves a black region at one crossing, the other corners of the
region lie on the other side of this crossing. -/
theorem side_of_turn_bl {c k : K} (hb : S.bl c = b ∨ S.bl c = b')
    (hw : S.wh c = a ∨ S.wh c = a') (hw' : S.wh (S.nb c) = a ∨ S.wh (S.nb c) = a')
    (hk : S.bl k = S.bl c) (ha : S.wh k ≠ a) (ha' : S.wh k ≠ a') : s k = !s c := by
  have key : ∀ x, S.bl x = S.bl c → s x = (!s c) ∨ x = c ∨ x = S.nb c := by
    intro x hx
    refine S.forall_of_bl (k₀ := c) (p := fun x => s x = (!s c) ∨ x = c ∨ x = S.nb c)
      (.inr (.inl rfl)) (fun x hxb hx => ?_) hx
    refine ⟨?_, ?_⟩
    · rcases hx with h | rfl | rfl
      · exact .inl ((hs.apply_nb x).trans h)
      · exact .inr (.inr rfl)
      · exact .inr (.inl (S.nb_nb c))
    · rcases hx with h | rfl | rfl
      · by_cases hsp : (S.wh x = a ∨ S.wh x = a') ∧ (S.bl x = b ∨ S.bl x = b')
        · -- a crossed arc of the region is one of the two at the crossing of `c`
          have h2 : S.wh x = S.wh c ∨ S.wh x = S.wh (S.nb c) := by
            have hne := S.wh_nb_ne c
            rcases hw with e | e <;> rcases hw' with e' | e' <;> rcases hsp.1 with e'' | e'' <;>
              simp_all
          rcases Bool.eq_false_or_eq_true (S.side x == S.side c) with hxc | hxc <;>
            rcases h2 with h2 | h2 <;> simp only [beq_iff_eq, beq_eq_false_iff_ne] at hxc
          · exact absurd ((congrArg s (S.ext x c hxc h2 hxb)).symm.trans h).symm
              (Bool.not_ne_self _)
          · right; right
            exact S.ext _ _ (by rw [S.side_mate, S.side_nb, hxc]) ((S.wh_mate x).trans h2)
              ((S.bl_mate x).trans (hxb.trans (S.bl_nb c).symm))
          · right; left
            exact S.ext _ _ (by rw [S.side_mate, Bool.eq_not_iff.2 hxc, Bool.not_not])
              ((S.wh_mate x).trans h2) ((S.bl_mate x).trans hxb)
          · have : x = S.nb c := S.ext _ _ (by rw [S.side_nb, Bool.eq_not_iff.2 hxc]) h2
              (hxb.trans (S.bl_nb c).symm)
            rw [this, hs.apply_nb] at h
            exact absurd h.symm (Bool.not_ne_self _)
        · exact .inl (((hs.apply_mate x).2 hsp).trans h)
      · exact .inl (side_mate_eq_not hs hw hb)
      · exact .inl (by rw [side_mate_eq_not hs hw' ((S.bl_nb c).symm ▸ hb), hs.apply_nb])
  rcases key k hk with h | rfl | rfl
  · exact h
  · exact (hw.elim ha ha').elim
  · exact (hw'.elim ha ha').elim

/-- If the curve enters and leaves a white region at one crossing, the other corners of the
region lie on the other side of this crossing. -/
theorem side_of_turn_wh {c k : K} (hw : S.wh c = a ∨ S.wh c = a')
    (hb : S.bl c = b ∨ S.bl c = b') (hb' : S.bl (S.nw c) = b ∨ S.bl (S.nw c) = b')
    (hk : S.wh k = S.wh c) (h : S.bl k ≠ b) (h' : S.bl k ≠ b') : s k = !s c :=
  side_of_turn_bl (S := S.transpose) (a := b) (a' := b') (b := a) (b' := a')
    ⟨hs.apply_nw, hs.apply_nb, fun x => (hs.apply_mate x).trans (not_congr and_comm)⟩ hw hb hb' hk
    h h'

end ArcData

/-- A plane of squares in the universal cover: `sq i j` is the corner at the lower left of the
square at `(i, j)`, white edges being horizontal. -/
structure Grid (S : ArcData H V K) where
  /-- The corners at the lower left. -/
  sq : ℤ → ℤ → K
  side_right : ∀ i j, S.side (sq (i + 1) j) = !S.side (sq i j)
  side_up : ∀ i j, S.side (sq i (j + 1)) = !S.side (sq i j)
  bl_right : ∀ i j, S.bl (sq (i + 1) j) = S.bl (S.nw (sq i j))
  wh_up : ∀ i j, S.wh (sq i (j + 1)) = S.wh (S.nb (sq i j))
  wh_ne : ∀ i j, S.wh (sq (i + 1) j) ≠ S.wh (sq i j)
  bl_ne : ∀ i j, S.bl (sq i (j + 1)) ≠ S.bl (sq i j)

namespace Grid

variable {S : ArcData H V K} (G : Grid S)

@[ext]
theorem ext' {G' : Grid S} (h : ∀ i j, G.sq i j = G'.sq i j) : G = G' := by
  obtain ⟨sq⟩ := G
  obtain ⟨sq'⟩ := G'
  obtain rfl : sq = sq' := funext₂ h
  rfl

/-- The plane seen from another vertex. -/
def shift (x y : ℤ) : Grid S where
  sq i j := G.sq (i + x) (j + y)
  side_right i j := by rw [add_right_comm]; exact G.side_right _ _
  side_up i j := by rw [add_right_comm j]; exact G.side_up _ _
  bl_right i j := by rw [add_right_comm]; exact G.bl_right _ _
  wh_up i j := by rw [add_right_comm j]; exact G.wh_up _ _
  wh_ne i j := by rw [add_right_comm]; exact G.wh_ne _ _
  bl_ne i j := by rw [add_right_comm j]; exact G.bl_ne _ _

/-- The plane with the two directions exchanged. -/
def transpose : Grid S.transpose where
  sq i j := G.sq j i
  side_right i j := G.side_up j i
  side_up i j := G.side_right j i
  bl_right i j := G.wh_up j i
  wh_up i j := G.bl_right j i
  wh_ne i j := G.bl_ne j i
  bl_ne i j := G.wh_ne j i

/-- The plane reflected in a vertical line. -/
def mirror : Grid S where
  sq i j := S.nw (G.sq (-i - 1) j)
  side_right i j := by
    have h := G.side_right (-(i + 1) - 1) j
    rw [show -(i + 1) - 1 + 1 = -i - 1 by ring] at h
    simp [S.side_nw, h]
  side_up i j := by simp [S.side_nw, G.side_up]
  bl_right i j := by
    have h := G.bl_right (-(i + 1) - 1) j
    rw [show -(i + 1) - 1 + 1 = -i - 1 by ring] at h
    rw [S.nw_nw, h]
  wh_up i j := by
    rw [S.wh_nw, G.wh_up, S.nb_nw, S.wh_nw]
  wh_ne i j := by
    have h := G.wh_ne (-(i + 1) - 1) j
    rw [show -(i + 1) - 1 + 1 = -i - 1 by ring] at h
    rw [S.wh_nw, S.wh_nw]
    exact h.symm
  bl_ne i j := by
    rw [← G.bl_right, ← G.bl_right]
    exact G.bl_ne _ _

@[simp] theorem shift_sq (x y i j : ℤ) : (G.shift x y).sq i j = G.sq (i + x) (j + y) := rfl

@[simp] theorem transpose_sq (i j : ℤ) : G.transpose.sq i j = G.sq j i := rfl

@[simp] theorem mirror_sq (i j : ℤ) : G.mirror.sq i j = S.nw (G.sq (-i - 1) j) := rfl

@[simp] theorem mirror_mirror : G.mirror.mirror = G := by
  ext i j
  simp [S.nw_nw]

/-- The squares at the upper right and lower left of a vertex are one crossing. -/
def IsNE (i j : ℤ) : Prop := G.sq (i - 1) (j - 1) = G.sq i j

/-- The squares at the upper left and lower right of a vertex are one crossing. -/
def IsNW (i j : ℤ) : Prop := G.sq (i - 1) j = G.sq i (j - 1)

theorem isNE_mirror {i j : ℤ} : G.mirror.IsNE i j ↔ G.IsNW (-i) j := by
  simp only [IsNE, IsNW, mirror_sq, (show -(i - 1) - 1 = -i by ring)]
  exact ⟨fun h => by simpa [S.nw_nw] using (congrArg S.nw h).symm,
    fun h => (congrArg S.nw h).symm⟩

theorem isNW_mirror {i j : ℤ} : G.mirror.IsNW i j ↔ G.IsNE (-i) j := by
  simp only [IsNE, IsNW, mirror_sq, (show -(i - 1) - 1 = -i by ring)]
  exact ⟨fun h => by simpa [S.nw_nw] using (congrArg S.nw h).symm,
    fun h => (congrArg S.nw h).symm⟩

theorem isNW_transpose {i j : ℤ} : G.transpose.IsNW i j ↔ G.IsNW j i :=
  ⟨Eq.symm, Eq.symm⟩

theorem isNE_shift {x y i j : ℤ} : (G.shift x y).IsNE i j ↔ G.IsNE (i + x) (j + y) := by
  simp [IsNE, sub_add_eq_add_sub]

theorem isNW_shift {x y i j : ℤ} : (G.shift x y).IsNW i j ↔ G.IsNW (i + x) (j + y) := by
  simp [IsNW, sub_add_eq_add_sub]

variable [Finite K]

/-- Facial vertices one above the other, facial in different ways, make the black regions
bigons. -/
theorem blackBigons_of_switch (h₀ : G.IsNW 0 0) (h₁ : G.IsNE 0 1) : S.BlackBigons := by
  let f : K → K := fun c => S.mate (S.nb (S.nw c))
  -- one step to the right
  have step : ∀ n : ℤ, G.IsNW n 0 → G.IsNE n 1 →
      (G.IsNW (n + 1) 0 ∧ G.IsNE (n + 1) 1) ∧ G.sq n 0 = f (G.sq (n - 1) 0) ∧
        S.nb (G.sq n 0) = S.mate (S.nw (G.sq (n - 1) 0)) := by
    intro n hW hE
    simp only [IsNW, zero_sub] at hW
    simp only [IsNE, sub_self] at hE
    set A := G.sq (n - 1) 0
    set B := G.sq n 0
    have hkB : S.bl B = S.bl (S.nw A) := by
      simpa [A, B] using G.bl_right (n - 1) 0
    have hwB : S.wh B = S.wh (S.nb A) := by
      rw [hW]; simpa [B] using G.wh_up n (-1)
    have hsB : S.side B = !S.side A := by
      simpa [A, B] using G.side_right (n - 1) 0
    have eB : B = f A := S.ext _ _ (by simp [f, S.side_mate, S.side_nb, S.side_nw, hsB])
      (by simp [f, S.wh_mate, S.nb_nw, S.wh_nw, hwB])
      (by simp [f, S.bl_mate, S.bl_nb, hkB])
    have hwB' : S.wh (S.nb B) = S.wh A := by
      rw [← G.wh_up n 0, zero_add, ← hE]
    have eB' : S.nb B = S.mate (S.nw A) := S.ext _ _
      (by simp [S.side_nb, S.side_mate, S.side_nw, hsB])
      (by simp [S.wh_mate, S.wh_nw, hwB']) (by simp [S.bl_nb, S.bl_mate, hkB])
    -- the bigon has no further white neighbours
    have hnbrs : ∀ c, S.bl c = S.bl (S.nw A) → S.wh c = S.wh A ∨ S.wh c = S.wh (S.nb A) := by
      intro c hc
      have : c = S.nw A ∨ c = S.nb (S.nw A) ∨ c = B ∨ c = S.nb B := by
        refine S.forall_of_bl (k₀ := S.nw A)
          (p := fun c => c = S.nw A ∨ c = S.nb (S.nw A) ∨ c = B ∨ c = S.nb B) (.inl rfl)
          (fun c _ h => ?_) hc
        rcases h with rfl | rfl | rfl | rfl
        · exact ⟨.inr (.inl rfl), .inr (.inr (.inr eB'.symm))⟩
        · exact ⟨.inl (S.nb_nb _), .inr (.inr (.inl eB.symm))⟩
        · exact ⟨.inr (.inr (.inr rfl)), .inr (.inl (by rw [eB, S.mate_mate]))⟩
        · exact ⟨.inr (.inr (.inl (S.nb_nb _))), .inl (by rw [eB', S.mate_mate])⟩
      rcases this with rfl | rfl | rfl | rfl <;>
        simp [S.wh_nw, S.nb_nw, hwB, hwB']
    refine ⟨⟨?_, ?_⟩, eB, eB'⟩
    · have hb : S.bl (S.nb (G.sq (n + 1) (-1))) = S.bl (S.nw A) := by
        rw [S.bl_nb, G.bl_right, ← hW]
      have hw : S.wh (S.nb (G.sq (n + 1) (-1))) = S.wh A := by
        refine (hnbrs _ hb).resolve_right fun h => ?_
        rw [← G.wh_up (n + 1) (-1), ← hwB] at h
        exact G.wh_ne n 0 (by simpa [B] using h)
      have : S.nb (G.sq (n + 1) (-1)) = S.nb B := S.ext _ _
        (by rw [S.side_nb, S.side_nb, G.side_right, ← hW, hsB])
        (hw.trans hwB'.symm) (hb.trans (by rw [S.bl_nb, hkB]))
      simpa [IsNW, B, S.nb_nb] using (congrArg S.nb this).symm
    · have hb : S.bl (G.sq (n + 1) 1) = S.bl (S.nw A) := by
        rw [G.bl_right, ← hE]
      have hw : S.wh (G.sq (n + 1) 1) = S.wh (S.nb A) := by
        refine (hnbrs _ hb).resolve_left fun h => ?_
        rw [show A = G.sq n 1 from hE] at h
        exact G.wh_ne n 1 h
      have : G.sq (n + 1) 1 = B := S.ext _ _ (by rw [G.side_right, ← hE, hsB])
        (hw.trans hwB.symm) (hb.trans hkB.symm)
      simpa [IsNE] using this.symm
  have hchain : ∀ n : ℕ, G.IsNW n 0 ∧ G.IsNE n 1 ∧ G.sq (n - 1) 0 = f^[n] (G.sq (-1) 0) := by
    intro n
    induction n with
    | zero => exact ⟨h₀, h₁, rfl⟩
    | succ n ih =>
      obtain ⟨⟨h, h'⟩, e, -⟩ := step n ih.1 ih.2.1
      refine ⟨by simpa using h, by simpa using h', ?_⟩
      rw [Function.iterate_succ_apply', ← ih.2.2, ← e]
      congr 1
      push_cast
      ring
  refine S.blackBigons_of_chain (A := G.sq (-1) 0) fun n => ?_
  obtain ⟨h, h', e⟩ := hchain n
  obtain ⟨-, e1, e2⟩ := step n h h'
  show S.nb (f^[n + 1] _) = S.mate (S.nw (f^[n] _))
  rw [Function.iterate_succ_apply', ← e, ← e1, e2]

/-- Two facial vertices one above the other, facial in different ways, make the black regions
bigons. -/
theorem blackBigons_of_vertical {i j : ℤ} (h : G.IsNW i j)
    (h' : G.IsNE i (j + 1) ∨ G.IsNE i (j - 1)) : S.BlackBigons := by
  rcases h' with h' | h'
  · exact (G.shift i j).blackBigons_of_switch (by rw [isNW_shift]; simpa using h)
      (by rw [isNE_shift, zero_add, add_comm]; exact h')
  · refine (G.shift i (j - 1)).mirror.blackBigons_of_switch ?_ ?_
    · rw [isNW_mirror, isNE_shift]; simpa using h'
    · rw [isNE_mirror, isNW_shift]; simpa using h

/-- Two neighbouring vertices that are facial in different ways make the regions of one colour
bigons. -/
theorem necklace_of_switch {i j : ℤ} (h : G.IsNW i j) :
    (G.IsNE i (j + 1) ∨ G.IsNE i (j - 1) ∨ G.IsNE (i + 1) j ∨ G.IsNE (i - 1) j) →
      S.IsNecklace := by
  rintro (h' | h' | h' | h')
  · exact .inl (G.blackBigons_of_vertical h (.inl h'))
  · exact .inl (G.blackBigons_of_vertical h (.inr h'))
  · exact .inr (G.transpose.blackBigons_of_vertical (G.isNW_transpose.2 h) (.inl h'))
  · exact .inr (G.transpose.blackBigons_of_vertical (G.isNW_transpose.2 h) (.inr h'))

end Grid

end Knot.Menasco
