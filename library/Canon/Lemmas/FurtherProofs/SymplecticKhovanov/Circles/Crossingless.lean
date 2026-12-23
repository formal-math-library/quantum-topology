/-
The cohomology of two crossingless matchings.
-/
import Mathlib.LinearAlgebra.Basis.Basic
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.Extension
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.SmallCircles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.Transport
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.CrossingRank

/-!
# Crossingless matchings

The cohomology of two crossingless matchings has a basis of labellings of the circles that they
form, and the dots act on it by changing labels.

## Main results

* `SeidelSmith.ArcCalculus.Dots.hasCircles_arcs`
-/

open SymplecticKhovanov.ArcWord

namespace SymplecticKhovanov.ArcWord

variable {i j k m : ℕ} {u v t : List ℕ}

theorem circles_congr {u' v' : List ℕ} (hu : partner u = partner u') (hv : partner v = partner v') :
    circles m u v = circles m u' v' := by
  unfold circles
  rw [hu, hv]

/-- A function that agrees at the ends of every arc is constant on the circles. -/
theorem eq_of_circles {α : Type*} {f : ℕ → α} (hu : ∀ x, f (partner u x) = f x)
    (hv : ∀ x, f (partner v x) = f x) {x y : Fin (2 * m)} (h : circles m u v x y) : f x = f y := by
  induction h with
  | rel x y h =>
    rcases h with h | h
    · rw [← h, hu]
    · rw [← h, hv]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The two ends of an arc are exchanged. -/
theorem cup_eq_or_iff (i : ℕ) (a : ℕ → ℕ) (x : ℕ) :
    cup i a x = i ∨ cup i a x = i + 1 ↔ x = i ∨ x = i + 1 := by
  by_cases h1 : x = i
  · subst h1
    simp [cup_self]
  by_cases h2 : x = i + 1
  · subst h2
    simp [cup_succ_self]
  rw [cup, if_neg h1, if_neg h2]
  unfold skip
  split_ifs <;> omega

theorem circles_comm : circles m u v = circles m v u := by
  unfold circles
  congr 1
  funext x y
  exact propext or_comm

/-- Small circles at the left end and an arc on their right. -/
theorem partner_replicate_append (k j : ℕ) (w : List ℕ) :
    partner (List.replicate k 0 ++ j :: w) =
      partner ((j + 2 * k) :: (List.replicate k 0 ++ w)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change cup 0 (partner (List.replicate k 0 ++ j :: w)) = _
    rw [ih]
    exact cup_cup (Nat.zero_le _) _

theorem partner_append_congr (t : List ℕ) (h : partner u = partner v) :
    partner (t ++ u) = partner (t ++ v) := by
  induction t with
  | nil => exact h
  | cons i t ih => exact congrArg (cup i) ih

theorem partner_replicate_cons (k : ℕ) {w : List ℕ} (h : partner u = partner (j :: w)) :
    partner (List.replicate k 0 ++ u) =
      partner ((j + 2 * k) :: (List.replicate k 0 ++ w)) :=
  (partner_append_congr _ h).trans (partner_replicate_append k j w)

theorem partner_replicate_map (k : ℕ) (t w : List ℕ) :
    partner (List.replicate k 0 ++ (t ++ w)) =
      partner (t.map (· + 2 * k) ++ (List.replicate k 0 ++ w)) := by
  induction t with
  | nil => rfl
  | cons j t ih =>
    rw [List.cons_append, partner_replicate_append]
    exact congrArg (cup (j + 2 * k)) ih

theorem partner_replicate_block (k : ℕ) {w : List ℕ}
    (h : partner u = partner (t.map (· + 2) ++ (j + 1) :: w)) :
    partner (List.replicate k 0 ++ u) = partner ((t.map (· + 2 * k)).map (· + 2) ++
      (j + 2 * k + 1) :: (List.replicate k 0 ++ w)) := by
  rw [partner_append_congr _ h, partner_replicate_map,
    partner_append_congr _ (partner_replicate_append k (j + 1) w), Nat.add_right_comm j,
    List.map_map, List.map_map]
  congr 2
  exact List.map_congr_left fun x _ => Nat.add_right_comm x _ _

/-- The small circles. -/
theorem partner_replicate (k : ℕ) {x : ℕ} (hx : x < 2 * (k + 1)) :
    partner (List.replicate k 0 ++ [0]) x = if x % 2 = 0 then x + 1 else x - 1 := by
  induction k generalizing x with
  | zero =>
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    exacts [rfl, rfl]
  | succ k ih =>
    change cup 0 (partner (List.replicate k 0 ++ [0])) x = _
    obtain rfl | rfl | ⟨y, rfl⟩ : x = 0 ∨ x = 1 ∨ ∃ y, x = y + 2 := by
      obtain _ | _ | y := x
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨y, rfl⟩)]
    · rfl
    · rfl
    · have h := cup_skip 0 (partner (List.replicate k 0 ++ [0])) y
      rw [skip_of_le (Nat.zero_le _), skip_of_le (Nat.zero_le _), ih (by omega)] at h
      rw [h]
      split_ifs <;> omega

theorem partner_replicate_div (k x : ℕ) :
    partner (List.replicate k 0 ++ [0]) x / 2 = x / 2 := by
  induction k generalizing x with
  | zero =>
    change cup 0 id x / 2 = _
    unfold cup skip
    split_ifs <;> simp <;> omega
  | succ k ih =>
    change cup 0 (partner (List.replicate k 0 ++ [0])) x / 2 = _
    obtain _ | _ | y := x
    · rw [cup_self]
    · rw [cup_succ_self]
    · have h := cup_skip 0 (partner (List.replicate k 0 ++ [0])) y
      rw [skip_of_le (Nat.zero_le _), skip_of_le (Nat.zero_le _)] at h
      have h1 := ih y
      rw [h]
      omega

theorem circles_replicate (k : ℕ) (x y : Fin (2 * (k + 1))) :
    circles (k + 1) (List.replicate k 0 ++ [0]) (List.replicate k 0 ++ [0]) x y ↔
      x.val / 2 = y.val / 2 := by
  constructor
  · exact eq_of_circles (f := (· / 2)) (partner_replicate_div k) (partner_replicate_div k)
  · intro h
    by_cases h1 : x = y
    · exact h1 ▸ Setoid.refl' _ x
    · refine Relation.EqvGen.rel _ _ (.inl ?_)
      have h2 : x.val ≠ y := fun h2 => h1 (Fin.ext h2)
      rw [partner_replicate k x.2]
      split_ifs <;> omega

theorem fits_replicate (k : ℕ) (hu : Fits u) : Fits (List.replicate k 0 ++ u) := by
  induction k with
  | zero => exact hu
  | succ k ih => exact ⟨Nat.zero_le _, ih⟩

end SymplecticKhovanov.ArcWord

namespace SeidelSmith.ArcCalculus

variable {Obj V : Type*} {S : ArcCalculus Obj V} {F : Type} [Field F] {A : Obj} {i j k : ℕ}
  {u v t : List ℕ}

theorem arcs_append (u v : List ℕ) (A : Obj) : S.arcs (u ++ v) A = S.arcs u (S.arcs v A) :=
  List.foldr_append

theorem arcs_replicate_arcs (k : ℕ) (ht : IsBlock i t) (hi : i ≤ 2 * S.size A) :
    S.arcs (List.replicate k 0) (S.arcs t A) =
      S.arcs (t.map (· + 2 * k)) (S.arcs (List.replicate k 0) A) := by
  induction t with
  | nil => rfl
  | cons j t ih =>
    obtain ⟨h, h', ht⟩ := ht
    change S.arcs _ (S.cup j (S.arcs t A)) = S.cup (j + 2 * k) (S.arcs _ _)
    rw [S.arcs_replicate_cup (by simp; omega), ih ht]

/-- Small circles at the left end and an arc that encloses a block on their right. -/
theorem arcs_replicate_block (k : ℕ) (ht : IsBlock j t) (hj : j < 2 * S.size A) :
    S.arcs (List.replicate k 0) (S.arcs (t.map (· + 2)) (S.cup (j + 1) A)) =
      S.arcs ((t.map (· + 2 * k)).map (· + 2))
        (S.cup (j + 2 * k + 1) (S.arcs (List.replicate k 0) A)) := by
  rw [arcs_replicate_arcs k (ht.map_add 2) (by simp; omega), S.arcs_replicate_cup hj,
    Nat.add_right_comm j, List.map_map, List.map_map]
  congr 2
  funext x
  exact Nat.add_right_comm x _ _

end SeidelSmith.ArcCalculus

namespace SeidelSmith

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

variable {F : Type} [Field F]

/-- A space with a homogeneous basis whose degrees have one parity. -/
theorem DottedSpace.hasParity_of_basis {V : DottedSpace F} {ι : Type*}
    (z : Module.Basis ι F V.carrier) {d : ι → ℤ} (hz : ∀ i, z i ∈ V.part (d i)) {s : ℤ}
    (hd : ∀ i, Even (d i + s)) : V.HasParity s := fun k x hx hx0 => by
  by_contra hk
  refine hx0 ((V.isInternal.submodule_iSupIndep.disjoint_biSup (y := {j | Even (j + s)})
    hk).le_bot ⟨hx, ?_⟩)
  suffices h : ⨆ j ∈ {j | Even (j + s)}, V.part j = ⊤ by
    rw [h]
    trivial
  rw [eq_top_iff, ← z.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (d i) (Submodule.mem_iSup_of_mem (hd i) (hz i))

/-- Transport of the circles when they are the classes of a relation. -/
theorem DottedSpace.HasCircles.of_setoid {V W : DottedSpace F} {m m' : ℕ} {r : Setoid (Fin m)}
    {r' : Setoid (Fin m')} [Fintype (Quotient r)] [DecidableEq (Quotient r)]
    [Fintype (Quotient r')] [DecidableEq (Quotient r')] {g : ℕ → ℕ} {ε : ℕ → F}
    (hW : W.HasCircles (Quotient.mk r')) (h : V.IsSame (W.relabel g ε) 0) (hg : ∀ p < m, g p < m')
    (hgs : ∀ q : Fin m', ∃ p : Fin m, g p = q)
    (hr : ∀ x y, r x y ↔ r' ⟨g x, hg x x.2⟩ ⟨g y, hg y y.2⟩) {s : Fin m → F}
    (hs : ∀ x y, r x y → s x = s y) (hs' : ∀ x, s x = 1 ∨ s x = -1)
    (hε : ∀ p : Fin m, ε p = (-1) ^ (p + g p) * s p) : V.HasCircles (Quotient.mk r) := by
  refine HasCircles.of_isSame h hW hg Quotient.mk_surjective (fun c => ?_) (fun p q => ?_)
    (s := Quotient.lift s hs) (fun c => ?_) hε
  · obtain ⟨q, rfl⟩ := Quotient.mk_surjective c
    obtain ⟨p, hp⟩ := hgs q
    exact ⟨p, congrArg _ (Fin.ext hp)⟩
  · rw [Quotient.eq, Quotient.eq]
    exact hr p q
  · obtain ⟨q, rfl⟩ := Quotient.mk_surjective c
    exact hs' q

/-- The circles only depend on the relation. -/
theorem DottedSpace.HasCircles.congr {V : DottedSpace F} {m : ℕ} {r r' : Setoid (Fin m)}
    [Fintype (Quotient r)] [DecidableEq (Quotient r)] [Fintype (Quotient r')]
    [DecidableEq (Quotient r')] (hV : V.HasCircles (Quotient.mk r)) (h : r = r') :
    V.HasCircles (Quotient.mk r') := by
  subst h
  convert hV

namespace ArcCalculus

theorem collapseSign_eq (j l p : ℕ) : collapseSign F j p = (-1) ^ (p + collapse j l p) := by
  unfold collapseSign collapse
  split_ifs <;> first | omega | skip
  · exact (Odd.neg_one_pow ⟨j + l, by omega⟩).symm
  · exact (Even.neg_one_pow ⟨p, rfl⟩).symm
  · exact (Even.neg_one_pow ⟨j + l, by omega⟩).symm
  · exact (Even.neg_one_pow ⟨p - 1, by omega⟩).symm

variable {k m a : ℕ} {u v u' v' t : List ℕ}

/-- The circles of a snake, with small circles at the left end. -/
theorem hasCircles_of_collapse {V W : DottedSpace F} (ht : IsBlock a t) (hu1 : Fits (u' ++ [0]))
    (hv1 : Fits (v' ++ [0])) (ha : a + 1 ≤ 2 * (v'.length + 1)) (hu2 : m = u'.length)
    (hv2 : m = t.length + v'.length) (hu4 : partner (u ++ [0]) = partner (a :: (u' ++ [0])))
    (hv4 : partner (v ++ [0]) = partner (t.map (· + 2) ++ (a + 1) :: (v' ++ [0])))
    [Fintype (Quotient (circles (k + m + 1) (List.replicate k 0 ++ (u' ++ [0]))
      (List.replicate k 0 ++ (t ++ v' ++ [0]))))]
    [DecidableEq (Quotient (circles (k + m + 1) (List.replicate k 0 ++ (u' ++ [0]))
      (List.replicate k 0 ++ (t ++ v' ++ [0]))))]
    [Fintype (Quotient (circles (k + (m + 1) + 1) (List.replicate k 0 ++ (u ++ [0]))
      (List.replicate k 0 ++ (v ++ [0]))))]
    [DecidableEq (Quotient (circles (k + (m + 1) + 1) (List.replicate k 0 ++ (u ++ [0]))
      (List.replicate k 0 ++ (v ++ [0]))))]
    (hW : W.HasCircles (Quotient.mk (circles (k + m + 1) (List.replicate k 0 ++ (u' ++ [0]))
      (List.replicate k 0 ++ (t ++ v' ++ [0])))))
    (h : V.IsSame (W.relabel (collapse (a + 2 * k) t.length) (collapseSign F (a + 2 * k))) 0) :
    V.HasCircles (Quotient.mk (circles (k + (m + 1) + 1) (List.replicate k 0 ++ (u ++ [0]))
      (List.replicate k 0 ++ (v ++ [0])))) := by
  have hg : ∀ p < 2 * (k + m + 1 + 1), collapse (a + 2 * k) t.length p < 2 * (k + m + 1) :=
    fun p hp => by
      unfold collapse
      split_ifs <;> omega
  refine hW.of_setoid h hg (fun q => ?_) (fun x y => ?_) (s := 1) (fun _ _ _ => rfl)
    (fun _ => .inl rfl) fun p => ?_
  · refine ⟨⟨if q.val < a + 2 * k then q else q + 2, ?_⟩, ?_⟩
    · split_ifs <;> omega
    · unfold collapse
      simp only
      split_ifs <;> omega
  · rw [circles_congr (partner_replicate_cons k hu4) (partner_replicate_block k hv4),
      circles_congr (u := List.replicate k 0 ++ (u' ++ [0])) rfl
        (show _ = partner (t.map (· + 2 * k) ++ (List.replicate k 0 ++ (v' ++ [0]))) by
          rw [List.append_assoc, partner_replicate_map])]
    have h5 := circles_collapse (m := k + m + 1) (j := a + 2 * k)
      (u := List.replicate k 0 ++ (u' ++ [0])) (v := List.replicate k 0 ++ (v' ++ [0]))
      (ht.map_add (2 * k)) ⟨by simp; omega, fits_replicate k hu1⟩
      ⟨by simp; omega, fits_replicate k hv1⟩ (by simp; omega) (by simp; omega) x y
      (by simpa using hg)
    simpa using h5
  · rw [collapseSign_eq _ t.length, Pi.one_apply, mul_one]

end ArcCalculus

namespace ArcCalculus.Dots

variable {Obj V : Type*} {S : ArcCalculus Obj V} (D : S.Dots F) {k m i j : ℕ} {u v t : List ℕ}

/-- Small circles have cohomology of one parity. -/
theorem hasParity_smallCircles (c : ℕ) : (D.smallCircles c).HasParity (c + 1) := by
  induction c with
  | zero =>
    obtain ⟨z, h0, h1, -⟩ := D.exists_basis
    refine DottedSpace.hasParity_of_basis z (d := fun b => if b then 1 else -1) (fun b => ?_)
      fun b => ?_
    · cases b
      exacts [h0, h1]
    · cases b
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  | succ c ih =>
    rw [Nat.cast_succ]
    exact (D.isExtension_cup (by simp [D.size_arc]) rfl ih).1

/-- Small circles with words of arcs on their right. -/
theorem hasCircles_replicate (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : k + m + 1 = n) (hu : u.length = m)
    (hv : v.length = m) (hu' : Fits (u ++ [0])) (hv' : Fits (v ++ [0])) :
    ∀ [Fintype (Quotient (circles n (List.replicate k 0 ++ (u ++ [0]))
        (List.replicate k 0 ++ (v ++ [0]))))]
      [DecidableEq (Quotient (circles n (List.replicate k 0 ++ (u ++ [0]))
        (List.replicate k 0 ++ (v ++ [0]))))],
    (D.value (S.arcs (List.replicate k 0 ++ u) D.arc)
      (S.arcs (List.replicate k 0 ++ v) D.arc)).HasCircles
      (Quotient.mk (circles n (List.replicate k 0 ++ (u ++ [0]))
        (List.replicate k 0 ++ (v ++ [0])))) := by
  induction m generalizing k u v n with
  | zero =>
    intro _ _
    obtain rfl := List.length_eq_zero_iff.1 hu
    obtain rfl := List.length_eq_zero_iff.1 hv
    subst hn
    have h := DottedSpace.hasCircles_of_isExtension h2 (H := D.smallCircles) D.exists_basis
      (fun c i => D.dot_smallCircles c) (fun c i => D.exists_swap_smallCircles c)
      (fun c => (D.isExtension_cup (by simp [D.size_arc]) rfl (D.hasParity_smallCircles c)).2) k
    rw [List.append_nil]
    refine DottedSpace.HasCircles.of_isSame (V := D.smallCircles k) (g := id) (ε := 1) (s := 1)
      ⟨.refl F _, fun d x hx => by rw [add_zero]; exact hx, fun p x => (one_smul F _).symm⟩ h
      (fun p hp => hp) Quotient.mk_surjective (fun c => ⟨⟨2 * c.val, by omega⟩, Fin.ext (by simp)⟩)
      (fun p q => ?_) (fun _ => .inl rfl) fun p => ?_
    · rw [Quotient.eq, Fin.mk.injEq]
      exact circles_replicate k p q
    · rw [Pi.one_apply, Pi.one_apply, mul_one]
      exact (Even.neg_one_pow ⟨p, rfl⟩).symm
  | succ m ih =>
    intro _ _
    classical
    obtain ⟨a, ha, ha'⟩ := exists_first_arc hu' (by simp)
    obtain ⟨b, hb, hb'⟩ := exists_first_arc hv' (by simp)
    have hs := D.size_arc
    rcases lt_trichotomy a b with hab | rfl | hab
    · -- a snake
      obtain ⟨u', hu1, hu2, hu3, hu4⟩ := exists_arcs_eq_cup (S := S) D.size_arc D.cup_arc hu'
        (by rintro rfl; simp at hu) ha
      obtain ⟨t, v', ht, hv1, hv2, hv3, hv4⟩ := exists_arcs_eq_block (S := S) D.size_arc D.cup_arc
        hv' (hb' (a + 1) hab)
      obtain ⟨ha1, hu1⟩ := hu1
      obtain ⟨hb1, hv1⟩ := hv1
      simp only [List.length_append, List.length_cons, List.length_nil] at ha1 hb1
      subst hn
      rw [arcs_append, arcs_append, hu3, hv3, S.arcs_replicate_cup (by simp [hs]; omega),
        arcs_replicate_block k ht (by simp [hs]; omega)]
      have h3 := D.value_cup_arcs_left (A := S.arcs (List.replicate k 0) (S.arcs u' D.arc))
        (B := S.arcs (List.replicate k 0) (S.arcs v' D.arc)) (ht.map_add (2 * k))
        (by simp [hs]; omega) (by simp [hs]; omega)
      rw [← arcs_replicate_arcs k ht (by simp [hs]; omega), List.length_map] at h3
      have hf : Fits (t ++ v' ++ [0]) := by
        rw [List.append_assoc]
        exact fits_block ht hv1 (by simp; omega)
      have h4 := ih (k := k) (u := u') (v := t ++ v') rfl (by omega) (by simp; omega) hu1 hf
      rw [arcs_append, arcs_append, arcs_append] at h4
      exact hasCircles_of_collapse ht hu1 hv1 hb1 (by omega) (by omega) hu4 hv4 h4 h3
    · -- a small circle
      obtain ⟨u', hu1, hu2, hu3, hu4⟩ := exists_arcs_eq_cup (S := S) D.size_arc D.cup_arc hu'
        (by rintro rfl; simp at hu) ha
      obtain ⟨v', hv1, hv2, hv3, hv4⟩ := exists_arcs_eq_cup (S := S) D.size_arc D.cup_arc hv'
        (by rintro rfl; simp at hv) hb
      obtain ⟨ha1, hu1⟩ := hu1
      obtain ⟨hb1, hv1⟩ := hv1
      simp only [List.length_append, List.length_cons, List.length_nil] at ha1 hb1
      subst hn
      rw [arcs_append, arcs_append, hu3, hv3, S.arcs_replicate_cup (by simp [hs]; omega),
        S.arcs_replicate_cup (by simp [hs]; omega)]
      have h3 := D.value_cup_cup (A := S.arcs (List.replicate k 0) (S.arcs u' D.arc))
        (B := S.arcs (List.replicate k 0) (S.arcs v' D.arc)) (j := a + 2 * k)
        (by simp [hs]; omega) (by simp [hs]; omega)
      have h4 : (D.value (S.cup 0 (S.arcs (List.replicate k 0) (S.arcs u' D.arc)))
          (S.cup 0 (S.arcs (List.replicate k 0) (S.arcs v' D.arc)))).HasCircles (Quotient.mk
          (circles (k + m + 1 + 1) (0 :: (List.replicate k 0 ++ (u' ++ [0])))
            (0 :: (List.replicate k 0 ++ (v' ++ [0]))))) := by
        rw [← arcs_append, ← arcs_append]
        exact ih (k := k + 1) (u := u') (v := v') (by omega) (by omega) (by omega) hu1 hv1
      have hc := circles_congr (m := k + (m + 1) + 1) (partner_replicate_cons k hu4)
        (partner_replicate_cons k hv4)
      have hg : ∀ p < 2 * (k + m + 1 + 1), moveOut (a + 2 * k) p < 2 * (k + m + 1 + 1) :=
        fun p hp => by
          unfold moveOut
          split_ifs <;> omega
      refine h4.of_setoid h3 hg (fun q => ?_) (fun x y => ?_)
        (s := fun p => if p.val = a + 2 * k ∨ p.val = a + 2 * k + 1 then (-1) ^ (a + 2 * k) else 1)
        (fun x y h => ?_) (fun x => ?_) fun p => ?_
      · refine ⟨⟨if q.val < 2 then q + (a + 2 * k) else if q.val < a + 2 * k + 2 then q - 2 else q,
          ?_⟩, ?_⟩
        · split_ifs <;> omega
        · unfold moveOut
          simp only
          split_ifs <;> omega
      · rw [hc]
        exact circles_moveOut (m := k + m + 1) (j := a + 2 * k)
          (u := List.replicate k 0 ++ (u' ++ [0])) (v := List.replicate k 0 ++ (v' ++ [0]))
          ⟨by simp; omega, fits_replicate k hu1⟩
          ⟨by simp; omega, fits_replicate k hv1⟩ (by simp; omega) (by simp; omega) x y hg
      · rw [hc] at h
        have h5 (w : List ℕ) (x : ℕ) : (if partner ((a + 2 * k) :: w) x = a + 2 * k ∨
            partner ((a + 2 * k) :: w) x = a + 2 * k + 1 then (-1 : F) ^ (a + 2 * k) else 1) =
            if x = a + 2 * k ∨ x = a + 2 * k + 1 then (-1) ^ (a + 2 * k) else 1 :=
          if_congr (cup_eq_or_iff _ _ _) rfl rfl
        exact eq_of_circles (f := fun p => if p = a + 2 * k ∨ p = a + 2 * k + 1 then
          (-1 : F) ^ (a + 2 * k) else 1) (h5 _) (h5 _) h
      · split_ifs
        · exact neg_one_pow_eq_or F _
        · exact .inl rfl
      · rw [Pi.one_apply, moveOut]
        split_ifs <;> first | omega | skip
        · exact (mul_one _).symm.trans (congrArg (· * _) (Even.neg_one_pow ⟨p + 1, by ring⟩).symm)
        · rw [← pow_add]
          exact (Even.neg_one_pow ⟨p, by omega⟩).symm
        · exact (mul_one _).symm.trans (congrArg (· * _) (Even.neg_one_pow ⟨p, rfl⟩).symm)
    · -- the other snake
      obtain ⟨v', hv1, hv2, hv3, hv4⟩ := exists_arcs_eq_cup (S := S) D.size_arc D.cup_arc hv'
        (by rintro rfl; simp at hv) hb
      obtain ⟨t, u', ht, hu1, hu2, hu3, hu4⟩ := exists_arcs_eq_block (S := S) D.size_arc D.cup_arc
        hu' (ha' (b + 1) hab)
      obtain ⟨hb1, hv1⟩ := hv1
      obtain ⟨ha1, hu1⟩ := hu1
      simp only [List.length_append, List.length_cons, List.length_nil] at ha1 hb1
      subst hn
      rw [arcs_append, arcs_append, hu3, hv3, S.arcs_replicate_cup (by simp [hs]; omega),
        arcs_replicate_block k ht (by simp [hs]; omega)]
      have h3 := D.value_cup_arcs_right (A := S.arcs (List.replicate k 0) (S.arcs u' D.arc))
        (B := S.arcs (List.replicate k 0) (S.arcs v' D.arc)) (ht.map_add (2 * k))
        (by simp [hs]; omega) (by simp [hs]; omega)
      rw [← arcs_replicate_arcs k ht (by simp [hs]; omega), List.length_map] at h3
      have hf : Fits (t ++ u' ++ [0]) := by
        rw [List.append_assoc]
        exact fits_block ht hu1 (by simp; omega)
      have h4 := ih (k := k) (u := t ++ u') (v := v') rfl (by simp; omega) (by omega) hf hv1
      rw [arcs_append, arcs_append, arcs_append] at h4
      exact (hasCircles_of_collapse ht hv1 hu1 ha1 (by omega) (by omega) hv4 hu4
        (h4.congr circles_comm) h3).congr circles_comm

/-- **The cohomology of two crossingless matchings** has a basis of labellings of their circles. -/
theorem hasCircles_arcs (h2 : (2 : F) ≠ 0) (hu : Fits (u ++ [0])) (hv : Fits (v ++ [0]))
    (hl : u.length = v.length)
    [DecidableEq (Quotient (circles (u.length + 1) (u ++ [0]) (v ++ [0])))]
    [Fintype (Quotient (circles (u.length + 1) (u ++ [0]) (v ++ [0])))] :
    (D.value (S.arcs u D.arc) (S.arcs v D.arc)).HasCircles
      (Quotient.mk (circles (u.length + 1) (u ++ [0]) (v ++ [0]))) := by
  classical
  have := Fintype.ofFinite (Quotient (circles (u.length + 1) (List.replicate 0 0 ++ (u ++ [0]))
    (List.replicate 0 0 ++ (v ++ [0]))))
  exact (D.hasCircles_replicate (k := 0) h2 (by omega) rfl hl.symm hu hv).congr rfl

end ArcCalculus.Dots

end SeidelSmith
