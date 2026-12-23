/-
The crossings of two components of a drawn diagram and their linking number.
-/
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnWrithe
import Canon.Lemmas.Knot.LinkingNumber

/-!
# The linking number of two components of a drawn diagram

The double points of the projection of two closed components of a tangle are crossings, and the
linking integral of the components is `2π` times the sum of their signs.  In a drawn diagram
these double points are the crossings whose two upper points lie one on each component, so their
signs add up to twice the linking number of the presented link.

* `TangleB.gaussLinking_circle_eq_sum_crossings`
* `Kontsevich.ParenthesizedDiagram.mixedWrithe`: the sum of the signs of the crossings of two
  components.
* `Kontsevich.ParenthesizedDiagram.Presents.mixedWrithe_eq_two_mul_linkingNumber`
-/

open Set Autonomous.WordCat TangleB
open scoped Manifold

namespace TangleB

variable {a c : ℕ} {T : TangleB a c}

/-- A real number whose integer translates miss a finite set. -/
theorem exists_forall_ne_add_intCast (s : Finset ℝ) : ∃ a : ℝ, ∀ x ∈ s, ∀ n : ℤ, x ≠ a + n := by
  have hc : (⋃ x ∈ (s : Set ℝ), range fun n : ℤ => x - n).Countable :=
    s.countable_toSet.biUnion fun x _ => countable_range _
  obtain ⟨a, ha⟩ := (hc.dense_compl ℝ).nonempty
  refine ⟨a, fun x hx n e => ha ?_⟩
  exact mem_iUnion₂.2 ⟨x, hx, n, by simp [e]⟩

/-- The representative modulo `1` in the interval after `a`. -/
theorem shiftFract_mem_Ioo {a σ : ℝ} (h : ∀ n : ℤ, σ ≠ a + n) :
    a + Int.fract (σ - a) ∈ Ioo a (a + 1) := by
  have h0 : Int.fract (σ - a) ≠ 0 := fun e => by
    obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.1 e
    exact h n (by linarith)
  exact ⟨lt_add_of_pos_right _ (lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)),
    by linarith [Int.fract_lt_one (σ - a)]⟩

/-- **The linking integral of two closed components counts their crossings.** Let `Q` be the set
of the points of the plane under points of both closed components `κ` and `κ'`, all of them
crossings, and let `ε` give their signs. The Gauss linking integral of the two components is
`2π` times the sum of these signs. -/
theorem gaussLinking_circle_eq_sum_crossings {κ κ' : Fin c} (hκ : κ ≠ κ') (Q : Finset (ℝ × ℝ))
    (hQ : ∀ q, q ∈ Q ↔ ∃ σ σ', proj (T.circle κ σ) = q ∧ proj (T.circle κ' σ') = q)
    (ε : ℝ × ℝ → ℤ)
    (hε : ∀ q ∈ Q, ∃ p s t, T.IsCross q p s t ∧ ε q = if (p = true ↔ s = t) then 1 else -1) :
    GaussLinking.gaussLinking 1 (T.circle κ) (T.circle κ') =
      2 * Real.pi * ((∑ q ∈ Q, ε q : ℤ) : ℝ) := by
  classical
  have hdisj : ∀ s t, T.circle κ s ≠ T.circle κ' t := fun s t e => hκ (T.circle_eq_imp e).1
  have h1 : ContDiff ℝ 2 (T.circle κ) := contDiff_infty.1 (T.circle_contDiff κ) 2
  have h2 : ContDiff ℝ 2 (T.circle κ') := contDiff_infty.1 (T.circle_contDiff κ') 2
  have hd1 : Differentiable ℝ (T.circle κ) := h1.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (T.circle κ') := h2.differentiable (by norm_num)
  have hex : ∀ q ∈ Q, ∃ σ σ', proj (T.circle κ σ) = q ∧ proj (T.circle κ' σ') = q :=
    fun q hq => (hQ q).1 hq
  choose! σ σ' hσ hσ' using hex
  obtain ⟨a, ha⟩ := exists_forall_ne_add_intCast (Q.image σ)
  obtain ⟨b, hb⟩ := exists_forall_ne_add_intCast (Q.image σ')
  let g : ℝ × ℝ → ℝ × ℝ := fun q => (a + Int.fract (σ q - a), b + Int.fract (σ' q - b))
  have shift : ∀ {j : Fin c} {x y : ℝ}, T.circle j (y + Int.fract (x - y)) = T.circle j x := by
    intro j x y
    have h := (T.circle_periodic j).sub_int_mul_eq (x := x) ⌊x - y⌋
    rw [mul_one] at h
    rw [show y + Int.fract (x - y) = x - (⌊x - y⌋ : ℝ) by rw [Int.fract]; ring, h]
  have shiftDeriv : ∀ {j : Fin c} {x y : ℝ},
      deriv (T.circle j) (y + Int.fract (x - y)) = deriv (T.circle j) x := by
    intro j x y
    have hper : (fun z => T.circle j (z - (⌊x - y⌋ : ℝ))) = T.circle j := funext fun z => by
      simpa using (T.circle_periodic j).sub_int_mul_eq (x := z) ⌊x - y⌋
    have h := congrArg (fun f => deriv f x) hper
    rw [deriv_comp_sub_const] at h
    rw [show y + Int.fract (x - y) = x - (⌊x - y⌋ : ℝ) by rw [Int.fract]; ring]
    exact h
  -- the point of the plane of a pair, and the two branches over it
  have hg1 : ∀ q ∈ Q, proj (T.circle κ (g q).1) = q := fun q hq => by
    rw [shift]; exact hσ q hq
  have hg2 : ∀ q ∈ Q, proj (T.circle κ' (g q).2) = q := fun q hq => by
    rw [shift]; exact hσ' q hq
  have hpair : ∀ q ∈ Q,
      (∀ s, proj (T.circle κ s) = q → T.circle κ s = T.circle κ (g q).1) ∧
      (∀ t, proj (T.circle κ' t) = q → T.circle κ' t = T.circle κ' (g q).2) ∧
      det2 (proj (deriv (T.circle κ) (g q).1)) (proj (deriv (T.circle κ') (g q).2)) ≠ 0 ∧
      (SignType.sign ((T.circle κ' (g q).2).2.1 - (T.circle κ (g q).1).2.1) : ℝ) *
        (SignType.sign (det2 (proj (deriv (T.circle κ) (g q).1))
          (proj (deriv (T.circle κ') (g q).2))) : ℝ) = (ε q : ℝ) := by
    intro q hq
    obtain ⟨p, s, t, hcr, hεq⟩ := hε q hq
    obtain ⟨J, hJ, J', hJ', hJq, hJq', hy, hall, hdet, hsign⟩ := hcr.exists_front_back
    have jet : ∀ (j : Fin c) (r : ℝ), (T.circle j r, deriv (T.circle j) r) ∈ T.jets :=
      fun j r => Or.inr ⟨j, r, rfl⟩
    have hne := hdisj (g q).1 (g q).2
    have hs : (if (p = true ↔ s = t) then (1 : ℝ) else -1) = (ε q : ℝ) := by
      rw [hεq]; split_ifs <;> simp
    rcases hall _ (jet κ (g q).1) (hg1 q hq) with e | e <;>
      rcases hall _ (jet κ' (g q).2) (hg2 q hq) with e' | e'
    · exact absurd (e.trans e'.symm) hne
    · simp only at e e'
      obtain rfl := T.jets_ext (jet κ (g q).1) hJ e
      obtain rfl := T.jets_ext (jet κ' (g q).2) hJ' e'
      refine ⟨fun r hr => ?_, fun r hr => ?_, hdet, ?_⟩
      · rcases hall _ (jet κ r) hr with h | h
        · exact h
        · exact absurd h (hdisj _ _)
      · rcases hall _ (jet κ' r) hr with h | h
        · exact absurd h.symm (hdisj _ _)
        · exact h
      · rw [sign_pos (sub_pos.2 hy), ← hs, ← hsign]
        rcases lt_or_gt_of_ne hdet with h | h
        · rw [sign_neg h, Real.sign_of_neg h]; simp
        · rw [sign_pos h, Real.sign_of_pos h]; simp
    · simp only at e e'
      obtain rfl := T.jets_ext (jet κ (g q).1) hJ' e
      obtain rfl := T.jets_ext (jet κ' (g q).2) hJ e'
      have hswap : det2 (proj (deriv (T.circle κ) (g q).1)) (proj (deriv (T.circle κ') (g q).2)) =
          -det2 (proj (deriv (T.circle κ') (g q).2)) (proj (deriv (T.circle κ) (g q).1)) := by
        simp only [det2]; ring
      refine ⟨fun r hr => ?_, fun r hr => ?_, by rw [hswap]; exact neg_ne_zero.2 hdet, ?_⟩
      · rcases hall _ (jet κ r) hr with h | h
        · exact absurd h (hdisj _ _)
        · exact h
      · rcases hall _ (jet κ' r) hr with h | h
        · exact h
        · exact absurd h.symm (hdisj _ _)
      · rw [sign_neg (sub_neg.2 hy), hswap, ← hs, ← hsign]
        rcases lt_or_gt_of_ne hdet with h | h
        · rw [sign_pos (neg_pos.2 h), Real.sign_of_neg h]; simp
        · rw [sign_neg (neg_neg_of_pos h), Real.sign_of_pos h]; simp
    · exact absurd (e.trans e'.symm) hne
  -- turn the axis of the viewer upwards
  have hderiv : ∀ (j : Fin c) τ, deriv (fun r => turnToViewer (T.circle j r)) τ =
      turnToViewer (deriv (T.circle j) τ) := fun j τ =>
    (hasDerivAt_turnToViewer
      (((T.circle_contDiff j).differentiable (by norm_num)) τ).hasDerivAt).deriv
  have hzero : ∀ x : ℝ × ℝ, GaussLinking.planeDistSq (fun r => turnToViewer (T.circle κ r))
      (fun r => turnToViewer (T.circle κ' r)) x = 0 ↔
      proj (T.circle κ x.1) = proj (T.circle κ' x.2) := fun x => by
    simp only [GaussLinking.planeDistSq, turnToViewer, proj, Prod.mk.injEq]
    constructor
    · intro e
      constructor <;> nlinarith [sq_nonneg ((T.circle κ x.1).1 - (T.circle κ' x.2).1),
        sq_nonneg ((T.circle κ x.1).2.2 - (T.circle κ' x.2).2.2)]
    · rintro ⟨e₁, e₂⟩
      rw [e₁, e₂]
      ring
  have hcross : ∀ x : ℝ × ℝ, GaussLinking.crossDet (fun r => turnToViewer (T.circle κ r))
      (fun r => turnToViewer (T.circle κ' r)) x =
      det2 (proj (deriv (T.circle κ) x.1)) (proj (deriv (T.circle κ') x.2)) := fun x => by
    rw [GaussLinking.crossDet, hderiv, hderiv]
    simp only [turnToViewer, det2, proj]
  have hginj : InjOn g ↑Q := fun q hq q' hq' e => by
    rw [← hg1 q hq, e, hg1 q' hq']
  have hto : ∀ {γ : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ 2 γ →
      ContDiff ℝ 2 fun r => turnToViewer (γ r) := fun h =>
    h.fst.prodMk (h.snd.snd.prodMk h.snd.fst.neg)
  rw [← gaussLinking_turnToViewer hd1 hd2,
    GaussLinking.gaussLinking_eq_sum_crossings one_pos (hto h1) (hto h2)
      (fun r => by simp only [T.circle_periodic κ r])
      (fun r => by simp only [T.circle_periodic κ' r])
      (fun s t h => hdisj s t (by
        simp only [turnToViewer, Prod.mk.injEq, neg_inj] at h
        exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)))
      (C := Q.image g) (a := a) (b := b) ?_ ?_ ?_ ?_,
    Finset.sum_image hginj, Int.cast_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [hcross, ← (hpair q hq).2.2.2, mul_assoc]
    congr 3
    simp only [GaussLinking.heightDiff, turnToViewer]
    ring_nf
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨shiftFract_mem_Ioo (ha _ (Finset.mem_image_of_mem σ hq)),
      shiftFract_mem_Ioo (hb _ (Finset.mem_image_of_mem σ' hq))⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    exact (hzero _).2 ((hg1 q hq).trans (hg2 q hq).symm)
  · intro x hx hz
    have he := (hzero x).1 hz
    set q := proj (T.circle κ x.1) with hqd
    have hq : q ∈ Q := (hQ q).2 ⟨x.1, x.2, rfl, he.symm⟩
    have place : ∀ {a r ρ : ℝ}, r ∈ Icc a (a + 1) → a + Int.fract (ρ - a) ∈ Ioo a (a + 1) →
        (∃ n : ℤ, r - (a + Int.fract (ρ - a)) = n) → r = a + Int.fract (ρ - a) := by
      rintro a r ρ hr hρ ⟨n, hn⟩
      have h1 : (n : ℝ) < 1 := by linarith [hr.2, hρ.1]
      have h2 : (-1 : ℝ) < n := by linarith [hr.1, hρ.2]
      have : n = 0 := by
        have := Int.cast_lt.1 (show (n : ℝ) < ((1 : ℤ) : ℝ) by simpa using h1)
        have := Int.cast_lt.1 (show ((-1 : ℤ) : ℝ) < (n : ℝ) by simpa using h2)
        omega
      rw [this, Int.cast_zero] at hn
      linarith
    refine Finset.mem_image.2 ⟨q, hq, Prod.ext ?_ ?_⟩
    · exact (place hx.1 (shiftFract_mem_Ioo (ha _ (Finset.mem_image_of_mem σ hq)))
        (T.circle_eq_imp ((hpair q hq).1 _ rfl)).2).symm
    · exact (place hx.2 (shiftFract_mem_Ioo (hb _ (Finset.mem_image_of_mem σ' hq)))
        (T.circle_eq_imp ((hpair q hq).2.1 _ he.symm)).2).symm
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    rw [hcross]
    exact (hpair q hq).2.2.1

end TangleB

noncomputable section

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The contribution of the level `j` to the crossings of the components `c` and `c'`: the sign
of the crossing of that level when its two strands belong one to each of them. -/
def mixedSign (c c' : Fin k) (j : ℕ) : Level.Shape → ℤ
  | .crossing pos _ i =>
    if ((j, i) ∈ D.walk c ∧ (j, i + 1) ∈ D.walk c') ∨
        ((j, i) ∈ D.walk c' ∧ (j, i + 1) ∈ D.walk c) then
      (if pos then 1 else -1) * (if D.isUp (j, i) = D.isUp (j, i + 1) then 1 else -1)
    else 0
  | _ => 0

/-- The sum of the signs of the crossings of the components `c` and `c'`. -/
def mixedWrithe (c c' : Fin k) : ℤ :=
  (List.ofFn fun j : Fin D.levels.length => D.mixedSign c c' j D.levels[j]).sum

variable {D} {T : TangleB 0 k}

/-- **The crossings of two drawn components give their linking integral.** -/
theorem Draws.gaussLinking_eq_mixedWrithe (hT : D.Draws T) {c c' : Fin k} (hcc : c ≠ c') :
    GaussLinking.gaussLinking 1 (T.circle c) (T.circle c') =
      2 * Real.pi * (D.mixedWrithe c c' : ℝ) := by
  classical
  obtain ⟨z, hz, hout, hlev⟩ := hT
  set n := D.levels.length
  let P : Fin n → Prop := fun j => ∃ pos t i, ∃ hi, D.levels[j] = Level.Shape.crossing pos t
      i (hi := hi) ∧ (((j : ℕ), i) ∈ D.walk c ∧ ((j : ℕ), i + 1) ∈ D.walk c' ∨
        ((j : ℕ), i) ∈ D.walk c' ∧ ((j : ℕ), i + 1) ∈ D.walk c)
  let sgn : ℝ × ℝ → ℤ := fun q => if h : ∃ g : Bool × Bool × Bool, T.IsCross q g.1 g.2.1 g.2.2 then
    if (h.choose.1 = true ↔ h.choose.2.1 = h.choose.2.2) then 1 else -1 else 0
  have hsgn : ∀ {q p s t}, T.IsCross q p s t → sgn q = if (p = true ↔ s = t) then 1 else -1 := by
    intro q p s t h
    have hex : ∃ g : Bool × Bool × Bool, T.IsCross q g.1 g.2.1 g.2.2 := ⟨(p, s, t), h⟩
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec.unique h
    simp only [sgn, dif_pos hex, h1, h2, h3]
  have hdisj : ∀ s t, T.circle c s ≠ T.circle c' t := fun s t e => hcc (T.circle_eq_imp e).1
  have hpt : ∀ j, P j → ∃ q : ℝ × ℝ, z ((j : ℕ) + 1) < q.2 ∧ q.2 < z j ∧
      D.mixedSign c c' j D.levels[j] = sgn q ∧
      (∀ J ∈ T.jets, ∀ J' ∈ T.jets, proj J.1 = proj J'.1 → J.1 ≠ J'.1 →
        J.1.2.2 ∈ Icc (z ((j : ℕ) + 1)) (z j) → proj J.1 = q) ∧
      (∃ p s t, T.IsCross q p s t ∧ sgn q = if (p = true ↔ s = t) then 1 else -1) ∧
      ∃ σ σ', proj (T.circle c σ) = q ∧ proj (T.circle c' σ') = q := by
    rintro j ⟨pos, t₀, i, hi₀, hl, hw⟩
    obtain ⟨q, s, t, hcr, hst, hlo, hhi, honly, hiff⟩ := exists_crossing_point j.2 hl
      (hlev j).2.1 (hlev j).1 (hlev j).2.2
    obtain ⟨σ, σ', -, h, h'⟩ := (hiff c c').2 hw
    refine ⟨q, hlo, hhi, ?_, honly, ⟨pos, s, t, hcr, hsgn hcr⟩, σ, σ', h, h'⟩
    rw [hsgn hcr, hl]
    simp only [mixedSign, if_pos hw, hst]
    cases pos <;> by_cases e : s = t <;> simp [e]
  choose! g hlo hhi hgsgn honly hgcross hgmeet using hpt
  have hanti : ∀ {a b : ℕ}, a ≤ b → b ≤ n → z b ≤ z a := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | step h ih => exact (hz _ (Set.mem_Iio.2 (by omega))).le.trans (ih (by omega))
  have hginj : InjOn g ↑(Finset.univ.filter P) := by
    intro j hj j' hj' e
    have hP := (Finset.mem_filter.1 hj).2
    have hP' := (Finset.mem_filter.1 hj').2
    rcases lt_trichotomy j j' with h | h | h
    · exact absurd (congrArg Prod.snd e) (((hhi _ hP').trans_le
        (hanti (Fin.lt_def.1 h) (by omega))).trans (hlo _ hP)).ne'
    · exact h
    · exact absurd (congrArg Prod.snd e) (((hhi _ hP).trans_le
        (hanti (Fin.lt_def.1 h) (by omega))).trans (hlo _ hP')).ne
  have hQ : ∀ q, q ∈ (Finset.univ.filter P).image g ↔
      ∃ σ σ', proj (T.circle c σ) = q ∧ proj (T.circle c' σ') = q := by
    intro q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hgmeet j hj
    · rintro ⟨σ, σ', hq, hq'⟩
      have hne := hdisj σ σ'
      have hJ : (T.circle c σ, deriv (T.circle c) σ) ∈ T.jets := Or.inr ⟨c, σ, rfl⟩
      have hJ' : (T.circle c' σ', deriv (T.circle c') σ') ∈ T.jets := Or.inr ⟨c', σ', rfl⟩
      have hcar : T.circle c σ ∈ T.carrier := by
        rw [carrier_eq_image_jets]
        exact ⟨_, hJ, rfl⟩
      set h := (T.circle c σ).2.2 with hh
      obtain ⟨j, hj, hj1, hj2⟩ : ∃ j, j < n ∧ z (j + 1) ≤ h ∧ h < z j := by
        by_contra hno
        push Not at hno
        have hall : ∀ j ≤ n, h < z j := by
          intro j hj
          induction j with
          | zero => exact (hout _ hcar).2
          | succ j ih =>
            by_contra hle
            exact (ih (by omega)).not_ge (hno j (by omega) (not_lt.1 hle))
        exact (hout _ hcar).1.not_gt (hall _ le_rfl)
      have hmemI : h ∈ Icc (z (j + 1)) (z j) := ⟨hj1, hj2.le⟩
      cases hl : D.levels[j] with
      | @move rev t i A B C hp =>
        have hword := (hlev ⟨j, hj⟩).2.1
        simp only [Fin.getElem_fin, hl, slab, Option.toList_none] at hword
        obtain ⟨l, hlw⟩ := hword.forall_isLevelWord_of_nil h hmemI
        exact absurd (congrArg Prod.fst (hlw.eq_of_proj_eq hJ hJ' hh.symm (hq.trans hq'.symm))) hne
      | cap t i | cup t i =>
        have hword := (hlev ⟨j, hj⟩).2.1
        simp only [Fin.getElem_fin, hl, slab, Option.toList_some] at hword
        obtain ⟨ζ, -, -, hlay, hreg⟩ := hword.exists_layer_of_singleton
        obtain ⟨-, x, -, -, hn, hL, hR⟩ := hlay
        obtain ⟨-, b, hb⟩ :=
          eq_node_of_proj_eq hn hL hR hreg hJ hJ' (hq.trans hq'.symm) hne hmemI
        simp at hb
      | @crossing pos t₀ i hp =>
        obtain ⟨q₀, s, t, -, -, -, -, honly₀, hiff⟩ := exists_crossing_point hj hl
          (hlev ⟨j, hj⟩).2.1 (hlev ⟨j, hj⟩).1 (hlev ⟨j, hj⟩).2.2
        have hq₀ := honly₀ _ hJ _ hJ' (hq.trans hq'.symm) hne hmemI
        have hP : P ⟨j, hj⟩ :=
          ⟨pos, t₀, i, hp, hl,
            (hiff c c').1 ⟨σ, σ', hne, hq₀, (hq'.trans hq.symm).trans hq₀⟩⟩
        exact ⟨⟨j, hj⟩, hP,
          ((honly _ hP _ hJ _ hJ' (hq.trans hq'.symm) hne hmemI).symm).trans hq⟩
  rw [gaussLinking_circle_eq_sum_crossings hcc _ hQ sgn (fun q hq => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
      exact hgcross j (Finset.mem_filter.1 hj).2),
    Finset.sum_image hginj]
  refine congrArg (fun m : ℤ => 2 * Real.pi * (m : ℝ)) ?_
  rw [mixedWrithe, List.sum_ofFn]
  refine Eq.symm ((Finset.sum_subset (Finset.subset_univ (Finset.univ.filter P)) ?_).symm.trans
    (Finset.sum_congr rfl fun j hj => hgsgn j (Finset.mem_filter.1 hj).2))
  intro j _ hj
  cases hl : D.levels[(j : ℕ)] with
  | @crossing pos t i hp =>
    simp only [mixedSign, ite_eq_right_iff]
    exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, pos, t, i, hp, hl, h⟩) hj
  | @cap t i hp => simp [mixedSign]
  | @cup t i hp => simp [mixedSign]
  | @move rev t i A B C hp => simp [mixedSign]

/-- **The crossings of two components give twice their linking number.** -/
theorem Presents.mixedWrithe_eq_two_mul_linkingNumber
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.Presents L)
    {c c' : Fin k} (hcc : c ≠ c') :
    D.mixedWrithe c c' = 2 * L.toLink.linkingNumber c c' := by
  obtain ⟨-, T, L', hT, hL', hiso⟩ := hD
  have key : Knot.linkingIntegral (L' c) (L' c') =
      GaussLinking.gaussLinking 1 (T.circle c) (T.circle c') := by
    have hω : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
    rw [← GaussLinking.gaussLinking_comp_mul_left hω 1 (T.circle c) (T.circle c'),
      Knot.linkingIntegral, one_div, inv_inv]
    have hc : ∀ d, (fun s => Knot.coords3 (L' d s)) =
        fun s => T.circle d ((2 * Real.pi)⁻¹ * s) := fun d => funext fun s => by
      rw [hL', T.circleLink_apply, Knot.coords3_apply, div_eq_inv_mul]
      simp
    rw [hc, hc]
  have h := L'.linkingNumber_cast hcc
  rw [key, hT.gaussLinking_eq_mixedWrithe hcc] at h
  rw [hiso.linkingNumber_eq]
  rw [eq_div_iff (by positivity)] at h
  have : (D.mixedWrithe c c' : ℝ) = 2 * (L'.linkingNumber c c' : ℝ) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by rw [← h]; ring)
  exact_mod_cast this

end Kontsevich.ParenthesizedDiagram
