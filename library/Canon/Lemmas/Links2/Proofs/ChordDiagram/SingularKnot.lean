/-
The chord diagram of a singular knot, in the proofs and officially.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.SingularKnot
import Canon.Lemmas.Links2.Proofs.ChordDiagram.LongChord
import Canon.Other.Proofs.Lemmas.FiniteType.SingularBraiding.MarkedWord

/-!
# The chord diagram of a singular knot

In the proofs a singular knot is a curve of period one, and its chord diagram is the word got by
listing the parameters in `[0, 1)` of the double points.  Officially a singular knot is a map of
the unit circle, and a chord diagram is realised by it when the ends of the chords can be placed on
the circle so that exactly the two ends of each chord have the same image.  The two relations agree.

## Main results

* `Published2.Links.ChordDiagram.isRealizedBy_iff_hasChordDiagram`
-/

open Real
open scoped ContDiff
open Canon.FiniteType (Skeleton ChordWord)
open Published2.Links.LongChord

namespace Published2.Links.ChordDiagram

variable {n : ℕ} {S : Canon.SingularKnot} {K : _root_.SingularKnot}

/-- Ends of chords placed in order within one turn are different points of the circle. -/
theorem eq_of_exp_eq {θ : ℕ → ℝ} {N : ℕ} (hθ : StrictMonoOn θ (Set.Iio N))
    (h2 : ∀ i < N, θ i < θ 0 + 2 * π) {i j : ℕ} (hi : i < N) (hj : j < N)
    (h : Circle.exp (θ i) = Circle.exp (θ j)) : i = j := by
  obtain ⟨m, hm⟩ := (Manifold.circleExp_eq_iff_sub _ _).1 h
  have h0 : ∀ k < N, θ 0 ≤ θ k := fun k hk =>
    hθ.monotoneOn (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hk) (Nat.zero_le k)
  have hπ := Real.two_pi_pos
  have h1 := h0 i hi
  have h1' := h0 j hj
  have h3 := h2 i hi
  have h3' := h2 j hj
  obtain rfl : m = 0 := by
    have a1 : (m : ℝ) < 1 := by
      by_contra hc
      nlinarith
    have a2 : (-1 : ℝ) < m := by
      by_contra hc
      nlinarith
    have a1' : m < 1 := by exact_mod_cast a1
    have a2' : -1 < m := by exact_mod_cast a2
    omega
  exact hθ.injOn hi hj (by simpa [sub_eq_zero] using hm)

/-- Different points of the circle with the same image under a singular knot have linearly
independent velocities. -/
theorem linearIndependent_deriv (K : _root_.SingularKnot) {s t : ℝ}
    (hne : Circle.exp s ≠ Circle.exp t) (h : K.toFun (Circle.exp s) = K.toFun (Circle.exp t)) :
    LinearIndependent ℝ ![deriv (fun t => K.toFun (Circle.exp t)) s,
      deriv (fun t => K.toFun (Circle.exp t)) t] :=
  (((Knot.hasOnlyDoublePoints_iff_periodic
    (Manifold.mdifferentiable_circle_of_contDiff_comp_exp K.contDiff')).1
      (Knot.hasOnlyDoublePoints_of_comp_circleExp K.contDiff' K.deriv_ne_zero'
        K.isDoublePoint')).2 s t h fun hm => hne ((Manifold.circleExp_eq_iff_sub _ _).2 hm)).1

/-- A point is a double point of a singular knot as soon as two points of the circle have it as
their image, and every double point is such a point. -/
theorem mem_doublePoints_iff (K : _root_.SingularKnot) (z : Circle) :
    K.toFun z ∈ K.doublePoints ↔ ∃ w, z ≠ w ∧ K.toFun z = K.toFun w := by
  refine ⟨fun ⟨x, y, hxy, hpre, _⟩ => ?_, fun ⟨w, hzw, h⟩ => K.isDoublePoint' z w hzw h⟩
  have hx : K.toFun x = K.toFun z := hpre.ge (Set.mem_insert _ _)
  have hy : K.toFun y = K.toFun z := hpre.ge (Set.mem_insert_of_mem _ rfl)
  rcases eq_or_ne z x with rfl | h
  · exact ⟨y, hxy, hy.symm⟩
  · exact ⟨x, h, hx.symm⟩

variable (h : ∀ t, S.toFun t = K.toFun (Circle.exp (2 * π * t)))
include h

/-- The parameters of the double points, listed in order, realise the diagram of their word. -/
theorem isRealizedBy_of_hasChordDiagram {D : Canon.FiniteType.ChordDiagram Skeleton.circle n}
    (hD : S.HasChordDiagram D) : (circleEquiv n D).1.IsRealizedBy K.toFun := by
  obtain ⟨t, a, w, ht, hr, ha, hw, rfl⟩ := hD
  have hπ := Real.two_pi_pos
  let v : ChordWord Skeleton.interval (Fin n) := w.cutOpen
  have hv : Canon.FiniteType.ChordDiagram.mk w = (Canon.FiniteType.ChordDiagram.mk v).closeUp := by
    refine congrArg _ (ChordWord.ext (funext fun c => ?_))
    rcases c with c | c
    · rw [Subsingleton.elim c 0]
      rfl
    · exact c.elim0
  rw [hv, circleEquiv_closeUp]
  have hdeg : 2 * (ofWord v).degree = 2 * n := by rw [degree_ofWord]
  have hread : ∀ i j : Fin (2 * n), a i = a j ↔ (j : ℕ) = i ∨ (j : ℕ) = (ofWord v).pair i := by
    intro i j
    have h1 := ((reads_map_iff Fin.val_injective).1 (reads_ofWord v)).2 i (by omega) j (by omega)
    rw [← h1]
    show _ ↔ (w.word (.inl 0))[(i : ℕ)]? = (w.word (.inl 0))[(j : ℕ)]?
    rw [hw]
    simp
  have hpair : ∀ i < 2 * n, (ofWord v).pair i < 2 * n := fun i hi => by
    have := (ofWord v).pair_lt_numFeet (i := i) (by omega)
    omega
  let θ : ℕ → ℝ := fun i => if hi : i < 2 * n then 2 * π * t ⟨i, hi⟩ else 0
  have hθ : ∀ i (hi : i < 2 * n), θ i = 2 * π * t ⟨i, hi⟩ := fun i hi => dif_pos hi
  have hS : ∀ i, S.toFun (t i) = K.toFun (Circle.exp (θ i)) := fun i => by rw [h, hθ i i.isLt]
  have hI : ∀ i, t i ∈ Set.Ico (0 : ℝ) 1 := fun i => ((hr _).1 ⟨i, rfl⟩).1
  have hmono : StrictMonoOn θ (Set.Iio (2 * n)) := fun i hi j hj hij => by
    rw [hθ i hi, hθ j hj]
    exact mul_lt_mul_of_pos_left (ht (Fin.mk_lt_mk.2 hij)) hπ
  have hturn : ∀ i < 2 * n, θ i < θ 0 + 2 * π := fun i hi => by
    rw [hθ i hi, hθ 0 (by omega)]
    nlinarith [(hI ⟨i, hi⟩).2, (hI ⟨0, by omega⟩).1]
  have hfind : ∀ z, K.toFun z ∈ K.doublePoints → ∃ i : Fin (2 * n), z = Circle.exp (θ i) := by
    intro z hz
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    have hs : Circle.exp s = Circle.exp (2 * π * Int.fract (s / (2 * π))) := by
      refine (Manifold.circleExp_eq_iff_sub _ _).2 ⟨⌊s / (2 * π)⌋, ?_⟩
      rw [Int.fract]
      field_simp
      ring
    rw [hs] at hz ⊢
    obtain ⟨i, hi⟩ := (hr (Int.fract (s / (2 * π)))).2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      (SharedLemmasB.mem_doublePoints_iff_of_periodOne h _).2 (by rwa [h])⟩
    exact ⟨i, by rw [hθ i i.isLt, Fin.eta, hi]⟩
  refine ⟨K.contDiff', K.deriv_ne_zero', ofWord v, θ, rfl, ?_, ?_, fun x y => ⟨fun hxy => ?_, ?_⟩,
    fun i hi => linearIndependent_deriv K (fun he => ?_) ?_⟩
  · rwa [hdeg]
  · rwa [hdeg]
  · by_cases hne : x = y
    · exact .inl hne
    · obtain ⟨i, rfl⟩ := hfind x ((mem_doublePoints_iff K x).2 ⟨y, hne, hxy⟩)
      obtain ⟨j, rfl⟩ := hfind y ((mem_doublePoints_iff K y).2 ⟨_, Ne.symm hne, hxy.symm⟩)
      have hij := (hread i j).1 ((ha i j).2 (by rw [hS, hS, hxy]))
      refine .inr ⟨i, by omega, rfl, ?_⟩
      rcases hij with e | e
      · exact absurd (by rw [Fin.ext e]) hne
      · rw [e]
  · rintro (rfl | ⟨i, hi, rfl, rfl⟩)
    · rfl
    · rw [hdeg] at hi
      rw [← hS ⟨i, hi⟩, ← hS ⟨_, hpair i hi⟩, ← ha]
      exact (hread _ _).2 (.inr rfl)
  · rw [hdeg] at hi
    exact (ofWord v).pair_ne_of_lt (by omega)
      (eq_of_exp_eq hmono hturn hi (hpair i hi) he).symm
  · rw [hdeg] at hi
    rw [← hS ⟨i, hi⟩, ← hS ⟨_, hpair i hi⟩, ← ha]
    exact (hread _ _).2 (.inr rfl)

/-- If a singular knot realises the diagram of a word, the parameters of its double points, listed
in order from the origin, spell a rotation of this word. -/
theorem hasChordDiagram_of_isRealizedBy {D : Canon.FiniteType.ChordDiagram Skeleton.circle n}
    (hD : (circleEquiv n D).1.IsRealizedBy K.toFun) : S.HasChordDiagram D := by
  obtain ⟨-, -, D', θ, hD', hmono, hturn, hK, -⟩ := hD
  have hπ := Real.two_pi_pos
  have hdeg : D'.degree = n := by
    rw [← (circleEquiv n D).2, ← hD']
    rfl
  obtain ⟨v, rfl⟩ := exists_ofWord_eq D' hdeg
  obtain rfl : (Canon.FiniteType.ChordDiagram.mk v).closeUp = D :=
    (circleEquiv n).injective (Subtype.ext (by rw [circleEquiv_closeUp]; exact hD'))
  obtain ⟨hlen, hread⟩ := (reads_map_iff Fin.val_injective).1 (reads_ofWord v)
  rw [← hlen] at hread hmono hturn hK
  set l := v.word (.inr 0) with hl
  have hpair : ∀ i < l.length, (ofWord v).pair i < l.length := fun i hi => by
    have := (ofWord v).pair_lt_numFeet (i := i) (by omega)
    omega
  let x : Fin l.length → ℝ := fun i => θ i / (2 * π)
  have hSx : ∀ i, S.toFun (Int.fract (x i)) = K.toFun (Circle.exp (θ i)) := fun i => by
    rw [h]
    refine congrArg K.toFun ((Manifold.circleExp_eq_iff_sub _ _).2 ⟨-⌊x i⌋, ?_⟩)
    rw [Int.fract, show θ i = 2 * π * x i from (mul_div_cancel₀ _ hπ.ne').symm]
    push_cast
    ring
  -- the ends of the chords in the order seen from the first of them, and from the origin
  have hp : (List.finRange l.length).Pairwise fun i j =>
      Int.fract (x i - θ 0 / (2 * π)) < Int.fract (x j - θ 0 / (2 * π)) := by
    have hfr : ∀ i : Fin l.length, Int.fract (x i - θ 0 / (2 * π)) = x i - θ 0 / (2 * π) :=
      fun i => by
        have h0 : θ 0 ≤ θ i := hmono.monotoneOn (Set.mem_Iio.2 i.pos) i.isLt (Nat.zero_le _)
        have h1 := hturn i i.isLt
        refine Int.fract_eq_self.2 ⟨?_, ?_⟩
        · rw [← sub_div]
          exact div_nonneg (by linarith) hπ.le
        · rw [← sub_div, div_lt_one hπ]
          linarith
    refine (List.pairwise_lt_finRange _).imp fun {i j} hij => ?_
    rw [hfr, hfr]
    exact sub_lt_sub_right (div_lt_div_of_pos_right (hmono i.isLt j.isLt hij) hπ) _
  obtain ⟨l', hrot, hp'⟩ := Canon.SingularKnot.exists_isRotated_fract_lt x hp 0
  simp only [sub_zero] at hp'
  have hlen' : l'.length = 2 * n := by
    rw [hrot.perm.length_eq, List.length_finRange, hlen, hdeg]
  let u : Fin (2 * n) → Fin l.length := fun i => l'[i]
  have hu : List.ofFn u = l' := List.ext_getElem (by simp [hlen']) fun i _ _ => by simp [u]
  have hword : (List.ofFn fun i => l[u i]).IsRotated l := by
    have hmap : (List.ofFn fun i => l[u i]) = (List.ofFn u).map (l.get ·) := by
      rw [List.map_ofFn]
      rfl
    rw [hmap, hu]
    have := hrot.map (l.get ·)
    rwa [show (List.finRange l.length).map (l.get ·) = l from List.map_get_finRange l] at this
  have hmem : ∀ i, ∃ j, u j = i := fun i => by
    have : i ∈ List.ofFn u := hu ▸ hrot.perm.mem_iff.2 (List.mem_finRange i)
    exact List.mem_ofFn.1 this
  refine ⟨fun i => Int.fract (x (u i)), fun i => l[u i], ⟨fun _ => List.ofFn fun i => l[u i],
    fun b => ?_⟩, fun i j hij => ?_, fun s => ⟨?_, fun ⟨hs, hd⟩ => ?_⟩, fun i j => ?_, rfl,
    Canon.FiniteType.ChordDiagram.mk_eq_mk.2 ⟨Equiv.refl _, fun c => ?_⟩⟩
  · have := v.count_eq_two b
    simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_one,
      zero_add, add_zero, hword.perm.count_eq] at this ⊢
    exact this
  · exact List.pairwise_iff_getElem.1 hp' i j (by omega) (by omega) hij
  · rintro ⟨i, rfl⟩
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    rw [SharedLemmasB.mem_doublePoints_iff_of_periodOne h, hSx, mem_doublePoints_iff]
    refine ⟨Circle.exp (θ ((ofWord v).pair (u i))), fun he => ?_,
      (hK _ _).2 (.inr ⟨u i, (u i).isLt, rfl, rfl⟩)⟩
    exact (ofWord v).pair_ne_of_lt (by omega)
      (eq_of_exp_eq hmono hturn (u i).isLt (hpair _ (u i).isLt) he).symm
  · rw [SharedLemmasB.mem_doublePoints_iff_of_periodOne h, h, mem_doublePoints_iff] at hd
    obtain ⟨w, hne, hw⟩ := hd
    obtain ⟨i, hi, he, -⟩ := ((hK _ _).1 hw).resolve_left hne
    obtain ⟨j, hj⟩ := hmem ⟨i, hi⟩
    refine ⟨j, ?_⟩
    obtain ⟨m, hm⟩ := (Manifold.circleExp_eq_iff_sub _ _).1 he
    show Int.fract (x (u j)) = s
    rw [hj]
    refine Int.fract_eq_iff.2 ⟨hs.1, hs.2, -m, ?_⟩
    show θ i / (2 * π) - s = _
    rw [show θ i = 2 * π * (s - m) by linarith, mul_div_cancel_left₀ _ hπ.ne']
    push_cast
    ring
  · rw [hSx, hSx, hK]
    have h1 := hread (u i) (by omega) (u j) (by omega)
    simp only [List.getElem?_eq_getElem (u i).isLt, List.getElem?_eq_getElem (u j).isLt,
      Option.some.injEq] at h1
    refine h1.trans (or_congr ⟨fun e => by rw [e], fun e => ?_⟩ ⟨fun e => ?_, ?_⟩)
    · exact (eq_of_exp_eq hmono hturn (u i).isLt (u j).isLt e).symm
    · exact ⟨u i, (u i).isLt, rfl, by rw [e]⟩
    · rintro ⟨k, hk, e, e'⟩
      rw [eq_of_exp_eq hmono hturn (u i).isLt hk e]
      exact eq_of_exp_eq hmono hturn (u j).isLt (hpair k hk) e'
  · rcases c with c | c
    · show ((List.ofFn fun i => l[u i]).map _).IsRotated l
      simpa using hword
    · exact c.elim0

/-- **The two relations agree**: a singular knot has a chord diagram in the sense of the proofs if
and only if the corresponding official chord diagram is realised by the corresponding map of the
circle. The curve of period one and the map of the circle correspond by `t ↦ exp (2πit)`, and every
singular knot of either kind occurs. -/
theorem isRealizedBy_iff_hasChordDiagram (D : Canon.FiniteType.ChordDiagram Skeleton.circle n) :
    (circleEquiv n D).1.IsRealizedBy K.toFun ↔ S.HasChordDiagram D :=
  ⟨hasChordDiagram_of_isRealizedBy h, isRealizedBy_of_hasChordDiagram h⟩

end Published2.Links.ChordDiagram
