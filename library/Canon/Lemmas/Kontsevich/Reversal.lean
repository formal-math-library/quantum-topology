/-
The Kontsevich integral of a link with the opposite orientation.
-/
import Canon.Lemmas.Kontsevich.MirrorImage
import Canon.Lemmas.ChordDiagram.Code

/-!
# The Kontsevich integral of the reversed link

Reversing the orientation of every component of a link does not change its horizontal chords,
their forms or the product of the signs of their two feet; it reverses the order in which the
feet are met along each component. So the coefficient of a chord diagram in the Kontsevich
integral of the reversed link is the coefficient, in the Kontsevich integral of the link, of the
diagram with every circle read backwards.

## Main results

* `ChordDiagram.endpointWords_neg`, `ChordDiagram.ofEndpoints_toIcoMod_neg`: the words of a
  configuration of chords read along the circles with the opposite orientations are the words
  read backwards.
* `ChordDiagram.OnCircles.mk_reverse_congr`: reading the words backwards is an operation on chord
  diagrams.
* `Kontsevich.integral.coefficient_reverse`: the coefficient of the diagram of a Gauss code in
  the Kontsevich integral of the reversed link is the coefficient of the diagram of the code read
  backwards in the Kontsevich integral of the link.
-/

open scoped Manifold

noncomputable section

namespace ChordDiagram

variable {k m : ℕ}

/-- Sorting by decreasing keys gives the reverse of sorting by increasing keys, for a list on
which the key is injective. -/
theorem insertionSort_ge_eq_reverse {α : Type*} (κ : α → ℝ) (l : List α)
    (h : ∀ a ∈ l, ∀ b ∈ l, κ a = κ b → a = b) :
    (l.insertionSort fun x y => κ y ≤ κ x) = (l.insertionSort fun x y => κ x ≤ κ y).reverse := by
  have : Std.Total fun x y => κ y ≤ κ x := ⟨fun a b => le_total _ _⟩
  have : IsTrans α fun x y => κ y ≤ κ x := ⟨fun a b c hab hbc => le_trans hbc hab⟩
  have : Std.Total fun x y => κ x ≤ κ y := ⟨fun a b => le_total _ _⟩
  have : IsTrans α fun x y => κ x ≤ κ y := ⟨fun a b c hab hbc => le_trans hab hbc⟩
  have h1 : (l.insertionSort fun x y => κ y ≤ κ x).Pairwise fun x y => κ y ≤ κ x :=
    List.pairwise_insertionSort _ l
  have h2 : (l.insertionSort fun x y => κ x ≤ κ y).reverse.Pairwise fun x y => κ y ≤ κ x := by
    rw [List.pairwise_reverse]
    exact List.pairwise_insertionSort _ l
  have hp : List.Perm (l.insertionSort fun x y => κ y ≤ κ x)
      (l.insertionSort fun x y => κ x ≤ κ y).reverse :=
    (List.perm_insertionSort _ l).trans
      ((List.perm_insertionSort _ l).symm.trans (List.reverse_perm _).symm)
  refine List.Perm.eq_of_pairwise (fun a b ha hb hab hba => ?_) h1 h2 hp
  have ha' : a ∈ l := (List.perm_insertionSort _ l).subset ha
  have hb' : b ∈ l := (List.perm_insertionSort _ l).subset (List.mem_reverse.1 hb)
  exact h a ha' b hb' (le_antisymm hba hab)

/-- Reversing the direction of the coordinate of every circle reverses the words of a
configuration of chords with pairwise distinct feet. -/
theorem endpointWords_neg (e : Fin m → Bool → Fin k × ℝ)
    (hinj : ∀ j s j' s', e j s = e j' s' → j = j' ∧ s = s') (c : Fin k) :
    endpointWords (fun j s => ((e j s).1, -(e j s).2)) c = (endpointWords e c).reverse := by
  unfold endpointWords
  rw [← List.map_reverse]
  congr 1
  rw [← insertionSort_ge_eq_reverse (fun x : Fin m × Bool => (e x.1 x.2).2)]
  · exact insertionSort_congr _ fun a _ b _ => neg_le_neg_iff
  · intro a ha b hb hab
    have ha' := (List.mem_filter.1 ha).2
    have hb' := (List.mem_filter.1 hb).2
    simp only [decide_eq_true_eq] at ha' hb'
    have h1 := hinj a.1 a.2 b.1 b.2 (Prod.ext (ha'.trans hb'.symm) hab)
    exact Prod.ext h1.1 h1.2

/-- The words of a Gauss code read backwards form a Gauss code. -/
theorem IsCode.reverse {w : Fin k → List ℕ} (hw : IsCode w) :
    IsCode fun c => (w c).reverse := by
  intro c a ha
  simp only [List.count_reverse]
  exact hw c a (List.mem_reverse.1 ha)

/-- Reading the words backwards is compatible with the equality of diagrams: two Gauss codes of
the same diagram, read backwards, are Gauss codes of the same diagram. -/
theorem OnCircles.mk_reverse_congr {w w' : Fin k → List ℕ} (hw : IsCode w) (hw' : IsCode w')
    (h : OnCircles.mk w' hw' = OnCircles.mk w hw) :
    OnCircles.mk (fun c => (w' c).reverse) hw'.reverse =
      OnCircles.mk (fun c => (w c).reverse) hw.reverse := by
  obtain ⟨r, f, hf, hc⟩ := (OnCircles.mk_eq_mk_iff hw hw').1 h
  have hrot : IsCode fun c => ((w c).rotate (r c)).reverse := (hw.rotate r).reverse
  have hmem : ∀ a, a ∈ flat (fun c => ((w c).rotate (r c)).reverse) ↔ a ∈ flat w := by
    intro a
    simp only [mem_flat, List.mem_reverse, List.mem_rotate]
  have hf' : ∀ a ∈ flat (fun c => ((w c).rotate (r c)).reverse),
      ∀ b ∈ flat (fun c => ((w c).rotate (r c)).reverse), f a = f b → a = b :=
    fun a ha b hb => hf a ((hmem a).1 ha) b ((hmem b).1 hb)
  have h1 : (fun c => (w' c).reverse) = fun c => (((w c).rotate (r c)).reverse).map f := by
    funext c
    rw [hc c, List.map_reverse]
  have h2 := OnCircles.mk_map hrot f hf'
  have h3 : OnCircles.mk (fun c => ((w c).rotate (r c)).reverse) hrot =
      OnCircles.mk (fun c => (w c).reverse) hw.reverse :=
    OnCircles.mk_eq_of_isRotated hw.reverse hrot fun c =>
      (List.IsRotated.reverse ⟨r c, rfl⟩)
  rw [← h3, ← h2]
  exact Subtype.ext (congrArg codes h1)

/-- The chord diagram of a configuration of chords with pairwise distinct feet whose coordinates
lie in `[0, T)`, read with the opposite orientation of every circle: a foot of coordinate `x`
gets the coordinate `-x` reduced to `[0, T)`. If `w` is a Gauss code of the diagram of the
configuration, the words of `w` read backwards form a Gauss code of the new diagram. -/
theorem ofEndpoints_toIcoMod_neg {T : ℝ} (hT : 0 < T) (e : Fin m → Bool → Fin k × ℝ)
    (hinj : ∀ j s j' s', e j s = e j' s' → j = j' ∧ s = s')
    (h0 : ∀ j s, 0 ≤ (e j s).2) (h1 : ∀ j s, (e j s).2 < T) {w : Fin k → List ℕ}
    (hw : IsCode w) (h : ofEndpoints e = OnCircles.mk w hw) :
    ofEndpoints (fun j s => ((e j s).1, toIcoMod hT 0 (-(e j s).2))) =
      OnCircles.mk (fun c => (w c).reverse) hw.reverse := by
  have hneg : ofEndpoints (fun j s => ((e j s).1, toIcoMod hT 0 (-(e j s).2))) =
      ofEndpoints fun j s => ((e j s).1, -(e j s).2) := by
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · exact congrArg ofEndpoints (funext fun j => (hm.false j).elim)
    · obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x : Fin m × Bool => (e x.1 x.2).2
      have h2 := ofEndpoints_toIcoMod hT (fun j s => ((e j s).1, -(e j s).2))
        fun _ => -(e x₀.1 x₀.2).2
      rw [← h2]
      refine congrArg ofEndpoints (funext fun j => funext fun s => Prod.ext rfl ?_)
      refine (toIcoMod_eq_self hT).2 ⟨?_, ?_⟩
      · exact neg_le_neg (hx₀ (j, s))
      · have := h0 j s
        have := h1 x₀.1 x₀.2
        show -(e j s).2 < -(e x₀.1 x₀.2).2 + T
        linarith
  have hwords : IsCode fun c => (endpointWords e c).reverse := (isCode_endpointWords e).reverse
  rw [hneg, ofEndpoints_eq_mk hwords fun c => endpointWords_neg e hinj c]
  exact OnCircles.mk_reverse_congr hw (isCode_endpointWords e) h

end ChordDiagram

namespace Kontsevich

open ChordDiagram MeasureTheory Set

variable {n : ℕ}

/-! ### Corresponding points and chords -/

/-- The parameter in `[0, 2π)` of a point of a circle for the opposite orientation: the opposite
parameter, reduced modulo `2π`. -/
def integral.opp (s : ℝ) : ℝ := toIcoMod Real.two_pi_pos 0 (-s)

/-- The point of a link given by a point of the reversed link. -/
def integral.oppPoint (p : Fin n × ℝ) : Fin n × ℝ := (p.1, integral.opp p.2)

/-- The chord of a link given by a chord of the reversed link: the two corresponding points,
the smaller one first. -/
def integral.oppChord (q : (Fin n × ℝ) × (Fin n × ℝ)) : (Fin n × ℝ) × (Fin n × ℝ) :=
  if toLex (integral.oppPoint q.1) < toLex (integral.oppPoint q.2) then
    (integral.oppPoint q.1, integral.oppPoint q.2)
  else (integral.oppPoint q.2, integral.oppPoint q.1)

/-- The reduced opposite parameter lies in `[0, 2π)`. -/
theorem integral.opp_mem (s : ℝ) : 0 ≤ integral.opp s ∧ integral.opp s < 2 * Real.pi := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos 0 (-s)
  rw [zero_add] at h
  exact h

/-- A function of period `2π` takes the same value at the reduced opposite parameter and at the
opposite parameter. -/
theorem integral.apply_opp {α : Type*} {f : ℝ → α} (hf : Function.Periodic f (2 * Real.pi))
    (s : ℝ) : f (integral.opp s) = f (-s) := by
  unfold integral.opp
  rw [← self_sub_toIcoDiv_zsmul, hf.sub_zsmul_eq]

/-- On `[0, 2π)`, passing to the reduced opposite parameter is an involution. -/
theorem integral.opp_opp {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 2 * Real.pi) :
    integral.opp (integral.opp s) = s := by
  unfold integral.opp
  rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 (-s), neg_sub, sub_neg_eq_add,
    toIcoMod_zsmul_add, toIcoMod_eq_self]
  exact ⟨h0, by linarith⟩

/-- On the points with parameter in `[0, 2π)`, passing to the corresponding point is an
involution. -/
theorem integral.oppPoint_oppPoint {p : Fin n × ℝ} (h0 : 0 ≤ p.2) (h1 : p.2 < 2 * Real.pi) :
    integral.oppPoint (integral.oppPoint p) = p :=
  Prod.ext rfl (integral.opp_opp h0 h1)

/-- The two end points of a chord exchanged give the same form. -/
theorem integral.chordForm_swap
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (a b : Fin n × ℝ) : integral.chordForm L (b, a) = integral.chordForm L (a, b) := by
  unfold integral.chordForm
  rw [← neg_sub (integral.slope L a), ← neg_sub (integral.planar L a.1 a.2), neg_div_neg_eq]

/-- The complex coordinate along a component of a link has period `2π`. -/
theorem integral.periodic_planar
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    Function.Periodic (integral.planar L i) (2 * Real.pi) := by
  intro s
  unfold integral.planar
  rw [L.periodic i s]

/-- The derivative of the complex coordinate along a component of a link has period `2π`. -/
theorem integral.periodic_deriv_planar
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    Function.Periodic (deriv (integral.planar L i)) (2 * Real.pi) := by
  intro x
  have h : (fun y => integral.planar L i (y + 2 * Real.pi)) = integral.planar L i :=
    funext (integral.periodic_planar L i)
  rw [← deriv_comp_add_const, h]

/-! ### A link and its reverse

The link `L'` is the link `L` with every component run through backwards. -/

section Reverse

variable {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The relation between a link and its reverse is symmetric. -/
theorem integral.neg_symm (h : ∀ i s, L' i s = L i (-s)) (i : Fin n) (s : ℝ) :
    L i s = L' i (-s) := by
  rw [h, neg_neg]

/-- The height along the reversed link. -/
theorem integral.height_of_neg (h : ∀ i s, L' i s = L i (-s)) (i : Fin n) :
    L'.height i = fun s => L.height i (-s) := by
  funext s
  exact congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) (h i s)

/-- The complex coordinate along the reversed link. -/
theorem integral.planar_of_neg (h : ∀ i s, L' i s = L i (-s)) (i : Fin n) :
    integral.planar L' i = fun s => integral.planar L i (-s) := by
  funext s
  unfold integral.planar
  rw [h i s]

/-- Corresponding points of a link and its reverse have the same height. -/
theorem integral.height_oppPoint (h : ∀ i s, L' i s = L i (-s)) (p : Fin n × ℝ) :
    L.height (integral.oppPoint p).1 (integral.oppPoint p).2 = L'.height p.1 p.2 := by
  rw [integral.height_of_neg h]
  exact integral.apply_opp (L.periodic_height p.1) p.2

/-- At corresponding points of a link and its reverse the derivatives of the height are
opposite. -/
theorem integral.deriv_height_oppPoint (h : ∀ i s, L' i s = L i (-s)) (p : Fin n × ℝ) :
    deriv (L.height (integral.oppPoint p).1) (integral.oppPoint p).2 =
      -deriv (L'.height p.1) p.2 := by
  rw [integral.height_of_neg h, deriv_comp_neg, neg_neg]
  exact integral.apply_opp (integral.periodic_deriv_height L p.1) p.2

/-- Corresponding points of a link and its reverse have the same complex coordinate. -/
theorem integral.planar_oppPoint (h : ∀ i s, L' i s = L i (-s)) (p : Fin n × ℝ) :
    integral.planar L (integral.oppPoint p).1 (integral.oppPoint p).2 =
      integral.planar L' p.1 p.2 := by
  rw [integral.planar_of_neg h]
  exact integral.apply_opp (integral.periodic_planar L p.1) p.2

/-- At corresponding points a link and its reverse have the same slope. -/
theorem integral.slope_oppPoint (h : ∀ i s, L' i s = L i (-s)) (p : Fin n × ℝ) :
    integral.slope L (integral.oppPoint p) = integral.slope L' p := by
  have h1 : deriv (integral.planar L (integral.oppPoint p).1) (integral.oppPoint p).2 =
      deriv (integral.planar L p.1) (-p.2) :=
    integral.apply_opp (integral.periodic_deriv_planar L p.1) p.2
  unfold integral.slope
  rw [integral.deriv_height_oppPoint h, h1, integral.planar_of_neg h, deriv_comp_neg,
    Complex.ofReal_neg, div_neg, neg_div]

/-- At corresponding points that are not critical a link and its reverse have opposite signs. -/
theorem integral.sign_oppPoint (h : ∀ i s, L' i s = L i (-s)) {p : Fin n × ℝ}
    (hp : deriv (L'.height p.1) p.2 ≠ 0) :
    integral.sign L (integral.oppPoint p) = -integral.sign L' p := by
  unfold integral.sign
  rw [integral.deriv_height_oppPoint h]
  rcases lt_or_gt_of_ne hp with h1 | h1
  · rw [if_neg (by linarith), if_pos h1, neg_neg]
  · rw [if_pos (by linarith), if_neg (by linarith)]

/-- A chord of the reversed link whose feet are not critical and the corresponding chord of the
link have the same form and the same product of signs. -/
theorem integral.chordWeight_oppChord (h : ∀ i s, L' i s = L i (-s))
    {q : (Fin n × ℝ) × (Fin n × ℝ)} (h1 : deriv (L'.height q.1.1) q.1.2 ≠ 0)
    (h2 : deriv (L'.height q.2.1) q.2.2 ≠ 0) :
    integral.sign L (integral.oppChord q).1 * integral.sign L (integral.oppChord q).2 *
        integral.chordForm L (integral.oppChord q) =
      integral.sign L' q.1 * integral.sign L' q.2 * integral.chordForm L' q := by
  have hcf : integral.chordForm L (integral.oppPoint q.1, integral.oppPoint q.2) =
      integral.chordForm L' q := by
    unfold integral.chordForm
    rw [integral.slope_oppPoint h, integral.slope_oppPoint h, integral.planar_oppPoint h,
      integral.planar_oppPoint h]
  unfold integral.oppChord
  split_ifs
  · rw [hcf, integral.sign_oppPoint h h1, integral.sign_oppPoint h h2]
    ring
  · rw [integral.chordForm_swap, hcf, integral.sign_oppPoint h h1, integral.sign_oppPoint h h2]
    ring

/-- The chord of a link given by a chord of the reversed link is a chord at the same level. -/
theorem integral.isChord_oppChord (h : ∀ i s, L' i s = L i (-s)) {τ : ℝ}
    {q : (Fin n × ℝ) × (Fin n × ℝ)} (hq : integral.IsChord L' τ q) :
    integral.IsChord L τ (integral.oppChord q) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ha, hb, hlt⟩ := hq
  have hne : integral.oppPoint q.1 ≠ integral.oppPoint q.2 := by
    intro he
    have h3 := congrArg integral.oppPoint he
    rw [integral.oppPoint_oppPoint a0 a1, integral.oppPoint_oppPoint b0 b1] at h3
    exact hlt.ne (congrArg toLex h3)
  have hA : L.height (integral.oppPoint q.1).1 (integral.oppPoint q.1).2 = τ :=
    (integral.height_oppPoint h q.1).trans ha
  have hB : L.height (integral.oppPoint q.2).1 (integral.oppPoint q.2).2 = τ :=
    (integral.height_oppPoint h q.2).trans hb
  unfold integral.oppChord
  split_ifs with hc
  · exact ⟨integral.opp_mem _, integral.opp_mem _, hA, hB, hc⟩
  · exact ⟨integral.opp_mem _, integral.opp_mem _, hB, hA,
      lt_of_le_of_ne (not_lt.1 hc) fun he => hne (toLex.injective he).symm⟩

end Reverse

/-- Passing to the corresponding chord is an involution on the chords with feet in `[0, 2π)`
listed with the smaller foot first. -/
theorem integral.oppChord_oppChord {q : (Fin n × ℝ) × (Fin n × ℝ)}
    (h1 : 0 ≤ q.1.2 ∧ q.1.2 < 2 * Real.pi) (h2 : 0 ≤ q.2.2 ∧ q.2.2 < 2 * Real.pi)
    (hlt : toLex q.1 < toLex q.2) : integral.oppChord (integral.oppChord q) = q := by
  by_cases hc : toLex (integral.oppPoint q.1) < toLex (integral.oppPoint q.2)
  · have e1 : integral.oppChord q = (integral.oppPoint q.1, integral.oppPoint q.2) := if_pos hc
    rw [e1]
    unfold integral.oppChord
    rw [integral.oppPoint_oppPoint h1.1 h1.2, integral.oppPoint_oppPoint h2.1 h2.2, if_pos hlt]
  · have e1 : integral.oppChord q = (integral.oppPoint q.2, integral.oppPoint q.1) := if_neg hc
    rw [e1]
    unfold integral.oppChord
    rw [integral.oppPoint_oppPoint h1.1 h1.2, integral.oppPoint_oppPoint h2.1 h2.2,
      if_neg (not_lt.2 hlt.le)]

/-! ### The pairings -/

section Pairings

variable {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {m : ℕ}

/-- The diagram of the pairing of a link given by a pairing of the reversed link at pairwise
different levels: if `w` is a Gauss code of the diagram of the pairing of the reversed link,
then the words of `w` read backwards form a Gauss code of the diagram of the pairing of the
link. -/
theorem integral.ofEndpoints_oppChord {τ : Fin m → ℝ} (hτ : Function.Injective τ)
    {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)} (hP : ∀ j, integral.IsChord L' (τ j) (P j))
    {w : Fin n → List ℕ} (hw : IsCode w)
    (hD : ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = OnCircles.mk w hw) :
    ofEndpoints (fun j b => bif b then (integral.oppChord (P j)).2
        else (integral.oppChord (P j)).1) =
      OnCircles.mk (fun c => (w c).reverse) hw.reverse := by
  have hinj := integral.feet_injective L' hτ hP
  have hr : ∀ j b, 0 ≤ (bif b then (P j).2 else (P j).1).2 ∧
      (bif b then (P j).2 else (P j).1).2 < 2 * Real.pi := by
    intro j b
    cases b
    · exact (hP j).1
    · exact (hP j).2.1
  have hinj' : ∀ j s j' s', integral.oppPoint (bif s then (P j).2 else (P j).1) =
      integral.oppPoint (bif s' then (P j').2 else (P j').1) → j = j' ∧ s = s' := by
    intro j s j' s' h
    have h2 := congrArg integral.oppPoint h
    rw [integral.oppPoint_oppPoint (hr j s).1 (hr j s).2,
      integral.oppPoint_oppPoint (hr j' s').1 (hr j' s').2] at h2
    exact hinj j s j' s' h2
  have h1 := ofEndpoints_relabel
    (fun j b => integral.oppPoint (bif b then (P j).2 else (P j).1)) hinj' 1
    fun j => decide (¬ toLex (integral.oppPoint (P j).1) < toLex (integral.oppPoint (P j).2))
  have h2 : (fun j b => bif b then (integral.oppChord (P j)).2
      else (integral.oppChord (P j)).1) =
      fun j s => integral.oppPoint (bif (xor (decide (¬ toLex (integral.oppPoint (P j).1) <
        toLex (integral.oppPoint (P j).2))) s) then (P j).2 else (P j).1) := by
    funext j b
    unfold integral.oppChord
    by_cases hc : toLex (integral.oppPoint (P j).1) < toLex (integral.oppPoint (P j).2)
    · cases b <;> simp [hc]
    · cases b <;> simp [hc]
  rw [h2]
  refine Eq.trans h1 ?_
  exact ofEndpoints_toIcoMod_neg Real.two_pi_pos
    (fun j b => bif b then (P j).2 else (P j).1) hinj (fun j s => (hr j s).1)
    (fun j s => (hr j s).2) hw hD

/-- The pairing of a link given by a pairing of the reversed link at pairwise different levels
whose diagram has the Gauss code `w`: it is a pairing at the same levels, and the words of `w`
read backwards form a Gauss code of its diagram. -/
theorem integral.oppChord_mem_pairings (h : ∀ i s, L' i s = L i (-s)) {w w' : Fin n → List ℕ}
    (hw : IsCode w) (hw' : IsCode w') (hww' : ∀ c, w' c = (w c).reverse) {τ : Fin m → ℝ}
    (hτ : Function.Injective τ) {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}
    (hP : P ∈ integral.pairings L' (OnCircles.mk w hw) τ) :
    (fun j => integral.oppChord (P j)) ∈ integral.pairings L (OnCircles.mk w' hw') τ := by
  refine ⟨fun j => integral.isChord_oppChord h (hP.1 j), ?_⟩
  rw [integral.ofEndpoints_oppChord hτ hP.1 hw hP.2]
  exact Subtype.ext (congrArg codes (funext fun c => (hww' c).symm))

/-- Passing to the corresponding chords is a bijection from the pairings of the reversed link
with the diagram of the Gauss code `w`, at pairwise different levels, onto the pairings of the
link at the same levels with the diagram of the code `w` read backwards. -/
theorem integral.bijOn_pairings_of_neg (h : ∀ i s, L' i s = L i (-s)) {w : Fin n → List ℕ}
    (hw : IsCode w) {τ : Fin m → ℝ} (hτ : Function.Injective τ) :
    BijOn (fun (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) (j : Fin m) => integral.oppChord (P j))
      (integral.pairings L' (OnCircles.mk w hw) τ)
      (integral.pairings L (OnCircles.mk (fun c => (w c).reverse) hw.reverse) τ) := by
  refine ⟨fun P hP => integral.oppChord_mem_pairings h hw hw.reverse (fun _ => rfl) hτ hP,
    ?_, ?_⟩
  · intro P hP Q hQ hPQ
    funext j
    have h1 := congrArg integral.oppChord (congrFun hPQ j)
    rwa [integral.oppChord_oppChord (hP.1 j).1 (hP.1 j).2.1 (hP.1 j).2.2.2.2,
      integral.oppChord_oppChord (hQ.1 j).1 (hQ.1 j).2.1 (hQ.1 j).2.2.2.2] at h1
  · intro Q hQ
    refine ⟨fun j => integral.oppChord (Q j),
      integral.oppChord_mem_pairings (integral.neg_symm h) hw.reverse hw
        (fun c => (List.reverse_reverse _).symm) hτ hQ, ?_⟩
    funext j
    exact integral.oppChord_oppChord (hQ.1 j).1 (hQ.1 j).2.1 (hQ.1 j).2.2.2.2

/-- A regular level of the reversed link is a regular level of the link. -/
theorem integral.isRegularLevel_of_neg (h : ∀ i s, L' i s = L i (-s)) {τ : ℝ}
    (hτ : integral.IsRegularLevel L' τ) : integral.IsRegularLevel L τ := by
  obtain ⟨⟨p, q, hp, hq⟩, hreg⟩ := hτ
  have hh := integral.height_of_neg h
  refine ⟨⟨(p.1, -p.2), (q.1, -q.2), ?_, ?_⟩, fun i s hs => ?_⟩
  · rw [hh] at hp
    exact hp
  · rw [hh] at hq
    exact hq
  · have h0 : L'.height i (-s) = τ := by
      rw [hh]
      show L.height i (- -s) = τ
      rw [neg_neg]
      exact hs
    have h1 := hreg i (-s) h0
    rw [hh, deriv_comp_neg, neg_neg] at h1
    exact neg_ne_zero.1 h1

/-- A link and its reverse have the same decreasing sequences of regular levels. -/
theorem integral.levels_of_neg (h : ∀ i s, L' i s = L i (-s)) (m : ℕ) :
    integral.levels L' m = integral.levels L m := by
  ext τ
  exact ⟨fun hτ => ⟨hτ.1, fun j => integral.isRegularLevel_of_neg h (hτ.2 j)⟩,
    fun hτ => ⟨hτ.1, fun j => integral.isRegularLevel_of_neg (integral.neg_symm h) (hτ.2 j)⟩⟩

/-- At decreasing regular levels, the integrand of the reversed link for the diagram of the
Gauss code `w` is the integrand of the link for the diagram of the code read backwards. -/
theorem integral.integrand_of_neg (h : ∀ i s, L' i s = L i (-s)) {w : Fin n → List ℕ}
    (hw : IsCode w) {τ : Fin m → ℝ} (hτ : τ ∈ integral.levels L' m) :
    integral.integrand L' m (OnCircles.mk w hw) τ =
      integral.integrand L m (OnCircles.mk (fun c => (w c).reverse) hw.reverse) τ := by
  unfold integral.integrand
  refine finsum_mem_eq_of_bijOn _ (integral.bijOn_pairings_of_neg h hw hτ.1.injective)
    fun P hP => ?_
  unfold integral.weight
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (integral.chordWeight_oppChord h ((hτ.2 j).2 _ _ (hP.1 j).2.2.1)
    ((hτ.2 j).2 _ _ (hP.1 j).2.2.2.1)).symm

/-- The coefficient of the diagram of the Gauss code `w` in the Kontsevich integral of a link run
through backwards is the coefficient of the diagram of the code read backwards in the Kontsevich
integral of the link. -/
theorem integral.coefficient_of_neg (h : ∀ i s, L' i s = L i (-s)) (m : ℕ)
    {w : Fin n → List ℕ} (hw : IsCode w) :
    integral.coefficient L' m (OnCircles.mk w hw) =
      integral.coefficient L m (OnCircles.mk (fun c => (w c).reverse) hw.reverse) := by
  rw [integral.coefficient_eq, integral.coefficient_eq,
    setIntegral_congr_fun (integral.measurableSet_levels L' m)
      (fun τ hτ => integral.integrand_of_neg h hw hτ), integral.levels_of_neg h]

end Pairings

/-- The coefficient of the diagram of the Gauss code `w` in the Kontsevich integral of the
reversed link is the coefficient of the diagram of the code read backwards in the Kontsevich
integral of the link. -/
theorem integral.coefficient_reverse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ)
    {w : Fin n → List ℕ} (hw : IsCode w) :
    integral.coefficient L.reverse m (OnCircles.mk w hw) =
      integral.coefficient L m (OnCircles.mk (fun c => (w c).reverse) hw.reverse) :=
  integral.coefficient_of_neg (fun _ _ => rfl) m hw

end Kontsevich
