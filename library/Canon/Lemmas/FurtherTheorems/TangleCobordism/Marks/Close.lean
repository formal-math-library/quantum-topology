/-
The marks of a tangle and of the mirror image that closes it, on the closed tangle.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Frame
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Cut
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Tangle

/-!
# The marks of a closed tangle

Let the tangle `T` be closed to a link by the mirror image of the tangle `T₀`, and let codes be
placed on the diagrams of `T` and `T₀`.  The link is then cut into the two diagrams, and marks on
the two tangles are marks on the link.

## Main definitions

* `FurtherTheorems.TangleCobordism.innerCoordinates`, `FurtherTheorems.TangleCobordism.outerCoordinates`:
  the components of `T` and `T₀` on the link.
* `FurtherTheorems.TangleCobordism.exists_cutFrame`: the link is cut into the two diagrams.
-/

open Set KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

open TangleB (proj familyDomain)

section Coordinates

variable {J : Type*} [Finite J] (σ : Equiv.Perm J)

/-- Running on along a piece. -/
theorem vadd_piecePoint_eq (j : J) (u θ : ℝ) :
    θ +ᵥ piecePoint σ j u = piecePoint σ j (u + len σ (cyc σ j) / (2 * Real.pi) * θ) := by
  have h0 : (len σ (cyc σ j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (len_pos σ _).ne'
  have hpi := Real.pi_ne_zero
  rw [← vadd_piecePoint]
  congr 1
  field_simp

variable {k l k₀ l₀ : ℕ} (a b : Fin k ≃ Fin k₀)

/-- The components of `T` on the link. -/
noncomputable def innerCoordinates (l l₀ : ℕ) :
    TangleCoordinates k l (CirclePoint (numCyc (closePerm l l₀ a b))) where
  pt := innerPoint l₀ a b
  rate x := Sum.elim (fun _ => 3) (fun _ => 1) x *
    (len (closePerm l l₀ a b) (cyc (closePerm l l₀ a b) (Sum.inl x)) / (2 * Real.pi))
  rate_pos x := mul_pos (by rcases x with i | j <;> simp)
    (div_pos (Nat.cast_pos.2 (len_pos _ _)) Real.two_pi_pos)
  vadd_pt x s θ := by
    refine (vadd_piecePoint_eq _ _ _ _).trans (congrArg _ ?_)
    rcases x with i | j
    · simp only [innerTime, Sum.elim_inl]
      ring
    · simp only [innerTime, Sum.elim_inr, one_mul]
  pt_eq_iff {x y s t} hs ht := by
    refine ⟨innerPoint_injective hs ht, ?_⟩
    rintro ⟨rfl, h⟩
    rcases x with i | j
    · exact congrArg _ h
    · refine (piecePoint_closed rfl s).trans (Eq.trans ?_ (piecePoint_closed rfl t).symm)
      exact congrArg _ (Int.fract_eq_fract.2 h)

/-- The components of `T₀` on the link, where they are run backwards. -/
noncomputable def outerCoordinates (l l₀ : ℕ) :
    TangleCoordinates k₀ l₀ (Backwards (CirclePoint (numCyc (closePerm l l₀ a b)))) where
  pt := outerPoint l a b
  rate x := Sum.elim (fun _ => 3) (fun _ => 1) x *
    (len (closePerm l l₀ a b) (cyc (closePerm l l₀ a b) (Sum.inr x)) / (2 * Real.pi))
  rate_pos x := mul_pos (by rcases x with i | j <;> simp)
    (div_pos (Nat.cast_pos.2 (len_pos _ _)) Real.two_pi_pos)
  vadd_pt x s θ := by
    refine (vadd_piecePoint_eq _ _ _ (-θ)).trans (congrArg _ ?_)
    rcases x with i | j
    · simp only [outerTime, Sum.elim_inl]
      ring
    · simp only [outerTime, Sum.elim_inr]
      ring
  pt_eq_iff {x y s t} hs ht := by
    refine ⟨outerPoint_injective hs ht, ?_⟩
    rintro ⟨rfl, h⟩
    rcases x with i | j
    · exact congrArg (fun s => piecePoint _ _ (outerTime _ s)) h
    · refine (piecePoint_closed rfl (-s)).trans (Eq.trans ?_ (piecePoint_closed rfl (-t)).symm)
      obtain ⟨z, hz⟩ := h
      exact congrArg _ (Int.fract_eq_fract.2 ⟨-z, by push_cast; linarith⟩)

end Coordinates

section Ends

variable {k l k₀ l₀ m m' : ℕ} {T₀ : TangleB k₀ l₀} {T : TangleB k l} {a b : Fin k ≃ Fin k₀}
  {D₀ D : TangleB.PD m m'} {o₀ : D₀.Orientation} {o : D.Orientation}
  {comp₀ : D₀.Dart → Fin k₀ ⊕ Fin l₀} {par₀ : D₀.Dart → ℝ} {comp : D.Dart → Fin k ⊕ Fin l}
  {par : D.Dart → ℝ}

/-- The end points of a code on the bottom, and those on the top, are the end points of the tangle
there. -/
theorem range_fst_endPoint (hm : D.IsMarking o T comp par) :
    (range fun i => (T.curve (comp (.inr (.inl i))) (par (.inr (.inl i)))).1) =
        Prod.fst '' {p ∈ range T.endPoint | p.2.2 = 0} ∧
      (range fun i => (T.curve (comp (.inr (.inr i))) (par (.inr (.inr i)))).1) =
        Prod.fst '' {p ∈ range T.endPoint | p.2.2 = T.height} := by
  have hm' : TangleB.RawPD.IsMarking D.toRaw o.toRaw T comp par := hm
  constructor
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨i, rfl⟩
      obtain ⟨e, -, -, -, h1, h2⟩ := hm'.exists_endPoint (.inl i)
      exact ⟨_, ⟨⟨e, rfl⟩, h2⟩, congrArg Prod.fst h1.symm⟩
    · rintro _ ⟨_, ⟨⟨e, rfl⟩, h1⟩, rfl⟩
      obtain ⟨i, hi⟩ := hm.2.2.2.2.2.2.2.2.1 e h1
      exact ⟨i, congrArg Prod.fst hi⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨i, rfl⟩
      obtain ⟨e, -, -, -, h1, h2⟩ := hm'.exists_endPoint (.inr i)
      exact ⟨_, ⟨⟨e, rfl⟩, h2⟩, congrArg Prod.fst h1.symm⟩
    · rintro _ ⟨_, ⟨⟨e, rfl⟩, h1⟩, rfl⟩
      obtain ⟨i, hi⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1 e h1
      exact ⟨i, congrArg Prod.fst hi⟩

/-- The end points of `T` are those of `T₀`. -/
theorem EndsAgree.endPoint_eq (he : EndsAgree T₀ T a b) (e : Fin k × Bool) :
    T.endPoint e = T₀.endPoint (if e.2 then b e.1 else a e.1, e.2) := by
  rcases e with ⟨i, _ | _⟩
  · simpa [TangleB.endPoint] using he.start i
  · simpa [TangleB.endPoint] using he.stop i

/-- The end points of the two codes are at the same places, and the arcs run there in the same
direction. -/
theorem EndsAgree.exists_end (he : EndsAgree T₀ T a b) (hm₀ : D₀.IsMarking o₀ T₀ comp₀ par₀)
    (hm : D.IsMarking o T comp par) (q : Fin m ⊕ Fin m') :
    ∃ i, (o.out (.inr q) = true ∧ comp (.inr q) = .inl i ∧ par (.inr q) = 0 ∧
        o₀.out (.inr q) = true ∧ comp₀ (.inr q) = .inl (a i) ∧ par₀ (.inr q) = 0) ∨
      (o.out (.inr q) = false ∧ comp (.inr q) = .inl i ∧ par (.inr q) = 1 ∧
        o₀.out (.inr q) = false ∧ comp₀ (.inr q) = .inl (b i) ∧ par₀ (.inr q) = 1) := by
  have hm' : TangleB.RawPD.IsMarking D.toRaw o.toRaw T comp par := hm
  have hm₀' : TangleB.RawPD.IsMarking D₀.toRaw o₀.toRaw T₀ comp₀ par₀ := hm₀
  have hr : range T.endPoint = range T₀.endPoint := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨e, rfl⟩
      exact ⟨_, (he.endPoint_eq e).symm⟩
    · rintro _ ⟨⟨i, s⟩, rfl⟩
      refine ⟨(if s then b.symm i else a.symm i, s), (he.endPoint_eq _).trans ?_⟩
      cases s <;> simp
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := hm'.exists_endPoint q
  obtain ⟨e₀, h1₀, h2₀, h3₀, h4₀, h5₀⟩ := hm₀'.exists_endPoint q
  have h6 : (T.endPoint e).1 = (T₀.endPoint e₀).1 := by
    have h7 := range_fst_endPoint hm
    have h8 := range_fst_endPoint hm₀
    rw [hr, he.height] at h7
    rw [← h4, ← h4₀]
    rcases q with i | i
    · exact congrFun ((StrictMono.range_inj hm.2.2.2.2.2.2.2.1 hm₀.2.2.2.2.2.2.2.1).1
        (h7.1.trans h8.1.symm)) i
    · exact congrFun ((StrictMono.range_inj hm.2.2.2.2.2.2.2.2.2.2.1
        hm₀.2.2.2.2.2.2.2.2.2.2.1).1 (h7.2.trans h8.2.symm)) i
  have h7 : T.endPoint e = T₀.endPoint e₀ := by
    refine Prod.ext h6 (Prod.ext ?_ ?_)
    · exact (T.endPoint_mem_endLines e).2.2.1.trans (T₀.endPoint_mem_endLines e₀).2.2.1.symm
    · rw [h5, h5₀, he.height]
  obtain rfl := T₀.endPoint_injective ((he.endPoint_eq e).symm.trans h7)
  rcases e with ⟨i, _ | _⟩
  · exact ⟨i, Or.inl ⟨h3, h1, h2, h3₀, h1₀, h2₀⟩⟩
  · exact ⟨i, Or.inr ⟨h3, h1, h2, h3₀, h1₀, h2₀⟩⟩

end Ends

section Cut

variable {k l k₀ l₀ m m' : ℕ} {a b : Fin k ≃ Fin k₀}

/-- On the piece of an arc, the points of the tangles are those of its middle third. -/
theorem mem_Icc_of_piecePoint_eq {x : CirclePoint (numCyc (closePerm l l₀ a b))}
    (hx : (∃ y, ∃ s ∈ familyDomain y, innerPoint l₀ a b y s = x) ∨
      ∃ y, ∃ s ∈ familyDomain y, outerPoint l a b y s = x)
    {j : (Fin k ⊕ Fin l) ⊕ (Fin k₀ ⊕ Fin l₀)} (hj : closePerm l l₀ a b j ≠ j) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) (h : piecePoint (closePerm l l₀ a b) j u = x) :
    u ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
  rcases hx with ⟨i | i, s, hs, rfl⟩ | ⟨i | i, s, hs, rfl⟩
  · have hs : s ∈ Icc (0 : ℝ) 1 := hs
    obtain ⟨-, rfl⟩ := piecePoint_injective (u' := (s + 1) / 3) hu
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ h
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · obtain ⟨rfl, -⟩ := piecePoint_injective hu ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
      (h.trans (piecePoint_closed rfl s))
    exact absurd rfl hj
  · have hs : s ∈ Icc (0 : ℝ) 1 := hs
    obtain ⟨-, rfl⟩ := piecePoint_injective (u' := (2 - s) / 3) hu
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ h
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · obtain ⟨rfl, -⟩ := piecePoint_injective hu ⟨Int.fract_nonneg (-s), Int.fract_lt_one (-s)⟩
      (h.trans (piecePoint_closed rfl (-s)))
    exact absurd rfl hj

/-- From the end of an arc one comes to the next arc, and to no point of the tangles before. -/
theorem runs_piecePoint {S : Set (CirclePoint (numCyc (closePerm l l₀ a b)))}
    (hS : ∀ x ∈ S, (∃ y, ∃ s ∈ familyDomain y, innerPoint l₀ a b y s = x) ∨
      ∃ y, ∃ s ∈ familyDomain y, outerPoint l a b y s = x)
    {j : (Fin k ⊕ Fin l) ⊕ (Fin k₀ ⊕ Fin l₀)} (hj : closePerm l l₀ a b j ≠ j) :
    Runs S (piecePoint (closePerm l l₀ a b) j (2 / 3))
      (piecePoint (closePerm l l₀ a b) (closePerm l l₀ a b j) (1 / 3)) := by
  have h1 : ∀ u, piecePoint (closePerm l l₀ a b) j (u + 1) =
      piecePoint (closePerm l l₀ a b) (closePerm l l₀ a b j) u := fun u => by
    have h1 := piecePoint_add_int (closePerm l l₀ a b) j u 1
    rwa [Int.cast_one, zpow_one] at h1
  have h0 : 0 < (len (closePerm l l₀ a b) (cyc (closePerm l l₀ a b) j) / (2 * Real.pi) : ℝ) :=
    div_pos (Nat.cast_pos.2 (len_pos _ _)) Real.two_pi_pos
  refine ⟨2 / 3 / (len (closePerm l l₀ a b) (cyc (closePerm l l₀ a b) j) / (2 * Real.pi)),
    div_pos (by norm_num) h0, ?_, fun θ hθ h => ?_⟩
  · rw [vadd_piecePoint_eq, mul_div_cancel₀ _ h0.ne', ← h1]
    norm_num
  · rw [vadd_piecePoint_eq] at h
    have h2 := mul_pos h0 hθ.1
    have h3 := (lt_div_iff₀' h0).1 hθ.2
    generalize (len (closePerm l l₀ a b) (cyc (closePerm l l₀ a b) j) / (2 * Real.pi) : ℝ) * θ = u
      at h h2 h3
    rcases lt_or_ge (2 / 3 + u) 1 with h4 | h4
    · have h5 := mem_Icc_of_piecePoint_eq (hS _ h) hj ⟨by linarith, h4⟩ rfl
      linarith [h5.2]
    · have h5 := mem_Icc_of_piecePoint_eq (hS _ h) (j := closePerm l l₀ a b j)
        (u := 2 / 3 + u - 1) (fun h => hj ((closePerm l l₀ a b).injective h))
        ⟨by linarith, by linarith⟩ (by rw [← h1, sub_add_cancel])
      linarith [h5.1]

variable {ε : Fin m ⊕ Fin m' → Bool} {T₀ : TangleB k₀ l₀} {T : TangleB k l} {D₀ D : MarkedCode ε}
  {comp₀ : D₀.code.Dart → Fin k₀ ⊕ Fin l₀} {par₀ : D₀.code.Dart → ℝ}
  {comp : D.code.Dart → Fin k ⊕ Fin l} {par : D.code.Dart → ℝ} (h₀ : HasRays T₀) (h : HasRays T)
  (he : EndsAgree T₀ T a b) (hg₀ : T₀.HasGenericProjection) (hg : T.HasGenericProjection)

/-- The link is cut into the diagram of `T` and the mirror image of that of `T₀`. -/
theorem exists_cutFrame (hm₀ : D₀.code.IsMarking D₀.orientation T₀ comp₀ par₀)
    (hm : D.code.IsMarking D.orientation T comp par)
    (loop₀ : Fin D₀.code.loops ≃ {j : Fin l₀ // ∀ s, proj (T₀.circle j s) ∉ T₀.crossings})
    (loop : Fin D.code.loops ≃ {j : Fin l // ∀ s, proj (T.circle j s) ∉ T.crossings}) :
    ∃ C : CutFrame (closeFrame h₀ h he hg₀ hg) D₀ D,
      C.outer = (outerCoordinates a b l l₀).placement hm₀ loop₀ ∧
        C.inner = (innerCoordinates a b l l₀).placement hm loop := by
  obtain ⟨C, h1, h2⟩ := exists_closureCode h₀ h he hg₀ hg hm₀ hm
  have h3 : ∀ x ∈ ((innerCoordinates a b l l₀).placement hm loop).points ∪
      ((outerCoordinates a b l l₀).placement hm₀ loop₀).points,
      (∃ y, ∃ s ∈ familyDomain y, innerPoint l₀ a b y s = x) ∨
        ∃ y, ∃ s ∈ familyDomain y, outerPoint l a b y s = x := by
    rintro x (hx | hx)
    · exact Or.inl ((innerCoordinates a b l l₀).exists_pt_of_mem_points hm loop hx)
    · exact Or.inr ((outerCoordinates a b l l₀).exists_pt_of_mem_points hm₀ loop₀ hx)
  exact ⟨{
    code := C
    outer := (outerCoordinates a b l l₀).placement hm₀ loop₀
    inner := (innerCoordinates a b l l₀).placement hm loop
    dart_outer := h1
    dart_inner := h2
    disjoint := fun x hx hx' => by
      obtain ⟨y, s, hs, rfl⟩ := (innerCoordinates a b l l₀).exists_pt_of_mem_points hm loop hx
      obtain ⟨z, t, ht, h4⟩ := (outerCoordinates a b l l₀).exists_pt_of_mem_points hm₀ loop₀ hx'
      exact innerPoint_ne_outerPoint hs ht h4.symm
    exists_point := fun i => by
      obtain ⟨j, u, -, h4⟩ := exists_piecePoint_eq (closePerm l l₀ a b) (circlePoint i 0)
      obtain rfl : cyc (closePerm l l₀ a b) j = i := congrArg Sigma.fst h4
      rcases j with x | x
      · obtain ⟨s, hs⟩ := (innerCoordinates a b l l₀).exists_mem_points hm hg loop x
        exact ⟨_, Or.inl hs⟩
      · obtain ⟨s, hs⟩ := (outerCoordinates a b l l₀).exists_mem_points hm₀ hg₀ loop₀ x
        exact ⟨_, Or.inr hs⟩
    runs_end := fun q hq => by
      obtain ⟨i, h4 | ⟨-, h4, h5, -, h6, h7⟩⟩ := he.exists_end hm₀ hm q
      · simp [h4.1] at hq
      have h8 : innerPoint l₀ a b (.inl i) 1 =
          piecePoint (closePerm l l₀ a b) (.inl (.inl i)) (2 / 3) := by
        norm_num [innerPoint, innerTime]
      have h9 : outerPoint l a b (.inl (b i)) 1 =
          piecePoint (closePerm l l₀ a b) (.inr (.inl (b i))) (1 / 3) := by
        norm_num [outerPoint, outerTime]
      show Runs _ (innerPoint l₀ a b (comp (.inr q)) (par (.inr q)))
        (outerPoint l a b (comp₀ (.inr q)) (par₀ (.inr q)))
      rw [h4, h5, h6, h7, h8, h9]
      exact runs_piecePoint h3 (j := .inl (.inl i)) Sum.inr_ne_inl
    runs_start := fun q hq => by
      obtain ⟨i, ⟨-, h4, h5, -, h6, h7⟩ | h4⟩ := he.exists_end hm₀ hm q
      swap
      · simp [h4.1] at hq
      have h8 : innerPoint l₀ a b (.inl i) 0 =
          piecePoint (closePerm l l₀ a b) (closePerm l l₀ a b (.inr (.inl (a i)))) (1 / 3) := by
        norm_num [innerPoint, innerTime, closePerm]
      have h9 : outerPoint l a b (.inl (a i)) 0 =
          piecePoint (closePerm l l₀ a b) (.inr (.inl (a i))) (2 / 3) := by
        norm_num [outerPoint, outerTime]
      show Runs _ (outerPoint l a b (comp₀ (.inr q)) (par₀ (.inr q)))
        (innerPoint l₀ a b (comp (.inr q)) (par (.inr q)))
      rw [h4, h5, h6, h7, h8, h9]
      exact runs_piecePoint h3 Sum.inl_ne_inr }, rfl, rfl⟩

end Cut

end FurtherTheorems.TangleCobordism
