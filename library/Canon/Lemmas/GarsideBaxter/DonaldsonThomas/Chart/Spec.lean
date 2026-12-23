/-
The inner coordinates in terms of the flags at the centres and the crossings of the sides.
-/
import Canon.FockGoncharov.HigherTeichmuller.InnerCoordinates
import Canon.Lemmas.FockGoncharov.Atlas.Reconstruction
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Crossing
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.InnerVertices
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.VertexFunctions

/-!
# The chart read at the centres of the faces

With flags `G` at the centres of the faces, a framed local system has the inner coordinates `x`
exactly when the triples are generic with the vertex functions `x` and the crossing of every glued
side is the gluing element of the values of `x` on it.  Every generic system has coordinates, and
they are not zero.

## Main statements

* `GarsideBaxter.DonaldsonThomas.hasInnerCoordinates_iff_edgeCoordinate`,
  `GarsideBaxter.DonaldsonThomas.hasInnerCoordinates_iff`: the two forms of the chart.
* `GarsideBaxter.DonaldsonThomas.HasInnerCoordinates.ne_zero`: the values are not zero.
* `GarsideBaxter.DonaldsonThomas.exists_hasInnerCoordinates_of_isGenericTriple`: existence.
-/

open Cluster Surface FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {L : FramedLocalSystem K m P} {G : F → Fin 3 → Flag K m}
  {x : Cluster.InnerVertex T.side m → K}

/-- The four flags of a glued side at the centre of its first face. -/
abbrev sideQuad (L : FramedLocalSystem K m P) (G : F → Fin 3 → Flag K m)
    (q q' : F × Fin 3) : Fin 4 → Flag K m :=
  ![sideTriple G q 0, (centreCrossing T L q q')⁻¹ • sideTriple G q' 2, sideTriple G q 1,
    sideTriple G q 2]

/-- Every system has flags at the centres of the faces. -/
theorem exists_centreFlags [CompactSpace M] [T2Space M]
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) (L : FramedLocalSystem K m P) :
    ∃ G : F → Fin 3 → Flag K m, ∀ f i, IsCornerFlag T L f i triangleCentre (G f i) := by
  choose G hG using fun f i => exists_isCornerFlag T L f i triangleCentre
  exact ⟨G, hG⟩

variable [T2Space M]

/-- **The chart at the centres**, with edge functions. -/
theorem hasInnerCoordinates_iff_edgeCoordinate
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) :
    HasInnerCoordinates T L x ↔
      (∀ f, IsGenericTriple (G f) ∧ ∀ w, faceValues T x f w = vertexCoordinate (G f) w.1) ∧
        ∀ q q', T.IsMate q q' → ∀ a, 0 < a → a < m →
          sideValues T x q a = edgeCoordinate (sideQuad (T := T) L G q q') a := by
  constructor
  · intro h
    refine ⟨fun f => ?_, fun q q' hq a ha ham => ?_⟩
    · obtain ⟨G', hG', hgen, hx⟩ := h.1 f
      obtain rfl : G' = G f := funext fun i => (hG' i).unique (hG f i)
      refine ⟨hgen, fun w => ?_⟩
      refine (hx (innerFaceVertex T f w) _ rfl ?_).trans ?_
      · intro i
        rw [faceWeight_weightVertex]
        exact (Finset.mem_filter.1 w.2).2 i
      · rw [faceWeight_weightVertex]
    · obtain ⟨f, k⟩ := q
      obtain ⟨g, l⟩ := q'
      obtain ⟨H, h0, h1, h2, h3, hx⟩ := h.2 f g k l hq.2 hq.1
      rw [sideValues, dif_pos ⟨ha, ham, (g, l), hq⟩, hx _ _ rfl (by
        rw [faceWeight_weightVertex, sideWeight_add_two]), faceWeight_weightVertex,
        sideWeight_self]
      set t := classTransport L.localSystem (T.faceClass f triangleCentre (triangleMid k))
      refine Eq.trans ?_ (edgeCoordinate_smul t _ _)
      congr 1
      funext i
      fin_cases i
      · simp [sideTriple, h0.unique ((hG f k).move (triangleMid k)), t]
      · show H 1 = t • (centreCrossing T L (f, k) (g, l))⁻¹ • G g (l + 2)
        rw [h1.unique ((hG g (l + 2)).move (triangleMid l)), centreCrossing,
          classTransport_faceClass_symm g triangleCentre (triangleMid l),
          smul_smul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      · simp [sideTriple, h2.unique ((hG f (k + 1)).move (triangleMid k)), t]
      · simp [sideTriple, h3.unique ((hG f (k + 2)).move (triangleMid k)), t]
  · rintro ⟨hv, he⟩
    refine ⟨fun f => ⟨G f, hG f, (hv f).1, fun v p hvp hp => ?_⟩, fun f g k l hs hne => ?_⟩
    · have hmem : faceWeight p ∈
          (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 := by
        refine Finset.mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2 ?_, hp⟩
        rw [Fin.sum_univ_three]
        exact sum_faceWeight p 0
      rw [← faceValues_eq (x := x) (w := ⟨_, hmem⟩) hvp rfl, (hv f).2]
    · let t := fun (f : F) (k i : Fin 3) =>
        classTransport L.localSystem (T.faceClass f triangleCentre (triangleMid k)) • G f i
      refine ⟨![t f k k, t g l (l + 2), t f k (k + 1), t f k (k + 2)], (hG f k).move _,
        (hG g (l + 2)).move _, (hG f (k + 1)).move _, (hG f (k + 2)).move _,
        fun v p hvp hp => ?_⟩
      have hne' : faceWeight p k ≠ 0 := fun h => by
        have := eq_of_faceWeight_eq_zero h hp
        fin_cases k <;> simp at this
      rw [← sideValues_eq (x := x) hvp hp, he _ _ ⟨hne, hs⟩ _ (Nat.pos_of_ne_zero hne')
        (faceWeight_lt p k), ← edgeCoordinate_smul
        (classTransport L.localSystem (T.faceClass f triangleCentre (triangleMid k)))]
      congr 1
      funext i
      fin_cases i
      · simp [sideTriple, t]
      · show classTransport L.localSystem (T.faceClass f triangleCentre (triangleMid k)) •
          (centreCrossing T L (f, k) (g, l))⁻¹ • G g (l + 2) = _
        rw [centreCrossing, classTransport_faceClass_symm g (triangleMid l) triangleCentre,
          smul_smul, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
        rfl
      · simp [sideTriple, t]
      · simp [sideTriple, t]

/-- The crossing of a glued side carries the two flags at its ends. -/
theorem centreCrossing_smul_ends (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
    {q q' : F × Fin 3} (hq : T.IsMate q q') :
    centreCrossing T L q q' • sideTriple G q 0 = sideTriple G q' 1 ∧
      centreCrossing T L q q' • sideTriple G q 1 = sideTriple G q' 0 := by
  simpa [sideTriple] using ⟨centreCrossing_smul hG hq, centreCrossing_smul_add_one hG hq⟩

/-- The edge functions of a generic glued side are not zero. -/
theorem edgeCoordinate_sideQuad_ne_zero
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) {q q' : F × Fin 3}
    (hq : T.IsMate q q') (hgen : IsGenericTriple (G q.1)) (hgen' : IsGenericTriple (G q'.1))
    {a : ℕ} (ha : 0 < a) (ham : a < m) :
    edgeCoordinate (sideQuad (T := T) L G q q') a ≠ 0 := by
  obtain ⟨h0, h1⟩ := centreCrossing_smul_ends hG hq
  exact (projFrame_crossing (hgen.rotate q.2)
    (isGenericTriple_smul (hgen'.rotate q'.2) (centreCrossing T L q q')⁻¹) (by omega)
    (by rw [inv_smul_eq_iff]; exact h1.symm) (by rw [inv_smul_eq_iff]; exact h0.symm)).1 a ha ham

/-- The crossing of a generic glued side is the gluing element of its edge functions. -/
theorem centreCrossing_eq_crossingElement_sideQuad (hm : 0 < m)
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) {q q' : F × Fin 3}
    (hq : T.IsMate q q') (hgen : IsGenericTriple (G q.1)) (hgen' : IsGenericTriple (G q'.1)) :
    centreCrossing T L q q' = crossingElement (sideTriple G q) (sideTriple G q')
      fun a => edgeCoordinate (sideQuad (T := T) L G q q') a :=
  eq_crossingElement (hgen.rotate q.2) (hgen'.rotate q'.2) hm (centreCrossing_smul_ends hG hq).1
    (centreCrossing_smul_ends hG hq).2

/-- **The chart at the centres**, with gluing elements. -/
theorem hasInnerCoordinates_iff (hm : 0 < m) (hx : ∀ i, x i ≠ 0)
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) :
    HasInnerCoordinates T L x ↔
      (∀ f, IsGenericTriple (G f) ∧ ∀ w, faceValues T x f w = vertexCoordinate (G f) w.1) ∧
        ∀ q q', T.IsMate q q' → centreCrossing T L q q' =
          crossingElement (sideTriple G q) (sideTriple G q') (sideValues T x q) := by
  rw [hasInnerCoordinates_iff_edgeCoordinate hG]
  refine and_congr_right fun hv => forall₂_congr fun q q' => forall_congr' fun hq => ?_
  refine ⟨fun he => ?_, fun he a ha ham => ?_⟩
  · rw [centreCrossing_eq_crossingElement_sideQuad hm hG hq (hv _).1 (hv _).1]
    simp only [crossingElement]
    rw [crossClass_congr fun a ha ham => (he a ha ham).symm]
  · rw [sideQuad, he]
    exact ((crossingElement_spec ((hv _).1.rotate q.2) ((hv _).1.rotate q'.2) hm
      (fun a _ _ => sideValues_ne_zero hx q a)).2.2 a ha ham).symm

namespace HasInnerCoordinates

variable [CompactSpace M]

/-- **Coordinates are not zero.** -/
theorem ne_zero (h : FockGoncharov.HasInnerCoordinates T L x)
    (v : Cluster.InnerVertex T.side m) : x v ≠ 0 := by
  obtain ⟨G, hG⟩ := exists_centreFlags T L
  obtain ⟨hv, he⟩ := (hasInnerCoordinates_iff_edgeCoordinate hG).1 h
  obtain ⟨⟨f, p⟩, hp⟩ := Quot.exists_rep v.1
  by_cases hpos : ∀ i, faceWeight p i ≠ 0
  · have hsum : faceWeight p 0 + faceWeight p 1 + faceWeight p 2 = m := sum_faceWeight p 0
    have hmem : faceWeight p ∈
        (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 := by
      refine Finset.mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2 ?_, hpos⟩
      rwa [Fin.sum_univ_three]
    rw [← faceValues_eq (x := x) (w := ⟨_, hmem⟩) hp.symm rfl, (hv f).2]
    exact vertexCoordinate_ne_zero (hv f).1 ⟨_, hmem⟩
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, k + 2 = i := ⟨i - 2, sub_add_cancel i 2⟩
    have hne : faceWeight p k ≠ 0 := fun h => by
      have := eq_of_faceWeight_eq_zero h hi
      fin_cases k <;> simp at this
    obtain ⟨q', hq'⟩ := exists_isMate_of_innerVertex hp.symm hi
    rw [← sideValues_eq (x := x) hp.symm hi,
      he _ _ hq' _ (Nat.pos_of_ne_zero hne) (faceWeight_lt p k)]
    exact edgeCoordinate_sideQuad_ne_zero hG hq' (hv _).1 (hv _).1 (Nat.pos_of_ne_zero hne)
      (faceWeight_lt p k)

end HasInnerCoordinates

/-- **A system that is generic at every face has coordinates.** -/
theorem exists_hasInnerCoordinates_of_isGenericTriple
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
    (hgen : ∀ f, IsGenericTriple (G f)) :
    ∃ x : Cluster.InnerVertex T.side m → K, HasInnerCoordinates T L x := by
  classical
  let s : F × Fin 3 → ℕ → K := fun q a =>
    if h : ∃ q', T.IsMate q q' then edgeCoordinate (sideQuad (T := T) L G q h.choose) a else 1
  have hs : ∀ q q', T.IsMate q q' → ∀ a, s q a = edgeCoordinate (sideQuad (T := T) L G q q') a :=
    fun q q' hq a => by
    have h : ∃ q', T.IsMate q q' := ⟨q', hq⟩
    simp only [s, dif_pos h, ← hq.unique h.choose_spec]
  obtain ⟨x, hf, hsv⟩ := exists_values (T := T) (m := m) (fun f w => vertexCoordinate (G f) w.1) s
    fun q q' hq a ha ham => by
      rw [hs q q' hq, hs q' q hq.symm]
      have hm : 0 < m := by omega
      obtain ⟨h0, h1⟩ := centreCrossing_smul_ends hG hq
      have e := centreCrossing_eq_crossingElement_sideQuad hm hG hq (hgen _) (hgen _)
      have e' := centreCrossing_eq_crossingElement_sideQuad hm hG hq.symm (hgen _) (hgen _)
      have hne : ∀ b, 0 < b → b < m → edgeCoordinate (sideQuad (T := T) L G q q') b ≠ 0 :=
        fun b hb hbm => edgeCoordinate_sideQuad_ne_zero hG hq (hgen _) (hgen _) hb hbm
      rw [centreCrossing_inv q q', e, ← crossingElement_reverse _ _ hne] at e'
      simp only [crossingElement, mul_left_inj, mul_right_inj] at e'
      exact (eq_of_crossClass_eq
        (fun b hb hbm => edgeCoordinate_sideQuad_ne_zero hG hq.symm (hgen _) (hgen _) hb hbm)
        (fun b hb hbm => hne (m - b) (by omega) (by omega)) e'.symm ha ham)
  exact ⟨x, (hasInnerCoordinates_iff_edgeCoordinate hG).2 ⟨fun f => ⟨hgen f, hf f⟩,
    fun q q' hq a ha ham => (hsv q ⟨q', hq⟩ a ha ham).trans (hs q q' hq a)⟩⟩

end GarsideBaxter.DonaldsonThomas
