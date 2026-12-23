/-
Transports and line integrals of the pieces as holonomies of segments.
-/
import Canon.Lemmas.Jacobi.Strands.Segment
import Canon.Lemmas.Jacobi.Strands.Sweep.Instance
import Canon.Lemmas.Jacobi.Strands.Sweep.Sides
import Canon.Lemmas.Jacobi.Strands.Symmetry.Weight

/-!
# Segments of a plane of feet in the field of the pieces

At a level the transport of the pieces is the holonomy of the segment at this level, and along a
line that is nowhere level it is that of the segment on the line.  So the sweep equates two paths
of segments.

## Main results

* `Jacobi.Strands.iterated_congr_ae`
* `Jacobi.Strands.transport_planeField`, `Jacobi.Strands.alongLine_planeField`
* `Jacobi.Strands.holonomy_sweep`: the two paths around a trapezium.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

/-- Families that agree almost everywhere have the same iterated integrals. -/
theorem iterated_congr_ae {ι : Type*} {X : ι → Type*} [∀ i, MeasureSpace (X i)]
    {g π g' π' : ∀ i, X i → ℝ} (hg : ∀ i, ∀ᵐ x, g' i x = g i x)
    (hπ : ∀ i, ∀ᵐ x, g i x ≠ 0 → π' i x = π i x) (h : IsDensityFamily g π)
    (h' : IsDensityFamily g' π') (L : List ι) (a b : ℝ) :
    iterated g' π' L a b = iterated g π L a b := by
  induction L generalizing a with
  | nil => rfl
  | cons i L ih =>
    rw [iterated_cons_eq_indicator h', iterated_cons_eq_indicator h]
    refine integral_congr_ae ?_
    filter_upwards [hg i, hπ i] with x hx hx'
    by_cases h0 : g i x = 0
    · simp [indicator_apply, hx, h0]
    · simp [indicator_apply, hx, hx' h0, ih]

variable {n : ℕ} {p v w : Feet n} {D : ℕ}

/-- The lists of bounded pieces of a degree give all lists of this degree. -/
theorem sum_lists_planeField {M : Type*} [AddCommMonoid M] {N : ℕ} (hN : N ≤ D)
    (f : List (Piece n) → M) :
    ∑ L ∈ (planeField p v w D).lists N, f (L.map Subtype.val) =
      ∑ L ∈ (finite_pieceLists (n := n) N).toFinset, f L := by
  have hdeg : ∀ L : List (BoundedPiece n D),
      (L.map (planeField p v w D).deg).sum = ((L.map Subtype.val).map Piece.degree).sum := fun L => by
    rw [List.map_map]
    rfl
  refine Finset.sum_bij (fun L _ => L.map Subtype.val) ?_ ?_ ?_ fun _ _ => rfl
  · intro L hL
    rw [Sweep.Field.mem_lists, hdeg] at hL
    rw [Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact hL
  · intro L _ L' _ h
    exact List.map_injective_iff.2 Subtype.val_injective h
  · intro L hL
    rw [Set.Finite.mem_toFinset, mem_ofPred_eq] at hL
    have hle : ∀ P ∈ L, P.degree ≤ D := fun P hP =>
      (hL ▸ List.le_sum_of_mem (List.mem_map_of_mem hP) : P.degree ≤ N).trans hN
    obtain ⟨L', rfl⟩ : L ∈ range (List.map (Subtype.val : BoundedPiece n D → Piece n)) := by
      rw [range_list_map]
      exact fun P hP => ⟨⟨P, hle P hP⟩, rfl⟩
    exact ⟨L', by rw [Sweep.Field.mem_lists, hdeg]; exact hL, rfl⟩

theorem prod_value_planeField (L : List (BoundedPiece n D)) :
    (L.map (planeField p v w D).value).prod = ((L.map Subtype.val).map Piece.value).prod := by
  rw [List.map_map]
  rfl

/-- Iterated integrals of pieces by lists of bounded pieces. -/
theorem iterated_map_val (p v : Feet n) (L : List (BoundedPiece n D)) (a b : ℝ) :
    iterated (pieceDensity p v) (pieceParameter p v) (L.map Subtype.val) a b =
      iterated (fun i : BoundedPiece n D => pieceDensity p v i.1)
        (fun i : BoundedPiece n D => pieceParameter p v i.1) L a b := by
  induction L generalizing a with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons, iterated, iterated]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ih]

theorem isDensityFamily_boundedPiece (p v : Feet n) :
    IsDensityFamily (fun i : BoundedPiece n D => pieceDensity p v i.1)
      (fun i : BoundedPiece n D => pieceParameter p v i.1) :=
  ⟨fun i => (isDensityFamily_piece p v).integrable i.1,
    fun i => (isDensityFamily_piece p v).measurable i.1,
    fun i => (isDensityFamily_piece p v).level i.1⟩

section Flat

variable (hgen : ∀ a b, v a = v b → w a = w b) (hC : CrossingIdentity p v w D)
include hgen hC

/-- **The transport at a level is the holonomy of its segment.** -/
theorem transport_planeField {N : ℕ} (hN : N ≤ D)
    (φ : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) →ₗ[ℝ] ℝ) (τ a b : ℝ) :
    (planeField p v w D).transport φ N τ a b = φ (holonomyTerm (p + τ • w) v N a b) := by
  rw [holonomyTerm, map_sum, ← sum_lists_planeField (p := p) (v := v) (w := w) hN]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, smul_eq_mul, prod_value_planeField, iterated_map_val]
  congr 1
  refine (iterated_congr_ae (fun i => ae_of_all _ fun u => ?_) (fun i => ae_of_all _ fun u hu => ?_)
    ((isFlat_planeField hgen hC).isDensityFamily τ) (isDensityFamily_boundedPiece _ _) L a b).symm
  · exact pieceDensity_level i.1 τ u
  · exact pieceParameter_level τ hu

omit hC in
/-- A line crossing `(l.1 + l.2 τ, τ)` meets it where the segment has its configuration. -/
theorem ae_crossWeight_eq (l : ℝ × ℝ) (P : BoundedPiece n D) :
    ∀ᵐ u, (planeField p v w D).crossWeight l P u =
        pieceDensity (feetAt p v w (l.1, 0)) (feetVelocity v w (l.2, 1)) P.1 u ∧
      ((planeField p v w D).crossWeight l P u ≠ 0 →
        pieceParameter (feetAt p v w (l.1, 0)) (feetVelocity v w (l.2, 1)) P.1 u =
          (planeField p v w D).crossTime l P u) := by
  have hdir : ∀ᵐ u : Coord P.1.t (P.1.s + 1), pieceRate p v w P.1 u = 0 →
      (∃ S, IsRigid P.1.col P.1.graph S) ∨ (pieceSystem p v w P.1).direction u = 0 := by
    by_cases hR : ∀ S', ¬IsRigid P.1.col P.1.graph S'
    · filter_upwards [ae_direction_eq_zero p v w P.1.col P.1.graph
        (Invariance.isEdgeDirection_edgeTails P.1.graph) hgen (linked_piece P.1) hR] with u hu hr
      exact Or.inr (hu hr)
    · push Not at hR
      exact ae_of_all _ fun u _ => Or.inl hR
  filter_upwards [hdir] with u hu
  have hd : ((l.2, 1) : ℝ × ℝ) ≠ 0 := by simp
  set F := planeField p v w D
  set L := pieceSystem p v w P.1 with hL
  set γ : PlaneCoord P.1.t (P.1.s + 1) →ᵃ[ℝ] ℝ := lineForm (l.1, 0) (l.2, 1)
  rw [pieceDensity_line p v w (l.1, 0) (l.2, 1) hd P.1 u]
  have hdet : (L.borderedMatrix γ u).det =
      l.2 * pieceRate p v w P.1 u - L.direction u (Sum.inr 0) := by
    rw [← L.linear_direction, linear_lineForm]
    simp only [one_mul, hL, pieceRate, levelRate]
  by_cases hr : pieceRate p v w P.1 u = 0
  · have hzero : F.crossWeight l P u = 0 := by
      have h0 : F.density P (F.crossTime l P u) u = 0 := by
        change pieceCrossDensity p v w P.1 (levelMap _) u = 0
        simp [crossDensity, ← levelRate_eq_det,
          show levelRate p v w P.1.col P.1.graph P.1.graph.edgeTails u = 0 from hr]
      simp [Sweep.Field.crossWeight, h0]
    refine ⟨?_, fun h => absurd hzero h⟩
    rw [hzero]
    rcases hu hr with ⟨S, hS⟩ | hd0
    · by_cases hdet0 : (L.borderedMatrix γ u).det = 0
      · simp [crossDensity, γ, ← hL, hdet0]
      obtain ⟨h₀, hh₀⟩ := hS.2.1
      have hz : ∃ c, SignType.sign (planeConstraint p v w P.1.col P.1.graph c
          (L.crossing γ u)) = 0 :=
        ⟨Sum.inl h₀, sign_eq_zero_iff.2 (planeDiff_eq_zero_of_isRigid p v w P.1.col P.1.graph hS
          hh₀ hdet0 (LineSystem.onLine_crossing hdet0).1)⟩
      rw [crossDensity, orientedWeight, if_pos hz, mul_zero, neg_zero]
    · have : (L.borderedMatrix γ u).det = 0 := by
        rw [← L.linear_direction, hd0, map_zero]
      simp [crossDensity, γ, ← hL, this]
  · set σ := (F.line P u).2 with hσ
    have hσ' : σ = L.direction u (Sum.inr 0) / pieceRate p v w P.1 u := rfl
    have hprod : (L.borderedMatrix γ u).det = pieceRate p v w P.1 u * (l.2 - σ) := by
      rw [hdet, hσ', mul_sub, mul_div_cancel₀ _ hr]
      ring
    have hweight : F.crossWeight l P u = Real.sign (l.2 - σ) *
        pieceCrossDensity p v w P.1 (levelMap (F.crossTime l P u)) u := rfl
    by_cases hne : l.2 - σ = 0
    · have h0 : (L.borderedMatrix γ u).det = 0 := by rw [hprod, hne, mul_zero]
      rw [hweight, hne, Real.sign_zero, zero_mul]
      refine ⟨?_, fun h => absurd rfl h⟩
      simp [crossDensity, γ, ← hL, h0]
    have hdet0 : (L.borderedMatrix γ u).det ≠ 0 := hprod ▸ mul_ne_zero hr hne
    set τ := F.crossTime l P u
    have hpar : (L.crossing (levelMap τ) u) (Sum.inr 0) = l.1 + l.2 * τ := by
      rw [← param_planeField P τ u]
      exact F.lineAt_crossTime l P u fun e => hne (sub_eq_zero.2 e.symm)
    have hlev : (L.crossing (levelMap τ) u) (Sum.inr 1) = τ := by
      have := (LineSystem.onLine_crossing (det_levelMap_ne_zero hr τ)).2
      rwa [levelMap_apply, sub_eq_zero] at this
    have hsame : L.crossing γ u = L.crossing (levelMap τ) u := by
      refine (LineSystem.eq_crossing hdet0
        (LineSystem.onLine_crossing (det_levelMap_ne_zero hr τ)).1 ?_).symm
      rw [lineForm_apply, hlev, hpar]
      ring
    have hsign : Real.sign (pieceRate p v w P.1 u * (l.2 - σ)) =
        Real.sign (pieceRate p v w P.1 u) * Real.sign (l.2 - σ) := by
      rcases lt_or_gt_of_ne hr with h1 | h1 <;> rcases lt_or_gt_of_ne hne with h2 | h2
      · rw [Real.sign_of_neg h1, Real.sign_of_neg h2, Real.sign_of_pos (mul_pos_of_neg_of_neg h1 h2)]
        norm_num
      · rw [Real.sign_of_neg h1, Real.sign_of_pos h2,
          Real.sign_of_neg (mul_neg_of_neg_of_pos h1 h2), mul_one]
      · rw [Real.sign_of_pos h1, Real.sign_of_neg h2,
          Real.sign_of_neg (mul_neg_of_pos_of_neg h1 h2), one_mul]
      · rw [Real.sign_of_pos h1, Real.sign_of_pos h2, Real.sign_of_pos (mul_pos h1 h2), one_mul]
    refine ⟨?_, fun _ => ?_⟩
    · rw [hweight]
      simp only [pieceCrossDensity, crossDensity, ← levelRate_eq_det, γ, hL] at *
      rw [hprod, hsign, hsame]
      ring
    · have := (pieceParameter_line p v w (l.1, 0) (l.2, 1) hd P.1 hdet0).2
      rw [show (planeSystem p v w P.1.col P.1.graph P.1.graph.edgeTails).crossing
        (lineForm (l.1, 0) (l.2, 1)) u = L.crossing γ u from rfl, hsame, hlev] at this
      simpa using this.symm

/-- **Along a line the crossings give the holonomy of its segment.** -/
theorem alongLine_planeField (l : ℝ × ℝ) (L : List (BoundedPiece n D)) (x y : ℝ) :
    (planeField p v w D).alongLine l L x y =
      iterated (pieceDensity (feetAt p v w (l.1, 0)) (feetVelocity v w (l.2, 1)))
        (pieceParameter (feetAt p v w (l.1, 0)) (feetVelocity v w (l.2, 1)))
        (L.map Subtype.val) x y := by
  rw [iterated_map_val]
  refine (iterated_congr_ae (fun i => (ae_crossWeight_eq hgen l i).mono fun u h => h.1.symm)
    (fun i => (ae_crossWeight_eq hgen l i).mono fun u h => h.2)
    ((isFlat_planeField hgen hC).isDensityFamily_cross l) (isDensityFamily_boundedPiece _ _)
    L x y).symm

end Flat

/-- **The two paths around a trapezium with two sides at levels.** -/
theorem holonomy_sweep (hgen : ∀ a b, v a = v b → w a = w b)
    (hC : ∀ D, CrossingIdentity p v w D) {l c : ℝ × ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hle : ∀ t ∈ Icc x y, Sweep.lineAt l t ≤ Sweep.lineAt c t)
    (hU : ∀ t ∈ Icc x y, ∀ a ∈ Icc (Sweep.lineAt l t) (Sweep.lineAt c t),
      (a, t) ∈ distinctRegion p v w) :
    holonomy (feetAt p v w (l.1, 0)) (feetVelocity v w (l.2, 1)) x y *
        holonomy (p + y • w) v (Sweep.lineAt l y) (Sweep.lineAt c y) =
      holonomy (p + x • w) v (Sweep.lineAt l x) (Sweep.lineAt c x) *
        holonomy (feetAt p v w (c.1, 0)) (feetVelocity v w (c.2, 1)) x y := by
  refine GradedCompletion.ext fun N => sub_eq_zero.1 <|
    (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_
  set F := planeField p v w N
  have h := isFlat_planeField hgen (hC N)
  -- a sum over the lists of degree at most `N` as a sum over the pairs of degrees
  have hsplit : ∀ f : List (BoundedPiece n N) → ℝ,
      ∑ P ∈ F.belowLists N, f P = ∑ q ∈ Finset.antidiagonal N, ∑ P ∈ F.lists q.1, f P := fun f => by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (f := fun q => ∑ P ∈ F.lists q.1, f P), ← Finset.sum_biUnion]
    · refine Finset.sum_congr (Finset.ext fun P => ?_) fun _ _ => rfl
      simp [Sweep.Field.mem_belowLists, Sweep.Field.mem_lists, Sweep.Field.listDeg]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro P h1 h2
      rw [Sweep.Field.mem_lists] at h1 h2
      exact hab (h1.symm.trans h2)
  have key := h.sweep le_rfl φ (l := l) (c := c) hxy hle hU
  rw [hsplit, hsplit] at key
  rw [map_sub, sub_eq_zero, GradedCompletion.component_mul, GradedCompletion.component_mul]
  simp only [component_holonomy, map_sum]
  rw [← Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (s := Finset.antidiagonal N)
    (t := Finset.antidiagonal N) (g := fun q => φ
      (holonomyTerm (p + x • w) v q.1 (Sweep.lineAt l x) (Sweep.lineAt c x) *
        holonomyTerm (feetAt p v w (c.1, 0)) (feetVelocity v w (c.2, 1)) q.2 x y))
    (f := fun q => φ (holonomyTerm (p + x • w) v q.2 (Sweep.lineAt l x) (Sweep.lineAt c x) *
      holonomyTerm (feetAt p v w (c.1, 0)) (feetVelocity v w (c.2, 1)) q.1 x y))
    (fun q => by simp [add_comm]) fun q _ => rfl]
  refine Eq.trans ?_ (key.trans ?_)
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_antidiagonal] at hq
    have hq1 : q.1 ≤ N := hq ▸ Nat.le_add_right _ _
    conv_lhs =>
      rw [holonomyTerm, ← sum_lists_planeField (p := p) (v := v) (w := w) (D := N) hq1,
        Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hdeg : N - F.listDeg P = q.2 := by
      rw [Sweep.Field.mem_lists] at hP
      simp only [Sweep.Field.listDeg, hP]
      omega
    rw [hdeg, alongLine_planeField hgen (hC N), transport_planeField hgen (hC N) (by omega),
      smul_mul_assoc, map_smul, smul_eq_mul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      prod_value_planeField]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_antidiagonal] at hq
    have hq1 : q.1 ≤ N := hq ▸ Nat.le_add_right _ _
    conv_rhs =>
      rw [show holonomyTerm (feetAt p v w (c.1, 0)) (feetVelocity v w (c.2, 1)) q.1 x y =
          ∑ P ∈ F.lists q.1, iterated (pieceDensity (feetAt p v w (c.1, 0))
              (feetVelocity v w (c.2, 1)))
            (pieceParameter (feetAt p v w (c.1, 0)) (feetVelocity v w (c.2, 1)))
            (P.map Subtype.val) x y • ((P.map Subtype.val).map Piece.value).prod from
          (sum_lists_planeField (p := p) (v := v) (w := w) (D := N) hq1 _).symm,
        Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hdeg : N - F.listDeg P = q.2 := by
      rw [Sweep.Field.mem_lists] at hP
      simp only [Sweep.Field.listDeg, hP]
      omega
    rw [hdeg, alongLine_planeField hgen (hC N), transport_planeField hgen (hC N) (by omega),
      mul_smul_comm, map_smul, smul_eq_mul, LinearMap.comp_apply, LinearMap.mulRight_apply,
      prod_value_planeField, mul_comm]

end Jacobi.Strands

end
