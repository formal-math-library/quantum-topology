/-
The transition maps between the charts of two ideal triangulations.
-/
import Canon.Lemmas.FockGoncharov.Transition.CyclicFrames
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Positivity of the transition maps

The corners of each triangle and quadrilateral of a second triangulation are vertices of one
polygon of the first, in cyclic order.  So positive coordinates in the first chart give positive
coordinates in the second over any field with a positive part, and the coordinates in the second
are ratios of fixed polynomials in those of the first.

## Main statements

* `FockGoncharov.exists_hasCoordinates_of_mem`: positive points stay positive.
* `FockGoncharov.isPositivePart_natRatios`: the ratios of polynomials with natural coefficients
  are a positive part of the field of rational functions.
* `FockGoncharov.exists_genericity_polynomial`: the second chart is defined off a hypersurface.
-/

open Surface MvPolynomial
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M] {P : Finset M} {m : ℕ}
  {F E F' E' : Type} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}
  (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
  {T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F' E'} {σ' : E' → F' × Fin 3}
  (hσ' : ∀ e, T'.side (σ' e).1 (σ' e).2 = e)
  {mate : F × Fin 3 → F × Fin 3} (hmate : ∀ q, T.IsMate q (mate q))
  {mate' : F' × Fin 3 → F' × Fin 3} (hmate' : ∀ q, T'.IsMate q (mate' q))

omit [CompactSpace M] [T2Space M] in
/-- Every point is reached from the midpoint of a side. -/
theorem exists_class_from_side (z : ↥((P : Set M)ᶜ)) :
    ∃ q₀ : F × Fin 3, Nonempty (Path.Homotopic.Quotient (T.sideMid q₀) z) := by
  obtain ⟨f, x, hx⟩ := T.exists_faceMap_eq z
  exact ⟨(f, 0), ⟨T.pathIn f (triangleMid 0) x rfl hx.symm⟩⟩

include hσ hσ' hmate hmate' in
/-- The vertices of a triangle of the second triangulation, without reference systems. -/
theorem exists_faceData (f : F') : ∃ (q₀ : F × Fin 3) (n : ℕ) (k : Fin 3 → ℕ)
    (c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.faceMap f triangleCentre)),
      (∀ i, IsCuspVertex hmate σ f c i n (k i)) ∧
        (IsCyclicTriple (k 0) (k 1) (k 2) ∨ IsCyclicTriple (k 2) (k 1) (k 0)) := by
  obtain ⟨L₀, hL₀⟩ := exists_hasCoordinates (K := ℝ) (m := 2) two_pos hσ
    (fun q => ⟨_, hmate q⟩) (x := fun _ => 1) fun _ => one_ne_zero
  obtain ⟨L₁, hL₁⟩ := exists_hasCoordinates (K := ℝ) (m := 2) two_pos hσ'
    (fun q => ⟨_, hmate' q⟩) (x := fun _ => 1) fun _ => one_ne_zero
  obtain ⟨G₀, hG₀⟩ := exists_centreFlags hL₀
  obtain ⟨q₀, ⟨c⟩⟩ := exists_class_from_side (T := T) (T'.faceMap f triangleCentre)
  obtain ⟨n, k, hk, h⟩ := exists_faceVertices hmate hG₀
    (hasConvexPolygons_of_pos (q₀ := q₀) hmate hσ hG₀ hL₀ fun _ => one_pos) hL₁ f c
  exact ⟨q₀, n, k, c, hk, h⟩

include hσ hσ' hmate hmate' in
/-- The vertices around an edge of the second triangulation, without reference systems. -/
theorem exists_quadData (e : E') : ∃ (q₀ : F × Fin 3) (n : ℕ) (k : Fin 4 → ℕ)
    (c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.sideMid (σ' e))),
      IsCuspVertex hmate σ (σ' e).1 (y := triangleMid (σ' e).2) c (σ' e).2 n (k 0) ∧
      IsCuspVertex hmate σ (mate' (σ' e)).1 (y := triangleMid (mate' (σ' e)).2)
        (c.cast rfl (T'.sideMid_eq (hmate' (σ' e)).1 (hmate' (σ' e)).2).symm)
        ((mate' (σ' e)).2 + 2) n (k 1) ∧
      IsCuspVertex hmate σ (σ' e).1 (y := triangleMid (σ' e).2) c ((σ' e).2 + 1) n (k 2) ∧
      IsCuspVertex hmate σ (σ' e).1 (y := triangleMid (σ' e).2) c ((σ' e).2 + 2) n (k 3) ∧
      (IsCyclicQuad (k 0) (k 1) (k 2) (k 3) ∨ IsCyclicQuad (k 3) (k 2) (k 1) (k 0)) := by
  obtain ⟨L₀, hL₀⟩ := exists_hasCoordinates (K := ℝ) (m := 2) two_pos hσ
    (fun q => ⟨_, hmate q⟩) (x := fun _ => 1) fun _ => one_ne_zero
  obtain ⟨L₁, hL₁⟩ := exists_hasCoordinates (K := ℝ) (m := 2) two_pos hσ'
    (fun q => ⟨_, hmate' q⟩) (x := fun _ => 1) fun _ => one_ne_zero
  obtain ⟨G₀, hG₀⟩ := exists_centreFlags hL₀
  obtain ⟨q₀, ⟨c⟩⟩ := exists_class_from_side (T := T) (T'.sideMid (σ' e))
  obtain ⟨n, k, h0, h1, h2, h3, h⟩ := exists_quadVertices hmate hG₀
    (hasConvexPolygons_of_pos (q₀ := q₀) hmate hσ hG₀ hL₀ fun _ => one_pos) hσ' hL₁ e
    (hmate' (σ' e)) c
  exact ⟨q₀, n, k, c, h0, h1, h2, h3, h⟩

variable {K : Type} [Field K] {L : FramedLocalSystem K m P} {x : ChartIndex F E m → K}
  {G' : F' → Fin 3 → Flag K m}

variable (T' σ' mate' L G') in
/-- The four flags around an edge at its midpoint. -/
def quadFlags (e : E') : Fin 4 → Flag K m :=
  ![classTransport L.localSystem (T'.faceClass (σ' e).1 triangleCentre (triangleMid (σ' e).2)) •
      G' (σ' e).1 (σ' e).2,
    classTransport L.localSystem
      (T'.faceClass (mate' (σ' e)).1 triangleCentre (triangleMid (mate' (σ' e)).2)) •
      G' (mate' (σ' e)).1 ((mate' (σ' e)).2 + 2),
    classTransport L.localSystem (T'.faceClass (σ' e).1 triangleCentre (triangleMid (σ' e).2)) •
      G' (σ' e).1 ((σ' e).2 + 1),
    classTransport L.localSystem (T'.faceClass (σ' e).1 triangleCentre (triangleMid (σ' e).2)) •
      G' (σ' e).1 ((σ' e).2 + 2)]

omit [CompactSpace M] [T2Space M] in
theorem smul_quadFlags {e : E'} {q₀ : F × Fin 3}
    (c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.sideMid (σ' e))) (i : Fin 4) :
    (classTransport L.localSystem c)⁻¹ • quadFlags T' σ' mate' L G' e i =
      ![coverFlag L G' (σ' e).1 (triangleMid (σ' e).2) c (σ' e).2,
        coverFlag L G' (mate' (σ' e)).1 (triangleMid (mate' (σ' e)).2)
          (c.cast rfl (T'.sideMid_eq (hmate' (σ' e)).1 (hmate' (σ' e)).2).symm)
          ((mate' (σ' e)).2 + 2),
        coverFlag L G' (σ' e).1 (triangleMid (σ' e).2) c ((σ' e).2 + 1),
        coverFlag L G' (σ' e).1 (triangleMid (σ' e).2) c ((σ' e).2 + 2)] i := by
  fin_cases i
  · rfl
  · exact (coverFlag_cast (T := T') _ c _).symm
  · rfl
  · rfl

omit [CompactSpace M] [T2Space M] in
include hmate' hσ' in
/-- A system with generic flags at the corners of the second triangulation has the coordinates
read from them. -/
theorem hasCoordinates_of_flags (hG' : ∀ f i, IsCornerFlag T' L f i triangleCentre (G' f i))
    (hgen : ∀ f, IsGenericTriple (G' f)) :
    HasCoordinates T' σ' L (Sum.elim (fun p => vertexCoordinate (G' p.1) p.2.1)
      fun p => edgeCoordinate (quadFlags T' σ' mate' L G' p.1) p.2) := by
  refine ⟨fun f => ⟨G' f, hG' f, hgen f, fun a => rfl⟩, fun e => ?_⟩
  have hm := hmate' (σ' e)
  exact ⟨hσ' e, (mate' (σ' e)).1, (mate' (σ' e)).2, hm.2.symm.trans (hσ' e), Ne.symm hm.1,
    quadFlags T' σ' mate' L G' e, (hG' _ _).move _, (hG' _ _).move _, (hG' _ _).move _,
    (hG' _ _).move _, fun a => rfl⟩

include hσ hσ' hmate hmate' in
/-- **Positive points stay positive.** -/
theorem exists_hasCoordinates_of_mem (hm : 0 < m) {Q : Set K} (hQ : IsPositivePart Q)
    (hL : HasCoordinates T σ L x) (hx : ∀ i, x i ∈ Q) :
    ∃ x', HasCoordinates T' σ' L x' ∧ ∀ i, x' i ∈ Q := by
  obtain ⟨G, hG⟩ := exists_centreFlags hL
  obtain ⟨hv, -⟩ := hasCoordinates_spec hσ hL hG
  choose G' hG' using fun f i => exists_isCornerFlag T' L f i triangleCentre
  have cycle := fun (q₀ : F × Fin 3) n => exists_posCycle (q₀ := q₀) hmate hσ hG
    (fun f => (hv f).1) (fun f a => (hv f).2 a) hL hQ hx hm n
  have face : ∀ f, IsGenericTriple (G' f) ∧
      ∀ w : TripleIndex m, vertexCoordinate (G' f) w.1 ∈ Q := by
    intro f
    obtain ⟨q₀, n, k, c, hk, hcyc⟩ := exists_faceData hσ hσ' hmate hmate' f
    obtain ⟨ε, g, -, hg, hpos⟩ := cycle q₀ n
    obtain ⟨ε', A, B, C, fA, fB, fC, hABC⟩ :=
      exists_posFrames_of_cyclic hg hpos (hk 0).1 (hk 1).1 (hk 2).1 hcyc
    set t := (classTransport L.localSystem c)⁻¹ *
      classTransport L.localSystem (T'.faceClass f triangleCentre triangleCentre)
    have e : ∀ i, t • G' f i = polyVertex σ hmate (branchFlags (q₀ := q₀) L G) n (k i) :=
      fun i => (mul_smul _ _ _).trans ((hk i).2 K m L G G' hG hG')
    obtain ⟨r, hr, hr'⟩ := exists_frames (H := fun i => t • G' f i) (e 0 ▸ fA) (e 1 ▸ fB)
      (e 2 ▸ fC)
    have hgen : IsGenericTriple fun i => t • G' f i := by
      rw [← funext hr', ← isGenericFrames_iff, hr]
      exact hABC.isGenericFrames hQ
    refine ⟨?_, fun w => ?_⟩
    · simpa using isGenericTriple_smul hgen t⁻¹
    · obtain ⟨hsum, hw⟩ := Finset.mem_filter.1 w.2
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hsum
      rw [← vertexCoordinate_smul t, ← funext hr',
        vertexCoordinate_eq_frameVertexRatio r _ hsum hw, hr]
      exact hABC.frameVertexRatio_mem hQ (Nat.one_le_iff_ne_zero.2 (hw 0))
        (Nat.one_le_iff_ne_zero.2 (hw 1)) (Nat.one_le_iff_ne_zero.2 (hw 2)) hsum
  refine ⟨_, hasCoordinates_of_flags hσ' hmate' hG' fun f => (face f).1, ?_⟩
  rintro (⟨f, w⟩ | ⟨e, a, ha⟩)
  · exact (face f).2 w
  obtain ⟨q₀, n, k, c, h0, h1, h2, h3, hcyc⟩ := exists_quadData hσ hσ' hmate hmate' e
  obtain ⟨ε, g, -, hg, hpos⟩ := cycle q₀ n
  obtain ⟨ε', A, B, C, D, fA, fB, fC, fD, hABC, hACD⟩ :=
    exists_posFrames_of_cyclicQuad hg hpos h0.1 h1.1 h2.1 h3.1 hcyc
  rw [← h0.2 K m L G G' hG hG'] at fA
  rw [← h1.2 K m L G G' hG hG'] at fB
  rw [← h2.2 K m L G G' hG hG'] at fC
  rw [← h3.2 K m L G G' hG hG'] at fD
  obtain ⟨gA, rfl, eA⟩ := fA
  obtain ⟨gB, rfl, eB⟩ := fB
  obtain ⟨gC, rfl, eC⟩ := fC
  obtain ⟨gD, rfl, eD⟩ := fD
  obtain ⟨ha0, ham⟩ := Finset.mem_Ioo.1 ha
  have eH : (fun i => (classTransport L.localSystem c)⁻¹ • quadFlags T' σ' mate' L G' e i) =
      fun i => ((![gA, gB, gC, gD] i : GL (Fin m) K) : Flag K m) := funext fun i => by
    rw [smul_quadFlags hmate' c i]
    fin_cases i
    exacts [eA.symm, eB.symm, eC.symm, eD.symm]
  show edgeCoordinate (quadFlags T' σ' mate' L G' e) a ∈ Q
  rw [← edgeCoordinate_smul (classTransport L.localSystem c)⁻¹, eH,
    ← frameEdgeFraction_eq_edgeCoordinate _ ha0 (show 1 ≤ m - a by omega) (by omega)]
  exact hABC.frameEdgeFraction_mem hQ hACD ha0 (by omega) (by omega)

include hσ hσ' hmate hmate' in
/-- The coordinates in the second chart are ratios of fixed polynomials. -/
theorem exists_polynomial_ratio (hm : 0 < m) (i : ChartIndex F' E' m) :
    ∃ A B : MvPolynomial (ChartIndex F E m) ℤ, ∀ (K : Type) [Field K]
      (L : FramedLocalSystem K m P) (x : ChartIndex F E m → K) (x' : ChartIndex F' E' m → K),
        HasCoordinates T σ L x → HasCoordinates T' σ' L x' →
          x' i * coordHom x B = coordHom x A ∧ coordHom x B ≠ 0 := by
  rcases i with ⟨f, w⟩ | ⟨e, a⟩
  · obtain ⟨q₀, n, k, c, hk, -⟩ := exists_faceData hσ hσ' hmate hmate' f
    let W : Fin 3 → Matrix (Fin m) (Fin m) (MvPolynomial (ChartIndex F E m) ℤ) := fun i =>
      polyVertex σ hmate (fun (p : Branch m T q₀) j => (p.exitMat j).adjugate) n (k i)
    obtain ⟨hsum, hw⟩ := Finset.mem_filter.1 w.2
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hsum
    refine ⟨ringMinor W (w.1 0 - 1) (w.1 1 + 1) (w.1 2) *
        ringMinor W (w.1 0) (w.1 1 - 1) (w.1 2 + 1) * ringMinor W (w.1 0 + 1) (w.1 1) (w.1 2 - 1),
      ringMinor W (w.1 0 + 1) (w.1 1 - 1) (w.1 2) *
        ringMinor W (w.1 0) (w.1 1 + 1) (w.1 2 - 1) * ringMinor W (w.1 0 - 1) (w.1 1) (w.1 2 + 1),
      fun K _ L x x' hL hL' => ?_⟩
    obtain ⟨G, hG⟩ := exists_centreFlags hL
    obtain ⟨hv, -⟩ := hasCoordinates_spec hσ hL hG
    obtain ⟨G', hG'⟩ := exists_centreFlags hL'
    obtain ⟨hv', -⟩ := hasCoordinates_spec hσ' hL' hG'
    obtain ⟨R, hR⟩ := exists_polyVertex_eq (q₀ := q₀) hmate hσ hG (fun f => (hv f).1)
      (fun f a => (hv f).2 a) hL hm
    choose hd he using fun i => hR n (k i)
    set r : Fin 3 → GL (Fin m) K := fun i => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hd i)
    set t := R * ((classTransport L.localSystem c)⁻¹ *
      classTransport L.localSystem (T'.faceClass f triangleCentre triangleCentre))
    have e : (fun i => t • G' f i) = fun i => (r i : Flag K m) := funext fun i => by
      rw [mul_smul, mul_smul]
      have h := ((hk i).2 K m L G G' hG hG').trans (he i)
      simp only [coverFlag] at h
      rw [h, smul_inv_smul]
    have hgen := (isGenericFrames_iff r).2 (e ▸ isGenericTriple_smul (hv' f).1 t)
    have hr : (fun i => (r i : Matrix (Fin m) (Fin m) K)) = fun i => (W i).map (coordHom x) := rfl
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    rw [(hv' f).2 w, ← vertexCoordinate_smul t, e,
      vertexCoordinate_eq_frameVertexRatio r _ hsum hw, frameVertexRatio]
    simp only [map_mul, map_ringMinor, ← hr]
    have hne := mul_ne_zero (mul_ne_zero (hgen (w.1 0 + 1) (w.1 1 - 1) (w.1 2) (by omega))
      (hgen (w.1 0) (w.1 1 + 1) (w.1 2 - 1) (by omega)))
      (hgen (w.1 0 - 1) (w.1 1) (w.1 2 + 1) (by omega))
    exact ⟨div_mul_cancel₀ _ hne, hne⟩
  · obtain ⟨q₀, n, k, c, h0, h1, h2, h3, -⟩ := exists_quadData hσ hσ' hmate hmate' e
    obtain ⟨a, ha⟩ := a
    obtain ⟨ha0, ham⟩ := Finset.mem_Ioo.1 ha
    let W : Fin 4 → Matrix (Fin m) (Fin m) (MvPolynomial (ChartIndex F E m) ℤ) := fun i =>
      polyVertex σ hmate (fun (p : Branch m T q₀) j => (p.exitMat j).adjugate) n (k i)
    refine ⟨ringMinor ![W 0, W 2, W 3] a (m - a - 1) 1 *
        ringMinor ![W 0, W 1, W 2] (a - 1) 1 (m - a),
      ringMinor ![W 0, W 2, W 3] (a - 1) (m - a) 1 *
        ringMinor ![W 0, W 1, W 2] a 1 (m - a - 1), fun K _ L x x' hL hL' => ?_⟩
    obtain ⟨G, hG⟩ := exists_centreFlags hL
    obtain ⟨hv, -⟩ := hasCoordinates_spec hσ hL hG
    obtain ⟨G', hG'⟩ := exists_centreFlags hL'
    obtain ⟨hv', -⟩ := hasCoordinates_spec hσ' hL' hG'
    obtain ⟨R, hR⟩ := exists_polyVertex_eq (q₀ := q₀) hmate hσ hG (fun f => (hv f).1)
      (fun f a => (hv f).2 a) hL hm
    choose hd he using fun i => hR n (k i)
    set r : Fin 4 → GL (Fin m) K := fun i => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hd i)
    obtain ⟨-, g₁, l₁, hgl, hne, H, c0, c1, c2, c3, hval⟩ := hL'.2 e
    have hmq := hmate' (σ' e)
    have hgl' : (g₁, l₁) = mate' (σ' e) :=
      (show T'.IsMate (σ' e) (g₁, l₁) from ⟨Ne.symm hne, (hσ' e).trans hgl.symm⟩).unique hmq
    have hH : H = quadFlags T' σ' mate' L G' e := funext fun i => by
      fin_cases i
      · exact c0.unique ((hG' _ _).move _)
      · rw [Prod.ext_iff] at hgl'
        simp only at hgl'
        obtain ⟨rfl, rfl⟩ := hgl'
        exact c1.unique ((hG' _ _).move _)
      · exact c2.unique ((hG' _ _).move _)
      · exact c3.unique ((hG' _ _).move _)
    set t := R * (classTransport L.localSystem c)⁻¹
    have e0 : (fun i => t • quadFlags T' σ' mate' L G' e i) = fun i => (r i : Flag K m) :=
      funext fun i => by
        rw [mul_smul, smul_quadFlags hmate' c i]
        fin_cases i
        exacts [
          (congrArg (R • ·) ((h0.2 K m L G G' hG hG').trans (he 0))).trans (smul_inv_smul _ _),
          (congrArg (R • ·) ((h1.2 K m L G G' hG hG').trans (he 1))).trans (smul_inv_smul _ _),
          (congrArg (R • ·) ((h2.2 K m L G G' hG hG').trans (he 2))).trans (smul_inv_smul _ _),
          (congrArg (R • ·) ((h3.2 K m L G G' hG hG').trans (he 3))).trans (smul_inv_smul _ _)]
    -- the two triangles at the edge are generic
    have hq := congrFun e0
    have gen : ∀ {f : F'} (j : Fin 3) (s : PGL(m, K)) (i₀ i₁ i₂ : Fin 4),
        (r i₀ : Flag K m) = s • G' f j → (r i₁ : Flag K m) = s • G' f (j + 1) →
        (r i₂ : Flag K m) = s • G' f (j + 2) →
        IsGenericFrames fun i => ((![r i₀, r i₁, r i₂] i : GL (Fin m) K) :
          Matrix (Fin m) (Fin m) K) := by
      intro f j s i₀ i₁ i₂ q0 q1 q2
      rw [isGenericFrames_iff]
      convert isGenericTriple_smul ((hv' f).1.rotate j) s using 1
      funext i
      fin_cases i
      · exact q0.trans (by simp)
      · exact q1
      · exact q2
    have g1 := gen (σ' e).2 (t * classTransport L.localSystem
      (T'.faceClass (σ' e).1 triangleCentre (triangleMid (σ' e).2))) 0 2 3
      ((hq 0).symm.trans (mul_smul _ _ _).symm) ((hq 2).symm.trans (mul_smul _ _ _).symm)
      ((hq 3).symm.trans (mul_smul _ _ _).symm)
    have hA := ((hG' (σ' e).1 (σ' e).2).move (triangleMid (σ' e).2)).eq_of_isMate hmq
      ((hG' (mate' (σ' e)).1 ((mate' (σ' e)).2 + 1)).move _)
    have hC := (((hG' (mate' (σ' e)).1 (mate' (σ' e)).2).move
      (triangleMid (mate' (σ' e)).2)).eq_of_isMate hmq.symm
      ((hG' (σ' e).1 ((σ' e).2 + 1)).move _)).symm
    have g2 := gen ((mate' (σ' e)).2 + 1) (t * classTransport L.localSystem
      (T'.faceClass (mate' (σ' e)).1 triangleCentre (triangleMid (mate' (σ' e)).2))) 0 1 2
      (((hq 0).symm.trans (congrArg (t • ·) hA)).trans (mul_smul _ _ _).symm)
      (by
        rw [show (mate' (σ' e)).2 + 1 + 1 = (mate' (σ' e)).2 + 2 by abel]
        exact (hq 1).symm.trans (mul_smul _ _ _).symm)
      (by
        rw [(by decide : ∀ l : Fin 3, l + 1 + 2 = l) (mate' (σ' e)).2]
        exact ((hq 2).symm.trans (congrArg (t • ·) hC)).trans (mul_smul _ _ _).symm)
    have eA : (fun i => ((![r 0, r 2, r 3] i : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) =
        ![(r 0 : Matrix (Fin m) (Fin m) K), (r 2 : Matrix (Fin m) (Fin m) K),
          (r 3 : Matrix (Fin m) (Fin m) K)] := by
      funext i; fin_cases i <;> rfl
    have eB : (fun i => ((![r 0, r 1, r 2] i : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) =
        ![(r 0 : Matrix (Fin m) (Fin m) K), (r 1 : Matrix (Fin m) (Fin m) K),
          (r 2 : Matrix (Fin m) (Fin m) K)] := by
      funext i; fin_cases i <;> rfl
    rw [eA] at g1
    rw [eB] at g2
    have mA : (fun i => (![W 0, W 2, W 3] i).map (coordHom x)) =
        ![(r 0 : Matrix (Fin m) (Fin m) K), (r 2 : Matrix (Fin m) (Fin m) K),
          (r 3 : Matrix (Fin m) (Fin m) K)] := by
      funext i; fin_cases i <;> rfl
    have mB : (fun i => (![W 0, W 1, W 2] i).map (coordHom x)) =
        ![(r 0 : Matrix (Fin m) (Fin m) K), (r 1 : Matrix (Fin m) (Fin m) K),
          (r 2 : Matrix (Fin m) (Fin m) K)] := by
      funext i; fin_cases i <;> rfl
    have hne' := mul_ne_zero (g1 (a - 1) (m - a) 1 (by omega)) (g2 a 1 (m - a - 1) (by omega))
    rw [hval ⟨a, ha⟩, hH, ← edgeCoordinate_smul t, e0,
      ← frameEdgeFraction_eq_edgeCoordinate r ha0 (show 1 ≤ m - a by omega) (by omega)]
    simp only [map_mul, map_ringMinor, mA, mB, frameEdgeFraction]
    exact ⟨div_mul_cancel₀ _ hne', hne'⟩

/-! ### Rational functions without subtraction -/

variable {I : Type*}

/-- A polynomial with natural coefficients as a rational function. -/
def natPolyFrac : MvPolynomial I ℕ →+* FractionRing (MvPolynomial I ℤ) :=
  (algebraMap _ _).comp (MvPolynomial.map (Nat.castRingHom ℤ))

theorem natPolyFrac_injective : Function.Injective (natPolyFrac (I := I)) :=
  (IsFractionRing.injective (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ))).comp
    (MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective)

/-- The ratios of non-zero polynomials with natural coefficients. -/
theorem isPositivePart_natRatios : IsPositivePart
    {z : FractionRing (MvPolynomial I ℤ) |
      ∃ p q, p ≠ 0 ∧ q ≠ 0 ∧ z * natPolyFrac q = natPolyFrac p} := by
  have inj : ∀ {p : MvPolynomial I ℕ}, p ≠ 0 → natPolyFrac p ≠ 0 := fun h =>
    (map_ne_zero_iff _ natPolyFrac_injective).2 h
  have hmul : ∀ {p q : MvPolynomial I ℕ}, p ≠ 0 → q ≠ 0 → p * q ≠ 0 := fun hp hq h => by
    have := congrArg natPolyFrac h
    rw [map_mul, map_zero] at this
    exact mul_ne_zero (inj hp) (inj hq) this
  have hadd : ∀ {p q : MvPolynomial I ℕ}, p ≠ 0 → p + q ≠ 0 := fun {p q} hp h => hp <| by
    refine MvPolynomial.ext _ _ fun d => ?_
    have := congrArg (MvPolynomial.coeff d) h
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at this ⊢
    omega
  refine ⟨⟨1, 1, one_ne_zero, one_ne_zero, one_mul _⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨p, q, hp, -, h⟩
    rw [zero_mul] at h
    exact inj hp h.symm
  · rintro z z' ⟨p, q, hp, hq, h⟩ ⟨p', q', hp', hq', h'⟩
    refine ⟨p * q' + p' * q, q * q', hadd (hmul hp hq'), hmul hq hq', ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']
    ring
  · rintro z z' ⟨p, q, hp, hq, h⟩ ⟨p', q', hp', hq', h'⟩
    refine ⟨p * p', q * q', hmul hp hp', hmul hq hq', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  · rintro z ⟨p, q, hp, hq, h⟩
    refine ⟨q, p, hq, hp, ?_⟩
    have hz : z ≠ 0 := fun e => inj hp (by rw [← h, e, zero_mul])
    rw [← h, inv_mul_cancel_left₀ hz]

include hσ hσ' hmate hmate' in
/-- **The genericity of the second chart is a polynomial condition.** Away from the zeros of one
non-zero polynomial in the coordinates of the first chart a system has coordinates in the
second. -/
theorem exists_genericity_polynomial (hm : 0 < m) :
    ∃ D : MvPolynomial (ChartIndex F E m) ℤ, D ≠ 0 ∧ ∀ (K : Type) [Field K]
      (L : FramedLocalSystem K m P) (x : ChartIndex F E m → K), HasCoordinates T σ L x →
        coordHom x D ≠ 0 → ∃ x', HasCoordinates T' σ' L x' := by
  choose q₀ n k c hk hcyc using exists_faceData hσ hσ' hmate hmate'
  let W : F' → Fin 3 → Matrix (Fin m) (Fin m) (MvPolynomial (ChartIndex F E m) ℤ) := fun f i =>
    polyVertex σ hmate (fun (p : Branch m T (q₀ f)) j => (p.exitMat j).adjugate) (n f) (k f i)
  have key : ∀ (K : Type) [Field K] (L : FramedLocalSystem K m P) (x : ChartIndex F E m → K),
      HasCoordinates T σ L x → ∀ G' : F' → Fin 3 → Flag K m,
        (∀ f i, IsCornerFlag T' L f i triangleCentre (G' f i)) → ∀ f,
          (IsGenericFrames (fun i => (W f i).map (coordHom x)) ↔ IsGenericTriple (G' f)) := by
    intro K _ L x hL G' hG' f
    obtain ⟨G, hG⟩ := exists_centreFlags hL
    obtain ⟨hv, -⟩ := hasCoordinates_spec hσ hL hG
    obtain ⟨R, hR⟩ := exists_polyVertex_eq (q₀ := q₀ f) hmate hσ hG (fun g => (hv g).1)
      (fun g a => (hv g).2 a) hL hm
    choose hd he using fun i => hR (n f) (k f i)
    set r : Fin 3 → GL (Fin m) K := fun i => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hd i)
    set t := R * ((classTransport L.localSystem (c f))⁻¹ *
      classTransport L.localSystem (T'.faceClass f triangleCentre triangleCentre))
    have e : (fun i => t • G' f i) = fun i => (r i : Flag K m) := funext fun i => by
      rw [mul_smul, mul_smul]
      have h := ((hk f i).2 K m L G G' hG hG').trans (he i)
      simp only [coverFlag] at h
      rw [h, smul_inv_smul]
    have hr : (fun i => (r i : Matrix (Fin m) (Fin m) K)) = fun i => (W f i).map (coordHom x) :=
      rfl
    rw [← hr, isGenericFrames_iff, ← e]
    exact ⟨fun h => by simpa using isGenericTriple_smul h t⁻¹, fun h => isGenericTriple_smul h t⟩
  have := T'.finite_faces
  have := Fintype.ofFinite F'
  let D : F' → MvPolynomial (ChartIndex F E m) ℤ := fun f => ∏ a ∈ Finset.range (m + 1),
    ∏ b ∈ Finset.range (m + 1 - a), ringMinor (W f) a b (m - a - b)
  refine ⟨∏ f, D f, Finset.prod_ne_zero_iff.2 fun f _ => Finset.prod_ne_zero_iff.2 fun a ha =>
    Finset.prod_ne_zero_iff.2 fun b hb h0 => ?_, fun K _ L x hL hD => ?_⟩
  · -- at the general point of the torus the second chart is defined
    set X' : ChartIndex F E m → FractionRing (MvPolynomial (ChartIndex F E m) ℤ) :=
      fun i => algebraMap (MvPolynomial (ChartIndex F E m) ℤ) _ (X i)
    obtain ⟨L₀, hL₀⟩ := exists_hasCoordinates
      (K := FractionRing (MvPolynomial (ChartIndex F E m) ℤ)) (x := X') hm hσ (fun q => ⟨_, hmate q⟩)
      fun i => (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero i)
    obtain ⟨y, hy, -⟩ := exists_hasCoordinates_of_mem hσ hσ' hmate hmate' hm
      isPositivePart_natRatios hL₀ fun i => ⟨X i, 1, X_ne_zero i, one_ne_zero, by
        simp [X', natPolyFrac]⟩
    obtain ⟨G', hG'⟩ := exists_centreFlags hy
    obtain ⟨hv', -⟩ := hasCoordinates_spec hσ' hy hG'
    have hgen := (key _ L₀ X' hL₀ G' hG' f).2 (hv' f).1 a b (m - a - b) (by
      rw [Finset.mem_range] at ha hb
      omega)
    rw [← map_ringMinor, h0, map_zero] at hgen
    exact hgen rfl
  · choose G' hG' using fun f i => exists_isCornerFlag T' L f i triangleCentre
    refine ⟨_, hasCoordinates_of_flags hσ' hmate' hG' fun f => (key K L x hL G' hG' f).1 ?_⟩
    intro a b c habc
    obtain rfl : c = m - a - b := by omega
    rw [← map_ringMinor]
    rw [map_prod, Finset.prod_ne_zero_iff] at hD
    have h := hD f (Finset.mem_univ f)
    simp only [D, map_prod, Finset.prod_ne_zero_iff] at h
    exact h a (Finset.mem_range.2 (by omega)) b (Finset.mem_range.2 (by omega))

end FockGoncharov
