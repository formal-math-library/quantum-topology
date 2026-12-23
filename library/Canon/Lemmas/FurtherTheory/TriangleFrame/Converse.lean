/-
The values on the quantum torus frame determine the values on the corner arcs.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.FrameSolve
import Canon.Lemmas.FurtherTheory.TriangleFrame.Turn.Assembly
import Canon.QuantumTrace.SLn.TriangleMap.Basic.Trace

/-!
# The frame determines the quantum trace of the triangle

An algebra homomorphism from the reduced stated skein algebra of a triangle that sends the elements
of the quantum torus frame to their monomials sends every arc at a corner to its entry of the
quantum transport matrix.

## Main results

* `FurtherNotions.TriangleTrace.mk_eq_forwardArc`, `mk_eq_reverseArc`: the classes of the arcs.
* `FurtherNotions.TriangleTrace.forwardArc_eq_sum`: the turn at a side.
* `FurtherNotions.TriangleTrace.apply_arcs_of_frame`: the small vertices suffice for `n ≥ 2`.
* `FurtherNotions.TriangleTrace.IsReducedTrace.apply_arcs`: the values on the arcs.
-/

open scoped Manifold ContDiff
open Finset Surface SLnTriangle QuantumGroup Skein FurtherTheory.TriangleFrame

namespace FurtherNotions.TriangleTrace

variable {n : ℕ}

/-- A square matrix, extended by zero. -/
def extendZero {B : Type*} [Zero B] (Z : Fin n → Fin n → B) (i j : ℕ) : B :=
  if h : i < n ∧ j < n then Z ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The value of an extended matrix in its range. -/
theorem extendZero_of_lt {B : Type*} [Zero B] (Z : Fin n → Fin n → B) {i j : ℕ} (hi : i < n)
    (hj : j < n) : extendZero Z i j = Z ⟨i, hi⟩ ⟨j, hj⟩ :=
  dif_pos ⟨hi, hj⟩

/-- The formula for the matrix `K` in every position. -/
theorem matrixK_eq {a : Fin 3} {v : Fin 3 → ℕ} (hv : v a + v (a + 2) + v (a + 1) = n)
    (b : SmallVertex n) (m : Fin 3) (h : b.1 m ≤ v m) (h' : v (m + 2) ≤ b.1 (m + 2)) :
    matrixK v b = v (m + 2) * b.1 (m + 1) + v (m + 1) * b.1 m + b.1 m * v (m + 2) := by
  have hv' : v 0 + v (0 + 1) + v (0 + 2) = n := by fin_cases a <;> simp at hv ⊢ <;> omega
  have hrow := fun m h h' => add_eq_row_of_sum (b := fun m => b.1 m) 0 m hv' (coord_sum 0 b) h h'
  rw [← hrow m h h', matrixK]
  split_ifs with h0 h1
  · exact (hrow 0 h0.1 h0.2).symm
  · exact (hrow 1 h1.1 h1.2).symm
  · obtain ⟨l, hl⟩ := exists_rotation_of_sum (b := fun m => b.1 m) 0 hv' (coord_sum 0 b)
    fin_cases l
    exacts [(h0 hl).elim, (h1 hl).elim, (hrow 2 hl.1 hl.2).symm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {D : Type*} [TopologicalSpace D]
  [ChartedSpace H D] [IsManifold I ∞ D] {o : Manifold.Orientation I D} {F E' : Type*}
  {R : Type*} [CommRing R] {τ : IdealTriangulation D F E'} (hτ : τ.IsSmooth I o)
  (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) {f : F} {q : Rˣ}

/-- The class of an arc around a corner. -/
theorem mk_eq_forwardArc {a : Fin 3} {s t : Fin n} {W : FramedWeb I D n}
    (hW : W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) s t) :
    StatedSLnSkein.mk o R q W = forwardArc hτ hinj f q a s t :=
  (existsUnique_mk_eq hτ hinj f ((by decide : ∀ a : Fin 3, a ≠ a + 2) a) s t q).choose_spec.1 W hW

/-- The class of a reverse arc around a corner. -/
theorem mk_eq_reverseArc {a : Fin 3} {s t : Fin n} {W : FramedWeb I D n}
    (hW : W.IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) t s) :
    StatedSLnSkein.mk o R q W = reverseArc hτ hinj f q a s t :=
  (existsUnique_mk_eq hτ hinj f ((by decide : ∀ a : Fin 3, a + 2 ≠ a) a) t s q).choose_spec.1 W hW

/-- **The turn at a side**: an arc around a corner is a sum of products of reverse arcs around the
two other corners. -/
theorem forwardArc_eq_sum (a : Fin 3) (s t : Fin n) : forwardArc (R := R) hτ hinj f q a s t =
    ∑ r : Fin n, (↑(SLnSkein.wallConst q r)⁻¹ : R) •
      (reverseArc hτ hinj f q (a + 1) r s * reverseArc hτ hinj f q (a + 2) t r.rev) := by
  choose W hW using fun k l (h : k ≠ l) (s t : Fin n) => exists_arc (I := I) hτ hinj f h s t
  obtain ⟨h1, h2, h3⟩ := (by decide : ∀ a : Fin 3, a ≠ a + 2 ∧ a ≠ a + 1 ∧ a + 1 ≠ a + 2) a
  rw [← mk_eq_forwardArc hτ hinj (hW _ _ h1 s t)]
  have h := turn (R := R) hτ hinj f (v := q)
    (x := fun k l s t => if h : k ≠ l then .mk o R q (W k l h s t) else 0)
    (fun k l h s t => ⟨⟨_, hW k l h s t⟩, fun V hV => by
      obtain ⟨x, hx, _⟩ := existsUnique_mk_eq (R := R) hτ hinj f h s t q
      rw [dif_pos h, hx V hV, hx _ (hW k l h s t)]⟩) a s t
  simp only [dif_pos h1, dif_pos h2, dif_pos h3] at h
  rw [h]
  refine sum_congr rfl fun r _ => congrArg _ (congrArg₂ _ (mk_eq_reverseArc hτ hinj ?_)
    (mk_eq_reverseArc hτ hinj ?_))
  · rw [(add_one_add a).2.1]
    exact hW _ _ h2 s r
  · rw [(add_one_add a).2.2.2]
    exact hW _ _ h3 r.rev t

variable [Fintype F] {w : Rˣ} {φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}
  {ψ : ReducedSkein hτ hinj f n (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}

variable {hτ hinj}

/-- If a homomorphism has the right value on an element of the frame, then also on the product of
the two minors. -/
theorem qdet_mul_qdet_of_frame (hφ : φ = ψ.comp (RingCon.mkₐ R _)) {a : Fin 3} {v : Fin 3 → ℕ}
    (hv : v a + v (a + 2) + v (a + 1) = n)
    (h : ψ (frame hτ hinj f w a (v a) (v (a + 2)) (v (a + 1)) hv) =
      QuantumTorus.e w (τ.nForm n) (triangleExponent τ f (matrixK v)))
    {i j k : ℕ} (hi : v a = i) (hj : v (a + 2) = j) (hk : v (a + 1) = k) :
    IsUnit (qdet (w ^ (2 * n ^ 2))⁻¹ (fun r c : Fin j => slnCornerValue (n := n) w τ f (a + 2)
        ⟨i + k + r, by omega⟩ ⟨i + k + c, by omega⟩) *
      qdet (w ^ (2 * n ^ 2))⁻¹ fun r c : Fin k => slnReverseCornerValue w τ f a
        ⟨i + j + c, by omega⟩ ⟨i + r, by omega⟩) ∧
    qdet (w ^ (2 * n ^ 2))⁻¹ (fun r c : Fin j => φ (forwardArc hτ hinj f _ (a + 2)
        ⟨i + k + r, by omega⟩ ⟨i + k + c, by omega⟩)) *
      qdet (w ^ (2 * n ^ 2))⁻¹ (fun r c : Fin k => φ (reverseArc hτ hinj f _ a
        ⟨i + j + c, by omega⟩ ⟨i + r, by omega⟩)) =
      qdet (w ^ (2 * n ^ 2))⁻¹ (fun r c : Fin j => slnCornerValue w τ f (a + 2)
        ⟨i + k + r, by omega⟩ ⟨i + k + c, by omega⟩) *
      qdet (w ^ (2 * n ^ 2))⁻¹ fun r c : Fin k => slnReverseCornerValue w τ f a
        ⟨i + j + c, by omega⟩ ⟨i + r, by omega⟩ := by
  subst hφ hi hj hk
  replace h : ψ.comp (RingCon.mkₐ R _) _ = _ := h
  simp only [Units.smul_def, map_smul, map_mul, map_qdet] at h
  rw [qdet_mul_qdet_eq w hinj f a (matrixK_eq hv) rfl rfl rfl hv]
  constructor
  · rw [Algebra.smul_def]
    exact ((Units.isUnit _).map (algebraMap R _)).mul (QuantumTorus.isUnit_e _)
  · rw [← h, smul_smul, Units.mul_inv, one_smul]

/-- The coordinates of a vertex at the three corners are arbitrary. -/
theorem exists_coord (a : Fin 3) (i j k : ℕ) :
    ∃ v : Fin 3 → ℕ, v a = i ∧ v (a + 2) = j ∧ v (a + 1) = k :=
  ⟨fun m => if m = a then i else if m = a + 2 then j else k, by fin_cases a <;> simp⟩

/-- **The frame determines the quantum trace of the triangle**: for `n ≥ 2`, a homomorphism with the
values on the elements of the small vertices sends the arcs around the corners to the entries of the
quantum transport matrices. -/
theorem apply_arcs_of_frame (hn : 2 ≤ n) (hφ : φ = ψ.comp (RingCon.mkₐ R _))
    (hψ : ∀ (a : Fin 3) (v : Fin 3 → ℕ) (hv : v a + v (a + 2) + v (a + 1) = n), (∀ m, v m < n) →
      ψ (frame hτ hinj f w a (v a) (v (a + 2)) (v (a + 1)) hv) =
        QuantumTorus.e w (τ.nForm n) (triangleExponent τ f (matrixK v))) (a : Fin 3) (s t : Fin n) :
    φ (forwardArc hτ hinj f _ a s t) = slnCornerValue w τ f a s t ∧
      φ (reverseArc hτ hinj f _ a s t) = slnReverseCornerValue w τ f a s t := by
  have hbad {a s t} (h : s < t) : φ (forwardArc hτ hinj f _ a s t) = 0 ∧
      φ (reverseArc hτ hinj f _ a s t) = 0 := by
    subst hφ
    exact ⟨(congrArg ψ (Quotient.sound (TwoSidedIdeal.subset_span ⟨a, s, t, h, .inl rfl⟩))).trans
      (map_zero ψ), (congrArg ψ (Quotient.sound (TwoSidedIdeal.subset_span
        ⟨a, s, t, h, .inr rfl⟩))).trans (map_zero ψ)⟩
  have key := eq_of_frame (q := (w ^ (2 * n ^ 2))⁻¹) hn
    (u := fun r => (SLnSkein.wallConst (w ^ n) r)⁻¹)
    (X := fun a => extendZero fun s t => φ (forwardArc hτ hinj f _ a s t))
    (Y := fun a => extendZero fun s t => φ (reverseArc hτ hinj f _ a s t))
    (X' := fun a => extendZero (slnCornerValue w τ f a))
    (Y' := fun a => extendZero (slnReverseCornerValue w τ f a)) (fun a => ?_) (fun a s t h => ?_)
    (fun a s t h => ?_) (fun a i j k h hi hj hk => ?_) (fun a s t => ?_) (fun a s t => ?_) a s t
  · simpa only [extendZero_of_lt _ s.2 t.2] using key
  · have h : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := Fin.mk_lt_mk.2 (by omega)
    rw [extendZero_of_lt _ (by omega) (by omega), extendZero_of_lt _ (by omega) (by omega),
      (hbad h).1, slnCornerValue, if_neg h.not_ge]
  · unfold extendZero
    split_ifs
    exacts [(hbad h).2, rfl]
  · unfold extendZero
    split_ifs
    exacts [if_neg (not_le.2 h), rfl]
  · have hZ : ∀ Z : Fin n → Fin n → FockGoncharovTorus R w τ n,
        ((fun r c : Fin j => extendZero Z (i + k + r) (i + k + c)) =
          fun r c : Fin j => Z ⟨i + k + r, by omega⟩ ⟨i + k + c, by omega⟩) ∧
        (fun r c : Fin k => extendZero Z (i + j + c) (i + r)) =
          fun r c : Fin k => Z ⟨i + j + c, by omega⟩ ⟨i + r, by omega⟩ := fun Z =>
      ⟨funext₂ fun r c => extendZero_of_lt Z _ _, funext₂ fun r c => extendZero_of_lt Z _ _⟩
    obtain ⟨v, h0, h2, h1⟩ := exists_coord a i j k
    simp only [(hZ _).1, (hZ _).2]
    exact qdet_mul_qdet_of_frame hφ (by omega) (hψ a v _ fun m => by
      obtain rfl | rfl | rfl := (by decide : ∀ a m : Fin 3, m = a ∨ m = a + 1 ∨ m = a + 2) a m <;>
        omega) h0 h2 h1
  · simp only [extendZero_of_lt _ (Fin.is_lt _) (Fin.is_lt _), Fin.eta, forwardArc_eq_sum, map_sum,
      map_smul, map_mul]
  · simp only [extendZero_of_lt _ (Fin.is_lt _) (Fin.is_lt _), Fin.eta]
    exact slnCornerValue_eq_sum w hinj f a s t

/-- The quantum trace sends the arcs around the corners to the entries of the quantum transport
matrices. -/
theorem IsReducedTrace.apply_arcs (h : IsReducedTrace hτ hinj f w φ) (a : Fin 3) (s t : Fin n) :
    φ (forwardArc hτ hinj f _ a s t) = slnCornerValue w τ f a s t ∧
      φ (reverseArc hτ hinj f _ a s t) = slnReverseCornerValue w τ f a s t := by
  obtain ⟨ψ, hφ, hψ⟩ := h
  obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · exact s.elim0
  · obtain ⟨v, h0, h2, h1⟩ := exists_coord (a + 1) 0 1 0
    obtain ⟨v', h0', h2', h1'⟩ := exists_coord a 0 0 1
    have e := (qdet_mul_qdet_of_frame hφ (by omega) (hψ (a + 1) v (by omega)) h0 h2 h1).2
    have e' := (qdet_mul_qdet_of_frame hφ (by omega) (hψ a v' (by omega)) h0' h2' h1').2
    have hq0 (q : Rˣ) (Z : Fin 0 → Fin 0 → FockGoncharovTorus R w τ 1) : qdet q Z = 1 := by
      rw [qdet_of_triangular (.inl fun r => r.elim0), List.ofFn_zero, List.prod_nil]
    have hq1 (q : Rˣ) (Z : Fin 1 → Fin 1 → FockGoncharovTorus R w τ 1) : qdet q Z = Z 0 0 := by
      rw [qdet_of_triangular (.inl fun i j h => absurd h (by omega)), List.ofFn_succ,
        List.ofFn_zero, List.prod_singleton]
    simp only [hq0, hq1, mul_one, one_mul, (by decide : ∀ a : Fin 3, a + 1 + 2 = a)] at e e'
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact ⟨e, e'⟩
  · exact apply_arcs_of_frame hn hφ (fun a v hv _ => hψ a v hv) a s t

end FurtherNotions.TriangleTrace
