import Canon.Lemmas.FloerApplications.Signs.Dual.TurnDisc
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GlueField
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MirrorSigns.Reflection.Family

/-!
# Reflected borders

The reflection keeps the order of two glued pieces.  It conjugates the coordinates on the
cokernels of a sum with `n` spheres, so the two borders of the reflected sum differ by the sign
`(-1) ^ n`.  The sign `(-1) ^ (i (i - 1) / 2)` of an index `i` changes in this way when `i` grows
by `2 n`, and is multiplicative up to `(-1)` to the product of two indices.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.indexSign`: the sign of an index.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.mirrorBorder_gluedBorder`: glued borders.
* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.relSign_mirror_sphereSumBorder`: borders of sums
  with spheres. -/

open scoped Manifold ContDiff

open Set HeegaardFloer FloerAnalysis SingularInstanton

open HeegaardFloer.Conjugation (reflectStrip reflectStrip_reflectStrip)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.MirrorSigns

/-- The sign `(-1) ^ (i (i - 1) / 2)` of an index. -/
def indexSign (i : ℤ) : ℤ :=
  if i % 4 = 0 ∨ i % 4 = 1 then 1 else -1

/-- The sign is `1` or `-1`. -/
theorem indexSign_eq_one_or (i : ℤ) : indexSign i = 1 ∨ indexSign i = -1 := by
  unfold indexSign
  split_ifs <;> simp

/-- The sign of index one. -/
@[simp]
theorem indexSign_one : indexSign 1 = 1 := by
  simp [indexSign]

/-- Two complex equations more change the sign. -/
theorem indexSign_add_two_mul (i : ℤ) (n : ℕ) :
    indexSign (i + 2 * (n : ℤ)) = (-1) ^ n * indexSign i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : ∀ a : ℤ, indexSign (a + 2) = -indexSign a := fun a => by
      unfold indexSign
      split_ifs <;> omega
    rw [show i + 2 * ((n + 1 : ℕ) : ℤ) = i + 2 * (n : ℤ) + 2 by push_cast; ring, h2, ih, pow_succ]
    ring

/-- **The sign of a sum of indices**, for indices of the parities of `a` and `b`. -/
theorem indexSign_add {i j : ℤ} {a b : ℕ} (ha : Even (i + a)) (hb : Even (j + b)) :
    indexSign (i + j) = indexSign i * indexSign j * (-1) ^ (a * b) := by
  simp only [Int.even_iff] at ha hb
  rcases Nat.even_or_odd (a * b) with he | he
  · rw [he.neg_one_pow]
    rw [Nat.even_mul, Nat.even_iff, Nat.even_iff] at he
    unfold indexSign
    split_ifs <;> omega
  · rw [he.neg_one_pow]
    rw [Nat.odd_mul, Nat.odd_iff, Nat.odd_iff] at he
    unfold indexSign
    split_ifs <;> omega

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The reflection of two glued representatives is the two reflected ones, glued. -/
theorem mirrorRep_glue (r r' : StripRep d X) (T : ℝ) :
    mirrorRep (r.glue r' T) = (mirrorRep r).glue (mirrorRep r') T := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext p <;>
    simp only [mirrorRep, StripRep.glue, StripRep.map, StripRep.frame, StripRep.coframe,
      StripRep.potential, Conjugation.reflectStrip]
  all_goals split_ifs <;> rfl

/-- A reflected glued border is the reflected borders, glued. -/
theorem mirrorBorder_gluedBorder (b b' : StripBorder d) (T : ℝ) :
    mirrorBorder (Orientation.gluedBorder b b' T) =
      Orientation.gluedBorder (mirrorBorder b) (mirrorBorder b') T := by
  have hout : ∀ (c : ℝ) (f : ℝ × ℝ → Fin d → ℂ),
      mirrorOut d (stripShift c f) = stripShift c (mirrorOut d f) := fun c f => by
    funext p
    simp [stripShift, Conjugation.reflectStrip]
  have hback : ∀ (c : ℝ) (f : ℝ × ℝ → Fin d → ℂ),
      stripShift c (mirrorBack d f) = mirrorBack d (stripShift c f) := fun c f => by
    funext p
    simp [stripShift, Conjugation.reflectStrip]
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := b'
  simp only [Orientation.gluedBorder_mk, mirrorBorder, Border.transport]
  refine congrArg₂ (fun a c => (⟨m + m', n + n', a, c, _⟩ : StripBorder d)) ?_ ?_
  · funext j
    induction j using Fin.addCases <;> simp [Fin.append_left, Fin.append_right, hout]
  · funext u i
    induction i using Fin.addCases <;> simp [Fin.append_left, Fin.append_right, hback]

section Rows

variable {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}

/-- The equations of a framing with signs frame as well. -/
theorem isFraming_signRows {m n : ℕ} {ψ : Fin m → ℝ × ℝ → Fin d → ℂ}
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {A : Matrix (Fin n) (Fin m) ℝ} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : Border.IsFraming (⟨m, n, ψ, Q, A⟩ : StripBorder d) D (stripSections d) (stripTargets d)
      (stripForms d)) :
    Border.IsFraming (⟨m, n, ψ, fun u => (Matrix.diagonal s).mulVec (Q u),
      Matrix.diagonal s * A⟩ : StripBorder d) D (stripSections d) (stripTargets d)
      (stripForms d) := by
  obtain ⟨hψ, hQ, hadd, hsmul, hsol⟩ := h
  refine ⟨hψ, fun i => ?_, fun u hu v hv => ?_, fun c u hu => ?_, fun f hf y => ?_⟩
  · show (fun u => (Matrix.diagonal s).mulVec (Q u) i) ∈ stripForms d
    simp only [Matrix.mulVec_diagonal]
    have hQi : (fun u => Q u i) ∈ stripForms d := hQ i
    rcases hs i with e | e
    · simpa [e] using hQi
    · simpa [e] using FarFloer.Signs.neg_mem_stripForms hQi
  · show (Matrix.diagonal s).mulVec (Q (u + v)) = _
    rw [show Q (u + v) = Q u + Q v from hadd u hu v hv, Matrix.mulVec_add]
    rfl
  · show (Matrix.diagonal s).mulVec (Q (c • u)) = _
    rw [show Q (c • u) = c • Q u from hsmul c u hu, Matrix.mulVec_smul]
    rfl
  · have e : (Matrix.diagonal s) * (Matrix.diagonal s) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      rcases hs i with e | e <;> simp [e]
    refine (existsUnique_congr fun x => and_congr_right fun _ => ?_).1
      (hsol f hf ((Matrix.diagonal s).mulVec y))
    show (_, Q x.1 + A.mulVec x.2) = (f, (Matrix.diagonal s).mulVec y) ↔
      (_, (Matrix.diagonal s).mulVec (Q x.1) + (Matrix.diagonal s * A).mulVec x.2) = (f, y)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, Prod.mk.injEq, Prod.mk.injEq]
    exact and_congr_right fun _ => ⟨fun h => by rw [h, Matrix.mulVec_mulVec, e, Matrix.one_mulVec],
      fun h => by rw [← h, Matrix.mulVec_mulVec, e, Matrix.one_mulVec]⟩

variable {n : ℕ} (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) (p : Fin n → ℝ × ℝ)
  (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (m k : ℕ) (ψ : Fin m → ℝ × ℝ → Fin d → ℂ)
  (Q₀ : (ℝ × ℝ → Fin d → ℂ) → Fin k → ℝ) (A : Matrix (Fin k) (Fin m) ℝ)
  (Q : (ℝ × ℝ → Fin d → ℂ) → Fin k → ℝ)

/-- The signs of the equations of a sum with spheres under conjugation of the coordinates. -/
def conjRows (k n : ℕ) : Fin (k + n * 2) → ℝ :=
  Fin.addCases (fun _ => 1) fun i => if (i.modNat : ℕ) = 0 then 1 else -1

/-- The signs are `1` or `-1`. -/
theorem conjRows_eq_one_or (k n : ℕ) (i : Fin (k + n * 2)) :
    conjRows k n i = 1 ∨ conjRows k n i = -1 := by
  induction i using Fin.addCases <;> simp only [conjRows, Fin.addCases_left, Fin.addCases_right]
  · simp
  · split_ifs <;> simp

/-- The product of the signs. -/
theorem prod_conjRows (k n : ℕ) : ∏ i, conjRows k n i = (-1) ^ n := by
  rw [Fin.prod_univ_add, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [conjRows, Fin.prod_univ_two, Fin.modNat]

/-- **The border of a reflected sum with spheres** has, after conjugation of the coordinates, the
sign `(-1) ^ n` against the reflected border of the sum. -/
theorem relSign_mirror_sphereSumBorder (hD : IsLinearMap ℝ fun u : Orientation.sectionSubmodule d =>
      D u)
    (h : (mirrorBorder (StripRep.sphereSumBorder (⟨m, k, ψ, Q₀, A⟩ : StripBorder d) M Q p v)
      ).IsFraming D (stripSections d) (stripTargets d) (stripForms d)) :
    (StripRep.sphereSumBorder (mirrorBorder (⟨m, k, ψ, Q₀, A⟩ : StripBorder d))
        (fun q => M (reflectStrip q)) (fun u => Q (mirrorBack d u)) (fun i => reflectStrip (p i))
        (conjCoordinate v)).IsFraming D (stripSections d) (stripTargets d) (stripForms d) ∧
      relSign D (stripSections d) (stripTargets d) (stripForms d)
        (StripRep.sphereSumBorder (mirrorBorder (⟨m, k, ψ, Q₀, A⟩ : StripBorder d))
          (fun q => M (reflectStrip q)) (fun u => Q (mirrorBack d u)) (fun i => reflectStrip (p i))
          (conjCoordinate v))
        (mirrorBorder (StripRep.sphereSumBorder (⟨m, k, ψ, Q₀, A⟩ : StripBorder d) M Q p v)) =
        (-1) ^ n := by
  obtain ⟨ψ', Q', M', he, hψ, hQ, hM⟩ : ∃ ψ' Q' M',
      mirrorBorder (StripRep.sphereSumBorder (⟨m, k, ψ, Q₀, A⟩ : StripBorder d) M Q p v) =
        (⟨m + 0 * 2, k + n * 2, ψ', Q', M'⟩ : StripBorder d) ∧
      (∀ j q, ψ' (Fin.castAdd (0 * 2) j) q = -M (reflectStrip q) (ψ j (reflectStrip q))) ∧
      (∀ u, Q' u = Fin.append (Q (mirrorBack d u)) fun i => if (i.modNat : ℕ) = 0 then
        (v i.divNat (mirrorBack d u (p i.divNat))).re else
        (v i.divNat (mirrorBack d u (p i.divNat))).im) ∧
      ∀ i j, M' i j = Fin.addCases (fun i₁ => Fin.addCases (A i₁) 0 j) 0 i := by
    refine ⟨_, _, _, rfl, fun j q => ?_, fun u => rfl, fun i j => ?_⟩
    · exact (mirrorOut_apply _ q).trans (congrArg Neg.neg (congrFun (Fin.append_left _ _ j) _))
    · induction j using Fin.addCases with
      | left j =>
        induction i using Fin.addCases <;>
          simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> rfl
      | right j => exact (Fin.cast (Nat.zero_mul 2) j).elim0
  have hold : StripRep.sphereSumBorder (mirrorBorder (⟨m, k, ψ, Q₀, A⟩ : StripBorder d))
      (fun q => M (reflectStrip q)) (fun u => Q (mirrorBack d u)) (fun i => reflectStrip (p i))
      (conjCoordinate v) = (⟨m + 0 * 2, k + n * 2, ψ',
        fun u => (Matrix.diagonal (conjRows k n)).mulVec (Q' u),
        Matrix.diagonal (conjRows k n) * M'⟩ : StripBorder d) := by
    simp only [StripRep.sphereSumBorder, mirrorBorder, Border.ofComplex, Border.append,
      Border.transport]
    refine congrArg (fun z => (⟨m + 0 * 2, k + n * 2, z⟩ : StripBorder d))
      (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext j
      induction j using Fin.addCases with
      | left j =>
        funext q
        dsimp only
        rw [Fin.append_left]
        refine Eq.trans ?_ (hψ j q).symm
        show M (reflectStrip q) (mirrorOut d (ψ j) q) = _
        simp
      | right j => exact (Fin.cast (Nat.zero_mul 2) j).elim0
    · funext u i
      simp only [Matrix.mulVec_diagonal, hQ]
      induction i using Fin.addCases with
      | left i => simp [conjRows]
      | right i =>
        rcases eq_or_ne (i.modNat : ℕ) 0 with hi | hi <;>
          simp only [Fin.append_right, conjRows, Fin.addCases_right, hi, if_true, if_false,
            one_mul, neg_one_mul, conjCoordinate_apply, mirrorBack_apply, Complex.conj_re,
            Complex.conj_im]
    · ext i j
      induction j using Fin.addCases with
      | left j =>
        induction i using Fin.addCases <;>
          simp only [Matrix.diagonal_mul, conjRows, hM, Matrix.of_apply, Fin.addCases_left,
            Fin.addCases_right, Pi.zero_apply, one_mul, mul_zero]
        all_goals rfl
      | right j => exact (Fin.cast (Nat.zero_mul 2) j).elim0
  rw [he] at h ⊢
  have hf := isFraming_signRows (conjRows_eq_one_or k n) h
  rw [hold]
  refine ⟨hf, (Orientation.relSign_changeRows (U0 := Orientation.sectionSubmodule d)
    (T0 := Orientation.targetSubmodule d) hD hf h).trans ?_⟩
  rw [Matrix.det_diagonal, prod_conjRows]
  rcases Nat.even_or_odd n with hn | hn <;> simp [hn.neg_one_pow]

end Rows

end FurtherProofs.DInvariant.FloerTheory.MirrorSigns

end
