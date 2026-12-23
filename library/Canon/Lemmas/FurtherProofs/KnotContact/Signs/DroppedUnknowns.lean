/-
Relative signs of framings when unknowns that solutions need are dropped.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ChangeUnknowns

/-!
# Dropped unknowns

A framing of a linear map `D` may have unknowns `η l` that a second framing lacks.  If solutions of
`D w = 0` express the vectors `D (η l)` by the other ones, the two framings are compared on these
solutions and on those that do without `η`.

## Main results

* `KnotContact.relSign_dropUnknowns`: dropped unknowns.
-/

open FloerAnalysis.Orientation SingularInstanton

noncomputable section

namespace KnotContact

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 U1 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}

/-- **Dropped unknowns.**  A framing with the vectors `D (ζ j)` and `D (η l)`, where `ζ` is the
combination of `e` by the matrix `M` up to admitted unknowns, and one with the vectors `D (e j)`
are compared on solutions `v` that are admitted up to combinations of `ζ`, and on solutions `w`
that are so up to combinations of `ζ` and the combinations of `η` by an invertible matrix `A`. -/
theorem relSign_dropUnknowns (hU : U0 ≤ U1)
    (hD : IsLinearMap ℝ fun u : U1 => D u) (h0 : (fun _ => (0 : ℝ)) ∈ Q0) {a c n : ℕ}
    {e ζ : Fin a → U} (he : ∀ j, e j ∈ U1) {M : Matrix (Fin a) (Fin a) ℝ}
    (hζ : ∀ j, ζ j - ∑ i, M i j • e i ∈ U0) {η : Fin c → U} (hη : ∀ l, η l ∈ U1)
    {v : Fin n → U} {B : Matrix (Fin a) (Fin n) ℝ} (hv : ∀ i, v i - ∑ j, B j i • ζ j ∈ U0)
    (hDv : ∀ i, D (v i) = 0) {w : Fin c → U} {B' : Matrix (Fin a) (Fin c) ℝ}
    {A : Matrix (Fin c) (Fin c) ℝ}
    (hw : ∀ l, w l - ∑ j, B' j l • ζ j - ∑ m, A m l • η m ∈ U0) (hDw : ∀ l, D (w l) = 0)
    (hA : A.det ≠ 0) {Q : U → Fin (n + c) → ℝ}
    (hQ : IsLinearMap ℝ Q) (hQζ : ∀ j, Q (ζ j) = 0) (hQη : ∀ l, Q (η l) = 0)
    {Q' : U → Fin n → ℝ} (hQ' : IsLinearMap ℝ Q') (hQe : ∀ j, Q' (e j) = 0)
    (hf : Border.IsFraming (⟨a + c, n + c, fun j => D (Fin.append ζ η j), Q, 0⟩ : Border U T)
      D U0 T0 Q0)
    (hg : Border.IsFraming (⟨a, n, fun j => D (e j), Q', 0⟩ : Border U T) D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0
        (⟨a + c, n + c, fun j => D (Fin.append ζ η j), Q, 0⟩ : Border U T)
        ⟨a, n, fun j => D (e j), Q', 0⟩ *
          ((SignType.sign A.det : ℤ) * (SignType.sign (Matrix.of fun i b => Q' (v b) i).det : ℤ)) =
      (SignType.sign M.det : ℤ) *
        (SignType.sign (Matrix.of fun i b => Q (Fin.append v w b) i).det : ℤ) := by
  have hD0 : IsLinearMap ℝ fun u : U0 => D u :=
    ⟨fun u v => hD.map_add ⟨u, hU u.2⟩ ⟨v, hU v.2⟩, fun c u => hD.map_smul c ⟨u, hU u.2⟩⟩
  have hs := isFraming_stabilise h0 hg c
  rw [← relSign_trans hD0 hf hs hg, relSign_stabilise hD0 h0 hg, mul_one]
  let C : Matrix (Fin a) (Fin c) ℝ := -(M * (B' * A⁻¹))
  have hsum {p q r : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (Y : Matrix (Fin q) (Fin r) ℝ)
      (f : Fin p → U) (k : Fin r) : ∑ l, Y l k • ∑ i, X i l • f i = ∑ i, (X * Y) i k • f i := by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have hη0 (l) : η l - ∑ i, C i l • e i - ∑ m, A⁻¹ m l • w m ∈ U0 := by
    have h1 := U0.sum_mem (t := .univ) fun m _ => U0.smul_mem (A⁻¹ m l) (hw m)
    have h2 := U0.sum_mem (t := .univ) fun j _ => U0.smul_mem ((B' * A⁻¹) j l) (hζ j)
    convert U0.neg_mem (U0.add_mem h1 h2) using 1
    simp only [smul_sub, Finset.sum_sub_distrib, hsum, Matrix.mul_nonsing_inv A hA.isUnit]
    simp [C, Matrix.one_apply]
    abel
  have hsub {m : ℕ} {f : Fin m → U} (hf : ∀ j, f j ∈ U1) (b : Fin m → ℝ) {u : U} (hu : u ∈ U1) :
      D (u - ∑ j, b j • f j) = D u - ∑ j, b j • D (f j) := by
    have := (IsLinearMap.mk' _ hD).map_sub ⟨u, hu⟩ (∑ j, b j • ⟨f j, hf j⟩)
    simp only [map_sum, map_smul] at this
    simpa using this
  have hmem {m : ℕ} {f : Fin m → U} (hf : ∀ j, f j ∈ U1) {b : Fin m → ℝ} {u : U}
      (hu : u - ∑ j, b j • f j ∈ U1) : u ∈ U1 := by
    simpa using U1.add_mem hu (U1.sum_mem (t := .univ) fun j _ => U1.smul_mem (b j) (hf j))
  have hζ1 (j) : ζ j ∈ U1 := hmem he (hU (hζ j))
  have hv1 (i) : v i ∈ U1 := hmem hζ1 (hU (hv i))
  have hw0 (l) : w l - ∑ j, B' j l • ζ j ∈ U1 := hmem hη (hU (hw l))
  have hw1 (l) : w l ∈ U1 := hmem hζ1 (hw0 l)
  let P : Matrix (Fin (a + c)) (Fin (a + c)) ℝ :=
    (Matrix.fromBlocks M C 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let p : Matrix (Fin (a + c)) (Fin (n + c)) ℝ :=
    (Matrix.fromBlocks B B' 0 A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let h : Fin (a + c) → U0 := Fin.append (fun j => ⟨_, hζ j⟩) fun l => ⟨_, hη0 l⟩
  let k : Fin (n + c) → U0 := Fin.append (fun i => ⟨_, hv i⟩) fun l => ⟨_, hw l⟩
  have key := relSign_mul_sign_det hD0 hf hs (P := P) (p := p) (h := h) (k := k) (fun j => by
    induction j using Fin.addCases with
    | left j => simp [Fin.sum_univ_add, P, h, hsub he _ (hζ1 j)]
    | right l =>
      simp [Fin.sum_univ_add, P, h, hsub he _ (hη l), hsub hw1 _ (hmem hw1 (hU (hη0 l))), hDw])
      (fun b => by
    induction b using Fin.addCases with
    | left i => simp [Fin.sum_univ_add, p, k, hsub hζ1 _ (hv1 i), hDv]
    | right l => simp [Fin.sum_univ_add, p, k, hsub hη _ (hw0 l), hsub hζ1 _ (hw1 l), hDw])
  have hQsub {m r : ℕ} {q : U → Fin m → ℝ} (hq : IsLinearMap ℝ q) {f : Fin r → U}
      (hf : ∀ j, q (f j) = 0) (b : Fin r → ℝ) (u : U) : q (u - ∑ j, b j • f j) = q u := by
    have := (IsLinearMap.mk' _ hq).map_sub u (∑ j, b j • f j)
    simp only [map_sum, map_smul] at this
    simpa [hf] using this
  have hP : P.det = M.det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have e2 : (Matrix.of fun i b => Q (k b) i) + (0 : Matrix (Fin (n + c)) (Fin (a + c)) ℝ) * p =
      Matrix.of fun i b => Q (Fin.append v w b) i := by
    rw [Matrix.zero_mul, add_zero]
    ext i b
    induction b using Fin.addCases <;> simp [k, hQsub hQ hQζ, hQsub hQ hQη]
  rw [hP, e2] at key
  rw [← key]
  have hM : (Matrix.of fun i j => Fin.addCases (fun i₁ : Fin n => Fin.addCases
      ((0 : Matrix (Fin n) (Fin a) ℝ) i₁) 0 j) (fun i₂ : Fin c => Fin.addCases 0
        ((1 : Matrix (Fin c) (Fin c) ℝ) i₂) j) i : Matrix (Fin (n + c)) (Fin (a + c)) ℝ) =
      (Matrix.fromBlocks 0 0 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
  have hk (i) : (k (.castAdd c i) : U) + ∑ j, p j (.castAdd c i) • (h j : U) =
      v i - ∑ j, (M * B) j i • e j := by
    rw [← hsum]
    simp [k, h, p, Fin.sum_univ_add, smul_sub]
  have e1 : (Matrix.of fun i b =>
      (Fin.append (Q' (k b + ∑ j, p j b • h j : U0)) 0 : Fin (n + c) → ℝ) i) +
      (Matrix.fromBlocks 0 0 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm * (P * p) =
      (Matrix.fromBlocks (Matrix.of fun i b => Q' (v b) i) (Matrix.of fun i l =>
        Q' (k (Fin.natAdd n l) + ∑ j, p j (Fin.natAdd n l) • h j : U0) i) 0 A).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    ext i b
    induction i using Fin.addCases <;> induction b using Fin.addCases <;>
      simp [hk, hQsub hQ' hQe]
  congr 1
  refine Eq.trans ?_ (congrArg (fun A : Matrix (Fin (n + c)) (Fin (n + c)) ℝ =>
    (SignType.sign A.det : ℤ)) ((congrArg (_ + · * (P * p)) hM).trans e1)).symm
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, sign_mul, SignType.coe_mul,
    mul_comm]

end KnotContact

end
