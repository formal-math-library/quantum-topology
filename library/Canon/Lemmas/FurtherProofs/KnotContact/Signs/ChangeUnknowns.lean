/-
Relative signs of framings with other unknowns, read on solutions.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# A change of unknowns

Two framings of a linear map `D` may have added unknowns whose vectors differ by a matrix and by
images under `D`.  Their relative sign is the sign of the determinant of the matrix times the
quotient of the signs of the determinants of their equations on solutions.

## Main results

* `KnotContact.compMatrix_mulVec`: the comparison matrix on a vector.
* `KnotContact.relSign_mul_sign_det`: a change of unknowns.
* `KnotContact.relSign_addUnknowns`: further unknowns.
-/

open FloerAnalysis.Orientation SingularInstanton

noncomputable section

namespace KnotContact

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}

/-- The comparison matrix on a vector, read from a solution of the second extended equation. -/
theorem compMatrix_mulVec (hD : IsLinearMap ℝ fun u : U0 => D u) {μ ν : ℕ} {ψ ψ' : Fin μ → T}
    {Q Q' : U → Fin ν → ℝ} {M M' : Matrix (Fin ν) (Fin μ) ℝ}
    (hf : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
    (hg : Border.IsFraming (⟨μ, ν, ψ', Q', M'⟩ : Border U T) D U0 T0 Q0)
    (u : U0) {p q : Fin μ → ℝ} {y : Fin ν → ℝ}
    (h : Border.extend D ψ' Q' M' (u, q) = (∑ j, p j • (ψ j - ψ' j), y)) :
    (Border.compMatrix D (U0 : Set U) ψ ψ' Q Q' M M').mulVec (Sum.elim p y) =
      Sum.elim (p + q) (y + (Q u - Q' u + (M - M').mulVec q)) := by
  obtain ⟨hψ, -, fadd, fsmul, -⟩ := (Border.isFraming_mk_iff ψ Q M).1 hf
  obtain ⟨hψ', -, gadd, gsmul, gsol⟩ := (Border.isFraming_mk_iff ψ' Q' M').1 hg
  let QL : U0 →ₗ[ℝ] Fin ν → ℝ :=
    ⟨⟨fun u => Q u, fun u v => fadd _ u.2 _ v.2⟩, fun c u => fsmul c _ u.2⟩
  let QL' : U0 →ₗ[ℝ] Fin ν → ℝ :=
    ⟨⟨fun u => Q' u, fun u v => gadd _ u.2 _ v.2⟩, fun c u => gsmul c _ u.2⟩
  let E : U0 × (Fin μ → ℝ) →ₗ[ℝ] T × (Fin ν → ℝ) :=
    ((IsLinearMap.mk' _ hD).coprod (Fintype.linearCombination ℝ ψ')).prod (QL'.coprod M'.mulVecLin)
  let V : U0 × (Fin μ → ℝ) →ₗ[ℝ] (Fin ν → ℝ) := (QL - QL').coprod (M - M').mulVecLin
  let w : Fin μ ⊕ Fin ν → T × (Fin ν → ℝ) :=
    Sum.elim (fun j => (ψ j - ψ' j, 0)) fun i => (0, Pi.single i 1)
  have hw (k) : (w k).1 ∈ T0 := by
    rcases k with j | i
    exacts [T0.sub_mem (hψ j) (hψ' j), T0.zero_mem]
  have hs (k) := Border.solve_spec (gsol _ (hw k) (w k).2).exists
  let s (k) : U0 × (Fin μ → ℝ) := (⟨_, (hs k).1⟩, (Border.solve D (U0 : Set U) ψ' Q' M' (w k)).2)
  have hEs (k) : E (s k) = w k := (hs k).2
  have hinj : Function.Injective E := (injective_iff_map_eq_zero E).2 fun a ha =>
    Prod.ext_iff.2 ((Prod.ext_iff.1 ((gsol 0 T0.zero_mem 0).unique (y₁ := ((a.1 : U), a.2))
      (y₂ := (((0 : U0) : U), 0)) ⟨a.1.2, ha⟩ ⟨U0.zero_mem, map_zero E⟩)).imp Subtype.ext id)
  have key : (u, q) = ∑ k, Sum.elim p y k • s k := hinj (by
    rw [map_sum]
    simp only [map_smul, hEs]
    refine Eq.trans (b := (∑ j, p j • (ψ j - ψ' j), y)) h ?_
    refine Prod.ext ?_ (funext fun i => ?_) <;>
      simp [w, Prod.fst_sum, Prod.snd_sum, Pi.single_apply])
  have hV : V (u, q) = ∑ k, Sum.elim p y k • V (s k) := by
    rw [key, map_sum]
    simp only [map_smul]
  have hq : q = ∑ k, Sum.elim p y k • (s k).2 := (congrArg Prod.snd key).trans Prod.snd_sum
  funext l
  have hC (k) : Border.compMatrix D (U0 : Set U) ψ ψ' Q Q' M M' l k =
    (1 : Matrix _ _ ℝ) l k + Sum.elim (s k).2 (V (s k)) l := rfl
  simp only [Matrix.mulVec, dotProduct, hC, add_mul, Finset.sum_add_distrib]
  change (1 : Matrix _ _ ℝ).mulVec (Sum.elim p y) l + _ = _
  rw [Matrix.one_mulVec]
  rcases l with j | i
  · refine congrArg (p j + ·) ((congrFun hq j).trans ?_).symm
    simp [mul_comm]
  · refine congrArg (y i + ·) ((congrFun hV i).trans ?_).symm
    simp [mul_comm]

/-- **A change of unknowns.**  If the vectors of two framings are related by the matrix `P`, up to
images under `D`, their relative sign is read on solutions of the extended equation with right-hand
side zero. -/
theorem relSign_mul_sign_det (hD : IsLinearMap ℝ fun u : U0 => D u) {μ ν : ℕ} {ψ ψ' : Fin μ → T}
    {Q Q' : U → Fin ν → ℝ} {M M' : Matrix (Fin ν) (Fin μ) ℝ}
    (hf : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
    (hg : Border.IsFraming (⟨μ, ν, ψ', Q', M'⟩ : Border U T) D U0 T0 Q0)
    {P : Matrix (Fin μ) (Fin μ) ℝ} {h : Fin μ → U0} (hψ : ∀ j, ψ j = D (h j) + ∑ i, P i j • ψ' i)
    {k : Fin ν → U0} {p : Matrix (Fin μ) (Fin ν) ℝ} (hk : ∀ b, D (k b) + ∑ j, p j b • ψ j = 0) :
    relSign D (U0 : Set U) T0 Q0 (⟨μ, ν, ψ, Q, M⟩ : Border U T) ⟨μ, ν, ψ', Q', M'⟩ *
        (SignType.sign ((Matrix.of fun i b => Q' (k b + ∑ j, p j b • h j : U0) i) +
          M' * (P * p)).det : ℤ) =
      SignType.sign P.det *
        (SignType.sign ((Matrix.of fun i b => Q (k b) i) + M * p).det : ℤ) := by
  obtain ⟨-, -, gadd, gsmul, -⟩ := (Border.isFraming_mk_iff ψ' Q' M').1 hg
  let QL' : U0 →ₗ[ℝ] Fin ν → ℝ :=
    ⟨⟨fun u => Q' u, fun u v => gadd _ u.2 _ v.2⟩, fun c u => gsmul c _ u.2⟩
  have h1 (j) := compMatrix_mulVec hD hf hg (h j) (p := Pi.single j 1) (q := (P - 1).col j)
    (y := Q' (h j) + M'.mulVec ((P - 1).col j)) (Prod.ext (by
      simp [Border.extend, hψ j, sub_smul, Matrix.one_apply, Pi.single_apply, add_sub_assoc]) rfl)
  have h2 (b) := compMatrix_mulVec hD hf hg (k b) (p := -p.col b) (q := p.col b)
    (y := Q' (k b) + M'.mulVec (p.col b)) (Prod.ext (by
      simp [Border.extend, smul_sub, eq_neg_of_add_eq_zero_left (hk b),
        Finset.sum_add_distrib]) rfl)
  have hadd (a b : Fin ν → ℝ) (q : Fin μ → ℝ) (m : Fin ν) :
      (b + M'.mulVec q + (a - b + (M - M').mulVec q)) m = a m + M.mulVec q m := by
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec]
    ring
  have hC : Border.compMatrix D (U0 : Set U) ψ ψ' Q Q' M M' *
      Matrix.fromBlocks 1 (-p) ((Matrix.of fun i j => Q' (h j) i) + M' * (P - 1))
        ((Matrix.of fun i b => Q' (k b) i) + M' * p) = Matrix.fromBlocks P 0
          ((Matrix.of fun i j => Q (h j) i) + M * (P - 1))
          ((Matrix.of fun i b => Q (k b) i) + M * p) := by
    ext l c
    rcases c with j | b
    · refine Eq.trans (congrArg (fun w => (Border.compMatrix D (U0 : Set U) ψ ψ' Q Q' M M').mulVec
        w l) (funext fun m => ?_)) ((congrFun (h1 j) l).trans ?_)
      · rcases m with m | m
        · simp [Matrix.one_apply, Pi.single_apply]
        · rfl
      · rcases l with m | m
        · simp [Matrix.one_apply, Pi.single_apply]
        · exact hadd _ _ _ m
    · refine Eq.trans (congrArg (fun w => (Border.compMatrix D (U0 : Set U) ψ ψ' Q Q' M M').mulVec
        w l) (funext fun m => ?_)) ((congrFun (h2 b) l).trans ?_)
      · rcases m with m | m <;> rfl
      · rcases l with m | m
        · simp
        · exact hadd _ _ _ m
  have hdet := congrArg Matrix.det hC
  rw [Matrix.det_mul, Matrix.det_fromBlocks_one₁₁, Matrix.det_fromBlocks_zero₁₂] at hdet
  have e : (Matrix.of fun i b => Q' (k b) i) + M' * p -
      ((Matrix.of fun i j => Q' (h j) i) + M' * (P - 1)) * -p =
      (Matrix.of fun i b => Q' (k b + ∑ j, p j b • h j : U0) i) + M' * (P * p) := by
    have e1 : (Matrix.of fun i b => Q' (k b + ∑ j, p j b • h j : U0) i) =
        (Matrix.of fun i b => Q' (k b) i) + (Matrix.of fun i j => Q' (h j) i) * p := by
      ext i b
      refine (congrFun (map_add QL' _ _) i).trans ?_
      simp only [map_sum, map_smul]
      simp [QL', Matrix.mul_apply, mul_comm]
    rw [e1, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub]
    abel
  rw [relSign_eq_sign_compMatrix hD hf hg, ← e]
  have := congrArg (fun a : ℝ => (SignType.sign a : ℤ)) hdet
  simpa only [sign_mul, SignType.coe_mul] using this

/-- **Elimination.**  A framing with the vectors `D (e j)` and one with the vectors `D (ζ j)` and
`D (η l)`, where `ζ j` differs from `e j`, and `η l` from a combination of them, by admitted
unknowns, are compared on solutions `v` of `D v = 0` that are admitted up to such combinations. -/
theorem relSign_addUnknowns {U1 : Submodule ℝ U} (hU : U0 ≤ U1)
    (hD : IsLinearMap ℝ fun u : U1 => D u) (h0 : (fun _ => (0 : ℝ)) ∈ Q0) {a c n : ℕ}
    {e ζ : Fin a → U} (he : ∀ j, e j ∈ U1) (hζ : ∀ j, ζ j - e j ∈ U0) {η : Fin c → U}
    {C : Matrix (Fin a) (Fin c) ℝ} (hη : ∀ l, η l - ∑ j, C j l • e j ∈ U0) {v : Fin n → U}
    {B : Matrix (Fin a) (Fin n) ℝ}
    (hv : ∀ i, v i - ∑ j, B j i • e j ∈ U0) (hDv : ∀ i, D (v i) = 0) {Q : U → Fin (n + c) → ℝ}
    (hQ : IsLinearMap ℝ Q) (hQζ : ∀ j, Q (ζ j) = 0) {Q' : U → Fin n → ℝ} (hQ' : IsLinearMap ℝ Q')
    (hQe : ∀ j, Q' (e j) = 0)
    (hf : Border.IsFraming (⟨a + c, n + c, fun j => D (Fin.append ζ η j), Q, 0⟩ : Border U T)
      D U0 T0 Q0)
    (hg : Border.IsFraming (⟨a, n, fun j => D (e j), Q', 0⟩ : Border U T) D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0
        (⟨a + c, n + c, fun j => D (Fin.append ζ η j), Q, 0⟩ : Border U T)
        ⟨a, n, fun j => D (e j), Q', 0⟩ *
          ((-1) ^ c * (SignType.sign (Matrix.of fun i b => Q' (v b) i).det : ℤ)) =
      (SignType.sign (Matrix.of fun i b => Q (Fin.append v η b) i).det : ℤ) := by
  have hD0 : IsLinearMap ℝ fun u : U0 => D u :=
    ⟨fun u v => hD.map_add ⟨u, hU u.2⟩ ⟨v, hU v.2⟩, fun c u => hD.map_smul c ⟨u, hU u.2⟩⟩
  have hs := isFraming_stabilise h0 hg c
  rw [← relSign_trans hD0 hf hs hg, relSign_stabilise hD0 h0 hg, mul_one]
  have hsub {w : Fin a → U} (hw : ∀ j, w j ∈ U1) (b : Fin a → ℝ) {u : U} (hu : u ∈ U1) :
      D (u - ∑ j, b j • w j) = D u - ∑ j, b j • D (w j) := by
    have := (IsLinearMap.mk' _ hD).map_sub ⟨u, hu⟩ (∑ j, b j • ⟨w j, hw j⟩)
    simp only [map_sum, map_smul] at this
    simpa using this
  have hmem {b : Fin a → ℝ} {u : U} (hu : u - ∑ j, b j • e j ∈ U0) : u - ∑ j, b j • ζ j ∈ U0 := by
    convert U0.sub_mem hu (U0.sum_mem (t := .univ) fun j _ => U0.smul_mem (b j) (hζ j)) using 1
    simp [smul_sub]
  have hζ1 (j) : ζ j ∈ U1 := by simpa using U1.add_mem (hU (hζ j)) (he j)
  have hmem1 {b : Fin a → ℝ} {u : U} (hu : u - ∑ j, b j • e j ∈ U0) : u ∈ U1 := by
    simpa using U1.add_mem (hU hu) (U1.sum_mem (t := .univ) fun j _ => U1.smul_mem (b j) (he j))
  let P : Matrix (Fin (a + c)) (Fin (a + c)) ℝ :=
    (Matrix.fromBlocks 1 C 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let p : Matrix (Fin (a + c)) (Fin (n + c)) ℝ :=
    (Matrix.fromBlocks B C 0 (-1)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let h : Fin (a + c) → U0 := Fin.append (fun j => ⟨_, hζ j⟩) fun l => ⟨_, hη l⟩
  let k : Fin (n + c) → U0 := Fin.append (fun i => ⟨_, hmem (hv i)⟩) fun l => ⟨_, hmem (hη l)⟩
  have key := relSign_mul_sign_det hD0 hf hs (P := P) (p := p) (h := h) (k := k) (fun j => by
    induction j using Fin.addCases with
    | left j =>
      simpa [Fin.sum_univ_add, P, h, Matrix.one_apply] using
        (IsLinearMap.mk' _ hD).map_add ⟨_, hU (hζ j)⟩ ⟨_, he j⟩
    | right l =>
      simp [Fin.sum_univ_add, P, h, Matrix.one_apply, hsub he _ (hmem1 (hη l))]) (fun b => by
    induction b using Fin.addCases with
    | left i =>
      simp [Fin.sum_univ_add, p, k, hsub hζ1 _ (hmem1 (hv i)), hDv]
    | right l =>
      simp [Fin.sum_univ_add, p, k, hsub hζ1 _ (hmem1 (hη l)), Matrix.one_apply]
      abel)
  have hQsub {m : ℕ} {q : U → Fin m → ℝ} (hq : IsLinearMap ℝ q) {w : Fin a → U}
      (hw : ∀ j, q (w j) = 0) (b : Fin a → ℝ) (u : U) : q (u - ∑ j, b j • w j) = q u := by
    have := (IsLinearMap.mk' _ hq).map_sub u (∑ j, b j • w j)
    simp only [map_sum, map_smul] at this
    simpa [hw] using this
  have hP : P.det = 1 := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      Matrix.det_one, mul_one]
  have e2 : (Matrix.of fun i b => Q (k b) i) + (0 : Matrix (Fin (n + c)) (Fin (a + c)) ℝ) * p =
      Matrix.of fun i b => Q (Fin.append v η b) i := by
    rw [Matrix.zero_mul, add_zero]
    ext i b
    induction b using Fin.addCases <;> simp [k, hQsub hQ hQζ]
  rw [hP, sign_one, SignType.coe_one, one_mul, e2] at key
  rw [← key]
  have hM : (Matrix.of fun i j => Fin.addCases (fun i₁ : Fin n => Fin.addCases
      ((0 : Matrix (Fin n) (Fin a) ℝ) i₁) 0 j) (fun i₂ : Fin c => Fin.addCases 0
        ((1 : Matrix (Fin c) (Fin c) ℝ) i₂) j) i : Matrix (Fin (n + c)) (Fin (a + c)) ℝ) =
      (Matrix.fromBlocks 0 0 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
  have hk (b) : ((k b + ∑ j, p j b • h j : U0) : U) =
      Fin.append (fun i => v i - ∑ j, B j i • e j) 0 b := by
    induction b using Fin.addCases <;>
      simp [k, h, p, Fin.sum_univ_add, smul_sub, Matrix.one_apply]
  have e1 : (Matrix.of fun i b =>
      (Fin.append (Q' (k b + ∑ j, p j b • h j : U0)) 0 : Fin (n + c) → ℝ) i) +
      (Matrix.fromBlocks 0 0 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm * (P * p) =
      (Matrix.fromBlocks (Matrix.of fun i b => Q' (v b) i) 0 0 (-1)).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    ext i b
    induction i using Fin.addCases <;> induction b using Fin.addCases <;>
      simp [hk, hQsub hQ' hQe, hQ'.map_zero]
  congr 1
  refine Eq.trans ?_ (congrArg (fun A : Matrix (Fin (n + c)) (Fin (n + c)) ℝ =>
    (SignType.sign A.det : ℤ)) ((congrArg (_ + · * (P * p)) hM).trans e1)).symm
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, sign_mul,
    SignType.coe_mul, mul_comm]
  simp [sign_pow]

end KnotContact

end
