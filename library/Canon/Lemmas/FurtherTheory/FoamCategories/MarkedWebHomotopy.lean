import Canon.FoamCategories.MarkedWeb
import Canon.Lemmas.FoamCategories.ColouredKR.Koszul
import Canon.Lemmas.FoamCategories.ColouredKR.RowWeights

/-!
# The null-homotopic maps between factorizations of marked webs

They are closed under sums and scalars, are absorbed by composition with morphisms on both sides,
and contain the multiplications by both entries of every row.
-/

open MvPolynomial

namespace FurtherTheory

open FoamCat FoamCat.MarkedWeb

variable {B : Type} {col : B → ℕ} {k : Type} [CommRing k]

section Ideal

variable {W W' W'' : MarkedWeb B col} {N : ℕ}

/-- A composite of maps linear over the boundary ring is linear over it. -/
theorem isBoundaryLinear_comp {f : W.Space k →ₗ[k] W'.Space k}
    {g : W'.Space k →ₗ[k] W''.Space k} (hf : IsBoundaryLinear f) (hg : IsBoundaryLinear g) :
    IsBoundaryLinear (g ∘ₗ f) := fun p x => by
  rw [LinearMap.comp_apply, hf p x, hg p (f x), LinearMap.comp_apply]

/-- Parities and degrees add under composition. -/
theorem isHomogeneous_comp {f : W.Space k →ₗ[k] W'.Space k}
    {g : W'.Space k →ₗ[k] W''.Space k} {ε ε' : ZMod 2} {j j' : ℤ}
    (hf : IsHomogeneous N f ε j) (hg : IsHomogeneous N g ε' j') :
    IsHomogeneous N (g ∘ₗ f) (ε + ε') (j + j') := fun e i x hx => by
  have h := hg _ _ _ (hf e i x hx)
  rwa [add_assoc, add_assoc] at h

/-- A null-homotopic map of degree `j` has parity `0` and degree `j`. -/
theorem isHomogeneous_of_isNullHomotopic {f : W.Space k →ₗ[k] W'.Space k} {j : ℤ}
    (hf : IsNullHomotopic N f j) : IsHomogeneous N f 0 j := by
  obtain ⟨h, -, hh, rfl⟩ := hf
  intro e i x hx
  have h₁ := isHomogeneous_comp (W.isHomogeneous_differential k N) hh e i x hx
  have h₂ := isHomogeneous_comp hh (W'.isHomogeneous_differential k N) e i x hx
  rw [show (1 : ZMod 2) + 1 = 0 from rfl] at h₁ h₂
  rw [show (N : ℤ) + 1 + (j - ((N : ℤ) + 1)) = j by ring] at h₁
  rw [show j - ((N : ℤ) + 1) + ((N : ℤ) + 1) = j by ring] at h₂
  exact Submodule.add_mem _ h₁ h₂

/-- Sums of null-homotopic maps are null-homotopic. -/
theorem isNullHomotopic_add {f g : W.Space k →ₗ[k] W'.Space k} {j : ℤ}
    (hf : IsNullHomotopic N f j) (hg : IsNullHomotopic N g j) :
    IsNullHomotopic N (f + g) j := by
  obtain ⟨h, hl, hh, rfl⟩ := hf
  obtain ⟨h', hl', hh', rfl⟩ := hg
  refine ⟨h + h', fun p x => by simp [hl p x, hl' p x, smul_add],
    fun e i x hx => Submodule.add_mem _ (hh e i x hx) (hh' e i x hx), ?_⟩
  rw [LinearMap.add_comp, LinearMap.comp_add]
  abel

/-- Scalar multiples of null-homotopic maps are null-homotopic. -/
theorem isNullHomotopic_smul (c : k) {f : W.Space k →ₗ[k] W'.Space k} {j : ℤ}
    (hf : IsNullHomotopic N f j) : IsNullHomotopic N (c • f) j := by
  obtain ⟨h, hl, hh, rfl⟩ := hf
  refine ⟨c • h, fun p x => ?_, fun e i x hx => Submodule.smul_mem _ c (hh e i x hx), ?_⟩
  · rw [LinearMap.smul_apply, hl p x, LinearMap.smul_apply, smul_comm]
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_add]

/-- A morphism after a null-homotopic map gives a null-homotopic map. -/
theorem isNullHomotopic_comp_left {f : W.Space k →ₗ[k] W'.Space k}
    {g : W'.Space k →ₗ[k] W''.Space k} {j j' : ℤ} (hg : IsMorphism N g j')
    (hf : IsNullHomotopic N f j) : IsNullHomotopic N (g ∘ₗ f) (j + j') := by
  obtain ⟨h, hl, hh, rfl⟩ := hf
  refine ⟨g ∘ₗ h, isBoundaryLinear_comp hl hg.1, ?_, ?_⟩
  · have h₁ := isHomogeneous_comp hh hg.2.1
    rwa [add_zero, show j - ((N : ℤ) + 1) + j' = j + j' - ((N : ℤ) + 1) by ring] at h₁
  · rw [LinearMap.comp_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hg.2.2]
    simp only [LinearMap.comp_assoc]

/-- A null-homotopic map after a morphism is null-homotopic. -/
theorem isNullHomotopic_comp_right {g : W.Space k →ₗ[k] W'.Space k}
    {f : W'.Space k →ₗ[k] W''.Space k} {j j' : ℤ} (hg : IsMorphism N g j')
    (hf : IsNullHomotopic N f j) : IsNullHomotopic N (f ∘ₗ g) (j' + j) := by
  obtain ⟨h, hl, hh, rfl⟩ := hf
  refine ⟨h ∘ₗ g, isBoundaryLinear_comp hg.1 hl, ?_, ?_⟩
  · have h₁ := isHomogeneous_comp hg.2.1 hh
    rwa [zero_add, show j' + (j - ((N : ℤ) + 1)) = j' + j - ((N : ℤ) + 1) by ring] at h₁
  · rw [LinearMap.add_comp, LinearMap.comp_assoc, ← hg.2.2]
    simp only [LinearMap.comp_assoc]

end Ideal

section Koszul

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The Koszul operator of the sequences `a` and `b` on the subsets of `Fin m`. -/
noncomputable def wedgeContract (a b : Fin m → R) :
    (Finset (Fin m) →₀ R) →ₗ[R] (Finset (Fin m) →₀ R) :=
  Finsupp.linearCombination R fun S => ∑ r, Finsupp.single (symmDiff S {r})
    ((-1) ^ (S.filter (· < r)).card * if r ∈ S then b r else a r)

/-- The Koszul operator is additive in its two sequences. -/
theorem koszulMap_add (a a' b b' : Fin m → R) :
    wedgeContract (a + a') (b + b') = wedgeContract a b + wedgeContract a' b' := by
  refine Finsupp.lhom_ext' fun S => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply, wedgeContract,
    Finsupp.linearCombination_single, one_smul, ← Finset.sum_add_distrib, ← Finsupp.single_add]
  refine Finset.sum_congr rfl fun r _ => congrArg (Finsupp.single _) ?_
  split_ifs <;> simp [mul_add]

/-- Two Koszul operators anticommute to the multiplication by their pairing. -/
theorem koszulMap_anticomm (a a' b b' : Fin m → R) (x : Finset (Fin m) →₀ R) :
    wedgeContract a' b' (wedgeContract a b x) + wedgeContract a b (wedgeContract a' b' x) =
      (∑ r, (a r * b' r + a' r * b r)) • x := by
  have h : ∀ (c d : Fin m → R) (y : Finset (Fin m) →₀ R),
      wedgeContract c d (wedgeContract c d y) = (∑ r, c r * d r) • y :=
    fun c d y => Koszul.linearCombination_linearCombination c d y
  have hs := h (a + a') (b + b') x
  simp only [koszulMap_add, LinearMap.add_apply, map_add, h] at hs
  have hsum : ∑ r, (a + a') r * (b + b') r = (∑ r, (a r * b' r + a' r * b r)) +
      ((∑ r, a r * b r) + ∑ r, a' r * b' r) := by
    simp only [← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hsum, add_smul, add_smul] at hs
  rw [← sub_eq_zero] at hs ⊢
  rw [← hs]
  abel

end Koszul

section Rows

variable (W : MarkedWeb B col) (N : ℕ)

/-- Multiplication by a polynomial on the factorization of a web, linear over the ground ring. -/
noncomputable def mulMap (p : MvPolynomial W.Var k) : W.Space k →ₗ[k] W.Space k :=
  (LinearMap.lsmul (MvPolynomial W.Var k) (W.Space k) p).restrictScalars k

/-- A map of all the rows that is linear over the ring of all segments gives a homotopy, once it
has parity `1` and the degree asked. -/
theorem isNullHomotopic_of_koszul (a b : Fin W.numRows → MvPolynomial W.Var k) (j : ℤ)
    (ha : ∀ r, IsWeightedHomogeneous varDegree (a r) (j - ((N : ℤ) + 1) - W.rowDegree N r))
    (hb : ∀ r, IsWeightedHomogeneous varDegree (b r) (j - ((N : ℤ) + 1) + W.rowDegree N r)) :
    IsNullHomotopic N
      (mulMap W (∑ r, (W.rowLeft k N r * b r + a r * W.rowRight k r))) j := by
  refine ⟨(wedgeContract a b).restrictScalars k, fun p x => (wedgeContract a b).map_smul _ _,
    fun ε i x hx => ?_, LinearMap.ext fun x => (koszulMap_anticomm _ a _ b x).symm⟩
  refine piece_induction (P := fun y => (wedgeContract a b).restrictScalars k y ∈
      W.piece k N (ε + 1) (i + (j - ((N : ℤ) + 1))))
    (by simp) (fun y z hy hz => by rw [map_add]; exact add_mem hy hz) (fun S p hS hp => ?_) hx
  rw [LinearMap.restrictScalars_apply, wedgeContract, Finsupp.linearCombination_single,
    Finset.smul_sum]
  refine sum_mem fun r _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul]
  refine single_mem_piece (by rw [card_symmDiff_singleton, hS]) ?_
  have hsign : IsWeightedHomogeneous varDegree
      ((-1 : MvPolynomial W.Var k) ^ (S.filter (· < r)).card) 0 := by
    simpa using (isWeightedHomogeneous_one k varDegree).neg.pow (S.filter (· < r)).card
  have hgen : ∀ T : Finset (Fin W.numRows), r ∉ T →
      W.genDegree N (insert r T) = W.genDegree N T + W.rowDegree N r := fun T hT => by
    rw [genDegree, genDegree, Finset.sum_insert hT]
    ring
  by_cases hr : r ∈ S
  · rw [if_pos hr]
    convert hp.mul (hsign.mul (hb r)) using 1
    have h := hgen (S.erase r) (Finset.notMem_erase r S)
    rw [Finset.insert_erase hr] at h
    rw [show symmDiff S {r} = S.erase r by ext x; simp [Finset.mem_symmDiff]; grind, h]
    ring
  · rw [if_neg hr]
    convert hp.mul (hsign.mul (ha r)) using 1
    rw [show symmDiff S {r} = insert r S by ext x; simp [Finset.mem_symmDiff]; grind, hgen S hr]
    ring

/-- Multiplication by the second entry of a row is null-homotopic, in the degree of that entry. -/
theorem isNullHomotopic_rowRight (r : Fin W.numRows) :
    IsNullHomotopic N (mulMap W (W.rowRight k r)) (2 * ((((W.row r).2 : ℕ) : ℤ) + 1)) := by
  have h := isNullHomotopic_of_koszul W N (Pi.single r (1 : MvPolynomial W.Var k)) 0
    (2 * ((((W.row r).2 : ℕ) : ℤ) + 1)) (fun s => ?_)
    (fun s => isWeightedHomogeneous_zero k varDegree _)
  · have e : ∑ s, (W.rowLeft k N s * (0 : Fin W.numRows → MvPolynomial W.Var k) s +
        (Pi.single r 1 : Fin W.numRows → MvPolynomial W.Var k) s * W.rowRight k s) =
        W.rowRight k r := by
      simp [Pi.single_apply]
    rwa [e] at h
  · by_cases hs : s = r
    · subst hs
      rw [Pi.single_eq_same, rowDegree]
      convert isWeightedHomogeneous_one k varDegree using 1
      ring
    · rw [Pi.single_eq_of_ne hs]
      exact isWeightedHomogeneous_zero k varDegree _

/-- Multiplication by the first entry of a row is null-homotopic, in the degree of that entry. -/
theorem isNullHomotopic_rowLeft (r : Fin W.numRows) :
    IsNullHomotopic N (mulMap W (W.rowLeft k N r))
      (2 * ((N : ℤ) + 1) - 2 * ((((W.row r).2 : ℕ) : ℤ) + 1)) := by
  have h := isNullHomotopic_of_koszul W N 0 (Pi.single r (1 : MvPolynomial W.Var k))
    (2 * ((N : ℤ) + 1) - 2 * ((((W.row r).2 : ℕ) : ℤ) + 1))
    (fun s => isWeightedHomogeneous_zero k varDegree _) (fun s => ?_)
  · have e : ∑ s, (W.rowLeft k N s * (Pi.single r 1 : Fin W.numRows → MvPolynomial W.Var k) s +
        (0 : Fin W.numRows → MvPolynomial W.Var k) s * W.rowRight k s) = W.rowLeft k N r := by
      simp [Pi.single_apply]
    rwa [e] at h
  · by_cases hs : s = r
    · subst hs
      rw [Pi.single_eq_same, rowDegree]
      convert isWeightedHomogeneous_one k varDegree using 1
      ring
    · rw [Pi.single_eq_of_ne hs]
      exact isWeightedHomogeneous_zero k varDegree _

end Rows

end FurtherTheory
