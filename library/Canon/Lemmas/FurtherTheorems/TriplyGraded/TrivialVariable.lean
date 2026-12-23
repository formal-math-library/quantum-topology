import Canon.Lemmas.FurtherTheorems.TriplyGraded.CubeDegrees
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The trivial variable of the triply graded homology

The polynomial ring in `a` and the marks is the polynomial ring in one mark over the ring generated
by `a` and the differences. So the homology over the whole ring is the reduced homology tensored
with the polynomial ring in one variable.
-/

namespace FurtherTheorems.TriplyGraded

open MvPolynomial
open KhovanovRozansky.Rasmussen (contract leftPos rightPos wedge koszulSign
  wedge_apply contract_coeff)

noncomputable section

variable {L m : ℕ} (r₀ : Mark L m)

/-- The expansion of a polynomial in powers of the variable of the mark `r₀`, with coefficients in
`a` and the differences. -/
def expand : MarkRing L m →ₐ[ℚ] Polynomial (differenceRing L m) :=
  aeval fun v => v.elim (Polynomial.C ⟨X none, a_mem_differenceRing⟩) fun r =>
    Polynomial.C ⟨markVar r - markVar r₀, sub_mem_differenceRing r r₀⟩ + Polynomial.X

/-- A polynomial is the value of its expansion at the variable of `r₀`. -/
theorem aeval_expand (f : MarkRing L m) :
    Polynomial.aeval (markVar r₀) (expand r₀ f) = f := by
  have h : ((Polynomial.aeval (R := differenceRing L m) (markVar r₀)).restrictScalars ℚ).comp
      (expand r₀) = AlgHom.id ℚ (MarkRing L m) := by
    refine algHom_ext fun v => ?_
    cases v with
    | none => simp [expand]
    | some r => simp [expand]
  exact AlgHom.congr_fun h f

/-- The expansion of a polynomial in `a` and the differences is constant. -/
theorem expand_coe (f : differenceRing L m) : expand r₀ f = Polynomial.C f := by
  obtain ⟨f, hf⟩ := f
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | ⟨⟨r, s⟩, rfl⟩
    · simp [expand]
    · simp only [expand, map_sub, aeval_X, Option.elim_some]
      have h (u v : differenceRing L m) (q : Polynomial (differenceRing L m)) :
          Polynomial.C u + q - (Polynomial.C v + q) = Polynomial.C (u - v) := by
        rw [map_sub]
        ring
      exact (h _ _ _).trans (congrArg _ (Subtype.ext (sub_sub_sub_cancel_right _ _ _)))
  | algebraMap c => exact (expand r₀).commutes c
  | add f g hf hg h1 h2 => 
    simp only at h1 h2 ⊢
    rw [map_add, h1, h2, ← map_add]
    rfl
  | mul f g hf hg h1 h2 =>
    simp only at h1 h2 ⊢
    rw [map_mul, h1, h2, ← map_mul]
    rfl

/-- A polynomial in one variable is homogeneous of a bidegree if its coefficient of index `n` has
this bidegree minus `n` times `(0, 2)`. -/
def IsExpansionOfDegree (q : Polynomial (differenceRing L m)) (d : ℤ × ℤ) : Prop :=
  ∀ n : ℕ, IsWeightedHomogeneous bidegree (q.coeff n : MarkRing L m) (d - n • (0, 2))

namespace IsExpansionOfDegree

variable {q q' : Polynomial (differenceRing L m)} {d d' : ℤ × ℤ}

/-- A constant expansion has the degree of its coefficient. -/
theorem C {f : differenceRing L m} (hf : IsWeightedHomogeneous bidegree (f : MarkRing L m) d) :
    IsExpansionOfDegree (Polynomial.C f) d := by
  intro n
  rw [Polynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using hf
  · exact isWeightedHomogeneous_zero ℚ _ _

/-- The variable has degree `(0, 2)`. -/
theorem X : IsExpansionOfDegree (Polynomial.X : Polynomial (differenceRing L m)) (0, 2) := by
  intro n
  rw [Polynomial.coeff_X]
  split_ifs with h
  · subst h
    simpa using isWeightedHomogeneous_one ℚ bidegree
  · exact isWeightedHomogeneous_zero ℚ _ _

/-- Expansions of the same degree can be added. -/
theorem add (h : IsExpansionOfDegree q d) (h' : IsExpansionOfDegree q' d) :
    IsExpansionOfDegree (q + q') d := fun n => by
  rw [Polynomial.coeff_add]
  exact (h n).add (h' n)

/-- The degrees of expansions add up in products. -/
theorem mul (h : IsExpansionOfDegree q d) (h' : IsExpansionOfDegree q' d') :
    IsExpansionOfDegree (q * q') (d + d') := fun n => by
  rw [Polynomial.coeff_mul, AddSubmonoidClass.coe_finsetSum]
  refine IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  have h1 : d + d' - n • ((0, 2) : ℤ × ℤ) = d - x.1 • (0, 2) + (d' - x.2 • (0, 2)) := by
    rw [← Finset.mem_antidiagonal.1 hx, add_smul]
    abel
  rw [h1]
  exact (h x.1).mul (h' x.2)

/-- The degree of a power of an expansion. -/
theorem pow (h : IsExpansionOfDegree q d) (n : ℕ) : IsExpansionOfDegree (q ^ n) (n • d) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    exact C (isWeightedHomogeneous_one ℚ bidegree)
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact ih.mul h

/-- The degree of a finite product of expansions. -/
theorem prod {ι : Type*} (s : Finset ι) (q : ι → Polynomial (differenceRing L m)) (d : ι → ℤ × ℤ)
    (h : ∀ i ∈ s, IsExpansionOfDegree (q i) (d i)) :
    IsExpansionOfDegree (∏ i ∈ s, q i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact C (isWeightedHomogeneous_one ℚ bidegree)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end IsExpansionOfDegree

/-- The expansion of a homogeneous polynomial is homogeneous of the same degree. -/
theorem isExpansionOfDegree_expand {f : MarkRing L m} {d : ℤ × ℤ}
    (hf : IsWeightedHomogeneous bidegree f d) : IsExpansionOfDegree (expand r₀ f) d := by
  have hX (v : Option (Mark L m)) :
      IsExpansionOfDegree (expand r₀ (MvPolynomial.X v)) (bidegree v) := by
    rw [expand, aeval_X]
    cases v with
    | none => exact .C isWeightedHomogeneous_a
    | some r => exact .add (.C (isWeightedHomogeneous_sub r r₀)) .X
  rw [f.as_sum, map_sum]
  intro n
  rw [Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine IsWeightedHomogeneous.sum _ _ _ fun e he => ?_
  have h : IsExpansionOfDegree (expand r₀ (monomial e (coeff e f))) d := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    have h1 : IsExpansionOfDegree (expand r₀ (MvPolynomial.C (coeff e f))) 0 := by
      rw [show expand r₀ (MvPolynomial.C (coeff e f)) =
        Polynomial.C (algebraMap ℚ (differenceRing L m) (coeff e f)) from (expand r₀).commutes _]
      exact .C (isWeightedHomogeneous_C bidegree _)
    have h2 := h1.mul (IsExpansionOfDegree.prod e.support _ _ fun v _ => (hX v).pow (e v))
    rw [zero_add, show ∑ v ∈ e.support, e v • bidegree v = d from
      (Finsupp.weight_apply _ _).symm.trans (hf (mem_support_iff.1 he))] at h2
    simpa only [map_pow] using h2
  exact h n

/-! ### The cube of resolutions -/

/-- The coefficient of index `n` of a polynomial in the variable of the mark `r₀`. -/
def expandCoeff (n : ℕ) : MarkRing L m →ₗ[ℚ] MarkRing L m where
  toFun f := (expand r₀ f).coeff n
  map_add' f g := by
    rw [map_add, Polynomial.coeff_add]
    rfl
  map_smul' c f := by
    rw [map_smul, Polynomial.coeff_smul]
    rfl

/-- The coefficients of the expansion are linear over the ring of `a` and the differences. -/
theorem expandCoeff_mul (n : ℕ) {c : MarkRing L m} (hc : c ∈ differenceRing L m)
    (f : MarkRing L m) : expandCoeff r₀ n (c * f) = c * expandCoeff r₀ n f := by
  change ((expand r₀ (c * f)).coeff n : MarkRing L m) = c * ((expand r₀ f).coeff n : MarkRing L m)
  rw [map_mul, show expand r₀ c = Polynomial.C ⟨c, hc⟩ from expand_coe r₀ ⟨c, hc⟩,
    Polynomial.coeff_C_mul]
  rfl

variable (p : Fin L → Fin (m - 1)) (b : Fin L → Bool)

/-- A linear map of the coefficients that is linear over the ring of `a` and the differences
commutes with the differential of the factorizations. -/
theorem dFactorization_comp_map {g : MarkRing L m →ₗ[ℚ] MarkRing L m}
    (hg : ∀ c ∈ differenceRing L m, ∀ f, g (c * f) = c * g f) (u : Cube L m (MarkRing L m)) :
    dFactorization p (fun ε I => g (u ε I)) = fun ε I => g (dFactorization p u ε I) := by
  have hs (r : Mark L m) (I : Finset (Mark L m)) :
      (koszulSign r I : MarkRing L m) ∈ differenceRing L m :=
    pow_mem (neg_mem (one_mem _)) _
  refine _root_.funext fun ε => _root_.funext fun I => ?_
  rw [dFactorization_apply, dFactorization_apply, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => (hg _ (mul_mem (hs r I) ?_) _).symm
    rcases koszulPair_fst_spec p ε r with h | ⟨h, -⟩
    · rw [h]
      exact zero_mem _
    · rw [h]
      exact a_mem_differenceRing
  · exact Finset.sum_congr rfl fun r _ =>
      (hg _ (mul_mem (hs r I) (koszulPair_snd_spec p ε r).1) _).symm

/-- A linear map of the coefficients that is linear over the ring of `a` and the differences
commutes with the differential between the resolutions. -/
theorem dCube_comp_map {g : MarkRing L m →ₗ[ℚ] MarkRing L m}
    (hg : ∀ c ∈ differenceRing L m, ∀ f, g (c * f) = c * g f) (u : Cube L m (MarkRing L m)) :
    dCube p b (fun ε I => g (u ε I)) = fun ε I => g (dCube p b u ε I) := by
  refine _root_.funext fun ε => _root_.funext fun I => ?_
  change cubeDiff p b markVar _ ε I = g (cubeDiff p b markVar u ε I)
  rw [cubeDiff_apply, cubeDiff_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs (n : ℕ) : ((-1) ^ n : MarkRing L m) ∈ differenceRing L m :=
    pow_mem (neg_mem (one_mem _)) _
  split_ifs
  · exact (hg _ (mul_mem (hs _) (one_mem _)) _).symm
  · exact (hg _ (mul_mem (hs _) (sub_mem_differenceRing _ _)) _).symm
  · exact (map_zero g).symm

/-- The class of a cycle in the homology. -/
def homologyClass (S : Subalgebra ℚ (MarkRing L m)) (i j k : ℤ) :
    cycles p b S i j k →ₗ[ℚ] homology p b S i j k :=
  Submodule.mkQ _

/-- Every element of the homology is the class of a cycle. -/
theorem homologyClass_surjective (S : Subalgebra ℚ (MarkRing L m)) (i j k : ℤ) :
    Function.Surjective (homologyClass p b S i j k) :=
  Submodule.mkQ_surjective _

/-- A linear map of the coefficients that is linear over the ring of `a` and the differences, maps
`S₁` to `S₂` and raises the second degree by `c`. -/
structure IsCoefficientMap (S₁ S₂ : Subalgebra ℚ (MarkRing L m)) (c : ℤ)
    (g : MarkRing L m →ₗ[ℚ] MarkRing L m) : Prop where
  map_mul : ∀ c ∈ differenceRing L m, ∀ f, g (c * f) = c * g f
  map_mem : ∀ f d, f ∈ degreePart S₁ d → g f ∈ degreePart S₂ (d + (0, c))

namespace IsCoefficientMap

variable {p b} {S₁ S₂ : Subalgebra ℚ (MarkRing L m)} {c : ℤ}
  {g : MarkRing L m →ₗ[ℚ] MarkRing L m} (hg : IsCoefficientMap S₁ S₂ c g) {i j j' k : ℤ}
  (hj : j' = j + c)

variable (g) in
/-- The map of the cube of resolutions that a linear map of the coefficients induces. -/
def cubeMap : Cube L m (MarkRing L m) →ₗ[ℚ] Cube L m (MarkRing L m) where
  toFun u ε I := g (u ε I)
  map_add' _ _ := _root_.funext fun _ => _root_.funext fun _ => map_add g _ _
  map_smul' _ _ := _root_.funext fun _ => _root_.funext fun _ => map_smul g _ _

include hg

/-- The induced map commutes with the differential of the factorizations. -/
theorem dFactorization_cubeMap (u : Cube L m (MarkRing L m)) :
    dFactorization p (cubeMap g u) = cubeMap g (dFactorization p u) :=
  dFactorization_comp_map p hg.map_mul u

/-- The induced map commutes with the differential between the resolutions. -/
theorem dCube_cubeMap (u : Cube L m (MarkRing L m)) :
    dCube p b (cubeMap g u) = cubeMap g (dCube p b u) :=
  dCube_comp_map p b hg.map_mul u

include hj

/-- The induced map moves the second degree. -/
theorem cubeMap_mem_piece {u : Cube L m (MarkRing L m)} (hu : u ∈ piece p b S₁ i j k) :
    cubeMap g u ∈ piece p b S₂ i j' k := by
  rw [mem_piece_iff] at hu ⊢
  refine fun ε I => ⟨fun hk => ?_, fun hk => ?_⟩
  · have h := hg.map_mem _ _ ((hu ε I).1 hk)
    rw [Prod.mk_add_mk, add_zero] at h
    rw [show j' - I.card - degreeShift p b ε I = j - I.card - degreeShift p b ε I + c by
      rw [hj]; ring]
    exact h
  · exact (congrArg g ((hu ε I).2 hk)).trans (map_zero g)

/-- The induced map preserves cycles. -/
theorem cubeMap_mem_cycles {u : Cube L m (MarkRing L m)} (hu : u ∈ cycles p b S₁ i j k) :
    cubeMap g u ∈ cycles p b S₂ i j' k := by
  obtain ⟨⟨h1, h2⟩, v, h3, h4⟩ := hu
  have h2' : dFactorization p u = 0 := h2
  refine ⟨⟨hg.cubeMap_mem_piece hj h1, ?_⟩, cubeMap g v, ?_, ?_⟩
  · change dFactorization p (cubeMap g u) = 0
    rw [hg.dFactorization_cubeMap, h2', map_zero]
  · exact hg.cubeMap_mem_piece (by rw [hj]; ring) h3
  · rw [hg.dFactorization_cubeMap, h4, hg.dCube_cubeMap]

/-- The induced map preserves boundaries. -/
theorem cubeMap_mem_boundaries {u : Cube L m (MarkRing L m)} (hu : u ∈ boundaries p b S₁ i j k) :
    cubeMap g u ∈ boundaries p b S₂ i j' k := by
  obtain ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, ⟨hw, hw0⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
  have hw0' : dFactorization p w = 0 := hw0
  rw [map_add, ← hg.dFactorization_cubeMap, ← hg.dCube_cubeMap]
  refine add_mem (Submodule.mem_sup_left ⟨_, hg.cubeMap_mem_piece (by rw [hj]; ring) hv, rfl⟩)
    (Submodule.mem_sup_right ⟨_, ⟨hg.cubeMap_mem_piece hj hw, ?_⟩, rfl⟩)
  change dFactorization p (cubeMap g w) = 0
  rw [hg.dFactorization_cubeMap, hw0', map_zero]

/-- The map of the homology that a linear map of the coefficients induces. -/
def homologyMap : homology p b S₁ i j k →ₗ[ℚ] homology p b S₂ i j' k :=
  Submodule.mapQ _ _ ((cubeMap g).restrict fun _ => hg.cubeMap_mem_cycles hj)
    fun _ => hg.cubeMap_mem_boundaries hj

/-- The induced map on the class of a cycle. -/
theorem homologyMap_homologyClass (u : cycles p b S₁ i j k) :
    hg.homologyMap hj (homologyClass p b S₁ i j k u) =
      homologyClass p b S₂ i j' k ⟨cubeMap g u, hg.cubeMap_mem_cycles hj u.2⟩ :=
  rfl

end IsCoefficientMap

/-- The coefficient of index `n` of the expansion lowers the second degree by `2 n`. -/
theorem isCoefficientMap_expandCoeff (n : ℕ) :
    IsCoefficientMap ⊤ (differenceRing L m) (-(2 * n)) (expandCoeff r₀ n) where
  map_mul _ hc f := expandCoeff_mul r₀ n hc f
  map_mem f d hf := by
    refine mem_degreePart.2 ⟨((expand r₀ f).coeff n).2, ?_⟩
    have h := isExpansionOfDegree_expand r₀ (mem_degreePart.1 hf).2 n
    rwa [show d - n • ((0, 2) : ℤ × ℤ) = d + (0, -(2 * (n : ℤ))) from
      Prod.ext (by simp) (by simp; ring)] at h

/-- The multiplication by the power `n` of the variable of `r₀` raises the second degree by `2 n`.
-/
theorem isCoefficientMap_pow (n : ℕ) :
    IsCoefficientMap (differenceRing L m) ⊤ (2 * n)
      (LinearMap.mulLeft ℚ (markVar r₀ ^ n)) where
  map_mul c _ f := mul_left_comm _ _ _
  map_mem f d hf := by
    refine mem_degreePart.2 ⟨Algebra.mem_top, ?_⟩
    have h := ((isWeightedHomogeneous_X ℚ bidegree (some r₀)).pow n).mul (mem_degreePart.1 hf).2
    rwa [show n • bidegree (some r₀) + d = d + (0, 2 * (n : ℤ)) from
      Prod.ext (by simp [bidegree]) (by simp [bidegree]; ring)] at h

/-- The expansion of a power of the variable of `r₀` times a polynomial in `a` and the differences.
-/
theorem expandCoeff_pow_mul (n l : ℕ) {f : MarkRing L m} (hf : f ∈ differenceRing L m) :
    expandCoeff r₀ n (markVar r₀ ^ l * f) = if n = l then f else 0 := by
  change ((expand r₀ (markVar r₀ ^ l * f)).coeff n : MarkRing L m) = _
  have h : expand r₀ (markVar r₀) = Polynomial.X := by
    rw [expand, aeval_X]
    have h0 : (⟨markVar r₀ - markVar r₀, sub_mem_differenceRing r₀ r₀⟩ : differenceRing L m) = 0 :=
      Subtype.ext (sub_self _)
    exact (congrArg (fun c => Polynomial.C c + Polynomial.X) h0).trans (by rw [map_zero, zero_add])
  rw [map_mul, map_pow, h, show expand r₀ f = Polynomial.C ⟨f, hf⟩ from expand_coe r₀ ⟨f, hf⟩,
    Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
  split_ifs <;> simp

/-! ### The homology -/

variable (i j k : ℤ)

open DirectSum in
/-- The map of the homology over the ring of `a` and the differences to the homology over the whole
ring that multiplies the summand of index `n` by the power `n` of the variable of `r₀`. -/
def sumPowMap : (⨁ n : ℕ, homology p b (differenceRing L m) i (j - 2 * n) k) →ₗ[ℚ]
    homology p b ⊤ i j k :=
  DirectSum.toModule ℚ ℕ _ fun n =>
    (isCoefficientMap_pow r₀ n).homologyMap (sub_add_cancel j (2 * n)).symm

/-- The coefficients of the expansion give back the summands. -/
theorem homologyMap_expandCoeff_sumPowMap (n : ℕ)
    (y : DirectSum ℕ fun n : ℕ => homology p b (differenceRing L m) i (j - 2 * n) k) :
    (isCoefficientMap_expandCoeff r₀ n).homologyMap (sub_eq_add_neg j (2 * n))
      (sumPowMap r₀ p b i j k y) = y n := by
  change ((isCoefficientMap_expandCoeff r₀ n).homologyMap (sub_eq_add_neg j (2 * n)) ∘ₗ
    sumPowMap r₀ p b i j k) y = DirectSum.component ℚ ℕ _ n y
  refine LinearMap.congr_fun (DirectSum.linearMap_ext ℚ fun l => LinearMap.ext fun y => ?_) y
  obtain ⟨u, rfl⟩ := homologyClass_surjective p b _ _ _ _ y
  have h0 (ε I) : (u : Cube L m (MarkRing L m)) ε I ∈ differenceRing L m := by
    have h := (mem_piece_iff p b).1 u.2.1.1 ε I
    by_cases hk : resolutionDegree b ε = k
    · exact (h.1 hk).1
    · rw [h.2 hk]
      exact zero_mem _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, sumPowMap,
    DirectSum.toModule_lof, IsCoefficientMap.homologyMap_homologyClass,
    IsCoefficientMap.homologyMap_homologyClass]
  have h1 : IsCoefficientMap.cubeMap (expandCoeff r₀ n)
      (IsCoefficientMap.cubeMap (LinearMap.mulLeft ℚ (markVar r₀ ^ l)) u.1) =
      if n = l then u.1 else 0 := by
    refine _root_.funext fun ε => _root_.funext fun I => ?_
    refine (expandCoeff_pow_mul r₀ n l (h0 ε I)).trans ?_
    split_ifs <;> rfl
  by_cases h : n = l
  · subst h
    rw [DirectSum.component.lof_self]
    rw [if_pos rfl] at h1
    exact congrArg _ (Subtype.ext h1)
  · rw [if_neg h] at h1
    have h2 : DirectSum.component ℚ ℕ
        (fun n : ℕ => homology p b (differenceRing L m) i (j - 2 * n) k) n
        (DirectSum.lof ℚ ℕ _ l (homologyClass p b _ _ _ _ u)) = 0 := by
      rw [DirectSum.component.of, dif_neg (Ne.symm h)]
    rw [h2]
    exact (congrArg _ (Subtype.ext h1)).trans (map_zero _)

/-- An element of the cube is the sum of the powers of the variable of `r₀` times the coefficients
of its expansion. -/
theorem sum_cubeMap_expandCoeff {N : ℕ} {u : Cube L m (MarkRing L m)}
    (hN : ∀ ε I, (expand r₀ (u ε I)).natDegree < N) :
    ∑ n ∈ Finset.range N, IsCoefficientMap.cubeMap (LinearMap.mulLeft ℚ (markVar r₀ ^ n))
      (IsCoefficientMap.cubeMap (expandCoeff r₀ n) u) = u := by
  refine _root_.funext fun ε => _root_.funext fun I => ?_
  have h := aeval_expand r₀ (u ε I)
  rw [Polynomial.aeval_eq_sum_range' (hN ε I)] at h
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) h
  exact mul_comm (markVar r₀ ^ n) ((expand r₀ (u ε I)).coeff n : MarkRing L m)

/-- Every class over the whole ring comes from the sum. -/
theorem sumPowMap_surjective : Function.Surjective (sumPowMap r₀ p b i j k) := by
  intro y
  obtain ⟨u, rfl⟩ := homologyClass_surjective p b _ _ _ _ y
  obtain ⟨N, hN⟩ := (Set.finite_range fun x : (Fin L → Bool) × Finset (Mark L m) =>
    (expand r₀ (u.1 x.1 x.2)).natDegree).bddAbove
  have hc (n : ℕ) := (isCoefficientMap_expandCoeff r₀ n).cubeMap_mem_cycles
    (sub_eq_add_neg j (2 * n)) u.2
  refine ⟨∑ n ∈ Finset.range (N + 1),
    DirectSum.lof ℚ ℕ _ n (homologyClass p b _ _ _ _ ⟨_, hc n⟩), ?_⟩
  rw [map_sum]
  simp only [sumPowMap, DirectSum.toModule_lof, IsCoefficientMap.homologyMap_homologyClass]
  rw [← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  rw [AddSubmonoidClass.coe_finsetSum]
  exact sum_cubeMap_expandCoeff r₀ fun ε I => Nat.lt_succ_of_le (hN ⟨(ε, I), rfl⟩)

/-- The homology over the whole ring is the reduced homology tensored with the polynomial ring in
one variable of bidegree `(0, 2)`. -/
def sumPowEquiv : (DirectSum ℕ fun n : ℕ => homology p b (differenceRing L m) i (j - 2 * n) k) ≃ₗ[ℚ]
    homology p b ⊤ i j k :=
  LinearEquiv.ofBijective (sumPowMap r₀ p b i j k)
    ⟨fun y z h => DFinsupp.ext fun n => by
      rw [← homologyMap_expandCoeff_sumPowMap r₀ p b i j k n y, h,
        homologyMap_expandCoeff_sumPowMap],
    sumPowMap_surjective r₀ p b i j k⟩

end

end FurtherTheorems.TriplyGraded
