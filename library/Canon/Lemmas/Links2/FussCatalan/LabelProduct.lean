/-
The planar algebra in which a tangle is the product of its labels.
-/
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom
import Canon.Lemmas.PlanarAlgebra.Relabel
import Canon.Lemmas.TemperleyLieb.FussCatalan.ColourTrace
import Canon.TemperleyLieb.FussCatalan.PlanarMorphism

/-!
# The planar algebra of the products of labels

For a commutative algebra `A` the products of the labels of tangles make `A` the space of all
numbers of points of a planar algebra, in which strings do not count. The Fuss–Catalan planar
algebra with loop values `1` maps to it by the sum of the coefficients.
-/

namespace Published2.FussCatalanLemmas

open PlanarAlgebraB TemperleyLiebB

universe u v

/-- The product of the labels is the operation of tangles in a planar algebra. -/
theorem exists_labelProduct (K : Type u) [CommRing K] (A : Type v) [CommRing A] [Algebra K A] :
    ∃ Φ : Presentation K (fun _ => A) (fun _ => A) fun _ => AlgHom.id K A,
      ∀ n (T : TangleB (fun _ => A) false n n),
        Φ.toFun n (MonoidAlgebra.of K _ T) = (T.labels.map fun x => x.2).prod := by
  have hshift : ∀ (p : ℕ) (w : List (Slice fun _ => A)),
      boxLabels (w.map (Slice.shift p)) = boxLabels w := fun p w => by
    simp [boxLabels, List.filterMap_map, Function.comp_def, Slice.shift]
  let val : ∀ n, TangleB (fun _ : ℕ => A) false n n →* A := fun n =>
    { toFun := fun T => (T.labels.map fun x => x.2).prod
      map_one' := by simp [TangleB.labels_one]
      map_mul' := fun T T' => by simp [TangleB.labels_mul] }
  refine Presentation.exists_of_monoidHom val (fun n x => ?_) (fun _ => Function.injective_id)
    (fun n T => ?_) fun i j B => ?_
  · exact ⟨MonoidAlgebra.of K _ (TangleB.box x), (MonoidAlgebra.lift_of _ _).trans
      (Multiset.prod_singleton x)⟩
  · obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    rfl
  · obtain ⟨u, v, p, c, -, -, -, -, h⟩ := B.exists_act_eq_context
    refine ⟨LinearMap.mulLeft K (((boxLabels u + boxLabels v).map fun x => x.2).prod),
      fun T => ?_⟩
    obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
    obtain ⟨h', hB⟩ := h t ht
    show ((B.act (TangleB.ofWord t ht)).labels.map fun x => x.2).prod = _
    rw [hB, TangleB.labels_ofWord, boxLabels_append, boxLabels_append, hshift]
    simp only [Multiset.map_add, Multiset.prod_add, LinearMap.mulLeft_apply]
    exact mul_right_comm _ _ _

/-- The sum of the coefficients of a combination. -/
noncomputable def coeffSum {D : Type*} (K : Type*) [CommRing K] : (D →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K fun _ => 1

variable {k : ℕ} [NeZero k] {K : Type u} [CommRing K]

/-- With loop values `1` the trace is the sum of the coefficients. -/
theorem markovTrace_eq_coeffSum {a : Fin k → K} (ha : ∀ i, a i = 1) (n : ℕ)
    (x : FussCatalan K a n) : FussCatalan.markovTrace a n x = coeffSum K x := by
  refine LinearMap.congr_fun ((FussCatalan.basis K a n).ext fun D => ?_ :
    FussCatalan.markovTrace a n = (coeffSum K : (_ →₀ K) →ₗ[K] K)) x
  rw [FussCatalan.markovTrace_basis_apply]
  simp only [ha, one_pow, Finset.prod_const_one]
  exact ((Finsupp.linearCombination_single K (1 : K) D).trans (one_smul K 1)).symm

omit [NeZero k] in
/-- With loop values `1` the sum of the coefficients is multiplicative. -/
theorem coeffSum_colouredCompose {col : ℕ → Fin k} {a : Fin k → K} (ha : ∀ i, a i = 1) {l m p : ℕ}
    (x : ColouredDiagram col l m →₀ K) (y : ColouredDiagram col m p →₀ K) :
    coeffSum K (colouredCompose col a x y) = coeffSum K x * coeffSum K y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, map_add, map_add, h₁, h₂, add_mul]
  | single D r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, mul_add]
    | single E s =>
      simp [coeffSum, colouredCompose_single_single, Finsupp.linearCombination_single, ha]

/-- With loop values `1` the trace is multiplicative. -/
theorem markovTrace_mul {a : Fin k → K} (ha : ∀ i, a i = 1) (n : ℕ) (x y : FussCatalan K a n) :
    FussCatalan.markovTrace a n (x * y) =
      FussCatalan.markovTrace a n x * FussCatalan.markovTrace a n y := by
  rw [markovTrace_eq_coeffSum ha, markovTrace_eq_coeffSum ha, markovTrace_eq_coeffSum ha]
  exact (coeffSum_colouredCompose ha _ _).trans (mul_comm _ _)

/-- With loop values `1` the trace respects adjoints. -/
theorem markovTrace_adjoint [StarRing K] {a : Fin k → K} (ha : ∀ i, a i = 1) (n : ℕ)
    (x : FussCatalan K a n) : FussCatalan.markovTrace a n (FussCatalan.adjoint a n x) =
      starRingEnd K (FussCatalan.markovTrace a n x) := by
  rw [← (FussCatalan.basis K a n).sum_repr x]
  simp only [map_sum, LinearMap.map_smulₛₗ, map_smul, FussCatalan.adjoint_basis,
    FussCatalan.markovTrace_basis_apply, ha, one_pow, Finset.prod_const_one, smul_eq_mul, mul_one]

/-- With loop values `1` the sum of the coefficients of the value of a word is the product of those
of its labels. -/
theorem coeffSum_wordValue {a : Fin k → K} (ha : ∀ i, a i = 1) :
    ∀ (w : List (Slice fun j => FussCatalan K a j)) (c b : ℕ) (h : Valid false c w b),
      coeffSum K (FussCatalan.wordValue a w c b h) =
        ((boxLabels w).map fun x => FussCatalan.markovTrace a x.1 x.2).prod
  | [], _, _, _ => by
    show coeffSum K (Finsupp.single _ 1) = 1
    simp [coeffSum]
  | g :: w, c, b, h => by
    show coeffSum K (colouredCompose _ a (FussCatalan.wordValue a w _ b h.2)
      (FussCatalan.sliceValue a g c h.1)) = _
    rw [coeffSum_colouredCompose ha, coeffSum_wordValue ha w, boxLabels_cons, Multiset.map_add,
      Multiset.prod_add, mul_comm]
    congr 1
    rcases g with ⟨i, (_ | _) | ⟨j, x⟩⟩
    · show coeffSum K (Finsupp.single _ 1) = 1
      simp [coeffSum]
    · show coeffSum K (Finsupp.single _ 1) = 1
      simp [coeffSum]
    · show coeffSum K (Finsupp.mapDomain _ _) = _
      rw [show boxLabels [((i, Sum.inr ⟨j, x⟩) : Slice fun j => FussCatalan K a j)] = {⟨j, x⟩} from
        rfl, Multiset.map_singleton, Multiset.prod_singleton, markovTrace_eq_coeffSum ha]
      exact Finsupp.linearCombination_mapDomain K _ _

/-- **The Fuss–Catalan planar algebra with loop values `1`** maps to the products of labels by the
sum of the coefficients. -/
theorem isPlanarMorphism_coeffSum {a : Fin k → K} (ha : ∀ i, a i = 1) {A : Type v} [CommRing A]
    [Algebra K A] {Φ : Presentation K (fun _ => A) (fun _ => A) fun _ => AlgHom.id K A}
    (hΦ : ∀ n (T : TangleB (fun _ => A) false n n),
      Φ.toFun n (MonoidAlgebra.of K _ T) = (T.labels.map fun x => x.2).prod) :
    FussCatalan.IsPlanarMorphism a Φ fun n =>
      (FussCatalan.markovTrace a n).smulRight (1 : A) := by
  refine ⟨?_, fun n w h => ?_⟩
  · show FussCatalan.markovTrace a 0 1 • (1 : A) = 1
    rw [FussCatalan.markovTrace_one, pow_zero, one_smul]
  · rw [hΦ, TangleB.labels_relabel, TangleB.labels_ofWord, Multiset.map_map]
    show FussCatalan.markovTrace a n (FussCatalan.tangleValue a w h) • (1 : A) = _
    rw [markovTrace_eq_coeffSum ha,
      show coeffSum K (FussCatalan.tangleValue a w h) = _ from coeffSum_wordValue ha w n n h,
      ← Algebra.algebraMap_eq_smul_one, map_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, Algebra.algebraMap_eq_smul_one]
    rfl

end Published2.FussCatalanLemmas
