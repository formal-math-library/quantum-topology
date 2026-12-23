/-
Sums of discs and triangles with a label in the integers.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LabelledMatrices

/-!
# Discs and triangles with a label

We record the difference of the multiplicities of a disc or triangle at two points as an exponent of
a Laurent polynomial over the field with two elements, for those that miss a basepoint.  The
coefficients of such a sum are numbers of discs or triangles, and the sum of the coefficients is the
number of all of them.

## Main definitions

* `FurtherProofs.OpenBook.labelValue`: the values at the three points.

## Main results

* `FurtherProofs.OpenBook.coeff_finsum_labelValue`: the coefficients.
* `FurtherProofs.OpenBook.sum_coeff_finsum_labelValue`: the sum of the coefficients.
* `FurtherProofs.OpenBook.discSum_labelValue_eq_single`,
  `FurtherProofs.OpenBook.triangleSum_labelValue_eq_single`: sums with one label.
* `FurtherProofs.OpenBook.exists_class_of_coeff_ne_zero`: the class of a coefficient.
-/

open Function Set FloerAnalysis FloerAnalysis.Weighted FloerAnalysis.Degeneration HeegaardFloer
open HeegaardFloer.CurveFamily
open scoped Manifold

noncomputable section

namespace FurtherProofs.OpenBook

/-- The values at a basepoint and at two points that record a label: the multiplicity at the second
point less that at the third, for what misses the basepoint. -/
def labelValue : Fin 3 → AddMonoidAlgebra (ZMod 2) ℤ := labelledValue ![0, 1, 1] ![0, 1, -1]

/-- The weight of multiplicities. -/
theorem weight_labelValue {P : Fin 3 → ℤ → Prop} {n : Fin 3 → ℤ} (h : ∀ i m, P i m ↔ m = n i)
    (h0 : ∀ i, 0 ≤ n i) : weight labelValue (exponentOf P) =
      AddMonoidAlgebra.single (n 1 - n 2) (if n 0 = 0 then 1 else 0) := by
  have he := exponentOf_eq h
  rw [labelValue, weight_labelledValue]
  congr 1
  · simp [Fin.sum_univ_three, he, Int.toNat_of_nonneg (h0 _), sub_eq_add_neg]
  · simp only [weight, Fin.prod_univ_three, he, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one, zero_pow_eq,
      Int.toNat_eq_zero]
    exact if_congr ⟨fun h' => h'.antisymm (h0 0), fun h' => h'.le⟩ rfl rfl

section Sums

variable {T : Type*} {P : T → Fin 3 → ℤ → Prop} (hP : ∀ t i, ∃! n, P t i n)
  (h0 : ∀ t i n, P t i n → 0 ≤ n)
  (hf : (support fun t => weight labelValue (exponentOf (P t))).Finite)
include hP h0

/-- A member that misses the basepoint has weight. -/
theorem weight_labelValue_ne_zero {t : T} (ht : P t 0 0) :
    weight labelValue (exponentOf (P t)) ≠ 0 := by
  choose n hn hu using hP
  rw [weight_labelValue (fun i m => ⟨hu t i m, fun h => h ▸ hn t i⟩) fun i => h0 t i _ (hn t i),
    if_pos (hu t 0 0 ht).symm]
  exact fun h => one_ne_zero (AddMonoidAlgebra.single_eq_zero.1 h)

include hf

/-- Finitely many members miss the basepoint. -/
theorem finite_setOf_missing : {t | P t 0 0}.Finite :=
  hf.subset fun _ ht => weight_labelValue_ne_zero hP h0 ht

/-- **The coefficients of a sum of weights** are numbers of members. -/
theorem coeff_finsum_labelValue (r : ℤ) : (∑ᶠ t, weight labelValue (exponentOf (P t))).coeff r =
    (Nat.card {t // P t 0 0 ∧ ∃ m, P t 1 (m + r) ∧ P t 2 m} : ZMod 2) := by
  classical
  have hfin := finite_setOf_missing hP h0 hf
  choose n hn hu using hP
  have hc : ∀ t, (weight labelValue (exponentOf (P t))).coeff r =
      if P t 0 0 ∧ ∃ m, P t 1 (m + r) ∧ P t 2 m then 1 else 0 := fun t => by
    rw [weight_labelValue (fun i m => ⟨hu t i m, fun h => h ▸ hn t i⟩) fun i => h0 t i _ (hn t i),
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have h1 : n t 0 = 0 ↔ P t 0 0 := ⟨fun h => h ▸ hn t 0, fun h => (hu t 0 0 h).symm⟩
    have h2 : n t 1 - n t 2 = r ↔ ∃ m, P t 1 (m + r) ∧ P t 2 m :=
      ⟨fun h => ⟨n t 2, by rw [← h, add_sub_cancel]; exact hn t 1, hn t 2⟩,
        fun ⟨m, h, h'⟩ => by rw [← hu t 1 _ h, ← hu t 2 _ h', add_sub_cancel_left]⟩
    simp only [h1, h2]
    split_ifs <;> simp_all
  have hs : ∀ t, (P t 0 0 ∧ ∃ m, P t 1 (m + r) ∧ P t 2 m) → t ∈ hfin.toFinset := fun t ht =>
    hfin.mem_toFinset.2 ht.1
  rw [coeff_finsum hf, finsum_congr hc, finsum_eq_sum_of_support_subset (s := hfin.toFinset) _
    fun t ht => hs t (by by_contra h; exact ht (if_neg h)), Finset.sum_boole]
  congr 1
  exact (Nat.subtype_card _ fun t => by simp +contextual).symm

/-- **The coefficients add up** to the number of the members that miss the basepoint. -/
theorem sum_coeff_finsum_labelValue :
    (∑ᶠ t, weight labelValue (exponentOf (P t))).coeff.sum (fun _ r => r) =
      (Nat.card {t // P t 0 0} : ZMod 2) := by
  classical
  have hfin := finite_setOf_missing hP h0 hf
  choose n hn hu using hP
  have hc : ∀ t, (weight labelValue (exponentOf (P t))).coeff.sum (fun _ r => r) =
      if P t 0 0 then 1 else 0 := fun t => by
    rw [weight_labelValue (fun i m => ⟨hu t i m, fun h => h ▸ hn t i⟩) fun i => h0 t i _ (hn t i),
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
    exact if_congr ⟨fun h => h ▸ hn t 0, fun h => (hu t 0 0 h).symm⟩ rfl rfl
  refine ((AddMonoidHom.comp (Finsupp.liftAddHom fun _ : ℤ => AddMonoidHom.id (ZMod 2))
    (AddMonoidHomClass.toAddMonoidHom (AddMonoidAlgebra.coeffAddEquiv :
      AddMonoidAlgebra (ZMod 2) ℤ ≃+ (ℤ →₀ ZMod 2)))).map_finsum hf).trans ?_
  refine (finsum_congr hc).trans ?_
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _
    fun t ht => hfin.mem_toFinset.2 (by by_contra h; exact ht (if_neg h)), Finset.sum_boole]
  congr 1
  exact (Nat.subtype_card _ fun t => by simp).symm

/-- Where all members that miss the basepoint have one label, the sum of the weights has only that
coefficient. -/
theorem finsum_labelValue_eq_single {a : ℤ}
    (ha : ∀ t m m', P t 0 0 → P t 1 m → P t 2 m' → m - m' = a) :
    ∑ᶠ t, weight labelValue (exponentOf (P t)) =
      AddMonoidAlgebra.single a (Nat.card {t // P t 0 0} : ZMod 2) := by
  ext r
  rw [coeff_finsum_labelValue hP h0 hf, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hr
  · subst hr
    refine congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun t => and_iff_left_of_imp
      fun ht => ?_))
    obtain ⟨m, hm, -⟩ := hP t 1
    obtain ⟨m', hm', -⟩ := hP t 2
    exact ⟨m', by rwa [← ha t m m' ht hm hm', add_sub_cancel], hm'⟩
  · have : IsEmpty {t // P t 0 0 ∧ ∃ m, P t 1 (m + r) ∧ P t 2 m} := ⟨fun ⟨t, ht, m, hm, hm'⟩ =>
      hr (by rw [← ha t _ _ ht hm hm', add_sub_cancel_left])⟩
    simp

end Sums

section Discs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {w : Fin 3 → S}
  {J Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The labelled sum of discs of one label. -/
theorem discSum_labelValue_eq_single (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hαβ : Crosses α β) (hoff : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β)) {x y : Gen α β}
    (hfin : (support (discWeight labelValue α β w J (x := x) (y := y))).Finite)
    (h0 : ∀ (t : Disc α β J x y) i n,
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1 n → 0 ≤ n) {a : ℤ}
    (ha : ∀ (φ : Cls α β x y) m m', IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 →
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w 0) φ 0 →
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w 1) φ m →
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w 2) φ m' → m - m' = a) :
    discSum labelValue α β w J x y =
      AddMonoidAlgebra.single a (DiscLevels.count α β (w 0) J x y 0) := by
  have hP := fun (t : Disc α β J x y) i => existsUnique_mult t.1.1 (hoff i)
  have hf := finite_setOf_missing hP h0 hfin
  rw [DiscLevels.levelCount_eq_natCard hα hβ hαβ (hoff 0) le_rfl hf.to_subtype]
  exact finsum_labelValue_eq_single hP h0 hfin fun t m m' => ha t.1.1 m m' t.1.2

variable (h : TriangleEnds labelValue α β γ w Jab Jbc Jac K) {x : Gen α β} {y : Gen β γ}
  {v : Gen α γ}
include h

/-- A coefficient of a labelled sum of triangles has a class. -/
theorem exists_class_of_coeff_ne_zero {r : ℤ}
    (hr : (triangleSum labelValue α β γ w K x y v).coeff r ≠ 0) :
    ∃ (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x.1 y.1 v.1)
      (m : ℤ), IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 0 ∧
        IsTriangleMultiplicity (w 0) ψ 0 ∧ IsTriangleMultiplicity (w 1) ψ (m + r) ∧
          IsTriangleMultiplicity (w 2) ψ m := by
  have hP := fun (t : Triangle α β γ K x y v) i => existsUnique_isTriangleMultiplicity
    (fun k => (h.off i k).1) (fun k => (h.off i k).2.1) (fun k => (h.off i k).2.2) t.1.1
  obtain ⟨⟨t, h0, m, hm, hm'⟩⟩ := (Nat.card_pos_iff.1 (Nat.pos_of_ne_zero fun e => hr
    ((coeff_finsum_labelValue hP (h.nonneg x y v) (h.finite x y v) r).trans (by rw [e]; rfl)))).1
  exact ⟨t.1.1, m, t.1.2, h0, hm, hm'⟩

variable (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
  (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
include hα hβ hγ hαβ hβγ hαγ

/-- The coefficients of a labelled sum of triangles add up to their number. -/
theorem sum_coeff_triangleSum : (triangleSum labelValue α β γ w K x y v).coeff.sum (fun _ r => r) =
    triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) (w 0) K x.1 y.1 v.1 0 := by
  rw [MinusTriangle.triangleLevelCount_eq_natCard hα hβ hγ hαβ hβγ hαγ (h.off 0)]
  exact sum_coeff_finsum_labelValue (fun (t : Triangle α β γ K x y v) i =>
    existsUnique_isTriangleMultiplicity (fun k => (h.off i k).1) (fun k => (h.off i k).2.1)
      (fun k => (h.off i k).2.2) t.1.1) (h.nonneg x y v) (h.finite x y v)

/-- The labelled sum of triangles of one label. -/
theorem triangleSum_labelValue_eq_single {a : ℤ}
    (ha : ∀ (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x.1 y.1
      v.1) m m', IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 0 →
      IsTriangleMultiplicity (w 0) ψ 0 → IsTriangleMultiplicity (w 1) ψ m →
      IsTriangleMultiplicity (w 2) ψ m' → m - m' = a) :
    triangleSum labelValue α β γ w K x y v = AddMonoidAlgebra.single a
      (triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) (w 0) K x.1 y.1 v.1 0) := by
  rw [MinusTriangle.triangleLevelCount_eq_natCard hα hβ hγ hαβ hβγ hαγ (h.off 0)]
  exact finsum_labelValue_eq_single (fun (t : Triangle α β γ K x y v) i =>
    existsUnique_isTriangleMultiplicity (fun k => (h.off i k).1) (fun k => (h.off i k).2.1)
      (fun k => (h.off i k).2.2) t.1.1) (h.nonneg x y v) (h.finite x y v)
    fun t m m' => ha t.1.1 m m' t.1.2

end Discs

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
