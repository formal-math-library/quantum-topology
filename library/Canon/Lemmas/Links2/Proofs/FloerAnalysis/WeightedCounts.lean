/-
Weighted counts of holomorphic discs and triangles agree.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedSums
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.Degeneration
import Canon.Published2.WeightedCounts

/-!
# Weighted counts of holomorphic discs and triangles

The proofs weigh a holomorphic disc or triangle with a product of powers of values `u i`, whose
exponents are its multiplicities at given points off the circles, and count negative multiplicities
as zero. The official weight of a class with a negative multiplicity is zero. So the weights agree
for classes without negative multiplicities, such as those of holomorphic discs and triangles, and
the sums agree when finitely many weights are not zero.

## Main results

* `Published2.Links.WeightedCounts.discWeight_eq`, `discWeight_eq_zero`, `discSum_eq`: the weights
  of discs, and the sums.
* `exists_equiv_rigidTriangles`, `isTriangleExponent_iff`: the triangles and their exponents.
* `triangleWeight_eq`, `triangleWeight_eq_zero`, `triangleSum_eq`: the weights of triangles, and the
  sums.
-/

open scoped Manifold
open Function Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace Published2.Links.WeightedCounts

section Sums

variable {M C T : Type*} [AddCommGroup M] [Module (ZMod 2) M]

/-- A sum over the pairs of a class with a property and an element over it, of values that depend on
the class alone, is the sum over the classes of the number of elements times the value. -/
theorem finsum_sigma_eq {P : C → Prop} (F : C → Set T) {v : C → M}
    (hf : (support fun t : Σ c : {c // P c}, F c => v t.1).Finite) :
    ∑ᶠ t : Σ c : {c // P c}, F c, v t.1 = ∑ᶠ (c) (_ : P c), ((F c).ncard : ZMod 2) • v c := by
  classical
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum _ hf,
    finsum_eq_sum_of_support_subset (s := hf.toFinset.image Sigma.fst),
    ← Finset.sum_fiberwise_of_maps_to fun t ht => Finset.mem_image_of_mem Sigma.fst ht]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2], Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul (ZMod 2), ← Nat.card_coe_set_eq,
      ← Nat.card_congr (Equiv.sigmaSubtype (β := fun c : {c // P c} => F c) c)]
    refine congrArg (fun n : ℕ => (n : ZMod 2) • v c) (Nat.subtype_card _ fun t => ?_).symm
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hc
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_support, and_iff_right_iff_imp]
      at ht' ⊢
    exact fun h => h ▸ ht'
  · intro c hc
    obtain ⟨t, ht⟩ : (F c).Nonempty := by
      by_contra h
      simp [not_nonempty_iff_eq_empty.1 h] at hc
    exact Finset.mem_coe.2 <| Finset.mem_image.2
      ⟨⟨c, t, ht⟩, hf.mem_toFinset.2 (right_ne_zero_of_smul hc), rfl⟩

end Sums

section Exponents

variable {l : ℕ} {P : Fin l → ℤ → Prop}

/-- Natural numbers are the only multiplicities exactly when no multiplicity is negative and they
are the exponents of the proofs. -/
theorem forall_iff_eq_exponentOf (hP : ∀ i, ∃! n, P i n) (n : Fin l →₀ ℕ) :
    (∀ i m, P i m ↔ m = n i) ↔ (∀ i m, P i m → 0 ≤ m) ∧ exponentOf P = n := by
  constructor
  · intro h
    refine ⟨fun i m hm => ((h i m).1 hm).symm ▸ Int.natCast_nonneg _, Finsupp.ext fun i => ?_⟩
    rw [exponentOf_eq h, Int.toNat_natCast]
  · rintro ⟨h, rfl⟩
    choose m hm hu using hP
    have h1 : ∀ i n, P i n ↔ n = m i := fun i n => ⟨hu i n, fun h => h ▸ hm i⟩
    intro i n
    rw [h1, exponentOf_eq h1, Int.toNat_of_nonneg (h i _ (hm i))]

end Exponents

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} {Λ : Type*} [CommRing Λ] (u : Fin l → Λ) {α β γ : Fin d → Circle → S} {w : Fin l → S}

section Discs

variable {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {x y : Gen α β}

/-- The value at the exponent of a class without negative multiplicities is its official weight. -/
theorem weight_exponent_eq (hw : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β)) {φ : Cls α β x y}
    (hφ : ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ n → 0 ≤ n) :
    Weighted.weight u (exponent α β w φ) =
      Published2.WeightedCounts.discWeight (range ∘ α) (range ∘ β) w u φ := by
  have h := (forall_iff_eq_exponentOf (fun i => existsUnique_mult φ (hw i)) _).2 ⟨hφ, rfl⟩
  have h' : ∃ n : Fin l → ℕ, ∀ i m,
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ m ↔ m = n i := ⟨_, h⟩
  rw [Published2.WeightedCounts.discWeight, dif_pos h']
  refine Finset.prod_congr rfl fun i _ => congrArg (u i ^ ·) ?_
  exact_mod_cast (h'.choose_spec i _).1 ((h i _).2 rfl)

/-- **The weights of discs agree** for points off the circles and discs without negative
multiplicities at them. -/
theorem discWeight_eq (hw : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β)) {t : Disc α β J x y}
    (ht : ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1 n → 0 ≤ n) :
    Weighted.discWeight u α β w J t =
      Published2.WeightedCounts.discWeight (range ∘ α) (range ∘ β) w u t.1.1 :=
  weight_exponent_eq u hw ht

omit [RiemannSurface S] [Nonempty S] in
/-- The official weight of a class of discs with a negative multiplicity at a point is zero. -/
theorem discWeight_eq_zero {φ : Cls α β x y} {i : Fin l} {m : ℤ}
    (hm : IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ m) (h : m < 0) :
    Published2.WeightedCounts.discWeight (range ∘ α) (range ∘ β) w u φ = 0 :=
  dif_neg fun ⟨n, hn⟩ => by
    have := (hn i m).1 hm
    omega

/-- **The sums over discs agree** for two families of closed curves that cross, points off the
curves, and discs without negative multiplicities of which finitely many have a weight that is not
zero. -/
theorem discSum_eq [Algebra (ZMod 2) Λ] (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hαβ : Crosses α β) (hw : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β))
    (ht : ∀ (t : Disc α β J x y) i n,
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1 n → 0 ≤ n)
    (hfin : (support (Weighted.discWeight u α β w J (x := x) (y := y))).Finite) :
    Weighted.discSum u α β w J x y =
      Published2.WeightedCounts.discCount (range ∘ α) (range ∘ β) w u J x y := by
  have h : Weighted.discWeight u α β w J = _ := funext fun t => discWeight_eq u hw (ht t)
  rw [Weighted.discSum, h]
  rw [h] at hfin
  refine (finsum_sigma_eq _ hfin).trans (finsum_congr fun φ => finsum_congr_Prop (propext ?_)
    fun _ => rfl)
  exact ⟨fun h μ => ⟨fun h' => (DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ φ).unique
    h' h, fun h' => h' ▸ h⟩, fun h => (h 1).2 rfl⟩

end Discs

section Triangles

variable {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {x : Gen α β} {y : Gen β γ} {v : Gen α γ}

/-- **The rigid triangles agree** for three families of closed curves that cross pairwise: the
triangles of index zero of the proofs are the official rigid triangles that avoid no basepoints, the
same maps of the disk. -/
theorem exists_equiv_rigidTriangles (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ) :
    ∃ e : Weighted.Triangle α β γ K x y v ≃
        rigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) Fin.elim0 K x.1 y.1 v.1,
      ∀ t, (e t).1 = t.2.1 :=
  ⟨FloerAnalysis.triangleEquiv hα hβ hγ hαβ hβγ hαγ K x y v, fun _ => rfl⟩

variable (hw : ∀ i k, w i ∉ range (α k) ∧ w i ∉ range (β k) ∧ w i ∉ range (γ k))

include hw in
/-- **The exponents of triangles agree** for points off the circles: a class has an official
exponent exactly when it has no negative multiplicity at the points, and it is the exponent of the
proofs. -/
theorem isTriangleExponent_iff
    (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x.1 y.1 v.1)
    (n : Fin l →₀ ℕ) :
    Published2.WeightedCounts.IsTriangleExponent w ψ n ↔
      (∀ i m, IsTriangleMultiplicity (w i) ψ m → 0 ≤ m) ∧
        Weighted.triangleExponent α β γ w ψ = n :=
  forall_iff_eq_exponentOf (fun i => existsUnique_isTriangleMultiplicity (fun k => (hw i k).1)
    (fun k => (hw i k).2.1) (fun k => (hw i k).2.2) ψ) n

include hw in
/-- **The weights of triangles agree** for points off the circles and triangles without negative
multiplicities at them. -/
theorem triangleWeight_eq {t : Weighted.Triangle α β γ K x y v}
    (ht : ∀ i n, IsTriangleMultiplicity (w i) t.1.1 n → 0 ≤ n) :
    Weighted.triangleWeight u α β γ w K t = Published2.WeightedCounts.triangleWeight w u t.1.1 := by
  have h : ∃ n, Published2.WeightedCounts.IsTriangleExponent w t.1.1 n :=
    ⟨_, (isTriangleExponent_iff hw t.1.1 _).2 ⟨ht, rfl⟩⟩
  rw [Published2.WeightedCounts.triangleWeight, dif_pos h,
    ← ((isTriangleExponent_iff hw t.1.1 _).1 h.choose_spec).2]
  rfl

include hw in
/-- The official weight of a class of triangles with a negative multiplicity at a point is zero. -/
theorem triangleWeight_eq_zero
    {ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x.1 y.1 v.1}
    {i : Fin l} {m : ℤ} (hm : IsTriangleMultiplicity (w i) ψ m) (h : m < 0) :
    Published2.WeightedCounts.triangleWeight w u ψ = 0 :=
  dif_neg fun ⟨_, hn⟩ => h.not_ge (((isTriangleExponent_iff hw ψ _).1 hn).1 i m hm)

include hw in
/-- **The sums over triangles agree** for three families of closed curves that cross pairwise,
points off the curves, and triangles without negative multiplicities of which finitely many have a
weight that is not zero. -/
theorem triangleSum_eq [Algebra (ZMod 2) Λ] (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    (ht : ∀ (t : Weighted.Triangle α β γ K x y v) i n,
      IsTriangleMultiplicity (w i) t.1.1 n → 0 ≤ n)
    (hfin : (support (Weighted.triangleWeight u α β γ w K (x := x) (y := y) (v := v))).Finite) :
    Weighted.triangleSum u α β γ w K x y v =
      Published2.WeightedCounts.triangleCount (range ∘ α) (range ∘ β) (range ∘ γ) w u K x y v := by
  have h : Weighted.triangleWeight u α β γ w K = _ := funext fun t => triangleWeight_eq u hw (ht t)
  rw [Weighted.triangleSum, h]
  rw [h] at hfin
  exact (finsum_sigma_eq _ hfin).trans (finsum_congr fun ψ => finsum_congr_Prop (propext
    ⟨FloerAnalysis.isTriangleIndex_iff_of_zero hα hβ hγ hαβ hβγ hαγ, fun h => (h 0).2 rfl⟩)
    fun _ => rfl)

end Triangles

end Published2.Links.WeightedCounts

end
