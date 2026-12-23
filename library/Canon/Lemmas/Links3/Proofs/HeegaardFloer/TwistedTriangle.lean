import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.WeightedNaturalityMiddle
import Canon.Published3.HeegaardFloer.TwistedTriangle

/-!
# Triangle maps with twisted coefficients

The proofs weigh a holomorphic triangle with a power of `U` for its multiplicity at a basepoint,
modulo `U ^ N`, and with the difference of its multiplicities at two further points, modulo `m`.  If
the first of these points has the multiplicity of the basepoint, the coefficients of the powers of
`U` are the official counts of triangles with twisted coefficients.

## Main definitions and results

* `Published3.Links.TwistedTriangle.levelCoeff`: the coefficient of a power of `U`.
* `Published3.Links.TwistedTriangle.levelCoeff_secondCornerMap`: the triangles at one corner.
* `Published3.Links.TwistedTriangle.twistedTriangleMap_eq_levelMap`: the triangles at a cycle.
-/

noncomputable section

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis FloerAnalysis.Weighted
open FloerAnalysis.Degeneration (Gen exponent)
open KnotFloer.SurgeryFormula FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

namespace Published3.Links.TwistedTriangle

/-- A sum of values that depend on the fibre of a map alone, by the sizes of the fibres. -/
theorem finsum_comp {T C M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (g : T → C) (v : C → M)
    (hfin : (support fun t => v (g t)).Finite) :
    ∑ᶠ t, v (g t) = ∑ᶠ c, (Nat.card {t // g t = c} : ZMod 2) • v c := by
  classical
  rw [finsum_eq_sum _ hfin, ← Finset.sum_fiberwise_of_maps_to (t := hfin.toFinset.image g)
    (fun t ht => Finset.mem_image_of_mem g ht),
    finsum_eq_sum_of_support_subset (s := hfin.toFinset.image g) _ fun c hc => ?_]
  · refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.1 hc
    rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2], Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul (ZMod 2)]
    congr 2
    refine (Nat.subtype_card _ fun t => ?_).symm
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_support, and_iff_right_iff_imp]
    exact fun e => e ▸ hfin.mem_toFinset.1 ht₀
  · obtain ⟨h₁, h₂⟩ := smul_ne_zero_iff.1 (mem_support.1 hc)
    have : Nonempty {t // g t = c} := not_isEmpty_iff.1 fun h => h₁ (by simp)
    obtain ⟨t, rfl⟩ := this
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem g (hfin.mem_toFinset.2 h₂))

variable (N m : ℕ)

/-- The generator of the group ring of the cyclic group with `m` elements. -/
def generator : (AddMonoidAlgebra (ZMod 2) (ZMod m))ˣ :=
  Units.map (AddMonoidAlgebra.of (ZMod 2) (ZMod m)) (toUnits (Multiplicative.ofAdd 1))

theorem generator_zpow (k : ℤ) :
    ((generator m ^ k : (AddMonoidAlgebra (ZMod 2) (ZMod m))ˣ) :
      AddMonoidAlgebra (ZMod 2) (ZMod m)) = AddMonoidAlgebra.single (k : ZMod m) 1 := by
  rw [generator, ← map_zpow, ← map_zpow, ← ofAdd_zsmul]
  simp

/-- The coefficient of `U ^ n` of a value of the twisted counts. -/
def levelCoeff (n : ℤ) : TwistedRing N m →+ AddMonoidAlgebra (ZMod 2) (ZMod m) :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom (truncCoeff N n).toAddMonoidHom).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

theorem levelCoeff_single (n : ℤ) (l : ZMod m) (r : TruncatedPolynomial N) :
    levelCoeff N m n (AddMonoidAlgebra.single l r) =
      AddMonoidAlgebra.single l (truncCoeff N n r) := by
  simp [levelCoeff]

variable {N m} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {w : Fin 3 → S}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **The triangles at one corner.**  If the triangles have the same multiplicity at the first two
points, the coefficient of `U ^ n`, for `n < N`, is the official count of triangles of multiplicity
`n`. -/
theorem levelCoeff_secondCornerMap (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (h : TriangleEnds (baseValue N) a b c w Jab Jbc Jac K) {x : Gen a b} {y : Gen b c} {v : Gen a c}
    (hw : ∀ t : Triangle a b c K x y v,
      triangleExponent a b c w t.1.1 1 = triangleExponent a b c w t.1.1 0) {n : ℤ} (hn : n < N) :
    levelCoeff N m n (secondCornerMap N m a b c w K y x v) =
      twistedTriangleCount (generator m) (range ∘ a) (range ∘ b) (range ∘ c) (w 0) (w 2) K x y v
        n := by
  have hfin := (h.of_values (u' := twistedValue N m) fun _ =>
    weight_labelledValue_eq_zero (baseValue N) (labelStep m)).finite x y v
  have hex (i : Fin 3) := existsUnique_isTriangleMultiplicity (fun k => (h.off i k).1)
    (fun k => (h.off i k).2.1) (fun k => (h.off i k).2.2) (x := x.1) (y := y.1) (v := v.1)
  choose μ hμ hμu using hex
  have hiff (i : Fin 3) (ψ) (k : ℤ) : IsTriangleMultiplicity (w i) ψ k ↔ k = μ i ψ :=
    ⟨hμu i ψ k, fun e => e ▸ hμ i ψ⟩
  let g (t : Triangle a b c K x y v) := (t.1.1, μ 2 t.1.1 - μ 0 t.1.1)
  let P := {p : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 y.1
      v.1 × ℤ | (∀ μ, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) p.1 μ ↔ μ = 0) ∧
        (∀ m, IsTriangleMultiplicity (w 0) p.1 m ↔ m = n) ∧
          ∀ m, IsTriangleMultiplicity (w 2) p.1 m ↔ m = n + p.2}
  let val := P.indicator fun p => ((generator m ^ p.2 : (AddMonoidAlgebra (ZMod 2) (ZMod m))ˣ) :
    AddMonoidAlgebra (ZMod 2) (ZMod m))
  have hP (t : Triangle a b c K x y v) : g t ∈ P ↔ μ 0 t.1.1 = n := by
    refine ⟨fun h => ((h.2.1 _).1 (hμ 0 _)), fun h => ⟨fun k => ⟨fun hk => ?_, fun hk => ?_⟩,
      fun k => ?_, fun k => ?_⟩⟩
    · exact (Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac t.1.1).unique hk t.1.2
    · exact hk ▸ t.1.2
    · rw [hiff, h]
    · rw [hiff, ← h, add_sub_cancel]
  have hg (t : Triangle a b c K x y v) :
      levelCoeff N m n (triangleWeight (twistedValue N m) a b c w K t) = val (g t) := by
    have he (i : Fin 3) : (triangleExponent a b c w t.1.1 i : ℤ) = μ i t.1.1 := by
      rw [triangleExponent, Degeneration.exponentOf_eq (hiff · t.1.1) i]
      exact Int.toNat_of_nonneg (h.nonneg x y v t i _ (hμ i _))
    have h1 : μ 1 t.1.1 = μ 0 t.1.1 := by rw [← he, ← he, hw]
    have h2 : ((triangleExponent a b c w t.1.1 2 : ZMod m) - (triangleExponent a b c w t.1.1 1 :
        ZMod m)) = ((μ 2 t.1.1 - μ 0 t.1.1 : ℤ) : ZMod m) := by
      rw [← h1, ← he, ← he]
      push_cast
      rfl
    rw [triangleWeight, weight_twistedValue, levelCoeff_single, h2]
    by_cases h0 : μ 0 t.1.1 = n
    · refine Eq.trans ?_ ((indicator_of_mem ((hP t).2 h0) _).trans (generator_zpow m _)).symm
      rw [← AdjoinRoot.mk_X, ← map_pow, truncCoeff_mk _ (by rw [← h0, ← he]; positivity) hn,
        Polynomial.coeff_X_pow, if_pos (by rw [← h0, ← he, Int.toNat_natCast])]
    · refine Eq.trans ?_ (indicator_of_notMem (fun h => h0 ((hP t).1 h)) _).symm
      rcases lt_or_ge n 0 with h | h
      · rw [truncCoeff_of_neg h, AddMonoidAlgebra.single_zero]
      · rw [← AdjoinRoot.mk_X, ← map_pow, truncCoeff_mk _ h hn, Polynomial.coeff_X_pow,
          if_neg (by have := he 0; omega), AddMonoidAlgebra.single_zero]
  have hval : (support fun t => val (g t)).Finite := hfin.subset fun t ht h0 => ht (by
    simp only at h0 ⊢
    rw [← hg, h0, map_zero])
  refine (AddMonoidHom.map_finsum _ hfin).trans ((finsum_congr hg).trans
    ((finsum_comp g val hval).trans ?_))
  rw [twistedTriangleCount, finsum_mem_def]
  refine finsum_congr fun p => ?_
  by_cases hp : p ∈ P
  · rw [indicator_of_mem hp]
    refine congrArg₂ (· • ·) (congrArg Nat.cast ?_) (indicator_of_mem hp _)
    rw [← Nat.card_coe_set_eq]
    have h0 : μ 0 p.1 = n := (hp.2.1 _).1 (hμ 0 _)
    have h2 : μ 2 p.1 - μ 0 p.1 = p.2 := sub_eq_of_eq_add' (h0 ▸ (hp.2.2 _).1 (hμ 2 _))
    refine (Nat.card_eq_of_bijective
      (fun u => ⟨⟨⟨p.1, (hp.1 0).2 rfl⟩, u⟩, Prod.ext rfl h2⟩) ⟨fun u u' hu => ?_, ?_⟩).symm
    · cases hu
      rfl
    · rintro ⟨⟨⟨ψ, hψ⟩, u⟩, rfl⟩
      exact ⟨u, rfl⟩
  · rw [indicator_of_notMem hp]
    exact (congrArg _ (indicator_of_notMem hp _)).trans (smul_zero _)

/-- **The triangles at a cycle.**  On the levels from `0` to `N - 1` the official map for the sum of
the corners `θ i` has the coefficients of the map of the proofs. -/
theorem twistedTriangleMap_eq_levelMap (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (h : TriangleEnds (baseValue N) a b c w Jab Jbc Jac K) {κ : Type*} [Fintype κ]
    {θ : κ → Gen b c} (hw : ∀ i x v (t : Triangle a b c K x (θ i) v),
      triangleExponent a b c w t.1.1 1 = triangleExponent a b c w t.1.1 0) :
    twistedTriangleMap (generator m) (range ∘ a) (range ∘ b) (range ∘ c) (w 0) (w 2) K
        (∑ i, Finsupp.single (θ i, ⟨0, self_mem_Iic⟩) 1) (Ico 0 (N : ℤ)) =
      levelMap (fun x v n => levelCoeff N m n (middleMoveMap N m a b c w K θ x v))
        (Ico 0 (N : ℤ)) := by
  refine congrArg (Finsupp.linearCombination _) (funext fun p => finsum_congr fun p' =>
    congrArg (Finsupp.single p') ?_)
  have hn : (p.2 : ℤ) - p'.2 < N := by
    have := p.2.2.2
    have := p'.2.2.1
    omega
  refine (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm.trans
    (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (map_sum (levelCoeff N m _)
      (fun i => secondCornerMap N m a b c w K (θ i) p.1 p'.1) Finset.univ).symm)
  rw [Finsupp.sum_single_index (zero_mul _), one_mul, add_zero]
  exact (levelCoeff_secondCornerMap ha hb hc hab hbc hac h (hw i p.1 p'.1) hn).symm

end Published3.Links.TwistedTriangle
