/-
The entries of the twisted counts as numbers of curves.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.TwistedCounts

/-!
# The entries of the twisted counts

Below `N` an entry of the twisted counts is the parity of the number of the curves whose
multiplicity at the basepoint is the given one and whose difference of multiplicities at the two
labelling points is the label.  For the pairs and the triple without labels this is the count of
a multiplicity at the basepoint alone.  So an entry that is not zero comes from a curve of this
multiplicity and label, and an entry one from an odd number of them.

## Main results

* `KnotFloer.SurgeryFormula.twistedCoeff_finsum_exponentOf`: coefficients as numbers of curves.
* `KnotFloer.SurgeryFormula.TwistedInputs.coefficientsAt_firstDifferential`,
  `coefficientsAt_middleDifferential`, `coefficientsAt_firstMap`, `coefficientsInto_secondMap`: the
  entries; `coefficientsInto_secondMap_of_ends`: the second
  from the ends of its triangles alone.
* `KnotFloer.SurgeryFormula.TwistedInputs.exists_of_middleDifferential`, `exists_of_firstMap`,
  `exists_of_secondMap`, `exists_of_nullHomotopy`: the curves behind entries that are not zero.
-/

noncomputable section

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis FloerAnalysis.Weighted
open FloerAnalysis.Degeneration (Gen Disc exponent exponentOf exponentOf_eq existsUnique_mult)

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

open FloerAnalysis.MinusTriangle in
/-- The rigid triangles between three generators of multiplicity `n` at the point. -/
abbrev MinusTriangle.LevelTriangle {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ} (α β γ : Fin d → Circle → S)
    (p : S) (K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x : FloerAnalysis.Degeneration.Gen α β) (y : FloerAnalysis.Degeneration.Gen β γ)
    (v : FloerAnalysis.Degeneration.Gen α γ) (n : ℤ) : Type _ :=
  {t : RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x.1 y.1 v.1 //
    IsTriangleMultiplicity p t.1.1 n}

open FloerAnalysis.MinusTriangle in
/-- The coefficients of the triangle counts are numbers of triangles. -/
theorem MinusTriangle.triangleLevelCount_eq_natCard {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ} {α β γ : Fin d → Circle → S}
    {p : S} {K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    (hp : ∀ k, p ∉ range (α k) ∧ p ∉ range (β k) ∧ p ∉ range (γ k))
    (x : FloerAnalysis.Degeneration.Gen α β) (y : FloerAnalysis.Degeneration.Gen β γ)
    (v : FloerAnalysis.Degeneration.Gen α γ) (n : ℤ) :
    triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p K x.1 y.1 v.1 n =
      (Nat.card (LevelTriangle α β γ p K x y v n) : ZMod 2) := by
  rw [triangleLevelCount, ← Nat.card_coe_set_eq]
  refine congrArg Nat.cast (Nat.card_eq_of_bijective
    (fun t => ⟨t.1.2.1, t.1.1.1, fun μ => ⟨fun hμ =>
      (Polygon.existsUnique_isTriangleIndex hα hβ hγ hαβ hβγ hαγ t.1.1.1).unique hμ t.1.1.2,
        fun h => h ▸ t.1.1.2⟩, fun m => ⟨fun hm => (existsUnique_isTriangleMultiplicity
          (fun k => (hp k).1) (fun k => (hp k).2.1) (fun k => (hp k).2.2) t.1.1.1).unique hm t.2,
        fun h => h ▸ t.2⟩, t.1.2.2⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨⟨⟨ψ, h⟩, u, hu⟩, hm⟩ ⟨⟨⟨ψ', h'⟩, u', hu'⟩, hm'⟩ e
    obtain rfl : u = u' := congrArg Subtype.val e
    obtain rfl : ψ = ψ' := hu.choose_spec.1.symm.trans hu'.choose_spec.1
    rfl
  · rintro ⟨u, ψ, h0, hn, hu⟩
    exact ⟨⟨⟨⟨ψ, (h0 0).2 rfl⟩, u, hu⟩, (hn n).2 rfl⟩, rfl⟩

open MinusTriangle (triangleLevelCount_eq_natCard)

variable {N m : ℕ} {T : Type*} {P : T → Fin 3 → ℤ → Prop}

/-- **A coefficient is a number of curves**: those with the multiplicity `n` at the basepoint and
the label as difference of the multiplicities at the two further points. -/
theorem twistedCoeff_finsum_exponentOf (hu : ∀ t i, ∃! k, P t i k)
    (h0 : ∀ t i k, P t i k → 0 ≤ k)
    (hf : (support fun t => weight (twistedValue N m) (exponentOf (P t))).Finite) {n : ℤ}
    (hn : n < N) (ℓ : ZMod m) :
    twistedCoeff N n ℓ (∑ᶠ t, weight (twistedValue N m) (exponentOf (P t))) =
      (Nat.card {t // P t 0 n ∧ ∃ a b, P t 1 a ∧ P t 2 b ∧ (b : ZMod m) - (a : ZMod m) = ℓ} :
        ZMod 2) := by
  rw [twistedCoeff_finsum hf hn ℓ]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_))
  choose k hk hku using hu t
  have he : ∀ i, (exponentOf (P t) i : ℤ) = k i := fun i => by
    rw [exponentOf_eq (n := k) (fun i r => ⟨hku i r, fun e => e ▸ hk i⟩) i,
      Int.toNat_of_nonneg (h0 t i _ (hk i))]
  have hz : ∀ i, (exponentOf (P t) i : ZMod m) = (k i : ZMod m) := fun i => by
    rw [← Int.cast_natCast, he i]
  rw [he, hz, hz]
  refine ⟨fun ⟨e₀, e⟩ => ⟨e₀ ▸ hk 0, _, _, hk 1, hk 2, e⟩, ?_⟩
  rintro ⟨e₀, a, b, ha, hb, e⟩
  rw [← hku 1 a ha, ← hku 2 b hb]
  exact ⟨(hku 0 n e₀).symm, e⟩

/-- A coefficient that is not zero comes from a curve of its multiplicity and label. -/
theorem exists_of_natCard_ne_zero {Q : T → Prop} (h : (Nat.card {t // Q t} : ZMod 2) ≠ 0) :
    ∃ t, Q t := by
  obtain ⟨⟨t, ht⟩⟩ := (Nat.card_ne_zero.1 fun e => h (by rw [e, Nat.cast_zero])).1
  exact ⟨t, ht⟩

namespace TwistedInputs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α γ δ β : Fin d → Circle → S} {w : Fin 3 → S}
  {Jαγ Jαδ Jαβ Jγδ Jδβ : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {κ ι : Type*} [Fintype κ] [DecidableEq ι] {θ : κ → Gen γ δ} {θ' : ι → Gen δ β}

/-- The coefficient of the discs of a pair whose discs all have the label `ℓ`, at this label. -/
theorem twistedCoeff_discSum {a b : Fin d → Circle → S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hoff : ∀ i, w i ∈ offCurves (range ∘ a) (range ∘ b)) {x y : Gen a b}
    (hfin : (support (discWeight (baseValue N) a b w J (x := x) (y := y))).Finite)
    (hnn : ∀ (t : Disc a b J x y) i k,
      IsClassMultiplicity (range ∘ a) (range ∘ b) (w i) t.1.1 k → 0 ≤ k) {ℓ : ZMod m}
    (hl : ∀ t : Disc a b J x y,
      (exponent a b w t.1.1 2 : ZMod m) - (exponent a b w t.1.1 1 : ZMod m) = ℓ) {n : ℤ}
    (hn : n < N) :
    twistedCoeff N n ℓ (discSum (twistedValue N m) a b w J x y) =
      DiscLevels.count a b (w 0) J x y n := by
  rcases lt_or_ge n 0 with hn0 | hn0
  · rw [twistedCoeff_of_neg hn0, DiscLevels.count_of_neg x y hn0]
  have hfin := finite_support_of_values (fun _ => weight_labelledValue_eq_zero _ (labelStep m)) hfin
  have hiff : ∀ t : Disc a b J x y, ((exponent a b w t.1.1 0 : ℤ) = n ∧
      (exponent a b w t.1.1 2 : ZMod m) - (exponent a b w t.1.1 1 : ZMod m) = ℓ) ↔
        IsClassMultiplicity (range ∘ a) (range ∘ b) (w 0) t.1.1 n := fun t => by
    obtain ⟨r, hr, hru⟩ := existsUnique_mult t.1.1 (hoff 0)
    rw [Degeneration.exponent_apply hoff hr, Int.toNat_of_nonneg (hnn t 0 r hr),
      and_iff_left (hl t)]
    exact ⟨fun e => e ▸ hr, fun e => (hru n e).symm⟩
  have hf : Finite (DiscLevels.LevelDisc a b (w 0) J x y n) := by
    refine ((hfin.subset fun t ht h0 => ?_ : {t : Disc a b J x y |
      IsClassMultiplicity (range ∘ a) (range ∘ b) (w 0) t.1.1 n}.Finite)).to_subtype
    have hw := twistedCoeff_weight (N := N) (m := m) (exponent a b w t.1.1) hn ℓ
    rw [show weight (twistedValue N m) (exponent a b w t.1.1) = 0 from h0, map_zero,
      if_pos ((hiff t).2 ht)] at hw
    exact zero_ne_one hw
  rw [DiscLevels.levelCount_eq_natCard ha hb hab (hoff 0) hn0 hf]
  exact (twistedCoeff_finsum (N := N) (m := m) (g := fun t : Disc a b J x y =>
    exponent a b w t.1.1) hfin hn ℓ).trans
      (congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight hiff)))

/-- The coefficient at the label zero of the triangles of a triple without labels. -/
theorem twistedCoeff_triangleSum {a b c : Fin d → Circle → S}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b)
    (hbc : Crosses b c) (hac : Crosses a c)
    (h : TriangleEnds (baseValue N) a b c w Jab Jbc Jac K) {x : Gen a b} {y : Gen b c} {v : Gen a c}
    (hl : ∀ t : Triangle a b c K x y v,
      triangleExponent a b c w t.1.1 1 = triangleExponent a b c w t.1.1 2) {n : ℤ} (hn : n < N) :
    twistedCoeff N n 0 (triangleSum (twistedValue N m) a b c w K x y v) =
      triangleLevelCount (range ∘ a) (range ∘ b) (range ∘ c) (w 0) K x.1 y.1 v.1 n := by
  have hu : ∀ (t : Triangle a b c K x y v) j, ∃! k, IsTriangleMultiplicity (w j) t.1.1 k :=
    fun t j => existsUnique_isTriangleMultiplicity (fun k => (h.off j k).1)
      (fun k => (h.off j k).2.1) (fun k => (h.off j k).2.2) t.1.1
  refine (twistedCoeff_finsum_exponentOf (T := Triangle a b c K x y v)
    (P := fun t j => IsTriangleMultiplicity (w j) t.1.1) hu
    (fun t j k => h.nonneg x y v t j k)
    (finite_support_of_values (fun _ => weight_labelledValue_eq_zero _ (labelStep m))
      (h.finite x y v)) hn 0).trans ?_
  rw [MinusTriangle.triangleLevelCount_eq_natCard ha hb hc hab hbc hac (h.off 0)]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun t =>
    and_iff_left_of_imp fun _ => ?_))
  obtain ⟨r, hr, hru⟩ := hu t 1
  obtain ⟨s, hs, hsu⟩ := hu t 2
  refine ⟨r, s, hr, hs, ?_⟩
  choose k hk hku using hu t
  have := hl t
  rw [show triangleExponent a b c w t.1.1 = exponentOf fun j => IsTriangleMultiplicity (w j) t.1.1
      from rfl, exponentOf_eq (n := k) (fun j r => ⟨hku j r, fun e => e ▸ hk j⟩),
    exponentOf_eq (n := k) (fun j r => ⟨hku j r, fun e => e ▸ hk j⟩), hku 1 r hr |>.symm,
    hku 2 s hs |>.symm] at this
  rw [show s = r by
    have := h.nonneg x y v t 1 r hr
    have := h.nonneg x y v t 2 s hs
    omega, sub_self]

omit [DecidableEq ι] in
/-- The coefficients of the second map into a copy only need the ends of its triangles. -/
theorem coefficientsInto_secondMap_of_ends
    (h₂ : TriangleEnds (baseValue N) α δ β w Jαδ Jδβ Jαβ K₂) (θ' : ι → Gen δ β)
    (wt : Gen α β × ι → ZMod m) (v : Gen α δ) (q : (Gen α β × ι) × ZMod m) {n : ℤ} (hn : n < N) :
    coefficientsInto (secondMap N m α δ β w K₂ θ') wt v q n =
      (Nat.card {t : Triangle α δ β K₂ v (θ' q.1.2) q.1.1 //
        IsTriangleMultiplicity (w 0) t.1.1 n ∧ ∃ a b, IsTriangleMultiplicity (w 1) t.1.1 a ∧
          IsTriangleMultiplicity (w 2) t.1.1 b ∧
            (b : ZMod m) - (a : ZMod m) = q.2 - wt q.1} : ZMod 2) :=
  twistedCoeff_finsum_exponentOf (T := Triangle α δ β K₂ v (θ' q.1.2) q.1.1)
    (P := fun t i => IsTriangleMultiplicity (w i) t.1.1)
    (fun t i => existsUnique_isTriangleMultiplicity (fun k => (h₂.off i k).1)
      (fun k => (h₂.off i k).2.1) (fun k => (h₂.off i k).2.2) t.1.1)
    (fun t i k => h₂.nonneg v _ _ t i k)
    (finite_support_of_values (fun _ => weight_labelledValue_eq_zero _ (labelStep m))
      (h₂.finite v (θ' q.1.2) q.1.1)) hn _

variable (h : TwistedInputs N m α γ δ β w Jαγ Jαδ Jαβ Jγδ Jδβ K₁ K₂ K₃ K₄ Jr θ θ')

include h

omit [DecidableEq ι] in
/-- **The first differential** is, below `N`, the count of the discs of each multiplicity at the
basepoint. -/
theorem coefficientsAt_firstDifferential (x y : Gen α γ) {n : ℤ} (hn : n < N) :
    coefficientsAt (firstDifferential N m α γ w Jαγ) x y n =
      DiscLevels.count α γ (w 0) Jαγ x y n :=
  twistedCoeff_discSum h.family₀ h.family₁ h.crosses₀₁ h.discs₁.off (h.discs₁.finite x y)
    (h.discs₁.nonneg x y) (fun t => by rw [h.label₁ x y t, sub_self]) hn

omit [DecidableEq ι] in
/-- An entry of the middle differential that is not zero comes from a disc of its
multiplicity. -/
theorem exists_of_middleDifferential {x y : Gen α δ} {n : ℤ} (hn : n < N)
    (hne : coefficientsAt (middleDifferential N m α δ w Jαδ) x y n ≠ 0) :
    ∃ t : Disc α δ Jαδ x y, IsClassMultiplicity (range ∘ α) (range ∘ δ) (w 0) t.1.1 n := by
  have he := twistedCoeff_finsum_exponentOf (N := N) (m := m) (T := Disc α δ Jαδ x y)
    (P := fun t i => IsClassMultiplicity (range ∘ α) (range ∘ δ) (w i) t.1.1)
    (fun t i => existsUnique_mult t.1.1 (h.discs₂.off i))
    (fun t i k => h.discs₂.nonneg x y t i k)
    (finite_support_of_values (fun _ => weight_labelledValue_eq_zero _ (labelStep m))
      (h.discs₂.finite x y)) hn 0
  obtain ⟨t, ht, -⟩ := exists_of_natCard_ne_zero fun e => hne (he.trans e)
  exact ⟨t, ht⟩

omit [DecidableEq ι] in
/-- **The first map** is, below `N`, the sum of the counts at the first corners of the triangles of
each multiplicity at the basepoint. -/
theorem coefficientsAt_firstMap (x : Gen α γ) (v : Gen α δ) {n : ℤ} (hn : n < N) :
    coefficientsAt (firstMap N m α γ δ w K₁ θ) x v n = ∑ i,
      triangleLevelCount (range ∘ α) (range ∘ γ) (range ∘ δ) (w 0) K₁ x.1 (θ i).1 v.1 n := by
  rw [coefficientsAt, firstMap, Matrix.of_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => twistedCoeff_triangleSum h.family₀ h.family₁ h.family₂
    h.crosses₀₁ h.crosses₁₂ h.crosses₀₂ h.triangles₁ (h.label_first i x v) hn

omit [DecidableEq ι] in
/-- An entry of the first map that is not zero comes from a triangle of its multiplicity at one
of the first corners. -/
theorem exists_of_firstMap {x : Gen α γ} {v : Gen α δ} {n : ℤ} (hn : n < N)
    (hne : coefficientsAt (firstMap N m α γ δ w K₁ θ) x v n ≠ 0) :
    ∃ i, ∃ t : Triangle α γ δ K₁ x (θ i) v, IsTriangleMultiplicity (w 0) t.1.1 n := by
  rw [h.coefficientsAt_firstMap x v hn] at hne
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [MinusTriangle.triangleLevelCount_eq_natCard h.family₀ h.family₁ h.family₂ h.crosses₀₁
    h.crosses₁₂ h.crosses₀₂ (h.triangles₁.off 0)] at hi
  exact ⟨i, exists_of_natCard_ne_zero hi⟩

omit [DecidableEq ι] in
/-- **The second map into a copy** is the parity of the number of the triangles at its corner with
the multiplicity at the basepoint and the label of the copy. -/
theorem coefficientsInto_secondMap (wt : Gen α β × ι → ZMod m) (v : Gen α δ)
    (q : (Gen α β × ι) × ZMod m) {n : ℤ} (hn : n < N) :
    coefficientsInto (secondMap N m α δ β w K₂ θ') wt v q n =
      (Nat.card {t : Triangle α δ β K₂ v (θ' q.1.2) q.1.1 //
        IsTriangleMultiplicity (w 0) t.1.1 n ∧ ∃ a b, IsTriangleMultiplicity (w 1) t.1.1 a ∧
          IsTriangleMultiplicity (w 2) t.1.1 b ∧
            (b : ZMod m) - (a : ZMod m) = q.2 - wt q.1} : ZMod 2) :=
  coefficientsInto_secondMap_of_ends h.triangles₂ θ' wt v q hn

omit [DecidableEq ι] in
/-- An entry of the second map that is not zero comes from a triangle of its multiplicity and
label. -/
theorem exists_of_secondMap {wt : Gen α β × ι → ZMod m} {v : Gen α δ}
    {q : (Gen α β × ι) × ZMod m} {n : ℤ} (hn : n < N)
    (hne : coefficientsInto (secondMap N m α δ β w K₂ θ') wt v q n ≠ 0) :
    ∃ t : Triangle α δ β K₂ v (θ' q.1.2) q.1.1, IsTriangleMultiplicity (w 0) t.1.1 n ∧
      ∃ a b, IsTriangleMultiplicity (w 1) t.1.1 a ∧ IsTriangleMultiplicity (w 2) t.1.1 b ∧
        (b : ZMod m) - (a : ZMod m) = q.2 - wt q.1 := by
  rw [h.coefficientsInto_secondMap wt v q hn] at hne
  exact exists_of_natCard_ne_zero hne

omit [DecidableEq ι] in
/-- An entry of the homotopy that is not zero comes from a rectangle of its multiplicity and label
at one of the first corners. -/
theorem exists_of_nullHomotopy {wt : Gen α β × ι → ZMod m} {x : Gen α γ}
    {q : (Gen α β × ι) × ZMod m} {n : ℤ} (hn : n < N)
    (hne : coefficientsInto (nullHomotopy N m α γ δ β w Jr θ θ') wt x q n ≠ 0) :
    ∃ i, ∃ t : Weighted.Rectangle α γ δ β Jr x (θ i) (θ' q.1.2) q.1.1,
      HasRectangleWinding (w 0) t.1.1 n ∧
        ∃ a b, HasRectangleWinding (w 1) t.1.1 a ∧ HasRectangleWinding (w 2) t.1.1 b ∧
          (b : ZMod m) - (a : ZMod m) = q.2 - wt q.1 := by
  rw [coefficientsInto, nullHomotopy, Matrix.of_apply, map_sum] at hne
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨i, exists_of_natCard_ne_zero ?_⟩
  have he := twistedCoeff_finsum_exponentOf (N := N) (m := m)
    (T := Weighted.Rectangle α γ δ β Jr x (θ i) (θ' q.1.2) q.1.1)
    (P := fun t j => HasRectangleWinding (w j) t.1.1)
    (fun t j => existsUnique_hasRectangleWinding (fun k => (h.rectangles.off j k).1)
      (fun k => (h.rectangles.off j k).2.1) (fun k => (h.rectangles.off j k).2.2.1)
      (fun k => (h.rectangles.off j k).2.2.2) t.1.1)
    (fun t j k => (h.rectangles.rectangles x _ _ _).2 t j k)
    (finite_support_of_values (fun _ => weight_labelledValue_eq_zero _ (labelStep m))
      (h.rectangles.rectangles x (θ i) (θ' q.1.2) q.1.1).1) hn (q.2 - wt q.1)
  exact fun e => hi (he.trans e)

end TwistedInputs

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
