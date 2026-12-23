import Canon.Lemmas.FurtherTheorems.PointedHopf.RootString
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationComul

/-!
# The coproduct of the root coordinates of the `l`-centre

The coordinates of the simple roots generate the positive part of the `l`-centre `Z₀` of a quantum
group at a root of unity under products and brackets, and the coproduct respects the bracket.  So
the coproduct of a root coordinate lies in `Z₀ ⊗ Z₀`, one factor being positive and the other a
positive element times the torus monomial of the degree of the first.

## Main definitions

* `CentreRing`: the coordinate ring of `Z₀`.
* `tensorDegree`: the tensors of this shape of a given degree.

## Main statements

* `rootCoordinate_mem`: the induction on the roots.
* `exists_comulSpec_rootCoordinate`: the coproduct of a root coordinate.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent QuantumGroup QuantumGroup.Uq

open scoped TensorProduct

namespace FurtherTheorems.PointedHopf

/-- The coordinate ring of the `l`-centre. -/
abbrev CentreRing (k : Type*) {I : Type*} [Semiring k] (w : List I) : Type _ :=
  AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))

variable {I k : Type*} [Field k] {C : CartanDatum I} {w : List I}

/-- The positive monomials are products of powers of the root coordinates. -/
theorem posMonomial_eq_prod (b : Fin w.length → ℕ) :
    posMonomial k w b = ∏ r, rootCoordinate k w (.inl r) ^ b r := by
  let φ : Multiplicative (Fin w.length → ℕ) →* CentreRing k w :=
    { toFun := fun b => posMonomial k w b.toAdd
      map_one' := posMonomial_zero
      map_mul' := fun b b' => posMonomial_add b.toAdd b'.toAdd }
  have h : ∑ r, b r • (Pi.single r 1 : Fin w.length → ℕ) = b := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one]
    exact Finset.univ_sum_single b
  conv_lhs => rw [← h]
  change φ (.ofAdd (∑ r, b r • Pi.single r 1)) = _
  rw [ofAdd_sum, map_prod]
  exact Finset.prod_congr rfl fun r _ => map_pow φ (.ofAdd (Pi.single r 1)) (b r)

/-- The degrees of the positive part multiply. -/
instance : SetLike.GradedMonoid (posDegree k C w) where
  one_mem := by
    have h := posMonomial_mem_posDegree (k := k) (C := C) (0 : Fin w.length → ℕ)
    rwa [posMonomial_zero, map_zero] at h
  mul_mem δ δ' f g hf hg := by
    have h := Submodule.mul_mem_mul hf hg
    rw [posDegree, posDegree, Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨b, rfl, rfl⟩, _, ⟨b', rfl, rfl⟩, rfl⟩
    exact ⟨b + b', map_add _ _ _, posMonomial_add b b'⟩

/-- A root coordinate has the degree of its root. -/
theorem rootCoordinate_mem_posDegree (r : Fin w.length) :
    rootCoordinate k w (.inl r) ∈ posDegree k C w (C.wordRoot w r) := by
  have h := posMonomial_mem_posDegree (k := k) (C := C) (Pi.single r 1)
  rwa [posWeight_single, one_smul] at h

variable (k C w) in
/-- The span of the tensors `a ⊗ c^δ₁ b` of degree `δ`, where `a` and `b` are positive and `a` has
degree `δ₁`. -/
def tensorDegree (δ : I →₀ ℤ) : Submodule k (CentreRing k w ⊗[k] CentreRing k w) :=
  Submodule.span k {T | ∃ δ₁ δ₂, δ₁ + δ₂ = δ ∧ ∃ a ∈ posDegree k C w δ₁, ∃ b ∈ posDegree k C w δ₂,
    T = a ⊗ₜ[k] (single (0, δ₁, 0) 1 * b)}

/-- A generator of the span. -/
theorem tmul_mem_tensorDegree {δ₁ δ₂ : I →₀ ℤ} {a b : CentreRing k w}
    (ha : a ∈ posDegree k C w δ₁) (hb : b ∈ posDegree k C w δ₂) :
    a ⊗ₜ[k] (single (0, δ₁, 0) 1 * b) ∈ tensorDegree k C w (δ₁ + δ₂) :=
  Submodule.subset_span ⟨δ₁, δ₂, rfl, a, ha, b, hb, rfl⟩

/-- The torus monomials multiply. -/
theorem torus_mul_torus (μ ν : I →₀ ℤ) : (single (0, μ, 0) 1 * single (0, ν, 0) 1 :
    CentreRing k w) = single (0, μ + ν, 0) 1 := by
  rw [single_mul_single, one_mul, Prod.mk_add_mk, Prod.mk_add_mk, add_zero]

/-- The degrees of the tensors multiply. -/
instance : SetLike.GradedMonoid (tensorDegree k C w) where
  one_mem := by
    have h := tmul_mem_tensorDegree (k := k) (C := C) (w := w) (SetLike.one_mem_graded _)
      (SetLike.one_mem_graded _)
    rwa [mul_one, add_zero] at h
  mul_mem δ δ' T T' hT hT' := by
    have h := Submodule.mul_mem_mul hT hT'
    rw [tensorDegree, tensorDegree, Submodule.span_mul_span] at h
    refine (Submodule.span_le.2 ?_) h
    rintro _ ⟨_, ⟨δ₁, δ₂, rfl, a, ha, b, hb, rfl⟩, _, ⟨δ₁', δ₂', rfl, a', ha', b', hb', rfl⟩, rfl⟩
    have h := tmul_mem_tensorDegree (SetLike.mul_mem_graded ha ha') (SetLike.mul_mem_graded hb hb')
    rw [← torus_mul_torus, mul_mul_mul_comm, ← Algebra.TensorProduct.tmul_mul_tmul,
      add_add_add_comm] at h
    exact h

/-- The bracket of two pure tensors. -/
theorem tensorBracket_tmul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (P : PoissonAlgebra R A) (a b c d : A) : P.tensorBracket (a ⊗ₜ b) (c ⊗ₜ d) =
      P.bracket a c ⊗ₜ (b * d) + (a * c) ⊗ₜ P.bracket b d := by
  simp [PoissonAlgebra.tensorBracket, add_comm]

section Induction

variable [Fintype I] [DecidableEq I] [CharZero k] {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType)
  (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)
include hC hl hodd hd hζ hw

/-- **Induction on the roots.** A family of subspaces indexed by the degrees that multiplies,
contains the coordinates of the simple roots and is stable under the brackets with them contains
the coordinates of all positive roots. -/
theorem rootCoordinate_mem (Q : (I →₀ ℤ) → Submodule k (CentreRing k w)) [SetLike.GradedMonoid Q]
    (hsimple : ∀ i p, C.wordRoot w p = Finsupp.single i 1 →
      rootCoordinate k w (.inl p) ∈ Q (Finsupp.single i 1))
    (hbr : ∀ i p δ f, C.wordRoot w p = Finsupp.single i 1 → f ∈ posDegree k C w δ → f ∈ Q δ →
      (lCenterBracket hC hl hodd hd hζ hw).bracket (rootCoordinate k w (.inl p)) f ∈
        Q (Finsupp.single i 1 + δ))
    (r : Fin w.length) : rootCoordinate k w (.inl r) ∈ Q (C.wordRoot w r) := by
  induction hn : (∑ i, C.wordRoot w r i).toNat using Nat.strong_induction_on generalizing r with
  | _ n ih =>
  by_cases hr : ∃ i, C.wordRoot w r = Finsupp.single i 1
  · obtain ⟨i, hi⟩ := hr
    exact hi ▸ hsimple i r hi
  obtain ⟨i, p, s, hp, hsum, hne⟩ :=
    exists_linBracket_ne_zero hC hl hodd hd hζ hw (not_exists.1 hr)
  have hlow : ∀ t, C.wordRoot w t < C.wordRoot w r →
      rootCoordinate k w (.inl t) ∈ Q (C.wordRoot w t) := fun t ht => by
    refine ih _ ?_ t rfl
    have h1 : ∑ i, C.wordRoot w t i < ∑ i, C.wordRoot w r i := by
      refine Finset.sum_lt_sum (fun i _ => ht.le i) ?_
      by_contra! h
      exact ht.ne (Finsupp.ext fun i => le_antisymm (ht.le i) (h i (Finset.mem_univ i)))
    have h2 : 0 ≤ ∑ i, C.wordRoot w t i :=
      Finset.sum_nonneg fun i _ => hw.1.wordRoot_nonneg C t i
    omega
  set u := (lCenterBracket hC hl hodd hd hζ hw).bracket (rootCoordinate k w (.inl p))
    (rootCoordinate k w (.inl s))
  have hs : C.wordRoot w s < C.wordRoot w r := hsum ▸ lt_add_of_pos_left _
    ((hw.1.wordRoot_nonneg C p).lt_of_ne (C.wordRoot_ne_zero w p).symm)
  have hu : u ∈ Q (C.wordRoot w r) := by
    rw [← hsum, hp]
    exact hbr i p _ _ hp (rootCoordinate_mem_posDegree s) (hlow s hs)
  obtain ⟨c, hc⟩ := exists_sub_smul_mem_span_lower hw.1 r (f := u) (by
    rw [← hsum, hp]
    exact bracket_mem_posDegree hC hl hodd hd hζ hw hp (rootCoordinate_mem_posDegree s))
  have hc0 : c ≠ 0 := fun h0 => by
    rw [h0, zero_smul, sub_zero] at hc
    refine hne ?_
    rw [rootVec, rootVec, ← lin_lCenterBracket hC hl hodd hd hζ hw]
    refine (Submodule.span_le (p := LinearMap.ker (LinearMap.proj r ∘ₗ LinearMap.snd k _ _ ∘ₗ
      LinearMap.snd k _ _ ∘ₗ lin k (Fin w.length) I (Fin w.length)))).2 ?_ hc
    rintro _ ⟨b, ⟨-, hb'⟩, rfl⟩
    have hb : b ≠ Pi.single r 1 := fun h =>
      lt_irrefl _ (hb' r (by rw [h, Pi.single_eq_same]; exact one_ne_zero))
    simp [posMonomial, lin_single, linCoordinates, hb]
  have hrest : u - c • rootCoordinate k w (.inl r) ∈ Q (C.wordRoot w r) := by
    refine (Submodule.span_le.2 ?_) hc
    rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
    rw [posMonomial_eq_prod, ← hb]
    refine SetLike.prod_mem_graded Q (fun t => b t • C.wordRoot w t) _ (F := Finset.univ)
      fun t _ => ?_
    rcases eq_or_ne (b t) 0 with h0 | h0
    · rw [h0, pow_zero, zero_smul]
      exact SetLike.one_mem_graded Q
    · exact SetLike.pow_mem_graded _ (hlow t (hb' t h0))
  have h2 := (Q (C.wordRoot w r)).smul_mem c⁻¹ (sub_mem hu hrest)
  rwa [sub_sub_cancel, inv_smul_smul₀ hc0] at h2

/-- **The coproduct respects the bracket.** -/
theorem comulSpec_bracket {f g : CentreRing k w} {T T' : CentreRing k w ⊗[k] CentreRing k w}
    (hf : comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
      (lCenterHom hC hl hodd hd hζ hw f) = Algebra.TensorProduct.map
        (lCenterHom hC hl hodd hd hζ hw) (lCenterHom hC hl hodd hd hζ hw) T)
    (hg : comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
      (lCenterHom hC hl hodd hd hζ hw g) = Algebra.TensorProduct.map
        (lCenterHom hC hl hodd hd hζ hw) (lCenterHom hC hl hodd hd hζ hw) T') :
    comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
        (lCenterHom hC hl hodd hd hζ hw ((lCenterBracket hC hl hodd hd hζ hw).bracket f g)) =
      Algebra.TensorProduct.map (lCenterHom hC hl hodd hd hζ hw) (lCenterHom hC hl hodd hd hζ hw)
        ((lCenterBracket hC hl hodd hd hζ hw).tensorBracket T T') := by
  have hc := lCenterHom_mem_center hC hl hodd hd hζ hw
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset T
  obtain ⟨t, rfl⟩ := TensorProduct.exists_finset T'
  simp only [map_sum, Algebra.TensorProduct.map_tmul] at hf hg
  rw [lCenterHom_bracket, comulSpec_centreBracket hC _ (hc f) (hc g) s t _ _ _ _
    (fun i => hc i.1) (fun i => hc i.2) (fun j => hc j.1) (fun j => hc j.2) hf hg,
    Finset.sum_comm]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [tensorBracket_tmul, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      map_mul, map_mul, lCenterHom_bracket, lCenterHom_bracket]

/-- The bracket with the coproduct of a simple root raises the degree. -/
theorem tensorBracket_mem {i : I} {p : Fin w.length} (hp : C.wordRoot w p = Finsupp.single i 1)
    {δ : I →₀ ℤ} {T : CentreRing k w ⊗[k] CentreRing k w} (hT : T ∈ tensorDegree k C w δ) :
    (lCenterBracket hC hl hodd hd hζ hw).tensorBracket
        (rootCoordinate k w (.inl p) ⊗ₜ single (0, Finsupp.single i 1, 0) 1 +
          1 ⊗ₜ rootCoordinate k w (.inl p)) T ∈
      tensorDegree k C w (Finsupp.single i 1 + δ) := by
  set P := lCenterBracket hC hl hodd hd hζ hw
  set x := rootCoordinate k w (.inl p)
  set α : I →₀ ℤ := Finsupp.single i 1
  have hx : x ∈ posDegree k C w α := hp ▸ rootCoordinate_mem_posDegree p
  refine (Submodule.span_le (p := (tensorDegree k C w (α + δ)).comap (P.tensorBracket _))).2 ?_ hT
  rintro _ ⟨δ₁, δ₂, rfl, a, ha, b, hb, rfl⟩
  have hxa := bracket_mem_posDegree hC hl hodd hd hζ hw hp ha
  have hxb := bracket_mem_posDegree hC hl hodd hd hζ hw hp hb
  have h0 : P.bracket 1 a = 0 := by simpa using P.bracket_skew_and_leibniz.2 1 1 a
  have h1 : P.bracket (single (0, α, 0) 1) (single (0, δ₁, 0) 1 * b) =
      -torusEigenvalue k C ζ l δ₂ α • (single (0, α + δ₁, 0) 1 * b) := by
    rw [P.leibniz, bracket_torus_torus hC hl hodd hd hζ hw, zero_mul, zero_add,
      P.bracket_skew_and_leibniz.1 b, bracket_torus_of_mem_posDegree hC hl hodd hd hζ hw hb,
      ← torus_mul_torus, mul_neg, mul_smul_comm, neg_smul]
    congr 2
    ring
  have h2 : P.bracket x (single (0, δ₁, 0) 1 * b) =
      torusEigenvalue k C ζ l α δ₁ • (single (0, δ₁, 0) 1 * (x * b)) +
        single (0, δ₁, 0) 1 * P.bracket x b := by
    rw [P.leibniz, bracket_torus_of_mem_posDegree hC hl hodd hd hζ hw hx, smul_mul_assoc]
    congr 2
    ring
  rw [SetLike.mem_coe, Submodule.mem_comap, map_add, LinearMap.add_apply, tensorBracket_tmul,
    tensorBracket_tmul, h0, h1, h2, one_mul, TensorProduct.zero_tmul, zero_add,
    ← mul_assoc (single _ _) (single _ _), torus_mul_torus, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  refine add_mem (add_mem ?_ (Submodule.smul_mem _ _ ?_)) (add_mem (Submodule.smul_mem _ _ ?_) ?_)
  · rw [← add_assoc]
    exact tmul_mem_tensorDegree hxa hb
  · rw [← add_assoc]
    exact tmul_mem_tensorDegree (SetLike.mul_mem_graded hx ha) hb
  · rw [add_left_comm]
    exact tmul_mem_tensorDegree ha (SetLike.mul_mem_graded hx hb)
  · rw [add_left_comm]
    exact tmul_mem_tensorDegree ha hxb

/-- The coproduct of the coordinate of a simple root. -/
theorem comulSpec_simple {i : I} {p : Fin w.length} (hp : C.wordRoot w p = Finsupp.single i 1) :
    comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
        (lCenterHom hC hl hodd hd hζ hw (rootCoordinate k w (.inl p))) =
      Algebra.TensorProduct.map (lCenterHom hC hl hodd hd hζ hw) (lCenterHom hC hl hodd hd hζ hw)
        (rootCoordinate k w (.inl p) ⊗ₜ single (0, Finsupp.single i 1, 0) 1 +
          1 ⊗ₜ rootCoordinate k w (.inl p)) := by
  obtain ⟨c, hc, hE⟩ := exists_E_pow_eq_smul hC hl hodd hd hζ hw hp
  set e := lCenterHom hC hl hodd hd hζ hw
  have hx : e (rootCoordinate k w (.inl p)) = c⁻¹ • deConciniKacSpecialization.E k C ζ i ^ l := by
    rw [hE, inv_smul_smul₀ hc]
  have hK : deConciniKacSpecialization.K k C ζ (Finsupp.single i 1) ^ l =
      e (single (0, Finsupp.single i 1, 0) 1) := by
    have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
    rw [lCenterHom_apply, coe_lCenterEquiv_torus, ← specHom_K hgood, ← map_pow, ← K_nsmul,
      specHom_K, natCast_zsmul]
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, hx,
    map_smul, comulSpec_E_pow hC _ hl hodd hd hζ, smul_add, TensorProduct.smul_tmul',
    ← TensorProduct.tmul_smul, ← hK]
  rfl

/-- **The coproduct of a root coordinate.** -/
theorem exists_comulSpec_rootCoordinate (r : Fin w.length) :
    ∃ T ∈ tensorDegree k C w (C.wordRoot w r),
      comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
        (lCenterHom hC hl hodd hd hζ hw (rootCoordinate k w (.inl r))) =
      Algebra.TensorProduct.map (lCenterHom hC hl hodd hd hζ hw) (lCenterHom hC hl hodd hd hζ hw)
        T := by
  set e := lCenterHom hC hl hodd hd hζ hw
  set Δ := comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
  let Q : (I →₀ ℤ) → Submodule k (CentreRing k w) := fun δ =>
    ((tensorDegree k C w δ).map (Algebra.TensorProduct.map e e).toLinearMap).comap
      (Δ.comp e).toLinearMap
  have : SetLike.GradedMonoid Q :=
    { one_mem := ⟨1, SetLike.one_mem_graded _,
        (map_one (Algebra.TensorProduct.map e e)).trans (map_one (Δ.comp e)).symm⟩
      mul_mem := fun δ δ' f g ⟨T, hT, h⟩ ⟨T', hT', h'⟩ => ⟨T * T', SetLike.mul_mem_graded hT hT',
        (map_mul (Algebra.TensorProduct.map e e) T T').trans
          ((congrArg₂ _ h h').trans (map_mul (Δ.comp e) f g).symm)⟩ }
  have hsimple : ∀ i p, C.wordRoot w p = Finsupp.single i 1 →
      rootCoordinate k w (.inl p) ∈ Q (Finsupp.single i 1) := fun i p hp => by
    have hx : rootCoordinate k w (.inl p) ∈ posDegree k C w (Finsupp.single i 1) :=
      hp ▸ rootCoordinate_mem_posDegree p
    have h1 := tmul_mem_tensorDegree hx (SetLike.one_mem_graded (posDegree k C w))
    have h2 := tmul_mem_tensorDegree (SetLike.one_mem_graded (posDegree k C w)) hx
    rw [mul_one, add_zero] at h1
    rw [show (single (0, 0, 0) 1 : CentreRing k w) = 1 from rfl, one_mul, zero_add] at h2
    exact ⟨_, add_mem h1 h2, (comulSpec_simple hC hl hodd hd hζ hw hp).symm⟩
  obtain ⟨T, hT, h⟩ := rootCoordinate_mem hC hl hodd hd hζ hw Q hsimple
    (fun i p δ f hp _ ⟨T, hT, h⟩ => by
      have h1 := tensorBracket_mem hC hl hodd hd hζ hw hp hT
      exact ⟨_, h1, (comulSpec_bracket hC hl hodd hd hζ hw
        (comulSpec_simple hC hl hodd hd hζ hw hp) h.symm).symm⟩) r
  exact ⟨T, hT, h.symm⟩

end Induction

end FurtherTheorems.PointedHopf

end
