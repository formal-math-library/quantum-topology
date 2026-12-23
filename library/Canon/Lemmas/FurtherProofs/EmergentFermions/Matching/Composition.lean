import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Comparison

/-!
# Composition of comparisons of deloopings of a fermion

Cochains that compare two fermion deloopings are those of a monoidal homomorphism. We write down the
cochains and scalars of a composite.

## Main definitions

* `FurtherProofs.EmergentFermions.ComparisonCochain.comp`: the cochains of a composite.
* `FurtherProofs.EmergentFermions.ComparisonCochain.compositeExponent`: the exponents of its
  scalars.
-/

open StatementNotions StatementNotions.BitExpr Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

/-- The exponent of the factor of the source of an associativity cell. -/
def sourceExponent (r r' b q q' e e' : ZMod 2) : ZMod 8 :=
  2 * (2 * lift (e' * (q + r * e))) + pairRoot e' q' r' b +
    2 * (2 * lift (e' * (q + r * e) * (r' + b)))

/-- The exponent of the factor of the target of an associativity cell. -/
def targetExponent (r r' b a q e e' : ZMod 2) : ZMod 8 :=
  2 * (2 * lift (e * (a + q) * r)) + (pairRoot e' q r' r + pairRoot e' a b (r' + r))

/-- The part of the exponent of a composite that belongs to one tensor product. -/
def pairCell (r p q k : ZMod 2) : ZMod 8 := 2 * lift (r * k) + 2 * (2 * lift (q * k + p * q * k))

/-- The exponent by which the scalars of a composite differ from the product. -/
def compositeRoot (r₀ r₁ r₂ p₀ p₁ p₂ q₀ q₁ q₂ q₃ k₀ k₁ k₂ k₃ : ZMod 2) : ZMod 8 :=
  pairCell r₁ p₁ q₂ k₂ - pairCell r₂ p₂ q₁ k₁ + pairCell r₀ p₀ q₃ k₃ - pairCell r₀ p₀ q₀ k₀ +
    2 * (2 * lift (p₀ * q₂ + q₀ * k₁ + q₂ * k₃))

set_option maxRecDepth 100000 in
theorem compositeRoot_shift (r₀ r₁ r₂ p₀ p₁ p₂ q₀ q₁ q₂ q₃ k₀ k₁ k₂ k₃ b a e e' : ZMod 2) :
    let b' := b + r₂ + (r₁ + r₀)
    let b'' := b' + p₂ + (p₁ + p₀)
    let a' := a + (k₀ + k₁ + (k₂ + k₃))
    compositeRoot r₀ r₁ r₂ p₀ p₁ p₂ (q₀ + r₀ * e) (q₁ + r₂ * e') (q₂ + r₁ * e')
          (q₃ + r₀ * (e + e')) (k₀ + p₀ * e) (k₁ + p₂ * e') (k₂ + p₁ * e')
          (k₃ + p₀ * (e + e')) + sourceExponent (r₀ + p₀) (r₂ + p₂) b (q₀ + k₀) (q₁ + k₁) e e' +
        (targetExponent r₀ r₁ b' a q₂ e e' + targetExponent p₀ p₁ b'' a' k₂ e e') =
      compositeRoot r₀ r₁ r₂ p₀ p₁ p₂ q₀ q₁ q₂ q₃ k₀ k₁ k₂ k₃ +
          targetExponent (r₀ + p₀) (r₁ + p₁) b'' a' (q₂ + k₂) e e' +
        (sourceExponent r₀ r₂ b q₀ q₁ e e' + sourceExponent p₀ p₂ b' k₀ k₁ e e') := by
  let σ : ℕ → ZMod 2
    | 0 => r₀
    | 1 => r₁
    | 2 => r₂
    | 3 => p₀
    | 4 => p₁
    | 5 => p₂
    | 6 => q₀
    | 7 => q₁
    | 8 => q₂
    | 9 => q₃
    | 10 => k₀
    | 11 => k₁
    | 12 => k₂
    | 13 => k₃
    | 14 => b
    | 15 => a
    | 16 => e
    | _ => e'
  have h0 : lift r₀ = eval σ (var 0) := rfl
  have h1 : lift r₁ = eval σ (var 1) := rfl
  have h2 : lift r₂ = eval σ (var 2) := rfl
  have h3 : lift p₀ = eval σ (var 3) := rfl
  have h4 : lift p₁ = eval σ (var 4) := rfl
  have h5 : lift p₂ = eval σ (var 5) := rfl
  have h6 : lift q₀ = eval σ (var 6) := rfl
  have h7 : lift q₁ = eval σ (var 7) := rfl
  have h8 : lift q₂ = eval σ (var 8) := rfl
  have h9 : lift q₃ = eval σ (var 9) := rfl
  have h10 : lift k₀ = eval σ (var 10) := rfl
  have h11 : lift k₁ = eval σ (var 11) := rfl
  have h12 : lift k₂ = eval σ (var 12) := rfl
  have h13 : lift k₃ = eval σ (var 13) := rfl
  have h14 : lift b = eval σ (var 14) := rfl
  have h15 : lift a = eval σ (var 15) := rfl
  have h16 : lift e = eval σ (var 16) := rfl
  have h17 : lift e' = eval σ (var 17) := rfl
  simp only [compositeRoot, sourceExponent, targetExponent, pairCell, pairRoot, lift_add, lift_mul,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two, eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

theorem four_lift_add (a b : ZMod 2) :
    2 * (2 * lift (a + b)) = 2 * (2 * lift a) + 2 * (2 * lift b) := by
  have h : (8 : ZMod 8) = 0 := rfl
  rw [lift_add, StatementNotions.liftAdd]
  linear_combination -(lift a * lift b) * h

variable {K : Type} [Group K] {c : CentralInvolution K}

namespace ComparisonCochain

/-- The composite of two automorphisms of the tensor product. -/
def comp (r r' : ComparisonCochain c) : ComparisonCochain c where
  twist k := r.twist k + r'.twist k
  charge k l := r.charge k l + r'.charge k l
  twist_shift e k := by rw [r.twist_shift, r'.twist_shift]
  charge_shift e e' k l := by
    rw [r.charge_shift, r'.charge_shift]
    ring

variable {r r' : ComparisonCochain c} {x x' x'' : AssociatorCochain c}

theorem Compares.comp (h : r.Compares x x') (h' : r'.Compares x' x'') :
    (r.comp r').Compares x x'' where
  twist k l := by
    simp only [ComparisonCochain.comp]
    linear_combination h.twist k l + h'.twist k l
  charge k l m := by
    simp only [ComparisonCochain.comp]
    linear_combination h.charge k l m + h'.charge k l m

variable (r r') in
/-- The exponents by which the scalars of a composite differ from the products. -/
def compositeExponent (k l m : K) : ZMod 8 :=
  compositeRoot (r.twist k) (r.twist l) (r.twist (k * l)) (r'.twist k) (r'.twist l)
    (r'.twist (k * l)) (r.charge k l) (r.charge (k * l) m) (r.charge l m) (r.charge k (l * m))
    (r'.charge k l) (r'.charge (k * l) m) (r'.charge l m) (r'.charge k (l * m))

theorem compositeExponent_coboundary (h : r.Compares x x') (h' : r'.Compares x' x'')
    (k l m p : K) :
    let H (x y : AssociatorCochain c) (r : ComparisonCochain c) : ZMod 2 :=
      x.charge k l m * r.charge (k * l * m) p + r.charge l m * y.charge k (l * m) p +
        x.charge l m p * (r.twist k + r.charge k (l * m * p)) +
        r.charge k l * y.charge (k * l) m p + r.charge k l * r.charge m p +
        r.charge m p * (y.twist k l + y.charge k l (m * p))
    let P := compositeExponent r r'
    2 * (2 * lift (H x x' r)) + 2 * (2 * lift (H x' x'' r')) +
        (P k l m + P k (l * m) p + P l m p) =
      2 * (2 * lift (H x x'' (r.comp r'))) + (P (k * l) m p + P k l (m * p)) := by
  intro H P
  let T (k l m : K) : ZMod 2 := r'.twist k * r.charge l m + r.charge k l * r'.charge (k * l) m +
    r.charge l m * r'.charge k (l * m)
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h3 : H x x' r + H x' x'' r' + (T k l m + T k (l * m) p + T l m p) =
      H x x'' (r.comp r') + (T (k * l) m p + T k l (m * p)) := by
    have a1 := h.charge k l m
    have a2 := h.charge l m p
    have b1 := h'.charge k (l * m) p
    have b2 := h'.charge (k * l) m p
    have b3 := h'.charge k l (m * p)
    have b4 := h'.twist k l
    simp only [H, T, ComparisonCochain.comp, mul_assoc] at *
    linear_combination (-r'.charge (k * (l * m)) p) * a1 + (-r'.twist k - r'.charge k (l * (m *
      p))) * a2 + (r.charge l m) * b1 + (r.charge k l) * b2 + (r.charge m p) * b3 + (r.charge m p)
      * b4 + (r'.twist k * r.charge l m + r'.twist k * r.charge (l * m) p + r'.charge k (l * (m *
      p)) * r.charge (l * m) p + r'.twist l * r.charge m p + r'.charge (l * m) p * r.charge l m +
      r'.charge l (m * p) * r.charge m p - r'.charge k l * r.charge m p - r'.twist (k * l) *
      r.charge m p - r'.charge (k * l) (m * p) * r.charge m p - r'.twist k * r.charge l (m * p) -
      r'.charge k (l * (m * p)) * r.charge l (m * p) - r'.charge (k * (l * m)) p * r.charge l m +
      r'.charge k (l * (m * p)) * r.charge l m) * h2
  have h4 := congrArg (fun z => 2 * (2 * lift z)) h3
  simp only [four_lift_add] at h4
  simp only [P, compositeExponent, compositeRoot, T, mul_assoc] at *
  linear_combination h4

end ComparisonCochain

variable {r r' : ComparisonCochain c} {x x' x'' : AssociatorCochain c}

theorem isAssocScalar_iff {S : K → K → K → ℂˣ} : FermionDelooping.IsAssocScalar x x' r S ↔
    ∀ (e₁ e₂ e₃ : ZMod 2) (k l m : K), S (c.shift e₁ k) (c.shift e₂ l) (c.shift e₃ m) *
        root (sourceExponent (r.twist k) (r.twist (k * l)) (x.twist k l) (r.charge k l)
          (r.charge (k * l) m) e₂ e₃) =
      S k l m * root (targetExponent (r.twist k) (r.twist l) (x'.twist k l) (x'.charge k l m)
        (r.charge l m) e₂ e₃) := by
  simp only [FermionDelooping.IsAssocScalar, sign_eq_root, pairScalar_eq_root, ← Units.val_mul,
    ← root_add, Units.val_inj, sourceExponent, targetExponent]

theorem isHomomorphismScalar_iff {L L' : K → K → K → K → ℂˣ} {S : K → K → K → ℂˣ} :
    FermionDelooping.IsHomomorphismScalar x x' r L L' S ↔ ∀ k l m p : K,
      L' k l m p * (S k l m * S k (l * m) p * S l m p) =
        root (2 * (2 * lift (x.charge k l m * r.charge (k * l * m) p +
          r.charge l m * x'.charge k (l * m) p +
          x.charge l m p * (r.twist k + r.charge k (l * m * p)) +
          r.charge k l * x'.charge (k * l) m p + r.charge k l * r.charge m p +
          r.charge m p * (x'.twist k l + x'.charge k l (m * p))))) *
          (L k l m p * (S (k * l) m p * S k l (m * p))) := by
  simp only [FermionDelooping.IsHomomorphismScalar, sign_eq_root, ← Units.val_mul, Units.val_inj]

theorem mul_root_comp {u v u' v' : ℂˣ} {s₁ t₁ s₂ t₂ s t P' P : ZMod 8}
    (h₁ : u * root s₁ = v * root t₁) (h₂ : u' * root s₂ = v' * root t₂)
    (h : P' + s + (t₁ + t₂) = P + t + (s₁ + s₂)) :
    u * u' * root P' * root s = v * v' * root P * root t := by
  have h3 := congrArg root h
  simp only [root_add] at h3
  refine mul_right_cancel (b := root t₁ * root t₂) ?_
  calc
    _ = u * u' * (root P' * root s * (root t₁ * root t₂)) := by group
    _ = u * root s₁ * (u' * root s₂) * (root P * root t) := by
      rw [h3]
      exact Additive.ofMul.injective (by simp only [ofMul_mul]; abel)
    _ = _ := by
      rw [h₁, h₂]
      exact Additive.ofMul.injective (by simp only [ofMul_mul]; abel)

/-- The scalars of a composite of comparisons. -/
theorem isAssocScalar_comp (h : r.Compares x x') (h' : r'.Compares x' x'')
    {S S' : K → K → K → ℂˣ} (hS : FermionDelooping.IsAssocScalar x x' r S)
    (hS' : FermionDelooping.IsAssocScalar x' x'' r' S') :
    FermionDelooping.IsAssocScalar x x'' (r.comp r') fun k l m =>
      S k l m * S' k l m * root (ComparisonCochain.compositeExponent r r' k l m) := by
  rw [isAssocScalar_iff] at *
  intro e₁ e₂ e₃ k l m
  have h1 := hS e₁ e₂ e₃ k l m
  have h2 := hS' e₁ e₂ e₃ k l m
  have h3 := compositeRoot_shift (r.twist k) (r.twist l) (r.twist (k * l)) (r'.twist k)
    (r'.twist l) (r'.twist (k * l)) (r.charge k l) (r.charge (k * l) m) (r.charge l m)
    (r.charge k (l * m)) (r'.charge k l) (r'.charge (k * l) m) (r'.charge l m)
    (r'.charge k (l * m)) (x.twist k l) (x'.charge k l m) e₂ e₃
  have h4 : (2 : ZMod 2) = 0 := rfl
  have b1 : x'.twist k l = x.twist k l + r.twist (k * l) + (r.twist l + r.twist k) := by
    linear_combination -h.twist k l - (r.twist l + r.twist k) * h4
  have b2 : x''.twist k l = x'.twist k l + r'.twist (k * l) + (r'.twist l + r'.twist k) := by
    linear_combination -h'.twist k l - (r'.twist l + r'.twist k) * h4
  have a1 : x''.charge k l m = x'.charge k l m + (r'.charge k l + r'.charge (k * l) m +
      (r'.charge l m + r'.charge k (l * m))) := by
    linear_combination -h'.charge k l m - (r'.charge l m + r'.charge k (l * m)) * h4
  have h5 : ComparisonCochain.compositeExponent r r' (c.shift e₁ k) (c.shift e₂ l) (c.shift e₃ m) =
      compositeRoot (r.twist k) (r.twist l) (r.twist (k * l)) (r'.twist k) (r'.twist l)
        (r'.twist (k * l)) (r.charge k l + r.twist k * e₂)
        (r.charge (k * l) m + r.twist (k * l) * e₃) (r.charge l m + r.twist l * e₃)
        (r.charge k (l * m) + r.twist k * (e₂ + e₃)) (r'.charge k l + r'.twist k * e₂)
        (r'.charge (k * l) m + r'.twist (k * l) * e₃) (r'.charge l m + r'.twist l * e₃)
        (r'.charge k (l * m) + r'.twist k * (e₂ + e₃)) := by
    simp only [ComparisonCochain.compositeExponent, c.shift_mul_shift, r.twist_shift,
      r'.twist_shift, r.charge_shift, r'.charge_shift]
  simp only [← b1, ← b2, ← a1, ← h5] at h3
  exact mul_root_comp h1 h2 h3

theorem mul_comp_eq {G : Type} [CommGroup G]
    {l l' l'' a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ c₁ c₂ c₃ c₄ c₅ h₁ h₂ h₃ : G}
    (ha : l' * (a₁ * a₂ * a₃) = h₁ * (l * (a₄ * a₅)))
    (hb : l'' * (b₁ * b₂ * b₃) = h₂ * (l' * (b₄ * b₅)))
    (hc : h₁ * h₂ * (c₁ * c₂ * c₃) = h₃ * (c₄ * c₅)) :
    l'' * (a₁ * b₁ * c₁ * (a₂ * b₂ * c₂) * (a₃ * b₃ * c₃)) =
      h₃ * (l * (a₄ * b₄ * c₄ * (a₅ * b₅ * c₅))) := by
  calc
    _ = l'' * (b₁ * b₂ * b₃) * (a₁ * a₂ * a₃) * (c₁ * c₂ * c₃) :=
      Additive.ofMul.injective (by simp only [ofMul_mul]; abel)
    _ = l' * (a₁ * a₂ * a₃) * (b₄ * b₅) * (h₂ * (c₁ * c₂ * c₃)) := by
      rw [hb]
      exact Additive.ofMul.injective (by simp only [ofMul_mul]; abel)
    _ = l * (a₄ * a₅) * (b₄ * b₅) * (h₁ * h₂ * (c₁ * c₂ * c₃)) := by
      rw [ha]
      exact Additive.ofMul.injective (by simp only [ofMul_mul]; abel)
    _ = _ := by
      rw [hc]
      exact Additive.ofMul.injective (by simp only [ofMul_mul]; abel)

theorem isHomomorphismScalar_comp (h : r.Compares x x') (h' : r'.Compares x' x'')
    {L L' L'' : K → K → K → K → ℂˣ} {S S' : K → K → K → ℂˣ}
    (hS : FermionDelooping.IsHomomorphismScalar x x' r L L' S)
    (hS' : FermionDelooping.IsHomomorphismScalar x' x'' r' L' L'' S') :
    FermionDelooping.IsHomomorphismScalar x x'' (r.comp r') L L'' fun k l m =>
      S k l m * S' k l m * root (ComparisonCochain.compositeExponent r r' k l m) := by
  rw [isHomomorphismScalar_iff] at *
  intro k l m p
  have h1 := hS k l m p
  have h2 := hS' k l m p
  have h3 := congrArg root (ComparisonCochain.compositeExponent_coboundary h h' k l m p)
  simp only [root_add] at h3
  exact mul_comp_eq h1 h2 h3

/-- Comparisons of data over one group compose. -/
theorem AreComparable.trans {L L' L'' : K → K → K → K → ℂˣ} {t t' : K → ZMod 2}
    {a a' : K → K → ZMod 2} {S S' : K → K → K → ℂˣ} (h : AreComparable x L x' L' t a S)
    (h' : AreComparable x' L' x'' L'' t' a' S') :
    AreComparable x L x'' L'' (t + t') (a + a') fun k l m =>
      S k l m * S' k l m * root (compositeRoot (t k) (t l) (t (k * l)) (t' k) (t' l) (t' (k * l))
        (a k l) (a (k * l) m) (a l m) (a k (l * m)) (a' k l) (a' (k * l) m) (a' l m)
        (a' k (l * m))) := by
  obtain ⟨r, rfl, rfl, h₁, h₂, h₃⟩ := h
  obtain ⟨r', rfl, rfl, h₁', h₂', h₃'⟩ := h'
  exact ⟨r.comp r', rfl, rfl, h₁.comp h₁', isAssocScalar_comp h₁ h₁' h₂ h₂',
    isHomomorphismScalar_comp h₁ h₁' h₃ h₃'⟩

end FurtherProofs.EmergentFermions
