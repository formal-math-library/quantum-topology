/-
Signs of operators on framed manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Deformation
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Exchange

/-!
# The signs of glued operators

On framed manifolds `X a b` which are made up of a left half `a` and a right half `b` with a common
long neck, let `T a b` be invertible operators which agree on the halves.  Then their signs satisfy
`sign (T a b) * sign (T a' b') = sign (T a b') * sign (T a' b)`.  So they are products of a sign of
the left half and one of the right half.

## Main results

* `FurtherProofs.PropertyP.complexSign_mul_of_isExchange`: the relation between the signs.
* `FurtherProofs.PropertyP.complexSign_mul_of_isComplexField`: the same for operators on twisted
  forms.
* `FurtherProofs.PropertyP.exists_sign_eq_mul`: such signs are products.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Signs which satisfy the relation of exchange are products. -/
theorem exists_sign_eq_mul {α β : Type*} {s : α → β → ℤ} (h1 : ∀ a b, s a b = 1 ∨ s a b = -1)
    (h : ∀ a a' b b', s a b * s a' b' = s a b' * s a' b) :
    ∃ (f : α → ℤ) (g : β → ℤ), (∀ a, f a = 1 ∨ f a = -1) ∧ (∀ b, g b = 1 ∨ g b = -1) ∧
      ∀ a b, s a b = f a * g b := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · exact ⟨1, 1, fun _ => .inl rfl, fun _ => .inl rfl, fun a => hα.elim a⟩
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b₀⟩⟩
  · exact ⟨1, 1, fun _ => .inl rfl, fun _ => .inl rfl, fun _ b => hβ.elim b⟩
  refine ⟨fun a => s a b₀, fun b => s a₀ b₀ * s a₀ b, fun a => h1 a b₀, fun b => ?_,
    fun a b => ?_⟩
  · rcases h1 a₀ b₀ with h2 | h2 <;> rcases h1 a₀ b with h3 | h3 <;> simp [h2, h3]
  · have h2 : s a₀ b₀ * s a₀ b₀ = 1 := by rcases h1 a₀ b₀ with h2 | h2 <;> simp [h2]
    calc s a b = s a b * s a₀ b₀ * s a₀ b₀ := by rw [mul_assoc, h2, mul_one]
      _ = _ := by rw [h a a₀ b b₀]; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {κ κ' : Type*} {X : κ → κ' → Type*} [∀ a b, TopologicalSpace (X a b)]
  [∀ a b, ChartedSpace H (X a b)] [∀ a b, IsManifold I ∞ (X a b)] [∀ a b, MeasurableSpace (X a b)]
  [∀ a b, BorelSpace (X a b)] [∀ a b, BoundarylessManifold I (X a b)]
  [∀ a b, SigmaCompactSpace (X a b)] [∀ a b, T2Space (X a b)]
  {G : Type*} [Group G] [∀ a b, MulAction G (X a b)] {q : G → ℍ[ℝ]}
  {l : ∀ a b b', OpenPartialHomeomorph (X a b) (X a b')}
  {r : ∀ a a' b, OpenPartialHomeomorph (X a b) (X a' b)} {δ : ℝ} {φ ψ : ∀ a b, X a b → ℝ}
  {η c : ℝ}

section General

variable {ι : Type*} [Fintype ι] {e : ∀ a b, ι → (x : X a b) → TangentSpace I x}
  {he : ∀ a b, IsLocalFrameOn I E ∞ (e a b) univ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {ρ : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {τ : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}
  {T B : ∀ a b, TwistedJets ρ V₀ (he a b) →L[ℝ] TwistedLp τ W₀ 2 (frameVolume (e a b))}
  {σ : (ι → V) →L[ℝ] W} {S : ∀ a b, X a b → V →L[ℝ] V} {S' : ∀ a b, X a b → W →L[ℝ] W}

/-- **The exchange of halves is complex linear** for complex structures `S` and `S'` on the values
which agree on the halves. -/
theorem exists_isComplexIso_exchange (h : IsExchange G e l r δ φ ψ)
    (ht : ∀ a b, IsTwist (e a b) q) (hS : ∀ a b, IsBoundedField (e a b) (S a b))
    (hSρ : ∀ a b, IsTwistedField (S a b) ρ V₀ ρ V₀)
    (hSl : ∀ a b b' x, φ a b x ≠ 0 → S a b' (l a b b' x) = S a b x)
    (hSr : ∀ a a' b x, ψ a b x ≠ 0 → S a' b (r a a' b x) = S a b x)
    (hS' : ∀ a b, MemLp (S' a b) ∞ (frameVolume (e a b)))
    (hSτ : ∀ a b, IsTwistedField (S' a b) τ W₀ τ W₀)
    (hSl' : ∀ a b b' x, φ a b x ≠ 0 → S' a b' (l a b b' x) = S' a b x)
    (hSr' : ∀ a a' b x, ψ a b x ≠ 0 → S' a' b (r a a' b x) = S' a b x)
    (hT : ∀ a b, HasSymbol (T a b) σ (B a b))
    (hl : ∀ a b b', CommutesUpTo (l a b b') (φ a b) (B a b') (B a b) η)
    (hr : ∀ a a' b, CommutesUpTo (r a a' b) (ψ a b) (B a' b) (B a b) η) (hη : 0 ≤ η)
    (a a' : κ) (b b' : κ') :
    ∃ (C : TwistedJets ρ V₀ (he a b) × TwistedJets ρ V₀ (he a' b') →L[ℝ]
        TwistedJets ρ V₀ (he a b') × TwistedJets ρ V₀ (he a' b))
      (D : TwistedLp τ W₀ 2 (frameVolume (e a b)) × TwistedLp τ W₀ 2 (frameVolume (e a' b')) →L[ℝ]
        TwistedLp τ W₀ 2 (frameVolume (e a b')) × TwistedLp τ W₀ 2 (frameVolume (e a' b))),
      IsComplexIso ((twistedJetMul (he a b) (ht a b) (hS a b) (hSρ a b)).prodMap
          (twistedJetMul (he a' b') (ht a' b') (hS a' b') (hSρ a' b')))
        ((twistedJetMul (he a b') (ht a b') (hS a b') (hSρ a b')).prodMap
          (twistedJetMul (he a' b) (ht a' b) (hS a' b) (hSρ a' b))) C ∧
      IsComplexIso ((twistedField _ _ (hS' a b) (hSτ a b)).prodMap
          (twistedField _ _ (hS' a' b') (hSτ a' b')))
        ((twistedField _ _ (hS' a b') (hSτ a b')).prodMap
          (twistedField _ _ (hS' a' b) (hSτ a' b))) D ∧
      (∀ J, IsExchanged e l r φ ψ 1 (fun x => (J.1.1.1 x).1) (fun x => (J.2.1.1 x).1)
        (fun x => ((C J).1.1.1 x).1) fun x => ((C J).2.1.1 x).1) ∧ (∀ F, ‖F‖ ≤ 2 * ‖D F‖) ∧
      ‖((T a b').prodMap (T a' b)) ∘L C - D ∘L ((T a b).prodMap (T a' b'))‖ ≤
        2 * (‖σ‖ * δ + η) := by
  obtain ⟨C, D, hC, hD, hCv, hDv, hDn, hCD⟩ := exists_exchange h ht hT hl hr hη a a' b b'
  refine ⟨C, D, ⟨hC, ?_⟩, ⟨hD, ?_⟩, hCv, hDn, hCD⟩
  · set J := fun a b => twistedJetMul (he a b) (ht a b) (hS a b) (hSρ a b)
    have hJv : ∀ a b u, (fun x => ((J a b u).1.1 x).1) =ᵐ[frameVolume (e a b)] fun x =>
        S a b x (u.1.1 x).1 := fun a b u => by
      filter_upwards [coeFn_twistedJetMul (he a b) (ht a b) (hS a b) (hSρ a b) u] with x hx
      exact congrArg Prod.fst hx
    refine ContinuousLinearMap.ext fun u => ?_
    have h1 := IsExchanged.congr h (hJv a b u.1) (hJv a' b' u.2) (hCv (J a b u.1, J a' b' u.2))
    have h2 := (hCv u).map (S := fun a b x => (S a b x).toLinearMap)
      (fun a b b' x hx => by rw [hSl a b b' x hx]) fun a a' b x hx => by rw [hSr a a' b x hx]
    exact Prod.ext (TwistedJets.ext_value ((h1.1.trans h2.1.symm).trans (hJv a b' _).symm))
      (TwistedJets.ext_value ((h1.2.trans h2.2.symm).trans (hJv a' b _).symm))
  · set J' := fun a b => twistedField _ _ (hS' a b) (hSτ a b)
    have hJv' : ∀ a b f, (J' a b f).1 =ᵐ[frameVolume (e a b)] fun x => S' a b x (f.1 x) :=
      fun a b f => coeFn_twistedField _ _ f
    refine ContinuousLinearMap.ext fun f => ?_
    have h1 := IsExchanged.congr h (hJv' a b f.1) (hJv' a' b' f.2) (hDv (J' a b f.1, J' a' b' f.2))
    have h2 := (hDv f).map (S := fun a b x => (S' a b x).toLinearMap)
      (fun a b b' x hx => by rw [hSl' a b b' x hx]) fun a a' b x hx => by rw [hSr' a a' b x hx]
    exact Prod.ext (Subtype.ext (Lp.ext ((h1.1.trans h2.1.symm).trans (hJv' a b' _).symm)))
      (Subtype.ext (Lp.ext ((h1.2.trans h2.2.symm).trans (hJv' a' b _).symm)))

/-- **Exchange of signs.**  The signs of operators on manifolds with long necks which agree on the
halves, for complex structures `S` and `S'` on the values. -/
theorem complexSign_mul_of_isExchange (h : IsExchange G e l r δ φ ψ)
    (ht : ∀ a b, IsTwist (e a b) q) (hS : ∀ a b, IsBoundedField (e a b) (S a b))
    (hSρ : ∀ a b, IsTwistedField (S a b) ρ V₀ ρ V₀) (hSS : ∀ a b x v, S a b x (S a b x v) = -v)
    (hSl : ∀ a b b' x, φ a b x ≠ 0 → S a b' (l a b b' x) = S a b x)
    (hSr : ∀ a a' b x, ψ a b x ≠ 0 → S a' b (r a a' b x) = S a b x)
    (hS' : ∀ a b, MemLp (S' a b) ∞ (frameVolume (e a b)))
    (hSτ : ∀ a b, IsTwistedField (S' a b) τ W₀ τ W₀) (hSS' : ∀ a b x v, S' a b x (S' a b x v) = -v)
    (hSl' : ∀ a b b' x, φ a b x ≠ 0 → S' a b' (l a b b' x) = S' a b x)
    (hSr' : ∀ a a' b x, ψ a b x ≠ 0 → S' a' b (r a a' b x) = S' a b x)
    (hT : ∀ a b, HasSymbol (T a b) σ (B a b))
    (hl : ∀ a b b', CommutesUpTo (l a b b') (φ a b) (B a b') (B a b) η)
    (hr : ∀ a a' b, CommutesUpTo (r a a' b) (ψ a b) (B a' b) (B a b) η) (hη : 0 ≤ η)
    (hinv : ∀ a b, (T a b).IsInvertible)
    (hcx : ∀ a b, IsAlmostComplex (twistedJetMul (he a b) (ht a b) (hS a b) (hSρ a b))
      (twistedField _ _ (hS' a b) (hSτ a b)) (T a b))
    (hc : ∀ a b J, c * ‖J‖ ≤ ‖T a b J‖) (hlt : 4 * (‖σ‖ * δ + η) < c) (a a' : κ) (b b' : κ') :
    complexSign (twistedJetMul (he a b) (ht a b) (hS a b) (hSρ a b))
          (twistedField _ _ (hS' a b) (hSτ a b)) (T a b) *
        complexSign (twistedJetMul (he a' b') (ht a' b') (hS a' b') (hSρ a' b'))
          (twistedField _ _ (hS' a' b') (hSτ a' b')) (T a' b') =
      complexSign (twistedJetMul (he a b') (ht a b') (hS a b') (hSρ a b'))
          (twistedField _ _ (hS' a b') (hSτ a b')) (T a b') *
        complexSign (twistedJetMul (he a' b) (ht a' b) (hS a' b) (hSρ a' b))
          (twistedField _ _ (hS' a' b) (hSτ a' b)) (T a' b) := by
  obtain ⟨C, D, hC, hD, -, hDn, hCD⟩ := exists_isComplexIso_exchange h ht hS hSρ hSl hSr hS' hSτ
    hSl' hSr' hT hl hr hη a a' b b'
  have hJ := fun a b => twistedJetMul_comp_self (he a b) (ht a b) (hS a b) (hSρ a b) (hSS a b)
  have hJ' := fun a b => twistedField_comp_self (hS' a b) (hSτ a b) (hSS' a b)
  rw [← complexSign_prodMap (hJ a b) (hJ' a b) (hJ a' b') (hJ' a' b') (hinv a b) (hcx a b)
      (hinv a' b') (hcx a' b'),
    ← complexSign_prodMap (hJ a b') (hJ' a b') (hJ a' b) (hJ' a' b) (hinv a b') (hcx a b')
      (hinv a' b) (hcx a' b)]
  have hK : 0 ≤ ‖σ‖ * δ + η :=
    add_nonneg (mul_nonneg (norm_nonneg σ) (h.left a b b').cutoff.nonneg) hη
  refine (complexSign_eq_of_norm_comp_sub_lt (prodMap_comp_self (hJ a b) (hJ a' b'))
    (prodMap_comp_self (hJ' a b) (hJ' a' b')) (prodMap_comp_self (hJ a b') (hJ a' b))
    (prodMap_comp_self (hJ' a b') (hJ' a' b)) hC hD ((hinv a b).prodMap (hinv a' b'))
    ((hcx a b).prodMap (hcx a' b')) ((hinv a b').prodMap (hinv a' b))
    ((hcx a b').prodMap (hcx a' b)) (c := c / 2) (fun u => ?_) (hCD.trans_lt (by linarith))).symm
  have h1 : c * ‖u‖ ≤ ‖((T a b).prodMap (T a' b')) u‖ := by
    rw [Prod.norm_def u, mul_max_of_nonneg _ _ (by linarith)]
    exact max_le_max (hc a b u.1) (hc a' b' u.2)
  linarith [hDn (((T a b).prodMap (T a' b')) u)]

end General

variable {e : ∀ a b, Fin 4 → (x : X a b) → TangentSpace I x}
  {he : ∀ a b, IsLocalFrameOn I E ∞ (e a b) univ} {s : ∀ a b, X a b → ℍ[ℝ]}
  {T B : ∀ a b, TwistedJets (twistForm q) imaginaryForms (he a b) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a b))}
  {σ : (Fin 4 → FormSpace) →L[ℝ] FormSpace}

/-- **Exchange of signs** for operators on twisted forms. -/
theorem complexSign_mul_of_isComplexField (h : IsExchange G e l r δ φ ψ)
    (ht : ∀ a b, IsTwist (e a b) q) (hs : ∀ a b, IsComplexField (he a b) G (s a b))
    (hsl : ∀ a b b' x, φ a b x ≠ 0 → s a b' (l a b b' x) = s a b x)
    (hsr : ∀ a a' b x, ψ a b x ≠ 0 → s a' b (r a a' b x) = s a b x)
    (hT : ∀ a b, HasSymbol (T a b) σ (B a b))
    (hl : ∀ a b b', CommutesUpTo (l a b b') (φ a b) (B a b') (B a b) η)
    (hr : ∀ a a' b, CommutesUpTo (r a a' b) (ψ a b) (B a' b) (B a b) η) (hη : 0 ≤ η)
    (hinv : ∀ a b, (T a b).IsInvertible)
    (hcx : ∀ a b, IsAlmostComplex (leftJets (ht a b) (hs a b)) (leftLp q (hs a b)) (T a b))
    (hc : ∀ a b J, c * ‖J‖ ≤ ‖T a b J‖) (hlt : 4 * (‖σ‖ * δ + η) < c) (a a' : κ) (b b' : κ') :
    complexSign (leftJets (ht a b) (hs a b)) (leftLp q (hs a b)) (T a b) *
        complexSign (leftJets (ht a' b') (hs a' b')) (leftLp q (hs a' b')) (T a' b') =
      complexSign (leftJets (ht a b') (hs a b')) (leftLp q (hs a b')) (T a b') *
        complexSign (leftJets (ht a' b) (hs a' b)) (leftLp q (hs a' b)) (T a' b) :=
  complexSign_mul_of_isExchange h ht (fun a b => (hs a b).isBoundedField)
    (fun a b => (hs a b).isTwistedField q) (fun a b => (hs a b).formLeft_formLeft)
    (fun a b b' x hx => by rw [hsl a b b' x hx]) (fun a a' b x hx => by rw [hsr a a' b x hx])
    (fun a b => (hs a b).isBoundedField.memLp_top) (fun a b => (hs a b).isTwistedField q)
    (fun a b => (hs a b).formLeft_formLeft) (fun a b b' x hx => by rw [hsl a b b' x hx])
    (fun a a' b x hx => by rw [hsr a a' b x hx]) hT hl hr hη hinv hcx hc hlt a a' b b'

end FurtherProofs.PropertyP
