import Canon.Lemmas.DAHA.GenusTwo.MacdonaldUnique
import Canon.Lemmas.DAHA.GenusTwo.TwistFamily
import Canon.Lemmas.GenusTwoDAHA.EigenFamily

/-!
# Twists and Pieri families of the genus two spherical DAHA

The proofs about the genus two spherical DAHA work with families of vectors indexed by the
excesses `(x, y, z)` of an admissible triple `(y + z, x + z, x + y)`, rescaled so that the three
Pieri rules become short, and with six explicit automorphisms `loopTwist` of the algebra. Both are
compared here with the notions of the source, for generic parameters.

## Main results

* `isMacdonaldFamily_iff`: the genus two Macdonald polynomials are the Pieri family of
  `x + x⁻¹` in the three variables with value one at the excesses zero, after each member is
  multiplied by the factors of its three labels, and zero off the admissible triples.
* `isTwistFamily_iff`: the automorphisms `loopTwist` are the only twist automorphisms.
-/

noncomputable section

open GenusTwoDAHA

namespace Published3.Links.GenusTwoDAHA

variable {K : Type*} [Field K] {u w : Kˣ}

/-- The values on the variables and on the three shifts determine `b_{ij}`. -/
theorem eq_of_isBAutomorphism {k : Fin 3}
    {β β' : qDifferenceOperators K (u ^ 2) ≃ₐ[K] qDifferenceOperators K (u ^ 2)}
    (h : IsBAutomorphism u k β) (h' : IsBAutomorphism u k β') : β = β' := by
  let sh : Multiplicative (Fin 3 → ℤ) →* qDifferenceOperators K (u ^ 2) :=
    { toFun := fun e =>
        ⟨(qShift (u ^ 2) e.toAdd).toLinearMap, Algebra.subset_adjoin (.inl ⟨_, rfl⟩)⟩
      map_one' := Subtype.ext (LinearMap.ext fun v => by
        have : qShift (u ^ 2) (0 : Fin 3 → ℤ) = AlgEquiv.refl :=
          ratFun_algEquiv_ext fun i => by simp [qShift_X]
        simp [this])
      map_mul' := fun e f => Subtype.ext (LinearMap.ext fun v => by simp [← qShift_trans]) }
  have hs : Subgroup.closure (Set.range fun i : Fin 3 =>
      Multiplicative.ofAdd (Pi.single i 1 : Fin 3 → ℤ)) = ⊤ := by
    refine eq_top_iff.2 fun e _ => ?_
    have he : e = ∏ i, Multiplicative.ofAdd (Pi.single i 1 : Fin 3 → ℤ) ^ e.toAdd i := by
      refine Multiplicative.toAdd.injective (funext fun j => ?_)
      simp [toAdd_prod, Finset.sum_apply, Pi.single_apply]
    rw [he]
    exact prod_mem fun i _ => zpow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _
  have key := MonoidHom.eq_of_eqOn_dense hs (f := (β : _ →* qDifferenceOperators K (u ^ 2)).comp sh)
    (g := (β' : _ →* qDifferenceOperators K (u ^ 2)).comp sh) (by
      rintro _ ⟨i, rfl⟩
      exact Subtype.ext ((h.2 i _ rfl).trans (h'.2 i _ rfl).symm))
  have hext : (β : qDifferenceOperators K (u ^ 2) →ₐ[K] qDifferenceOperators K (u ^ 2)) = β' := by
    refine AlgHom.adjoin_ext fun d hd => ?_
    rcases hd with ⟨e, rfl⟩ | ⟨c, rfl⟩
    · exact DFunLike.congr_fun key (Multiplicative.ofAdd e)
    · exact (h.1 c _ rfl).trans (h'.1 c _ rfl).symm
  exact AlgEquiv.coe_toAlgHom_injective hext

/-- The knot operators are q-difference operators. -/
theorem knotOperator_mem (l : Loop) : knotOperator u w l ∈ qDifferenceOperators K (u ^ 2) := by
  have hm : ∀ f, Algebra.lmul K (RatFun K) f ∈ qDifferenceOperators K (u ^ 2) := fun f =>
    Algebra.subset_adjoin (.inr ⟨f, rfl⟩)
  cases l with
  | B k => exact hm _
  | A k => exact sum_mem fun a _ => sum_mem fun b _ =>
      mul_mem (hm _) (Algebra.subset_adjoin (.inl ⟨_, rfl⟩))

/-- Every element of the spherical DAHA is the restriction of a q-difference operator. -/
theorem exists_isRestriction (a : sphericalDAHA u w) : ∃ d : qDifferenceOperators K (u ^ 2),
    IsRestriction (a : Module.End K (symmetricPolynomials K)) d := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem f hf => exact ⟨⟨_, knotOperator_mem hf.choose⟩, hf.choose_spec⟩
  | algebraMap r => exact ⟨algebraMap K _ r, fun v => by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add f g _ _ hf hg =>
    obtain ⟨⟨d, hd⟩, e, he⟩ := And.intro hf hg
    exact ⟨d + e, fun v => by simp [hd v, he v]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨⟨d, hd⟩, e, he⟩ := And.intro hf hg
    exact ⟨d * e, fun v => by simp [hd (g v), he v]⟩

/-- Two Pieri families for the same elements that agree at the excesses zero agree at all
non-negative excesses. -/
theorem eq_of_isPieriFamily {s t : K} (h : IsGeneric s t) {F : Type*} [CommRing F] [Algebra K F]
    {p₁ p₂ p₃ : F} {G G' : ℤ → ℤ → ℤ → F} (hG : IsPieriFamily s t p₁ p₂ p₃ G)
    (hG' : IsPieriFamily s t p₁ p₂ p₃ G') (h0 : G 0 0 0 = G' 0 0 0) {x y z : ℤ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) : G x y z = G' x y z := by
  suffices ∀ n : ℕ, ∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = n → G x y z = G' x y z from
    this (x + y + z).toNat x y z hx hy hz (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hx hy hz hn
  have low : ∀ a b d : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ d → a + b + d < x + y + z → G a b d = G' a b d :=
    fun a b d ha hb hd hlt => ih (a + b + d).toNat (by omega) a b d ha hb hd (by omega)
  rcases hz.lt_or_eq with hz | rfl
  · obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by ring⟩
    refine eq_of_pieriSum_eq (h.raiseCoeff_ne_zero hx hy (by omega)) ?_ ?_ ?_ ?_
    · exact (hG.three x y c hx hy (by omega)).symm.trans
        ((congrArg (p₃ * ·) (low x y c hx hy (by omega) (by omega))).trans
          (hG'.three x y c hx hy (by omega)))
    all_goals exact fun _ => low _ _ _ (by omega) (by omega) (by omega) (by omega)
  rcases hy.lt_or_eq with hy | rfl
  · obtain ⟨c, rfl⟩ : ∃ c, y = c + 1 := ⟨y - 1, by ring⟩
    refine eq_of_pieriSum_eq (G := fun a b c => G a c b) (G' := fun a b c => G' a c b)
      (h.raiseCoeff_ne_zero hx le_rfl (c := c) (by omega)) ?_ ?_ ?_ ?_
    · exact (hG.two x c 0 hx (by omega) le_rfl).symm.trans
        ((congrArg (p₂ * ·) (low x c 0 hx (by omega) le_rfl (by omega))).trans
          (hG'.two x c 0 hx (by omega) le_rfl))
    all_goals exact fun _ => low _ _ _ (by omega) (by omega) (by omega) (by omega)
  rcases hx.lt_or_eq with hx | rfl
  · obtain ⟨c, rfl⟩ : ∃ c, x = c + 1 := ⟨x - 1, by ring⟩
    refine eq_of_pieriSum_eq (G := fun a b c => G c a b) (G' := fun a b c => G' c a b)
      (h.raiseCoeff_ne_zero le_rfl le_rfl (c := c) (by omega)) ?_ ?_ ?_ ?_
    · exact (hG.one c 0 0 (by omega) le_rfl le_rfl).symm.trans
        ((congrArg (p₁ * ·) (low c 0 0 (by omega) le_rfl le_rfl (by omega))).trans
          (hG'.one c 0 0 (by omega) le_rfl le_rfl))
    all_goals exact fun _ => low _ _ _ (by omega) (by omega) (by omega) (by omega)
  exact h0

variable [CharZero K]

/-- For generic parameters, a family of rational functions indexed by triples of integers is a
family of **genus two Macdonald polynomials** if and only if it is zero off the admissible triples
and there is a **Pieri family** for the elements `x + x⁻¹` in the three variables, one at the
excesses zero, whose member of excesses `(x, y, z)`, multiplied by the factors of the three labels
`y + z`, `x + z` and `x + y`, is the member of the triple of these labels. -/
theorem isMacdonaldFamily_iff (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (Ψ : (Fin 3 → ℤ) → RatFun K) :
    IsMacdonaldFamily u w Ψ ↔ (∀ j, ¬ IsAdmissible j → Ψ j = 0) ∧
      ∃ G : ℤ → ℤ → ℤ → RatFun K, IsPieriFamily ((u : K) ^ 2) ((w : K) ^ 2)
          (X 0 + (X 0)⁻¹) (X 1 + (X 1)⁻¹) (X 2 + (X 2)⁻¹) G ∧ G 0 0 0 = 1 ∧
        ∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z → Ψ ![y + z, x + z, x + y] =
          (labelFactor u w (y + z) * labelFactor u w (x + z) * labelFactor u w (x + y)) •
            G x y z := by
  have hm := isMacdonaldFamily_macdonaldElement h h₂
  have he : ∀ x y z : ℤ, (macdonaldElement u w ![y + z, x + z, x + y] : RatFun K) =
      (labelFactor u w (y + z) * labelFactor u w (x + z) * labelFactor u w (x + y)) •
        eigenVector u w x y z := fun x y z => by rw [macdonaldElement_eq u w rfl rfl rfl]; rfl
  constructor
  · intro hΨ
    obtain rfl := hΨ.unique hm
    exact ⟨hm.1, eigenVector u w, isPieriFamily_eigenVector h, eigenVector_zero u w,
      fun x y z _ _ _ => he x y z⟩
  · rintro ⟨h0, G, hG, hG0, hΨ⟩
    convert hm using 1
    funext j
    by_cases hj : IsAdmissible j
    · obtain ⟨x, y, z, hx, hy, hz, e₀, e₁, e₂⟩ := exists_excess hj
      obtain rfl : j = ![y + z, x + z, x + y] := funext fun i => by fin_cases i <;> simp [*]
      rw [hΨ x y z hx hy hz, he, eq_of_isPieriFamily h hG (isPieriFamily_eigenVector h)
        (hG0.trans (eigenVector_zero u w).symm) hx hy hz]
    · exact (h0 j hj).trans (hm.1 j hj).symm

/-- For generic parameters, a family of automorphisms of the genus two spherical DAHA consists of
the **twist automorphisms** if and only if it is `loopTwist`. -/
theorem isTwistFamily_iff (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0)
    (τ : Loop → (sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w)) :
    IsTwistFamily u w τ ↔ τ = loopTwist h := by
  refine ⟨fun ⟨⟨Ψ, hA⟩, hB⟩ => ?_, fun e => e ▸ isTwistFamily_loopTwist h h₂⟩
  refine funext fun l => AlgEquiv.ext fun a => Subtype.ext ?_
  cases l with
  | A k =>
    obtain ⟨α, hα, hτ⟩ := hA k
    rw [hτ a, hα.unique (isAAutomorphism_gaussianConj h h₂ k)]
    rfl
  | B k =>
    obtain ⟨β, hβ, hτ⟩ := hB k
    obtain ⟨d, hd⟩ := exists_isRestriction a
    rw [eq_of_isBAutomorphism hβ (isBAutomorphism_gaugeAutomorphism h k)] at hτ
    exact LinearMap.ext fun v =>
      Subtype.ext ((hτ a d hd v).trans (isRestriction_twistB h k a d hd v).symm)

end Published3.Links.GenusTwoDAHA
