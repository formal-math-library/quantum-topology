import Canon.Lemmas.FurtherTheorems.IndexFour.InvarianceDihedral
import Canon.Lemmas.Subfactor.Normalizer.IndexTwo

/-!
# Inclusions of index two as crossed products by an involution

An irreducible inclusion `N ⊆ P` of index two makes `P` the crossed product of `N` by an involution,
and the dual action is an involution `σ` of `P` with fixed points `N`. Two such inclusions
`N ⊆ P ⊆ M` on top of each other give two involutions `σ` and `τ` of `P`: the algebra `N` is the
fixed algebra of `σ` and `M` is the crossed product of `P` by `τ`.

## Main results

* `FurtherTheorems.IndexFour.IsInvolutionProduct.exists_dual`: the dual action.
* `FurtherTheorems.IndexFour.exists_isInvolutionProduct`: index two gives a crossed product.
* `FurtherTheorems.IndexFour.exists_involutions`: two steps of index two.
-/

open VonNeumannAlgebra Subfactor

namespace FurtherTheorems.IndexFour

section Dual

variable {A M : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring M] [StarRing M] [Algebra ℂ M]
  {τ : A ≃⋆ₐ[ℂ] A} {ι : A →⋆ₐ[ℂ] M} {s : M}

/-- The automorphism of a crossed product by an involution is one. -/
theorem IsInvolutionProduct.apply_apply (H : IsInvolutionProduct ι τ s) (x : A) : τ (τ x) = x :=
  H.injective <| by
    rw [← mul_one (ι (τ (τ x))), ← H.mul_self, ← mul_assoc, ← H.mul_apply, mul_assoc, ← H.mul_apply,
      ← mul_assoc, H.mul_self, one_mul]

/-- **The dual automorphism** of a crossed product by an involution changes the sign of the second
part. -/
theorem IsInvolutionProduct.exists_dual (H : IsInvolutionProduct ι τ s) (hs : star s = s) :
    ∃ σ : M ≃⋆ₐ[ℂ] M, ∀ a b, σ (ι a + ι b * s) = ι a - ι b * s := by
  obtain ⟨f, hf⟩ : ∃ f : M → M, ∀ a b, f (ι a + ι b * s) = ι a - ι b * s := by
    choose a b hab using H.exists_add
    refine ⟨fun x => ι (a x) - ι (b x) * s, fun c d => ?_⟩
    obtain ⟨h1, h2⟩ := H.ext (hab (ι c + ι d * s)).symm
    change ι (a _) - ι (b _) * s = _
    rw [h1, h2]
  have hmul : ∀ a b c d, (ι a + ι b * s) * (ι c + ι d * s) =
      ι (a * c + b * τ d) + ι (a * d + b * τ c) * s := fun a b c d => by
    have e1 : ι b * s * ι c = ι (b * τ c) * s := by
      rw [mul_assoc, H.mul_apply, ← mul_assoc, map_mul]
    have e2 : ι b * s * (ι d * s) = ι (b * τ d) := by
      rw [mul_assoc, ← mul_assoc s, H.mul_apply, mul_assoc _ s, H.mul_self, mul_one, map_mul]
    rw [add_mul, mul_add, mul_add, e1, e2, map_add, map_add, add_mul, ← mul_assoc, ← map_mul,
      ← map_mul]
    abel
  have hι : ∀ a, f (ι a) = ι a := fun a => by simpa using hf a 0
  let F : M →⋆ₐ[ℂ] M :=
    { toFun := f
      map_one' := by simpa using hι 1
      map_zero' := by simpa using hι 0
      map_mul' := fun x y => by
        obtain ⟨a, b, rfl⟩ := H.exists_add x
        obtain ⟨c, d, rfl⟩ := H.exists_add y
        rw [hmul, hf, hf, hf, sub_eq_add_neg (ι a), sub_eq_add_neg (ι c), ← neg_mul, ← neg_mul,
          ← map_neg, ← map_neg, hmul, map_neg, neg_mul_neg, mul_neg, neg_mul, ← neg_add, map_neg,
          neg_mul, sub_eq_add_neg]
      map_add' := fun x y => by
        obtain ⟨a, b, rfl⟩ := H.exists_add x
        obtain ⟨c, d, rfl⟩ := H.exists_add y
        have := hf (a + c) (b + d)
        rw [hf, hf, ← add_sub_add_comm, ← map_add, ← add_mul, ← map_add, ← this, map_add, map_add,
          add_mul, add_add_add_comm]
      commutes' := fun c => by
        rw [← AlgHomClass.commutes ι c]
        exact hι _
      map_star' := fun x => by
        obtain ⟨a, b, rfl⟩ := H.exists_add x
        have e : ∀ b, star (ι b * s) = ι (τ (star b)) * s := fun b => by
          rw [star_mul, hs, ← map_star, H.mul_apply]
        rw [hf, star_add, star_sub, e, ← map_star, hf] }
  have hF : ∀ x, F (F x) = x := fun x => by
    obtain ⟨a, b, rfl⟩ := H.exists_add x
    change f (f _) = _
    have := hf a (-b)
    rw [map_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg] at this
    rw [hf, this]
  exact ⟨StarAlgEquiv.ofStarAlgHom F F (StarAlgHom.ext hF) (StarAlgHom.ext hF), hf⟩

end Dual

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- An irreducible inclusion of index two is a crossed product by an involution. -/
theorem exists_isInvolutionProduct (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hirr : IsIrreducible N M) (hidx : jonesIndex N M = 2) :
    ∃ (τ : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) (s : M.toStarSubalgebra),
      IsInvolutionProduct
        (StarSubalgebra.inclusion (show N.toStarSubalgebra ≤ M.toStarSubalgebra from hirr.1)) τ s ∧
      star s = s := by
  obtain ⟨s, hsM, hs, hss, hsN, hadd, huniq⟩ :=
    Normalizer.exists_symmetry_of_jonesIndex_eq_two hN hM hirr hidx
  let F : N.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra :=
    { toFun := fun x => ⟨s * x * s, hsN x x.2⟩
      map_one' := Subtype.ext (by simp [hss])
      map_zero' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by
        change s * (x * y) * s = s * x * s * (s * y * s)
        rw [mul_assoc (s * x), mul_assoc s (y : H →L[ℂ] H), ← mul_assoc s s, hss, one_mul]
        simp only [mul_assoc])
      map_add' := fun x y => Subtype.ext (by
        change s * (x + y) * s = s * x * s + s * y * s
        rw [mul_add, add_mul])
      commutes' := fun c => Subtype.ext (by
        change s * algebraMap ℂ _ c * s = algebraMap ℂ _ c
        rw [← Algebra.commutes, mul_assoc, hss, mul_one])
      map_star' := fun x => Subtype.ext (by
        change s * star (x : H →L[ℂ] H) * s = star (s * x * s)
        rw [star_mul, star_mul, hs, mul_assoc]) }
  have hF : ∀ x, F (F x) = x := fun x => Subtype.ext (by
    change s * (s * x * s) * s = x
    rw [mul_assoc s (x : H →L[ℂ] H), ← mul_assoc s s, hss, one_mul, mul_assoc, hss, mul_one])
  refine ⟨StarAlgEquiv.ofStarAlgHom F F (StarAlgHom.ext hF) (StarAlgHom.ext hF), ⟨s, hsM⟩,
    ⟨Subtype.ext hss, fun x => Subtype.ext ?_, fun z => ?_, fun a b hab => ?_⟩, Subtype.ext hs⟩
  · change s * x = s * x * s * s
    rw [mul_assoc _ s, hss, mul_one]
  · obtain ⟨a, ha, b, hb, hab⟩ := hadd z z.2
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext hab⟩
  · obtain ⟨h1, h2⟩ := huniq a a.2 b b.2 (congrArg Subtype.val hab)
    exact ⟨Subtype.ext h1, Subtype.ext h2⟩

/-- **Two steps of index two.** An irreducible inclusion with a factor in the middle, of index two
on both sides, is the fixed algebra of an outer involution `σ` of this factor in the crossed product
by another outer involution `τ`. -/
theorem exists_involutions {P : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hP : P.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hirr : IsIrreducible N M) (hNP : N ≤ P) (hPM : P ≤ M)
    (h₁ : jonesIndex N P = 2) (h₂ : jonesIndex P M = 2) :
    ∃ (σ τ : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra) (w : P.toStarSubalgebra)
      (s : M.toStarSubalgebra),
      IsInvolutionProduct
        (StarSubalgebra.inclusion (show P.toStarSubalgebra ≤ M.toStarSubalgebra from hPM)) τ s ∧
      star s = s ∧ IsInvolutionPair σ τ w ∧ star w = w ∧
      ∀ x : P.toStarSubalgebra, σ x = x ↔ (x : H →L[ℂ] H) ∈ N := by
  have hNP' : IsIrreducible N P := ⟨hNP, fun x hx hx' => hirr.2 x (hPM hx) hx'⟩
  have hPM' : IsIrreducible P M := ⟨hPM, fun x hx hx' => hirr.2 x hx
    (mem_commutant_iff.2 fun y hy => mem_commutant_iff.1 hx' y (hNP hy))⟩
  obtain ⟨ρ, w, Hw, hw⟩ := exists_isInvolutionProduct hN hP hNP' h₁
  obtain ⟨τ, s, Hs, hs⟩ := exists_isInvolutionProduct hP hM hPM' h₂
  obtain ⟨σ, hσ⟩ := Hw.exists_dual hw
  obtain ⟨ι, hι⟩ : ∃ ι, ι = StarSubalgebra.inclusion
    (show N.toStarSubalgebra ≤ P.toStarSubalgebra from hNP) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = StarSubalgebra.inclusion
    (show P.toStarSubalgebra ≤ M.toStarSubalgebra from hPM) := ⟨_, rfl⟩
  rw [← hι] at Hw hσ
  rw [← hκ] at Hs ⊢
  have hσN : ∀ x, σ (ι x) = ι x := fun x => by
    have := hσ x 0
    rwa [map_zero, zero_mul, add_zero, sub_zero] at this
  have hσw : σ w = -w := by
    have := hσ 0 1
    rwa [map_zero, map_one, one_mul, zero_add, zero_sub] at this
  have h2 : ∀ x : P.toStarSubalgebra, x = -x → x = 0 := fun x hx => by
    have : (2 : ℂ) • x = 0 := by
      rw [two_smul]
      nth_rw 1 [hx]
      exact neg_add_cancel x
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  refine ⟨σ, τ, w, s, Hs, hs, ⟨fun x => ?_, Hs.apply_apply, fun a ha => ?_, fun a ha => ?_,
    by rw [hw, Hw.mul_self], by rw [hw, Hw.mul_self], hσw⟩, hw, fun x => ⟨fun hx => ?_,
    fun hx => ?_⟩⟩
  · obtain ⟨a, b, rfl⟩ := Hw.exists_add x
    have := hσ a (-b)
    rw [map_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg] at this
    rw [hσ, this]
  · obtain ⟨c, hc⟩ := hNP'.2 a a.2 (mem_commutant_iff.2 fun y hy => by
      have := ha (ι ⟨y, hy⟩)
      rw [hσN, hι] at this
      exact congrArg Subtype.val this)
    have hac : a = c • 1 := Subtype.ext hc
    have e := ha w
    rw [hσw, hac, mul_smul_comm, mul_one, mul_neg, smul_mul_assoc, one_mul] at e
    rw [hac, ← Hw.mul_self, ← smul_mul_assoc, h2 _ e, zero_mul]
  · obtain ⟨c, hc⟩ := hPM'.2 (κ a * s : M.toStarSubalgebra) (κ a * s).2
      (mem_commutant_iff.2 fun y hy => by
        have e : κ ⟨y, hy⟩ * (κ a * s) = κ a * s * κ ⟨y, hy⟩ := by
          rw [mul_assoc, Hs.mul_apply, ← mul_assoc, ← mul_assoc, ← map_mul, ha, map_mul]
        rw [hκ] at e ⊢
        exact congrArg Subtype.val e)
    have hc' : κ a * s = c • 1 := Subtype.ext hc
    refine (Hs.eq_zero (-(c • 1)) a ?_).2
    rw [hc', map_neg, map_smul, map_one, neg_add_cancel]
  · obtain ⟨a, b, rfl⟩ := Hw.exists_add x
    have e : b = 0 := by
      have e1 := hx.symm.trans (hσ a b)
      rw [sub_eq_add_neg, add_right_inj] at e1
      exact (Hw.eq_zero 0 b (by rw [map_zero, zero_add, h2 _ e1])).2
    rw [e, map_zero, zero_mul, add_zero, hι]
    exact a.2
  · have := hσN ⟨x, hx⟩
    rwa [hι] at this

end FurtherTheorems.IndexFour
