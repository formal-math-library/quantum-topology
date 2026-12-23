import Canon.Lemmas.KhovanovRozansky.LabelEdge

/-!
# The scalar of an edge of the cube of resolutions in the label model

Two adjacent resolutions of a diagram differ by a merge or a split of circles at one crossing.
In the label model of a resolution the polynomials in the variables of the points act on the
labellings of its circles, and the kernel of the model is an ideal. A homogeneous polynomial
that carries the kernel of one resolution into the kernel of the next, of the degree of the edge
map, acts as a non-zero rational multiple of the edge map of the Khovanov cube: for a merge it
is a constant, for a split it is a multiple of `η p * x_p + η q * x_q` modulo the kernel.
-/

namespace KhovanovRozansky

open MvPolynomial KhovanovB.CubeCommutes MatrixFactorization

variable {ι E A B : Type} [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B]

/-- Let `f`, `g` be the circle maps of two adjacent resolutions, which merge or split at the
points `p = k y`, `q = k y'`, and let `I`, `I'` be the kernels of their label models on the
polynomials in the variables `k`.  A homogeneous polynomial `r` outside `I'` that carries `I`
into `I'`, of degree `0` for a merge and `2` for a split, acts as a non-zero rational multiple
of the edge map of the Khovanov cube: if `b - r * a` lies in `I'`, the coefficients of `b` in
the model of `g` are `α` times the image of the coefficients of `a` in the model of `f`, also
after multiplication of both by any polynomial `Q` in the variables of all points. -/
theorem exists_edge_scalar {f : E → A} {g : E → B} {p q : E} (hms : MergeOrSplit f g p q)
    (hg : Function.Surjective g) (η : E → ℚ) (hη : ∀ e, η e * η e = 1)
    (k : ι → E) (y y' : ι) (hy : p = k y) (hy' : q = k y')
    (I I' : Ideal (MvPolynomial ι ℚ))
    (hI : ∀ P, P ∈ I ↔ labelCoeff (labelHom f η (rename k P)) = 0)
    (hI' : ∀ P, P ∈ I' ↔ labelCoeff (labelHom g η (rename k P)) = 0)
    (r : MvPolynomial ι ℚ) (δ : ℤ) (hr : HasDegree r δ)
    (hδ : (f p ≠ f q → δ = 0) ∧ (f p = f q → δ = 2))
    (hrI' : r ∉ I') (hII' : ∀ a ∈ I, a * r ∈ I') :
    ∃ α : ℚ, α ≠ 0 ∧ ∀ (a b : MvPolynomial ι ℚ) (Q : MvPolynomial E ℚ), b - r * a ∈ I' →
      ∀ ℓ' : B → Bool, labelCoeff (labelHom g η (rename k b * Q)) ℓ' =
        α * ∑ ℓ : A → Bool, labelCoeff (labelHom f η (rename k a * Q)) ℓ *
          (edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' : ℚ) := by
  -- modulo the kernel of the model of `g`, the polynomial `b` may be replaced by `r * a`
  have hcommon : ∀ (a b : MvPolynomial ι ℚ) (Q : MvPolynomial E ℚ), b - r * a ∈ I' →
      labelCoeff (labelHom g η (rename k b * Q)) =
        labelCoeff (labelHom g η (rename k r * (rename k a * Q))) := by
    intro a b Q hab
    have h1 := labelCoeff_labelHom_mul_eq_zero g η _ Q ((hI' _).mp hab)
    have h2 : rename k (b - r * a) * Q = rename k b * Q - rename k r * (rename k a * Q) := by
      rw [map_sub, map_mul]
      ring
    rw [h2, map_sub, map_sub, sub_eq_zero] at h1
    exact h1
  by_cases he : f p = f q
  · -- a split: `r` is a multiple of `η p * x_p + η q * x_q` modulo the kernel
    have hsplit : Refines g f p q := hms.split he
    have hδ2 : δ = 2 := hδ.2 he
    subst hδ2
    have hren : rename k (C (η p) * X y - C (η q) * X y') = C (η p) * X p - C (η q) * X q := by
      rw [map_sub, map_mul, map_mul, rename_C, rename_C, rename_X, rename_X, ← hy, ← hy']
    have ha₀ : C (η p) * X y - C (η q) * X y' ∈ I := by
      rw [hI, hren, map_sub, map_mul, map_mul, labelHom_C, labelHom_C, labelHom_X, labelHom_X,
        ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, hη, hη, he, sub_self, map_zero]
    have hmul :
        labelCoeff (labelHom g η ((C (η p) * X p - C (η q) * X q) * rename k r)) = 0 := by
      have h := (hI' _).mp (hII' _ ha₀)
      have h3 : rename k ((C (η p) * X y - C (η q) * X y') * r) =
          (C (η p) * X p - C (η q) * X q) * rename k r := by
        rw [map_mul, hren]
      rwa [h3] at h
    obtain ⟨α, hα⟩ := exists_labelCoeff_labelHom_sub_eq_zero hsplit.1 η (hη p) (hη q)
      (rename k r) (hr.rename k) hmul
    refine ⟨α, ?_, fun a b Q hab ℓ' => ?_⟩
    · rintro rfl
      apply hrI'
      rw [hI']
      rwa [C_0, zero_mul, sub_zero] at hα
    · rw [hcommon a b Q hab,
        ← labelCoeff_labelHom_split hsplit hg η (hη p) (hη q) (rename k a * Q) ℓ',
        ← labelCoeff_labelHom_C_mul]
      have h1 := labelCoeff_labelHom_mul_eq_zero g η _ (rename k a * Q) hα
      have h2 : (rename k r - C α * (C (η p) * X p + C (η q) * X q)) * (rename k a * Q) =
          rename k r * (rename k a * Q) -
            C α * ((C (η p) * X p + C (η q) * X q) * (rename k a * Q)) := by
        ring
      rw [h2, map_sub, map_sub, sub_eq_zero] at h1
      rw [h1]
  · -- a merge: `r` is a constant
    have hmerge : Refines f g p q := hms.merge he
    have hδ0 : δ = 0 := hδ.1 he
    subst hδ0
    obtain ⟨α, hα⟩ := exists_eq_C_of_hasDegree_zero (rename k r) (hr.rename k)
    refine ⟨α, ?_, fun a b Q hab ℓ' => ?_⟩
    · rintro rfl
      apply hrI'
      rw [hI', hα, C_0, map_zero, map_zero]
    · rw [hcommon a b Q hab, hα, labelCoeff_labelHom_C_mul,
        labelCoeff_labelHom_merge hmerge hg η (rename k a * Q) ℓ']

end KhovanovRozansky
