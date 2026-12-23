/-
The universal R-matrix of the opposite coproduct and of a coproduct twisted by a Cartan element.
-/
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.Transport
import Canon.Lemmas.Hadic.Bicharacter
import Canon.Lemmas.Hadic.MiddleLeg

/-!
# Opposite coproducts and Cartan twists of a universal R-matrix

Let `A` be an algebra over `k⟦X⟧` with a coproduct `Δ : A → A ⊗̂ A` and a universal R-matrix `R`.

* `Hadic.IsUniversalRMatrix.op`: the flip `R₂₁` is a universal R-matrix for the
  opposite coproduct `Δᵒᵖ`.
* `Hadic.IsUniversalRMatrix.cartanTwist`: let `J = exp (s h κ)` for a symmetric combination `κ`
  of tensors `a ⊗̂ b` of pairwise commuting primitive elements, and let `Δ'` be a second
  coproduct with `J Δ'(x) = Δ(x) J`.  Then `J⁻¹ R J` is a universal R-matrix for `Δ'`.  For a
  quantum group this passes between the two coproducts that the Cartan factor of the universal
  R-matrix conjugates into each other.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k]

section Flip

variable {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- The flip carries `1 ⊗̂ b` to `b ⊗̂ 1`. -/
theorem completedTensorComm_comp_inr :
    (completedTensorComm k A B).comp (inr k A B) = inl k B A :=
  AlgHom.ext fun b => by
    rw [AlgHom.comp_apply, inr_apply, completedTensorComm_tmul, inl_apply]

/-- The flip carries `a ⊗̂ 1` to `1 ⊗̂ a`. -/
theorem completedTensorComm_comp_inl :
    (completedTensorComm k A B).comp (inl k A B) = inr k B A :=
  AlgHom.ext fun a => by
    rw [AlgHom.comp_apply, inl_apply, completedTensorComm_tmul, inr_apply]

end Flip

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The flip `R₂₁` of a universal R-matrix satisfies `(Δ ⊗̂ id)(R₂₁) = (R₂₁)₂₃ (R₂₁)₁₃`. -/
theorem IsUniversalRMatrix.comul_fst_comm {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {R : completedTensor k A A} (h : IsUniversalRMatrix k Δ R) :
    completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (completedTensorComm k A A R) =
      completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) (completedTensorComm k A A R) *
        completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) (completedTensorComm k A A R) :=
  have n : ∀ g : A →ₐ[k⟦X⟧] completedTensor k A A,
      completedTensorComm k A (completedTensor k A A)
          (completedTensorMap k (AlgHom.id k⟦X⟧ A) g R) =
        completedTensorMap k g (AlgHom.id k⟦X⟧ A) (completedTensorComm k A A R) := fun g =>
    AlgHom.congr_fun (completedTensorComm_comp_completedTensorMap k (AlgHom.id k⟦X⟧ A) g) R
  (n Δ).symm.trans <|
    (congrArg (completedTensorComm k A (completedTensor k A A)) h.comul_snd).trans <|
    (map_mul (completedTensorComm k A (completedTensor k A A)) _ _).trans <|
    congrArg₂ (· * ·) (n (inr k A A)) (n (inl k A A))

/-- The flip `R₂₁` of a universal R-matrix satisfies `(id ⊗̂ Δ)(R₂₁) = (R₂₁)₁₂ (R₂₁)₁₃`. -/
theorem IsUniversalRMatrix.comul_snd_comm {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {R : completedTensor k A A} (h : IsUniversalRMatrix k Δ R) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (completedTensorComm k A A R) =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) (completedTensorComm k A A R) *
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) (completedTensorComm k A A R) :=
  have n : ∀ g : A →ₐ[k⟦X⟧] completedTensor k A A,
      completedTensorComm k (completedTensor k A A) A
          (completedTensorMap k g (AlgHom.id k⟦X⟧ A) R) =
        completedTensorMap k (AlgHom.id k⟦X⟧ A) g (completedTensorComm k A A R) := fun g =>
    AlgHom.congr_fun (completedTensorComm_comp_completedTensorMap k g (AlgHom.id k⟦X⟧ A)) R
  (n Δ).symm.trans <|
    (congrArg (completedTensorComm k (completedTensor k A A) A) h.comul_fst).trans <|
    (map_mul (completedTensorComm k (completedTensor k A A) A) _ _).trans <|
    congrArg₂ (· * ·) (n (inl k A A)) (n (inr k A A))

/-- **The universal R-matrix of the opposite coproduct.**  If `R` is a universal R-matrix for
the coproduct `Δ`, then its flip `R₂₁` is a universal R-matrix for the opposite coproduct
`Δᵒᵖ`, the coproduct `Δ` followed by the flip. -/
theorem IsUniversalRMatrix.op {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {R : completedTensor k A A} (h : IsUniversalRMatrix k Δ R) :
    IsUniversalRMatrix k ((Hadic.completedTensorComm k A A).comp Δ)
      (Hadic.completedTensorComm k A A R) := by
  have c₁ : ∀ (f : A →ₐ[k⟦X⟧] completedTensor k A A) (z : completedTensor k A A),
      completedTensorMap k (Hadic.completedTensorComm k A A) (AlgHom.id k⟦X⟧ A)
          (completedTensorMap k f (AlgHom.id k⟦X⟧ A) z) =
        completedTensorMap k ((Hadic.completedTensorComm k A A).comp f) (AlgHom.id k⟦X⟧ A) z :=
    fun f z =>
      (AlgHom.congr_fun (completedTensorMap_comp k (Hadic.completedTensorComm k A A) f
        (AlgHom.id k⟦X⟧ A) (AlgHom.id k⟦X⟧ A)) z).symm
  have c₂ : ∀ (f : A →ₐ[k⟦X⟧] completedTensor k A A) (z : completedTensor k A A),
      completedTensorMap k (AlgHom.id k⟦X⟧ A) (Hadic.completedTensorComm k A A)
          (completedTensorMap k (AlgHom.id k⟦X⟧ A) f z) =
        completedTensorMap k (AlgHom.id k⟦X⟧ A) ((Hadic.completedTensorComm k A A).comp f) z :=
    fun f z =>
      (AlgHom.congr_fun (completedTensorMap_comp k (AlgHom.id k⟦X⟧ A) (AlgHom.id k⟦X⟧ A)
        (Hadic.completedTensorComm k A A) f) z).symm
  refine ⟨h.isUnit.map _, fun x => ?_, ?_, ?_⟩
  · have e := congrArg (Hadic.completedTensorComm k A A) (h.mul_comul x)
    rw [map_mul, map_mul] at e
    exact e
  · exact (c₁ Δ _).symm.trans <|
      (congrArg (completedTensorMap k (Hadic.completedTensorComm k A A) (AlgHom.id k⟦X⟧ A))
        (h.comul_fst_comm k)).trans <|
      (map_mul (completedTensorMap k (Hadic.completedTensorComm k A A) (AlgHom.id k⟦X⟧ A))
        _ _).trans <|
      congrArg₂ (· * ·)
        ((c₁ (inr k A A) _).trans (congrArg (fun f => completedTensorMap k f (AlgHom.id k⟦X⟧ A)
          (Hadic.completedTensorComm k A A R)) (completedTensorComm_comp_inr k)))
        ((c₁ (inl k A A) _).trans (congrArg (fun f => completedTensorMap k f (AlgHom.id k⟦X⟧ A)
          (Hadic.completedTensorComm k A A R)) (completedTensorComm_comp_inl k)))
  · exact (c₂ Δ _).symm.trans <|
      (congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ A) (Hadic.completedTensorComm k A A))
        (h.comul_snd_comm k)).trans <|
      (map_mul (completedTensorMap k (AlgHom.id k⟦X⟧ A) (Hadic.completedTensorComm k A A))
        _ _).trans <|
      congrArg₂ (· * ·)
        ((c₂ (inl k A A) _).trans (congrArg (fun f => completedTensorMap k (AlgHom.id k⟦X⟧ A) f
          (Hadic.completedTensorComm k A A R)) (completedTensorComm_comp_inl k)))
        ((c₂ (inr k A A) _).trans (congrArg (fun f => completedTensorMap k (AlgHom.id k⟦X⟧ A) f
          (Hadic.completedTensorComm k A A R)) (completedTensorComm_comp_inr k)))

section Abstract

/-- A computation in a monoid: if `a a' = 1`, the elements `a`, `b`, `c`, `a'`, `b'`, `c'`
commute as far as stated, `a c` commutes with `r₁` and `a' b'` commutes with `r₂`, then
`a (b c) (r₁ r₂) (b' c') a' = (b r₁ b') (c r₂ c')`. -/
theorem mul_twist_eq {M : Type*} [Monoid M] {a b c a' b' c' r₁ r₂ : M} (haa' : a * a' = 1)
    (c1 : Commute a b) (c2 : Commute c' a') (c3 : Commute b' a') (c4 : Commute c a')
    (c5 : Commute c b') (H1 : Commute (a * c) r₁) (H2 : Commute (a' * b') r₂) :
    a * (b * c * (r₁ * r₂) * (b' * c')) * a' = b * r₁ * b' * (c * r₂ * c') :=
  have hH1 : ∀ x, a * (c * (r₁ * x)) = r₁ * (a * (c * x)) := fun x =>
    calc a * (c * (r₁ * x)) = a * c * r₁ * x := by simp only [mul_assoc]
      _ = r₁ * (a * c) * x := by rw [H1.eq]
      _ = r₁ * (a * (c * x)) := by simp only [mul_assoc]
  have hH2 : ∀ x, r₂ * (a' * (b' * x)) = a' * (b' * (r₂ * x)) := fun x =>
    calc r₂ * (a' * (b' * x)) = r₂ * (a' * b') * x := by simp only [mul_assoc]
      _ = a' * b' * r₂ * x := by rw [H2.eq]
      _ = a' * (b' * (r₂ * x)) := by simp only [mul_assoc]
  have hc : ∀ x, a * (a' * x) = x := fun x => by rw [← mul_assoc, haa', one_mul]
  calc a * (b * c * (r₁ * r₂) * (b' * c')) * a'
      = a * (b * (c * (r₁ * (r₂ * (b' * (c' * a')))))) := by simp only [mul_assoc]
    _ = b * (a * (c * (r₁ * (r₂ * (b' * (c' * a')))))) := c1.left_comm _
    _ = b * (r₁ * (a * (c * (r₂ * (b' * (c' * a')))))) := by rw [hH1]
    _ = b * (r₁ * (a * (c * (r₂ * (a' * (b' * c')))))) := by rw [c2.eq, c3.left_comm]
    _ = b * (r₁ * (a * (c * (a' * (b' * (r₂ * c')))))) := by rw [hH2]
    _ = b * (r₁ * (a * (a' * (c * (b' * (r₂ * c')))))) := by rw [c4.left_comm]
    _ = b * (r₁ * (c * (b' * (r₂ * c')))) := by rw [hc]
    _ = b * (r₁ * (b' * (c * (r₂ * c')))) := by rw [c5.left_comm]
    _ = b * r₁ * b' * (c * r₂ * c') := by simp only [mul_assoc]

/-- Let `φ`, `φ₀`, `ψ₁`, `ψ₂`, `ι` be ring maps and `u`, `v`, `r` elements with `v u = 1`,
`ι(u) φ(z) = φ₀(z) ι(u)` for all `z`, and `φ₀ = ψ₁ ψ₂` on `u`, `v` and `r`.  If the images of
`u` and `v` under `ι`, `ψ₁`, `ψ₂` commute as far as stated, `ι(v) ψ₂(v)` commutes with `ψ₁(r)`
and `ι(u) ψ₁(u)` commutes with `ψ₂(r)`, then `φ = ψ₁ ψ₂` on `v r u`. -/
theorem map_twist_eq_mul {B L F : Type*} [Semiring B] [Semiring L] [FunLike F B L]
    [RingHomClass F B L] (φ φ₀ ψ₁ ψ₂ ι : F) {u v r : B} (hvu : v * u = 1)
    (h1 : ∀ z, ι u * φ z = φ₀ z * ι u)
    (hbu : φ₀ u = ψ₁ u * ψ₂ u) (hbv : φ₀ v = ψ₁ v * ψ₂ v) (hbr : φ₀ r = ψ₁ r * ψ₂ r)
    (c1 : Commute (ι v) (ψ₁ v)) (c2 : Commute (ψ₂ u) (ι u)) (c3 : Commute (ψ₁ u) (ι u))
    (c4 : Commute (ψ₂ v) (ι u)) (c5 : Commute (ψ₂ v) (ψ₁ u))
    (H1 : Commute (ι v * ψ₂ v) (ψ₁ r)) (H2 : Commute (ι u * ψ₁ u) (ψ₂ r)) :
    φ (v * r * u) = ψ₁ (v * r * u) * ψ₂ (v * r * u) := by
  have hι : ι v * ι u = 1 := by rw [← map_mul, hvu, map_one]
  have e : ∀ z, φ z = ι v * φ₀ z * ι u := fun z => by
    rw [mul_assoc (ι v), ← h1, ← mul_assoc, hι, one_mul]
  rw [e, map_mul, map_mul, hbu, hbv, hbr, map_mul, map_mul, map_mul, map_mul]
  exact mul_twist_eq hι c1 c2 c3 c4 c5 H1 H2

end Abstract

section Exp

variable [Algebra ℚ k] {B L : Type*} [Ring B] [Algebra k⟦X⟧ B] [Ring L] [Algebra k⟦X⟧ L]

/-- `exp (s h x)` commutes with every element that commutes with `x`. -/
theorem commute_exp_mul_smul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) L] (s : k⟦X⟧) {x r : L}
    (h : Commute x r) : Commute (exp k ((X * s : k⟦X⟧) • x)) r :=
  exp_mul_of_mul_eq k ⟨s • x, mul_smul _ _ _⟩ ⟨s • x, mul_smul _ _ _⟩ (h.smul_left _).eq

/-- The exponentials `exp (s h x)` and `exp (s' h y)` of commuting elements commute. -/
theorem commute_exp_mul_smul_exp_mul_smul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) L]
    (s s' : k⟦X⟧) {x y : L} (h : Commute x y) :
    Commute (exp k ((X * s : k⟦X⟧) • x)) (exp k ((X * s' : k⟦X⟧) • y)) :=
  commute_exp_mul_smul k s (commute_exp_mul_smul k s' h.symm).symm

/-- `exp (-s h x) exp (s h x) = 1`. -/
theorem exp_neg_mul_smul_mul_exp [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) L] (s : k⟦X⟧)
    (x : L) : exp k ((X * -s : k⟦X⟧) • x) * exp k ((X * s : k⟦X⟧) • x) = 1 := by
  rw [← exp_add k ⟨-s • x, mul_smul _ _ _⟩ ⟨s • x, mul_smul _ _ _⟩
    ((Commute.refl x).smul_left _ |>.smul_right _), ← add_smul, ← mul_add, neg_add_cancel,
    mul_zero, zero_smul, exp_zero]

/-- The form of `Hadic.map_twist_eq_mul` for `u = exp (s h κ)` and `v = exp (-s h κ)`: the
commutation hypotheses are read on the images of `κ`. -/
theorem map_exp_twist_eq_mul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) L] (φ φ₀ ψ₁ ψ₂ ι : B →ₐ[k⟦X⟧] L) (s : k⟦X⟧)
    {κ r : B}
    (h1 : ∀ z, ι (exp k ((X * s : k⟦X⟧) • κ)) * φ z = φ₀ z * ι (exp k ((X * s : k⟦X⟧) • κ)))
    (hb : ∀ s' : k⟦X⟧, φ₀ (exp k ((X * s' : k⟦X⟧) • κ)) =
      ψ₁ (exp k ((X * s' : k⟦X⟧) • κ)) * ψ₂ (exp k ((X * s' : k⟦X⟧) • κ)))
    (hbr : φ₀ r = ψ₁ r * ψ₂ r) (c12 : Commute (ι κ) (ψ₁ κ)) (c13 : Commute (ι κ) (ψ₂ κ))
    (c23 : Commute (ψ₁ κ) (ψ₂ κ)) (H1 : Commute (ι κ + ψ₂ κ) (ψ₁ r))
    (H2 : Commute (ι κ + ψ₁ κ) (ψ₂ r)) :
    φ (exp k ((X * -s : k⟦X⟧) • κ) * r * exp k ((X * s : k⟦X⟧) • κ)) =
      ψ₁ (exp k ((X * -s : k⟦X⟧) • κ) * r * exp k ((X * s : k⟦X⟧) • κ)) *
        ψ₂ (exp k ((X * -s : k⟦X⟧) • κ) * r * exp k ((X * s : k⟦X⟧) • κ)) := by
  have m : ∀ (f : B →ₐ[k⟦X⟧] L) (s' : k⟦X⟧),
      f (exp k ((X * s' : k⟦X⟧) • κ)) = exp k ((X * s' : k⟦X⟧) • f κ) :=
    fun f s' => map_exp_mul_smul k f s' κ
  refine map_twist_eq_mul φ φ₀ ψ₁ ψ₂ ι (exp_neg_mul_smul_mul_exp k s κ) h1 (hb s) (hb (-s)) hbr
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [m, m]
    exact commute_exp_mul_smul_exp_mul_smul k _ _ c12
  · rw [m, m]
    exact commute_exp_mul_smul_exp_mul_smul k _ _ c13.symm
  · rw [m, m]
    exact commute_exp_mul_smul_exp_mul_smul k _ _ c12.symm
  · rw [m, m]
    exact commute_exp_mul_smul_exp_mul_smul k _ _ c13.symm
  · rw [m, m]
    exact commute_exp_mul_smul_exp_mul_smul k _ _ c23.symm
  · rw [m, m, ← exp_mul_smul_add k (-s) c13]
    exact commute_exp_mul_smul k (-s) H1
  · rw [m, m, ← exp_mul_smul_add k s c12]
    exact commute_exp_mul_smul k s H2

end Exp

section Legs

variable {A B M : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B] [Ring M]
  [Algebra k⟦X⟧ M]

/-- In the triple product `(M ⊗̂ A) ⊗̂ B`, the image `z₂₃` of an element `z` of `A ⊗̂ B` in the
legs `2`, `3` commutes with the elements `(m ⊗̂ 1) ⊗̂ 1` of the first leg. -/
theorem commute_completedTensorMap_inr_id (z : completedTensor k A B) (m : M) :
    Commute (completedTensorMap k (inr k M A) (AlgHom.id k⟦X⟧ B) z)
      (tmul k (tmul k m (1 : A)) (1 : B)) := by
  have h : (LinearMap.mulRight k⟦X⟧ (tmul k (tmul k m (1 : A)) (1 : B))).comp
        (completedTensorMap k (inr k M A) (AlgHom.id k⟦X⟧ B)).toLinearMap =
      (LinearMap.mulLeft k⟦X⟧ (tmul k (tmul k m (1 : A)) (1 : B))).comp
        (completedTensorMap k (inr k M A) (AlgHom.id k⟦X⟧ B)).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, completedTensorMap_tmul, inr_apply, AlgHom.id_apply,
        tmul_mul_tmul, mul_one, one_mul]
  exact LinearMap.congr_fun h z

/-- In the triple product `A ⊗̂ (B ⊗̂ M)`, the image `z₁₂` of an element `z` of `A ⊗̂ B` in the
legs `1`, `2` commutes with the elements `1 ⊗̂ (1 ⊗̂ m)` of the third leg. -/
theorem commute_completedTensorMap_id_inl (z : completedTensor k A B) (m : M) :
    Commute (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k B M) z)
      (tmul k (1 : A) (tmul k (1 : B) m)) := by
  have h : (LinearMap.mulRight k⟦X⟧ (tmul k (1 : A) (tmul k (1 : B) m))).comp
        (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k B M)).toLinearMap =
      (LinearMap.mulLeft k⟦X⟧ (tmul k (1 : A) (tmul k (1 : B) m))).comp
        (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k B M)).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, completedTensorMap_tmul, inl_apply, AlgHom.id_apply,
        tmul_mul_tmul, mul_one, one_mul]
  exact LinearMap.congr_fun h z

variable {C : Type*} [Ring C] [Algebra k⟦X⟧ C]

/-- If `u f(x) = f'(x) u` for all `x`, then `(u ⊗̂ 1) (f ⊗̂ id)(z) = (f' ⊗̂ id)(z) (u ⊗̂ 1)` for
all `z`. -/
theorem inl_mul_completedTensorMap_id {f f' : A →ₐ[k⟦X⟧] B} {u : B}
    (h : ∀ x, u * f x = f' x * u) (z : completedTensor k A C) :
    inl k B C u * completedTensorMap k f (AlgHom.id k⟦X⟧ C) z =
      completedTensorMap k f' (AlgHom.id k⟦X⟧ C) z * inl k B C u := by
  have e : (LinearMap.mulLeft k⟦X⟧ (inl k B C u)).comp
        (completedTensorMap k f (AlgHom.id k⟦X⟧ C)).toLinearMap =
      (LinearMap.mulRight k⟦X⟧ (inl k B C u)).comp
        (completedTensorMap k f' (AlgHom.id k⟦X⟧ C)).toLinearMap :=
    completedTensor_linearMap_ext k fun a c => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, completedTensorMap_tmul, inl_apply, AlgHom.id_apply,
        tmul_mul_tmul, mul_one, one_mul, h]
  exact LinearMap.congr_fun e z

/-- If `u f(x) = f'(x) u` for all `x`, then `(1 ⊗̂ u) (id ⊗̂ f)(z) = (id ⊗̂ f')(z) (1 ⊗̂ u)` for
all `z`. -/
theorem inr_mul_completedTensorMap_id {f f' : A →ₐ[k⟦X⟧] B} {u : B}
    (h : ∀ x, u * f x = f' x * u) (z : completedTensor k C A) :
    inr k C B u * completedTensorMap k (AlgHom.id k⟦X⟧ C) f z =
      completedTensorMap k (AlgHom.id k⟦X⟧ C) f' z * inr k C B u := by
  have e : (LinearMap.mulLeft k⟦X⟧ (inr k C B u)).comp
        (completedTensorMap k (AlgHom.id k⟦X⟧ C) f).toLinearMap =
      (LinearMap.mulRight k⟦X⟧ (inr k C B u)).comp
        (completedTensorMap k (AlgHom.id k⟦X⟧ C) f').toLinearMap :=
    completedTensor_linearMap_ext k fun c a => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, completedTensorMap_tmul, inr_apply, AlgHom.id_apply,
        tmul_mul_tmul, mul_one, one_mul, h]
  exact LinearMap.congr_fun e z

end Legs

section Span

variable {R S D : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [Semiring D] [Algebra R D]

/-- If the sums `f g + h g` of the values of two algebra maps on a set commute with `r`, so do
the sums `f z + h z` on its linear span. -/
theorem commute_map_add_map_of_mem_span (f h : S →ₐ[R] D) {G : Set S} {r : D}
    (hG : ∀ g ∈ G, ∃ y, f g + h g = y ∧ Commute y r) {z : S}
    (hz : z ∈ Submodule.span R G) : Commute (f z + h z) r := by
  induction hz using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨y, hy, hyr⟩ := hG g hg
    rw [hy]
    exact hyr
  | zero => rw [map_zero, map_zero, add_zero]; exact Commute.zero_left _
  | add a b _ _ ha hb => rw [map_add, map_add, add_add_add_comm]; exact ha.add_left hb
  | smul c a _ ha => rw [map_smul, map_smul, ← smul_add]; exact ha.smul_left c

/-- The form of `Hadic.commute_map_add_map_of_mem_span` for the sums `f (τ z) + h z`. -/
theorem commute_map_map_add_map_of_mem_span (f h : S →ₐ[R] D) (τ : S →ₐ[R] S) {G : Set S}
    {r : D} (hG : ∀ g ∈ G, ∃ y, f (τ g) + h g = y ∧ Commute y r) {z : S}
    (hz : z ∈ Submodule.span R G) : Commute (f (τ z) + h z) r :=
  commute_map_add_map_of_mem_span (f.comp τ) h hG hz

end Span

section Cartan

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {P : Set A}

/-- For combinations `x`, `y` of tensors of pairwise commuting elements, `x₁₂` and `y₁₃` commute
in `(A ⊗̂ A) ⊗̂ A`. -/
theorem commute_inl_completedTensorMap_inl_id (hc : ∀ a ∈ P, ∀ b ∈ P, Commute a b)
    {x y : completedTensor k A A}
    (hx : x ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b})
    (hy : y ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b}) :
    Commute (inl k (completedTensor k A A) A x)
      (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) y) :=
  commute_map_of_mem_span _ _
    (by
      rintro _ ⟨a, ha, b, -, rfl⟩ _ ⟨a', ha', b', -, rfl⟩
      simp only [commute_iff_eq, inl_apply, completedTensorMap_tmul, AlgHom.id_apply,
        tmul_mul_tmul, mul_one, one_mul, (hc a ha a' ha').eq]) hx hy

/-- For combinations `x`, `y` of tensors of pairwise commuting elements, `x₁₂` and `y₂₃` commute
in `(A ⊗̂ A) ⊗̂ A`. -/
theorem commute_inl_completedTensorMap_inr_id (hc : ∀ a ∈ P, ∀ b ∈ P, Commute a b)
    {x y : completedTensor k A A}
    (hx : x ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b})
    (hy : y ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b}) :
    Commute (inl k (completedTensor k A A) A x)
      (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) y) :=
  commute_map_of_mem_span _ _
    (by
      rintro _ ⟨a, -, b, hb, rfl⟩ _ ⟨a', ha', b', -, rfl⟩
      simp only [commute_iff_eq, inl_apply, inr_apply, completedTensorMap_tmul, AlgHom.id_apply,
        tmul_mul_tmul, mul_one, one_mul, (hc b hb a' ha').eq]) hx hy

/-- For combinations `x`, `y` of tensors of pairwise commuting elements, `x₁₃` and `y₂₃` commute
in `(A ⊗̂ A) ⊗̂ A`. -/
theorem commute_completedTensorMap_inl_id_inr_id (hc : ∀ a ∈ P, ∀ b ∈ P, Commute a b)
    {x y : completedTensor k A A}
    (hx : x ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b})
    (hy : y ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b}) :
    Commute (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) x)
      (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) y) :=
  commute_map_of_mem_span _ _
    (by
      rintro _ ⟨a, -, b, hb, rfl⟩ _ ⟨a', -, b', hb', rfl⟩
      exact commute_tmul_tmul_one_tmul_one_tmul k a a' (hc b hb b' hb')) hx hy

/-- For combinations `x`, `y` of tensors of pairwise commuting elements, `x₂₃` and `y₁₃` commute
in `A ⊗̂ (A ⊗̂ A)`. -/
theorem commute_inr_completedTensorMap_id_inr (hc : ∀ a ∈ P, ∀ b ∈ P, Commute a b)
    {x y : completedTensor k A A}
    (hx : x ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b})
    (hy : y ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b}) :
    Commute (inr k A (completedTensor k A A) x)
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) y) :=
  commute_map_of_mem_span _ _
    (by
      rintro _ ⟨a, -, b, hb, rfl⟩ _ ⟨a', -, b', hb', rfl⟩
      simp only [commute_iff_eq, inr_apply, completedTensorMap_tmul, AlgHom.id_apply,
        tmul_mul_tmul, mul_one, one_mul, (hc b hb b' hb').eq]) hx hy

/-- For combinations `x`, `y` of tensors of pairwise commuting elements, `x₂₃` and `y₁₂` commute
in `A ⊗̂ (A ⊗̂ A)`. -/
theorem commute_inr_completedTensorMap_id_inl (hc : ∀ a ∈ P, ∀ b ∈ P, Commute a b)
    {x y : completedTensor k A A}
    (hx : x ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b})
    (hy : y ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b}) :
    Commute (inr k A (completedTensor k A A) x)
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) y) :=
  commute_map_of_mem_span _ _
    (by
      rintro _ ⟨a, ha, b, -, rfl⟩ _ ⟨a', -, b', hb', rfl⟩
      simp only [commute_iff_eq, inl_apply, inr_apply, completedTensorMap_tmul, AlgHom.id_apply,
        tmul_mul_tmul, mul_one, one_mul, (hc a ha b' hb').eq]) hx hy

/-- For combinations `x`, `y` of tensors of pairwise commuting elements, `x₁₃` and `y₁₂` commute
in `A ⊗̂ (A ⊗̂ A)`. -/
theorem commute_completedTensorMap_id_inr_id_inl (hc : ∀ a ∈ P, ∀ b ∈ P, Commute a b)
    {x y : completedTensor k A A}
    (hx : x ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b})
    (hy : y ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b}) :
    Commute (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) x)
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) y) :=
  commute_map_of_mem_span _ _
    (by
      rintro _ ⟨a, ha, b, -, rfl⟩ _ ⟨a', ha', b', -, rfl⟩
      exact commute_tmul_one_tmul_tmul_tmul_one k (hc a ha a' ha') b b') hx hy

/-- Let `Z` commute with `b ⊗̂ 1 + 1 ⊗̂ b` for all `b` in `P`.  For a combination `z` of tensors
of elements of `P`, the element `z'₁₂ + z₂₃` of `(A ⊗̂ A) ⊗̂ A`, where `z'` is the flip of `z`,
commutes with `Z₁₃`. -/
theorem commute_inl_comm_add_inr_id
    {Z : completedTensor k A A} (hZ : ∀ b ∈ P, Commute (tmul k b 1 + tmul k 1 b) Z)
    {z z' : completedTensor k A A}
    (hz : z ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b})
    (hz' : completedTensorComm k A A z = z') :
    Commute (inl k (completedTensor k A A) A z' +
        completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) z)
      (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) Z) := by
  subst hz'
  exact commute_map_map_add_map_of_mem_span _ _ _
    (by
      rintro _ ⟨a, -, b, hb, rfl⟩
      refine ⟨tmul k (tmul k (1 : A) a) (1 : A) *
        completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) (tmul k b 1 + tmul k 1 b), ?_,
        (commute_completedTensorMap_inl_id k Z a).symm.mul_left
          ((hZ b hb).map (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A)))⟩
      simp only [completedTensorComm_tmul, inl_apply, inr_apply, completedTensorMap_tmul,
        AlgHom.id_apply, map_add, mul_add, tmul_mul_tmul, mul_one, one_mul]) hz

/-- Let `Z` commute with `b ⊗̂ 1 + 1 ⊗̂ b` for all `b` in `P`.  For a combination `z` of tensors
of elements of `P`, the element `z₁₂ + z₁₃` of `(A ⊗̂ A) ⊗̂ A` commutes with `Z₂₃`. -/
theorem commute_inl_add_inl_id
    {Z : completedTensor k A A} (hZ : ∀ b ∈ P, Commute (tmul k b 1 + tmul k 1 b) Z)
    {z : completedTensor k A A}
    (hz : z ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b}) :
    Commute (inl k (completedTensor k A A) A z +
        completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) z)
      (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) Z) :=
  commute_map_add_map_of_mem_span _ _
    (by
      rintro _ ⟨a, -, b, hb, rfl⟩
      refine ⟨tmul k (tmul k a (1 : A)) (1 : A) *
        completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) (tmul k b 1 + tmul k 1 b), ?_,
        (commute_completedTensorMap_inr_id k Z a).symm.mul_left
          ((hZ b hb).map (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A)))⟩
      simp only [inl_apply, inr_apply, completedTensorMap_tmul, AlgHom.id_apply, map_add,
        mul_add, tmul_mul_tmul, mul_one, one_mul]) hz

/-- Let `Z` commute with `a ⊗̂ 1 + 1 ⊗̂ a` for all `a` in `P`.  For a combination `z` of tensors
of elements of `P`, the element `z'₂₃ + z₁₂` of `A ⊗̂ (A ⊗̂ A)`, where `z'` is the flip of `z`,
commutes with `Z₁₃`. -/
theorem commute_inr_comm_add_id_inl
    {Z : completedTensor k A A} (hZ : ∀ b ∈ P, Commute (tmul k b 1 + tmul k 1 b) Z)
    {z z' : completedTensor k A A}
    (hz : z ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b})
    (hz' : completedTensorComm k A A z = z') :
    Commute (inr k A (completedTensor k A A) z' +
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) z)
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) Z) := by
  subst hz'
  exact commute_map_map_add_map_of_mem_span _ _ _
    (by
      rintro _ ⟨a, ha, b, -, rfl⟩
      refine ⟨tmul k (1 : A) (tmul k b (1 : A)) *
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) (tmul k a 1 + tmul k 1 a), ?_,
        (commute_completedTensorMap_id_inr k Z b).symm.mul_left
          ((hZ a ha).map (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A)))⟩
      simp only [completedTensorComm_tmul, inl_apply, inr_apply, completedTensorMap_tmul,
        AlgHom.id_apply, map_add, mul_add, tmul_mul_tmul, mul_one, one_mul]
      exact add_comm _ _) hz

/-- Let `Z` commute with `a ⊗̂ 1 + 1 ⊗̂ a` for all `a` in `P`.  For a combination `z` of tensors
of elements of `P`, the element `z₂₃ + z₁₃` of `A ⊗̂ (A ⊗̂ A)` commutes with `Z₁₂`. -/
theorem commute_inr_add_id_inr
    {Z : completedTensor k A A} (hZ : ∀ b ∈ P, Commute (tmul k b 1 + tmul k 1 b) Z)
    {z : completedTensor k A A}
    (hz : z ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b}) :
    Commute (inr k A (completedTensor k A A) z +
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) z)
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) Z) :=
  commute_map_add_map_of_mem_span _ _
    (by
      rintro _ ⟨a, ha, b, -, rfl⟩
      refine ⟨tmul k (1 : A) (tmul k (1 : A) b) *
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) (tmul k a 1 + tmul k 1 a), ?_,
        (commute_completedTensorMap_id_inl k Z b).symm.mul_left
          ((hZ a ha).map (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A)))⟩
      simp only [inl_apply, inr_apply, completedTensorMap_tmul, AlgHom.id_apply, map_add,
        mul_add, tmul_mul_tmul, mul_one, one_mul]
      exact add_comm _ _) hz

variable [Algebra ℚ k]

/-- **Twisting a universal R-matrix by a Cartan element.**  Let `Δ` be a coproduct with a
universal R-matrix `R`, let `κ` be a symmetric combination of tensors `a ⊗̂ b` of elements of a
set `P` of pairwise commuting primitive elements, `Δ a = a ⊗̂ 1 + 1 ⊗̂ a`, and `J = exp (s h κ)`.
If a second coproduct `Δ'` satisfies `J Δ'(x) = Δ(x) J` for all `x`, then `J⁻¹ R J`, with
`J⁻¹ = exp (-s h κ)`, is a universal R-matrix for `Δ'`. -/
theorem IsUniversalRMatrix.cartanTwist {Δ Δ' : A →ₐ[k⟦X⟧] completedTensor k A A}
    (hP : ∀ a ∈ P, Δ a = tmul k a 1 + tmul k 1 a) (hc : ∀ a ∈ P, ∀ b ∈ P, Commute a b)
    {κ : completedTensor k A A}
    (hκ : κ ∈ Submodule.span k⟦X⟧ {z | ∃ a ∈ P, ∃ b ∈ P, z = tmul k a b})
    (hsym : completedTensorComm k A A κ = κ) (s : k⟦X⟧)
    (hΔ : ∀ x, exp k ((X * s : k⟦X⟧) • κ) * Δ' x = Δ x * exp k ((X * s : k⟦X⟧) • κ))
    {R : completedTensor k A A} (hR : IsUniversalRMatrix k Δ R) :
    IsUniversalRMatrix k Δ'
      (exp k ((X * -s : k⟦X⟧) • κ) * R * exp k ((X * s : k⟦X⟧) • κ)) := by
  have hZ : ∀ b ∈ P, Commute (tmul k b 1 + tmul k 1 b) R := fun b hb => by
    have h := hR.mul_comul b
    rw [hP b hb, map_add, completedTensorComm_tmul, completedTensorComm_tmul,
      add_comm (tmul k 1 b)] at h
    exact Commute.symm h
  have hvu := exp_neg_mul_smul_mul_exp k s κ
  have huv : exp k ((X * s : k⟦X⟧) • κ) * exp k ((X * -s : k⟦X⟧) • κ) = 1 := by
    have h := exp_neg_mul_smul_mul_exp k (-s) κ
    rwa [neg_neg] at h
  have hb := fun s' : k⟦X⟧ => isBicharacter_exp_mul_smul k hP hc hκ s'
  have hunit : ∀ s' : k⟦X⟧, IsUnit (exp k ((X * s' : k⟦X⟧) • κ)) := fun s' => by
    rw [mul_smul]
    exact isUnit_exp_smul k _
  refine ⟨((hunit _).mul hR.isUnit).mul (hunit _), fun x => ?_, ?_, ?_⟩
  · have e1 : Δ' x * exp k ((X * -s : k⟦X⟧) • κ) = exp k ((X * -s : k⟦X⟧) • κ) * Δ x :=
      calc Δ' x * exp k ((X * -s : k⟦X⟧) • κ)
          = exp k ((X * -s : k⟦X⟧) • κ) * (exp k ((X * s : k⟦X⟧) • κ) * Δ' x) *
              exp k ((X * -s : k⟦X⟧) • κ) := by rw [← mul_assoc, hvu, one_mul]
        _ = exp k ((X * -s : k⟦X⟧) • κ) * Δ x *
              (exp k ((X * s : k⟦X⟧) • κ) * exp k ((X * -s : k⟦X⟧) • κ)) := by
            rw [hΔ]; simp only [mul_assoc]
        _ = exp k ((X * -s : k⟦X⟧) • κ) * Δ x := by rw [huv, mul_one]
    have hτ : completedTensorComm k A A (exp k ((X * -s : k⟦X⟧) • κ)) =
        exp k ((X * -s : k⟦X⟧) • κ) := by
      rw [map_exp_mul_smul k (completedTensorComm k A A) (-s) κ, hsym]
    have e2 := congrArg (completedTensorComm k A A) e1
    rw [map_mul, map_mul, hτ] at e2
    calc exp k ((X * -s : k⟦X⟧) • κ) * R * exp k ((X * s : k⟦X⟧) • κ) * Δ' x
        = exp k ((X * -s : k⟦X⟧) • κ) * (R * Δ x) * exp k ((X * s : k⟦X⟧) • κ) := by
          rw [mul_assoc _ _ (Δ' x), hΔ]; simp only [mul_assoc]
      _ = exp k ((X * -s : k⟦X⟧) • κ) * completedTensorComm k A A (Δ x) * R *
            exp k ((X * s : k⟦X⟧) • κ) := by rw [hR.mul_comul]; simp only [mul_assoc]
      _ = completedTensorComm k A A (Δ' x) *
            (exp k ((X * -s : k⟦X⟧) • κ) * R * exp k ((X * s : k⟦X⟧) • κ)) := by
          rw [← e2]; simp only [mul_assoc]
  · exact map_exp_twist_eq_mul k (completedTensorMap k Δ' (AlgHom.id k⟦X⟧ A))
      (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A))
      (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A))
      (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A)) (inl k (completedTensor k A A) A) s
      (fun z => inl_mul_completedTensorMap_id k hΔ z) (fun s' => (hb s').1) hR.comul_fst
      (commute_inl_completedTensorMap_inl_id k hc hκ hκ)
      (commute_inl_completedTensorMap_inr_id k hc hκ hκ)
      (commute_completedTensorMap_inl_id_inr_id k hc hκ hκ)
      (commute_inl_comm_add_inr_id k hZ hκ hsym) (commute_inl_add_inl_id k hZ hκ)
  · exact map_exp_twist_eq_mul k (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ')
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ)
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A))
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A)) (inr k A (completedTensor k A A)) s
      (fun z => inr_mul_completedTensorMap_id k hΔ z) (fun s' => (hb s').2) hR.comul_snd
      (commute_inr_completedTensorMap_id_inr k hc hκ hκ)
      (commute_inr_completedTensorMap_id_inl k hc hκ hκ)
      (commute_completedTensorMap_id_inr_id_inl k hc hκ hκ)
      (commute_inr_comm_add_id_inl k hZ hκ hsym) (commute_inr_add_id_inr k hZ hκ)

end Cartan

end Hadic
