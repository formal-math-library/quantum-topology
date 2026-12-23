import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.ModuleCategory
import Canon.Lemmas.Hadic.TensorCommute

/-!
# The hexagon rules of an R-matrix in another algebra

The hexagon rules of a universal R-matrix of an algebra `A` over `k⟦X⟧` are equations in the triple
completed tensor products of `A`.  If these embed in an algebra `T`, the rules are equations in `T`.

## Main results

* `Hadic.completedTensorMap_left_eq_mul_iff`, `Hadic.completedTensorMap_right_eq_mul_iff`: the two
  rules.
* `Hadic.isUniversalRMatrix_iff_of_legs`: universal R-matrices, in an algebra with three legs.
-/

noncomputable section

open PowerSeries

open scoped TensorProduct

namespace Hadic

variable {k : Type*} [CommRing k] {A B D E T : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B] [Ring D] [Algebra k⟦X⟧ D] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) D] [Ring E]
  [Algebra k⟦X⟧ E] [Ring T] [Algebra k⟦X⟧ T] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) T]
  {f : A →ₐ[k⟦X⟧] T} {g : B →ₐ[k⟦X⟧] T} (h : ∀ x y, Commute (f x) (g y))

/-- The value on the first factor. -/
theorem completedTensorLift_inl (x : A) : completedTensorLift k f g h (inl k A B x) = f x := by
  rw [inl_apply, completedTensorLift_tmul, map_one, mul_one]

/-- The value on the second factor. -/
theorem completedTensorLift_inr (y : B) : completedTensorLift k f g h (inr k A B y) = g y := by
  rw [inr_apply, completedTensorLift_tmul, map_one, one_mul]

/-- A map after an extension to the completed tensor product. -/
theorem map_completedTensorLift {F : T →ₐ[k⟦X⟧] D} {i : completedTensor k A B →ₐ[k⟦X⟧] D}
    (h₁ : ∀ x, F (f x) = i (inl k A B x)) (h₂ : ∀ y, F (g y) = i (inr k A B y))
    (z : completedTensor k A B) : F (completedTensorLift k f g h z) = i z :=
  DFunLike.congr_fun (f := F.comp (completedTensorLift k f g h)) (g := i)
    (completedTensor_algHom_ext k
      (fun x => (congrArg F (completedTensorLift_inl h x)).trans (h₁ x))
      fun y => (congrArg F (completedTensorLift_inr h y)).trans (h₂ y)) z

/-- An extension to the completed tensor product with an inverse on the left. -/
theorem completedTensorLift_injective {F : T →ₐ[k⟦X⟧] completedTensor k A B}
    (h₁ : ∀ x, F (f x) = inl k A B x) (h₂ : ∀ y, F (g y) = inr k A B y) :
    Function.Injective (completedTensorLift k f g h) :=
  Function.LeftInverse.injective (g := F)
    (map_completedTensorLift h (i := AlgHom.id k⟦X⟧ (completedTensor k A B)) h₁ h₂)

/-- An extension to the completed tensor product, after a map of the first factor. -/
theorem completedTensorLift_map_left (φ : E →ₐ[k⟦X⟧] A) {G : completedTensor k E B →ₐ[k⟦X⟧] T}
    (h₁ : ∀ x, G (inl k E B x) = f (φ x)) (h₂ : ∀ y, G (inr k E B y) = g y)
    (z : completedTensor k E B) :
    completedTensorLift k f g h (completedTensorMap k φ (AlgHom.id k⟦X⟧ B) z) = G z :=
  DFunLike.congr_fun
    (f := (completedTensorLift k f g h).comp (completedTensorMap k φ (AlgHom.id k⟦X⟧ B)))
    (completedTensor_algHom_ext k
      (fun x => by
        rw [AlgHom.comp_apply, completedTensorMap_inl, completedTensorLift_inl, h₁])
      fun y => by
        rw [AlgHom.comp_apply, completedTensorMap_inr, completedTensorLift_inr, h₂,
          AlgHom.id_apply]) z

/-- An extension to the completed tensor product, after a map of the second factor. -/
theorem completedTensorLift_map_right (φ : E →ₐ[k⟦X⟧] B) {G : completedTensor k A E →ₐ[k⟦X⟧] T}
    (h₁ : ∀ x, G (inl k A E x) = f x) (h₂ : ∀ y, G (inr k A E y) = g (φ y))
    (z : completedTensor k A E) :
    completedTensorLift k f g h (completedTensorMap k (AlgHom.id k⟦X⟧ A) φ z) = G z :=
  DFunLike.congr_fun
    (f := (completedTensorLift k f g h).comp (completedTensorMap k (AlgHom.id k⟦X⟧ A) φ))
    (completedTensor_algHom_ext k
      (fun x => by
        rw [AlgHom.comp_apply, completedTensorMap_inl, completedTensorLift_inl, h₁,
          AlgHom.id_apply])
      fun y => by
        rw [AlgHom.comp_apply, completedTensorMap_inr, completedTensorLift_inr, h₂]) z

/-- **The first hexagon rule**, read in an algebra in which the triple product embeds. -/
theorem completedTensorMap_left_eq_mul_iff (hi : Function.Injective (completedTensorLift k f g h))
    {φ φ₁ φ₂ : E →ₐ[k⟦X⟧] A} {G G₁ G₂ : completedTensor k E B →ₐ[k⟦X⟧] T}
    (h₀ : ∀ x, G (inl k E B x) = f (φ x)) (h₀' : ∀ y, G (inr k E B y) = g y)
    (h₁ : ∀ x, G₁ (inl k E B x) = f (φ₁ x)) (h₁' : ∀ y, G₁ (inr k E B y) = g y)
    (h₂ : ∀ x, G₂ (inl k E B x) = f (φ₂ x)) (h₂' : ∀ y, G₂ (inr k E B y) = g y)
    (z : completedTensor k E B) :
    completedTensorMap k φ (AlgHom.id k⟦X⟧ B) z = completedTensorMap k φ₁ (AlgHom.id k⟦X⟧ B) z *
      completedTensorMap k φ₂ (AlgHom.id k⟦X⟧ B) z ↔ G z = G₁ z * G₂ z := by
  rw [← hi.eq_iff, map_mul, completedTensorLift_map_left h φ h₀ h₀',
    completedTensorLift_map_left h φ₁ h₁ h₁', completedTensorLift_map_left h φ₂ h₂ h₂']

/-- **The second hexagon rule**, read in an algebra in which the triple product embeds. -/
theorem completedTensorMap_right_eq_mul_iff (hi : Function.Injective (completedTensorLift k f g h))
    {φ φ₁ φ₂ : E →ₐ[k⟦X⟧] B} {G G₁ G₂ : completedTensor k A E →ₐ[k⟦X⟧] T}
    (h₀ : ∀ x, G (inl k A E x) = f x) (h₀' : ∀ y, G (inr k A E y) = g (φ y))
    (h₁ : ∀ x, G₁ (inl k A E x) = f x) (h₁' : ∀ y, G₁ (inr k A E y) = g (φ₁ y))
    (h₂ : ∀ x, G₂ (inl k A E x) = f x) (h₂' : ∀ y, G₂ (inr k A E y) = g (φ₂ y))
    (z : completedTensor k A E) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) φ z = completedTensorMap k (AlgHom.id k⟦X⟧ A) φ₁ z *
      completedTensorMap k (AlgHom.id k⟦X⟧ A) φ₂ z ↔ G z = G₁ z * G₂ z := by
  rw [← hi.eq_iff, map_mul, completedTensorLift_map_right h φ h₀ h₀',
    completedTensorLift_map_right h φ₁ h₁ h₁', completedTensorLift_map_right h φ₂ h₂ h₂']

section Legs

universe u

variable {A : Type u} [Ring A] [Algebra k⟦X⟧ A] {ℓ₀ ℓ₁ ℓ₂ : A →ₐ[k⟦X⟧] T}
  {P₀₁ P₀₂ P₁₂ G₁ G₂ : completedTensor k A A →ₐ[k⟦X⟧] T} {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  (hT : ∀ (S : Type u) [Ring S] [Algebra k⟦X⟧ S] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) S]
    (f₀ f₁ f₂ : A →ₐ[k⟦X⟧] S), (∀ x y, Commute (f₀ x) (f₁ y)) → (∀ x y, Commute (f₀ x) (f₂ y)) →
      (∀ x y, Commute (f₁ x) (f₂ y)) →
        ∃ F : T →ₐ[k⟦X⟧] S, ∀ x, F (ℓ₀ x) = f₀ x ∧ F (ℓ₁ x) = f₁ x ∧ F (ℓ₂ x) = f₂ x)
  (h₀₁ : ∀ x, P₀₁ (inl k A A x) = ℓ₀ x ∧ P₀₁ (inr k A A x) = ℓ₁ x)
  (h₀₂ : ∀ x, P₀₂ (inl k A A x) = ℓ₀ x ∧ P₀₂ (inr k A A x) = ℓ₂ x)
  (h₁₂ : ∀ x, P₁₂ (inl k A A x) = ℓ₁ x ∧ P₁₂ (inr k A A x) = ℓ₂ x)

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) T] in
include hT h₀₁ in
/-- Maps out of the first two legs and the third one. -/
private theorem exists_left {S : Type u} [Ring S] [Algebra k⟦X⟧ S]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) S] {p : completedTensor k A A →ₐ[k⟦X⟧] S}
    {q : A →ₐ[k⟦X⟧] S} (h : ∀ x y, Commute (p x) (q y)) :
    ∃ F : T →ₐ[k⟦X⟧] S, (∀ x, F (P₀₁ x) = p x) ∧ ∀ y, F (ℓ₂ y) = q y := by
  obtain ⟨F, hF⟩ := hT S (p.comp (inl k A A)) (p.comp (inr k A A)) q
    (fun x y => (commute_inl_inr k x y).map p) (fun x y => h _ y) fun x y => h _ y
  exact ⟨F, DFunLike.congr_fun (f := F.comp P₀₁) (completedTensor_algHom_ext k
    (fun x => (congrArg F (h₀₁ x).1).trans (hF x).1)
    fun x => (congrArg F (h₀₁ x).2).trans (hF x).2.1), fun y => (hF y).2.2⟩

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) T] in
include hT h₁₂ in
/-- Maps out of the first leg and the last two. -/
private theorem exists_right {S : Type u} [Ring S] [Algebra k⟦X⟧ S]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) S] {p : A →ₐ[k⟦X⟧] S}
    {q : completedTensor k A A →ₐ[k⟦X⟧] S} (h : ∀ x y, Commute (p x) (q y)) :
    ∃ F : T →ₐ[k⟦X⟧] S, (∀ x, F (ℓ₀ x) = p x) ∧ ∀ y, F (P₁₂ y) = q y := by
  obtain ⟨F, hF⟩ := hT S p (q.comp (inl k A A)) (q.comp (inr k A A))
    (fun x y => h x _) (fun x y => h x _) fun x y => (commute_inl_inr k x y).map q
  exact ⟨F, fun x => (hF x).1, DFunLike.congr_fun (f := F.comp P₁₂) (completedTensor_algHom_ext k
    (fun x => (congrArg F (h₁₂ x).1).trans (hF x).2.1)
    fun x => (congrArg F (h₁₂ x).2).trans (hF x).2.2)⟩

include hT h₀₁ in
/-- The first two legs and the third one embed the triple product. -/
private theorem injective_left (hc : ∀ x y, Commute (P₀₁ x) (ℓ₂ y)) :
    Function.Injective (completedTensorLift k P₀₁ ℓ₂ hc) :=
  (exists_left hT h₀₁ (S := completedTensor k (completedTensor k A A) A)
    (p := inl k (completedTensor k A A) A) (q := inr k (completedTensor k A A) A)
    (commute_inl_inr k)).elim fun _ h => completedTensorLift_injective hc h.1 h.2

include hT h₁₂ in
/-- The first leg and the last two embed the triple product. -/
private theorem injective_right (hc : ∀ x y, Commute (ℓ₀ x) (P₁₂ y)) :
    Function.Injective (completedTensorLift k ℓ₀ P₁₂ hc) :=
  (exists_right hT h₁₂ (S := completedTensor k A (completedTensor k A A))
    (p := inl k A (completedTensor k A A)) (q := inr k A (completedTensor k A A))
    (commute_inl_inr k)).elim fun _ h => completedTensorLift_injective hc h.1 h.2

include hT h₀₁ h₀₂ h₁₂ in
/-- **Universal R-matrices, read in an algebra with three legs.**  Let `T` be the universal complete
algebra with three commuting copies of `A`, so that the triple completed tensor products embed in
it.  Then the hexagon rules of a universal R-matrix are equations in `T`. -/
theorem isUniversalRMatrix_iff_of_legs (hc₁ : ∀ x y, Commute (P₀₁ x) (ℓ₂ y))
    (hc₂ : ∀ x y, Commute (ℓ₀ x) (P₁₂ y))
    (hG₁ : ∀ x, G₁ (inl k A A x) = P₀₁ (Δ x) ∧ G₁ (inr k A A x) = ℓ₂ x)
    (hG₂ : ∀ x, G₂ (inl k A A x) = ℓ₀ x ∧ G₂ (inr k A A x) = P₁₂ (Δ x))
    (R : completedTensor k A A) :
    IsUniversalRMatrix k Δ R ↔ IsUnit R ∧ (∀ x, R * Δ x = completedTensorComm k A A (Δ x) * R) ∧
      G₁ R = P₀₂ R * P₁₂ R ∧ G₂ R = P₀₂ R * P₀₁ R := by
  have e₁ := completedTensorMap_left_eq_mul_iff hc₁ (injective_left hT h₀₁ hc₁)
    (φ := Δ) (φ₁ := inl k A A) (φ₂ := inr k A A)
    (fun x => (hG₁ x).1) (fun x => (hG₁ x).2) (fun x => (h₀₂ x).1.trans (h₀₁ x).1.symm)
    (fun x => (h₀₂ x).2) (fun x => (h₁₂ x).1.trans (h₀₁ x).2.symm) (fun x => (h₁₂ x).2) R
  have e₂ := completedTensorMap_right_eq_mul_iff hc₂ (injective_right hT h₁₂ hc₂)
    (φ := Δ) (φ₁ := inr k A A) (φ₂ := inl k A A)
    (fun x => (hG₂ x).1) (fun x => (hG₂ x).2) (fun x => (h₀₂ x).1)
    (fun x => (h₀₂ x).2.trans (h₁₂ x).2.symm) (fun x => (h₀₁ x).1)
    (fun x => (h₀₁ x).2.trans (h₁₂ x).1.symm) R
  exact ⟨fun h => ⟨h.isUnit, h.mul_comul, e₁.1 h.comul_fst, e₂.1 h.comul_snd⟩,
    fun h => ⟨h.1, h.2.1, e₁.2 h.2.2.1, e₂.2 h.2.2.2⟩⟩

end Legs

end Hadic
