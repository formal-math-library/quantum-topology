/-
Products of universal R-matrices along commuting algebra maps.
-/
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.Hadic.Transport
import Canon.Lemmas.Hadic.TensorCommute

/-!
# Products of universal R-matrices

Let `N` be an algebra over `k⟦X⟧` with a coproduct `Δ : N → N ⊗̂ N`, and let `ι a : A a → N` be
a family of algebra maps from algebras with coproducts `Δ a`, compatible with the coproducts,
whose images commute with each other and together generate `N` topologically, in the sense
that two algebra maps from `N` to `N ⊗̂ N` are equal when they agree on the images of all the
`ι a`.  If `R a` is a universal R-matrix for `Δ a`, the ordered product of the elements
`(ι a ⊗̂ ι a) (R a)` is a universal R-matrix for `Δ` (`Hadic.IsUniversalRMatrix.list_prod`).

This is how the universal R-matrix of a quantum group whose Dynkin diagram is not connected
is obtained from those of its components.
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k]

section Commute

variable {S S' T : Type*} [Ring S] [Algebra k⟦X⟧ S] [Ring S'] [Algebra k⟦X⟧ S'] [Ring T]
  [Algebra k⟦X⟧ T]

/-- If the images of two algebra maps commute elementwise, then so do the images of the
induced maps of completions. -/
theorem commute_completionMap (f : S →ₐ[k⟦X⟧] T) (g : S' →ₐ[k⟦X⟧] T)
    (h : ∀ s s', Commute (f s) (g s')) (x : completion k S) (y : completion k S') :
    Commute (completionMap k f x) (completionMap k g y) := by
  refine completion_ext k T fun n => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 n)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.1 n)
  change (completionMap k f x).1 n * (completionMap k g y).1 n =
    (completionMap k g y).1 n * (completionMap k f x).1 n
  rw [completionMap_apply_mk k f x n a ha.symm, completionMap_apply_mk k g y n b hb.symm,
    ← map_mul, ← map_mul, (h a b).eq]

variable {A A' B B' D E : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring A'] [Algebra k⟦X⟧ A'] [Ring B]
  [Algebra k⟦X⟧ B] [Ring B'] [Algebra k⟦X⟧ B'] [Ring D] [Algebra k⟦X⟧ D] [Ring E] [Algebra k⟦X⟧ E]

/-- If the images of `f` and `f'` commute elementwise and the images of `g` and `g'` commute
elementwise, then the images of `f ⊗̂ g` and `f' ⊗̂ g'` commute elementwise. -/
theorem commute_completedTensorMap (f : A →ₐ[k⟦X⟧] D) (g : B →ₐ[k⟦X⟧] E) (f' : A' →ₐ[k⟦X⟧] D)
    (g' : B' →ₐ[k⟦X⟧] E) (hf : ∀ a a', Commute (f a) (f' a')) (hg : ∀ b b', Commute (g b) (g' b'))
    (x : completedTensor k A B) (y : completedTensor k A' B') :
    Commute (completedTensorMap k f g x) (completedTensorMap k f' g' y) := by
  refine commute_completionMap k _ _ (fun s s' => ?_) x y
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | tmul a b =>
    induction s' using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Commute.zero_right _
    | tmul a' b' =>
      change Algebra.TensorProduct.map f g (a ⊗ₜ[k⟦X⟧] b) *
          Algebra.TensorProduct.map f' g' (a' ⊗ₜ[k⟦X⟧] b') =
        Algebra.TensorProduct.map f' g' (a' ⊗ₜ[k⟦X⟧] b') *
          Algebra.TensorProduct.map f g (a ⊗ₜ[k⟦X⟧] b)
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, (hf a a').eq,
        (hg b b').eq]
    | add u v hu hv => rw [map_add]; exact hu.add_right hv
  | add u v hu hv => rw [map_add]; exact hu.add_left hv

end Commute

section Conj

variable {R S : Type*} [CommSemiring R] [Ring S] [Algebra R S]

/-- Conjugation `x ↦ u x u⁻¹` by a unit of an algebra, as an algebra map. -/
def unitConj (u : Sˣ) : S →ₐ[R] S where
  toFun x := u * x * ↑u⁻¹
  map_one' := by rw [mul_one, Units.mul_inv]
  map_mul' x y := by
    rw [mul_assoc (↑u * x), ← mul_assoc (↑u⁻¹ : S), ← mul_assoc (↑u⁻¹ : S), Units.inv_mul,
      one_mul, mul_assoc, mul_assoc, mul_assoc]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' x y := by rw [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

@[simp]
theorem unitConj_apply (u : Sˣ) (x : S) : unitConj (R := R) u x = u * x * ↑u⁻¹ :=
  rfl

end Conj

section ListProd

variable {M : Type*} [Monoid M] {J : Type*}

/-- The ordered product of the products `X a * Y a` over a list without duplicates is the
product of the `X a` times the product of the `Y a`, when `Y a` commutes with `X b` for
`a ≠ b`. -/
theorem list_prod_map_mul_of_commute (X Y : J → M) (l : List J) (hl : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Commute (Y a) (X b)) :
    (l.map fun a => X a * Y a).prod = (l.map X).prod * (l.map Y).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb : b ∉ l := (List.nodup_cons.1 hl).1
    have hc : Commute (Y b) (l.map X).prod :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        exact h b List.mem_cons_self a (List.mem_cons_of_mem _ ha) fun e => hb (e ▸ ha)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, ih (List.nodup_cons.1 hl).2 fun a ha c hc' hac =>
        h a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc') hac,
      mul_assoc, ← mul_assoc (Y b), hc.eq, mul_assoc, mul_assoc]

/-- A monoid homomorphism carries the product of a mapped list to the product of the list
mapped through the composite. -/
theorem map_list_map_prod {M' F : Type*} [Monoid M'] [FunLike F M M'] [MonoidHomClass F M M']
    (f : F) (g : J → M) (l : List J) : f (l.map g).prod = (l.map fun a => f (g a)).prod := by
  rw [map_list_prod, List.map_map]
  rfl

end ListProd

section Product

variable {N : Type*} [Ring N] [Algebra k⟦X⟧ N] {J : Type*} {A : J → Type*} [∀ a, Ring (A a)]
  [∀ a, Algebra k⟦X⟧ (A a)]

/-- An element `z` of `A a ⊗̂ A a` that a family member `R a` carries to `z'`, in the sense
`R a * z = z' * R a`, is carried in the same way by the ordered product of the images
`(ι b ⊗̂ ι b) (R b)` over a list without duplicates that contains `a`, when the images of the
maps `ι b` commute with each other. -/
theorem list_prod_completedTensorMap_mul (ι : ∀ a, A a →ₐ[k⟦X⟧] N)
    (hcomm : ∀ a b, a ≠ b → ∀ x y, Commute (ι a x) (ι b y))
    (R : ∀ a, completedTensor k (A a) (A a)) (l : List J) (hl : l.Nodup) {a : J} (ha : a ∈ l)
    {z z' : completedTensor k (A a) (A a)} (hz : R a * z = z' * R a) :
    (l.map fun b => completedTensorMap k (ι b) (ι b) (R b)).prod *
        completedTensorMap k (ι a) (ι a) z =
      completedTensorMap k (ι a) (ι a) z' *
        (l.map fun b => completedTensorMap k (ι b) (ι b) (R b)).prod := by
  have hne : ∀ (l' : List J), a ∉ l' → ∀ y : completedTensor k (A a) (A a),
      Commute (l'.map fun b => completedTensorMap k (ι b) (ι b) (R b)).prod
        (completedTensorMap k (ι a) (ι a) y) := by
    intro l' hl' y
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    have hba : b ≠ a := fun e => hl' (e ▸ hb)
    exact commute_completedTensorMap k _ _ _ _ (hcomm b a hba) (hcomm b a hba) _ _
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases hba : b = a
    · subst hba
      rw [mul_assoc, (hne l (List.nodup_cons.1 hl).1 z).eq, ← mul_assoc, ← map_mul, hz, map_mul,
        mul_assoc]
    · have ha' : a ∈ l := (List.mem_cons.1 ha).resolve_left fun e => hba e.symm
      rw [mul_assoc, ih (List.nodup_cons.1 hl).2 ha', ← mul_assoc, ← mul_assoc,
        (commute_completedTensorMap k _ _ _ _ (hcomm b a hba) (hcomm b a hba) (R b) z').eq]

/-- A map `ι : A → N` compatible with the coproducts carries the identity
`(Δ ⊗̂ id) R = R₁₃ R₂₃` of a universal R-matrix `R` of `A` to the same identity for
`(ι ⊗̂ ι) R`. -/
theorem IsUniversalRMatrix.map_comul_fst {A₀ : Type*} [Ring A₀] [Algebra k⟦X⟧ A₀]
    {ΔN : N →ₐ[k⟦X⟧] completedTensor k N N} {Δ₀ : A₀ →ₐ[k⟦X⟧] completedTensor k A₀ A₀}
    {ι₀ : A₀ →ₐ[k⟦X⟧] N} (hΔ : ΔN.comp ι₀ = (completedTensorMap k ι₀ ι₀).comp Δ₀)
    {R₀ : completedTensor k A₀ A₀} (hR : IsUniversalRMatrix k Δ₀ R₀) :
    completedTensorMap k ΔN (AlgHom.id k⟦X⟧ N) (completedTensorMap k ι₀ ι₀ R₀) =
      completedTensorMap k (inl k N N) (AlgHom.id k⟦X⟧ N) (completedTensorMap k ι₀ ι₀ R₀) *
        completedTensorMap k (inr k N N) (AlgHom.id k⟦X⟧ N) (completedTensorMap k ι₀ ι₀ R₀) := by
  have hid : (AlgHom.id k⟦X⟧ N).comp ι₀ = ι₀.comp (AlgHom.id k⟦X⟧ A₀) :=
    (AlgHom.id_comp ι₀).trans (AlgHom.comp_id ι₀).symm
  exact (completedTensorMap_completedTensorMap_eq k hΔ hid R₀).trans <|
    (congrArg (completedTensorMap k (completedTensorMap k ι₀ ι₀) ι₀) hR.comul_fst).trans <|
    (map_mul (completedTensorMap k (completedTensorMap k ι₀ ι₀) ι₀) _ _).trans <|
    congrArg₂ (· * ·)
      (completedTensorMap_completedTensorMap_eq k
        (completedTensorMap_comp_inl k ι₀ ι₀) hid.symm R₀)
      (completedTensorMap_completedTensorMap_eq k
        (completedTensorMap_comp_inr k ι₀ ι₀) hid.symm R₀)

/-- A map `ι : A → N` compatible with the coproducts carries the identity
`(id ⊗̂ Δ) R = R₁₃ R₁₂` of a universal R-matrix `R` of `A` to the same identity for
`(ι ⊗̂ ι) R`. -/
theorem IsUniversalRMatrix.map_comul_snd {A₀ : Type*} [Ring A₀] [Algebra k⟦X⟧ A₀]
    {ΔN : N →ₐ[k⟦X⟧] completedTensor k N N} {Δ₀ : A₀ →ₐ[k⟦X⟧] completedTensor k A₀ A₀}
    {ι₀ : A₀ →ₐ[k⟦X⟧] N} (hΔ : ΔN.comp ι₀ = (completedTensorMap k ι₀ ι₀).comp Δ₀)
    {R₀ : completedTensor k A₀ A₀} (hR : IsUniversalRMatrix k Δ₀ R₀) :
    completedTensorMap k (AlgHom.id k⟦X⟧ N) ΔN (completedTensorMap k ι₀ ι₀ R₀) =
      completedTensorMap k (AlgHom.id k⟦X⟧ N) (inr k N N) (completedTensorMap k ι₀ ι₀ R₀) *
        completedTensorMap k (AlgHom.id k⟦X⟧ N) (inl k N N) (completedTensorMap k ι₀ ι₀ R₀) := by
  have hid : (AlgHom.id k⟦X⟧ N).comp ι₀ = ι₀.comp (AlgHom.id k⟦X⟧ A₀) :=
    (AlgHom.id_comp ι₀).trans (AlgHom.comp_id ι₀).symm
  exact (completedTensorMap_completedTensorMap_eq k hid hΔ R₀).trans <|
    (congrArg (completedTensorMap k ι₀ (completedTensorMap k ι₀ ι₀)) hR.comul_snd).trans <|
    (map_mul (completedTensorMap k ι₀ (completedTensorMap k ι₀ ι₀)) _ _).trans <|
    congrArg₂ (· * ·)
      (completedTensorMap_completedTensorMap_eq k hid.symm
        (completedTensorMap_comp_inr k ι₀ ι₀) R₀)
      (completedTensorMap_completedTensorMap_eq k hid.symm
        (completedTensorMap_comp_inl k ι₀ ι₀) R₀)

/-- For maps `ι₁`, `ι₂` into `N` with commuting images, the element `(ι₁ ⊗̂ ι₁) y` in the legs
`2, 3` of `(N ⊗̂ N) ⊗̂ N` commutes with the element `(ι₂ ⊗̂ ι₂) z` in the legs `1, 3`. -/
theorem commute_inr_id_inl_id {A₁ A₂ : Type*} [Ring A₁] [Algebra k⟦X⟧ A₁] [Ring A₂]
    [Algebra k⟦X⟧ A₂] (ι₁ : A₁ →ₐ[k⟦X⟧] N) (ι₂ : A₂ →ₐ[k⟦X⟧] N)
    (h : ∀ x y, Commute (ι₁ x) (ι₂ y)) (y : completedTensor k A₁ A₁)
    (z : completedTensor k A₂ A₂) :
    Commute
      (completedTensorMap k (inr k N N) (AlgHom.id k⟦X⟧ N) (completedTensorMap k ι₁ ι₁ y))
      (completedTensorMap k (inl k N N) (AlgHom.id k⟦X⟧ N) (completedTensorMap k ι₂ ι₂ z)) := by
  have e1 : completedTensorMap k (inr k N N) (AlgHom.id k⟦X⟧ N) (completedTensorMap k ι₁ ι₁ y) =
      completedTensorMap k ((inr k N N).comp ι₁) ((AlgHom.id k⟦X⟧ N).comp ι₁) y :=
    (AlgHom.congr_fun (completedTensorMap_comp k (inr k N N) ι₁ (AlgHom.id k⟦X⟧ N) ι₁) y).symm
  have e2 : completedTensorMap k (inl k N N) (AlgHom.id k⟦X⟧ N) (completedTensorMap k ι₂ ι₂ z) =
      completedTensorMap k ((inl k N N).comp ι₂) ((AlgHom.id k⟦X⟧ N).comp ι₂) z :=
    (AlgHom.congr_fun (completedTensorMap_comp k (inl k N N) ι₂ (AlgHom.id k⟦X⟧ N) ι₂) z).symm
  exact (congrArg₂ Commute e1 e2).mpr
    (commute_completedTensorMap k ((inr k N N).comp ι₁) ((AlgHom.id k⟦X⟧ N).comp ι₁)
      ((inl k N N).comp ι₂) ((AlgHom.id k⟦X⟧ N).comp ι₂)
      (fun a b => (commute_inl_inr k (ι₂ b) (ι₁ a)).symm) h y z)

/-- For maps `ι₁`, `ι₂` into `N` with commuting images, the element `(ι₁ ⊗̂ ι₁) y` in the legs
`1, 2` of `N ⊗̂ (N ⊗̂ N)` commutes with the element `(ι₂ ⊗̂ ι₂) z` in the legs `1, 3`. -/
theorem commute_id_inl_id_inr {A₁ A₂ : Type*} [Ring A₁] [Algebra k⟦X⟧ A₁] [Ring A₂]
    [Algebra k⟦X⟧ A₂] (ι₁ : A₁ →ₐ[k⟦X⟧] N) (ι₂ : A₂ →ₐ[k⟦X⟧] N)
    (h : ∀ x y, Commute (ι₁ x) (ι₂ y)) (y : completedTensor k A₁ A₁)
    (z : completedTensor k A₂ A₂) :
    Commute
      (completedTensorMap k (AlgHom.id k⟦X⟧ N) (inl k N N) (completedTensorMap k ι₁ ι₁ y))
      (completedTensorMap k (AlgHom.id k⟦X⟧ N) (inr k N N) (completedTensorMap k ι₂ ι₂ z)) := by
  have e1 : completedTensorMap k (AlgHom.id k⟦X⟧ N) (inl k N N) (completedTensorMap k ι₁ ι₁ y) =
      completedTensorMap k ((AlgHom.id k⟦X⟧ N).comp ι₁) ((inl k N N).comp ι₁) y :=
    (AlgHom.congr_fun (completedTensorMap_comp k (AlgHom.id k⟦X⟧ N) ι₁ (inl k N N) ι₁) y).symm
  have e2 : completedTensorMap k (AlgHom.id k⟦X⟧ N) (inr k N N) (completedTensorMap k ι₂ ι₂ z) =
      completedTensorMap k ((AlgHom.id k⟦X⟧ N).comp ι₂) ((inr k N N).comp ι₂) z :=
    (AlgHom.congr_fun (completedTensorMap_comp k (AlgHom.id k⟦X⟧ N) ι₂ (inr k N N) ι₂) z).symm
  exact (congrArg₂ Commute e1 e2).mpr
    (commute_completedTensorMap k ((AlgHom.id k⟦X⟧ N).comp ι₁) ((inl k N N).comp ι₁)
      ((AlgHom.id k⟦X⟧ N).comp ι₂) ((inr k N N).comp ι₂) h
      (fun a b => commute_inl_inr k (ι₁ a) (ι₂ b)) y z)

/-- **Products of universal R-matrices.**  Let `Δ` be a coproduct of an algebra `N` over
`k⟦X⟧`, and let `ι a : A a → N` be algebra maps from algebras with coproducts `Δ a` such that
`Δ (ι a x) = (ι a ⊗̂ ι a) (Δ a x)`, the images of `ι a` and `ι b` commute elementwise for
`a ≠ b`, and two algebra maps from `N` to `N ⊗̂ N` are equal as soon as they agree on the
images of the `ι a`, `a` in a list `l` without duplicates.  If `R a` is a universal R-matrix
for `Δ a`, for every `a`, then the ordered product over `l` of the elements
`(ι a ⊗̂ ι a) (R a)` is a universal R-matrix for `Δ`. -/
theorem IsUniversalRMatrix.list_prod (ΔN : N →ₐ[k⟦X⟧] completedTensor k N N)
    (Δ : ∀ a, A a →ₐ[k⟦X⟧] completedTensor k (A a) (A a)) (ι : ∀ a, A a →ₐ[k⟦X⟧] N)
    (hΔ : ∀ a x, ΔN (ι a x) = completedTensorMap k (ι a) (ι a) (Δ a x))
    (hcomm : ∀ a b, a ≠ b → ∀ x y, Commute (ι a x) (ι b y))
    (R : ∀ a, completedTensor k (A a) (A a)) (hR : ∀ a, IsUniversalRMatrix k (Δ a) (R a))
    (l : List J) (hl : l.Nodup)
    (hext : ∀ f g : N →ₐ[k⟦X⟧] completedTensor k N N,
      (∀ a ∈ l, ∀ x, f (ι a x) = g (ι a x)) → f = g) :
    IsUniversalRMatrix k ΔN (l.map fun a => completedTensorMap k (ι a) (ι a) (R a)).prod := by
  have hunit : IsUnit (l.map fun a => completedTensorMap k (ι a) (ι a) (R a)).prod :=
    List.prod_isUnit fun m hm => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hm
      exact (hR a).isUnit.map _
  have hΔ' : ∀ a, ΔN.comp (ι a) = (completedTensorMap k (ι a) (ι a)).comp (Δ a) := fun a =>
    AlgHom.ext fun x => hΔ a x
  refine ⟨hunit, ?_, ?_, ?_⟩
  · -- the intertwining identity, first on the images of the `ι a`, then everywhere
    obtain ⟨u, hu⟩ := hunit
    rw [← hu]
    have key : (unitConj u).comp ΔN = (completedTensorComm k N N).comp ΔN := by
      refine hext _ _ fun a ha x => ?_
      have h1 := list_prod_completedTensorMap_mul k ι hcomm R l hl ha ((hR a).mul_comul x)
      rw [← hu] at h1
      rw [AlgHom.comp_apply, AlgHom.comp_apply, unitConj_apply, hΔ a x, h1, mul_assoc,
        Units.mul_inv, mul_one]
      exact (AlgHom.congr_fun
        (completedTensorComm_comp_completedTensorMap k (ι a) (ι a)) (Δ a x)).symm
    intro x
    have h2 := AlgHom.congr_fun key x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, unitConj_apply] at h2
    rw [← h2, mul_assoc, Units.inv_mul, mul_one]
  · -- `(Δ ⊗̂ id) R = R₁₃ R₂₃`
    exact (map_list_map_prod (completedTensorMap k ΔN (AlgHom.id k⟦X⟧ N)) _ l).trans <|
      (congrArg List.prod (List.map_congr_left fun a _ =>
        (hR a).map_comul_fst k (hΔ' a))).trans <|
      (list_prod_map_mul_of_commute
        (fun a => completedTensorMap k (inl k N N) (AlgHom.id k⟦X⟧ N)
          (completedTensorMap k (ι a) (ι a) (R a)))
        (fun a => completedTensorMap k (inr k N N) (AlgHom.id k⟦X⟧ N)
          (completedTensorMap k (ι a) (ι a) (R a))) l hl fun a _ b _ hab =>
        commute_inr_id_inl_id k (ι a) (ι b) (hcomm a b hab) (R a) (R b)).trans <|
      congrArg₂ (· * ·)
        (map_list_map_prod (completedTensorMap k (inl k N N) (AlgHom.id k⟦X⟧ N)) _ l).symm
        (map_list_map_prod (completedTensorMap k (inr k N N) (AlgHom.id k⟦X⟧ N)) _ l).symm
  · -- `(id ⊗̂ Δ) R = R₁₃ R₁₂`
    exact (map_list_map_prod (completedTensorMap k (AlgHom.id k⟦X⟧ N) ΔN) _ l).trans <|
      (congrArg List.prod (List.map_congr_left fun a _ =>
        (hR a).map_comul_snd k (hΔ' a))).trans <|
      (list_prod_map_mul_of_commute
        (fun a => completedTensorMap k (AlgHom.id k⟦X⟧ N) (inr k N N)
          (completedTensorMap k (ι a) (ι a) (R a)))
        (fun a => completedTensorMap k (AlgHom.id k⟦X⟧ N) (inl k N N)
          (completedTensorMap k (ι a) (ι a) (R a))) l hl fun a _ b _ hab =>
        commute_id_inl_id_inr k (ι a) (ι b) (hcomm a b hab) (R a) (R b)).trans <|
      congrArg₂ (· * ·)
        (map_list_map_prod (completedTensorMap k (AlgHom.id k⟦X⟧ N) (inr k N N)) _ l).symm
        (map_list_map_prod (completedTensorMap k (AlgHom.id k⟦X⟧ N) (inl k N N)) _ l).symm

end Product

end Hadic
