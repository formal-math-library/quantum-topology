/-
Excision for the homology of tensor products: the largest degrees.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.TensorHomology
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.DirectSum.Basis

/-!
# The algebra of excision

Two families of differential groups are given, with homology in degrees at most `a` and at most `b`.
If the sum of the homologies of all tensor products is the sum of the homologies of a third family,
by an isomorphism that respects degrees, then the third family has in degree `a + b` the homology of
the tensor product of the sums in degree `a` and in degree `b`.

## Main results

* `nonempty_addEquiv_subtype`: isomorphisms of direct sums restrict to parts that they respect.
* `nonempty_homology_lmap`: the homology of a direct sum is the direct sum of the homologies.
* `excision_of_addEquiv`: what follows for the groups in the largest degrees.
-/

open DirectSum LinearMap TensorProduct

noncomputable section

namespace FurtherProofs.MonopoleKnot

open Classical in
/-- The sum over a part of the summands is a direct summand. -/
private theorem exists_retraction {X : Type*} {M : X → Type*} [∀ x, AddCommGroup (M x)]
    (S : X → Prop) :
    ∃ (i : (⨁ x : {x // S x}, M x) →+ ⨁ x, M x) (r : (⨁ x, M x) →+ ⨁ x : {x // S x}, M x),
      (∀ w, r (i w) = w) ∧ (∀ v, r (DFinsupp.filter S v) = r v) ∧
        ∀ v, i (r v) = DFinsupp.filter S v := by
  let i : (⨁ x : {x // S x}, M x) →+ ⨁ x, M x := toAddMonoid fun x => of M x
  have hi : ∀ w x, i w x = if h : S x then w ⟨x, h⟩ else 0 := fun w x => by
    induction w using DirectSum.induction_on with
    | zero => simp
    | of x' y =>
      rw [toAddMonoid_of]
      obtain rfl | h := eq_or_ne x x'
      · simp [x'.2]
      · rw [of_eq_of_ne _ _ _ h]
        split_ifs with hx
        · exact (of_eq_of_ne (β := fun x : {x // S x} => M x) x' ⟨x, hx⟩ y fun h' =>
            h (congrArg Subtype.val h')).symm
        · rfl
    | add w w' h h' =>
      rw [map_add, DirectSum.add_apply, h, h']
      split_ifs <;> simp
  refine ⟨i, DFinsupp.subtypeDomainAddMonoidHom _ S, fun w => DFinsupp.ext fun x => ?_,
    fun v => DFinsupp.ext fun x => ?_, fun v => DFinsupp.ext fun x => ?_⟩
  · exact (hi w x).trans (dif_pos x.2)
  · exact (DFinsupp.filter_apply S x v).trans (if_pos x.2)
  · exact (hi _ x).trans (DFinsupp.filter_apply S x v).symm

open Classical in
/-- An isomorphism of direct sums that respects a part of the summands restricts to this part. -/
theorem nonempty_addEquiv_subtype {X K : Type*} [DecidableEq X] {M : X → Type*} {N : K → Type*}
    [∀ x, AddCommGroup (M x)] [∀ k, AddCommGroup (N k)] {S : X → Prop} {T : K → Prop}
    (E : (⨁ x, M x) ≃+ ⨁ k, N k) (hE : ∀ x y k, E (of M x y) k ≠ 0 → (S x ↔ T k)) :
    Nonempty ((⨁ x : {x // S x}, M x) ≃+ ⨁ k : {k // T k}, N k) := by
  obtain ⟨i, r, hri, hr, hir⟩ := exists_retraction (M := M) S
  obtain ⟨i', r', hri', hr', hir'⟩ := exists_retraction (M := N) T
  have h : ∀ v, E (DFinsupp.filter S v) = DFinsupp.filter T (E v) := fun v => by
    induction v using DirectSum.induction_on with
    | zero => simp
    | of x y =>
      refine (congrArg E (DFinsupp.filter_single S x y)).trans (DFinsupp.ext fun k => ?_)
      rw [DFinsupp.filter_apply]
      have := hE x y k
      change E (DFinsupp.single x y) k ≠ 0 → _ at this
      change _ = if T k then E (DFinsupp.single x y) k else 0
      by_cases h1 : S x <;> by_cases h2 : T k <;> simp_all
    | add v v' h h' =>
      exact (congrArg E (DFinsupp.filter_add S v v')).trans <| (map_add E _ _).trans <|
        (congrArg₂ _ h h').trans <| ((congrArg _ (map_add E v v')).trans
          (DFinsupp.filter_add T _ _)).symm
  exact ⟨(r'.comp (E.toAddMonoidHom.comp i)).toAddEquiv (r.comp (E.symm.toAddMonoidHom.comp i'))
    (AddMonoidHom.ext fun w => by simp [hir', ← h, hr, hri])
    (AddMonoidHom.ext fun w => by simp [hir, h, hr', hri'])⟩

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- The homology of a direct sum is the direct sum of the homologies. -/
theorem nonempty_homology_lmap {I : Type*} {A : I → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] [∀ i, Module.Free R (A i)] (d : ∀ i, Module.End R (A i)) :
    Nonempty (Homology (lmap d) ≃ₗ[R] ⨁ i, Homology (d i)) := by
  choose r hr using fun i => (d i).exists_comp_subtype_eq_of_free LinearMap.id
  have hr0 : ∀ i z (hz : d i z = 0), r i z = ⟨z, hz⟩ := fun i z hz =>
    LinearMap.congr_fun (hr i) ⟨z, hz⟩
  let φ : ker (lmap d) →ₗ[R] ⨁ i, Homology (d i) :=
    (lmap fun i => ((range (d i)).submoduleOf (ker (d i))).mkQ ∘ₗ r i) ∘ₗ (ker (lmap d)).subtype
  have hφ : Function.Surjective φ := fun w => by
    obtain ⟨u, rfl⟩ := (lmap_surjective fun i =>
      ((range (d i)).submoduleOf (ker (d i))).mkQ).2 (fun i => Submodule.mkQ_surjective _) w
    refine ⟨⟨lmap (fun i => (ker (d i)).subtype) u, DFinsupp.ext fun i => (u i).2⟩,
      DFinsupp.ext fun i => ?_⟩
    exact congrArg Submodule.Quotient.mk (hr0 i _ (u i).2)
  refine ⟨(Submodule.quotEquivOfEq _ _ (Submodule.ext fun z => ?_)).trans
    (LinearMap.quotKerEquivOfSurjective (M₂ := ⨁ i, Homology (d i)) φ hφ)⟩
  have hz : ∀ i, d i (z.1 i) = 0 := fun i => DFunLike.congr_fun (mem_ker.1 z.2) i
  have h1 : ∀ i, φ z i = Submodule.Quotient.mk ⟨z.1 i, hz i⟩ := fun i =>
    congrArg Submodule.Quotient.mk (hr0 i _ (hz i))
  have h2 : (z : ⨁ i, A i) ∈ range (lmap d) ↔ ∀ i, z.1 i ∈ range (d i) := by
    rw [range_lmap]
    exact ⟨fun h i => h i trivial, fun h i _ => h i⟩
  refine h2.trans (DFinsupp.ext_iff.trans (forall_congr' fun i => ?_)).symm
  exact (congrArg (· = 0) (h1 i)).to_iff.trans (Submodule.Quotient.mk_eq_zero _)

/-- The homology of the tensor product of two direct sums. -/
theorem nonempty_homology_tensor_lmap {I J : Type*} {A : I → Type*} {B : J → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module.Free R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] [∀ j, Module.Free R (B j)]
    {d ε : ∀ i, Module.End R (A i)} {e : ∀ j, Module.End R (B j)}
    {D : ∀ x : I × J, Module.End R (A x.1 ⊗[R] B x.2)}
    (hD : ∀ i j, D (i, j) = tensorDifferential (d i) (ε i) (e j)) :
    Nonempty (Homology (tensorDifferential (lmap d) (lmap ε) (lmap e)) ≃ₗ[R]
      ⨁ x, Homology (D x)) := by
  classical
  let u := TensorProduct.directSum R R A B
  have hu : lmap D ∘ₗ u.toLinearMap = u.toLinearMap ∘ₗ
      tensorDifferential (lmap d) (lmap ε) (lmap e) := by
    ext i a j b
    simp [tensorDifferential, u, hD]
  obtain ⟨v⟩ := nonempty_homology_equiv (p := u.symm.toLinearMap) (H := 0) hu
    (LinearMap.ext fun y => u.symm_apply_eq.2 <| by
      simpa using LinearMap.congr_fun hu (u.symm y))
    (LinearMap.ext fun y => u.symm_apply_apply y) (LinearMap.ext fun y => by simp)
  obtain ⟨w⟩ := nonempty_homology_lmap D
  exact ⟨v.symm ≪≫ₗ w⟩

/-- If the second factor has no homology, the tensor product has none. -/
theorem subsingleton_homology_tensor_right {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Module.Free R B] {d ε : Module.End R A} {e : Module.End R B}
    (hε : ε * ε = 1) (hdε : d * ε = -(ε * d)) (he : e * e = 0) (h : Subsingleton (Homology e)) :
    Subsingleton (Homology (tensorDifferential d ε e)) := by
  have := Submodule.free_of_free_of_isPrincipalIdealRing (range e)
  obtain ⟨k, hk⟩ := exists_contraction he (subsingleton_homology_iff.1 h)
  exact subsingleton_homology_iff.2 (ker_le_range_of_contraction (.refl R _) rfl <|
    (tensorDifferential_homotopy e k hε hdε).trans (by rw [hk, TensorProduct.map_one]))

open Classical in
/-- **The algebra of excision.**  If the homologies of the tensor products of two families of
differential groups add up to the homologies of a third family, and degrees are respected, then the
group `V` of the third family in the largest degree `a + b` is determined by the groups `V₁` and
`V₂` of the factors in the largest degrees: it is `V₁` if `V₂ = ℤ`, and `V₁` does not vanish over
the complex numbers unless `V` does. -/
theorem excision_of_addEquiv {I J K : Type*} {A : I → Type*} {B : J → Type*} {C : K → Type*}
    {P : I × J → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module.Free ℤ (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module.Free ℤ (B j)] [∀ k, AddCommGroup (C k)]
    [∀ x, AddCommGroup (P x)] {d ε : ∀ i, Module.End ℤ (A i)} {e : ∀ j, Module.End ℤ (B j)}
    {f : ∀ k, Module.End ℤ (C k)} {D' : ∀ x, Module.End ℤ (P x)}
    (hD' : ∀ i j, ∃ u : A i ⊗[ℤ] B j ≃ₗ[ℤ] P (i, j),
      D' (i, j) ∘ₗ u.toLinearMap = u.toLinearMap ∘ₗ tensorDifferential (d i) (ε i) (e j))
    (hd : ∀ i, d i * d i = 0) (hε : ∀ i, ε i * ε i = 1) (hdε : ∀ i, d i * ε i = -(ε i * d i))
    (he : ∀ j, e j * e j = 0) {p : I → ℤ} {q : J → ℤ} {r : K → ℤ} {a b : ℤ}
    (ha : ∀ i, a < p i → Subsingleton (Homology (d i)))
    (hb : ∀ j, b < q j → Subsingleton (Homology (e j)))
    (E : (⨁ x : I × J, Homology (D' x)) ≃+ ⨁ k, Homology (f k))
    (hE : ∀ x y k, E (DirectSum.of _ x y) k ≠ 0 → p x.1 + q x.2 = r k)
    {V₁ V₂ V : Type*} [AddCommGroup V₁] [Module ℤ V₁] [AddCommGroup V₂] [Module ℤ V₂]
    [AddCommGroup V] [Module ℤ V]
    (h₁ : Nonempty ((⨁ i : {i // p i = a}, Homology (d i)) ≃+ V₁))
    (h₂ : Nonempty ((⨁ j : {j // q j = b}, Homology (e j)) ≃+ V₂))
    (h : Nonempty ((⨁ k : {k // r k = a + b}, Homology (f k)) ≃+ V)) :
    (Nonempty (V₂ ≃ₗ[ℤ] ℤ) → Nonempty (V ≃ₗ[ℤ] V₁)) ∧
      (Nonempty (V ≃ₗ[ℤ] ℤ) → Nonempty (V₁ ≃ₗ[ℤ] ℤ)) ∧
      (Nontrivial (ℂ ⊗[ℤ] V) → Nontrivial (ℂ ⊗[ℤ] V₁)) := by
  obtain rfl : ‹Module ℤ V₁› = AddCommGroup.toIntModule V₁ := Subsingleton.elim _ _
  obtain rfl : ‹Module ℤ V₂› = AddCommGroup.toIntModule V₂ := Subsingleton.elim _ _
  obtain rfl : ‹Module ℤ V› = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  obtain ⟨h₁⟩ := h₁
  obtain ⟨h₂⟩ := h₂
  obtain ⟨h⟩ := h
  -- the homologies of the tensor products
  let D (x : I × J) : Module.End ℤ (A x.1 ⊗[ℤ] B x.2) :=
    tensorDifferential (d x.1) (ε x.1) (e x.2)
  have h0 (x : I × J) : Nonempty (Homology (D x) ≃ₗ[ℤ] Homology (D' x)) := by
    obtain ⟨u, hu⟩ := hD' x.1 x.2
    refine nonempty_homology_equiv (i := u.symm.toLinearMap) (p := u.toLinearMap) (H := 0) ?_
      hu.symm (LinearMap.ext u.apply_symm_apply) (LinearMap.ext fun v => by simp)
    exact LinearMap.ext fun v => u.injective <| (LinearMap.congr_fun hu (u.symm v)).symm.trans <|
      (congrArg (D' x) (u.apply_symm_apply v)).trans (u.apply_symm_apply _).symm
  let F (x : I × J) := (h0 x).some.toAddEquiv
  let G : (⨁ x, Homology (D x)) ≃+ ⨁ x, Homology (D' x) := DFinsupp.mapRange.addEquiv F
  -- the summands of the largest degree
  obtain ⟨E'⟩ := nonempty_addEquiv_subtype (S := fun x => p x.1 = a ∧ q x.2 = b)
    (T := fun k => r k = a + b) (G.trans E) fun x y k hk => by
      have h0 := hE x (F x y) k fun h => hk <| (congrArg (fun z => E z k)
        (DFinsupp.mapRange_single (hf := fun x => map_zero (F x)))).trans h
      have h1 : ¬ Subsingleton (Homology (D x)) := fun h1 =>
        hk (by rw [h1.elim y 0, map_zero, map_zero]; rfl)
      have h2 : ¬ a < p x.1 := fun h2 =>
        h1 (subsingleton_homology_tensor (hd _) (hdε _) (he _) (ha _ h2))
      have h3 : ¬ b < q x.2 := fun h3 =>
        h1 (subsingleton_homology_tensor_right (hε _) (hdε _) (he _) (hb _ h3))
      omega
  let d' := lmap fun i : {i // p i = a} => d i
  let ε' := lmap fun i : {i // p i = a} => ε i
  let e' := lmap fun j : {j // q j = b} => e j
  have hd' : d' * d' = 0 := LinearMap.ext fun z => DFinsupp.ext fun i =>
    LinearMap.congr_fun (hd i) (z i)
  have hε' : ε' * ε' = 1 := LinearMap.ext fun z => DFinsupp.ext fun i =>
    LinearMap.congr_fun (hε i) (z i)
  have hdε' : d' * ε' = -(ε' * d') := LinearMap.ext fun z => DFinsupp.ext fun i =>
    LinearMap.congr_fun (hdε i) (z i)
  have he' : e' * e' = 0 := LinearMap.ext fun z => DFinsupp.ext fun j =>
    LinearMap.congr_fun (he j) (z j)
  obtain ⟨u₁⟩ := nonempty_homology_lmap fun i : {i // p i = a} => d i
  obtain ⟨u₂⟩ := nonempty_homology_lmap fun j : {j // q j = b} => e j
  obtain ⟨u⟩ := nonempty_homology_tensor_lmap (d := fun i : {i // p i = a} => d i)
    (ε := fun i => ε i) (e := fun j : {j // q j = b} => e j) (D := fun x => D (x.1, x.2))
    fun i j => rfl
  let v₁ : Homology d' ≃ₗ[ℤ] V₁ := (u₁.toAddEquiv.trans h₁).toIntLinearEquiv
  let v₂ : Homology e' ≃ₗ[ℤ] V₂ := (u₂.toAddEquiv.trans h₂).toIntLinearEquiv
  let w : (⨁ x : {x : I × J // p x.1 = a ∧ q x.2 = b}, Homology (D x)) ≃+
      ⨁ x : {i // p i = a} × {j // q j = b}, Homology (D (x.1, x.2)) :=
    DirectSum.equivCongrLeft (β := fun x : {x : I × J // p x.1 = a ∧ q x.2 = b} => Homology (D x))
      (Equiv.subtypeProdEquivProd (p := fun i => p i = a) (q := fun j => q j = b))
  let v : Homology (tensorDifferential d' ε' e') ≃ₗ[ℤ] V :=
    (u.toAddEquiv.trans (w.symm.trans (E'.trans h))).toIntLinearEquiv
  refine ⟨fun ⟨w⟩ => ?_, fun ⟨w⟩ => ?_, fun hv => ?_⟩
  · obtain ⟨t⟩ := nonempty_homology_tensor_equiv (d := d') hε' hdε' he' ⟨v₂ ≪≫ₗ w⟩
    exact ⟨v.symm ≪≫ₗ t ≪≫ₗ v₁⟩
  · obtain ⟨t⟩ := nonempty_homology_equiv_of_tensor hd' hε' hdε' he' ⟨v ≪≫ₗ w⟩
    exact ⟨v₁.symm ≪≫ₗ t⟩
  · have := nontrivial_tensor_homology_of_tensor ℂ hd' hdε' he'
      (v.symm.lTensor ℂ).injective.nontrivial
    exact (v₁.lTensor ℂ).injective.nontrivial

end FurtherProofs.MonopoleKnot
