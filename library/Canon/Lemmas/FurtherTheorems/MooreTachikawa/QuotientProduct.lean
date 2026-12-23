/-
Quotients of products of moment algebras.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Product

/-!
# Products of quotients

A quotient of a moment algebra consists of the functions fixed by some symmetries, modulo an ideal.
The product of two quotients is a quotient of the product, by the pairs of symmetries and the sum
of the two ideals.

## Main results

* `FurtherTheorems.MooreTachikawa.MomentAlgebra.IsQuotient.prod`: products of quotients.
-/

noncomputable section

open TensorProduct

namespace FurtherTheorems.MooreTachikawa

/-- An element of a tensor product that maps of the second factor fix has its second components in
every subspace that contains the vectors fixed by all of them. -/
theorem mem_range_lTensor_of_fixed {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {T : Set (W →ₗ[ℂ] W)} {p : Submodule ℂ W} (hp : ∀ w, (∀ f ∈ T, f w = w) → w ∈ p)
    {y : V ⊗[ℂ] W} (hy : ∀ f ∈ T, f.lTensor V y = y) :
    y ∈ LinearMap.range (p.subtype.lTensor V) := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ V
  let E := TensorProduct.equivFinsuppOfBasisLeft (N := W) b
  have hcoef : ∀ (f : W →ₗ[ℂ] W) (z : V ⊗[ℂ] W) m, E (f.lTensor V z) m = f (E z m) := fun f z m ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
    | tmul u v => simp [E]
  have hfix : ∀ m, E y m ∈ p := fun m ↦ hp _ fun f hf ↦ by rw [← hcoef, hy f hf]
  rw [← E.symm_apply_apply y, TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  exact Submodule.sum_mem _ fun m _ ↦ ⟨b m ⊗ₜ ⟨E y m, hfix m⟩, rfl⟩

/-- Operations on two images of each factor that lift compatibly lift to the products. -/
theorem exists_lift_map_map {A A' C C' F F' : Type} [CommRing A] [Algebra ℂ A] [CommRing A']
    [Algebra ℂ A'] [CommRing C] [Algebra ℂ C] [CommRing C'] [Algebra ℂ C'] [CommRing F]
    [Algebra ℂ F] [CommRing F'] [Algebra ℂ F'] {φ : F →ₐ[ℂ] A} {π : F →ₐ[ℂ] C} {φ' : F' →ₐ[ℂ] A'}
    {π' : F' →ₐ[ℂ] C'} {f : A →ₐ[ℂ] A} {g : C →ₐ[ℂ] C} {f' : A' →ₐ[ℂ] A'} {g' : C' →ₐ[ℂ] C'}
    (h : ∀ x, ∃ r, φ r = f (φ x) ∧ π r = g (π x))
    (h' : ∀ x, ∃ r, φ' r = f' (φ' x) ∧ π' r = g' (π' x)) (y : F ⊗[ℂ] F') :
    ∃ w, Algebra.TensorProduct.map φ φ' w =
        Algebra.TensorProduct.map f f' (Algebra.TensorProduct.map φ φ' y) ∧
      Algebra.TensorProduct.map π π' w =
        Algebra.TensorProduct.map g g' (Algebra.TensorProduct.map π π' y) := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp, by simp⟩
  | add y z hy hz =>
    obtain ⟨v, hv, hv'⟩ := hy
    obtain ⟨w, hw, hw'⟩ := hz
    exact ⟨v + w, by simp [hv, hw], by simp [hv', hw']⟩
  | tmul x x' =>
    obtain ⟨r, hr, hr'⟩ := h x
    obtain ⟨q, hq, hq'⟩ := h' x'
    exact ⟨r ⊗ₜ q, by simp [hr, hq], by simp [hr', hq']⟩

/-- Brackets on two images of each factor that lift compatibly lift to the products. -/
theorem exists_lift_bracket_bracket {A A' C C' F F' : Type} [CommRing A] [Algebra ℂ A] [CommRing A']
    [Algebra ℂ A'] [CommRing C] [Algebra ℂ C] [CommRing C'] [Algebra ℂ C'] [CommRing F]
    [Algebra ℂ F] [CommRing F'] [Algebra ℂ F'] {φ : F →ₐ[ℂ] A} {π : F →ₐ[ℂ] C} {φ' : F' →ₐ[ℂ] A'}
    {π' : F' →ₐ[ℂ] C'} {P : PoissonAlgebra ℂ A} {P' : PoissonAlgebra ℂ A'} {Q : PoissonAlgebra ℂ C}
    {Q' : PoissonAlgebra ℂ C'}
    (h : ∀ x y, ∃ r, φ r = P.bracket (φ x) (φ y) ∧ π r = Q.bracket (π x) (π y))
    (h' : ∀ x y, ∃ r, φ' r = P'.bracket (φ' x) (φ' y) ∧ π' r = Q'.bracket (π' x) (π' y))
    (y z : F ⊗[ℂ] F') :
    ∃ w, Algebra.TensorProduct.map φ φ' w = (P.tensorProduct P').bracket
        (Algebra.TensorProduct.map φ φ' y) (Algebra.TensorProduct.map φ φ' z) ∧
      Algebra.TensorProduct.map π π' w = (Q.tensorProduct Q').bracket
        (Algebra.TensorProduct.map π π' y) (Algebra.TensorProduct.map π π' z) := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp, by simp⟩
  | add y y' hy hy' =>
    obtain ⟨v, hv, hv'⟩ := hy
    obtain ⟨w, hw, hw'⟩ := hy'
    exact ⟨v + w, by simp only [map_add, LinearMap.add_apply, hv, hw],
      by simp only [map_add, LinearMap.add_apply, hv', hw']⟩
  | tmul x x' =>
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp, by simp⟩
    | add z z' hz hz' =>
      obtain ⟨v, hv, hv'⟩ := hz
      obtain ⟨w, hw, hw'⟩ := hz'
      exact ⟨v + w, by simp only [map_add, hv, hw], by simp only [map_add, hv', hw']⟩
    | tmul y y' =>
      obtain ⟨r, hr, hr'⟩ := h x y
      obtain ⟨q, hq, hq'⟩ := h' x' y'
      refine ⟨r ⊗ₜ (x' * y') + (x * y) ⊗ₜ q, ?_, ?_⟩
      · simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, hr, hq]
      · simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, hr', hq']

namespace MomentAlgebra

variable {S R S' R' T Q T' Q' : Type} [Monoid S] [AddCommGroup R] [Module ℂ R] [Monoid S']
  [AddCommGroup R'] [Module ℂ R'] [Monoid T] [AddCommGroup Q] [Module ℂ Q] [Monoid T']
  [AddCommGroup Q'] [Module ℂ Q'] {ad : S →* Module.End ℂ R} {ad' : S' →* Module.End ℂ R'}
  {b : T →* Module.End ℂ Q} {b' : T' →* Module.End ℂ Q'} {M : MomentAlgebra ad}
  {M' : MomentAlgebra ad'} {N : MomentAlgebra b} {N' : MomentAlgebra b'}

/-- The functions on a product fixed by pairs of symmetries. -/
theorem mem_fixed_tensor_prod {t : Set S} {t' : Set S'} (ht : 1 ∈ t) (ht' : 1 ∈ t')
    {x : M.carrier ⊗[ℂ] M'.carrier} : x ∈ (M.tensor M').fixed (t ×ˢ t') ↔
      x ∈ (Algebra.TensorProduct.map (M.fixed t).val (M'.fixed t').val).range := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := mem_fixed_tensor.1 (mem_fixed.2 (by
      rintro _ ⟨s, hs, rfl⟩
      exact mem_fixed.1 hx (s, 1) ⟨hs, ht'⟩) : x ∈ (M.tensor M').fixed ((fun s ↦ (s, 1)) '' t))
    obtain ⟨z, hz⟩ := mem_range_lTensor_of_fixed (V := M.fixed t)
      (T := (fun s ↦ (M'.act s).toLinearMap) '' t') (p := Subalgebra.toSubmodule (M'.fixed t'))
      (y := y) (fun w hw ↦ mem_fixed.2 fun s hs ↦ hw _ ⟨s, hs, rfl⟩) (by
        rintro _ ⟨s, hs, rfl⟩
        refine (Module.Flat.rTensor_preserves_injective_linearMap (M := M'.carrier)
          (M.fixed t).val.toLinearMap Subtype.val_injective) ?_
        refine Eq.trans ?_ (mem_fixed.1 hx (1, s) ⟨ht, hs⟩)
        rw [tensor_act, map_one]
        generalize y = y
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul u v => rfl)
    refine ⟨z, ?_⟩
    rw [← hz]
    clear hz hx
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => rfl
  · rintro ⟨y, rfl⟩
    refine mem_fixed.2 fun s hs ↦ ?_
    refine DFunLike.congr_fun (Algebra.TensorProduct.ext' fun u v ↦
      congrArg₂ (· ⊗ₜ[ℂ] ·) (mem_fixed.1 u.2 s.1 hs.1) (mem_fixed.1 v.2 s.2 hs.2) :
        (Algebra.TensorProduct.map (M.act s.1) (M'.act s.2)).comp
          (Algebra.TensorProduct.map (M.fixed t).val (M'.fixed t').val) =
            Algebra.TensorProduct.map (M.fixed t).val (M'.fixed t').val) y

/-- A product of quotients is a quotient of the product. -/
theorem IsQuotient.prod {t : Set S} {t' : Set S'} {I : Ideal M.carrier} {I' : Ideal M'.carrier}
    {f : T → S} {g : Q → R} {f' : T' → S'} {g' : Q' → R'} (h : M.IsQuotient t I N f g)
    (h' : M'.IsQuotient t' I' N' f' g') (ht : 1 ∈ t) (ht' : 1 ∈ t') :
    (M.tensor M').IsQuotient (t ×ˢ t')
      (I.map (Algebra.TensorProduct.includeLeft : M.carrier →ₐ[ℂ] M.carrier ⊗[ℂ] M'.carrier) ⊔
        I'.map (Algebra.TensorProduct.includeRight : M'.carrier →ₐ[ℂ] M.carrier ⊗[ℂ] M'.carrier))
      (N.tensor N') (Prod.map f f') (Prod.map g g') := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨π', hπ'⟩ := h'
  obtain ⟨j, hj, hjπ⟩ := RightComodule.IsInvariantQuotient.exists_lift
    (⟨hπ.surjective, hπ.eq_zero_iff⟩ : RightComodule.IsInvariantQuotient (M.fixed t) I π)
  obtain ⟨j', hj', hjπ'⟩ := RightComodule.IsInvariantQuotient.exists_lift
    (⟨hπ'.surjective, hπ'.eq_zero_iff⟩ : RightComodule.IsInvariantQuotient (M'.fixed t') I' π')
  let Φ := Algebra.TensorProduct.map (M.fixed t).val (M'.fixed t').val
  have hΦ : Function.Injective Φ := TensorProduct.map_injective_of_flat_flat
    (M.fixed t).val.toLinearMap (M'.fixed t').val.toLinearMap Subtype.val_injective
      Subtype.val_injective
  have hJ : Function.Injective (Algebra.TensorProduct.map j j') :=
    TensorProduct.map_injective_of_flat_flat j.toLinearMap j'.toLinearMap hj hj'
  let F := (M.tensor M').fixed (t ×ˢ t')
  let e := AlgEquiv.ofInjective Φ hΦ
  let φ : F →ₐ[ℂ] Φ.range := F.val.codRestrict _ fun x ↦ (mem_fixed_tensor_prod ht ht').1 x.2
  let l : M.fixed t ⊗[ℂ] M'.fixed t' → F := fun y ↦ ⟨Φ y, (mem_fixed_tensor_prod ht ht').2 ⟨y, rfl⟩⟩
  let ρ := (Algebra.TensorProduct.map π π').comp (e.symm.toAlgHom.comp φ)
  have hl : ∀ y, ρ (l y) = Algebra.TensorProduct.map π π' y := fun y ↦
    congrArg _ (e.symm_apply_apply y)
  have lift : ∀ x, ∃ y, x = l y := fun x ↦
    let ⟨y, hy⟩ := (mem_fixed_tensor_prod ht ht').1 x.2
    ⟨y, Subtype.ext hy.symm⟩
  refine ⟨ρ, fun z ↦ ?_, fun x ↦ ?_, fun x x' ↦ ?_, fun s x ↦ ?_, fun c x ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := Algebra.TensorProduct.map_surjective π π' hπ.surjective hπ'.surjective z
    exact ⟨l y, hl y⟩
  · obtain ⟨y, rfl⟩ := lift x
    have key : Algebra.TensorProduct.map j j' (Algebra.TensorProduct.map π π' y) =
        Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ I) (Ideal.Quotient.mkₐ ℂ I') (Φ y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a c => simp [Φ, hjπ, hjπ']
    have hk := Algebra.TensorProduct.map_ker (Ideal.Quotient.mkₐ ℂ I) (Ideal.Quotient.mkₐ ℂ I')
      Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
    rw [show RingHom.ker (Ideal.Quotient.mkₐ ℂ I) = I from Ideal.Quotient.mkₐ_ker ℂ I,
      show RingHom.ker (Ideal.Quotient.mkₐ ℂ I') = I' from Ideal.Quotient.mkₐ_ker ℂ I'] at hk
    rw [hl, ← hJ.eq_iff, map_zero, key, ← RingHom.mem_ker, hk]
  · obtain ⟨y, rfl⟩ := lift x
    obtain ⟨y', rfl⟩ := lift x'
    obtain ⟨w, hw, hw'⟩ := exists_lift_bracket_bracket (φ := (M.fixed t).val)
      (φ' := (M'.fixed t').val) hπ.bracket hπ'.bracket y y'
    exact ⟨l w, hw, by rw [hl, hw', hl, hl]⟩
  · obtain ⟨y, rfl⟩ := lift x
    obtain ⟨w, hw, hw'⟩ := exists_lift_map_map (φ := (M.fixed t).val) (φ' := (M'.fixed t').val)
      (hπ.act s.1) (hπ'.act s.2) y
    exact ⟨l w, hw, by rw [hl, hw', hl]; rfl⟩
  · obtain ⟨y, rfl⟩ := lift x
    obtain ⟨w, hw, hw'⟩ := exists_lift_map_map (φ := (M.fixed t).val) (φ' := (M'.fixed t').val)
      (hπ.scale c) (hπ'.scale c) y
    exact ⟨l w, hw, by rw [hl, hw', hl]⟩
  · obtain ⟨x, hx, hx'⟩ := hπ.moment r.1
    obtain ⟨y, hy, hy'⟩ := hπ'.moment r.2
    refine ⟨l (x ⊗ₜ 1 + 1 ⊗ₜ y), ?_, ?_⟩
    · simp [l, Φ, hx, hy]
    · rw [hl]
      simp [hx', hy']

/-- The ideal of the moments in a product of two sets. -/
theorem momentIdeal_tensor_prod {n : Set R} {n' : Set R'} (hn : 0 ∈ n) (hn' : 0 ∈ n') :
    (M.tensor M').momentIdeal (n ×ˢ n') =
      (M.momentIdeal n).map
          (Algebra.TensorProduct.includeLeft : M.carrier →ₐ[ℂ] M.carrier ⊗[ℂ] M'.carrier) ⊔
        (M'.momentIdeal n').map
          (Algebra.TensorProduct.includeRight : M'.carrier →ₐ[ℂ] M.carrier ⊗[ℂ] M'.carrier) := by
  rw [momentIdeal, momentIdeal, momentIdeal, Ideal.map_span, Ideal.map_span]
  refine le_antisymm (Ideal.span_le.2 ?_)
    (sup_le (Ideal.span_mono ?_) (Ideal.span_mono ?_))
  · rintro _ ⟨r, hr, rfl⟩
    exact add_mem
      (Ideal.mem_sup_left (Ideal.subset_span
        (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hr.1))))
      (Ideal.mem_sup_right (Ideal.subset_span
        (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hr.2))))
  · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨(r, 0), ⟨hr, hn'⟩, by simp⟩
  · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨(0, r), ⟨hn, hr⟩, by simp⟩

/-- The zero fibre of the moments of a product is the product of the zero fibres, also for the
reduced fibres. -/
theorem fibreIdeal_momentIdeal_tensor {reduced : Prop}
    (hfin : reduced → Algebra.FiniteType ℂ M'.carrier) {n : Set R} {n' : Set R'} (hn : 0 ∈ n)
    (hn' : 0 ∈ n') : fibreIdeal reduced ((M.tensor M').momentIdeal (n ×ˢ n')) =
      (fibreIdeal reduced (M.momentIdeal n)).map
          (Algebra.TensorProduct.includeLeft : M.carrier →ₐ[ℂ] M.carrier ⊗[ℂ] M'.carrier) ⊔
        (fibreIdeal reduced (M'.momentIdeal n')).map
          (Algebra.TensorProduct.includeRight : M'.carrier →ₐ[ℂ] M.carrier ⊗[ℂ] M'.carrier) := by
  rw [momentIdeal_tensor_prod hn hn']
  by_cases h : reduced
  · have := hfin h
    rw [fibreIdeal_of h, fibreIdeal_of h, fibreIdeal_of h]
    set I := M.momentIdeal n
    set I' := M'.momentIdeal n'
    have : IsReduced (M.carrier ⧸ I.radical) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp I.radical_isRadical
    have : IsReduced (M'.carrier ⧸ I'.radical) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp I'.radical_isRadical
    have : IsReduced ((M.carrier ⧸ I.radical) ⊗[ℂ] (M'.carrier ⧸ I'.radical)) :=
      GarsideBaxter.MooreTachikawa.isReduced_tensorProduct
    have hk := Algebra.TensorProduct.map_ker (Ideal.Quotient.mkₐ ℂ I.radical)
      (Ideal.Quotient.mkₐ ℂ I'.radical) Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
    rw [show RingHom.ker (Ideal.Quotient.mkₐ ℂ I.radical) = I.radical from
        Ideal.Quotient.mkₐ_ker ℂ _,
      show RingHom.ker (Ideal.Quotient.mkₐ ℂ I'.radical) = I'.radical from
        Ideal.Quotient.mkₐ_ker ℂ _] at hk
    refine le_antisymm (fun (x : M.carrier ⊗[ℂ] M'.carrier) ⟨k, hx⟩ ↦ ?_)
      (sup_le ((Ideal.map_radical_le _).trans (Ideal.radical_mono le_sup_left))
        ((Ideal.map_radical_le _).trans (Ideal.radical_mono le_sup_right)))
    replace hx := sup_le_sup (α := Ideal (M.carrier ⊗[ℂ] M'.carrier))
      (Ideal.map_mono Ideal.le_radical) (Ideal.map_mono Ideal.le_radical) hx
    rw [← hk, RingHom.mem_ker, map_pow] at hx
    exact hk.le (RingHom.mem_ker.mpr (IsReduced.eq_zero _ ⟨k, hx⟩))
  · rw [fibreIdeal_of_not h, fibreIdeal_of_not h, fibreIdeal_of_not h]

end MomentAlgebra

end FurtherTheorems.MooreTachikawa
