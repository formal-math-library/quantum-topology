/-
Products of moment algebras.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Associativity
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Tensor
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.MomentAlgebra

/-!
# Products of moment algebras

The symmetries and the moments of a product are pairs.  A reduction of one factor is a reduction
of the product, and rearranging the factors respects all the structure.

## Main definitions

* `FurtherTheorems.MooreTachikawa.MomentAlgebra.tensor`: the product.

## Main results

* `FurtherTheorems.MooreTachikawa.MomentAlgebra.IsReduction.tensor`: reduction of one factor.
-/

noncomputable section

open TensorProduct

namespace FurtherTheorems.MooreTachikawa

variable {S R S' R' S'' R'' : Type} [Monoid S] [AddCommGroup R] [Module ℂ R] [Monoid S']
  [AddCommGroup R'] [Module ℂ R'] [Monoid S''] [AddCommGroup R''] [Module ℂ R'']

/-- The product of two actions on spaces of moments. -/
def adProd (ad : S →* Module.End ℂ R) (ad' : S' →* Module.End ℂ R') :
    S × S' →* Module.End ℂ (R × R') where
  toFun s := LinearMap.prodMap (ad s.1) (ad' s.2)
  map_one' := by ext <;> simp
  map_mul' s s' := by ext <;> simp

variable {ad : S →* Module.End ℂ R} {ad' : S' →* Module.End ℂ R'} {ad'' : S'' →* Module.End ℂ R''}

/-- The product acts on pairs. -/
@[simp]
theorem adProd_apply (s : S × S') (r : R × R') : adProd ad ad' s r = (ad s.1 r.1, ad' s.2 r.2) :=
  rfl

namespace MomentAlgebra

/-- A product of maps that respect brackets respects the bracket of the product. -/
theorem map_tensorProduct_bracket {A B A' B' : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
    [Algebra ℂ B] [CommRing A'] [Algebra ℂ A'] [CommRing B'] [Algebra ℂ B']
    {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B} {P' : PoissonAlgebra ℂ A'}
    {Q' : PoissonAlgebra ℂ B'} {f : A →ₐ[ℂ] A'} {g : B →ₐ[ℂ] B'}
    (hf : ∀ a b, f (P.bracket a b) = P'.bracket (f a) (f b))
    (hg : ∀ a b, g (Q.bracket a b) = Q'.bracket (g a) (g b)) (x y : A ⊗[ℂ] B) :
    Algebra.TensorProduct.map f g ((P.tensorProduct Q).bracket x y) =
      (P'.tensorProduct Q').bracket (Algebra.TensorProduct.map f g x)
        (Algebra.TensorProduct.map f g y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul a' b' =>
      simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, hf, hg]

/-- The product of two moment algebras. -/
abbrev tensor (M : MomentAlgebra ad) (N : MomentAlgebra ad') : MomentAlgebra (adProd ad ad') where
  carrier := M.carrier ⊗[ℂ] N.carrier
  poisson := M.poisson.tensorProduct N.poisson
  act :=
    { toFun := fun s ↦ Algebra.TensorProduct.map (M.act s.1) (N.act s.2)
      map_one' := by ext <;> simp
      map_mul' := fun s s' ↦ by ext <;> simp }
  act_bracket s := map_tensorProduct_bracket (M.act_bracket s.1) (N.act_bracket s.2)
  scale c := Algebra.TensorProduct.map (M.scale c) (N.scale c)
  act_scale s c a := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [M.act_scale, N.act_scale]
  moment := ((TensorProduct.mk ℂ M.carrier N.carrier).flip 1 ∘ₗ M.moment).coprod
    (TensorProduct.mk ℂ M.carrier N.carrier 1 ∘ₗ N.moment)
  act_moment s r := by simp [M.act_moment, N.act_moment]

variable {M : MomentAlgebra ad} {N : MomentAlgebra ad'}

/-- A pair of symmetries acts factorwise. -/
theorem tensor_act (s : S × S') (x : M.carrier ⊗[ℂ] N.carrier) :
    (M.tensor N).act s x = Algebra.TensorProduct.map (M.act s.1) (N.act s.2) x :=
  rfl

/-- The moment of a pair is the sum. -/
theorem tensor_moment (r : R × R') :
    (M.tensor N).moment r = M.moment r.1 ⊗ₜ 1 + 1 ⊗ₜ N.moment r.2 :=
  rfl

/-- The functions on a product fixed by symmetries of the first factor. -/
theorem mem_fixed_tensor {t : Set S} {x : M.carrier ⊗[ℂ] N.carrier} :
    x ∈ (M.tensor N).fixed ((fun s ↦ (s, 1)) '' t) ↔
      x ∈ (Algebra.TensorProduct.map (M.fixed t).val (AlgHom.id ℂ N.carrier)).range := by
  classical
  have hact : ∀ s x, (M.tensor N).act (s, 1) x =
      Algebra.TensorProduct.map (M.act s) (AlgHom.id ℂ N.carrier) x := fun s x ↦ by
    rw [tensor_act, map_one]
    rfl
  let b := Module.Basis.ofVectorSpace ℂ N.carrier
  let E := TensorProduct.equivFinsuppOfBasisRight (M := M.carrier) b
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hcoef : ∀ (f : M.carrier →ₐ[ℂ] M.carrier) (z : M.carrier ⊗[ℂ] N.carrier) m,
        E (Algebra.TensorProduct.map f (AlgHom.id ℂ N.carrier) z) m = f (E z m) := fun f z m ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
      | tmul u v => simp [E]
    have hinv : ∀ m, E x m ∈ M.fixed t := fun m ↦ mem_fixed.2 fun s hs ↦ by
      rw [← hcoef, ← hact, mem_fixed.1 hx _ ⟨s, hs, rfl⟩]
    rw [← E.symm_apply_apply x, TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    exact Subalgebra.sum_mem _ fun m _ ↦ ⟨(⟨E x m, hinv m⟩ : M.fixed t) ⊗ₜ b m, rfl⟩
  · rintro ⟨y, rfl⟩
    refine mem_fixed.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    refine (hact s _).trans (DFunLike.congr_fun (Algebra.TensorProduct.ext' fun u v ↦
      congrArg (· ⊗ₜ[ℂ] v) (mem_fixed.1 u.2 s hs) :
        (Algebra.TensorProduct.map (M.act s) (AlgHom.id ℂ N.carrier)).comp
          (Algebra.TensorProduct.map (M.fixed t).val (AlgHom.id ℂ N.carrier)) =
            Algebra.TensorProduct.map (M.fixed t).val (AlgHom.id ℂ N.carrier)) y)

/-- The radical of the ideal of moments of the first factor of a product. -/
theorem radical_momentIdeal_tensor [IsReduced N.carrier] [Algebra.FiniteType ℂ N.carrier]
    (n : Set R) : ((M.tensor N).momentIdeal ((fun r ↦ (r, 0)) '' n)).radical =
      (M.momentIdeal n).radical.map
        (Algebra.TensorProduct.includeLeft : M.carrier →ₐ[ℂ] M.carrier ⊗[ℂ] N.carrier) := by
  have hI : (M.tensor N).momentIdeal ((fun r ↦ (r, 0)) '' n) = (M.momentIdeal n).map
      (Algebra.TensorProduct.includeLeft : M.carrier →ₐ[ℂ] M.carrier ⊗[ℂ] N.carrier) := by
    rw [momentIdeal, momentIdeal, Ideal.map_span, Set.image_image, Set.image_image]
    exact congrArg Ideal.span (Set.image_congr' fun r ↦ by simp)
  rw [hI]
  refine le_antisymm (fun (x : M.carrier ⊗[ℂ] N.carrier) ⟨k, hk⟩ ↦ ?_) (Ideal.map_radical_le _)
  have : IsReduced (M.carrier ⧸ (M.momentIdeal n).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (M.momentIdeal n).radical_isRadical
  have : IsReduced ((M.carrier ⧸ (M.momentIdeal n).radical) ⊗[ℂ] N.carrier) :=
    GarsideBaxter.MooreTachikawa.isReduced_tensorProduct
  have hker := Algebra.TensorProduct.rTensor_ker (R := ℂ) (C := N.carrier)
    (Ideal.Quotient.mkₐ ℂ (M.momentIdeal n).radical) Ideal.Quotient.mk_surjective
  rw [show RingHom.ker (Ideal.Quotient.mkₐ ℂ (M.momentIdeal n).radical) =
    (M.momentIdeal n).radical from Ideal.Quotient.mkₐ_ker ℂ _] at hker
  have hx : x ^ k ∈ (M.momentIdeal n).radical.map
      (Algebra.TensorProduct.includeLeft : M.carrier →ₐ[ℂ] M.carrier ⊗[ℂ] N.carrier) :=
    Ideal.map_mono Ideal.le_radical hk
  rw [← hker, RingHom.mem_ker, map_pow] at hx
  exact hker.le (RingHom.mem_ker.mpr (IsReduced.eq_zero _ ⟨k, hx⟩))

/-- A reduction of one factor is a reduction of a product. -/
theorem IsReduction.tensor {t : Set S} {n : Set R} {f : S' → S} {g : R' → R}
    (h : M.IsReduction t n N f g) (P : MomentAlgebra ad'') [IsReduced P.carrier]
    [Algebra.FiniteType ℂ P.carrier] :
    (M.tensor P).IsReduction ((fun s ↦ (s, 1)) '' t) ((fun r ↦ (r, 0)) '' n) (N.tensor P)
      (Prod.map f id) (Prod.map g id) := by
  obtain ⟨π, hπ⟩ := h
  let Φ := Algebra.TensorProduct.map (M.fixed t).val (AlgHom.id ℂ P.carrier)
  obtain ⟨π', hπ', hπΦ⟩ := RightComodule.IsInvariantQuotient.exists_tensor
    (⟨hπ.surjective, hπ.eq_zero_iff⟩ : RightComodule.IsInvariantQuotient (M.fixed t)
      (M.momentIdeal n).radical π) P.carrier
  let T := (M.tensor P).fixed ((fun s ↦ (s, 1)) '' t)
  let φ : T →ₐ[ℂ] Φ.range := T.val.codRestrict _ fun x ↦ mem_fixed_tensor.1 x.2
  let l : M.fixed t ⊗[ℂ] P.carrier → T := fun y ↦ ⟨Φ y, mem_fixed_tensor.2 ⟨y, rfl⟩⟩
  have hl : ∀ y, π'.comp φ (l y) = Algebra.TensorProduct.map π (AlgHom.id ℂ P.carrier) y := hπΦ
  have lift : ∀ x, ∃ y, x = l y := fun x ↦
    let ⟨y, hy⟩ := mem_fixed_tensor.1 x.2
    ⟨y, Subtype.ext hy.symm⟩
  refine ⟨π'.comp φ, hπ'.1.comp fun z ↦ ⟨⟨z.1, mem_fixed_tensor.2 z.2⟩, Subtype.ext rfl⟩,
    fun x ↦ (hπ'.2 (φ x)).trans ?_, fun x x' ↦ ?_, fun s x ↦ ?_, fun c x ↦ ?_, fun r ↦ ?_⟩
  · rw [radical_momentIdeal_tensor]
    rfl
  · obtain ⟨y, rfl⟩ := lift x
    obtain ⟨y', rfl⟩ := lift x'
    obtain ⟨w, hw, hw'⟩ := TensorProduct.exists_lift_bracket (φ := (M.fixed t).val) P.poisson
      hπ.bracket y y'
    exact ⟨l w, hw, by rw [hl, hw', hl, hl]⟩
  · obtain ⟨y, rfl⟩ := lift x
    obtain ⟨w, hw, hw'⟩ := TensorProduct.exists_lift_map (φ := (M.fixed t).val) (hπ.act s.1)
      (P.act s.2) y
    exact ⟨l w, hw, by rw [hl, hw', hl]; rfl⟩
  · obtain ⟨y, rfl⟩ := lift x
    obtain ⟨w, hw, hw'⟩ := TensorProduct.exists_lift_map (φ := (M.fixed t).val) (hπ.scale c)
      (P.scale c) y
    exact ⟨l w, hw, by rw [hl, hw', hl]⟩
  · obtain ⟨x, hx, hx'⟩ := hπ.moment r.1
    refine ⟨l (x ⊗ₜ 1 + 1 ⊗ₜ P.moment r.2), ?_, ?_⟩
    · simp [l, Φ, hx]
    · rw [hl]
      simp [hx']

/-- Relabellings of the factors give one of the product. -/
theorem IsRelabelling.tensor {T T' Q Q' : Type} [Monoid T] [AddCommGroup Q] [Module ℂ Q]
    [Monoid T'] [AddCommGroup Q'] [Module ℂ Q'] {b : T →* Module.End ℂ Q}
    {b' : T' →* Module.End ℂ Q'} {M' : MomentAlgebra b} {N' : MomentAlgebra b'} {f : T → S}
    {g : Q → R} {f' : T' → S'} {g' : Q' → R'} (h : M.IsRelabelling M' f g)
    (h' : N.IsRelabelling N' f' g') :
    (M.tensor N).IsRelabelling (M'.tensor N') (Prod.map f f') (Prod.map g g') := by
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨e', h₁', h₂', h₃', h₄'⟩ := h'
  refine ⟨Algebra.TensorProduct.congr e e',
    map_tensorProduct_bracket (f := e.toAlgHom) (g := e'.toAlgHom) h₁ h₁', fun s a ↦ ?_,
    fun c a ↦ ?_, fun r ↦ by simp [h₄, h₄']⟩
  all_goals
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [h₂, h₂', h₃, h₃']

variable (M N) (P : MomentAlgebra ad'')

/-- Exchanging the factors of a product. -/
theorem tensor_comm : (M.tensor N).IsRelabelling (N.tensor M) Prod.swap Prod.swap := by
  refine ⟨Algebra.TensorProduct.comm ℂ M.carrier N.carrier,
    PoissonAlgebra.comm_tensorProduct_bracket M.poisson N.poisson, fun s a ↦ ?_, fun c a ↦ ?_,
    fun r ↦ by simp [add_comm]⟩
  all_goals
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp

/-- Rebracketing a product. -/
theorem tensor_assoc : ((M.tensor N).tensor P).IsRelabelling (M.tensor (N.tensor P))
    (fun s ↦ ((s.1, s.2.1), s.2.2)) fun r ↦ ((r.1, r.2.1), r.2.2) := by
  have hmap : ∀ (f : M.carrier →ₐ[ℂ] M.carrier) (g : N.carrier →ₐ[ℂ] N.carrier)
      (h : P.carrier →ₐ[ℂ] P.carrier) z,
      Algebra.TensorProduct.assoc ℂ ℂ ℂ M.carrier N.carrier P.carrier
          (Algebra.TensorProduct.map (Algebra.TensorProduct.map f g) h z) =
        Algebra.TensorProduct.map f (Algebra.TensorProduct.map g h)
          (Algebra.TensorProduct.assoc ℂ ℂ ℂ M.carrier N.carrier P.carrier z) := fun f g h z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u c =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
      | tmul a b => simp
  have hrot : ∀ z, Algebra.TensorProduct.assoc ℂ ℂ ℂ M.carrier N.carrier P.carrier z =
      Algebra.TensorProduct.comm ℂ (N.carrier ⊗[ℂ] P.carrier) M.carrier
        (TensorProduct.rotate M.carrier N.carrier P.carrier z) := fun z ↦
    ((Algebra.TensorProduct.comm ℂ M.carrier (N.carrier ⊗[ℂ] P.carrier)).symm_apply_apply _).symm
  refine ⟨Algebra.TensorProduct.assoc ℂ ℂ ℂ M.carrier N.carrier P.carrier, fun a b ↦ ?_,
    fun s a ↦ hmap _ _ _ a, fun c a ↦ hmap _ _ _ a, fun r ↦ ?_⟩
  · rw [hrot, hrot, hrot, TensorProduct.rotate_bracket M.poisson N.poisson P.poisson,
      PoissonAlgebra.comm_tensorProduct_bracket]
  · show Algebra.TensorProduct.assoc ℂ ℂ ℂ M.carrier N.carrier P.carrier
        ((M.moment r.1 ⊗ₜ 1 + 1 ⊗ₜ N.moment r.2.1) ⊗ₜ 1 + (1 ⊗ₜ 1) ⊗ₜ P.moment r.2.2) =
      M.moment r.1 ⊗ₜ (1 ⊗ₜ 1) + 1 ⊗ₜ (N.moment r.2.1 ⊗ₜ 1 + 1 ⊗ₜ P.moment r.2.2)
    simp [add_tmul, tmul_add, add_assoc]

/-- Rebracketing a product the other way. -/
theorem tensor_assoc_symm : (M.tensor (N.tensor P)).IsRelabelling ((M.tensor N).tensor P)
    (fun s ↦ (s.1.1, (s.1.2, s.2))) fun r ↦ (r.1.1, (r.1.2, r.2)) :=
  (tensor_assoc M N P).symm (fun _ ↦ rfl) fun _ ↦ rfl

/-- Exchanging the first two of three factors. -/
theorem tensor_left_comm : (M.tensor (N.tensor P)).IsRelabelling (N.tensor (M.tensor P))
    (fun s ↦ (s.2.1, (s.1, s.2.2))) fun r ↦ (r.2.1, (r.1, r.2.2)) :=
  (((tensor_assoc_symm M N P).trans ((tensor_comm M N).tensor P.isomorphic_refl)).trans
    (tensor_assoc N M P)).congr (fun _ ↦ rfl) fun _ ↦ rfl

/-- Exchanging the inner factors of a product of products. -/
theorem tensor_tensor_comm {T Q : Type} [Monoid T] [AddCommGroup Q] [Module ℂ Q]
    {b : T →* Module.End ℂ Q} (L : MomentAlgebra b) :
    ((M.tensor N).tensor (P.tensor L)).IsRelabelling ((M.tensor P).tensor (N.tensor L))
      (fun s ↦ ((s.1.1, s.2.1), (s.1.2, s.2.2))) fun r ↦ ((r.1.1, r.2.1), (r.1.2, r.2.2)) :=
  (((tensor_assoc M N (P.tensor L)).trans (M.isomorphic_refl.tensor (tensor_left_comm N P L))).trans
    (tensor_assoc_symm M P (N.tensor L))).congr (fun _ ↦ rfl) fun _ ↦ rfl

variable {M N} {P} in
/-- A reduction of the second factor is a reduction of a product. -/
theorem IsReduction.tensor_left {t : Set S} {n : Set R} {f : S' → S} {g : R' → R}
    (h : M.IsReduction t n N f g) (P : MomentAlgebra ad'') [IsReduced P.carrier]
    [Algebra.FiniteType ℂ P.carrier] :
    (P.tensor M).IsReduction ((fun s ↦ (1, s)) '' t) ((fun r ↦ (0, r)) '' n) (P.tensor N)
      (Prod.map id f) (Prod.map id g) := by
  have := ((tensor_comm P M).isReduction_iff.2 (h.tensor P)).relabel (tensor_comm N P)
  rwa [Set.image_image, Set.image_image] at this

end MomentAlgebra

end FurtherTheorems.MooreTachikawa
