import Canon.LanglandsStatement.SemilinearTransfer

/-!
# Base changes of invertible modules

A semilinear map with spanning image between invertible modules is a base change: maps out of its
source extend uniquely, bilinear ones as well, and a map of the targets over a bijective map of
such sources is bijective.  Every invertible module has a base change along every map of rings.

## Main results

* `LanglandsSpectral.existsUnique_semilinear_extension`
* `LanglandsSpectral.exists_tensor_extension`
* `LanglandsSpectral.exists_baseChange_line`
-/

noncomputable section

universe u

open TensorProduct LanglandsStatement

namespace LanglandsSpectral

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {σ : R →+* S} {τ : S →+* T}
  {ν : R →+* T} {M M' N N' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']

/-- The tensor product of semilinear maps with spanning images has spanning image. -/
theorem span_range_tensorMap {i : M →ₛₗ[σ] N} {j : M' →ₛₗ[σ] N'}
    (hi : Submodule.span S (Set.range i) = ⊤) (hj : Submodule.span S (Set.range j) = ⊤) :
    Submodule.span S (Set.range (TensorProduct.map i j)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul y y' =>
    induction hi.ge (Submodule.mem_top (x := y)) using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      induction hj.ge (Submodule.mem_top (x := y')) using Submodule.span_induction with
      | mem y' hy' =>
        obtain ⟨x', rfl⟩ := hy'
        exact Submodule.subset_span ⟨x ⊗ₜ x', rfl⟩
      | zero => rw [tmul_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [tmul_add]; exact add_mem ha hb
      | smul c a _ ha => rw [tmul_smul]; exact Submodule.smul_mem _ c ha
    | zero => rw [zero_tmul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_tmul]; exact add_mem ha hb
    | smul c a _ ha => rw [← smul_tmul']; exact Submodule.smul_mem _ c ha

variable {P : Type u} [AddCommGroup P] [Module T P]

/-- Semilinear maps out of a tensor product agree when they do on products of spanning images. -/
theorem tensor_ext_of_span {i : M →ₛₗ[σ] N} {j : M' →ₛₗ[σ] N'}
    (hi : Submodule.span S (Set.range i) = ⊤) (hj : Submodule.span S (Set.range j) = ⊤)
    {f g : N ⊗[S] N' →ₛₗ[τ] P} (h : ∀ x y, f (i x ⊗ₜ j y) = g (i x ⊗ₜ j y)) : f = g := by
  refine LinearMap.ext_on (span_range_tensorMap hi hj) ?_
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y => exact h x y

/-- A map out of an invertible module extends uniquely along one with spanning image. -/
theorem existsUnique_semilinear_extension [Module.Invertible R M] [Module.Invertible S N]
    {i : M →ₛₗ[σ] N} (hi : Submodule.span S (Set.range i) = ⊤) (hν : ∀ r, ν r = τ (σ r))
    (l : M →ₛₗ[ν] P) : ∃! r : N →ₛₗ[τ] P, ∀ x, r (i x) = l x := by
  obtain ⟨h, ⟨hs, hh⟩, huniq⟩ := existsUnique_semilinear_factor (σ := σ) (τ := τ)
    i.toAddMonoidHom i.map_smulₛₗ hi l.toAddMonoidHom fun r x => by
      rw [LinearMap.toAddMonoidHom_coe, l.map_smulₛₗ, hν]
  exact ⟨{ toFun := h, map_add' := h.map_add, map_smul' := hs }, hh, fun r hr =>
    LinearMap.ext fun y => DFunLike.congr_fun (huniq r.toAddMonoidHom ⟨r.map_smulₛₗ, hr⟩) y⟩

/-- An extension of a map with spanning image has spanning image. -/
theorem span_range_of_comp {r : N →ₛₗ[τ] P} {i : M →ₛₗ[σ] N} {l : M →ₛₗ[ν] P}
    (hl : Submodule.span T (Set.range l) = ⊤) (h : ∀ x, r (i x) = l x) :
    Submodule.span T (Set.range r) = ⊤ :=
  top_unique (hl.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun x => ⟨i x, h x⟩)))

variable [Module.Invertible R M] [Module.Invertible S N] [Module.Invertible R M']
  [Module.Invertible S N'] {Q : Type u} [AddCommGroup Q] [Module R Q] {Q' : Type u}
  [AddCommGroup Q'] [Module S Q']

/-- A pairing of invertible modules extends along maps with spanning images. -/
theorem exists_tensor_extension {i : M →ₛₗ[σ] N} {j : M' →ₛₗ[σ] N'}
    (hi : Submodule.span S (Set.range i) = ⊤) (hj : Submodule.span S (Set.range j) = ⊤)
    (f : M ⊗[R] M' →ₗ[R] Q) (p : Q →ₛₗ[σ] Q') :
    ∃ g : N ⊗[S] N' →ₗ[S] Q', ∀ x y, g (i x ⊗ₜ j y) = p (f (x ⊗ₜ y)) := by
  obtain ⟨g, hg, -⟩ := existsUnique_semilinear_extension (τ := RingHom.id S) (ν := σ)
    (span_range_tensorMap hi hj) (fun _ => rfl) (p.comp f)
  exact ⟨g, fun x y => hg (x ⊗ₜ y)⟩

omit [Module.Invertible R M] [Module.Invertible R M'] in
/-- An extended pairing is bijective when the pairing is and the target is spanned by an
invertible module. -/
theorem bijective_of_tensor_extension [Module.Invertible S Q'] {i : M →ₛₗ[σ] N}
    {j : M' →ₛₗ[σ] N'} {f : M ⊗[R] M' →ₗ[R] Q} (hf : Function.Surjective f) {p : Q →ₛₗ[σ] Q'}
    (hp : Submodule.span S (Set.range p) = ⊤) {g : N ⊗[S] N' →ₗ[S] Q'}
    (hg : ∀ x y, g (i x ⊗ₜ j y) = p (f (x ⊗ₜ y))) : Function.Bijective g := by
  refine Module.Invertible.bijective_of_surjective (LinearMap.range_eq_top.1
    (top_unique (hp.ge.trans (Submodule.span_le.2 ?_))))
  rintro _ ⟨q, rfl⟩
  obtain ⟨t, rfl⟩ := hf q
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  | tmul x y => exact ⟨i x ⊗ₜ j y, hg x y⟩

/-- An invertible module has a base change. -/
theorem exists_baseChange_line (σ : R →+* S) (M : ModuleCat.{u} R) [Module.Invertible R M] :
    ∃ (N : ModuleCat.{u} S) (i : M →ₛₗ[σ] N),
      Module.Invertible S N ∧ Submodule.span S (Set.range i) = ⊤ := by
  let _ : Algebra R S := σ.toAlgebra
  let i : M →ₛₗ[σ] S ⊗[R] M :=
    { toFun := fun x => (1 : S) ⊗ₜ x
      map_add' := fun x y => tmul_add _ _ _
      map_smul' := fun r x => by
        rw [tmul_smul, smul_tmul', smul_tmul', Algebra.smul_def, smul_eq_mul]
        rfl }
  refine ⟨ModuleCat.of S (S ⊗[R] M), i, inferInstanceAs (Module.Invertible S (S ⊗[R] M)), ?_⟩
  refine Submodule.eq_top_iff'.2 fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul s x =>
    rw [show s ⊗ₜ[R] x = s • ((1 : S) ⊗ₜ[R] x) by rw [smul_tmul', smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ s (Submodule.subset_span ⟨x, rfl⟩)

end LanglandsSpectral
