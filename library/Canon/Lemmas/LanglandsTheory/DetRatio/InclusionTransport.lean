import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.RatioScalar

/-!
# Inclusions carried along an isomorphism of complexes

An inclusion with classes, followed by an isomorphism of the larger complex with another, is an
inclusion with the same classes, and the ratio of two such inclusions at the images of resolutions
is that of the two given ones.

## Main definitions

* `LanglandsTheory.transportInclusion`, `LanglandsTheory.transportClasses`

## Main results

* `LanglandsTheory.ratioMap_transportClasses`
-/

noncomputable section

universe u

open Matrix Module DetCohomology DetCohomology.Inclusion exteriorPower
open LanglandsSpectral LanglandsStatement.RankedDet

namespace LanglandsTheory

variable {R : Type u} [CommRing R] {M₀ M₁ N₀ N₁ P₀ P₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [AddCommGroup P₀] [AddCommGroup P₁] [Module R M₀]
  [Module R M₁] [Module R N₀] [Module R N₁] [Module R P₀] [Module R P₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁} {d₂ : P₀ →ₗ[R] P₁}
  {k₀ : N₀ ≃ₗ[R] P₀} {k₁ : N₁ ≃ₗ[R] P₁} (hk : ∀ m, d₂ (k₀ m) = k₁ (d' m))

/-- An inclusion followed by an isomorphism of complexes. -/
def transportInclusion (I : Inclusion d d') : Inclusion d d₂ where
  i₀ := k₀.toLinearMap ∘ₗ I.i₀
  i₁ := k₁.toLinearMap ∘ₗ I.i₁
  comm m := by simp [hk, I.comm]
  injective₀ := k₀.injective.comp I.injective₀
  injective₁ := k₁.injective.comp I.injective₁
  surjective₁ y := by
    obtain ⟨m, n, h⟩ := I.surjective₁ (k₁.symm y)
    exact ⟨m, k₀ n, by simp [hk, ← map_add, ← h]⟩

/-- An element of the new complex with differential in the subcomplex comes from one of the old. -/
theorem symm_mem_comap (I : Inclusion d d') {x : P₀}
    (h : x ∈ Submodule.comap d₂ (LinearMap.range (transportInclusion hk I).i₁)) :
    k₀.symm x ∈ Submodule.comap d' (LinearMap.range I.i₁) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, k₁.injective ?_⟩
  rw [← hk, k₀.apply_symm_apply]
  exact hm

variable {T : Type u} [AddCommGroup T] [Module R T] {I : Inclusion d d'}

/-- The classes of an inclusion followed by an isomorphism are those of the inclusion. -/
def transportClasses (P : Classes I T) : Classes (transportInclusion hk I) T where
  cls := P.cls ∘ₗ (k₀.symm.toLinearMap ∘ₗ Submodule.subtype _).codRestrict _
    fun x => symm_mem_comap hk I x.2
  surjective t := by
    obtain ⟨⟨x, m, hm⟩, rfl⟩ := P.surjective t
    refine ⟨⟨k₀ x, m, by simp [transportInclusion, hk, hm]⟩, ?_⟩
    exact congrArg P.cls (Subtype.ext (k₀.symm_apply_apply x))
  ker x := by
    refine (P.ker _).trans ⟨fun ⟨z, hz⟩ => ⟨z, ?_⟩, fun ⟨z, hz⟩ => ⟨z, ?_⟩⟩
    · show k₀ (I.i₀ z) = x.1
      exact (congrArg k₀ hz).trans (k₀.apply_symm_apply x.1)
    · show I.i₀ z = k₀.symm x.1
      rw [← hz]
      exact (k₀.symm_apply_apply _).symm

/-- The class of an element is that of the element it comes from. -/
theorem transportClasses_cls (P : Classes I T) (x) :
    (transportClasses hk P).cls x = P.cls ⟨k₀.symm x.1, symm_mem_comap hk I x.2⟩ :=
  rfl

section Ratio

variable {L₀ L₁ Q₀ Q₁ : Type u} [AddCommGroup L₀] [AddCommGroup L₁] [AddCommGroup Q₀]
  [AddCommGroup Q₁] [Module R L₀] [Module R L₁] [Module R Q₀] [Module R Q₁]
  [Module.Projective R N₁] [Module.Projective R L₁]
  {e' : L₀ →ₗ[R] L₁} {e₂ : Q₀ →ₗ[R] Q₁} {l₀ : L₀ ≃ₗ[R] Q₀} {l₁ : L₁ ≃ₗ[R] Q₁}
  (hl : ∀ m, e₂ (l₀ m) = l₁ (e' m)) {I' : Inclusion d e'} {T' : Type u} [AddCommGroup T']
  [Module R T'] {σ : R →+* R}

/-- The identity, semilinear over a map of rings that is the identity. -/
def idSemilinear (hσ : ∀ r, σ r = r) (M : Type u) [AddCommGroup M] [Module R M] : M →ₛₗ[σ] M where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by rw [hσ]

/-- It is the identity on exterior powers. -/
theorem semilinearMap_idSemilinear (hσ : ∀ r, σ r = r) {M : Type u} [AddCommGroup M] [Module R M]
    {n : ℕ} (x : ⋀[R]^n M) : semilinearMap σ n (idSemilinear hσ M) x = x := by
  induction (ιMulti_span R n M).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [semilinearMap_ιMulti]
    rfl
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => rw [map_smulₛₗ, hσ, hx]

/-- **The ratio of transported inclusions at images of resolutions is the ratio.** -/
theorem ratioMap_transportClasses (hσ : ∀ r, σ r = r) (P : Classes I T) (P' : Classes I' T')
    {n : ℕ} (a : Res d) (b : Res d') (b' : Res e') (β : Basis (Fin n) R T)
    (β' : Basis (Fin n) R T') {κ₀ : N₀ →+ P₀} {κ₁ : N₁ →+ P₁} {μ₀ : L₀ →+ Q₀} {μ₁ : L₁ →+ Q₁}
    (hκ₀ : σ.IsBaseChangeMap κ₀) (hκ₁ : σ.IsBaseChangeMap κ₁)
    (hκ : ∀ m, d₂ (κ₀ m) = κ₁ (d' m)) (hμ₀ : σ.IsBaseChangeMap μ₀) (hμ₁ : σ.IsBaseChangeMap μ₁)
    (hμ : ∀ m, e₂ (μ₀ m) = μ₁ (e' m)) (e₀ : ∀ m, k₀ m = κ₀ m) (e₁ : ∀ m, k₁ m = κ₁ m)
    (f₀ : ∀ m, l₀ m = μ₀ m) (f₁ : ∀ m, l₁ m = μ₁ m) :
    ratioMap (transportClasses hk P) (transportClasses hl P') a
        ⟨_, Approx.isQuis_mapAlong hκ₀ hκ₁ hκ b.2⟩ ⟨_, Approx.isQuis_mapAlong hμ₀ hμ₁ hμ b'.2⟩
        β β' =
      ratioMap P P' a b b' β β' := by
  have hj₁ : ∀ (r : R) (m : M₁), AddMonoidHom.id M₁ (r • m) = σ r • AddMonoidHom.id M₁ m :=
    fun r m => by rw [hσ]; rfl
  have hj : ∀ m, d (AddMonoidHom.id M₀ m) = AddMonoidHom.id M₁ (d m) := fun _ => rfl
  have hq : ∀ (x : Submodule.comap d' (LinearMap.range I.i₁))
      (h : κ₀ (x : N₀) ∈ Submodule.comap d₂ (LinearMap.range (transportInclusion hk I).i₁)),
      (transportClasses hk P).cls ⟨κ₀ x, h⟩ = idSemilinear hσ T (P.cls x) := fun x h =>
    congrArg P.cls (Subtype.ext (((congrArg k₀.symm (e₀ x.1)).symm).trans
      (k₀.symm_apply_apply x.1)))
  have hq' : ∀ (x : Submodule.comap e' (LinearMap.range I'.i₁))
      (h : μ₀ (x : L₀) ∈ Submodule.comap e₂ (LinearMap.range (transportInclusion hl I').i₁)),
      (transportClasses hl P').cls ⟨μ₀ x, h⟩ = idSemilinear hσ T' (P'.cls x) := fun x h =>
    congrArg P'.cls (Subtype.ext (((congrArg l₀.symm (f₀ x.1)).symm).trans
      (l₀.symm_apply_apply x.1)))
  have hi₀ : ∀ m, (transportInclusion hk I).i₀ (AddMonoidHom.id M₀ m) = κ₀ (I.i₀ m) :=
    fun m => e₀ _
  have hi₁ : ∀ m, (transportInclusion hk I).i₁ (AddMonoidHom.id M₁ m) = κ₁ (I.i₁ m) :=
    fun m => e₁ _
  have hi₀' : ∀ m, (transportInclusion hl I').i₀ (AddMonoidHom.id M₀ m) = μ₀ (I'.i₀ m) :=
    fun m => f₀ _
  have hi₁' : ∀ m, (transportInclusion hl I').i₁ (AddMonoidHom.id M₁ m) = μ₁ (I'.i₁ m) :=
    fun m => f₁ _
  have ha := isQuis_imageApprox hj₁ hj P (transportClasses hk P) hκ₀ hκ₁ hκ hi₀ hi₁ hq β β
    (fun _ => rfl) a
  refine LinearMap.ext fun x => ?_
  have h := semilinearMap_ratioMap P P' a b b' β β' (transportClasses hk P)
    (transportClasses hl P') hj₁ hj hκ₀ hκ₁ hκ hi₀ hi₁ hμ₀ hμ₁ hμ hi₀' hi₁' hq hq' β
    (fun _ => rfl) β' (fun _ => rfl) ha x
  rw [semilinearMap_idSemilinear, semilinearMap_idSemilinear] at h
  rw [h, ratioMap_change (transportClasses hk P) (transportClasses hl P') a ⟨_, ha⟩
    _ _ _ _ β β β' β', transition_self, transition_self, one_mul, one_smul]

end Ratio

end LanglandsTheory

end
