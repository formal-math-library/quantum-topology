import Canon.Lemmas.FurtherTheory.OblomkovRozansky.LeadingEquivalence

/-!
# Perturbation of a contraction

Let a homotopy contract the cochains of an equivariant factorization to those with values in a
smaller representation, up to an invertible operator.  Then the smaller representation carries a
factorization that is isomorphic to the given one in the homotopy category.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory FurtherTheory.EquivariantSplitting

namespace FurtherNotions.OblomkovRozansky

/-- The perturbation lemma in a ring: `e` is the projection of the contraction `h`, and `R` the
inverse of its Laplacian. -/
theorem perturbation {A : Type*} [Ring A] {D h e R : A} (hh : h * h = 0) (he : h * e = 0)
    (eh : e * h = 0) (ee : e * e = e) (hRL : R * (D * h + h * D + e) = 1)
    (hLR : (D * h + h * D + e) * R = 1) (hD : D * D * (h * R) = h * R * (D * D)) :
    (e * R * e = e ∧ e * R * D * e = e * D * R * e) ∧
      e * R * R * e = e ∧ R * e * D * R * e = D * R * e ∧ e * D * R * e * R = e * R * D ∧
        1 - R * e * R = D * (h * R) + h * R * D := by
  set L := D * h + h * D + e with hLdef
  have hhL : h * L = h * D * h := by
    rw [hLdef, mul_add, mul_add, he, ← mul_assoc h h, hh, zero_mul, add_zero, add_zero, mul_assoc]
  have hLh : L * h = h * D * h := by
    rw [hLdef, add_mul, add_mul, eh, mul_assoc D, hh, mul_zero, zero_add, add_zero]
  have hRh : R * h = h * R := by
    have := congrArg (fun x => R * x * R) (hhL.trans hLh.symm)
    simp only [← mul_assoc] at this
    rwa [hRL, one_mul, mul_assoc (R * h), hLR, mul_one] at this
  set k := h * R with hk
  have hek : e * k = 0 := by rw [hk, ← mul_assoc, eh, zero_mul]
  have hke : k * e = 0 := by rw [← hRh, mul_assoc, he, mul_zero]
  have hhk : h * k = 0 := by rw [hk, ← mul_assoc, hh, zero_mul]
  have hkk : k * k = 0 := (congrArg (· * k) hRh.symm).trans (by rw [mul_assoc, hhk, mul_zero])
  have hhDk : h * D * k = h := by rw [hk, ← mul_assoc, ← hhL, mul_assoc, hLR, mul_one]
  have hkDk : k * D * k = k := (congrArg (· * D * k) hRh.symm).trans (by
    rw [mul_assoc R, mul_assoc R, hhDk, hRh])
  set π := 1 - D * k - k * D with hπ
  have hDπ : D * π = π * D := by
    rw [hπ, mul_sub, mul_sub, sub_mul, sub_mul, mul_one, one_mul, ← mul_assoc, hD]
    noncomm_ring
  have hhπ : h * π = 0 := by
    rw [hπ, mul_sub, mul_sub, mul_one, ← mul_assoc, hhDk, ← mul_assoc, hhk]
    simp
  have heR : e * R = e * π := by
    have h₁ : e * L = e * D * h + e := by
      rw [hLdef, mul_add, mul_add, ee, ← mul_assoc, ← mul_assoc, eh, zero_mul, add_zero]
    have h₂ := congrArg (· * R) h₁
    simp only [mul_assoc, hLR, add_mul, mul_one] at h₂
    rw [hπ, mul_sub, mul_sub, mul_one, ← mul_assoc e k, hek, zero_mul, sub_zero, hk]
    exact eq_sub_of_add_eq' h₂.symm
  have hRe : R * e = π * e := by
    have h₁ : L * e = h * D * e + e := by
      rw [hLdef, add_mul, add_mul, ee, mul_assoc D, he, mul_zero, zero_add]
    have h₂ := congrArg (R * ·) h₁
    simp only [← mul_assoc, hRL, mul_add, one_mul, hRh] at h₂
    rw [hπ, sub_mul, sub_mul, one_mul, mul_assoc D, hke, mul_zero, sub_zero]
    exact eq_sub_of_add_eq' h₂.symm
  have hππ : π * π = π := by
    have h₁ : k * D * (D * k) = 0 := by
      rw [mul_assoc, ← mul_assoc D, hD, ← mul_assoc, hkk, zero_mul]
    have h₂ : (D * k + k * D) * (D * k + k * D) = D * k + k * D := by
      rw [mul_add, add_mul, add_mul, h₁, add_zero, mul_assoc D, ← mul_assoc k, hkDk, mul_assoc D,
        ← mul_assoc k k, hkk, zero_mul, mul_zero, zero_add, ← mul_assoc (k * D), hkDk]
    have h₃ : π = 1 - (D * k + k * D) := by rw [hπ, sub_sub]
    rw [h₃, mul_sub, sub_mul, sub_mul, h₂]
    simp
  have hReR : R * e * R = π := by
    have h₁ : L * π = e * R := by
      rw [hLdef, add_mul, add_mul, mul_assoc D, hhπ, mul_zero, mul_assoc h, hDπ, ← mul_assoc h,
        hhπ, zero_mul, zero_add, zero_add, heR]
    rw [mul_assoc, ← h₁, ← mul_assoc, hRL, one_mul]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [heR, hπ, mul_sub, mul_sub, sub_mul, sub_mul, mul_one, ee, ← mul_assoc e k, hek, zero_mul,
      zero_mul, sub_zero, mul_assoc, mul_assoc D, hke, mul_zero, mul_zero, sub_zero]
  · rw [heR, mul_assoc e, ← hDπ, mul_assoc (e * D), hRe]
    simp only [mul_assoc]
  · rw [mul_assoc (e * R), heR, hRe, ← mul_assoc, mul_assoc e, hππ, hπ, mul_sub, mul_sub, sub_mul,
      sub_mul, mul_one, ee, ← mul_assoc e k, hek, zero_mul, zero_mul, sub_zero, mul_assoc,
      mul_assoc D, hke, mul_zero, mul_zero, sub_zero]
  · calc R * e * D * R * e = R * e * D * (π * e) := by rw [mul_assoc (R * e * D), hRe]
      _ = R * (e * π) * D * e := by simp only [mul_assoc, ← mul_assoc D π, hDπ]
      _ = D * R * e := by rw [← heR, ← mul_assoc R, hReR, ← hDπ, mul_assoc, ← hRe, mul_assoc]
  · rw [mul_assoc (e * D), mul_assoc (e * D), hReR, mul_assoc, hDπ, ← mul_assoc, heR]
  · rw [hReR, hπ]
    noncomm_ring

section Nilpotent

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {L : Module.End ℂ M}

theorem apply_geom_sum (k : ℕ) {m : M} (h : ((1 - L) ^ k) m = 0) :
    L ((∑ j ∈ Finset.range k, (1 - L) ^ j) m) = m := by
  have e := LinearMap.congr_fun (mul_neg_geom_sum (1 - L) k) m
  rw [sub_sub_cancel, Module.End.mul_apply, LinearMap.sub_apply, h, sub_zero] at e
  exact e

/-- An operator that differs from the identity by a locally nilpotent one is bijective. -/
theorem bijective_of_nilpotent (h : ∀ m, ∃ k : ℕ, ((1 - L) ^ k) m = 0) : Function.Bijective L := by
  refine ⟨(injective_iff_map_eq_zero L).2 fun m hm => ?_, fun m => ?_⟩
  · obtain ⟨k, hk⟩ := h m
    have e : ∀ k : ℕ, ((1 - L) ^ k) m = m := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, hm]; simp
    rw [← hk, e]
  · obtain ⟨k, hk⟩ := h m
    exact ⟨_, apply_geom_sum k hk⟩

/-- The inverse preserves the subspaces that the difference from the identity preserves. -/
theorem symm_mem_of_nilpotent (h : ∀ m, ∃ k : ℕ, ((1 - L) ^ k) m = 0) {P : Submodule ℂ M}
    (hP : ∀ m ∈ P, (1 - L) m ∈ P) {m : M} (hm : m ∈ P) :
    (LinearEquiv.ofBijective L (bijective_of_nilpotent h)).symm m ∈ P := by
  obtain ⟨k, hk⟩ := h m
  rw [(LinearEquiv.symm_apply_eq (LinearEquiv.ofBijective L (bijective_of_nilpotent h))).2
    (apply_geom_sum k hk).symm, LinearMap.sum_apply]
  refine P.sum_mem fun j _ => ?_
  clear * - hP hm
  induction j with
  | zero => exact hm
  | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact hP _ ih

end Nilpotent

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

/-- A homotopy that contracts the cochains of a factorization to those of a representation, up to
a locally nilpotent operator. -/
structure Contraction (X : MixedFactorization S F) {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (σ : W →ₗ[ℂ] W) where
  /-- The inclusion of the smaller cochains. -/
  incl : S.cochains W →ₗ[ℂ] S.cochains X.carrier
  /-- The projection to the smaller cochains. -/
  proj : S.cochains X.carrier →ₗ[ℂ] S.cochains W
  /-- The homotopy. -/
  homotopy : Module.End ℂ (S.cochains X.carrier)
  isFormMap_incl : IsFormMap ⊤ 0 ρ σ X.rep X.sign incl
  isFormMap_proj : IsFormMap ⊤ 0 X.rep X.sign ρ σ proj
  isFormMap_homotopy : IsFormMap ⊤ (-1) X.rep X.sign X.rep X.sign homotopy
  proj_incl : ∀ m, proj (incl m) = m
  homotopy_incl : ∀ m, homotopy (incl m) = 0
  proj_homotopy : ∀ m, proj (homotopy m) = 0
  homotopy_homotopy : ∀ m, homotopy (homotopy m) = 0
  nilpotent : ∀ m, ∃ k : ℕ,
    ((1 - (cochainTotal X * homotopy + homotopy * cochainTotal X + incl ∘ₗ proj)) ^ k) m = 0

namespace Contraction

variable {X : MixedFactorization S F} {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W} (C : Contraction X ρ σ)

/-- The inverse of the Laplacian of the homotopy. -/
def inverse : Module.End ℂ (S.cochains X.carrier) :=
  (LinearEquiv.ofBijective _ (bijective_of_nilpotent C.nilpotent)).symm.toLinearMap

theorem isFormMap_inverse : IsFormMap ⊤ 0 X.rep X.sign X.rep X.sign C.inverse :=
  ((C.isFormMap_homotopy.anticommutator (isParityRep_rep X)
    (isHomogeneousFor_top X.homogeneous)).add
      (C.isFormMap_incl.comp C.isFormMap_proj)).symm (bijective_of_nilpotent C.nilpotent)

/-- The total operator on the smaller cochains. -/
def total : Module.End ℂ (S.cochains W) :=
  C.proj ∘ₗ C.inverse ∘ₗ cochainTotal X ∘ₗ C.incl

variable (hF : F ∈ S.ring)
include hF

theorem cochainTotal_mul_self (X : MixedFactorization S F) :
    cochainTotal X * cochainTotal X = mulC ⟨F, hF⟩ :=
  LinearMap.ext fun m => Subtype.ext (cochainTotal_cochainTotal X m)

theorem relations :
    let e := C.incl ∘ₗ C.proj
    let D := cochainTotal X
    (e * C.inverse * e = e ∧ e * C.inverse * D * e = e * D * C.inverse * e) ∧
      e * C.inverse * C.inverse * e = e ∧ C.inverse * e * D * C.inverse * e = D * C.inverse * e ∧
        e * D * C.inverse * e * C.inverse = e * C.inverse * D ∧
          1 - C.inverse * e * C.inverse =
            D * (C.homotopy * C.inverse) + C.homotopy * C.inverse * D := by
  have hRL : C.inverse * (cochainTotal X * C.homotopy + C.homotopy * cochainTotal X +
      C.incl ∘ₗ C.proj) = 1 :=
    LinearMap.ext (LinearEquiv.ofBijective _ (bijective_of_nilpotent C.nilpotent)).symm_apply_apply
  have hLR : (cochainTotal X * C.homotopy + C.homotopy * cochainTotal X +
      C.incl ∘ₗ C.proj) * C.inverse = 1 :=
    LinearMap.ext (LinearEquiv.ofBijective _ (bijective_of_nilpotent C.nilpotent)).apply_symm_apply
  refine perturbation (A := Module.End ℂ (S.cochains X.carrier)) (D := cochainTotal X)
    (h := C.homotopy) (e := C.incl ∘ₗ C.proj) (R := C.inverse) (LinearMap.ext C.homotopy_homotopy)
    (LinearMap.ext fun m => C.homotopy_incl _) (LinearMap.ext fun m => ?_)
    (LinearMap.ext fun m => congrArg C.incl (C.proj_incl _)) hRL hLR ?_
  · show C.incl (C.proj (C.homotopy m)) = 0
    rw [C.proj_homotopy, map_zero]
  · rw [cochainTotal_mul_self hF]
    exact LinearMap.ext fun m =>
      ((C.isFormMap_homotopy.comp C.isFormMap_inverse).map_mul ⟨F, hF⟩ m).symm

omit hF in
theorem incl_injective : Function.Injective C.incl :=
  Function.LeftInverse.injective C.proj_incl

theorem proj_inverse_incl (m : S.cochains W) : C.proj (C.inverse (C.incl m)) = m :=
  C.incl_injective (by
    have h := LinearMap.congr_fun (C.relations hF).1.1 (C.incl m)
    simp only [Module.End.mul_apply, LinearMap.comp_apply, C.proj_incl] at h
    exact h)

theorem total_apply (m : S.cochains W) :
    C.total m = C.proj (cochainTotal X (C.inverse (C.incl m))) :=
  C.incl_injective (by
    have h := LinearMap.congr_fun (C.relations hF).1.2 (C.incl m)
    simp only [Module.End.mul_apply, LinearMap.comp_apply, C.proj_incl] at h
    exact h)

theorem proj_inverse_inverse_incl (m : S.cochains W) :
    C.proj (C.inverse (C.inverse (C.incl m))) = m :=
  C.incl_injective (by
    have h := LinearMap.congr_fun (C.relations hF).2.1 (C.incl m)
    simp only [Module.End.mul_apply, LinearMap.comp_apply, C.proj_incl] at h
    exact h)

theorem inverse_incl_total (m : S.cochains W) :
    C.inverse (C.incl (C.total m)) = cochainTotal X (C.inverse (C.incl m)) := by
  have h := LinearMap.congr_fun (C.relations hF).2.2.1 (C.incl m)
  simp only [Module.End.mul_apply, LinearMap.comp_apply, C.proj_incl] at h
  rw [C.total_apply hF]
  exact h

theorem total_proj_inverse (m : S.cochains X.carrier) :
    C.total (C.proj (C.inverse m)) = C.proj (C.inverse (cochainTotal X m)) := by
  rw [C.total_apply hF]
  exact C.incl_injective (LinearMap.congr_fun (C.relations hF).2.2.2.1 m)

theorem sub_inverse_incl_proj_inverse (m : S.cochains X.carrier) :
    m - C.inverse (C.incl (C.proj (C.inverse m))) =
      cochainTotal X (C.homotopy (C.inverse m)) + C.homotopy (C.inverse (cochainTotal X m)) :=
  LinearMap.congr_fun (C.relations hF).2.2.2.2 m

theorem total_total (m : S.cochains W) : (C.total (C.total m)).1 = fun T z => F z • m.1 T z := by
  rw [C.total_apply hF (C.total m), C.inverse_incl_total hF]
  have h := LinearMap.congr_fun (cochainTotal_mul_self hF X) (C.inverse (C.incl m))
  rw [Module.End.mul_apply] at h
  rw [h, C.isFormMap_proj.map_mul, C.proj_inverse_incl hF]
  rfl

theorem isFormMap_total_sub (hW : IsParityRep R₀ ρ σ) :
    IsFormMap ⊤ 1 ρ σ ρ σ (C.total - ceC hW.rational) := by
  have hX := isParityRep_rep X
  have hf := C.isFormMap_inverse.comp C.isFormMap_incl
  have h₁ := C.isFormMap_proj.comp ((isFormMap_cochainTotal_sub X).comp hf)
  have h₂ := C.isFormMap_proj.comp (hf.commutator_ceC hW hX)
  have e : C.total - ceC hW.rational = C.proj ∘ₗ (cochainTotal X - ceC X.rational) ∘ₗ
      C.inverse ∘ₗ C.incl + C.proj ∘ₗ (ceC X.rational ∘ₗ C.inverse ∘ₗ C.incl -
        (-1 : ℂ) ^ (0 + 0 : ℤ) • (C.inverse ∘ₗ C.incl) ∘ₗ ceC hW.rational) := by
    refine LinearMap.ext fun m => ?_
    simp [C.total_apply hF, C.proj_inverse_incl hF]
  rw [e]
  exact h₁.add h₂

variable (hW : IsParityRep R₀ ρ σ)
  (hΦ : ∃ (N : ℕ) (Φ : ℕ → Submodule ℂ W), Φ 0 = ⊤ ∧ Φ N = ⊥ ∧ Antitone Φ ∧
    (∀ k h, ∀ w ∈ Φ k, ρ h w ∈ Φ k) ∧ (∀ k, ∀ w ∈ Φ k, σ w ∈ Φ k) ∧
      ∀ T : Finset (Root n ℓ), T ≠ ∅ → ∀ z k, ∀ w ∈ Φ k,
        operatorField (C.total - ceC hW.rational) T z w ∈ Φ (k + 1))

/-- The factorization on the smaller representation. -/
@[reducible]
def object : MixedFactorization S F :=
  ofTotal hW C.total (C.isFormMap_total_sub hF hW) (C.total_total hF) hΦ

/-- It is isomorphic to the given factorization in the homotopy category. -/
theorem nonempty_iso :
    Nonempty ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj
        (C.object hF hW hΦ) ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X) := by
  have hT := cochainTotal_ofTotal (F := F) hW C.total (C.isFormMap_total_sub hF hW)
    (C.total_total hF) hΦ
  let Z := C.object hF hW hΦ
  let f : Z ⟶ X := homOfCochainMap (C.inverse ∘ₗ C.incl)
    (C.isFormMap_inverse.comp C.isFormMap_incl) fun m =>
      (congrArg (fun x => C.inverse (C.incl x)) (hT m)).trans (C.inverse_incl_total hF m)
  let g : X ⟶ Z := homOfCochainMap (C.proj ∘ₗ C.inverse)
    (C.isFormMap_proj.comp C.isFormMap_inverse) fun m =>
      (C.total_proj_inverse hF m).symm.trans (hT _).symm
  let q : MixedFactorization S F ⥤ _ :=
    CategoryTheory.Quotient.functor EquivariantFactorization.homotopic
  have hid : ∀ (Z : MixedFactorization S F) m, cochainMap (𝟙 Z) m = m := fun Z m =>
    Subtype.ext (act_idField Z.sign_sign m.1)
  refine ⟨q.map f, q.map g, ?_, ?_⟩
  · rw [← Functor.map_comp, ← q.map_id]
    refine congrArg q.map (cochainMap_injective fun m => ?_)
    rw [cochainMap_comp, cochainMap_homOfCochainMap, cochainMap_homOfCochainMap, hid]
    exact C.proj_inverse_inverse_incl hF m
  · rw [← Functor.map_comp, ← q.map_id]
    refine (CategoryTheory.Quotient.sound _ ((homotopic_iff _ _).2
      ⟨C.homotopy ∘ₗ C.inverse, C.isFormMap_homotopy.comp C.isFormMap_inverse, fun m => ?_⟩)).symm
    rw [cochainMap_comp, cochainMap_homOfCochainMap, cochainMap_homOfCochainMap, hid]
    exact C.sub_inverse_incl_proj_inverse hF m

end Contraction

end FurtherNotions.OblomkovRozansky
