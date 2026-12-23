/-
The unit object of a finite tensor category in characteristic zero has no self-extensions.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.DistinguishedObject.ExistsUnique
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.TensorCat.RadfordFourth.TensorCategory
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Self-extensions of the unit object in characteristic zero

Let `p : P ⟶ 𝟙` be a projective cover with kernel `κ : K ⟶ P`.  A morphism `φ : K ⟶ 𝟙`, that is, a
class in `Ext¹(𝟙, 𝟙)`, extends to `h : P ⊗ P ⟶ P`, and the failure of `h` to commute with
endomorphisms of the second factor is a derivation `D` of the algebra `End P`.  If `φ ≠ 0`, some
`x` has `D x = -1` up to a nilpotent.  The commutator of `D` with the multiplication by `x` is the
multiplication by `D x`, so its trace `-dim (End P)` is zero, which characteristic zero excludes.

## Main results

* `FurtherTheory.eq_zero_of_isNilpotent_derivation_sub`: a derivation of a finite-dimensional
  algebra in characteristic zero has no value that is a non-zero scalar up to a nilpotent.
* `FurtherTheory.ext_one_unit_eq_zero`: `Ext¹(𝟙, 𝟙) = 0` in a finite tensor category over a field
  of characteristic zero.
-/

noncomputable section

universe w t v u

open CategoryTheory MonoidalCategory Abelian Limits

namespace FurtherTheory

/-- In characteristic zero a derivation of a finite-dimensional algebra takes no value that is the
sum of a non-zero scalar and a nilpotent element. -/
theorem eq_zero_of_isNilpotent_derivation_sub {k : Type t} [Field k] [CharZero k] {A : Type v}
    [Ring A] [Algebra k A] [FiniteDimensional k A] [Nontrivial A] (D : A →ₗ[k] A)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) {x : A} {c : k}
    (hx : IsNilpotent (D x - algebraMap k A c)) : c = 0 := by
  have h1 : LinearMap.mulLeft k (D x) =
      D * LinearMap.mulLeft k x - LinearMap.mulLeft k x * D := by
    ext y
    simp [hD]
  have h2 : LinearMap.trace k A (LinearMap.mulLeft k (D x)) = 0 := by
    rw [h1, map_sub, LinearMap.trace_mul_comm, sub_self]
  have h3 : LinearMap.mulLeft k (D x) =
      LinearMap.mulLeft k (D x - algebraMap k A c) + c • LinearMap.id := by
    ext y
    simp [sub_mul, Algebra.smul_def]
  have h4 : IsNilpotent (LinearMap.mulLeft k (D x - algebraMap k A c)) := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by rw [LinearMap.pow_mulLeft, hn, LinearMap.mulLeft_zero_eq_zero]⟩
  have h5 := (LinearMap.isNilpotent_trace_of_isNilpotent h4).eq_zero
  rw [h3, map_add, h5, zero_add, map_smul, LinearMap.trace_id, smul_eq_mul, mul_eq_zero,
    Nat.cast_eq_zero] at h2
  exact h2.resolve_right Module.finrank_pos.ne'

section Cover

variable (k : Type t) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [CategoryTheory.IsFiniteAbelian k C] {P S : C} [Simple S] {p : P ⟶ S}

omit k [Field k] [Linear k C] [CategoryTheory.IsFiniteAbelian k C] in
/-- A projective cover of a simple object is not zero. -/
theorem cover_ne_zero (hp : IsUniversalProjectiveCover p) : p ≠ 0 := fun h0 => by
  have := hp.epi
  rw [h0] at this
  exact Simple.not_isZero S (IsZero.of_epi_zero P S)

include k in
/-- An endomorphism of a projective cover of a simple object that the cover kills is nilpotent. -/
theorem isNilpotent_of_comp_cover_eq_zero (hp : IsUniversalProjectiveCover p) {e : End P}
    (he : (e : P ⟶ P) ≫ p = 0) : IsNilpotent e := by
  refine (hp.isUnit_or_isNilpotent k e).resolve_left fun hu => cover_ne_zero hp ?_
  have : IsIso (e : P ⟶ P) := (isUnit_iff_isIso e).1 hu
  exact (cancel_epi (e : P ⟶ P)).1 (he.trans comp_zero.symm)

/-- When the endomorphisms of a simple object are the scalars, the morphisms to it from a
projective cover are the multiples of the covering morphism. -/
theorem exists_eq_smul_cover (hp : IsUniversalProjectiveCover p)
    (hS : Function.Surjective fun r : k => r • 𝟙 S) (a : P ⟶ S) : ∃ c : k, a = c • p := by
  have := hp.projective
  have := hp.epi
  have h0 : kernel.ι p ≫ a = 0 := by
    by_contra hne
    have : Epi (kernel.ι p ≫ a) := epi_of_nonzero_to_simple hne
    let e : P ⟶ P := Projective.factorThru p (kernel.ι p ≫ a) ≫ kernel.ι p
    have he : e ≫ a = p := by
      rw [Category.assoc]
      exact Projective.factorThru_comp _ _
    have he0 : e ≫ p = 0 := by rw [Category.assoc, kernel.condition, comp_zero]
    have : Epi a := epi_of_nonzero_to_simple fun h => hne (by rw [h, comp_zero])
    let f : P ⟶ P := Projective.factorThru a p
    have hf : f ≫ p = a := Projective.factorThru_comp _ _
    let u : End P := e ≫ f
    have hu : IsIso (e ≫ f) := by
      refine (isUnit_iff_isIso u).1
        ((hp.isUnit_or_isNilpotent k u).resolve_right fun ⟨n, hn⟩ => ?_)
      have hpow : ∀ j : ℕ, (u ^ j) ≫ p = p := by
        intro j
        induction j with
        | zero => exact Category.id_comp p
        | succ j ih => rw [pow_succ, End.mul_def, Category.assoc, ih, Category.assoc, hf, he]
      have h := hpow n
      rw [hn] at h
      exact cover_ne_zero hp (h.symm.trans zero_comp)
    have : Epi f := epi_of_epi e f
    have : FiniteDimensional k (P ⟶ P) := IsFiniteAbelian.finiteDimensional_hom P P
    have : IsIso f := isIso_of_epi_of_finiteDimensional_end k f
    have : IsIso e := IsIso.of_isIso_comp_right e f
    exact cover_ne_zero hp ((cancel_epi e).1 (he0.trans comp_zero.symm))
  have hex := ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (kernel.ι p) p (kernel.condition p)) (kernelIsKernel p)
  obtain ⟨c, hc⟩ := hS (hex.desc a h0)
  refine ⟨c, ?_⟩
  rw [← hex.g_desc a h0, ← hc, Linear.comp_smul, Category.comp_id]

end Cover

/-- An epimorphism and its kernel form a short exact sequence. -/
theorem shortExact_kernel_arrow {C : Type u} [Category.{v} C] [Abelian C] {X Y : C} (q : X ⟶ Y) [Epi q] :
    (ShortComplex.mk (kernel.ι q) q (kernel.condition q)).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel q)
    mono_f := inferInstance
    epi_g := inferInstance }

section Tensor

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] {P : C} (p : P ⟶ 𝟙_ C) [Epi p]

/-- The tensor product on the right with a fixed object keeps the kernel sequence exact. -/
theorem shortExact_kernel_whiskerRight (X : C) :
    ((ShortComplex.mk (kernel.ι p) p (kernel.condition p)).map (tensorRight X)).ShortExact :=
  have := preservesFiniteLimits_tensorRight_of_hasLeftDual X
  have := preservesFiniteColimits_tensorRight_of_hasRightDual X
  (shortExact_kernel_arrow p).map_of_exact (tensorRight X)

/-- The tensor product on the left with a fixed object keeps the kernel sequence exact. -/
theorem shortExact_kernel_whiskerLeft (X : C) :
    ((ShortComplex.mk (kernel.ι p) p (kernel.condition p)).map (tensorLeft X)).ShortExact :=
  have := preservesFiniteLimits_tensorLeft_of_hasRightDual X
  have := preservesFiniteColimits_tensorLeft_of_hasLeftDual X
  (shortExact_kernel_arrow p).map_of_exact (tensorLeft X)

/-- A morphism on `P ⊗ X` that vanishes on `K ⊗ X` factors through `X`. -/
theorem exists_whiskerRight_comp_eq {X Y : C} (f : P ⊗ X ⟶ Y) (hf : kernel.ι p ▷ X ≫ f = 0) :
    ∃ g : X ⟶ Y, p ▷ X ≫ (λ_ X).hom ≫ g = f := by
  have hS := shortExact_kernel_whiskerRight p X
  have := hS.epi_g
  obtain ⟨g, hg⟩ : ∃ g : 𝟙_ C ⊗ X ⟶ Y, p ▷ X ≫ g = f :=
    ⟨hS.exact.desc f hf, hS.exact.g_desc f hf⟩
  exact ⟨(λ_ X).inv ≫ g, by rw [Iso.hom_inv_id_assoc, hg]⟩

/-- A morphism on `X ⊗ P` that vanishes on `X ⊗ K` factors through `X`. -/
theorem exists_whiskerLeft_comp_eq {X Y : C} (f : X ⊗ P ⟶ Y) (hf : X ◁ kernel.ι p ≫ f = 0) :
    ∃ g : X ⟶ Y, X ◁ p ≫ (ρ_ X).hom ≫ g = f := by
  have hS := shortExact_kernel_whiskerLeft p X
  have := hS.epi_g
  obtain ⟨g, hg⟩ : ∃ g : X ⊗ 𝟙_ C ⟶ Y, X ◁ p ≫ g = f :=
    ⟨hS.exact.desc f hf, hS.exact.g_desc f hf⟩
  exact ⟨(ρ_ X).inv ≫ g, by rw [Iso.hom_inv_id_assoc, hg]⟩

/-- Tensoring on the right with a fixed object keeps an epimorphism onto the unit object. -/
theorem epi_whiskerRight_comp_leftUnitor (X : C) : Epi (p ▷ X ≫ (λ_ X).hom) := by
  have : Epi (p ▷ X) := (shortExact_kernel_whiskerRight p X).epi_g
  infer_instance

/-- As `P ⊗ P ⟶ P` splits, a morphism `φ : K ⟶ 𝟙` tensored with `P` extends to `P ⊗ P`. -/
theorem exists_cover_extension [Projective P] (φ : kernel p ⟶ 𝟙_ C) :
    ∃ h : P ⊗ P ⟶ P, kernel.ι p ▷ P ≫ h = φ ▷ P ≫ (λ_ P).hom := by
  have hP : Projective (𝟙_ C ⊗ P) := Projective.of_iso (λ_ P).symm inferInstance
  have : Projective
      ((ShortComplex.mk (kernel.ι p) p (kernel.condition p)).map (tensorRight P)).X₃ := hP
  let sp := (shortExact_kernel_whiskerRight p P).splittingOfProjective
  exact ⟨sp.r ≫ φ ▷ P ≫ (λ_ P).hom, sp.f_r_assoc _⟩

/-- The failure of such an extension to commute with the endomorphisms of the second factor is a
derivation of the algebra of endomorphisms of `P`. -/
theorem exists_derivation (k : Type t) [Field k] [Linear k C] [MonoidalLinear k C]
    {φ : kernel p ⟶ 𝟙_ C} {h : P ⊗ P ⟶ P}
    (hh : kernel.ι p ▷ P ≫ h = φ ▷ P ≫ (λ_ P).hom) :
    ∃ D : End P →ₗ[k] End P, (∀ x y, D (x * y) = D x * y + x * D y) ∧
      ∀ a : P ⟶ P, p ▷ P ≫ (λ_ P).hom ≫ D a = h ≫ a - P ◁ a ≫ h := by
  have := epi_whiskerRight_comp_leftUnitor p P
  have h0 : ∀ a : P ⟶ P, ∃ d : P ⟶ P, p ▷ P ≫ (λ_ P).hom ≫ d = h ≫ a - P ◁ a ≫ h := fun a => by
    refine exists_whiskerRight_comp_eq p _ ?_
    rw [Preadditive.comp_sub, reassoc_of% hh, ← whisker_exchange_assoc, hh,
      whisker_exchange_assoc, leftUnitor_naturality, sub_self]
  choose d hd using h0
  have hc : ∀ {a b : P ⟶ P}, p ▷ P ≫ (λ_ P).hom ≫ a = p ▷ P ≫ (λ_ P).hom ≫ b → a = b :=
    fun {a b} hab => (cancel_epi (p ▷ P ≫ (λ_ P).hom)).1 (by simpa only [Category.assoc] using hab)
  refine ⟨{ toFun := d, map_add' := fun a b => hc ?_, map_smul' := fun c a => hc ?_ },
    fun x y => hc ?_, hd⟩
  · change _ = _ ≫ _ ≫ (d a + d b)
    refine (hd ((a : P ⟶ P) + b)).trans ?_
    rw [Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add, hd, hd,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, add_sub_add_comm]
  · change _ = _ ≫ _ ≫ (c • d a)
    refine (hd (c • (a : P ⟶ P))).trans ?_
    rw [Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, hd, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, smul_sub]
  · change _ = _ ≫ _ ≫ ((y : P ⟶ P) ≫ d x + d y ≫ (x : P ⟶ P))
    refine (hd ((y : P ⟶ P) ≫ x)).trans ?_
    have h1 : p ▷ P ≫ (λ_ P).hom ≫ (y : P ⟶ P) ≫ d x = P ◁ (y : P ⟶ P) ≫ (h ≫ x - P ◁ x ≫ h) := by
      rw [← hd x, whisker_exchange_assoc, leftUnitor_naturality_assoc]
    have h2 : p ▷ P ≫ (λ_ P).hom ≫ d y ≫ (x : P ⟶ P) = (h ≫ y - P ◁ y ≫ h) ≫ x := by
      rw [← hd y, Category.assoc, Category.assoc]
    rw [Preadditive.comp_add, Preadditive.comp_add, h1, h2, Preadditive.comp_sub,
      Preadditive.sub_comp, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    abel

/-- In characteristic zero every morphism from the kernel of a projective cover of the unit object
to the unit object is zero. -/
theorem kernel_cover_hom_eq_zero (k : Type t) [Field k] [CharZero k] [Linear k C]
    [MonoidalLinear k C] [CategoryTheory.IsFiniteAbelian k C] [Simple (𝟙_ C)]
    (h1 : Function.Surjective fun r : k => r • 𝟙 (𝟙_ C)) (hp : IsUniversalProjectiveCover p)
    (φ : kernel p ⟶ 𝟙_ C) : φ = 0 := by
  have := hp.projective
  have : FiniteDimensional k (End P) := IsFiniteAbelian.finiteDimensional_hom P P
  have : Nontrivial (End P) :=
    ⟨⟨𝟙 P, 0, fun h => cover_ne_zero hp (by rw [← Category.id_comp p, h, zero_comp])⟩⟩
  obtain ⟨h, hh⟩ := exists_cover_extension p φ
  obtain ⟨D, hD, hDh⟩ := exists_derivation p k hh
  -- on `P ⊗ K` the functional `h ≫ p` is `p` tensored with some `θ : K ⟶ 𝟙`
  obtain ⟨θ, hθ⟩ := exists_whiskerRight_comp_eq p (P ◁ kernel.ι p ≫ h ≫ p) (by
    rw [← whisker_exchange_assoc, reassoc_of% hh, whisker_exchange_assoc,
      leftUnitor_naturality_assoc, kernel.condition, comp_zero, comp_zero])
  -- `θ` vanishes only if `φ` does
  have hθφ : θ = 0 → φ = 0 := fun h0 => by
    obtain ⟨χ, hχ⟩ := exists_whiskerLeft_comp_eq p (h ≫ p) (by
      rw [← hθ, h0, comp_zero, comp_zero])
    obtain ⟨c, hc⟩ := exists_eq_smul_cover k hp h1 χ
    have h2 : kernel p ◁ p ≫ (ρ_ (kernel p)).hom ≫ φ = kernel p ◁ p ≫ 0 := by
      rw [comp_zero, ← rightUnitor_naturality, ← unitors_equal, whisker_exchange_assoc,
        leftUnitor_naturality, ← reassoc_of% hh, ← hχ, ← whisker_exchange_assoc,
        rightUnitor_naturality_assoc, hc, Linear.comp_smul, kernel.condition, smul_zero, comp_zero,
        comp_zero]
    have : Epi (kernel p ◁ p) := (shortExact_kernel_whiskerLeft p (kernel p)).epi_g
    have h3 := (cancel_epi (kernel p ◁ p)).1 h2
    exact (cancel_epi (ρ_ (kernel p)).hom).1 (h3.trans comp_zero.symm)
  by_contra hφ
  have : Epi θ := epi_of_nonzero_to_simple fun h0 => hφ (hθφ h0)
  obtain ⟨g, hg⟩ : ∃ g : P ⟶ kernel p, g ≫ θ = p :=
    ⟨Projective.factorThru p θ, Projective.factorThru_comp p θ⟩
  -- the endomorphism `x` with `D x = -1` on the top
  have hx : (D (g ≫ kernel.ι p) : P ⟶ P) ≫ p = -p := by
    have := epi_whiskerRight_comp_leftUnitor p P
    refine (cancel_epi (p ▷ P ≫ (λ_ P).hom)).1 ?_
    have h4 := congrArg (fun f => f ≫ p) (hDh (g ≫ kernel.ι p))
    simp only [Category.assoc, Preadditive.sub_comp, kernel.condition, comp_zero, zero_sub,
      MonoidalCategory.whiskerLeft_comp] at h4
    rw [Category.assoc, h4, ← hθ, whisker_exchange_assoc, leftUnitor_naturality_assoc, hg,
      Preadditive.comp_neg, Category.assoc]
  have hnil : IsNilpotent (D (g ≫ kernel.ι p) - algebraMap k (End P) (-1)) := by
    refine isNilpotent_of_comp_cover_eq_zero k hp ((Preadditive.sub_comp _ _ p).trans ?_)
    have h5 : (algebraMap k (End P) (-1) : P ⟶ P) ≫ p = -p := by
      rw [Algebra.algebraMap_eq_smul_one]
      refine (Linear.smul_comp _ _ _ _ _ _).trans ?_
      rw [End.one_def, Category.id_comp, neg_one_smul]
    rw [hx, h5, sub_self]
  exact neg_ne_zero.2 one_ne_zero (eq_zero_of_isNilpotent_derivation_sub D hD hnil)

end Tensor

/-- In a tensor category over a field of characteristic zero that is finite abelian, the unit object
has no non-trivial extension by itself. -/
theorem ext_one_unit_eq_zero (k : Type t) [Field k] [CharZero k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [TensorCat.IsTensor k C]
    [TensorCat.IsFiniteAbelian k C] [HasExt.{w} C] (α : Ext (𝟙_ C) (𝟙_ C) 1) : α = 0 := by
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨_⟩ := TensorCat.IsMultitensor.rigid (k := k) (C := C)
  have := TensorCat.isFiniteTensorCategory_of_isTensor k C
  have := TensorCat.simple_tensorUnit_of_isTensor k C
  have h1 : Function.Surjective fun r : k => r • 𝟙 (𝟙_ C) := fun f => by
    obtain ⟨r, hr⟩ := (TensorCat.IsTensor.unit_end (k := k) (C := C)).2 f
    exact ⟨r, (Algebra.algebraMap_eq_smul_one (A := End (𝟙_ C)) r).symm.trans hr⟩
  obtain ⟨P, p, hp⟩ := exists_isUniversalProjectiveCover_of_simple k (𝟙_ C)
  have := hp.epi
  have := hp.projective
  obtain ⟨β, rfl⟩ := Ext.contravariant_sequence_exact₃ (shortExact_kernel_arrow p) (𝟙_ C) α
    (Ext.eq_zero_of_projective _) (add_comm 1 0)
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 β
  rw [kernel_cover_hom_eq_zero p k h1 hp φ, Ext.mk₀_zero, Ext.comp_zero]

end FurtherTheory
