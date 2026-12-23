import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.AcyclicObjects
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.TorsionFunctors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.NullSystems

/-!
# Objects without extensions by the objects of a class

Let `τ` be a transformation from the identity of an abelian category to an exact functor `D`. If the
maps from an object `V` to `D N` factor uniquely through `τ`, and `V` has no higher extensions by
the images of injective objects, then `V` has no extensions by the objects on which `τ` vanishes.
An object without extensions by the objects in a class has no maps to the complexes with cohomology
in the class.

## Main results

* `FurtherNotions.WebsterWilliamson.extAcyclic_of_splits`: higher extensions vanish, if the short exact
  sequences split.
* `FurtherNotions.WebsterWilliamson.eq_zero_of_comp_app`: the transformation is injective on extensions.
* `FurtherNotions.WebsterWilliamson.leftOrthogonal_cohomologyProperty`: complexes with cohomology in a
  class.
-/

open CategoryTheory Abelian Limits DerivedCategory WebsterWilliamson

universe w v u

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Extensions

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The pullback of a short exact sequence. -/
theorem shortExact_pullback {S : ShortComplex A} (hS : S.ShortExact) {F : A} (f : F ⟶ S.X₃) :
    (ShortComplex.mk (pullback.lift 0 S.f (by simp)) (pullback.fst f S.g)
      (pullback.lift_fst ..)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hk : pullback.lift 0 S.f (by simp) ≫ pullback.snd f S.g = S.f := pullback.lift_snd ..
  have : Mono (pullback.lift 0 S.f (by simp) : S.X₁ ⟶ pullback f S.g) := mono_of_mono_fac hk
  refine
    { exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun a ha ↦ ?_) }
  have h : (a ≫ pullback.snd f S.g) ≫ S.g = 0 := by
    rw [Category.assoc, ← pullback.condition, reassoc_of% ha, zero_comp]
  refine ⟨hS.exact.lift _ h, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, pullback.lift_fst, comp_zero]
    exact ha.symm
  · rw [Category.assoc, hk, hS.exact.lift_f]

variable [HasExt.{w} A] [EnoughInjectives A] {D : A ⥤ A} {P : ObjectProperty A}

/-- Let `P` be a class of objects that contains the kernels of the surjective maps in it and a cover
of every object. If all short exact sequences from an object `J` to the objects in `P` split, then
`J` has no higher extensions of the objects in `P`. -/
theorem extAcyclic_of_splits (hP : ∀ X, ∃ (Q : A) (p : Q ⟶ X), Epi p ∧ P Q)
    (hP' : ∀ {S : ShortComplex A}, S.ShortExact → P S.X₂ → P S.X₃ → P S.X₁) {J : A}
    (hJ : ∀ {S : ShortComplex A}, S.ShortExact → P S.X₃ → (S.X₁ ≅ J) →
      ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 _) : extAcyclic P J := by
  intro F hF n x
  induction n generalizing F with
  | zero =>
    let S := ShortComplex.mk (Injective.ι J) (cokernel.π _) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under _))
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    have hE := shortExact_pullback hS f
    obtain ⟨r, hr⟩ := hJ hE hF (.refl _)
    have h := hE.extClass_naturality hS ⟨𝟙 _, pullback.snd f S.g, f,
      (Category.id_comp _).trans (pullback.lift_snd ..).symm, pullback.condition.symm⟩
    rw [Ext.comp_mk₀_id] at h
    refine h.symm.trans ?_
    rw [← Ext.comp_mk₀_id hE.extClass, ← hr, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc_of_third_deg_zero, hE.extClass_comp, Ext.zero_comp]
  | succ n ih =>
    obtain ⟨Z, p, hp, hx⟩ := exists_epi_comp_eq_zero x
    obtain ⟨Q, q, hq, hQ⟩ := hP Z
    let S := ShortComplex.mk (kernel.ι (q ≫ p)) (q ≫ p) (kernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel _ }
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS _ x (by
      rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hx, Ext.comp_zero])
        (add_comm 1 (n + 1))
    rw [ih (hP' hS hQ hF) y, Ext.comp_zero]

/-- Let `τ` be a transformation from the identity to an exact functor `D`. If all maps from `V` to
`D N` factor uniquely through `τ`, and `V` has no higher extensions by the images of the injective
objects, then `τ` is injective on the extensions of `V`. -/
theorem eq_zero_of_comp_app [D.Additive] [PreservesFiniteLimits D] [PreservesFiniteColimits D]
    (τ : 𝟭 A ⟶ D) {V : A}
    (hV : ∀ (J : A) [Injective J] (n : ℕ) (x : Ext V (D.obj J) (n + 1)), x = 0)
    (hτ : ∀ N, Function.Bijective fun f : V ⟶ N ↦ f ≫ τ.app N) {N : A} {n : ℕ} (x : Ext V N n)
    (hx : x.comp (Ext.mk₀ (τ.app N)) (add_zero n) = 0) : x = 0 := by
  induction n generalizing N with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [Ext.mk₀_comp_mk₀, ← Ext.mk₀_zero] at hx
    rw [(hτ N).1 (a₁ := f) (a₂ := 0) (((Ext.mk₀_bijective _ _).1 hx).trans zero_comp.symm),
      Ext.mk₀_zero]
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι N) (cokernel.π _) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under _))
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
    have h := hS.extClass_naturality (hS.map_of_exact D)
      ⟨τ.app _, τ.app _, τ.app _, (τ.naturality _).symm, (τ.naturality _).symm⟩
    obtain ⟨z, hz⟩ : ∃ z : Ext V (D.obj S.X₂) n, z.comp (Ext.mk₀ (D.map S.g)) (add_zero n) =
        y.comp (Ext.mk₀ (τ.app S.X₃)) (add_zero n) :=
      Ext.covariant_sequence_exact₃ V (hS.map_of_exact D) _ rfl
        ((Ext.comp_assoc_of_second_deg_zero ..).trans ((congrArg (y.comp · _) h.symm).trans
          ((Ext.comp_assoc_of_third_deg_zero ..).symm.trans hx)))
    obtain _ | n := n
    · obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
      obtain ⟨f, rfl⟩ := (hτ _).2 g
      obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀] at hz
      have h' : (f ≫ S.g) ≫ τ.app S.X₃ = (f ≫ τ.app S.X₂) ≫ D.map S.g := by
        rw [Category.assoc, Category.assoc, ← τ.naturality, Functor.id_map]
      obtain rfl : f ≫ S.g = y := (hτ _).1 (h'.trans ((Ext.mk₀_bijective _ _).1 hz))
      rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
    · rw [hV S.X₂ n z, Ext.zero_comp] at hz
      rw [ih y hz.symm, Ext.zero_comp]

end Extensions

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] [HasDerivedCategory A]

theorem eq_zero_of_ext {V W : A} (h : ∀ (n : ℕ) (x : Ext V W n), x = 0) {j : ℤ}
    (f : (Plus.singleFunctor A 0).obj V ⟶ ((Plus.singleFunctor A 0).obj W)⟦j⟧) : f = 0 := by
  have key (g : (singleFunctor A 0).obj V ⟶ ((singleFunctor A 0).obj W)⟦j⟧) : g = 0 := by
    obtain hj | hj := lt_or_ge j 0
    · exact eq_zero_of_neg hj g
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      obtain ⟨x, rfl⟩ := Ext.homAddEquiv.surjective g
      rw [h n x, map_zero]
  have h₁ : Plus.ι.map f ≫ ((Plus.ι.commShiftIso j).app ((Plus.singleFunctor A 0).obj W)).hom = 0 :=
    key _
  exact Plus.ι.map_injective (((cancel_mono _).1 (h₁.trans zero_comp.symm)).trans
    (Plus.ι.map_zero _ _).symm)

variable {P : ObjectProperty A} [IsClosedUnderExact P] [P.ContainsZero]

/-- An object without extensions by the objects in `P` has no maps to the complexes with cohomology
in `P`. -/
theorem leftOrthogonal_cohomologyProperty {V : A}
    (h : ∀ W, P W → ∀ (n : ℕ) (x : Ext V W n), x = 0) :
    (cohomologyProperty P).leftOrthogonal ((Plus.singleFunctor A 0).obj V) := by
  intro N f hN
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  suffices key : ∀ (n : ℕ) (d : ℤ) (N : Plus A) (f : (Plus.singleFunctor A 0).obj V ⟶ N),
      cohomologyProperty P N → N.IsGE d → 0 < d + n → f = 0 by
    obtain ⟨d, hd⟩ := N.property
    exact key (1 - d).toNat d N f hN ((N.isGE_ι_obj_iff d).1 hd) (by lia)
  clear hN f N
  intro n d N f hN hd hn
  induction n generalizing N d with
  | zero => exact t.zero f 0 d (by simpa using hn)
  | succ n ih =>
    have hT := t.triangleLEGT_distinguished d N
    have hM := cohomologyProperty_truncLE hN d
    obtain ⟨g, hg⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ hT f
      (ih (d + 1) _ _ ((cohomologyProperty _).ext_of_isTriangulatedClosed₃ _ hT hM hN)
        (t.isGE_truncGT_obj N d (d + 1)) (by lia))
    have : Plus.IsLE ((t.truncLE d).obj N) d := inferInstanceAs (t.IsLE _ _)
    have : Plus.IsGE ((t.truncLE d).obj N) d := inferInstanceAs (t.IsGE _ _)
    obtain ⟨W, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE
      (Plus.ι.obj ((t.truncLE d).obj N)) d
    let i : (t.truncLE d).obj N ≅ ((Plus.singleFunctor _ 0).obj W)⟦-d⟧ :=
      Plus.ι.preimageIso (Y := (Plus.singleFunctor _ d).obj W) e ≪≫
        ((Plus.singleFunctors _).shiftIso (-d) d 0 (by lia)).symm.app W
    have hW : P W := P.prop_of_iso ((homologyFunctor _ d).mapIso e ≪≫
      (singleFunctorCompHomologyFunctorIso _ d).app W) (hM d)
    have hg' : g = 0 := (cancel_mono i.hom).1 ((eq_zero_of_ext (h W hW) _).trans zero_comp.symm)
    exact hg.trans ((congrArg (· ≫ _) hg').trans zero_comp)

end FurtherNotions.WebsterWilliamson
