import Canon.Lemmas.Algebra.FreeSubmodule
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection

/-!
# Maps of arrows out of a generator with endomorphisms a principal ideal domain are induced

Let `O` be a compact object of a triangulated category with coproducts which detects zero objects,
has no arrows between different shifts of itself and has a principal ideal domain `A` as
endomorphisms.  Every family of `A`-linear maps `Hom(O⟦n⟧, M) → Hom(O⟦n⟧, Y)` is then composition
with an arrow `M ⟶ Y`: the object `M` is the cofibre of a map of coproducts of shifts of `O`
which is injective on these arrows, as submodules of free modules are free.

## Main results

* `LanglandsTheory.exists_forall_comp_eq_of_linear`: the arrow.
-/

universe w

noncomputable section

open CategoryTheory Category Limits Pretriangulated

open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

namespace LanglandsTheory

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] {O : C} {A : Type*} [CommRing A] (ρ : A →+* End O)

/-- A scalar as an endomorphism of a shift of `O`. -/
def shiftScalar (n : ℤ) : A →+* End (O⟦n⟧) :=
  ({ toFun := fun f : End O => (f⟦n⟧' : End (O⟦n⟧))
     map_one' := (shiftFunctor C n).map_id _
     map_mul' := fun f g => (shiftFunctor C n).map_comp g f
     map_zero' := (shiftFunctor C n).map_zero _ _
     map_add' := fun _ _ => (shiftFunctor C n).map_add } : End O →+* End (O⟦n⟧)).comp ρ

theorem shiftScalar_apply (n : ℤ) (a : A) :
    (shiftScalar ρ n a : O⟦n⟧ ⟶ O⟦n⟧) = (shiftFunctor C n).map (ρ a) := rfl

/-- The arrows out of a shift of `O` as a module over the scalars, by composition. -/
abbrev scalarModule (n : ℤ) (X : C) : Module A (O⟦n⟧ ⟶ X) where
  smul a x := (shiftScalar ρ n a : O⟦n⟧ ⟶ O⟦n⟧) ≫ x
  one_smul x := by
    change (shiftScalar ρ n 1 : O⟦n⟧ ⟶ O⟦n⟧) ≫ x = x
    rw [map_one]
    exact id_comp x
  mul_smul a b x := by
    change (shiftScalar ρ n (a * b) : O⟦n⟧ ⟶ O⟦n⟧) ≫ x = _ ≫ _ ≫ x
    rw [mul_comm, map_mul]
    exact assoc _ _ _
  smul_zero _ := comp_zero
  smul_add _ _ _ := Preadditive.comp_add _ _ _ _ _ _
  add_smul a b x := by
    change (shiftScalar ρ n (a + b) : O⟦n⟧ ⟶ O⟦n⟧) ≫ x = _
    rw [map_add]
    exact Preadditive.add_comp _ _ _ _ _ _
  zero_smul x := by
    change (shiftScalar ρ n 0 : O⟦n⟧ ⟶ O⟦n⟧) ≫ x = 0
    rw [map_zero]
    exact zero_comp

section Coproduct

variable (hρ : Function.Bijective ρ) (hc : ∀ n : ℤ, factorsFiniteSums.{w} C (O⟦n⟧))
  (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0) {B : ℤ → Type w}
  [HasCoproduct fun j : Σ n, B n => O⟦j.1⟧]

variable (B) in
/-- Coefficients in degree `n` give an arrow to the coproduct of shifts of `O`. -/
def coefficientsArrow (n : ℤ) : (B n →₀ A) →+ (O⟦n⟧ ⟶ ∐ fun j : Σ n, B n => O⟦j.1⟧) :=
  Finsupp.liftAddHom fun v =>
    AddMonoidHom.mk'
      (fun a => (shiftScalar ρ n a : O⟦n⟧ ⟶ O⟦n⟧) ≫
        Sigma.ι (fun j : Σ n, B n => O⟦j.1⟧) ⟨n, v⟩)
      fun a b => by rw [map_add]; exact Preadditive.add_comp _ _ _ _ _ _

theorem coefficientsArrow_single (n : ℤ) (v : B n) (a : A) :
    coefficientsArrow ρ B n (Finsupp.single v a) =
      (shiftScalar ρ n a : O⟦n⟧ ⟶ O⟦n⟧) ≫ Sigma.ι (fun j : Σ n, B n => O⟦j.1⟧) ⟨n, v⟩ :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem shiftScalar_bijective (hρ : Function.Bijective ρ) (n : ℤ) :
    Function.Bijective (shiftScalar ρ n) :=
  ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C n)).map_bijective O O).comp hρ

include hρ hc hO in
/-- The arrows out of a shift of `O` into a coproduct of its shifts are the coefficients. -/
theorem bijective_coefficientsArrow (n : ℤ) :
    Function.Bijective (coefficientsArrow ρ B n) := by
  classical
  let F := fun j : Σ n, B n => O⟦j.1⟧
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c hc0 => Finsupp.ext fun v => ?_
    have h : ∀ d : B n →₀ A, coefficientsArrow ρ B n d ≫ sigmaProj F ⟨n, v⟩ =
        (shiftScalar ρ n (d v) : O⟦n⟧ ⟶ O⟦n⟧) := fun d => by
      induction d using Finsupp.induction_linear with
      | zero => simp only [map_zero, zero_comp, Finsupp.zero_apply]
      | add a b ha hb =>
        rw [map_add, Preadditive.add_comp, ha, hb, Finsupp.add_apply, map_add]
      | single u a =>
        rw [coefficientsArrow_single, assoc]
        rcases eq_or_ne u v with rfl | huv
        · rw [ι_sigmaProj_self, comp_id, Finsupp.single_eq_same]
        · rw [ι_sigmaProj_of_ne _ (by simpa using huv), comp_zero,
            Finsupp.single_eq_of_ne (Ne.symm huv), map_zero]
    have h0 := h c
    rw [hc0, zero_comp] at h0
    exact (shiftScalar_bijective ρ hρ n).1 (h0.symm.trans (map_zero (shiftScalar ρ n)).symm)
  · intro u
    obtain ⟨s, hs⟩ := hc n F u
    suffices ∀ j, (u ≫ sigmaProj F j) ≫ Sigma.ι F j ∈ (coefficientsArrow ρ B n).range by
      rw [← hs, sigmaRestrict, Preadditive.comp_sum]
      refine AddMonoidHom.mem_range.1 (sum_mem fun j _ => ?_)
      rw [← assoc]
      exact this j
    rintro ⟨m, v⟩
    rcases eq_or_ne n m with rfl | hnm
    · obtain ⟨a, ha⟩ := (shiftScalar_bijective ρ hρ n).2 (u ≫ sigmaProj F ⟨n, v⟩)
      exact ⟨Finsupp.single v a, by rw [coefficientsArrow_single, ha]⟩
    · rw [hO n m hnm (u ≫ sigmaProj F ⟨m, v⟩), zero_comp]
      exact zero_mem _

end Coproduct

variable [HasZeroObject C] [Pretriangulated C] [HasCoproducts.{w} C] [LocallySmall.{w} C]
  [IsDomain A] [IsPrincipalIdealRing A]

/-- **Linear maps of arrows out of a generator are induced.** -/
theorem exists_forall_comp_eq_of_linear (hρ : Function.Bijective ρ)
    (hc : ∀ n : ℤ, factorsFiniteSums.{w} C (O⟦n⟧))
    (hgen : ∀ X : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0)
    {M Y : C} (φ : ∀ n : ℤ, (O⟦n⟧ ⟶ M) →+ (O⟦n⟧ ⟶ Y))
    (hφ : ∀ (n : ℤ) (a : A) (x : O⟦n⟧ ⟶ M), φ n ((shiftScalar ρ n a : O⟦n⟧ ⟶ O⟦n⟧) ≫ x) =
      (shiftScalar ρ n a : O⟦n⟧ ⟶ O⟦n⟧) ≫ φ n x) :
    ∃ g : M ⟶ Y, ∀ (n : ℤ) (x : O⟦n⟧ ⟶ M), x ≫ g = φ n x := by
  classical
  -- the cover of `M`
  let B₀ : ℤ → Type w := fun n => Shrink.{w} (O⟦n⟧ ⟶ M)
  let F₀ := fun j : Σ n, B₀ n => O⟦j.1⟧
  let π : ∐ F₀ ⟶ M := Sigma.desc fun j => (equivShrink _).symm j.2
  let g₀ : ∐ F₀ ⟶ Y := Sigma.desc fun j => φ j.1 ((equivShrink _).symm j.2)
  have hπ : ∀ (n : ℤ) (x : O⟦n⟧ ⟶ M), Sigma.ι F₀ ⟨n, equivShrink _ x⟩ ≫ π = x :=
    fun n x => (Sigma.ι_desc _ _).trans ((equivShrink _).symm_apply_apply x)
  have hg₀ : ∀ (n : ℤ) (u : O⟦n⟧ ⟶ ∐ F₀), u ≫ g₀ = φ n (u ≫ π) := fun n u => by
    obtain ⟨c, rfl⟩ := (bijective_coefficientsArrow ρ hρ hc hO (B := B₀) n).2 u
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, Preadditive.add_comp, Preadditive.add_comp, map_add, ha, hb]
    | single v a =>
      rw [coefficientsArrow_single, assoc, assoc, Sigma.ι_desc, Sigma.ι_desc, hφ]
  -- the relations
  let : ∀ (n : ℤ) (X : C), Module A (O⟦n⟧ ⟶ X) := scalarModule ρ
  let P : ∀ n : ℤ, (O⟦n⟧ ⟶ ∐ F₀) →ₗ[A] (O⟦n⟧ ⟶ M) := fun n =>
    { toFun := fun u => u ≫ π
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun _ _ => assoc _ _ _ }
  have hfree : ∀ n : ℤ, Module.Free A (LinearMap.ker (P n)) := fun n => by
    let e : (B₀ n →₀ A) ≃ₗ[A] (O⟦n⟧ ⟶ ∐ F₀) :=
      LinearEquiv.ofBijective
        { coefficientsArrow ρ B₀ n with
          map_smul' := fun a c => by
            induction c using Finsupp.induction_linear with
            | zero => simp
            | add c d hc' hd =>
              change coefficientsArrow ρ B₀ n (a • (c + d)) =
                a • coefficientsArrow ρ B₀ n (c + d)
              rw [smul_add, map_add, map_add, smul_add]
              exact congrArg₂ (· + ·) hc' hd
            | single v b =>
              change coefficientsArrow ρ B₀ n (a • Finsupp.single v b) =
                (shiftScalar ρ n a : O⟦n⟧ ⟶ O⟦n⟧) ≫
                  coefficientsArrow ρ B₀ n (Finsupp.single v b)
              rw [Finsupp.smul_single, coefficientsArrow_single, coefficientsArrow_single,
                smul_eq_mul, mul_comm, map_mul]
              exact assoc _ _ _ }
        (bijective_coefficientsArrow ρ hρ hc hO n)
    have := Module.Free.of_equiv e
    exact Submodule.free_of_free_of_isPrincipalIdealRing _
  let b := fun n => Module.Free.chooseBasis A (LinearMap.ker (P n))
  have hsmall : ∀ n, Small.{w} (Module.Free.ChooseBasisIndex A (LinearMap.ker (P n))) :=
    fun n => small_of_injective
      (f := fun i => (b n i : O⟦n⟧ ⟶ ∐ F₀)) fun i j h => (b n).injective (Subtype.ext h)
  let B₁ : ℤ → Type w := fun n =>
    Shrink.{w} (Module.Free.ChooseBasisIndex A (LinearMap.ker (P n)))
  let F₁ := fun j : Σ n, B₁ n => O⟦j.1⟧
  let i : ∐ F₁ ⟶ ∐ F₀ := Sigma.desc fun j => (b j.1 ((equivShrink _).symm j.2) : O⟦j.1⟧ ⟶ ∐ F₀)
  have hiπ : i ≫ π = 0 := Sigma.hom_ext _ _ fun j => by
    rw [Sigma.ι_desc_assoc, comp_zero]
    exact LinearMap.mem_ker.1 (b j.1 ((equivShrink _).symm j.2)).2
  -- arrows into the relations
  have key : ∀ (n : ℤ) (c : B₁ n →₀ A), coefficientsArrow ρ B₁ n c ≫ i =
      (((b n).repr.symm (c.mapDomain (equivShrink _).symm) : LinearMap.ker (P n)) :
        O⟦n⟧ ⟶ ∐ F₀) := fun n c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb, Finsupp.mapDomain_add]
    | single v a =>
      rw [coefficientsArrow_single, assoc, Sigma.ι_desc, Finsupp.mapDomain_single,
        Module.Basis.repr_symm_single]
      rfl
  have hi : ∀ (n : ℤ) (u : O⟦n⟧ ⟶ ∐ F₁), u ≫ i = 0 → u = 0 := fun n u hu => by
    obtain ⟨c, rfl⟩ := (bijective_coefficientsArrow ρ hρ hc hO (B := B₁) n).2 u
    rw [key] at hu
    have h₁ : c.mapDomain (equivShrink _).symm = 0 :=
      (b n).repr.symm.map_eq_zero_iff.1 (Subtype.ext hu)
    rw [Finsupp.mapDomain_injective (equivShrink _).symm.injective
      (h₁.trans Finsupp.mapDomain_zero.symm), map_zero]
  have him : ∀ (n : ℤ) (u : O⟦n⟧ ⟶ ∐ F₀), u ≫ π = 0 → ∃ v, v ≫ i = u := fun n u hu =>
    ⟨coefficientsArrow ρ B₁ n
        (((b n).repr ⟨u, LinearMap.mem_ker.2 hu⟩).mapDomain (equivShrink _)), by
      rw [key, ← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id,
        LinearEquiv.symm_apply_apply]⟩
  -- their cofibre is `M`
  obtain ⟨Z, j, δ, hT⟩ := distinguished_cocone_triangle i
  obtain ⟨c, hjc⟩ : ∃ c : Z ⟶ M, π = j ≫ c := Triangle.yoneda_exact₂ _ hT π hiπ
  obtain ⟨g', hjg⟩ : ∃ g' : Z ⟶ Y, g₀ = j ≫ g' := Triangle.yoneda_exact₂ _ hT g₀
    (show i ≫ g₀ = 0 from Sigma.hom_ext _ _ fun j => by
      rw [Sigma.ι_desc_assoc, comp_zero, hg₀]
      exact (congrArg (φ j.1) (LinearMap.mem_ker.1 (b j.1 ((equivShrink _).symm j.2)).2)).trans
        (map_zero _))
  have : IsIso c := by
    refine isIso_of_bijective_of_detects (fun n : ℤ => O⟦n⟧)
      (fun a m => ⟨a + m, ⟨(shiftFunctorAdd C a m).app O⟩⟩) hgen c fun n => ⟨fun x y hxy => ?_,
      fun x => ⟨Sigma.ι F₀ ⟨n, equivShrink _ x⟩ ≫ j, by
        dsimp only; rw [assoc, ← hjc, hπ]⟩⟩
    rw [← sub_eq_zero]
    have hw : (x - y) ≫ c = 0 := by
      rw [Preadditive.sub_comp, sub_eq_zero]; exact hxy
    generalize x - y = v at hw
    -- the connecting arrow kills the class
    let s : O⟦n - 1⟧⟦(1 : ℤ)⟧ ≅ O⟦n⟧ :=
      ((shiftFunctorAdd' C (n - 1) 1 n (sub_add_cancel n 1)).app O).symm
    obtain ⟨u, hu⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (s.hom ≫ v ≫ δ)
    have hu0 : u = 0 := hi _ u ((shiftFunctor C (1 : ℤ)).map_injective (by
      have h0 : δ ≫ (shiftFunctor C (1 : ℤ)).map i = 0 := comp_distTriang_mor_zero₃₁ _ hT
      rw [Functor.map_comp, hu, assoc, assoc, h0, comp_zero, comp_zero, Functor.map_zero]))
    have hvδ : v ≫ δ = 0 := by
      rw [← cancel_epi s.hom, ← hu, hu0, Functor.map_zero, comp_zero]
    obtain ⟨a, ha⟩ : ∃ a, v = a ≫ j := Triangle.coyoneda_exact₃ _ hT v hvδ
    obtain ⟨d, rfl⟩ := him n a (by rw [hjc, ← assoc, ← ha, hw])
    rw [ha, assoc, show i ≫ j = 0 from comp_distTriang_mor_zero₁₂ _ hT, comp_zero]
  refine ⟨inv c ≫ g', fun n x => ?_⟩
  conv_lhs => rw [← hπ n x, assoc, hjc, assoc, IsIso.hom_inv_id_assoc, ← hjg]
  rw [hg₀, hπ]

end LanglandsTheory

end
