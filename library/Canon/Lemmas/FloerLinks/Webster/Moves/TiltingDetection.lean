/-
Detection of quasi-isomorphisms by a tilting module.
-/
import Canon.Lemmas.Algebra.Homology.QuasiIsoElements
import Canon.Lemmas.FloerLinks.Webster.Moves.ExtOrthogonal
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Detection of quasi-isomorphisms by a tilting module

Let `X` be an `A`-`R`-bimodule with `R` on the side of the action considered, of finite projective
dimension and without higher self-extensions over `A`, whose endomorphisms over `A` are `R`. Then
`R` is built from sums of copies of `X` by kernels of surjections, as is seen by applying
`Hom_A(-, X)` to a finite projective resolution of `X` over `A`. So a map of complexes of
`R`-modules that induces bijections on the cohomology of the maps out of a projective resolution
of `X` is a quasi-isomorphism.

## Main definitions

* `FloerLinks.Webster.IsHomAcyclic`: all maps to the shifts of a complex vanish in the derived
  category.
* `FloerLinks.Webster.IsHomQuasiIso`: a map of complexes induces bijections on the cohomology
  of the maps out of a complex, stated on relative cocycles.

## Main results

* `FloerLinks.Webster.isHomAcyclic_linearMap`: the closure under `Hom_A(-, X)`.
* `FloerLinks.Webster.quasiIso_of_isHomQuasiIso`: the detection.
-/

universe w w'

open CategoryTheory Limits Pretriangulated Abelian CochainComplex CochainComplex.HomComplex

noncomputable section

namespace FloerLinks.Webster

variable {R : Type w} [Ring R]

section Acyclic

variable [HasDerivedCategory.{w'} (ModuleCat.{w} R)]

/-- Every map from the module `Z` to a shift of `C` vanishes in the derived category. -/
def IsHomAcyclic (C : CochainComplex (ModuleCat.{w} R) ℤ) (Z : ModuleCat.{w} R) : Prop :=
  ∀ n : ℤ, Subsingleton
    ((DerivedCategory.singleFunctor _ 0).obj Z ⟶ (DerivedCategory.Q.obj C)⟦n⟧)

variable {C : CochainComplex (ModuleCat.{w} R) ℤ}

/-- A module whose identity is a sum of maps through an acyclic one is acyclic. -/
theorem IsHomAcyclic.of_sum {ι : Type*} [Fintype ι] {X Z : ModuleCat.{w} R}
    (hX : IsHomAcyclic C X) (r : ι → (Z ⟶ X)) (s : ι → (X ⟶ Z))
    (h : ∑ i, r i ≫ s i = 𝟙 Z) : IsHomAcyclic C Z := fun n => by
  let S := DerivedCategory.singleFunctor (ModuleCat.{w} R) 0
  refine subsingleton_of_forall_eq 0 fun f => ?_
  rw [← Category.id_comp f, ← S.map_id, ← h, S.map_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [S.map_comp, Category.assoc, (hX n).elim (S.map (s i) ≫ f) 0, comp_zero]

/-- The kernel of a surjection of acyclic modules is acyclic. -/
theorem IsHomAcyclic.of_shortExact {S : ShortComplex (ModuleCat.{w} R)} (hS : S.ShortExact)
    (h₂ : IsHomAcyclic C S.X₂) (h₃ : IsHomAcyclic C S.X₃) : IsHomAcyclic C S.X₁ := fun n => by
  refine subsingleton_of_forall_eq 0 fun f => ?_
  have hT := inv_rot_of_distTriang _ hS.singleTriangle_distinguished
  have hz : hS.singleTriangle.invRotate.mor₁ ≫ f = 0 := by
    let W := (DerivedCategory.Q.obj C)⟦n⟧
    let x : ((DerivedCategory.singleFunctor _ 0).obj S.X₃)⟦(-1 : ℤ)⟧ ⟶ W :=
      hS.singleTriangle.invRotate.mor₁ ≫ f
    show x = 0
    refine (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{w} R)) (1 : ℤ)).map_injective
      ?_
    exact @Subsingleton.elim _ (@Equiv.subsingleton _ _
      ((((shiftEquiv (DerivedCategory (ModuleCat.{w} R)) (1 : ℤ)).counitIso.app
        ((DerivedCategory.singleFunctor _ 0).obj S.X₃)).symm.homCongr
          ((CategoryTheory.shiftFunctorAdd' (DerivedCategory (ModuleCat.{w} R)) n 1 (n + 1) rfl).app
            (DerivedCategory.Q.obj C))).symm) (h₃ (n + 1))) _ _
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT f hz
  exact hg.trans ((congrArg (_ ≫ ·) ((h₂ n).elim g 0)).trans comp_zero)

/-- The resolved module is acyclic when the maps out of the resolution are. -/
theorem isHomAcyclic_of_resolution {X : ModuleCat.{w} R}
    (P : CochainComplex (ModuleCat.{w} R) ℤ) [P.IsKProjective]
    (π : P ⟶ (CochainComplex.singleFunctor _ 0).obj X) [QuasiIso π]
    (h : ∀ (n : ℤ) (z : Cocycle P C n), z ∈ coboundaries P C n) : IsHomAcyclic C X := fun n => by
  let e₁ : (DerivedCategory.singleFunctor (ModuleCat.{w} R) 0).obj X ≅
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj P) :=
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{w} R) 0).app X ≪≫
      (asIso (DerivedCategory.Q.map π)).symm ≪≫
        ((DerivedCategory.quotientCompQhIso (ModuleCat.{w} R)).app P).symm
  let e₂ : (DerivedCategory.Q.obj C)⟦n⟧ ≅
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj (C⟦n⟧)) :=
    ((DerivedCategory.Q.commShiftIso n).app C).symm ≪≫
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{w} R)).app (C⟦n⟧)).symm
  have hsub : Subsingleton (CohomologyClass P C n) := subsingleton_of_forall_eq 0 fun x => by
    obtain ⟨z, rfl⟩ := x.mk_surjective
    exact (CohomologyClass.mk_eq_zero_iff z).2 (h n z)
  have h₁ : Subsingleton
      ((HomotopyCategory.quotient _ _).obj P ⟶ (HomotopyCategory.quotient _ _).obj (C⟦n⟧)) :=
    (CohomologyClass.homAddEquiv (K := P) (L := C) (n := n)).symm.toEquiv.subsingleton
  have := (CochainComplex.IsKProjective.Qh_map_bijective P
    ((HomotopyCategory.quotient _ _).obj (C⟦n⟧))).surjective.subsingleton
  exact (e₁.homCongr e₂).subsingleton

/-- When the ring is acyclic, every cocycle out of it in `C` is a coboundary. -/
theorem IsHomAcyclic.mem_coboundaries (hR : IsHomAcyclic C (ModuleCat.of R R)) {n : ℤ}
    (z : Cocycle ((CochainComplex.singleFunctor _ 0).obj (ModuleCat.of R R)) C n) :
    z ∈ coboundaries _ C n := by
  let K := (CochainComplex.singleFunctor (ModuleCat.{w} R) 0).obj (ModuleCat.of R R)
  have : Projective (ModuleCat.of R R) :=
    (IsProjective.iff_projective _).1 inferInstance
  have : ∀ i, Projective (K.X i) := fun i => by
    by_cases hi : i = 0
    · subst hi
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).symm
        inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).projective
  have : K.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi =>
    HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
  have := CochainComplex.isKProjective_of_projective K 0
  let e₁ : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{w} R) 0).obj (ModuleCat.of R R) :=
    (DerivedCategory.quotientCompQhIso (ModuleCat.{w} R)).app K ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{w} R) 0).app _).symm
  let e₂ : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj (C⟦n⟧)) ≅
      (DerivedCategory.Q.obj C)⟦n⟧ :=
    (DerivedCategory.quotientCompQhIso (ModuleCat.{w} R)).app (C⟦n⟧) ≪≫
      (DerivedCategory.Q.commShiftIso n).app C
  have := hR n
  have := (e₁.homCongr e₂).subsingleton
  have h₁ : Subsingleton
      ((HomotopyCategory.quotient _ _).obj K ⟶ (HomotopyCategory.quotient _ _).obj (C⟦n⟧)) :=
    (CochainComplex.IsKProjective.Qh_map_bijective K
      ((HomotopyCategory.quotient _ _).obj (C⟦n⟧))).injective.subsingleton
  rw [← CohomologyClass.mk_eq_zero_iff]
  exact (CohomologyClass.homAddEquiv (K := K) (L := C) (n := n)).injective
    (Subsingleton.elim _ _)

section Closure

variable {A : Type w} [Ring A] {X : Type w} [AddCommGroup X] [Module A X]
  [Module R X] [SMulCommClass A R X]

/-- Maps out of a finitely generated projective module are a summand of a sum of copies of
`X`. -/
theorem isHomAcyclic_linearMap_of_projective (hX : IsHomAcyclic C (ModuleCat.of R X)) (M : Type w)
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M] :
    IsHomAcyclic C (ModuleCat.of R (M →ₗ[A] X)) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  let r : Fin n → ((M →ₗ[A] X) →ₗ[R] X) := fun i => LinearMap.applyₗ' R (f (Pi.single i 1))
  let s : Fin n → (X →ₗ[R] (M →ₗ[A] X)) := fun i =>
    { toFun := fun x => (LinearMap.toSpanSingleton A X x).comp ((LinearMap.proj i).comp g)
      map_add' := fun x y => LinearMap.ext fun m => smul_add (g m i) x y
      map_smul' := fun c x => LinearMap.ext fun m => smul_comm (g m i) c x }
  refine hX.of_sum (fun i => ModuleCat.ofHom (r i)) (fun i => ModuleCat.ofHom (s i)) ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun φ => LinearMap.ext fun m => ?_)
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  show (∑ i, s i (r i φ)) m = φ m
  rw [LinearMap.sum_apply]
  have hm : ∑ i, g m i • f (Pi.single i 1) = m := by
    conv_rhs => rw [← LinearMap.id_apply (R := A) m, ← hfg, LinearMap.comp_apply,
      pi_eq_sum_univ' (g m)]
    simp
  conv_rhs => rw [← hm, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul φ (g m i) _).symm

/-- Without higher extensions by `X`, a finitely generated module of finite projective dimension
has acyclic maps to `X`. -/
theorem isHomAcyclic_linearMap [IsNoetherianRing A] (hX : IsHomAcyclic C (ModuleCat.of R X)) (d : ℕ)
    :
    ∀ (M : Type w) [AddCommGroup M] [Module A M] [Module.Finite A M],
      HasProjectiveDimensionLT (ModuleCat.of A M) (d + 1) →
      IsExtOrthogonal (ModuleCat.of A M) (ModuleCat.of A X) →
      IsHomAcyclic C (ModuleCat.of R (M →ₗ[A] X)) := by
  induction d with
  | zero =>
    intro M _ _ _ hM _
    have : Module.Projective A M :=
      (IsProjective.iff_projective _).2 (projective_iff_hasProjectiveDimensionLT_one.2 hM)
    exact isHomAcyclic_linearMap_of_projective hX M
  | succ d ih =>
    intro M _ _ _ hM hE
    obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' A M
    have hS := LinearMap.shortExact_shortComplexKer hp
    have hK := (hS.hasProjectiveDimensionLT_X₃_iff d
      ((IsProjective.iff_projective _).1 inferInstance)).1 hM
    have : Projective (LinearMap.shortComplexKer p).X₂ :=
      (IsProjective.iff_projective _).1 inferInstance
    have hsurj := (subsingleton_ext_one_iff hS).1 (hE 0)
    have hF : IsHomAcyclic C (ModuleCat.of R ((Fin n → A) →ₗ[A] X)) :=
      isHomAcyclic_linearMap_of_projective hX _
    have hK' := ih (LinearMap.ker p) hK
      fun i => (subsingleton_ext_succ_iff hS i).1 (hE (i + 1))
    let f := ModuleCat.ofHom (LinearMap.lcomp R X p)
    let g := ModuleCat.ofHom (LinearMap.lcomp R X (LinearMap.ker p).subtype)
    let T : ShortComplex (ModuleCat.{w} R) := ShortComplex.mk f g
      (ModuleCat.hom_ext (LinearMap.ext fun φ => LinearMap.ext fun x =>
        (congrArg φ x.2).trans (map_zero φ)))
    have hT : T.ShortExact :=
      { exact := by
          rw [ShortComplex.moduleCat_exact_iff]
          intro φ hφ
          let φ' : (Fin n → A) →ₗ[A] X := φ
          have hker : LinearMap.ker p ≤ LinearMap.ker φ' := fun x hx =>
            LinearMap.congr_fun hφ ⟨x, hx⟩
          refine ⟨((LinearMap.ker p).liftQ φ' hker).comp
            (p.quotKerEquivOfSurjective hp).symm.toLinearMap, LinearMap.ext fun x => ?_⟩
          show (LinearMap.ker p).liftQ φ' hker ((p.quotKerEquivOfSurjective hp).symm (p x)) = φ' x
          rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
          rfl
        mono_f := (ModuleCat.mono_iff_injective _).2 fun φ ψ h => LinearMap.ext fun y => by
          obtain ⟨x, rfl⟩ := hp y
          exact LinearMap.congr_fun h x
        epi_g := (ModuleCat.epi_iff_surjective _).2 fun φ => by
          obtain ⟨ψ, hψ⟩ := hsurj (ModuleCat.ofHom φ)
          exact ⟨ψ.hom, congrArg ModuleCat.Hom.hom hψ⟩ }
    exact IsHomAcyclic.of_shortExact hT hF hK'

end Closure

end Acyclic

/-- Every relative cocycle of the maps out of `P` is a relative coboundary. -/
def IsHomQuasiIso (P : CochainComplex (ModuleCat.{w} R) ℤ)
    {Y Y' : CochainComplex (ModuleCat.{w} R) ℤ} (g : Y ⟶ Y') : Prop :=
  ∀ (l n m o : ℤ), l + 1 = n → n + 1 = m → m + 1 = o → ∀ (a : Cochain P Y m) (b : Cochain P Y' n),
    δ m o a = 0 → a.comp (Cochain.ofHom g) (add_zero m) + δ n m b = 0 →
      ∃ (a' : Cochain P Y n) (b' : Cochain P Y' l),
        δ n m a' = -a ∧ a'.comp (Cochain.ofHom g) (add_zero n) + δ l n b' = b

/-- It says that the cocycles in the cone are coboundaries. -/
theorem isHomQuasiIso_iff (P : CochainComplex (ModuleCat.{w} R) ℤ)
    {Y Y' : CochainComplex (ModuleCat.{w} R) ℤ} (g : Y ⟶ Y') :
    IsHomQuasiIso P g ↔
      ∀ (n : ℤ) (z : Cocycle P (mappingCone g) n), z ∈ coboundaries P (mappingCone g) n := by
  constructor
  · intro h n z
    set a := z.1.comp (mappingCone.fst g).1 (rfl : n + 1 = n + 1) with ha
    set b := z.1.comp (mappingCone.snd g) (add_zero n) with hb
    have hz : z.1 = mappingCone.liftCochain g a b rfl := by
      rw [mappingCone.ext_cochain_to_iff g n (n + 1) rfl, mappingCone.liftCochain_fst,
        mappingCone.liftCochain_snd]
      exact ⟨rfl, rfl⟩
    have hδ := z.δ_eq_zero (n + 1)
    rw [hz, mappingCone.δ_liftCochain g a b rfl (n + 1 + 1) rfl,
      mappingCone.ext_cochain_to_iff g (n + 1) (n + 1 + 1) rfl] at hδ
    simp at hδ
    obtain ⟨a', b', h1, h2⟩ := h (n - 1) n (n + 1) (n + 1 + 1) (sub_add_cancel n 1) rfl rfl a b
      hδ.1 ((add_comm _ _).trans hδ.2)
    rw [mem_coboundaries_iff z (n - 1) (sub_add_cancel n 1)]
    refine ⟨mappingCone.liftCochain g a' b' (sub_add_cancel n 1), ?_⟩
    rw [mappingCone.δ_liftCochain g a' b' (sub_add_cancel n 1) (n + 1) rfl, hz, h1, add_comm _
      (a'.comp _ _), h2, mappingCone.ext_cochain_to_iff g n (n + 1) rfl]
    simp
  · intro h l n m o hl hn hm a b ha hab
    subst hn
    subst hm
    let z : Cocycle P (mappingCone g) n :=
      Cocycle.mk (mappingCone.liftCochain g a b rfl) (n + 1) rfl (by
        rw [mappingCone.δ_liftCochain g a b rfl (n + 1 + 1) rfl, ha, add_comm (δ n (n + 1) b), hab]
        simp)
    obtain ⟨w, hw⟩ := (mem_coboundaries_iff z l hl).1 (h n z)
    set a' := w.comp (mappingCone.fst g).1 hl with ha'
    set b' := w.comp (mappingCone.snd g) (add_zero l) with hb'
    have hw' : w = mappingCone.liftCochain g a' b' hl := by
      rw [mappingCone.ext_cochain_to_iff g l n hl, mappingCone.liftCochain_fst,
        mappingCone.liftCochain_snd]
      exact ⟨rfl, rfl⟩
    rw [hw', mappingCone.δ_liftCochain g a' b' hl (n + 1) rfl,
      mappingCone.ext_cochain_to_iff g n (n + 1) rfl] at hw
    simp [z] at hw
    exact ⟨a', b', neg_eq_iff_eq_neg.1 hw.1, (add_comm _ _).trans hw.2⟩

/-- **Detection.** If `R` is the endomorphism ring of `X` over `A` and `X` has finite projective
dimension and no higher self-extensions over `A`, then a map that induces bijections on the
cohomology of the maps out of a projective resolution of `X` is a quasi-isomorphism. -/
theorem quasiIso_of_isHomQuasiIso {A : Type w} [Ring A] [IsNoetherianRing A] {X : Type w}
    [AddCommGroup X] [Module A X] [Module R X] [SMulCommClass A R X] [SMulCommClass R A X]
    [Module.Finite A X]
    (hd : ∃ d, HasProjectiveDimensionLT (ModuleCat.of A X) d)
    (hE : IsExtOrthogonal (ModuleCat.of A X) (ModuleCat.of A X))
    (hend : Function.Bijective fun b : R => DistribSMul.toLinearMap A X b)
    (P : CochainComplex (ModuleCat.{w} R) ℤ) [P.IsKProjective]
    (π : P ⟶ (CochainComplex.singleFunctor _ 0).obj (ModuleCat.of R X)) [QuasiIso π]
    {Y Y' : CochainComplex (ModuleCat.{w} R) ℤ} (g : Y ⟶ Y') (hg : IsHomQuasiIso P g) :
    QuasiIso g := by
  let _ := HasDerivedCategory.standard (ModuleCat.{w} R)
  have hX : IsHomAcyclic (mappingCone g) (ModuleCat.of R X) :=
    isHomAcyclic_of_resolution P π ((isHomQuasiIso_iff P g).1 hg)
  obtain ⟨d, hd⟩ := hd
  have hX' := isHomAcyclic_linearMap hX d X
    (hasProjectiveDimensionLT_of_ge (ModuleCat.of A X) d (d + 1) d.le_succ) hE
  let e : R ≃ₗ[R] (X →ₗ[A] X) := LinearEquiv.ofBijective
    { toFun := fun b => DistribSMul.toLinearMap A X b
      map_add' := fun b c => LinearMap.ext fun x => add_smul b c x
      map_smul' := fun b c => LinearMap.ext fun x => mul_smul b c x } hend
  have hR : IsHomAcyclic (mappingCone g) (ModuleCat.of R R) :=
    hX'.of_sum (ι := Unit) (fun _ => ModuleCat.ofHom e.toLinearMap)
      (fun _ => ModuleCat.ofHom e.symm.toLinearMap) (by
        simp only [Finset.univ_unique, Finset.sum_singleton]
        exact ModuleCat.hom_ext (LinearMap.ext fun x => e.symm_apply_apply x))
  have hR' := (isHomQuasiIso_iff _ g).2 fun n z => hR.mem_coboundaries z
  rw [CochainComplex.quasiIso_iff_relativeBoundary]
  intro l n m o hl hn hm x y hx hxy
  let at' : ∀ {L : CochainComplex (ModuleCat.{w} R) ℤ} {i : ℤ}, L.X i →
      (ModuleCat.of R R ⟶ L.X i) := fun x =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  obtain ⟨a', b', h1, h2⟩ := hR' l n m o hl hn hm
    (Cochain.fromSingleMk (at' x) (zero_add m)) (Cochain.fromSingleMk (at' y) (zero_add n))
    (by
      rw [Cochain.δ_fromSingleMk _ _ _ o (zero_add o),
        show at' x ≫ Y.d m o = 0 from ModuleCat.hom_ext (LinearMap.ext_ring
          ((congrArg (Y.d m o).hom (one_smul R x)).trans hx)), Cochain.fromSingleMk_zero])
    (by
      rw [← Cochain.fromSingleMk_postcomp, Cochain.δ_fromSingleMk _ _ _ m (zero_add m),
        ← Cochain.fromSingleMk_add,
        show at' x ≫ g.f m + at' y ≫ Y'.d n m = 0 from ModuleCat.hom_ext (LinearMap.ext_ring
          ((congrArg₂ (· + ·) (congrArg (g.f m).hom (one_smul R x))
            (congrArg (Y'.d n m).hom (one_smul R y))).trans hxy)), Cochain.fromSingleMk_zero])
  obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective a' n (zero_add n)
  obtain ⟨f', rfl⟩ := Cochain.fromSingleMk_surjective b' l (zero_add l)
  rw [Cochain.δ_fromSingleMk _ _ _ m (zero_add m), ← Cochain.fromSingleMk_neg] at h1
  rw [← Cochain.fromSingleMk_postcomp, Cochain.δ_fromSingleMk _ _ _ n (zero_add n),
    ← Cochain.fromSingleMk_add] at h2
  have h1' := (Cochain.fromSingleEquiv (zero_add m)).symm.injective h1
  have h2' := (Cochain.fromSingleEquiv (zero_add n)).symm.injective h2
  exact ⟨f.hom (1 : R), f'.hom (1 : R),
    (congrArg (fun u : ModuleCat.of R R ⟶ Y.X m => u.hom (1 : R)) h1').trans
      (congrArg Neg.neg (one_smul R x)),
    (congrArg (fun u : ModuleCat.of R R ⟶ Y'.X n => u.hom (1 : R)) h2').trans (one_smul R y)⟩

end FloerLinks.Webster

end
