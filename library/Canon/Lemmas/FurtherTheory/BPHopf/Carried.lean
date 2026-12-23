/-
Monoidal functors that carry BP Hopf algebras to each other: composites and group algebras.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Factorizable
import Canon.Lemmas.FurtherTheory.BPHopf.GroupAlgebra

/-!
# Functors that carry BP Hopf algebras to each other

* `FurtherTheory.isMappedTo_comp`: composites of functors carry BP Hopf algebras to each other.
* `FurtherTheory.RibbonUnit.isMappedTo_iff`: among commutative, cocommutative Hopf algebras the
  identity functor carries one BP Hopf algebra to another just when an isomorphism of Hopf algebras
  respects the ribbon elements and the integrals.
* `FurtherTheory.isMappedTo_groupAlgebra_iff`: for group algebras this is an isomorphism of groups
  that respects the elements of square one.
-/

universe u

open CategoryTheory MonoidalCategory MonoidAlgebra TensorProduct
open scoped MonObj ComonObj HopfObj

noncomputable section

namespace FurtherTheory

section Composite

universe v v' v'' u' u''

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] {Y : D}
  {E : Type u''} [Category.{v''} E] [MonoidalCategory E] [BraidedCategory E] {Z : E}

/-- Composites of functors carry BP Hopf algebras to each other. -/
theorem isMappedTo_comp {F : C ⥤ D} [F.Monoidal] {G : D ⥤ E} [G.Monoidal] {P : BPHopfObj X}
    {Q : BPHopfObj Y} {R : BPHopfObj Z} (h : BPHopfObj.IsMappedTo F P Q)
    (h' : BPHopfObj.IsMappedTo G Q R) : BPHopfObj.IsMappedTo (F ⋙ G) P R := by
  let := P.hopf
  let := Q.hopf
  let := R.hopf
  obtain ⟨e, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  obtain ⟨e', h₁', h₂', h₃', h₄', h₅', h₆', h₇', h₈', h₉'⟩ := h'
  refine ⟨G.mapIso e ≪≫ e', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom, ← h₁']
    rw [Functor.LaxMonoidal.μ_natural_assoc, ← G.map_comp_assoc, ← G.map_comp_assoc,
      ← G.map_comp_assoc, Category.assoc, h₁]
  · simp only [Functor.LaxMonoidal.comp_ε, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, ← h₂', ← h₂, Functor.map_comp]
  · simp only [Functor.OplaxMonoidal.comp_δ, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom, ← h₃']
    rw [Functor.OplaxMonoidal.δ_natural_assoc, ← G.map_comp_assoc, ← G.map_comp_assoc,
      ← G.map_comp_assoc, Category.assoc, h₃]
  · simp only [Functor.OplaxMonoidal.comp_η, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, ← h₄']
    rw [← G.map_comp_assoc, ← G.map_comp_assoc, h₄]
  · simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← h₅']
    rw [← G.map_comp_assoc, ← G.map_comp_assoc, h₅]
  · simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← h₆']
    rw [← G.map_comp_assoc, ← G.map_comp_assoc, h₆]
  · simp only [Functor.OplaxMonoidal.comp_η, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, ← h₇']
    rw [← G.map_comp_assoc, ← G.map_comp_assoc, h₇]
  · simp only [Functor.LaxMonoidal.comp_ε, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, ← h₈', ← h₈, Functor.map_comp]
  · simp only [Functor.OplaxMonoidal.comp_δ, Functor.LaxMonoidal.comp_ε, Functor.comp_map,
      Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
      ← MonoidalCategory.tensorHom_comp_tensorHom, ← h₉', ← h₉]
    rw [Functor.OplaxMonoidal.δ_natural_assoc]
    simp only [Functor.map_comp, Category.assoc]

end Composite

section Algebra

variable {R : Type u} [CommRing R] {H H' : Type u} [CommRing H] [HopfAlgebra R H] [CommRing H']
  [HopfAlgebra R H']

attribute [local instance] moduleHopf

/-- Among commutative, cocommutative Hopf algebras the identity functor carries one BP Hopf algebra
to another just when an isomorphism of Hopf algebras respects the ribbon elements and the
integrals. -/
theorem RibbonUnit.isMappedTo_iff (d : RibbonUnit R H) (d' : RibbonUnit R H') :
    BPHopfObj.IsMappedTo (𝟭 (ModuleCat.{u} R)) d.bpHopf d'.bpHopf ↔
      ∃ e : H ≃ₐc[R] H', e d.v = d'.v ∧ (∀ a, d'.lam (e a) = d.lam a) ∧ e d.Lam = d'.Lam := by
  constructor
  · rintro ⟨e, h₁, h₂, h₃, h₄, -, h₆, h₇, h₈, -⟩
    let l : H ≃ₗ[R] H' := e.toLinearEquiv
    have hm (a b : H) : l (a * b) = l a * l b :=
      congrArg (fun f : ModuleCat.of R H ⊗ ModuleCat.of R H ⟶ ModuleCat.of R H' =>
        f.hom (a ⊗ₜ b)) h₁
    have h1 : l 1 = 1 := by
      have h : l (algebraMap R H 1) = algebraMap R H' 1 :=
        congrArg (fun f : 𝟙_ (ModuleCat R) ⟶ ModuleCat.of R H' => f.hom (1 : R)) h₂
      rwa [(algebraMap R H).map_one, (algebraMap R H').map_one] at h
    have hΔ (a : H) : TensorProduct.map (l : H →ₗ[R] H') (l : H →ₗ[R] H')
        (Coalgebra.comul (R := R) a) = Coalgebra.comul (R := R) (l a) :=
      congrArg (fun f : ModuleCat.of R H ⟶ ModuleCat.of R H' ⊗ ModuleCat.of R H' => f.hom a) h₃
    have hε (a : H) : Coalgebra.counit (R := R) a = Coalgebra.counit (R := R) (l a) :=
      congrArg (fun f : ModuleCat.of R H ⟶ 𝟙_ (ModuleCat R) => f.hom a) h₄
    have hv (a : H) : l ((d.v : H) * a) = (d'.v : H') * l a :=
      congrArg (fun f : ModuleCat.of R H ⟶ ModuleCat.of R H' => f.hom a) h₆
    have hl (a : H) : d.lam a = d'.lam (l a) :=
      congrArg (fun f : ModuleCat.of R H ⟶ 𝟙_ (ModuleCat R) => f.hom a) h₇
    have hL : l ((1 : R) • d.Lam) = (1 : R) • d'.Lam :=
      congrArg (fun f : 𝟙_ (ModuleCat R) ⟶ ModuleCat.of R H' => f.hom (1 : R)) h₈
    refine ⟨.ofAlgEquiv (AlgEquiv.ofLinearEquiv l h1 hm) (AlgHom.ext fun a => (hε a).symm)
      (AlgHom.ext hΔ), ?_, fun a => (hl a).symm, ?_⟩
    · have h := hv 1
      rwa [h1, mul_one, mul_one] at h
    · rwa [one_smul, one_smul] at hL
  · rintro ⟨e, hv, hl, hL⟩
    let f : ModuleCat.of R H ⟶ ModuleCat.of R H' := ModuleCat.ofHom (e : H →ₗ[R] H')
    have h₁ : μ[ModuleCat.of R H] ≫ f = (f ⊗ₘ f) ≫ μ[ModuleCat.of R H'] :=
      ModuleCat.MonoidalCategory.tensor_ext fun (a b : H) => map_mul e a b
    have h₂ : η[ModuleCat.of R H] ≫ f = η[ModuleCat.of R H'] := by
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change e (algebraMap R H 1) = algebraMap R H' 1
      rw [map_one, map_one, map_one]
    have h₃ : Δ[ModuleCat.of R H] ≫ (f ⊗ₘ f) = f ≫ Δ[ModuleCat.of R H'] :=
      ModuleCat.hom_ext (LinearMap.ext fun a : H => CoalgHomClass.map_comp_comul_apply e a)
    have h₄ : ε[ModuleCat.of R H] = f ≫ ε[ModuleCat.of R H'] :=
      ModuleCat.hom_ext (LinearMap.ext fun a : H => (CoalgHomClass.counit_comp_apply e a).symm)
    have : IsBimonHom f := { one_hom := h₂, mul_hom := h₁, hom_counit := h₄.symm, hom_comul := h₃.symm }
    refine ⟨(e : H ≃ₗ[R] H').toModuleIso, h₁, h₂, h₃, h₄, (HopfObj.hom_antipode f).symm, ?_, ?_, ?_,
      ?_⟩
    · refine ModuleCat.hom_ext (LinearMap.ext fun a : H => ?_)
      change e ((d.v : H) * a) = d'.v * e a
      rw [map_mul, hv]
    · exact ModuleCat.hom_ext (LinearMap.ext fun a : H => (hl a).symm)
    · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change e ((1 : R) • d.Lam) = (1 : R) • d'.Lam
      rw [one_smul, one_smul, hL]
    · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      have hv' : e (d.v⁻¹ : Hˣ) = (d'.v⁻¹ : H'ˣ) := by
        rw [← Units.mul_right_inj d'.v, Units.mul_inv, ← hv, ← map_mul, Units.mul_inv, map_one]
      change Algebra.TensorProduct.map (e : H →ₐ[R] H') (e : H →ₐ[R] H') ((1 : R) • d.W) =
        (1 : R) • d'.W
      rw [one_smul, one_smul, d.W_eq, d'.W_eq, map_mul, Algebra.TensorProduct.map_tmul, ← hv']
      refine congrArg₂ (· * ·) (congrArg₂ (· ⊗ₜ ·) hv hv) ?_
      exact CoalgHomClass.map_comp_comul_apply e _

end Algebra

section GroupAlgebra

variable (K : Type u) [Field K] {A B : Type u} [CommGroup A] [CommGroup B]

variable [Fintype A] [Fintype B]

/-- The identity functor carries one group algebra to another just when some isomorphism of the
groups respects the elements of square one. -/
theorem isMappedTo_groupAlgebra_iff {z : A} {z' : B} (hz : z * z = 1) (hz' : z' * z' = 1) :
    BPHopfObj.IsMappedTo (𝟭 (ModuleCat.{u} K)) (groupAlgebra K z hz) (groupAlgebra K z' hz') ↔
      ∃ φ : A ≃* B, φ z = z' := by
  rw [groupAlgebra, groupAlgebra, RibbonUnit.isMappedTo_iff]
  constructor
  · rintro ⟨e, he, -, -⟩
    refine ⟨MonoidHom.toMulEquiv (mapDomainOfBialgHom (e : MonoidAlgebra K A →ₐc[K] MonoidAlgebra K B))
      (mapDomainOfBialgHom (e.symm : MonoidAlgebra K B →ₐc[K] MonoidAlgebra K A)) ?_ ?_, ?_⟩
    · rw [← mapDomainOfBialgHom_comp, ← mapDomainOfBialgHom_id (R := K)]
      exact congrArg _ (BialgHom.ext e.symm_apply_apply)
    · rw [← mapDomainOfBialgHom_comp, ← mapDomainOfBialgHom_id (R := K)]
      exact congrArg _ (BialgHom.ext e.apply_symm_apply)
    · refine single_left_injective (R := K) one_ne_zero ?_
      exact (single_mapDomainOfBialgHom _ _ _).trans he
  · rintro ⟨φ, rfl⟩
    refine ⟨.ofBialgHom (mapDomainBialgHom K (φ : A →* B)) (mapDomainBialgHom K (φ.symm : B →* A))
      ?_ ?_, ?_, ?_, ?_⟩
    · rw [← mapDomainBialgHom_comp]
      simp
    · rw [← mapDomainBialgHom_comp]
      simp
    · exact mapDomainBialgHom_single _ _ _
    · classical
      refine LinearMap.congr_fun (f := unitCoeff K B ∘ₗ
        (mapDomainBialgHom K (φ : A →* B) : MonoidAlgebra K A →ₗ[K] MonoidAlgebra K B))
        (g := unitCoeff K A) ?_
      ext a
      simp
    · refine (map_sum (mapDomainBialgHom K (φ : A →* B)) _ _).trans ?_
      exact Fintype.sum_equiv φ.toEquiv _ _ fun a => mapDomainBialgHom_single _ _ _

end GroupAlgebra

end FurtherTheory
