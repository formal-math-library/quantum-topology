import Canon.Lemmas.FurtherTheory.AGS.InheritedStar
import Canon.Lemmas.FurtherTheory.AGS.MarkedProjection
import Canon.Lemmas.FurtherTheory.AGS.MarkedSum
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.FusionRules

/-!
# The moduli algebra is the algebra of operators on the states

In a modular category the moduli algebra of the surface of genus `g` with the marked points `K` is
the algebra of endomorphisms of the morphisms `𝟙 ⟶ F^g ⊗ K₁ ⊗ ⋯ ⊗ K_m`.

## Main results

* `FurtherTheory.AGS.exists_algEquiv_of_isCornerMap`: the part cut out by a projection is unique.
* `FurtherTheory.AGS.isModuliAlgebra_iff`, `FurtherTheory.AGS.isModuliAlgebra_matrix_iff`: the
  moduli algebras of a surface.
* `FurtherTheory.AGS.finrank_labelSpace_sphere`, `FurtherTheory.AGS.finrank_labelSpace_torus`: the
  number of states of the sphere with three marked points and of the torus.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory BraidedCategory TensorCat MonObj Module
open _root_.AGS

namespace FurtherTheory.AGS

section Corner

variable {k : Type*} [Field k] {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] {A : C} [MonObj A] {p : 𝟙_ C ⟶ A} {R S : Type*} [Ring R] [Algebra k R] [Ring S]
  [Algebra k S]

/-- **The part cut out by a projection is unique**, with the projection onto it. -/
theorem exists_algEquiv_of_isCornerMap {e : (𝟙_ C ⟶ A) →ₗ[k] R} {f : (𝟙_ C ⟶ A) →ₗ[k] S}
    (he : IsCornerMap k p e) (hf : IsCornerMap k p f) : ∃ φ : R ≃ₐ[k] S, ∀ x, φ (e x) = f x := by
  obtain ⟨he, hem, he1, hek⟩ := he
  obtain ⟨hf, hfm, hf1, hfk⟩ := hf
  have hker : LinearMap.ker e = LinearMap.ker f :=
    Submodule.ext fun x => by rw [LinearMap.mem_ker, LinearMap.mem_ker, hek, hfk]
  let E : R ≃ₗ[k] S := (e.quotKerEquivOfSurjective he).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ f.quotKerEquivOfSurjective hf
  have hE : ∀ x, E (e x) = f x := fun x => by
    have h : (e.quotKerEquivOfSurjective he).symm (e x) = Submodule.Quotient.mk x :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    simp only [E, LinearEquiv.trans_apply, h, Submodule.quotEquivOfEq_mk]
    rfl
  refine ⟨AlgEquiv.ofLinearEquiv E ?_ fun x y => ?_, hE⟩
  · rw [← he1, hE, hf1]
  · obtain ⟨a, rfl⟩ := he x
    obtain ⟨b, rfl⟩ := he y
    rw [← hem, hE, hE, hE, hfm]

/-- An algebra isomorphic to the part cut out by a projection is cut out by it. -/
theorem isCornerMap_comp {e : (𝟙_ C ⟶ A) →ₗ[k] R} (he : IsCornerMap k p e) (φ : R ≃ₐ[k] S) :
    IsCornerMap k p (φ.toLinearMap ∘ₗ e) :=
  ⟨φ.surjective.comp he.1, fun x y => (congrArg φ (he.2.1 x y)).trans (map_mul φ _ _),
    (congrArg φ he.2.2.1).trans (map_one φ), fun x =>
      (map_eq_zero_iff φ φ.injective).trans (he.2.2.2 x)⟩

end Corner

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] {θ κ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
  (F : CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

include h in
/-- **The moduli algebra is the algebra of operators on the states**, the morphisms
`𝟙 ⟶ F^g ⊗ K₁ ⊗ ⋯ ⊗ K_m`. -/
theorem isModuliAlgebra_iff (hκ : κ ≪≫ κ = θ.symm) {g m : ℕ} (K : Fin m → TensorCat.SimpleClass C)
    {𝔸 : Type*} [Ring 𝔸] [Algebra k 𝔸] : IsModuliAlgebra k κ F g K 𝔸 ↔
      Nonempty (Module.End k (𝟙_ C ⟶ labelSpace F g K) ≃ₐ[k] 𝔸) := by
  obtain ⟨act, ha⟩ := exists_markedAction h F g m
  obtain ⟨M, hM⟩ := exists_isBoundaryMonodromy h.1.2 hκ F g m
  obtain ⟨hi, hc, e, he⟩ := ha.isCornerAlgebra_markedProjection h hκ hM K (LinearEquiv.refl k _)
  refine ⟨fun h' => ?_, fun ⟨φ⟩ => isModuliAlgebra_iff_isCornerAlgebra.2
    ⟨by rw [hκ, Iso.symm_symm_eq]; exact h, M, hM, hi, hc, _, isCornerMap_comp he φ⟩⟩
  obtain ⟨M', hM', ⟨-, -, f, hf⟩, -⟩ := h'.exists_monodromy
  obtain rfl := isBoundaryMonodromy_unique hM hM'
  exact ⟨(exists_algEquiv_of_isCornerMap he hf).choose⟩

include h in
/-- The moduli algebra is that of the `n × n` matrices, for the dimension `n` of the space of
states. -/
theorem isModuliAlgebra_matrix_iff (hκ : κ ≪≫ κ = θ.symm) {g m n : ℕ}
    (K : Fin m → TensorCat.SimpleClass C) :
    IsModuliAlgebra k κ F g K (Matrix (Fin n) (Fin n) k) ↔
      finrank k (𝟙_ C ⟶ labelSpace F g K) = n := by
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (labelSpace F g K)
  rw [isModuliAlgebra_iff h F hκ]
  refine ⟨fun ⟨φ⟩ => ?_, fun hn => ⟨algEquivMatrix (finBasisOfFinrankEq k _ hn)⟩⟩
  have e := φ.toLinearEquiv.finrank_eq
  rw [finrank_linearMap, finrank_matrix, Fintype.card_fin, finrank_self, _root_.mul_one] at e
  exact Nat.mul_self_inj.1 e

omit [IsAlgClosed k] [HasFiniteBiproducts C] [Fintype (TensorCat.SimpleClass C)]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The number of states of the sphere with three marked points is a fusion coefficient. -/
theorem finrank_labelSpace_sphere (a b c : TensorCat.SimpleClass C) :
    finrank k (𝟙_ C ⟶ labelSpace F 0 ![a, b, c]) =
      fusionCoeff k a.out b.out (SimpleClass.dual k c).out := by
  let _ := exactPairing_swap c.out (c.outᘁ : C)
  obtain ⟨i⟩ := SimpleClass.nonempty_dual_out_iso k c (c.outᘁ : C)
  show finrank k (𝟙_ C ⟶ ((𝟙_ C ⊗ a.out) ⊗ b.out) ⊗ c.out) = _
  rw [← (Semisimple.tensorRightHomLinearEquiv (k := k) (𝟙_ C) (c.outᘁ : C) c.out _).finrank_eq]
  exact (Linear.homCongr k (λ_ _ ≪≫ i.symm) (whiskerRightIso (λ_ a.out) b.out)).finrank_eq

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The morphisms from the unit object to the tensor product of the coend with an object. -/
theorem finrank_unit_hom_coend (X : C) : finrank k (𝟙_ C ⟶ (𝟙_ C ⊗ F.X) ⊗ X) =
    ∑ b : TensorCat.SimpleClass C, fusionCoeff k b.out X b.out := by
  let _ := exactPairing_swap X (Xᘁ : C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨e, -⟩ := exists_biproduct_iso_coend k F
  have key : ∀ Y : C, finrank k (𝟙_ C ⟶ Y ⊗ X) = finrank k ((Xᘁ : C) ⟶ Y) := fun Y => by
    rw [← (Semisimple.tensorRightHomLinearEquiv (k := k) (𝟙_ C) (Xᘁ : C) X Y).finrank_eq]
    exact (Linear.homCongr k (λ_ _) (Iso.refl Y)).finrank_eq
  let f : ((Xᘁ : C) ⟶ ⨁ fun b : TensorCat.SimpleClass C => (b.outᘁ : C) ⊗ b.out) →ₗ[k]
      ∀ b : TensorCat.SimpleClass C, (Xᘁ : C) ⟶ (b.outᘁ : C) ⊗ b.out :=
    LinearMap.pi fun b => Linear.rightComp k _ (biproduct.π _ b)
  have hf : Function.Bijective f := ⟨fun x y h => biproduct.hom_ext _ _ fun b => congrFun h b,
    fun y => ⟨biproduct.lift y, funext fun b => biproduct.lift_π _ _⟩⟩
  rw [key, ((Linear.homCongr k (Iso.refl (Xᘁ : C)) (λ_ F.X ≪≫ e.symm)).trans
    (LinearEquiv.ofBijective f hf)).finrank_eq, finrank_pi_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  let _ := exactPairing_swap b.out (b.outᘁ : C)
  rw [← key, ((Linear.homCongr k (Iso.refl (𝟙_ C)) (α_ (b.outᘁ : C) b.out X)).trans
    (Semisimple.tensorLeftHomLinearEquiv (k := k) (𝟙_ C) (b.outᘁ : C) b.out _).symm).finrank_eq]
  exact (Linear.homCongr k (ρ_ b.out) (Iso.refl _)).finrank_eq

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The torus has as many states as there are classes of simple objects. -/
theorem finrank_labelSpace_torus :
    finrank k (𝟙_ C ⟶ labelSpace F 1 Fin.elim0) = Fintype.card (TensorCat.SimpleClass C) := by
  refine ((Linear.homCongr k (Iso.refl _) (ρ_ (𝟙_ C ⊗ F.X)).symm).finrank_eq.trans
    (finrank_unit_hom_coend F (𝟙_ C))).trans ?_
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (Finset.card_eq_sum_ones _).symm
  exact ((Linear.homCongr k (Iso.refl b.out) (ρ_ b.out)).finrank_eq.trans
    (LinearEquiv.ofBijective (Algebra.linearMap k (End b.out))
      (IsLocallyFinite.bijective_algebraMap_end k b.out)).finrank_eq.symm).trans (finrank_self k)

end FurtherTheory.AGS
