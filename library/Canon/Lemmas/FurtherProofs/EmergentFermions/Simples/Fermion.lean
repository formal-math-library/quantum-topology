import Canon.Lemmas.Checks.FusionCategory.PointedAnisotropic
import Canon.Lemmas.Checks.TannakianPart
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SmallBraided
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.Anisotropic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Supergroup.SignedTrace
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.HigherFusion.FusionTwo.Supergroup

/-!
# The fermion of super vector spaces

A braided fusion category that is the category of representations of a supergroup of order two has
two simple objects, the unit and a fermion, and no étale algebra but the unit.

## Main results

* `FurtherProofs.EmergentFermions.exists_fermion`
-/

open CategoryTheory MonoidalCategory TensorCat HigherFusion
open Functor.LaxMonoidal
open scoped TensorProduct

universe w v' v u' u

namespace FurtherProofs.EmergentFermions

/-- If the signed flip is the identity on a representation, the sign acts trivially. -/
theorem rho_apply_of_superBraiding {k : Type w} [Field k] [CharZero k] {G : Type w} [Group G]
    {u : G} (hu2 : u * u = 1) (hu : u ∈ Subgroup.center G) {X : FDRep k G}
    (h : FDRep.superBraiding u hu X X = 𝟙 (X ⊗ X)) (x : X) : X.ρ u x = x := by
  let y : X := x - X.ρ u x
  have hy : X.ρ u y = -y := by
    have h2 : X.ρ u (X.ρ u x) = x := by
      rw [← Module.End.mul_apply, ← map_mul, hu2, map_one, Module.End.one_apply]
    simp only [y, map_sub, h2]
    abel
  have h1 : (FDRep.superBraiding u hu X X).hom.hom.hom (y ⊗ₜ[k] y) = -(y ⊗ₜ[k] y) := by
    change (2 : k)⁻¹ • (β_ X X).hom.hom.hom
      (y ⊗ₜ y + X.ρ u y ⊗ₜ y + y ⊗ₜ X.ρ u y - X.ρ u y ⊗ₜ X.ρ u y) = _
    rw [map_sub, map_add, map_add]
    change (2 : k)⁻¹ • (y ⊗ₜ y + y ⊗ₜ X.ρ u y + X.ρ u y ⊗ₜ y - X.ρ u y ⊗ₜ X.ρ u y) = _
    rw [hy]
    simp only [TensorProduct.tmul_neg, TensorProduct.neg_tmul]
    module
  have h2 : (FDRep.superBraiding u hu X X).hom.hom.hom (y ⊗ₜ[k] y) = y ⊗ₜ[k] y := by
    rw [h]
    rfl
  have h3 : y ⊗ₜ[k] y = 0 := by
    have h : (2 : k) • (y ⊗ₜ[k] y) = 0 := by
      rw [two_smul]
      nth_rw 1 [h2.symm.trans h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  have h4 : y = 0 := (Module.forall_dual_apply_eq_zero_iff k y).1 fun f => by
    have := congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map f f) h3
    simpa using this
  exact (sub_eq_zero.1 h4).symm

/-- A simple representation on which the group acts trivially is the unit. -/
theorem nonempty_iso_unit_of_rho {k : Type w} [Field k] {G : Type w} [Group G] {X : FDRep k G}
    [Simple X] [Simple (𝟙_ (FDRep k G))] (h : ∀ g (x : X), X.ρ g x = x) :
    Nonempty (X ≅ 𝟙_ (FDRep k G)) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra hc
    push Not at hc
    refine id_nonzero X ?_
    ext x
    exact (hc _).trans (hc _).symm
  let f : 𝟙_ (FDRep k G) ⟶ X :=
    { hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton k X x)
      comm g := by
        ext
        exact (one_smul k x).trans ((h g x).symm.trans (congrArg (X.ρ g) (one_smul k x).symm)) }
  have hf : f ≠ 0 := fun h0 ↦ hx <| by
    have : f.hom.hom.hom (1 : k) = 0 := by rw [h0]; rfl
    exact (one_smul k x).symm.trans this
  have := isIso_of_hom_simple hf
  exact ⟨(asIso f).symm⟩

variable {k : Type v} [Field k] [CharZero k] [IsAlgClosed k] {E : Type u} [Category.{v} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsFusion k E]

omit [CharZero k] [BraidedCategory E] in
/-- A fusion category of dimension two is pointed. -/
theorem isPointed_of_FPdimCat_eq_two (h : FPdimCat k E = 2) : TensorCat.IsPointed E := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k E
  let _ := Fintype.ofFinite (TensorCat.SimpleClass E)
  refine (FrobeniusPerron.isPointed_iff_forall_simple_FPdim_eq_one k).2 fun X hX ↦ ?_
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨i⟩ := SimpleClass.nonempty_unit_out_iso k (C := E)
  have h1 : FPdim (SimpleClass.unit k E).out = 1 := by
    rw [FrobeniusPerron.FPdim_eq_of_iso i, FrobeniusPerron.FPdim_unit k]
  rw [← FrobeniusPerron.FPdim_eq_of_iso e]
  by_cases hu : SimpleClass.mk X = SimpleClass.unit k E
  · rw [hu, h1]
  · have h3 := FrobeniusPerron.one_le_FPdim k (SimpleClass.mk X).out (Simple.not_isZero _)
    have h4 : ∑ a ∈ {SimpleClass.mk X, SimpleClass.unit k E}, FPdim a.out ^ 2 ≤ 2 := by
      rw [← h, FPdimCat, finsum_eq_sum_of_fintype]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    rw [Finset.sum_pair hu, h1] at h4
    nlinarith

omit [CharZero k] [BraidedCategory E] in
/-- In a fusion category of dimension two any two simple objects other than the unit are
isomorphic. -/
theorem nonempty_iso_of_FPdimCat_eq_two (h : FPdimCat k E = 2) {X Y : E} [Simple X] [Simple Y]
    (hX : IsEmpty (X ≅ 𝟙_ E)) (hY : IsEmpty (Y ≅ 𝟙_ E)) : Nonempty (X ≅ Y) := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k E
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨f⟩ := SimpleClass.nonempty_out_mk_iso Y
  obtain ⟨i⟩ := SimpleClass.nonempty_unit_out_iso k (C := E)
  by_contra hXY
  have h1 : SimpleClass.mk X ≠ SimpleClass.mk Y := fun h ↦ hXY ⟨e.symm ≪≫ eqToIso (by rw [h]) ≪≫ f⟩
  have h2 : SimpleClass.mk X ≠ SimpleClass.unit k E := fun h ↦
    hX.false (e.symm ≪≫ eqToIso (by rw [h]) ≪≫ i)
  have h3 : SimpleClass.mk Y ≠ SimpleClass.unit k E := fun h ↦
    hY.false (f.symm ≪≫ eqToIso (by rw [h]) ≪≫ i)
  have h4 := rank_le_FPdimCat k (D := E)
  let _ := Fintype.ofFinite (TensorCat.SimpleClass E)
  have h5 : 3 ≤ Fintype.card (TensorCat.SimpleClass E) := by
    rw [← Finset.card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩]
    exact Finset.card_le_univ _
  rw [h, rank, Nat.card_eq_fintype_card] at h4
  have h6 : (3 : ℝ) ≤ Fintype.card (TensorCat.SimpleClass E) := by exact_mod_cast h5
  linarith

/-- **The fermion.** A braided fusion category that is the category of representations of a
fermionic supergroup of order two has two simple objects: the unit and an invertible object that
braids with itself by the sign. It has no connected étale algebra but the unit. -/
theorem exists_fermion {S : FiniteSupergroup.{v}} (h2 : Nat.card S.carrier = 2)
    (hS : S.IsFermionic) (e : E ≌ FDRep k S.carrier) [e.functor.Monoidal] [e.functor.Linear k]
    (he : ∀ X Y : E, μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
      FDRep.superBraiding S.parity S.parity_mem_center (e.functor.obj X) (e.functor.obj Y) ≫
        μ e.functor Y X) :
    IsCompletelyAnisotropic k E ∧ ∃ ψ : E, Simple ψ ∧ IsEmpty (ψ ≅ 𝟙_ E) ∧
      Nonempty (ψ ⊗ ψ ≅ 𝟙_ E) ∧ (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ) ∧
        ∀ X : E, Simple X → Nonempty (X ≅ 𝟙_ E) ∨ Nonempty (X ≅ ψ) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := IsMultitensor.monoidalLinear (k := k) (C := E)
  have hu : Simple (𝟙_ E) := IsFusion.simple_unit k E
  have : e.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : e.functor.Additive := inferInstanceAs e.symm.inverse.Additive
  have := fdRep_isFusion k S.carrier
  have hu' : Simple (𝟙_ (FDRep k S.carrier)) := IsFusion.simple_unit k _
  have hd : FPdimCat k E = 2 := by
    rw [FPdimCat_eq_of_isTensorEquivalent k
      ⟨e.functor, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩,
      Checks.TannakianPart.FPdimCat_fdRep k S.carrier, h2, Nat.cast_two]
  have hP := isPointed_of_FPdimCat_eq_two hd
  have hg (g : S.carrier) : g = 1 ∨ g = S.parity := by
    obtain ⟨a, b, hab, h⟩ := Nat.card_eq_two_iff.1 h2
    have (x : S.carrier) : x = a ∨ x = b := by
      have : x ∈ ({a, b} : Set S.carrier) := h ▸ Set.mem_univ x
      simpa using this
    rcases this g with rfl | rfl <;> rcases this 1 with h1 | h1 <;>
      rcases this S.parity with h2 | h2 <;> simp_all [FiniteSupergroup.IsFermionic]
  have hb (z : E) (hz : Simple z) (h : (β_ z z).hom = 𝟙 (z ⊗ z)) : Nonempty (z ≅ 𝟙_ E) := by
    have h1 := he z z
    rw [h, e.functor.map_id, Category.comp_id] at h1
    have h3 : FDRep.superBraiding S.parity S.parity_mem_center (e.functor.obj z)
        (e.functor.obj z) = 𝟙 _ := by
      rw [← cancel_mono (μ e.functor z z), ← h1, Category.id_comp]
    have : Simple (e.functor.obj z) := simple_obj e.functor z
    obtain ⟨i⟩ := nonempty_iso_unit_of_rho (X := e.functor.obj z) fun g x ↦ by
      obtain rfl | rfl := hg g
      · rw [map_one, Module.End.one_apply]
      · exact rho_apply_of_superBraiding S.parity_mul_self S.parity_mem_center h3 x
    exact ⟨e.functor.preimageIso (i ≪≫ Functor.Monoidal.εIso e.functor)⟩
  refine ⟨(Checks.PointedAnisotropic.isCompletelyAnisotropic_iff_of_isPointed hP).2 hb, ?_⟩
  obtain ⟨ψ, hψ, hψ1⟩ : ∃ ψ : E, Simple ψ ∧ IsEmpty (ψ ≅ 𝟙_ E) := by
    by_contra hc
    push Not at hc
    have h1 : Subsingleton (TensorCat.SimpleClass E) := ⟨fun a b ↦ by
      obtain ⟨i⟩ := hc a.out inferInstance
      obtain ⟨j⟩ := hc b.out inferInstance
      exact SimpleClass.eq_of_nonempty_out_iso ⟨i ≪≫ j.symm⟩⟩
    have h3 := (FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank k).1 hP
    rw [hd, rank] at h3
    have h4 : Nat.card (TensorCat.SimpleClass E) ≤ 1 := Finite.card_le_one_iff_subsingleton.2 h1
    have h5 : (Nat.card (TensorCat.SimpleClass E) : ℝ) ≤ 1 := by exact_mod_cast h4
    linarith
  have hinv := hP ψ hψ
  have hsym : (β_ ψ ψ).hom ≫ (β_ ψ ψ).hom = 𝟙 (ψ ⊗ ψ) := by
    have : Fact (S.parity ∈ Subgroup.center S.carrier) := ⟨S.parity_mem_center⟩
    have : Fact (S.parity ^ 2 = 1) := ⟨(pow_two _).trans S.parity_mul_self⟩
    have h3 : FDRep.superBraiding S.parity S.parity_mem_center (e.functor.obj ψ)
        (e.functor.obj ψ) ≫ FDRep.superBraiding S.parity S.parity_mem_center (e.functor.obj ψ)
        (e.functor.obj ψ) = 𝟙 _ :=
      SymmetricCategory.symmetry (C := FDRep.Super k S.carrier S.parity) (e.functor.obj ψ)
        (e.functor.obj ψ)
    refine e.functor.map_injective ((cancel_epi (μ e.functor ψ ψ)).1 ?_)
    rw [e.functor.map_comp, ← Category.assoc, he, Category.assoc, he, reassoc_of% h3,
      e.functor.map_id, Category.comp_id]
  have hβ : (β_ ψ ψ).hom = (-1 : k) • 𝟙 (ψ ⊗ ψ) := by
    have := hinv.simple_tensor_left k ψ
    obtain ⟨c, hc⟩ :=
      IsLocallyFinite.exists_eq_smul_id_of_simple k (ψ ⊗ ψ) inferInstance (β_ ψ ψ).hom
    have hcc : c * c = 1 := by
      have h : (c * c - 1) • 𝟙 (ψ ⊗ ψ) = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        refine Eq.trans ?_ hsym
        rw [hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right (id_nonzero _))
    obtain rfl | rfl := mul_self_eq_one_iff.1 hcc
    · exact absurd (hb ψ hψ (by rw [hc, one_smul])) (not_nonempty_iff.2 hψ1)
    · exact hc
  refine ⟨ψ, hψ, hψ1, hb _ (hinv.simple_tensor_left k ψ) ?_, ?_, fun X hX ↦ ?_⟩
  · rw [braiding_tensor_self_of_smul hβ hβ (m := 1) (by rw [one_smul]; exact hsym)]
    simp
  · rw [hβ, neg_smul, one_smul]
  · by_cases h : Nonempty (X ≅ 𝟙_ E)
    · exact Or.inl h
    · exact Or.inr (nonempty_iso_of_FPdimCat_eq_two hd (not_nonempty_iff.1 h) hψ1)

/-- The fermion in any universes: a small model of the category is compared with the
representations. -/
theorem exists_fermion' {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] [IsFusion k E] {S : FiniteSupergroup.{v}}
    (h2 : Nat.card S.carrier = 2) (hS : S.IsFermionic) (e : E ≌ FDRep k S.carrier)
    [e.functor.Monoidal] [e.functor.Linear k]
    (he : ∀ X Y : E, μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
      FDRep.superBraiding S.parity S.parity_mem_center (e.functor.obj X) (e.functor.obj Y) ≫
        μ e.functor Y X) :
    IsCompletelyAnisotropic k E ∧ ∃ ψ : E, Simple ψ ∧ IsEmpty (ψ ≅ 𝟙_ E) ∧
      Nonempty (ψ ⊗ ψ ≅ 𝟙_ E) ∧ (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ) ∧
        ∀ X : E, Simple X → Nonempty (X ≅ 𝟙_ E) ∨ Nonempty (X ≅ ψ) := by
  obtain ⟨B, _, _, _, _, _, _, Q, iQ, hQ, _⟩ := exists_isBraidedEquivalent_small k E
  have := hQ.1
  have := hQ.2.1
  let _ : (Q.asEquivalence.trans e).functor.Monoidal := inferInstanceAs (Q ⋙ e.functor).Monoidal
  have : (Q.asEquivalence.trans e).functor.Linear k := inferInstanceAs ((Q ⋙ e.functor).Linear k)
  obtain ⟨-, ψ, hψ, h1, ⟨h3⟩, h4, h5⟩ := exists_fermion h2 hS (Q.asEquivalence.trans e) fun X Y ↦ by
    change (μ e.functor _ _ ≫ e.functor.map (μ Q X Y)) ≫ e.functor.map (Q.map _) =
      FDRep.superBraiding S.parity S.parity_mem_center (e.functor.obj (Q.obj X))
        (e.functor.obj (Q.obj Y)) ≫ μ e.functor _ _ ≫ e.functor.map (μ Q Y X)
    rw [Category.assoc, ← e.functor.map_comp, Functor.LaxBraided.braided (F := Q) X Y,
      e.functor.map_comp, reassoc_of% he (Q.obj X) (Q.obj Y)]
  have hinv (X : E) : Nonempty (Q.obj (Q.asEquivalence.inverse.obj X) ≅ X) :=
    ⟨Q.asEquivalence.counitIso.app X⟩
  have h6 (X : E) (hX : Simple X) : Nonempty (X ≅ 𝟙_ E) ∨ Nonempty (X ≅ Q.obj ψ) := by
    obtain ⟨i⟩ := hinv X
    have : Simple (Q.asEquivalence.inverse.obj X) := simple_obj _ X
    obtain ⟨⟨j⟩⟩ | ⟨⟨j⟩⟩ := h5 (Q.asEquivalence.inverse.obj X) this
    · exact Or.inl ⟨i.symm ≪≫ Q.mapIso j ≪≫ (Functor.Monoidal.εIso Q).symm⟩
    · exact Or.inr ⟨i.symm ≪≫ Q.mapIso j⟩
  have h7 : (β_ (Q.obj ψ) (Q.obj ψ)).hom = -𝟙 (Q.obj ψ ⊗ Q.obj ψ) := by
    have h := Functor.LaxBraided.braided (F := Q) ψ ψ
    have hQ : Q.map (-𝟙 (ψ ⊗ ψ)) = -𝟙 (Q.obj (ψ ⊗ ψ)) := by rw [Q.map_neg, Q.map_id]
    rw [← cancel_mono (μ Q ψ ψ), ← h, h4, hQ]
    simp
  have h8 : Nonempty (Q.obj ψ ⊗ Q.obj ψ ≅ 𝟙_ E) :=
    ⟨Functor.Monoidal.μIso Q ψ ψ ≪≫ Q.mapIso h3 ≪≫ (Functor.Monoidal.εIso Q).symm⟩
  have h9 : IsEmpty (Q.obj ψ ≅ 𝟙_ E) :=
    ⟨fun i ↦ h1.false (Q.preimageIso (i ≪≫ Functor.Monoidal.εIso Q))⟩
  have hP : TensorCat.IsPointed E := fun X hX ↦ by
    obtain ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ := h6 X hX
    · exact IsInvertible.unit.of_iso i.symm
    · exact h8.elim fun e ↦ (IsInvertible.of_tensorIso e e).of_iso i.symm
  refine ⟨(Checks.PointedAnisotropic.isCompletelyAnisotropic_iff_of_isPointed hP).2 fun z hz hb ↦
    (h6 z hz).resolve_right fun ⟨i⟩ ↦ ?_, Q.obj ψ, simple_obj Q ψ, h9, h8, h7, h6⟩
  have h := braiding_self_eq_smul_of_iso i ((one_smul k (𝟙 (z ⊗ z))).symm ▸ hb)
  have hu : Simple (𝟙_ E) := IsFusion.simple_unit k E
  have : Simple (Q.obj ψ ⊗ Q.obj ψ) := Simple.of_iso h8.some
  rw [h7, one_smul, neg_eq_iff_add_eq_zero, ← two_smul k] at h
  exact id_nonzero _ ((smul_eq_zero.1 h).resolve_left two_ne_zero)

end FurtherProofs.EmergentFermions
