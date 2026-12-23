/-
Simple bases of categories of bimodule functors over separable tensor categories.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.LinearHoms
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.Bimodule
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.Split
import Canon.Lemmas.FusionFieldTheory.Dualizable.SimpleBasis
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.SemisimpleAbelian.Schur

/-!
# Categories of bimodule functors between semisimple bimodule categories

Over separable tensor categories `C` and `D` the category of bimodule functors between two
semisimple finite bimodule categories has finite-dimensional spaces of morphisms, kernels and
split monomorphisms, and finitely many simple objects of which every object is a finite sum.

The number of pairwise orthogonal nonzero functors is bounded: for each one some rank-one
natural endomorphism has nonzero average, and by orthogonality the coefficients of these
averages are linearly independent in one finite-dimensional space.

## Main results

* `FusionFieldTheory.Dualizable.finite_hom`, `FusionFieldTheory.Dualizable.hasKernels_hom`,
  `FusionFieldTheory.Dualizable.splitMonoCategory_hom`.
* `FusionFieldTheory.Dualizable.exists_simpleBasis_functorCategory`: the simple basis.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open scoped MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

noncomputable section

namespace FusionFieldTheory.Dualizable

universe w v

attribute [local instance] FinBimodCat.pairAction

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v + 1} k}
  {M N : FinBimodCat k C D}

/-- The components of a sum of bimodule transformations. -/
theorem sum_val_app {F G : M ⟶ N} {ι : Type*} (s : Finset ι) (η : ι → (F ⟶ G))
    (m : M.carrier) : (∑ j ∈ s, η j).1.app m = ∑ j ∈ s, (η j).1.app m := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]; rfl

/-- The bimodule functors between semisimple bimodule categories over a perfect field have
finite-dimensional spaces of transformations. -/
theorem finite_hom [PerfectField k] [IsSemisimple M.carrier] (F G : M ⟶ N) :
    Module.Finite k (F ⟶ G) := by
  have := M.isFiniteAbelian
  have := N.isFiniteAbelian
  have := F.isRightExactLinear.1
  have := F.isRightExactLinear.2.1
  have := G.isRightExactLinear.1
  have := G.isRightExactLinear.2.1
  obtain ⟨P⟩ := nonempty_separableGenerator k M.carrier
  have := IsLocallyFinite.finite_hom (k := k) (F.toFunctor.obj P.gen) (G.toFunctor.obj P.gen)
  let e : (F ⟶ G) →ₗ[k] (F.toFunctor.obj P.gen ⟶ G.toFunctor.obj P.gen) :=
    { toFun := fun η => η.1.app P.gen
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective e fun η θ h => BimoduleFunctor.hom_ext (P.eq_of_app_gen h)

variable (hC : IsSeparable k C.carrier) (hD : IsSeparable k D.carrier)

include hC hD

/-- The category of bimodule functors has kernels. -/
theorem hasKernels_hom [IsSemisimple M.carrier] [IsSemisimple N.carrier] :
    HasKernels (M ⟶ N) :=
  have : IsIdempotentComplete (M ⟶ N) := isIdempotentComplete_hom
  SemisimpleAbelian.hasKernels_of_regular _ fun f => exists_bimodule_regular hC hD f

/-- Monomorphisms of bimodule functors split. -/
theorem splitMonoCategory_hom [IsSemisimple M.carrier] [IsSemisimple N.carrier] :
    SplitMonoCategory (M ⟶ N) :=
  ⟨fun f _ => by
    obtain ⟨g, hg⟩ :=
      SemisimpleAbelian.exists_retraction_of_mono (fun f => exists_bimodule_regular hC hD f) f
    exact IsSplitMono.mk' ⟨g, hg⟩⟩

/-- The number of pairwise orthogonal nonzero bimodule functors is bounded. -/
theorem exists_card_le_of_orthogonal [IsSemisimple M.carrier] [IsSemisimple N.carrier] :
    ∃ B : ℕ, ∀ (n : ℕ) (S : Fin n → (M ⟶ N)), (∀ j, 𝟙 (S j) ≠ 0) →
      (∀ j l, j ≠ l → ∀ f : S j ⟶ S l, f = 0) → n ≤ B := by
  have : PerfectField k := hC.1
  have := M.isFiniteAbelian
  have := N.isFiniteAbelian
  have : ∀ F : M ⟶ N, F.toFunctor.Additive := fun F => F.isRightExactLinear.1
  have : ∀ F : M ⟶ N, F.toFunctor.Linear k := fun F => F.isRightExactLinear.2.1
  obtain ⟨P⟩ := nonempty_separableGenerator k M.carrier
  obtain ⟨Q⟩ := nonempty_separableGenerator k N.carrier
  let Δ := pairDatum hC hD
  let z := Δ.gen ⊙ₗ P.gen
  have := IsLocallyFinite.finite_hom (k := k) Q.gen (Δ.gen' ⊙ₗ Q.gen)
  refine ⟨Module.finrank k (Fin (P.len z) → Fin P.rank → (Q.gen ⟶ Δ.gen' ⊙ₗ Q.gen)),
    fun n S h1 h0 => ?_⟩
  let T {F G : M ⟶ N} (h : F.toFunctor.obj P.gen ⟶ G.toFunctor.obj P.gen) : F ⟶ G :=
    bimoduleAverage hC hD (P.extend h)
  -- for each functor some rank-one endomorphism has an average with a nonzero coefficient
  have hne : ∀ j, ∃ (a : (S j).toFunctor.obj P.gen ⟶ Q.gen)
      (b : Q.gen ⟶ (S j).toFunctor.obj P.gen) (a' : Q.gen ⟶ (S j).toFunctor.obj P.gen)
      (b' : (S j).toFunctor.obj P.gen ⟶ Q.gen), a' ≫ (T (a ≫ b)).1.app P.gen ≫ b' ≠ 0 := by
    intro j
    let X := (S j).toFunctor.obj P.gen
    by_contra hc
    push Not at hc
    have hz : ∀ a b, T (F := S j) (G := S j) (a ≫ (b : Q.gen ⟶ X)) = 0 := fun a b => by
      refine BimoduleFunctor.hom_ext (P.eq_of_app_gen ?_)
      calc (T (a ≫ b)).1.app P.gen
          = (∑ t, Q.toGen X t ≫ Q.ofGen X t) ≫ (T (a ≫ b)).1.app P.gen ≫
              ∑ u, Q.toGen X u ≫ Q.ofGen X u := by
            rw [Q.sum_toGen_ofGen, Category.id_comp, Category.comp_id]
        _ = 0 := by
            simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
            refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun u _ => ?_
            rw [reassoc_of% (hc a b (Q.ofGen X u) (Q.toGen X t)), zero_comp, comp_zero]
    refine h1 j ?_
    calc 𝟙 (S j) = T ((𝟙 (S j) : S j ⟶ S j).1.app P.gen) :=
          ((congrArg (bimoduleAverage hC hD) (P.extend_app_gen _)).trans
            (bimoduleAverage_val hC hD _)).symm
      _ = ∑ t, T (Q.toGen X t ≫ Q.ofGen X t) := by
          refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => ?_))
          rw [sum_val_app]
          have e : P.extend ((𝟙 (S j) : S j ⟶ S j).1.app P.gen) =
              ∑ t, P.extend (F := (S j).toFunctor) (G := (S j).toFunctor)
                (Q.toGen X t ≫ Q.ofGen X t) := by
            ext Z
            rw [NatTrans.app_sum, ← P.extend_sum, Q.sum_toGen_ofGen]
            rfl
          change (linearAverage Δ (P.extend _)).app m = _
          rw [e, linearAverage_sum, NatTrans.app_sum]
          rfl
      _ = 0 := Finset.sum_eq_zero fun t _ => hz _ _
  choose a b a' b' hab using hne
  -- the coefficients
  let pre : Fin n →
      Fin (P.len z) → Fin P.rank → (Q.gen ⟶ Δ.gen' ⊙ₗ Q.gen) := fun j t i =>
    a' j ≫ (S j).toFunctor.map ((λₗ P.gen).inv ≫ Δ.s ⊵ₗ P.gen) ≫
      (S j).toFunctor.map (Δ.π ⊵ₗ P.gen) ≫
      (S j).toFunctor.map (αₗ Δ.gen' Δ.gen P.gen).hom ≫ δₗ (S j).toFunctor Δ.gen' z ≫
        Δ.gen' ⊴ₗ ((S j).toFunctor.map (P.toGen z t) ≫ (S j).toFunctor.map (P.snd i) ≫ a j)
  let post : Fin n → Fin (P.len z) → Fin P.rank → (Δ.gen' ⊙ₗ Q.gen ⟶ Q.gen) := fun l t i =>
    Δ.gen' ⊴ₗ (b l ≫ (S l).toFunctor.map (P.fst i) ≫ (S l).toFunctor.map (P.ofGen z t)) ≫
      μₗ (S l).toFunctor Δ.gen' z ≫
        (S l).toFunctor.map
          ((αₗ Δ.gen' Δ.gen P.gen).inv ≫ ε_ Δ.gen Δ.gen' ⊵ₗ P.gen ≫ (λₗ P.gen).hom) ≫ b' l
  have key : ∀ j l, ∑ t, ∑ i, pre j t i ≫ post l t i =
      a' j ≫ (T (a j ≫ b l)).1.app P.gen ≫ b' l := by
    intro j l
    have hsum : ∀ {ι : Type} [Fintype ι] {X Y : N.carrier} (h : ι → (X ⟶ Y)),
        Δ.gen' ⊴ₗ (∑ t, h t) = ∑ t, Δ.gen' ⊴ₗ h t := fun h =>
      (MonoidalLeftAction.actionLeft N.carrier Δ.gen').map_sum _ _
    change _ = a' j ≫ (linearAverage Δ (P.extend (a j ≫ b l))).app P.gen ≫ b' l
    simp only [pre, post, z, linearAverage, ActionFamily.avg, ActionFamily.theta,
      ActionFamily.conj, linearFamily_app, SeparableGenerator.extend_app, hsum,
      Preadditive.sum_comp, Preadditive.comp_sum, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
  have hind : LinearIndependent k pre := by
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    have hd : ∀ j, j ≠ l → ∑ t, ∑ i, pre j t i ≫ post l t i = 0 := fun j hj => by
      rw [key, show T (a j ≫ b l) = 0 from h0 j l hj _]
      exact (congrArg _ zero_comp).trans comp_zero
    have h : ∑ j, g j • ∑ t, ∑ i, pre j t i ≫ post l t i = 0 := by
      simp only [Finset.smul_sum, ← Linear.smul_comp]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hti := congrFun (congrFun hg t) i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hti
      rw [← Preadditive.sum_comp, hti, zero_comp]
    rw [Finset.sum_eq_single l (fun j _ hj => by rw [hd j hj, smul_zero]) (by simp), key] at h
    exact (smul_eq_zero.1 h).resolve_right (hab l)
  simpa using hind.fintype_card_le_finrank

/-- **The category of bimodule functors between semisimple bimodule categories over separable
tensor categories has a simple basis.** -/
theorem exists_simpleBasis_functorCategory [IsSemisimple M.carrier] [IsSemisimple N.carrier] :
    Nonempty (SimpleBasis k (M ⟶ N)) := by
  classical
  have : PerfectField k := hC.1
  have hreg : ∀ {F G : M ⟶ N} (f : F ⟶ G), ∃ g : G ⟶ F, f ≫ g ≫ f = f :=
    fun f => exists_bimodule_regular hC hD f
  have : IsIdempotentComplete (M ⟶ N) := isIdempotentComplete_hom
  obtain ⟨B, hB⟩ := exists_card_le_of_orthogonal hC hD (M := M) (N := N)
  let IsFamily (n : ℕ) : Prop := ∃ S : Fin n → (M ⟶ N), (∀ j, 𝟙 (S j) ≠ 0) ∧
    (∀ j (f : S j ⟶ S j), f = 0 ∨ IsIso f) ∧ ∀ j l, j ≠ l → ∀ f : S j ⟶ S l, f = 0
  have h0 : IsFamily 0 := ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  have hle : ∀ n, IsFamily n → n ≤ B := fun n ⟨S, h1, _, h3⟩ => hB n S h1 h3
  obtain ⟨S, hS1, hS2, hS3⟩ := Nat.findGreatest_spec (P := IsFamily) (Nat.zero_le B) h0
  have hmax : ¬ IsFamily (Nat.findGreatest IsFamily B + 1) := fun h =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hle _ h) h
  -- every object without idempotents is isomorphic to a member of the family
  have hcover : ∀ X : M ⟶ N, 𝟙 X ≠ 0 → (∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) →
      ∃ j, Nonempty (X ≅ S j) := by
    intro X hX1 hX
    have hdiv := SemisimpleAbelian.eq_zero_or_isIso_of_idempotents hreg hX
    by_contra hc
    push Not at hc
    have hto : ∀ j (f : X ⟶ S j), f = 0 := fun j f => by
      by_contra hf
      have := SemisimpleAbelian.isIso_of_regular_of_division hreg hdiv (hS2 j) f hf
      exact (hc j).false (asIso f)
    have hfrom : ∀ j (f : S j ⟶ X), f = 0 := fun j f => by
      by_contra hf
      have := SemisimpleAbelian.isIso_of_regular_of_division hreg (hS2 j) hdiv f hf
      exact (hc j).false (asIso f).symm
    refine hmax ⟨Fin.cons X S, ?_, ?_, ?_⟩
    · exact Fin.cases hX1 hS1
    · exact Fin.cases hdiv hS2
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j <;> intro l <;> refine Fin.cases ?_ (fun l => ?_) l
      · exact fun h => (h rfl).elim
      · exact fun _ => hto l
      · exact fun _ => hfrom j
      · exact fun h => hS3 j l fun e => h (congrArg Fin.succ e)
  refine ⟨{ Index := Fin (Nat.findGreatest IsFamily B)
            obj := S
            hom_finite := finite_hom
            id_ne_zero := hS1
            eq_zero := fun {j l} h => hS3 j l h
            exists_decomposition := fun X => ?_ }⟩
  obtain ⟨α, _, Y, i, p, hY, hip, hne, hsum⟩ :=
    SemisimpleAbelian.exists_decomposition_of_finrank_le (k := k) _ X (finite_hom X X) le_rfl
  choose σ hσ using fun q => hcover (Y q) (hY q).1 (hY q).2
  let e := fun q => (hσ q).some
  let v := (Fintype.equivFin α).symm
  refine ⟨Fintype.card α, fun q => σ (v q), fun q => (e (v q)).inv ≫ i (v q),
    fun q => p (v q) ≫ (e (v q)).hom, fun q => ?_, fun q r h => ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% (hip (v q)), Iso.inv_hom_id]
  · rw [Category.assoc, reassoc_of% (hne (v q) (v r) fun h' => h (v.injective h')), zero_comp,
      comp_zero]
  · simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact (v.sum_comp fun a => p a ≫ i a).trans hsum

end FusionFieldTheory.Dualizable
