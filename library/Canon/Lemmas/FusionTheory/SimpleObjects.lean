/-
The simple objects of the category of a fusion theory.
-/
import Canon.Lemmas.FusionTheory.LinearCategory
import Canon.Lemmas.FusionTheory.SemionBraiding
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.StdBasis

/-!
# Simple objects and splittings in the category of a fusion theory

The objects of the labels are the simple objects of `T.Obj`, one in each class, the basis vectors
of the splitting spaces are bases of the morphisms between them, and in these bases the
associator has the F-symbols as coefficients. For the semions the spin and the exchange of two
semions are `i`.

## Main definitions

* `FusionTheory.splittingBasis`: the splittings as a basis.
* `FusionTheory.Braiding.twistNatIso`: the twist as an automorphism of the identity functor.
-/

open CategoryTheory MonoidalCategory

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The basis of the product of two simple objects at a label. -/
def splittingEquiv (a b c : M) :
    (tensor (simpleObj T a) (simpleObj T b)).carrier c ≃ T.V a b c where
  toFun := fun ⟨(_, _), (⟨_, ha⟩, ⟨_, hb⟩), i⟩ => ha ▸ hb ▸ i
  invFun i := ⟨(a, b), (gen T a, gen T b), i⟩
  left_inv := fun ⟨(a', b'), (⟨⟨⟩, ha⟩, ⟨⟨⟩, hb⟩), i⟩ => by
    obtain rfl : a' = a := ha
    obtain rfl : b' = b := hb
    rfl
  right_inv _ := rfl

/-- A morphism out of a simple object is its row. -/
noncomputable def rowEquiv (c : M) (X : T.Obj) :
    (simpleObj T c ⟶ X) ≃ₗ[ℂ] (X.carrier c → ℂ) where
  toFun f j := f c (gen T c) j
  invFun v := ofRow c v
  left_inv _ := simpleObj_hom_ext fun _ => rfl
  right_inv _ := funext fun _ => rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The splittings as a basis. -/
noncomputable def splittingBasis (a b c : M) :
    Module.Basis (T.V a b c) ℂ (simpleObj T c ⟶ simpleObj T a ⊗ simpleObj T b) :=
  ((Pi.basisFun ℂ _).map
      (rowEquiv c (tensor (simpleObj T a) (simpleObj T b))).symm).reindex (splittingEquiv a b c)

/-- The basis vector of an index is the splitting morphism of that index. -/
theorem splittingBasis_apply {a b c : M} (i : T.V a b c) :
    splittingBasis a b c i = splitting i := by
  refine simpleObj_hom_ext fun j => ?_
  simp only [splittingBasis, Module.Basis.reindex_apply, Module.Basis.map_apply, Pi.basisFun_apply]
  refine ((ofRow_apply c _ j).trans (Pi.single_apply _ _ _)).trans ?_
  rfl

/-- The morphisms between simple objects of different labels vanish. -/
theorem simpleObj_hom_eq_zero {a b : M} (h : a ≠ b) (f : simpleObj T a ⟶ simpleObj T b) :
    f = 0 :=
  simpleObj_hom_ext fun j => absurd j.2 h

/-- The endomorphisms of a simple object are the scalars. -/
theorem finrank_end_simpleObj (a : M) :
    Module.finrank ℂ (simpleObj T a ⟶ simpleObj T a) = 1 := by
  have : Unique ((simpleObj T a).carrier a) := ⟨⟨gen T a⟩, fun _ => rfl⟩
  rw [(rowEquiv a (simpleObj T a)).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_unique]

/-- The identity of a simple object is not zero. -/
theorem id_simpleObj_ne_zero (a : M) : (𝟙 (simpleObj T a)) ≠ 0 := fun h => by
  have := congrFun (congrFun (congrFun h a) (gen T a)) (gen T a)
  simp at this

/-- The objects of the labels are simple. -/
theorem simple_simpleObj (a : M) : Simple (simpleObj T a) := by
  refine ⟨fun {Y} f _ => ⟨fun hiso h0 => ?_, fun hf => ?_⟩⟩
  · subst h0
    exact id_simpleObj_ne_zero a (((IsIso.inv_hom_id (0 : Y ⟶ simpleObj T a)).symm).trans
      Limits.comp_zero)
  · obtain ⟨y, hy⟩ : ∃ y, f a y (gen T a) ≠ 0 := by
      by_contra! hy
      refine hf ?_
      ext c i ⟨⟨⟩, hc⟩
      subst hc
      exact hy i
    classical
    let g : simpleObj T a ⟶ Y := ofRow a fun j => if j = y then (f a y (gen T a))⁻¹ else 0
    have hg : g ≫ f = 𝟙 _ := simpleObj_hom_ext fun j => by
      obtain rfl : j = gen T a := rfl
      refine Matrix.mul_apply.trans ?_
      refine (Finset.sum_eq_single y (fun k _ hk => ?_) (by simp)).trans ?_
      · exact mul_eq_zero_of_left ((ofRow_apply a _ k).trans (if_neg hk)) _
      · refine (congrArg (· * _) ((ofRow_apply a _ y).trans (if_pos rfl))).trans ?_
        simp [hy]
    have : IsSplitEpi f := IsSplitEpi.mk' ⟨g, hg⟩
    exact isIso_of_mono_of_isSplitEpi f

/-- Every simple object is that of a label. -/
theorem exists_iso_simpleObj (X : T.Obj) (hX : Simple X) :
    ∃ a, Nonempty (X ≅ simpleObj T a) := by
  obtain ⟨a, ⟨x⟩⟩ : ∃ a, Nonempty (X.carrier a) := by
    by_contra! h
    refine id_nonzero X ?_
    ext c i j
    exact (h c).elim i
  classical
  let ι : simpleObj T a ⟶ X := ofRow a (basisRow x)
  let p : X ⟶ simpleObj T a := fun c i _ => if h : c = a then basisRow x (h ▸ i) else 0
  have hιp : ι ≫ p = 𝟙 _ := simpleObj_hom_ext fun j => by
    obtain rfl : j = gen T a := rfl
    refine Matrix.mul_apply.trans ?_
    refine (Finset.sum_eq_single x (fun k _ hk => ?_) (by simp)).trans ?_
    · exact mul_eq_zero_of_left ((ofRow_apply a _ k).trans (if_neg hk)) _
    · refine (congrArg (· * _) ((ofRow_apply a _ x).trans (if_pos rfl))).trans ?_
      simp [p, basisRow]
  have : IsSplitMono ι := IsSplitMono.mk' ⟨p, hιp⟩
  have : IsIso ι := (Simple.mono_isIso_iff_nonzero ι).2 fun h => id_simpleObj_ne_zero a <| by
    rw [← hιp, h, Limits.zero_comp]
  exact ⟨a, ⟨(asIso ι).symm⟩⟩

/-- The associator of two splittings is the combination given by the F-symbols. -/
theorem splitting_comp_associator (a b c u : M) (l : Σ p, T.V a b p × T.V p c u) :
    splitting l.2.2 ≫ (splitting l.2.1 ▷ simpleObj T c) ≫
        (α_ (simpleObj T a) (simpleObj T b) (simpleObj T c)).hom =
      ∑ r : Σ q, T.V a q u × T.V b c q,
        T.F a b c u l r • (splitting r.2.1 ≫ (simpleObj T a ◁ splitting r.2.2)) := by
  refine simpleObj_hom_ext fun j => ?_
  refine (splitting_comp_apply _ _ j).trans ((tensorMap_id_comp_apply _ _ _ _ _ j).trans ?_)
  refine (Finset.sum_eq_single
    (⟨(a, b), (gen T a, gen T b), l.2.1⟩ : (tensor (simpleObj T a) (simpleObj T b)).carrier l.1)
    (fun k _ hk => mul_eq_zero_of_left ((splitting_apply _ k).trans (if_neg hk)) _)
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  refine (congrArg (· * _) ((splitting_apply _ _).trans (if_pos rfl))).trans ((one_mul _).trans ?_)
  rw [← Category.comp_id (α_ (simpleObj T a) (simpleObj T b) (simpleObj T c)).hom]
  refine (assocIso_comp_apply (X := simpleObj T a) (Y := simpleObj T b) (Z := simpleObj T c) _
    (gen T a, gen T b, gen T c) l j).trans ?_
  rw [Obj.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Obj.smul_apply, Matrix.smul_apply, smul_eq_mul]
  refine congrArg (_ * ·) ?_
  rw [← Category.comp_id (simpleObj T a ◁ splitting r.2.2)]
  refine Eq.symm ((splitting_comp_apply _ _ j).trans ((id_tensorMap_comp_apply _ _ _ _ _ j).trans ?_))
  refine (Finset.sum_eq_single
    (⟨(b, c), (gen T b, gen T c), r.2.2⟩ : (tensor (simpleObj T b) (simpleObj T c)).carrier r.1)
    (fun k _ hk => mul_eq_zero_of_left ((splitting_apply _ k).trans (if_neg hk)) _)
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  exact (congrArg (· * _) ((splitting_apply _ _).trans (if_pos rfl))).trans (one_mul _)

/-- The twist of the category of a braided fusion theory as an automorphism of the identity. -/
noncomputable def Braiding.twistNatIso (B : T.Braiding) : 𝟭 T.Obj ≅ 𝟭 T.Obj :=
  NatIso.ofComponents B.twist fun f => B.twist_natural f

/-- In the semion category the exchange of two semions is `i` on every splitting. -/
theorem comp_braiding_semion
    (f : simpleObj semion 1 ⟶ simpleObj semion (-1) ⊗ simpleObj semion (-1)) :
    f ≫ exchange semionBraiding.R (simpleObj semion (-1)) (simpleObj semion (-1)) =
      Complex.I • f := by
  conv_lhs => rw [← (splittingBasis (T := semion) (-1) (-1) 1).sum_repr f]
  conv_rhs => rw [← (splittingBasis (T := semion) (-1) (-1) 1).sum_repr f]
  simp only [splittingBasis_apply, Preadditive.sum_comp, Linear.smul_comp,
    Braiding.splitting_comp_exchange, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_V_semion, dif_pos i.down]
  obtain ⟨hi⟩ := i
  rw [mul_comm Complex.I]
  simp [semionBraiding, semionPhase]
  rfl

end FusionTheory
