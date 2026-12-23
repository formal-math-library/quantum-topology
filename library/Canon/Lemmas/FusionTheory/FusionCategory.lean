/-
The category of a fusion theory is semisimple with duals and has finite biproducts.
-/
import Canon.Lemmas.FusionTheory.SimpleObjects
import Canon.Lemmas.FusionTheory.Vacuum
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingVertex
import Canon.TensorCat.Basic
import Canon.TensorCat.Ribbon

/-!
# The category of a fusion theory as a fusion category

The objects of the labels of a fusion theory pair off into dual objects, every object is a finite
direct sum of them, finite direct sums exist, and the twist of a braiding is balanced.

## Main definitions

* `FusionTheory.sumObj`: the direct sum of finitely many objects.

## Main results

* `FusionTheory.splitting_unitL_comp_rightUnitor`, `splitting_unitR_comp_leftUnitor`: the unit
  vectors are the inverse unit isomorphisms.
* `FusionTheory.nonempty_exactPairing_simpleObj`: `a` and its antiparticle are dual.
* `FusionTheory.isSemisimple_obj`, `FusionTheory.Braiding.isTwist_twistNatIso`.
-/

open CategoryTheory MonoidalCategory Limits

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The unit vector of `a` and the vacuum is the inverse of the right unit isomorphism. -/
theorem splitting_unitL_comp_rightUnitor (a : M) :
    splitting (T.unitL a) ≫ (ρ_ (simpleObj T a)).hom = 𝟙 (simpleObj T a) :=
  simpleObj_hom_ext fun j => by
    obtain rfl : j = gen T a := rfl
    refine (splitting_comp_apply _ _ _).trans ?_
    refine (isoOfEquiv_hom_apply (rightUnitEquiv (simpleObj T a)) _ _).trans ?_
    exact (if_pos rfl).trans (Matrix.one_apply_eq _).symm

/-- The unit vector of the vacuum and `a` is the inverse of the left unit isomorphism. -/
theorem splitting_unitR_comp_leftUnitor (a : M) :
    splitting (T.unitR a) ≫ (λ_ (simpleObj T a)).hom = 𝟙 (simpleObj T a) :=
  simpleObj_hom_ext fun j => by
    obtain rfl : j = gen T a := rfl
    refine (splitting_comp_apply _ _ _).trans ?_
    refine (isoOfEquiv_hom_apply (leftUnitEquiv (simpleObj T a)) _ _).trans ?_
    exact (if_pos rfl).trans (Matrix.one_apply_eq _).symm

/-- The evaluation after a splitting into an antiparticle and a particle. -/
theorem splitting_comp_adjointHom_cupRev {a f : M} (j : T.V (T.dual a) a f) :
    splitting j ≫ adjointHom (splitting (T.cupRev a)) =
      if h : f = T.one then h ▸ 𝟙 (simpleObj T f) else 0 := by
  split_ifs with h
  · subst h
    have := T.subsingleton_V_one (T.dual a) a
    rw [splitting_comp_adjointHom, if_pos (Subsingleton.elim _ _), one_smul]
  · exact hom_simpleObj_eq_zero h _

variable (T) in
/-- The amplitude of the zigzag of a label. -/
noncomputable abbrev amplitude (a : M) : ℂ :=
  T.F a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩ ⟨T.one, T.unitL a, T.cupRev a⟩

/-- The zigzag of the pair creation and the pair annihilation of `a`. -/
theorem zigzag_right (a : M) :
    splitting (T.unitR a) ≫ splitting (T.cup a) ▷ simpleObj T a ≫
        (α_ (simpleObj T a) (simpleObj T (T.dual a)) (simpleObj T a)).hom ≫
          simpleObj T a ◁ adjointHom (splitting (T.cupRev a)) ≫ (ρ_ (simpleObj T a)).hom =
      amplitude T a • 𝟙 (simpleObj T a) := by
  have h := SplittingVertex.splitting_assoc (T.cup a) (T.unitR a)
  rw [reassoc_of% h]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, splitting_comp_adjointHom_cupRev]
  rw [Fintype.sum_eq_single (⟨T.one, T.unitL a, T.cupRev a⟩ :
    Σ f, T.V a f a × T.V (T.dual a) a f) fun r hr => ?_]
  · erw [dif_pos rfl, whiskerLeft_id, Category.id_comp, splitting_unitL_comp_rightUnitor]
  · obtain ⟨f, i, j⟩ := r
    rw [dif_neg fun hf : f = T.one => hr ?_]
    · simp
    · subst hf
      have := T.subsingleton_V_one (T.dual a) a
      rw [T.unitL_unique a i, Subsingleton.elim j (T.cupRev a)]

/-- The zigzag of the antiparticle. -/
theorem zigzag_left (a : M) :
    splitting (T.unitL (T.dual a)) ≫ simpleObj T (T.dual a) ◁ splitting (T.cup a) ≫
        (α_ (simpleObj T (T.dual a)) (simpleObj T a) (simpleObj T (T.dual a))).inv ≫
          adjointHom (splitting (T.cupRev a)) ▷ simpleObj T (T.dual a) ≫
            (λ_ (simpleObj T (T.dual a))).hom =
      amplitude T a • 𝟙 (simpleObj T (T.dual a)) := by
  have h := SplittingVertex.splitting_assoc_inv (T.unitL (T.dual a)) (T.cup a)
  rw [reassoc_of% h]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, splitting_comp_adjointHom_cupRev]
  rw [Fintype.sum_eq_single (⟨T.one, T.cupRev a, T.unitR (T.dual a)⟩ :
    Σ e, T.V (T.dual a) a e × T.V e (T.dual a) (T.dual a)) fun l hl => ?_]
  · erw [dif_pos rfl, id_whiskerRight, Category.id_comp, splitting_unitR_comp_leftUnitor,
      T.F_zigzag_star, star_star]
  · obtain ⟨e, i, j⟩ := l
    rw [dif_neg fun he : e = T.one => hl ?_]
    · simp
    · subst he
      have := T.subsingleton_V_one (T.dual a) a
      rw [T.unitR_unique _ j, Subsingleton.elim i (T.cupRev a)]

/-- A particle and its antiparticle are dual objects. -/
theorem nonempty_exactPairing_simpleObj (a : M) :
    Nonempty (ExactPairing (simpleObj T a) (simpleObj T (T.dual a))) := by
  have hu : amplitude T a ≠ 0 := T.duality a
  refine ⟨{
    coevaluation' := (amplitude T a)⁻¹ • splitting (T.cup a)
    evaluation' := adjointHom (splitting (T.cupRev a))
    coevaluation_evaluation' := ?_
    evaluation_coevaluation' := ?_ }⟩
  · rw [← cancel_epi (ρ_ _).inv, ← cancel_mono (λ_ _).hom]
    have hρ : (ρ_ (simpleObj T (T.dual a))).inv = splitting (T.unitL (T.dual a)) :=
      ((Iso.comp_hom_eq_id _).1 (splitting_unitL_comp_rightUnitor _)).symm
    erw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hρ]
    erw [zigzag_left, smul_smul, inv_mul_cancel₀ hu, one_smul]
    exact (splitting_unitL_comp_rightUnitor _).symm
  · rw [← cancel_epi (λ_ _).inv, ← cancel_mono (ρ_ _).hom]
    have hl : (λ_ (simpleObj T a)).inv = splitting (T.unitR a) :=
      ((Iso.comp_hom_eq_id _).1 (splitting_unitR_comp_leftUnitor _)).symm
    erw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hl]
    erw [zigzag_right, smul_smul, inv_mul_cancel₀ hu, one_smul]
    exact (splitting_unitR_comp_leftUnitor _).symm

/-- The direct sum of finitely many objects: the copies of each label side by side. -/
abbrev sumObj {n : ℕ} (f : Fin n → T.Obj) : T.Obj where
  carrier c := Σ i, (f i).carrier c

/-- The bicone of a direct sum. -/
noncomputable def sumBicone {n : ℕ} (f : Fin n → T.Obj) : Bicone f where
  pt := sumObj f
  π i c := fun p x => if p = ⟨i, x⟩ then 1 else 0
  ι i c := fun x p => if p = ⟨i, x⟩ then 1 else 0
  ι_π i j := by
    ext c x y
    change (∑ p : Σ k, (f k).carrier c,
      (if p = ⟨i, x⟩ then (1 : ℂ) else 0) * if p = ⟨j, y⟩ then 1 else 0) = _
    rw [Fintype.sum_eq_single ⟨i, x⟩ fun p hp => by rw [if_neg hp, zero_mul], if_pos rfl, one_mul]
    by_cases h : i = j
    · subst h
      simp [Matrix.one_apply]
    · rw [if_neg fun e => h (Sigma.mk.inj_iff.1 e).1, dif_neg h]
      rfl

/-- The bicone of a direct sum is a biproduct. -/
noncomputable def sumBiconeIsBilimit {n : ℕ} (f : Fin n → T.Obj) : (sumBicone f).IsBilimit :=
  isBilimitOfTotal _ (by
    ext c p q
    rw [Obj.sum_apply, Matrix.sum_apply, Obj.id_apply]
    change Σ k, (f k).carrier c at p q
    change (∑ i, ∑ x : (f i).carrier c,
      (if p = ⟨i, x⟩ then (1 : ℂ) else 0) * if q = ⟨i, x⟩ then 1 else 0) = _
    obtain ⟨i₀, x₀⟩ := p
    rw [Fintype.sum_eq_single i₀ fun i hi => Finset.sum_eq_zero fun x _ => mul_eq_zero_of_left
        (if_neg fun e => hi (Sigma.mk.inj_iff.1 e).1.symm) _,
      Fintype.sum_eq_single x₀ fun x hx => mul_eq_zero_of_left
        (if_neg fun e : (⟨i₀, x₀⟩ : Σ i, (f i).carrier c) = ⟨i₀, x⟩ =>
          hx (eq_of_heq (Sigma.mk.inj_iff.1 e).2).symm) _,
      if_pos rfl, one_mul]
    by_cases h : q = (⟨i₀, x₀⟩ : Σ i, (f i).carrier c)
    · exact (if_pos h).trans (h ▸ (Matrix.one_apply_eq (α := ℂ) q).symm)
    · exact (if_neg h).trans (Matrix.one_apply_ne (α := ℂ) (Ne.symm h)).symm)

/-- Finite direct sums exist. -/
theorem hasFiniteBiproducts_obj : HasFiniteBiproducts T.Obj :=
  ⟨fun _ => ⟨fun f => HasBiproduct.mk ⟨sumBicone f, sumBiconeIsBilimit f⟩⟩⟩

/-- Every object is a finite direct sum of the objects of the labels. -/
theorem isSemisimple_obj : TensorCat.IsSemisimple T.Obj := by
  refine ⟨fun X => ?_⟩
  let e := Fintype.equivFin (Σ c, X.carrier c)
  let f : Fin (Fintype.card (Σ c, X.carrier c)) → T.Obj := fun i => simpleObj T (e.symm i).1
  refine ⟨_, f, sumBicone f, fun i => simple_simpleObj _, ⟨sumBiconeIsBilimit f⟩,
    ⟨isoOfEquiv fun c => ?_⟩⟩
  exact {
    toFun := fun x => ⟨e ⟨c, x⟩, PUnit.unit, by rw [Equiv.symm_apply_apply]⟩
    invFun := fun p => p.2.2.symm ▸ (e.symm p.1).2
    left_inv := fun x => by
      have key : ∀ (z : Σ c', X.carrier c') (h : c = z.1), z = ⟨c, x⟩ → h.symm ▸ z.2 = x := by
        rintro z h rfl
        rfl
      exact key (e.symm (e ⟨c, x⟩)) (by rw [Equiv.symm_apply_apply]) (e.symm_apply_apply _)
    right_inv := fun ⟨i, y⟩ => by
      obtain ⟨⟨⟩, hy⟩ := y
      subst hy
      refine Sigma.ext (e.apply_symm_apply i) ?_
      exact Subtype.heq_iff_coe_eq (fun x => by simp) |>.2 rfl }

namespace Braiding

/-- The twist of a braiding is balanced. -/
theorem isTwist_twistNatIso (B : T.Braiding) :
    letI := B.braidedCategory
    TensorCat.IsTwist B.twistNatIso := by
  intro X Y
  exact B.twist_tensor X Y

end Braiding

/-- The parity of an object of the semion category: `-1` on the copies of the semion. -/
noncomputable def semionParity (X : semion.Obj) : X ⟶ X :=
  fun (a : ℤˣ) => ((a : ℤ) : ℂ) • (1 : Matrix (X.carrier a) (X.carrier a) ℂ)

/-- The parity is its own inverse. -/
theorem semionParity_comp_self (X : semion.Obj) : semionParity X ≫ semionParity X = 𝟙 X := by
  refine funext fun (a : ℤˣ) => ?_
  rcases Int.units_eq_one_or a with rfl | rfl <;> simp [semionParity]

/-- The parity of a product is the product of the parities. -/
theorem semionParity_tensor (X Y : semion.Obj) :
    semionParity (tensor X Y) = tensorMap (semionParity X) (semionParity Y) := by
  refine funext fun (u : ℤˣ) => ?_
  ext ⟨t, p⟩ ⟨t', q⟩
  simp only [semionParity, tensorMap, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, smul_smul]
  by_cases h : t = t'
  · subst h
    rw [Matrix.blockDiagonal'_apply_eq]
    have hu : t.1 * t.2 = u := p.2.down
    subst hu
    change ((↑(t.1 * t.2) : ℤ) : ℂ) *
        (1 : Matrix ((tensor X Y).carrier (t.1 * t.2)) ((tensor X Y).carrier (t.1 * t.2)) ℂ)
          ⟨t, p⟩ ⟨t, q⟩ =
      (((t.2 : ℤ) : ℂ) * ((t.1 : ℤ) : ℂ)) *
        (1 : Matrix ((X.carrier t.1 × Y.carrier t.2) × semion.V t.1 t.2 (t.1 * t.2))
          ((X.carrier t.1 × Y.carrier t.2) × semion.V t.1 t.2 (t.1 * t.2)) ℂ) p q
    by_cases hpq : p = q
    · subst hpq
      rw [Matrix.one_apply_eq]
      refine (congrArg (_ * ·) (Matrix.one_apply_eq _)).trans ?_
      simp [mul_comm]
    · rw [Matrix.one_apply_ne hpq]
      have hne : (⟨t, p⟩ : (tensor X Y).carrier (t.1 * t.2)) ≠ ⟨t, q⟩ := fun e =>
        hpq (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
      refine (congrArg (_ * ·) (Matrix.one_apply_ne hne)).trans ?_
      simp
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    exact (congrArg (_ * ·) (Matrix.one_apply_ne fun e => h (Sigma.mk.inj_iff.1 e).1)).trans
      (mul_zero _)

/-- The other balanced twist of the semion category, with the spin `-i` of the semion. -/
noncomputable def semionParityTwist : 𝟭 semion.Obj ≅ 𝟭 semion.Obj :=
  semionBraiding.twistNatIso ≪≫ NatIso.ofComponents
    (fun X => ⟨semionParity X, semionParity X, semionParity_comp_self X, semionParity_comp_self X⟩)
    fun f => funext fun a => by simp [semionParity]

/-- The other twist is balanced, as the parity is multiplicative. -/
theorem isTwist_semionParityTwist :
    letI := semionBraiding.braidedCategory
    TensorCat.IsTwist semionParityTwist := by
  let _ := semionBraiding.braidedCategory
  intro X Y
  change (semionBraiding.twist (tensor X Y)).hom ≫ semionParity (tensor X Y) = _
  rw [semionBraiding.twist_tensor, semionParity_tensor, Category.assoc, Category.assoc,
    tensorMap_comp]
  rfl

/-- The other twist has the conjugate spins. -/
theorem semionParityTwist_simpleObj (a : ℤˣ) :
    semionParityTwist.hom.app (simpleObj semion a) =
      star (semion.topologicalSpin semionBraiding a) • 𝟙 (simpleObj semion a) := by
  refine simpleObj_hom_ext fun j => ?_
  obtain rfl : j = gen semion a := rfl
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    simp +decide [semionParityTwist, semionParity, Braiding.twistNatIso, Braiding.twist,
      topologicalSpin_semionBraiding, semionPhase]

end FusionTheory
