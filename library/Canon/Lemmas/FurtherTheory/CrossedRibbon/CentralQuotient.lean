import Canon.Lemmas.FurtherTheory.CrossedRibbon.Examples
import Canon.Lemmas.TensorCat.VecG.CentralQuotient
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.Lemmas.TensorCat.VecG.RepresentativeFamily

/-!
# Graded vector spaces with conjugation as a modular crossed category

Let `φ : B →* G` have a section and a central kernel.  The vector spaces graded by `B` form a
braided `G`-crossed category `TensorCat.VecG.centralQuotient`, on which `G` acts by conjugation of
the degrees.

* `FurtherTheory.CrossedRibbon.mat_crossedTwist_centralQuotient`: its twist is the identity matrix.
* `FurtherTheory.CrossedRibbon.isGRibbon_centralQuotient`: it is `G`-ribbon.
* `FurtherTheory.CrossedRibbon.isGModular_centralQuotient_iff`: for a finite group `B` it is
  `G`-modular exactly when `φ` is injective.
* `FurtherTheory.CrossedRibbon.isGModular_conj`: so the vector spaces graded by a finite group,
  which permutes them by conjugation, are modular.
-/

universe u v w

namespace FurtherTheory.CrossedRibbon

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG groupCohomology

variable {k : Type u} [Field k] {B : Type v} [Group B] {G : Type w} [Group G]

section Matrices

/-- The partial trace on the right of a morphism `X ⊗ X ⟶ Z ⊗ X`, by its matrix. -/
theorem mat_partialTrace {X Z : VecG k (1 : mulCocycles₃ B kˣ)} (c : X ⊗ X ⟶ Z ⊗ X) (i : X.ι)
    (j : Z.ι) :
    mat ((ρ_ X).inv ≫ X ◁ η_ X (Xᘁ : VecG k (1 : mulCocycles₃ B kˣ)) ≫ (α_ X X _).inv ≫ c ▷ _ ≫
        (α_ Z X _).hom ≫ Z ◁ ((PivotalCategoryB.pivotalIso X).hom ▷ _ ≫ ε_ _ _) ≫ (ρ_ Z).hom) i j =
      ∑ a, mat c (i, a) (j, a) := by
  have hone : ∀ a b d : B, (1 : mulCocycles₃ B kˣ).1 a b d = 1 := fun _ _ _ => rfl
  rw [pivotalIso_hom_whiskerRight_comp_evaluation, mat_rightUnitor_inv_comp, mat_whiskerLeft_comp,
    hone, inv_one, Units.val_one, one_mul]
  change ∑ p : X.ι × X.ι, _ = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [mat_rightCoev, if_pos rfl, one_mul, mat_associator_inv_comp, mat_whiskerRight_comp, hone,
      inv_one, Units.val_one, one_mul]
    have h : ∀ p : Z.ι × X.ι, mat ((α_ Z X (Xᘁ : VecG k (1 : mulCocycles₃ B kˣ))).hom ≫
        Z ◁ X.pivotalEv ≫ (ρ_ Z).hom) (p, a) j = if p = (j, a) then 1 else 0 := by
      rintro ⟨z, x⟩
      rw [mat_associator_hom_comp, hone, Units.val_one, one_mul, mat_whiskerLeft_comp]
      change ∑ u : PUnit, _ = _
      rw [Fintype.sum_unique, mat_pivotalEv, mat_rightUnitor_hom, hone, Units.val_one]
      simp [← ite_and, and_comm]
    change ∑ p : Z.ι × X.ι, _ = _
    rw [Finset.sum_eq_single (j, a)]
    · rw [h, if_pos rfl, mul_one]
    · intro b _ hb
      rw [h, if_neg hb, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro b _ hb
    rw [mat_rightCoev, if_neg (Ne.symm hb), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Morphisms with identity matrices compose to one with the identity matrix. -/
theorem mat_comp_eq_ite {ι : Type} [Fintype ι] [DecidableEq ι] {d₁ d₂ d₃ : ι → B}
    {f : (Obj.of k (1 : mulCocycles₃ B kˣ) ι d₁ : VecG k 1) ⟶ Obj.of k 1 ι d₂}
    {f' : (Obj.of k (1 : mulCocycles₃ B kˣ) ι d₂ : VecG k 1) ⟶ Obj.of k 1 ι d₃}
    (hf : ∀ i j, mat f i j = if i = j then 1 else 0)
    (hf' : ∀ i j, mat f' i j = if i = j then 1 else 0) (i j : ι) :
    mat (f ≫ f') i j = if i = j then 1 else 0 := by
  rw [mat_comp_apply]
  simp [hf, hf']

/-- Conjugation carries a pairing to the pairing with the same matrix. -/
theorem mat_conj_pairing (b : B) {X Y : VecG k (1 : mulCocycles₃ B kˣ)}
    (f : X ⊗ Y ⟶ 𝟙_ (VecG k (1 : mulCocycles₃ B kˣ))) (p : X.ι × Y.ι) (u : PUnit) :
    mat ((pushμ (conjCocycleHom k B b) X Y).hom ≫ conjMap b f ≫
      (pushε (conjCocycleHom k B b)).inv) p u = mat f p u := by
  have h : (pushε (conjCocycleHom k B b)).inv = mono (Equiv.refl PUnit).symm
      (degPreserving_pushUnit (conjCocycleHom k B b)).symm (fun _ => 1) :=
    mono_congr (he := (degPreserving_pushUnit (conjCocycleHom k B b)).symm) (fun _ => rfl)
      fun _ => by rw [inv_one, Units.val_one]
  rw [mat_pushμ_hom_comp, h, mat_comp_mono, mul_one]
  rfl

/-- The evaluation of a dual pairs each basis vector with its dual. -/
theorem mat_evaluation_of_one (X : VecG k (1 : mulCocycles₃ B kˣ)) (p : X.ι × X.ι) (u : PUnit) :
    mat (ε_ X (Xᘁ : VecG k (1 : mulCocycles₃ B kˣ))) p u = if p.1 = p.2 then 1 else 0 := by
  have h : ∀ g : B, evScalar (1 : mulCocycles₃ B kˣ) g = 1 := fun g => by simp [evScalar]
  rw [mat_rightEv, h, Units.val_one]

end Matrices

section Duals

/-- The conjugate of the dual has the degrees of the dual of the conjugate. -/
theorem degPreserving_conjDual (b : B) (X : VecG k (1 : mulCocycles₃ B kˣ)) :
    Obj.DegPreserving (conjObj b (Xᘁ : VecG k (1 : mulCocycles₃ B kˣ)))
      ((conjObj b X)ᘁ : VecG k (1 : mulCocycles₃ B kˣ)) (Equiv.refl X.ι) := fun i => by
  change (b * X.deg i * b⁻¹)⁻¹ = b * (X.deg i)⁻¹ * b⁻¹
  group

/-- The conjugate of the dual is the dual of the conjugate. -/
def conjDual (b : B) (X : VecG k (1 : mulCocycles₃ B kˣ)) :
    conjObj b (Xᘁ : VecG k (1 : mulCocycles₃ B kˣ)) ⟶
      ((conjObj b X)ᘁ : VecG k (1 : mulCocycles₃ B kˣ)) :=
  mono (Equiv.refl X.ι) (degPreserving_conjDual b X) fun _ => 1

/-- Conjugation respects the evaluation of the dual. -/
theorem conjDual_evaluation (b : B) (X : VecG k (1 : mulCocycles₃ B kˣ)) :
    conjDual b X ▷ conjObj b X ≫ ε_ (conjObj b X) _ =
      (pushμ (conjCocycleHom k B b) _ X).hom ≫ conjMap b (ε_ X _) ≫
        (pushε (conjCocycleHom k B b)).inv := by
  apply hom_ext
  rintro ⟨i, j⟩ u
  rw [mat_conj_pairing, mat_evaluation_of_one, conjDual, mono_whiskerRight, mat_mono_comp,
    one_mul, mat_evaluation_of_one]
  rfl

/-- Conjugation respects the evaluation on the other side, which the pivotal structure gives. -/
theorem conjDual_pivotalEv (b : B) (X : VecG k (1 : mulCocycles₃ B kˣ)) :
    conjObj b X ◁ conjDual b X ≫ (PivotalCategoryB.pivotalIso (conjObj b X)).hom ▷ _ ≫ ε_ _ _ =
      (pushμ (conjCocycleHom k B b) X _).hom ≫
        conjMap b ((PivotalCategoryB.pivotalIso X).hom ▷ _ ≫ ε_ _ _) ≫
          (pushε (conjCocycleHom k B b)).inv := by
  apply hom_ext
  rintro ⟨i, j⟩ u
  rw [pivotalIso_hom_whiskerRight_comp_evaluation, pivotalIso_hom_whiskerRight_comp_evaluation,
    mat_conj_pairing, mat_pivotalEv, conjDual, whiskerLeft_mono, mat_mono_comp, one_mul,
    mat_pivotalEv]
  rfl

/-- Morphisms `X ⟶ b X b⁻¹` and `b Xᘁ b⁻¹ ⟶ Xᘁ` with identity matrices are dual to each other. -/
theorem whiskerRight_comp_evaluation_conj (b : B) (X : VecG k (1 : mulCocycles₃ B kˣ))
    {t : conjObj b (Xᘁ : VecG k (1 : mulCocycles₃ B kˣ)) ⟶ (Xᘁ : VecG k (1 : mulCocycles₃ B kˣ))}
    (ht : ∀ i j : X.ι, mat t i j = if i = j then 1 else 0) {s : X ⟶ conjObj b X}
    (hs : ∀ i j : X.ι, mat s i j = if i = j then 1 else 0) :
    t ▷ X ≫ ε_ X _ = conjObj b (Xᘁ : VecG k (1 : mulCocycles₃ B kˣ)) ◁ s ≫
      (pushμ (conjCocycleHom k B b) _ X).hom ≫ conjMap b (ε_ X _) ≫
        (pushε (conjCocycleHom k B b)).inv := by
  apply hom_ext
  rintro ⟨i, j⟩ u
  rw [mat_whiskerRight_comp, mat_whiskerLeft_comp]
  have h₁ : ∀ y : X.ι, mat t i y * mat (ε_ X (Xᘁ : VecG k (1 : mulCocycles₃ B kˣ))) (y, j) u =
      if i = y then (if y = j then 1 else 0) else 0 := fun y => by
    rw [ht i y, mat_evaluation_of_one, ite_mul, one_mul, zero_mul]
  have h₂ : ∀ y : X.ι, mat s j y * mat ((pushμ (conjCocycleHom k B b) _ X).hom ≫
      conjMap b (ε_ X (Xᘁ : VecG k (1 : mulCocycles₃ B kˣ))) ≫
        (pushε (conjCocycleHom k B b)).inv) (i, y) u =
      if j = y then (if i = y then 1 else 0) else 0 := fun y => by
    rw [hs j y, mat_conj_pairing, mat_evaluation_of_one, ite_mul, one_mul, zero_mul]
  refine (Finset.sum_congr rfl fun y _ => h₁ y).trans
    (Eq.trans ?_ (Finset.sum_congr rfl fun y _ => h₂ y).symm)
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]

end Duals

variable (q : CentralSection B G)

/-- The twist of an object is the identity matrix. -/
theorem mat_crossedTwist_centralQuotient (g : G) (X : VecG k (1 : mulCocycles₃ B kˣ))
    (hX : (centralQuotient q).grading.component g X) (i j : X.ι) :
    mat (Y := conjObj (q.lift g) X) ((centralQuotient q).crossedTwist g X hX) i j =
      if i = j then 1 else 0 := by
  have hX' : ∀ i, q.toMonoidHom (X.deg i) = g := hX
  refine (mat_partialTrace (liftCrossedIso q g X hX' X).hom i j).trans ?_
  have h : ∀ a : X.ι, mat (liftCrossedIso q g X hX' X).hom (i, a) (j, a) =
      if i = j then (if a = i then 1 else 0) else 0 := fun a => by
    rw [liftCrossedIso_hom, mat_mono_apply]
    change (if (a, i) = (j, a) then (1 : k) else 0) = _
    aesop
  rw [Finset.sum_congr rfl fun a _ => h a]
  by_cases hij : i = j <;> simp [hij]

/-- The unit isomorphism of the action is the identity matrix. -/
theorem mat_unitIso_centralQuotient (X : VecG k (1 : mulCocycles₃ B kˣ)) (i j : X.ι) :
    mat (Y := X) ((centralQuotient q).action.unitIso.hom.app X) i j = if i = j then 1 else 0 := by
  have h : conjMap (Y := X) (q.lift 1) ((centralQuotient (k := k) q).action.unitIso.hom.app X) =
      (liftCompApp q 1 1 X).hom ≫
        eqToHom (congrArg (fun m => conjObj m X) (congrArg q.lift (one_mul 1))) := by
    refine ((centralQuotient (k := k) q).action.map_unitIso_hom_app X).trans ?_
    rw [NatTrans.comp_app, GroupAction.congrIso_hom_app]
    rfl
  rw [eqToHom_conjObj (congrArg q.lift (one_mul 1)), liftCompApp_hom, mono_comp_mono] at h
  refine (congrFun (congrFun (congrArg mat h) i) j).trans ?_
  change (if i = j then (1 : k) * 1 else 0) = _
  rw [one_mul]

/-- The twist of a translate, carried back, is the identity matrix. -/
theorem mat_transport_centralQuotient (g : G) (X : VecG k (1 : mulCocycles₃ B kˣ))
    (hX : (centralQuotient q).grading.component g⁻¹ (((centralQuotient q).action.F g).obj X))
    (i j : X.ι) :
    mat (X := conjObj (q.lift g) X) (Y := X) ((centralQuotient q).crossedTwist g⁻¹ _ hX ≫
      ((centralQuotient q).action.γ g⁻¹ g).hom.app X ≫
        eqToHom (congrArg (fun m => ((centralQuotient q).action.F m).obj X) (inv_mul_cancel g)) ≫
          (centralQuotient q).action.unitIso.hom.app X) i j = if i = j then 1 else 0 := by
  have h₁ : ∀ i j : X.ι, mat (X := conjObj (q.lift g) X)
      (Y := conjObj (q.lift g⁻¹) (conjObj (q.lift g) X))
      ((centralQuotient q).crossedTwist g⁻¹ (((centralQuotient q).action.F g).obj X) hX) i j =
      if i = j then 1 else 0 := mat_crossedTwist_centralQuotient q g⁻¹ _ hX
  have h₂ : ∀ i j : X.ι, mat (liftCompApp q g⁻¹ g X).hom i j = if i = j then 1 else 0 :=
    fun i j => by
      rw [liftCompApp_hom]
      rfl
  have h₃ : ∀ i j : X.ι, mat (X := conjObj (q.lift (g⁻¹ * g)) X) (Y := conjObj (q.lift 1) X)
      (eqToHom (congrArg (fun m => conjObj m X) (congrArg q.lift (inv_mul_cancel g)))) i j =
        if i = j then 1 else 0 := fun i j => by
    rw [eqToHom_conjObj (congrArg q.lift (inv_mul_cancel g))]
    rfl
  let d (b : B) (i : X.ι) : B := (conjObj b X).deg i
  have h₅ := mat_comp_eq_ite (d₁ := d (q.lift (g⁻¹ * g))) (d₂ := d (q.lift 1)) (d₃ := X.deg) h₃
    (mat_unitIso_centralQuotient q X)
  have h₆ := mat_comp_eq_ite (d₁ := (conjObj (q.lift g⁻¹) (conjObj (q.lift g) X)).deg)
    (d₂ := d (q.lift (g⁻¹ * g))) (d₃ := X.deg) h₂ h₅
  exact mat_comp_eq_ite (d₁ := d (q.lift g))
    (d₂ := (conjObj (q.lift g⁻¹) (conjObj (q.lift g) X)).deg) (d₃ := X.deg) h₁ h₆ i j

/-- The graded vector spaces of a central extension, with the quotient acting by conjugation, are
ribbon. -/
theorem isGRibbon_centralQuotient : (centralQuotient (k := k) q).IsGRibbon where
  dual_mem := dual_mem_of_grading _
  isPivotalFunctor g X :=
    ⟨conjDual (q.lift g) X, conjDual_evaluation (q.lift g) X, conjDual_pivotalEv (q.lift g) X⟩
  twist_dual g X hX hY :=
    whiskerRight_comp_evaluation_conj (q.lift g) X (mat_transport_centralQuotient q g _ hY)
      (mat_crossedTwist_centralQuotient q g X hX)

/-- The braiding of two objects of degree `1` exchanges the factors. -/
theorem mat_trivialBraiding_centralQuotient (X : VecG k (1 : mulCocycles₃ B kˣ))
    (hX : (centralQuotient q).grading.component 1 X) (Y : VecG k (1 : mulCocycles₃ B kˣ))
    (p : X.ι × Y.ι) (p' : Y.ι × X.ι) :
    mat (X := X ⊗ Y) (Y := Y ⊗ X) ((centralQuotient q).trivialBraiding X hX Y).hom p p' =
      if (p.2, p.1) = p' then 1 else 0 := by
  have hX' : ∀ i, q.toMonoidHom (X.deg i) = 1 := hX
  have h : ∀ t : conjObj (q.lift 1) Y ⟶ Y, (∀ i j : Y.ι, mat t i j = if i = j then 1 else 0) →
      mat ((liftCrossedIso q 1 X hX' Y).hom ≫ t ▷ X) p p' = if (p.2, p.1) = p' then 1 else 0 := by
    intro t ht
    rw [liftCrossedIso_hom, mat_mono_comp, one_mul, mat_whiskerRight]
    change (if p.1 = p'.2 then mat t p.2 p'.1 else 0) = _
    rw [ht p.2 p'.1]
    obtain ⟨i, j⟩ := p
    obtain ⟨j', i'⟩ := p'
    simp [← ite_and, and_comm]
  exact h _ (mat_unitIso_centralQuotient q Y)

/-- The double braiding of two objects of degree `1` is the identity. -/
theorem trivialBraiding_comp_trivialBraiding_centralQuotient (X Y : VecG k (1 : mulCocycles₃ B kˣ))
    (hX : (centralQuotient q).grading.component 1 X)
    (hY : (centralQuotient q).grading.component 1 Y) :
    ((centralQuotient q).trivialBraiding X hX Y).hom ≫
      ((centralQuotient q).trivialBraiding Y hY X).hom = 𝟙 (X ⊗ Y) := by
  apply hom_ext
  intro p p''
  rw [mat_comp_apply]
  change ∑ p' : Y.ι × X.ι, _ = _
  rw [Finset.sum_congr rfl fun p' _ => congrArg₂ (· * ·)
    (mat_trivialBraiding_centralQuotient q X hX Y p p')
    (mat_trivialBraiding_centralQuotient q Y hY X p' p'')]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact (mat_id_apply (X ⊗ Y) p p'').symm

/-- The graded vector spaces of a finite central extension, with the quotient acting by conjugation,
are modular exactly when the kernel is trivial. -/
theorem isGModular_centralQuotient_iff [Finite B] :
    (centralQuotient (k := k) q).IsGModular ↔ Function.Injective q.toMonoidHom := by
  have hfusion : (centralQuotient (k := k) q).grading.IsGFusion k :=
    isGFusion_gradingOfHom _ fun g => ⟨_, q.map_lift g⟩
  have hone : ∀ {n : ℕ} {I : Fin n → VecG k (1 : mulCocycles₃ B kˣ)}
      (h : (centralQuotient q).grading.IsRepresentativeSimples k 1 I) (i j : Fin n),
      PivotalCategoryB.scalarTrace k
        (((centralQuotient q).trivialBraiding (I i) (h.mem i) (I j)).hom ≫
          ((centralQuotient q).trivialBraiding (I j) (h.mem j) (I i)).hom) = 1 := by
    intro n I h i j
    obtain ⟨e, he⟩ := exists_equiv_fibre _ 1 h
    obtain ⟨a, ha⟩ := (he i).1
    obtain ⟨b, hb⟩ := (he j).1
    have hc : Fintype.card (I i ⊗ I j).ι = 1 :=
      Fintype.card_eq_one_iff.2 ⟨(a, b), fun p => Prod.ext (ha p.1) (hb p.2)⟩
    rw [trivialBraiding_comp_trivialBraiding_centralQuotient, scalarTrace_eq, mat_id,
      Matrix.trace_one, hc, Nat.cast_one]
  constructor
  · intro h
    obtain ⟨n, I, hI⟩ := hfusion.exists_simples 1
    obtain ⟨e, -⟩ := exists_equiv_fibre _ 1 hI
    refine (injective_iff_map_eq_one _).2 fun b hb => by_contra fun hb' => ?_
    refine (h.2.2.2 n I hI).ne_zero (Matrix.det_zero_of_row_eq (i := e.symm ⟨b, hb⟩)
      (j := e.symm ⟨1, map_one _⟩) (fun h => hb' (congrArg Subtype.val (e.symm.injective h))) ?_)
    exact funext fun j => (hone hI _ j).trans (hone hI _ j).symm
  · intro h
    refine ⟨hfusion, inferInstance, isGRibbon_centralQuotient q, fun n I hI => ?_⟩
    obtain ⟨e, -⟩ := exists_equiv_fibre _ 1 hI
    have : Subsingleton (Fin n) :=
      ⟨fun i j => e.injective (Subtype.ext (h ((e i).2.trans (e j).2.symm)))⟩
    rw [Matrix.det_eq_elem_of_subsingleton _ (e.symm ⟨1, map_one _⟩)]
    exact (congrArg IsUnit (hone hI _ _)).mpr isUnit_one

/-- A group as the central extension of itself with trivial kernel. -/
def selfSection (G : Type w) [Group G] : CentralSection G G where
  toMonoidHom := MonoidHom.id G
  lift := id
  map_lift _ := rfl
  mem_center b hb := by
    obtain rfl : b = 1 := hb
    exact Subgroup.one_mem _

/-- The vector spaces graded by a finite group, which permutes them by conjugation, are modular. -/
theorem isGModular_conj (k : Type u) [Field k] (G : Type w) [Group G] [Finite G] :
    (centralQuotient (k := k) (selfSection G)).IsGModular :=
  (isGModular_centralQuotient_iff _).2 Function.injective_id

end FurtherTheory.CrossedRibbon
