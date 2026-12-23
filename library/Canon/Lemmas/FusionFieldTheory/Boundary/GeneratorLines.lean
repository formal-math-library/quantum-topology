/-
The lines of the first factor acting on a generator of a boundary of graded vector spaces.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularClasses
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularInvariants
import Canon.Lemmas.Semisimple.AdditiveExtension
import Canon.Lemmas.Semisimple.FamilyEquivalence
import Canon.Lemmas.Semisimple.FullImage
import Canon.Lemmas.TensorCat.Dual.UnitSectionMonoidal
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple

/-!
# The first factor on a generator

Let `E = C ⊠ Cᵐᵒᵖ` for `C = Vec_G^ω` act on a boundary with a generator `o` whose endomorphisms
are scalars and which, in each second degree, exactly one pair of lines fixes. Then `C` acts
simply transitively: `a ↦ o ⊙ (a ⊠ 1)` is an equivalence of `C` with the boundary.

* `FusionFieldTheory.Boundary.isEquivalence_of_orthogonal_image`: linear functors carrying a
  complete orthogonal family to one.
* `FusionFieldTheory.Boundary.exists_lineFunctor`: the monoidal functor `a ↦ a ⊠ 1`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple MonoidalCategory TensorCat
  TensorCat.FinBimodCat TensorCat.VecG MonoidalOpposite

open scoped MonoidalRightAction

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w v u₁ u₂ u₃

/-- A linear functor which carries a complete orthogonal family with scalar endomorphisms to one
is an equivalence. -/
theorem isEquivalence_of_orthogonal_image {k : Type w} [Field k] {C : Type u₁} [Category.{v} C]
    [Preadditive C] [Linear k C] [HasFiniteBiproducts C] {D : Type u₂} [Category.{v} D]
    [Preadditive D] [Linear k D] [HasFiniteBiproducts D] {I : Type u₃} {X : I → C}
    (T : C ⥤ D) [T.Additive] [T.Linear k] (oX : HomOrthogonal X)
    (hX : ∀ i, Function.Bijective (algebraMap k (End (X i))))
    (dX : ∀ Z : C, Nonempty (Decomposition X Z)) (oY : HomOrthogonal fun i => T.obj (X i))
    (hY : ∀ i, Function.Bijective (algebraMap k (End (T.obj (X i)))))
    (dY : ∀ Z : D, Nonempty (Decomposition (fun i => T.obj (X i)) Z)) : T.IsEquivalence := by
  obtain ⟨F, _, _, e⟩ :=
    exists_equivalence_of_families oX hX (fun i => T.obj (X i)) oY hY dX dY
  obtain ⟨τ, -⟩ := exists_natIso_of_additive dX F.functor T (fun i => (e i).some)
    fun {i i'} u => by
      by_cases h : i = i'
      · subst h
        obtain ⟨r, rfl⟩ := exists_smul_id_eq (hX i) u
        simp
      · simp [oX.eq_zero h u]
  exact Functor.isEquivalence_of_iso τ

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {c : FinBimodCat k (vect k) E} {o : c.carrier}

/-- The action by an invertible object loses no morphism. -/
theorem eq_of_actionHomLeft_eq {x y : c.carrier} {q q' : E.carrier} (i : q ⊗ q' ≅ 𝟙_ E.carrier)
    {m m' : x ⟶ y} (h : m ⊵ᵣ q = m' ⊵ᵣ q) : m = m' := by
  have h1 : m ⊵ᵣ (q ⊗ q') = m' ⊵ᵣ (q ⊗ q') := by
    rw [MonoidalRightAction.actionHomLeft_tensor, MonoidalRightAction.actionHomLeft_tensor, h]
  have h2 : ∀ n : x ⟶ y, n ⊵ᵣ 𝟙_ E.carrier = x ⊴ᵣ i.inv ≫ n ⊵ᵣ (q ⊗ q') ≫ y ⊴ᵣ i.hom := fun n => by
    rw [← MonoidalRightAction.action_exchange n i.hom,
      ← MonoidalRightAction.actionHomRight_comp_assoc, i.inv_hom_id,
      MonoidalRightAction.actionHomRight_id, Category.id_comp]
  have h3 : m ⊵ᵣ 𝟙_ E.carrier = m' ⊵ᵣ 𝟙_ E.carrier := by rw [h2, h2, h1]
  simpa using h3

variable [IsSemisimple E.carrier] [HasFiniteBiproducts c.carrier]
  (hgen : ∀ X : c.carrier, ∃ e : E.carrier, Nonempty (X ≅ o ⊙ᵣ e)) (hne : 𝟙 o ≠ 0)
  (hend : ∀ e : o ⟶ o, ∃ r : k, e = r • 𝟙 o)
  (hc : ∀ b, ∃ a, Nonempty (o ⊙ᵣ P.functor.obj (single k ω a, mop (single k ω b)) ≅ o) ∧
    ∀ a', a' ≠ a → ∀ e : o ⊙ᵣ P.functor.obj (single k ω a', mop (single k ω b)) ⟶ o, e = 0)

set_option backward.isDefEq.respectTransparency false in
include hgen hne hend hc in
/-- **The first factor.** A monoidal functor sending the line of degree `a` to the pair `(a, 1)`
makes `a ↦ o ⊙ (a ⊠ 1)` an equivalence. -/
theorem exists_lineFunctor :
    ∃ (F : VecG k ω ⥤ E.carrier) (_ : F.Monoidal),
      (F ⋙ MonoidalRightAction.actionLeft E.carrier o).IsEquivalence ∧
      ∀ a, Nonempty (F.obj (single k ω a) ≅
        P.functor.obj (single k ω a, mop (single k ω 1))) := by
  classical
  let C := VecG.finTensorCat k ω
  let F : VecG k ω ⥤ E.carrier :=
    Prod.sectL C.carrier (𝟙_ C.mop.carrier) ⋙ P.functor
  have hFm : (Prod.sectL C.carrier (𝟙_ C.mop.carrier)).Monoidal := sectLUnitMonoidal _ _
  let pr (x y : G) : E.carrier := P.functor.obj (single k ω x, mop (single k ω y))
  obtain ⟨l₁⟩ := nonempty_unit_iso_single (k := k) (G := G) (ω := ω)
  let iF (a : G) : F.obj (single k ω a) ≅ pr a 1 :=
    P.functor.mapIso ((Iso.refl (single k ω a : C.carrier)).prod l₁.mop)
  have hmul : ∀ x y x' y' : G, Nonempty (pr x y ⊗ pr x' y' ≅ pr (x * x') (y' * y)) :=
    fun x y x' y' => by
      obtain ⟨l⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) x x'
      obtain ⟨l'⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) y' y
      exact ⟨Functor.Monoidal.μIso P.functor _ _ ≪≫ P.functor.mapIso (l.prod l'.mop)⟩
  have h11 : Nonempty (pr 1 1 ≅ 𝟙_ E.carrier) :=
    ⟨P.functor.mapIso ((l₁.symm).prod l₁.symm.mop) ≪≫ (Functor.Monoidal.εIso P.functor).symm⟩
  have hinv : ∀ x, Nonempty (pr x 1 ⊗ pr x⁻¹ 1 ≅ 𝟙_ E.carrier) := fun x =>
    ⟨(hmul x 1 x⁻¹ 1).some ≪≫ eqToIso (by rw [mul_inv_cancel, one_mul]) ≪≫ h11.some⟩
  -- the pair of degree one fixes the generator
  have ho1 : ∀ a', a' ≠ 1 → ∀ e : o ⊙ᵣ pr a' 1 ⟶ o, e = 0 := by
    obtain ⟨a, -, h0⟩ := hc 1
    obtain rfl : a = 1 := by
      by_contra h
      obtain ⟨i⟩ := h11
      let j : o ⊙ᵣ pr 1 1 ≅ o :=
        (MonoidalRightAction.actionLeft E.carrier o).mapIso i ≪≫ ρᵣ o
      exact hne (by rw [← j.inv_hom_id, h0 1 (Ne.symm h) j.hom, comp_zero])
    exact h0
  let T := F ⋙ MonoidalRightAction.actionLeft E.carrier o
  have hmove : ∀ x y : G, Nonempty (T.obj (single k ω x) ⊙ᵣ pr y 1 ≅ o ⊙ᵣ pr (x * y) 1) :=
    fun x y => ⟨(MonoidalRightAction.actionAssocIso o _ _).symm ≪≫
      (MonoidalRightAction.actionLeft E.carrier o).mapIso
        (whiskerRightIso (iF x) _ ≪≫ (hmul x 1 y 1).some ≪≫ eqToIso (by rw [one_mul]))⟩
  have hback : ∀ x, Nonempty (T.obj (single k ω x) ⊙ᵣ pr x⁻¹ 1 ≅ o) := fun x =>
    ⟨(hmove x x⁻¹).some ≪≫ (MonoidalRightAction.actionLeft E.carrier o).mapIso
      (eqToIso (by rw [mul_inv_cancel]) ≪≫ h11.some) ≪≫ ρᵣ o⟩
  have oY : HomOrthogonal fun g => T.obj (single k ω g) := fun x y hxy => ⟨fun f f' => by
    have key : ∀ e : T.obj (single k ω x) ⊙ᵣ pr y⁻¹ 1 ⟶ T.obj (single k ω y) ⊙ᵣ pr y⁻¹ 1,
        e = 0 := fun e => by
      obtain ⟨i⟩ := hmove x y⁻¹
      obtain ⟨j⟩ := hback y
      have h0 := ho1 (x * y⁻¹) (fun h => hxy (mul_inv_eq_one.1 h)) (i.inv ≫ e ≫ j.hom)
      simpa using congrArg (fun t => i.hom ≫ t ≫ j.inv) h0
    exact eq_of_actionHomLeft_eq (hinv y⁻¹).some ((key _).trans (key _).symm)⟩
  have hY : ∀ g, Function.Bijective (algebraMap k (End (T.obj (single k ω g)))) := fun g => by
    obtain ⟨j⟩ := hback g
    let R := MonoidalRightAction.actionRight c.carrier (pr g⁻¹ 1)
    have hne' : 𝟙 (T.obj (single k ω g)) ≠ 0 := fun h => hne (by
      rw [← j.inv_hom_id, ← Category.id_comp j.hom]
      have := congrArg R.map h
      rw [R.map_id, R.map_zero] at this
      rw [show 𝟙 (T.obj (single k ω g) ⊙ᵣ pr g⁻¹ 1) = 0 from this, zero_comp, comp_zero])
    refine ⟨fun r s h => smul_left_injective k hne' ?_, fun f => ?_⟩
    · rw [algebraMap_end_apply, algebraMap_end_apply] at h
      exact h
    · obtain ⟨r, hr⟩ := hend (j.inv ≫ R.map f ≫ j.hom)
      refine ⟨r, eq_of_actionHomLeft_eq (hinv g⁻¹).some ?_⟩
      rw [algebraMap_end_apply]
      change R.map (r • 𝟙 _) = R.map f
      rw [R.map_smul, R.map_id, ← cancel_epi j.inv, ← cancel_mono j.hom, Category.assoc,
        Category.assoc, hr, Linear.smul_comp, Linear.comp_smul, ← j.inv_hom_id]
      exact congrArg (fun t => r • (j.inv ≫ t)) (Category.id_comp j.hom)
  have : T.Additive := ⟨fun {X Y f g} => by
    have := ((P.isDeligneTensorProduct).isRightExactBilinear.2 (𝟙_ C.mop.carrier)).1
    exact (congrArg (MonoidalRightAction.actionLeft E.carrier o).map
      (((Functor.curry.obj P.functor).flip.obj (𝟙_ C.mop.carrier)).map_add (f := f) (g := g))).trans
      ((c.rightAction_bilinear.2 o).1.map_add)⟩
  have : T.Linear k := ⟨fun {X Y} f (r : k) => by
    have := ((P.isDeligneTensorProduct).isRightExactBilinear.2 (𝟙_ C.mop.carrier)).2.1
    exact (congrArg (MonoidalRightAction.actionLeft E.carrier o).map
      (((Functor.curry.obj P.functor).flip.obj (𝟙_ C.mop.carrier)).map_smul r f)).trans
      ((c.rightAction_bilinear.2 o).2.1.map_smul _ r)⟩
  have hX : ∀ g : G, Function.Bijective (algebraMap k (End (single k ω g))) := fun g =>
    ⟨fun r s h => smul_left_injective k (id_single_ne_zero g) (by
      rw [algebraMap_end_apply, algebraMap_end_apply] at h
      exact h), fun f => ⟨_, (algebraMap_end_apply _ _).trans (single_hom_eq_smul_id f).symm⟩⟩
  refine ⟨F, (inferInstance :
    (Prod.sectL C.carrier (𝟙_ C.mop.carrier) ⋙ P.functor).Monoidal),
    isEquivalence_of_orthogonal_image T homOrthogonal_single hX nonempty_decomposition_single oY hY (fun Z => ?_), fun a => ⟨iF a⟩⟩
  obtain ⟨e, ⟨i⟩⟩ := hgen Z
  obtain ⟨J, _, a, b, p, q, hsum⟩ := exists_sum_pairs P e
  choose a₀ ha₀ _ using hc
  have hline : ∀ x y, Nonempty (o ⊙ᵣ pr x y ≅ T.obj (single k ω ((a₀ y)⁻¹ * x))) := fun x y =>
    ⟨(MonoidalRightAction.actionLeft E.carrier o).mapIso (eqToIso (by
        rw [mul_inv_cancel_left, one_mul]) ≪≫ (hmul (a₀ y) y ((a₀ y)⁻¹ * x) 1).some.symm ≪≫
          whiskerLeftIso _ (iF _).symm) ≪≫
      MonoidalRightAction.actionAssocIso o _ _ ≪≫
        (MonoidalRightAction.actionRight c.carrier _).mapIso (ha₀ y).some⟩
  let L := MonoidalRightAction.actionLeft E.carrier o
  have : L.Additive := (c.rightAction_bilinear.2 o).1
  refine Decomposition.nonempty_of_sum_comp_eq_id (k := k) oY
    (fun g f => ((hY g).2 f).imp fun r hr => hr.symm.trans (algebraMap_end_apply _ _))
    (fun j => (a₀ (b j))⁻¹ * a j)
    (fun j => i.hom ≫ L.map (p j) ≫ (hline (a j) (b j)).some.hom)
    (fun j => (hline (a j) (b j)).some.inv ≫ L.map (q j) ≫ i.inv) ?_
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← L.map_comp_assoc]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← L.map_sum, hsum, L.map_id]
  exact (congrArg (i.hom ≫ ·) (Category.id_comp _)).trans i.hom_inv_id

end FusionFieldTheory.Boundary
