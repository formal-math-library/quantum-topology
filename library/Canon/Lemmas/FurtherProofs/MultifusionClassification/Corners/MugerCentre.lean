/-
The endomorphisms of the units of the corners of a multifusion 2-category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentralEndTransparent
import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Dominant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Scalars
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Semisimple
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Split
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Even
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful

/-!
# The units of the corners

The endomorphisms of the units of the corners of a multifusion 2-category with centre `sVect`, cut
out by the projections to the simple summands of its unit, are braided fusion categories with
Müger centre `sVect`.

## Main results

* `FurtherProofs.MultifusionClassification.full_of_superVec`: braided functors from super vector
  spaces are full.
* `FurtherProofs.MultifusionClassification.Framed.IsSplit.isFusion`: the endomorphisms of a unit
  form a fusion category.
* `FurtherProofs.MultifusionClassification.Framed.IsSplit.mugerCenter_eq`: its Müger centre.
-/

universe w w' u v

open CategoryTheory Bicategory HigherFusion TensorCat Limits

namespace FurtherProofs.MultifusionClassification

/-- The endomorphisms of an object form a multifusion category if they are finite semisimple and
have adjoints. -/
theorem isMultifusion_endMonoidal {k : Type w} [Field k] {B : Type u} [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] {a : B}
    (h : Linear.IsFiniteSemisimple k (a ⟶ a)) (h' : ∀ f : a ⟶ a, HasAdjoints f) :
    IsMultifusion k (EndMonoidal a) := by
  have := h.1
  obtain ⟨s, hs⟩ := h.2.2
  refine SemisimpleAbelian.isMultifusion_of_schur k (fun X : a ⟶ a => Simple X)
    (fun hS hT t ht => ?_) (fun S T _ _ => h.2.1 S T) (fun X => ?_)
    (fun j => (s.equivFin.symm j).1) (fun A hA => Or.inr ?_)
    (nonempty_rigidCategory_end h') (monoidalPreadditive_end k a) (monoidalLinear_end k a)
  · have := hS; have := hT; exact h.isIso_of_ne_zero ht
  · obtain ⟨n, S, c, hS, hc, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
    exact ⟨n, S, c, hS, hc, ⟨e.symm⟩⟩
  · obtain ⟨S, hS, ⟨e⟩⟩ := hs A hA
    exact ⟨s.equivFin ⟨S, hS⟩, ⟨e ≪≫ eqToIso (by rw [Equiv.symm_apply_apply])⟩⟩

section

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

/-- A braided functor from super vector spaces is full if the endomorphisms of the unit of its
target are the scalars. -/
theorem full_of_superVec {k : Type w} [Field k] (h2 : (2 : k) ≠ 0) {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [IsLocallyFinite k D]
    [IsSemisimple D] (K : (SuperVec k).1 ⥤ D) [K.Braided] [K.Additive] [K.Linear k]
    (hD : Function.Surjective (algebraMap k (End (𝟙_ D)))) : K.Full := by
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  let _ : RigidCategory (SuperVec k).1 := IsMultitensor.rigidCategory k _
  have hK (f : K.obj (𝟙_ _) ⟶ K.obj (𝟙_ _)) : ∃ c : k, f = c • 𝟙 _ := by
    obtain ⟨c, hc⟩ := hD (ε K ≫ f ≫ η K)
    refine ⟨c, ?_⟩
    have hc : c • 𝟙 (𝟙_ D) = ε K ≫ f ≫ η K := by
      rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl
    have h : f = η K ≫ (ε K ≫ f ≫ η K) ≫ ε K := by
      rw [Category.assoc, Category.assoc, η_ε, Category.comp_id, η_ε_assoc]
    rw [h, ← hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, η_ε]
  refine full_of_full_unit K (fun X => ⟨(Xᘁ : (SuperVec k).1), ⟨inferInstance⟩⟩) fun Z g => ?_
  obtain ⟨m, s, i, p, hsum⟩ := exists_simpleClass_decomposition k Z
  have h1 (j : Fin m) : ∃ h : 𝟙_ _ ⟶ (s j).out, K.map h = g ≫ K.map (p j) := by
    have : Simple (s j).out := inferInstance
    obtain ⟨⟨φ⟩⟩ | hβ := braiding_of_simple k (s j).out
    · obtain ⟨c, hc⟩ := hK (g ≫ K.map (p j) ≫ K.map φ.hom)
      refine ⟨c • φ.inv, ?_⟩
      rw [K.map_smul, ← Category.id_comp (K.map φ.inv), ← Linear.smul_comp, ← hc, Category.assoc,
        Category.assoc, ← K.map_comp, φ.hom_inv_id, K.map_id, Category.comp_id]
    · have h3 : (β_ (K.obj (s j).out) (K.obj (s j).out)).hom = -𝟙 _ := by
        rw [← cancel_mono (μ K _ _), ← Functor.LaxBraided.braided, hβ, K.map_neg, K.map_id]
        simp
      obtain ⟨t, ht⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k (ε K ≫ g ≫ K.map (p j))
      rw [eq_zero_of_braiding k h2 h3 t, zero_comp, comp_zero] at ht
      exact ⟨0, by rw [K.map_zero, ← η_ε_assoc K (g ≫ K.map (p j)), ← ht, comp_zero]⟩
  choose h hh using h1
  refine ⟨∑ j, h j ≫ i j, ?_⟩
  rw [K.map_sum, ← Category.comp_id g, ← K.map_id, ← hsum, K.map_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [K.map_comp, hh, K.map_comp, Category.assoc]

end

variable {k : Type u} [Field k] {n : ℕ} {X : Framed.{u, u} k (Fin (n + 1)) (SuperVec k).1}
  (hX : X.IsSplit)

include hX

/-- The endomorphisms of the unit of a corner form a fusion category. -/
theorem Framed.IsSplit.isFusion (i : Fin (n + 1)) :
    IsFusion k ((Framed.corners.obj X).toGrayCat.EndUnit i) := by
  have h := hX.isMultifusion.isFiniteSemisimpleTwoCategory
  have h₁ : IsMultifusion k ((Framed.corners.obj X).toGrayCat.EndUnit i) :=
    isMultifusion_endMonoidal (isFiniteSemisimple_corner _ _ hX.idempotent h.isFiniteSemisimple i i
      _ _) (hasAdjoints_corner _ _ h.hasAdjoints)
  let a := 𝟙 (X.toCentralCat.toGrayCat.unit 0)
  let I := (X.part.ideal i i).mem a a
  have hI (c : k) (f : a ⟶ a) : c • 𝟙 a - f ∈ I ↔ X.frame i ≫ f = c • X.frame i := by
    refine (mem_killed _ _).trans ?_
    rw [scaled_id_unit, Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, sub_eq_zero,
      eq_comm]
  refine { toIsMultifusion := h₁, unit_end := ⟨fun c d hcd => ?_, fun f => ?_⟩ }
  · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hcd
    have h₂ := (hI c (d • 𝟙 a)).1 ((Submodule.Quotient.eq I).1 hcd)
    rw [Linear.comp_smul, Category.comp_id] at h₂
    exact (smul_left_injective k (hX.ne_zero i) h₂).symm
  · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective I f
    obtain ⟨c, hc⟩ := hX.minimal i f
    refine ⟨c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Submodule.Quotient.eq I).2 ((hI c f).2 hc)

omit hX in
/-- The braiding of the endomorphisms of the unit of a corner. -/
theorem Framed.braiding_class (i : Fin (n + 1)) (b c : X.toCentralCat.toGrayCat.EndUnit 0) :
    (@BraidedCategory.braiding ((Framed.corners.obj X).toGrayCat.EndUnit i) _ _ _ b c).hom =
      (X.part.ideal i i).cls (P := X.part.obj) (x := X.part.toGrayCat.unit i)
        (y := X.part.toGrayCat.unit i) (β_ b c).hom := by
  let D' := X.part.toGrayCat
  refine Cells.cell_injective (f := (X.part.ideal i i).of (x := D'.unit i) (y := D'.unit i) (b ≫ c))
    (g := (X.part.ideal i i).of (x := D'.unit i) (y := D'.unit i) (c ≫ b)) ?_
  refine (Cells.cell_braiding D' (i := i) b c).trans ?_
  refine (Cells.classes_crossInv X.part (a := D'.unit i) (a' := D'.unit i) (b := D'.unit i)
    (b' := D'.unit i) c b).symm.trans ?_
  refine Eq.trans ?_ (Cells.classes_cell (X.part.ideal i i) X.part.obj (x := D'.unit i)
    (y := D'.unit i) (β_ b c).hom)
  exact congrArg _ (Cells.cell_braiding X.toCentralCat.toGrayCat b c).symm

omit hX in
/-- An endomorphism of the unit on which the projection to a summand is the identity is transparent
if it is so in the corner. -/
theorem Framed.mugerCenter_of_corner {i : Fin (n + 1)} {b : X.toCentralCat.toGrayCat.EndUnit 0}
    (hb : scaled X.toCentralCat.toGrayCat (X.frame i) b = 𝟙 b)
    (hb' : mugerCenter ((Framed.corners.obj X).toGrayCat.EndUnit i) b) :
    mugerCenter (X.toCentralCat.toGrayCat.EndUnit 0) b := by
  intro c _
  have h : _ ≫ _ = _ := hb' c trivial
  rw [Framed.braiding_class, Framed.braiding_class] at h
  replace h := (mem_killed _ _).1
    ((Submodule.Quotient.eq ((X.part.ideal i i).mem (b ≫ c) (b ≫ c))).1 h)
  rw [scaled_whiskerRight, hb, id_whiskerRight, Category.id_comp] at h
  exact sub_eq_zero.1 h

/-- Every endomorphism of the unit of a corner is isomorphic to one on which the projection to the
summand is the identity. -/
theorem Framed.IsSplit.exists_iso_of_corner (i : Fin (n + 1))
    (b : X.toCentralCat.toGrayCat.EndUnit 0) : ∃ b' : X.toCentralCat.toGrayCat.EndUnit 0,
      scaled X.toCentralCat.toGrayCat (X.frame i) b' = 𝟙 b' ∧
        Nonempty (@Iso ((Framed.corners.obj X).toGrayCat.EndUnit i) _ b' b) := by
  have := (hX.isMultifusion.isFiniteSemisimpleTwoCategory.isFiniteSemisimple
    (X.toCentralCat.toGrayCat.unit 0) (X.toCentralCat.toGrayCat.unit 0)).1
  have hε : scaled X.toCentralCat.toGrayCat (X.frame i) b ≫
      scaled X.toCentralCat.toGrayCat (X.frame i) b =
        scaled X.toCentralCat.toGrayCat (X.frame i) b := by
    refine Cells.cell_injective ?_
    rw [Cells.cell_comp, cell_scaled, ← map_mul, ← map_mul, ← Cells.cell_comp, hX.idempotent]
  obtain ⟨b', s, r, hs, hr⟩ := IsIdempotentComplete.idempotents_split b _ hε
  refine ⟨b', ?_, ⟨⟨(X.part.ideal i i).proj s, (X.part.ideal i i).proj r, ?_, ?_⟩⟩⟩
  · rw [← Category.comp_id (scaled X.toCentralCat.toGrayCat (X.frame i) b'), ← hs, ← Category.assoc,
      scaled_comp, ← hr]
    simp [hs]
  · exact congrArg (X.part.ideal i i).proj hs
  · have h : scaled X.toCentralCat.toGrayCat (X.frame i) b ≫ (r ≫ s - 𝟙 b) = 0 := by
      rw [hr, Preadditive.comp_sub, hε, Category.comp_id, sub_self]
    exact (Submodule.Quotient.eq ((X.part.ideal i i).mem b b)).2 ((mem_killed _ _).2 h)

variable [IsAlgClosed k] [CharZero k]

/-- **The Müger centre of the endomorphisms of the unit of a corner is `sVect`.** -/
theorem Framed.IsSplit.mugerCenter_eq (i : Fin (n + 1)) :
    ((Framed.corners.obj X).central.fn i).Full ∧ ((Framed.corners.obj X).central.fn i).Faithful ∧
      ((Framed.corners.obj X).central.fn i).essImage =
        mugerCenter ((Framed.corners.obj X).toGrayCat.EndUnit i) := by
  have h := hX.isFusion i
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have := ((Framed.corners.obj X).central.linear i).1
  have := ((Framed.corners.obj X).central.linear i).2
  have := IsMultitensor.monoidalPreadditiveB (k := k)
    (C := (Framed.corners.obj X).toGrayCat.EndUnit i)
  have h₁ := full_of_superVec (two_ne_zero (α := k)) ((Framed.corners.obj X).central.fn i)
    h.unit_end.2
  have h₂ := faithful_of_monoidal k ((Framed.corners.obj X).central.fn i) fun h0 =>
    one_ne_zero (h.unit_end.1 ((map_one _).trans (Eq.trans h0 (map_zero _).symm)))
  refine ⟨h₁, h₂, le_antisymm ?_ fun b hb => ?_⟩
  · rintro b ⟨V, ⟨e⟩⟩
    exact (mugerCenter _).prop_of_iso e
      (LinearGrayCat.CentralEnd.mugerCenter_app ((Framed.corners.obj X).central.obj V) i)
  · have hC := hX.isMultifusion.isFiniteSemisimpleTwoCategory
    have hD (a c : Fin 1) :
        IsFiniteSemisimpleTwoCategory (X.toCentralCat.toGrayCat.hom a c).Obj k := by
      rwa [Subsingleton.elim a 0, Subsingleton.elim c 0]
    obtain ⟨b', hb', ⟨φ⟩⟩ := hX.exists_iso_of_corner i b
    have hb'' := Framed.mugerCenter_of_corner hb' ((mugerCenter _).prop_of_iso φ.symm hb)
    obtain ⟨z, s, r, hsr⟩ := exists_retract_of_mugerCenter hD hX.isMultifusion.hasDuals hb''
    have := hX.isEquivalence_lift
    let V := X.toCentralCat.central.lift.objPreimage z
    let ψ : (X.toCentralCat.central.fn 0).obj V ≅ z.app 0 :=
      (LinearGrayCat.CentralEnd.eval 0).mapIso (X.toCentralCat.central.lift.objObjPreimageIso z)
    have : IsIdempotentComplete (SuperVec k).1 :=
      SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
    let t : @Retract ((Framed.corners.obj X).toGrayCat.EndUnit i) _ b'
        (((Framed.corners.obj X).central.fn i).obj V) :=
      ⟨(X.part.ideal i i).proj (s ≫ ψ.inv), (X.part.ideal i i).proj (ψ.hom ≫ r),
        congrArg (X.part.ideal i i).proj (by
          rw [Category.assoc, ψ.inv_hom_id_assoc, hsr] : (s ≫ ψ.inv) ≫ ψ.hom ≫ r = 𝟙 b')⟩
    exact Functor.essImage.ofIso φ (Functor.essImage_of_retract _ t)

end FurtherProofs.MultifusionClassification
