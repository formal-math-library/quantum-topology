import Canon.Lemmas.TensorCat.CentralSeries
import Canon.Lemmas.TensorCat.LaxImage
import Canon.TensorCat.Quotient

/-!
# Central series of quotients of fusion categories

Let `F : C ⥤ D` be a surjective tensor functor between fusion categories.  A central series of `C`
gives a central series of `D`, formed by the direct summands of the values of `F`
(Etingof–Gelaki–Nikshych–Ostrik, Exercise 4.14.18).

## Main results

* `FurtherNotions.exists_isCentralSeries_of_isSurjective`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v v' u u'

namespace FurtherNotions

/-- If `X` is a retract of `Z`, then a right dual of `X` is a retract of a right dual of `Z`. -/
theorem nonempty_retract_rightDual {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y Z W : C} [p : ExactPairing X Y] [q : ExactPairing Z W] (r : Retract X Z) :
    Nonempty (Retract Y W) := by
  let _ : HasRightDual X := ⟨Y⟩
  let _ : HasRightDual Z := ⟨W⟩
  refine ⟨⟨r.rᘁ, r.iᘁ, ?_⟩⟩
  rw [← comp_rightAdjointMate, r.retract, rightAdjointMate_id]
  rfl

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] {D : Type u'} [Category.{v'} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [IsFusion k D]

omit [MonoidalCategory C] [IsFusion k C] [MonoidalCategory D] [IsFusion k D] in
include k in
/-- A simple retract of the value of an additive functor at an object `Z` of a semisimple category
is a retract of the value at a simple retract of `Z`. -/
theorem exists_simple_retract [IsLocallyFinite k C] [IsSemisimple C] [IsLocallyFinite k D]
    (F : C ⥤ D) [F.Additive] {X : D} [Simple X] {Z : C}
    (r : Retract X (F.obj Z)) :
    ∃ S : C, Simple S ∧ Nonempty (Retract S Z) ∧ Nonempty (Retract X (F.obj S)) := by
  have : HasKernels D := IsLocallyFinite.hasKernels k D
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k Z
  obtain ⟨i, hi⟩ := exists_retract_of_sum_eq_id r (V := fun i => F.obj (S i))
    (fun i => F.map (e.hom ≫ b.π i)) (fun i => F.map (b.ι i ≫ e.inv)) (by
      calc ∑ i, F.map (e.hom ≫ b.π i) ≫ F.map (b.ι i ≫ e.inv)
          = F.map (e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv) := by
            simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
              F.map_sum, F.map_comp]
        _ = 𝟙 _ := by rw [IsBilimit.total hb]; simp)
  exact ⟨S i, hS i, ⟨⟨b.ι i ≫ e.inv, e.hom ≫ b.π i, by simp⟩⟩, hi⟩

/-- A quotient of a fusion category with a central series has a central series: it is formed by
the direct summands of the values of the surjective tensor functor. -/
theorem exists_isCentralSeries_of_isSurjective (F : C ⥤ D) [F.Monoidal] [F.Additive]
    (hF : IsSurjective k F) {Q : ℕ → ObjectProperty C} {n : ℕ} (hQ : IsCentralSeries Q n) :
    IsCentralSeries (fun m => retractImage F (Q m)) n := by
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  have : HasKernels D := IsLocallyFinite.hasKernels k D
  have hthick := hQ.isThickMonoidal
  refine ⟨fun Y => ?_, fun m => ?_, fun m X Y _ hX hXm => ?_, fun X hX hXn => ?_⟩
  · obtain ⟨l, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k Y
    refine retractImage_of_retract F (Q 0) (Retract.ofIso e)
      (retractImage_bicone F (Q 0) (fun c _ _ => hQ.zero c.pt) b hb fun i => ?_)
    obtain ⟨Z, B, j, q, hj, hq⟩ := hF (S i) (hS i)
    have := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k q
    have := hS i
    have hne : section_ q ≫ j ≠ 0 := fun h => id_nonzero (S i) (by
      rw [← IsSplitEpi.id q, zero_of_comp_mono j h, zero_comp])
    obtain ⟨t, ht⟩ := IsSemisimpleObject.exists_retraction (exists_bicone_simple k (F.obj Z)) hne
    exact ⟨Z, hQ.zero Z, ⟨⟨_, t, ht⟩⟩⟩
  · exact
      { prop_unit := ⟨𝟙_ C, (Q m).prop_unit, ⟨Retract.ofIso (Functor.Monoidal.εIso F)⟩⟩
        prop_tensor := fun _ _ hY hZ => retractImage_tensor F
          (fun Y Z => ⟨Retract.ofIso (Functor.Monoidal.μIso F Y Z)⟩)
          (fun _ _ h h' => (Q m).prop_tensor h h') hY hZ
        of_retract := fun r h => retractImage_of_retract F (Q m) r h
        prop_biprod := fun b hb hY hZ => retractImage_binaryBicone F (Q m)
          (fun c hc h h' => IsThickMonoidal.prop_biprod c hc h h') b hb hY hZ }
  · obtain ⟨Z, hZ, ⟨r⟩⟩ := hXm
    obtain ⟨S, hS, ⟨s⟩, ⟨t⟩⟩ := exists_simple_retract k F r
    obtain ⟨rig⟩ := IsMultitensor.rigid (k := k) (C := C)
    have : ExactPairing (F.obj S) (F.obj Sᘁ) := Functor.Monoidal.mapExactPairing F S Sᘁ
    obtain ⟨t'⟩ := nonempty_retract_rightDual (Y := Y) (W := F.obj Sᘁ) t
    exact ⟨S ⊗ Sᘁ, hQ.tensor m S Sᘁ hS ((Q m).prop_of_retract s hZ),
      ⟨(retractTensor t t').trans (Retract.ofIso (Functor.Monoidal.μIso F S Sᘁ))⟩⟩
  · obtain ⟨Z, hZ, ⟨r⟩⟩ := hXn
    obtain ⟨S, hS, ⟨s⟩, ⟨t⟩⟩ := exists_simple_retract k F r
    obtain ⟨e⟩ := hQ.last S hS ((Q n).prop_of_retract s hZ)
    have := IsFusion.simple_unit k D
    let r₁ : Retract X (𝟙_ D) :=
      t.trans (Retract.ofIso (F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm))
    have := isIso_of_hom_simple (f := r₁.i) fun h => id_nonzero X (by
      rw [← r₁.retract, h, zero_comp])
    exact ⟨asIso r₁.i⟩

end FurtherNotions
