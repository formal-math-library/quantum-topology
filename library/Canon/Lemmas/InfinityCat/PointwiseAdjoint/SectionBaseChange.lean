import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RestrictionChangeOfBase

/-!
# Pointwise final extensions and sections of trivial fibrations

Let `z : Z ⟶ K` be a left fibration and `i : K' ⟶ K` a section, over `S`, of a trivial fibration
`p : K ⟶ K'`, as the constant paths in a path replacement are.  The base change `j : Z' ⟶ Z` of
`i` along `z` has a retraction up to a homotopy over `S`, which is lifted from that of `i`, so
restriction of sections along `i` and along `j` are trivial fibrations, and so is the induced map
of the categories of extensions: every section over `Z'` comes from one over `Z`, and final
extensions correspond.

## Main results

* `InfinityCat.MarkedPair.trivialFibrations_restriction_baseChange_section`: the map `j`.
* `InfinityCat.LocalComma.trivialFibrations_restrictionBaseMap_section`.
* `InfinityCat.LocalComma.isStronglyFinal_restrictionBaseMap_section`.
-/

universe u

open CategoryTheory SSet Simplicial Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

namespace MarkedPair

variable {X S K K' Z Z' : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {v' : K' ⟶ S} [Quasicategory S]
  {p : K ⟶ K'} {i : K' ⟶ K} {z : Z ⟶ K} {z' : Z' ⟶ K'} {j : Z' ⟶ Z}

/-- A section of a trivial fibration has a homotopy to the identity over the target which is
constant on it. -/
theorem exists_homotopy_section (hp : trivialFibrations p) (hip : i ≫ p = 𝟙 K') :
    ∃ H : K ⊗ Δ[1] ⟶ K, ι₀ ≫ H = 𝟙 K ∧ ι₁ ≫ H = p ≫ i ∧
      H ≫ p = fst K Δ[1] ≫ p ∧ i ▷ Δ[1] ≫ H = fst K' Δ[1] ≫ i := by
  have : Mono i := mono_of_mono_fac hip
  obtain ⟨T, hT, hTc⟩ := endsUnion.exists_desc i ![𝟙 K, p ≫ i] (snd Δ[1] K' ≫ i) (fun ε => by
    match ε with
    | 0 =>
      rw [← Category.assoc, lift_snd, Category.id_comp]
      exact Category.comp_id i
    | 1 =>
      rw [← Category.assoc, lift_snd, Category.id_comp]
      change i = i ≫ p ≫ i
      rw [reassoc_of% hip])
  have : HasLiftingProperty (endsUnion i).ι p :=
    hp _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq T (endsUnion i).ι p (snd Δ[1] K ≫ p) := ⟨by
    refine endsUnion.hom_ext i (fun ε => ?_) ?_
    · rw [← Category.assoc, hT, ← Category.assoc (endsUnion.ofEnd i ε), endsUnion.ofEnd_ι]
      match ε with
      | 0 =>
        rw [← Category.assoc, lift_snd, Category.id_comp]
        exact Category.id_comp p
      | 1 =>
        rw [← Category.assoc, lift_snd, Category.id_comp]
        change (p ≫ i) ≫ p = p
        rw [Category.assoc, hip, Category.comp_id]
    · rw [← Category.assoc, hTc, ← Category.assoc (endsUnion.ofCylinder i),
        endsUnion.ofCylinder_ι, whiskerLeft_snd_assoc, Category.assoc]⟩
  have hend : ∀ ε : Fin 2, endIncl ε K ≫ sq.lift = ![𝟙 K, p ≫ i] ε := fun ε => by
    rw [← endsUnion.ofEnd_ι i ε, Category.assoc, sq.fac_left, hT]
  refine ⟨(β_ K Δ[1]).hom ≫ sq.lift, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc]
    exact (congrArg (· ≫ sq.lift) (lift_braiding_hom _ _)).trans (hend 0)
  · rw [← Category.assoc]
    exact (congrArg (· ≫ sq.lift) (lift_braiding_hom _ _)).trans (hend 1)
  · rw [Category.assoc, sq.fac_right, braiding_hom_snd_assoc]
  · rw [BraidedCategory.braiding_naturality_left_assoc, ← endsUnion.ofCylinder_ι, Category.assoc,
      sq.fac_left, hTc, braiding_hom_snd_assoc]

/-- **Restriction along the base change of a section of a trivial fibration along a left
fibration is a trivial fibration.** -/
theorem trivialFibrations_restriction_baseChange_section (hq : IsCoCartesianFibration q)
    (hp : trivialFibrations p) (hip : i ≫ p = 𝟙 K') (hv : p ≫ v' = v) (hz : leftFibrations z)
    (hj : IsPullback j z' z i) {w : Z ⟶ S} {w' : Z' ⟶ S} (hw : z ≫ v = w) (hw' : j ≫ w = w') :
    trivialFibrations (restriction q j hw') := by
  subst hw hw'
  have : Mono i := mono_of_mono_fac hip
  have : Mono j := MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet)
    hj.flip (MorphismProperty.monomorphisms.infer_property i)
  obtain ⟨H, h₀, h₁, hH, hHi⟩ := exists_homotopy_section hp hip
  obtain ⟨L, hL, hLj, hL₀⟩ := hz.exists_homotopy_lift j (z ▷ Δ[1] ≫ H) (fst Z' Δ[1] ≫ j) (𝟙 Z)
    (by rw [Category.assoc, hj.w, ← MonoidalCategory.comp_whiskerRight_assoc, hj.w,
      MonoidalCategory.comp_whiskerRight_assoc, hHi, whiskerRight_fst_assoc])
    (by rw [Category.id_comp, ι₀_comp_assoc, h₀, Category.comp_id])
    (by rw [Category.comp_id, ι₀_fst_assoc])
  have hr₀ : (ι₁ ≫ L) ≫ z = (z ≫ p) ≫ i := by
    rw [Category.assoc, hL, ι₁_comp_assoc, h₁, Category.assoc]
  let r : Z ⟶ Z' := hj.lift (ι₁ ≫ L) (z ≫ p) hr₀
  have hjr : j ≫ r = 𝟙 Z' := by
    refine hj.hom_ext ?_ ?_
    · rw [Category.assoc, hj.lift_fst, Category.id_comp, ← ι₁_comp_assoc, hLj, ι₁_fst_assoc]
    · rw [Category.assoc, hj.lift_snd, Category.id_comp, ← Category.assoc, hj.w, Category.assoc,
        hip, Category.comp_id]
  have hrv : r ≫ j ≫ z ≫ v = z ≫ v := by
    rw [← Category.assoc j, hj.w, Category.assoc, ← Category.assoc r, hj.lift_snd, ← hv,
      Category.assoc, reassoc_of% hip]
  have hd : Descends q (j ≫ z ≫ v) r := descends_of_section hq.1 r j hjr (r ≫ j) L
    (fst Z (Δ[1] : SSet.{u}) ≫ r ≫ j)
    (by rw [hrv, ← hv, reassoc_of% hL, reassoc_of% hH, whiskerRight_fst_assoc])
    (by rw [Category.assoc, Category.assoc, reassoc_of% hjr, hrv])
    hL₀ (hj.lift_fst _ _ _).symm (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
  refine trivialFibrations_restriction j rfl ((descends_iff_extends hq).1 ?_)
  have h := Descends.of_comp_left (r' := j) hd (hjr.symm ▸ descends_id hq.1 _)
  rwa [hrv] at h

end MarkedPair

open MarkedPair

namespace LocalComma

variable {X S K K' Z Z' : SSet.{u}} {q : X ⟶ S} [Quasicategory S] {v : K ⟶ S} {p : K ⟶ K'}
  {i : K' ⟶ K} {z : Z ⟶ K} {z' : Z' ⟶ K'} {j : Z' ⟶ Z} {d : (sectionsOver q (z ≫ v)) _⦋0⦌}
  {d' : (sectionsOver q (z' ≫ i ≫ v)) _⦋0⦌} (hq : IsCoCartesianFibration q)
  (hp : trivialFibrations p) (hip : i ≫ p = 𝟙 K') (hv : p ≫ i ≫ v = v) (hz : leftFibrations z)
  (hj : IsPullback j z' z i)
  (hd : (restriction q j (by rw [← Category.assoc, hj.w, Category.assoc] :
    j ≫ z ≫ v = z' ≫ i ≫ v)).app _ d = d')

include hq hp hip hv hz hj in
/-- Every section over the base change comes from one over `Z`. -/
theorem exists_restriction_section_eq (d' : (sectionsOver q (z' ≫ i ≫ v)) _⦋0⦌) :
    ∃ d : (sectionsOver q (z ≫ v)) _⦋0⦌,
      (restriction q j (by rw [← Category.assoc, hj.w, Category.assoc] :
        j ≫ z ≫ v = z' ≫ i ≫ v)).app _ d = d' := by
  have h := trivialFibrations_restriction_baseChange_section (v := v) hq hp hip hv hz hj rfl
    (by rw [← Category.assoc, hj.w, Category.assoc] : j ≫ z ≫ v = z' ≫ i ≫ v)
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun x => x.2.elim⟩
  obtain ⟨e⟩ := nonempty_hom_of_isEmpty (X := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}))
    (sectionsOver q (z ≫ v))
  have sq : CommSq e (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (restriction q j (by rw [← Category.assoc, hj.w, Category.assoc] :
        j ≫ z ≫ v = z' ≫ i ≫ v)) (SSet.yonedaEquiv.symm d') := ⟨hom_ext_of_isEmpty_vertex _ _⟩
  exact ⟨SSet.yonedaEquiv sq.lift, by rw [← SSet.yonedaEquiv_comp, sq.fac_right,
    Equiv.apply_symm_apply]⟩

include hq hp hip hv hz in
/-- **Restriction of extensions along a section of a trivial fibration is a trivial fibration.** -/
theorem trivialFibrations_restrictionBaseMap_section :
    trivialFibrations (restrictionBaseMap hj.w q v hd) :=
  trivialFibrations_restrictionSquare
    (trivialFibrations_restriction_section hq hp hip hv rfl)
    (trivialFibrations_restriction_baseChange_section hq hp hip hv hz hj rfl _)

include hq hp hip hv hz in
/-- Strongly final extensions restrict to strongly final ones along a section of a trivial
fibration. -/
theorem isStronglyFinal_restrictionBaseMap_section {u : (restrictionComma q v z d) _⦋0⦌}
    (hu : IsStronglyFinal u) :
    IsStronglyFinal ((restrictionBaseMap hj.w q v hd).app _ u) :=
  hu.app_of_trivialFibration (trivialFibrations_restrictionBaseMap_section hq hp hip hv hz hj hd)

end LocalComma

end InfinityCat
