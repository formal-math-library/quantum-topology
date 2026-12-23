import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.DiagramPointsUnion
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# Colimits of constant diagrams from corepresented fibrations

Let a left fibration over a quasicategory be corepresented by a vertex over `c`.  The diagrams of
shape `K` in it are then the cocones on the constant diagram at `c`, so a strongly initial one
gives a colimit cocone on that diagram.

## Main results

* `FoundationalLemmas.SigmaInfinity.exists_isColimitCocone_const_of_isStronglyInitial`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

variable {C K T T' T'' : SSet.{u}} {q : T ⟶ C} {q' : T' ⟶ C} {q'' : T'' ⟶ C}

/-- The diagrams of shape `K` in a simplicial set over `C`, over `C`. -/
abbrev powers (K : SSet.{u}) {T C : SSet.{u}} (q : T ⟶ C) : Over C :=
  diagramPoints (snd K C) (Over.mk q)

/-- The universal diagrams lie over the projection. -/
theorem diagramPointsEval_id_comp (K : SSet.{u}) (q : T ⟶ C) :
    diagramPointsEval (𝟙 (powers K q).left) ≫ q = snd _ _ ≫ (powers K q).hom := by
  refine (diagramPointsEval_comp _).trans ?_
  rw [Category.id_comp, whiskerLeft_snd]

/-- Composition of diagrams with a map over `C`. -/
def powersMap (K : SSet.{u}) (g : T ⟶ T') (w : g ≫ q' = q) :
    (powers K q).left ⟶ (powers K q').left :=
  diagramPointsLift (diagramPointsEval (𝟙 _) ≫ g) (powers K q).hom (by
    rw [Category.assoc]
    exact ((congrArg (diagramPointsEval _ ≫ ·) w).trans
      (diagramPointsEval_id_comp K q)).trans (whiskerLeft_snd _ _).symm)

@[reassoc]
theorem powersMap_hom (g : T ⟶ T') (w : g ≫ q' = q) :
    powersMap K g w ≫ (powers K q').hom = (powers K q).hom :=
  diagramPointsLift_hom _ _ _

/-- A homotopy over `C` gives one of the diagrams. -/
theorem exists_powers_homotopy {f : T ⟶ T} (w : f ≫ q = q) (H : T ⊗ Δ[1] ⟶ T)
    (hH : H ≫ q = fst T Δ[1] ≫ q) (h₀ : ι₀ ≫ H = 𝟙 T) (h₁ : ι₁ ≫ H = f) :
    ∃ H' : (powers K q).left ⊗ Δ[1] ⟶ (powers K q).left,
      H' ≫ (powers K q).hom = fst _ _ ≫ (powers K q).hom ∧ ι₀ ≫ H' = 𝟙 _ ∧
        ι₁ ≫ H' = powersMap K f w := by
  let E : K ⊗ (powers K q).left ⟶ T := diagramPointsEval (𝟙 (powers K q).left)
  have hE : (α_ K (powers K q).left Δ[1]).inv ≫ (E ▷ Δ[1]) ≫ H ≫ q =
      (K ◁ (fst _ Δ[1] ≫ (powers K q).hom)) ≫ snd K C := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨k, y⟩ => ?_
    refine (congrArg (fun φ : T ⊗ Δ[1] ⟶ C => φ.app d (E.app d (k, y.1), y.2)) hH).trans ?_
    exact congrArg (fun φ : _ ⟶ C => φ.app d (k, y.1)) (diagramPointsEval_id_comp K q)
  refine ⟨diagramPointsLift ((α_ K _ Δ[1]).inv ≫ (E ▷ Δ[1]) ≫ H) _
    (by rw [Category.assoc, Category.assoc]; exact hE), diagramPointsLift_hom _ _ _,
    diagramPoints_hom_ext ?_ ?_, diagramPoints_hom_ext ?_ ?_⟩
  · rw [← diagramPointsEval_naturality, diagramPointsEval_lift]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨k, y⟩ =>
      congrArg (fun φ : T ⟶ T => φ.app d (E.app d (k, y))) h₀
  · rw [Category.assoc, diagramPointsLift_hom, ι₀_fst_assoc, Category.id_comp]
  · rw [← diagramPointsEval_naturality, diagramPointsEval_lift, powersMap,
      diagramPointsEval_lift]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨k, y⟩ =>
      congrArg (fun φ : T ⟶ T => φ.app d (E.app d (k, y))) h₁
  · rw [Category.assoc, diagramPointsLift_hom, ι₁_fst_assoc, powersMap_hom]

/-- Composition of diagrams is compatible with composition. -/
theorem powersMap_comp (g : T ⟶ T') (w : g ≫ q' = q) (f : T' ⟶ T'') (w' : f ≫ q'' = q')
    (w'' : (g ≫ f) ≫ q'' = q) :
    powersMap K g w ≫ powersMap K f w' = powersMap K (g ≫ f) w'' := by
  refine diagramPoints_hom_ext ?_ (by rw [Category.assoc, powersMap_hom, powersMap_hom,
    powersMap_hom])
  rw [← diagramPointsEval_naturality, powersMap, powersMap, powersMap, diagramPointsEval_lift,
    diagramPointsEval_lift, ← Category.assoc (K ◁ _), diagramPointsEval_naturality,
    Category.comp_id, diagramPointsEval_lift, Category.assoc]

/-- Composition with maps over `C` that are inverse up to homotopy over `C` gives equivalences
of diagrams. -/
theorem isEquivalence_powersMap [Quasicategory C] (hq : SSet.leftFibrations q)
    (hq' : SSet.leftFibrations q') {g : T ⟶ T'} (w : g ≫ q' = q) {f : T' ⟶ T}
    (w' : f ≫ q = q') {H : T ⊗ Δ[1] ⟶ T} (hH : H ≫ q = fst T Δ[1] ≫ q)
    (h₀ : ι₀ ≫ H = 𝟙 T) (h₁ : ι₁ ≫ H = g ≫ f) {H' : T' ⊗ Δ[1] ⟶ T'}
    (hH' : H' ≫ q' = fst T' Δ[1] ≫ q')
    (h₀' : ι₀ ≫ H' = 𝟙 T') (h₁' : ι₁ ≫ H' = f ≫ g) :
    IsEquivalence (powersMap K g w) := by
  have hw : (g ≫ f) ≫ q = q := by rw [Category.assoc, w', w]
  have hw' : (f ≫ g) ≫ q' = q' := by rw [Category.assoc, w, w']
  have hP := leftFibrations_diagramPoints (ψ := snd K C) (W := Over.mk q) hq
  have hP' := leftFibrations_diagramPoints (ψ := snd K C) (W := Over.mk q') hq'
  have := hP.innerFibration
  have := hP'.innerFibration
  obtain ⟨J, hJ, j₀, j₁⟩ := exists_powers_homotopy (K := K) hw H hH h₀ h₁
  obtain ⟨J', hJ', j₀', j₁'⟩ := exists_powers_homotopy (K := K) hw' H' hH' h₀' h₁'
  rw [← powersMap_comp g w f w' hw] at j₁
  rw [← powersMap_comp f w' g w hw'] at j₁'
  have hQ := quasicategory_of_innerFibration (powers K q).hom
  have hQ' : Quasicategory (diagramPoints (snd K C) (Over.mk q')).left :=
    quasicategory_of_innerFibration (powers K q').hom
  exact ⟨hQ, hQ', powersMap K f w',
    leftFibrations.areNaturallyEquivalent_of_homotopy hP J hJ j₀ j₁,
    (leftFibrations.areNaturallyEquivalent_of_homotopy hP' J' hJ' j₀' j₁').symm⟩

section Slice

variable (K) (c : C _⦋0⦌)

/-- A diagram in the slice under `c` as a cocone on the constant diagram at `c`. -/
def powersToSlice :
    (powers K (altSlice.forget (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).left ⟶
      altSlice (SSet.const c : K ⟶ C) :=
  altSlice.lift ((diagramPointsEval (𝟙 _) ▷ Δ[1]) ≫ altSlice.cylinder c) (powers K _).hom
    (by rw [ι₀_comp_assoc, altSlice.ι₀_cylinder, comp_const, comp_const])
    (by rw [ι₁_comp_assoc, altSlice.ι₁_cylinder, diagramPointsEval_id_comp])

/-- **Diagrams in the slice under `c` are the cocones on the constant diagram at `c`.** -/
theorem isIso_powersToSlice : IsIso (powersToSlice K c) := by
  let S := altSlice (SSet.const c : K ⟶ C)
  obtain ⟨G, v, h₀, h₁, hid⟩ := altSlice.exists_lift_eq (𝟙 S)
  let U : K ⊗ S ⟶ altSlice (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) :=
    altSlice.lift ((snd _ _ ▷ Δ[1]) ≫ G) (snd K S ≫ v)
      (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const, comp_const])
      (by rw [ι₁_comp_assoc, h₁])
  have hU : U ≫ altSlice.forget _ = (K ◁ v) ≫ snd K C := by
    rw [altSlice.lift_forget', whiskerLeft_snd]
  have hUc : (U ▷ Δ[1]) ≫ altSlice.cylinder c = G := by
    rw [altSlice.lift_cylinder, ← comp_whiskerRight_assoc, lift_snd, id_whiskerRight,
      Category.id_comp]
  have e : powersToSlice K c ≫ altSlice.lift G v h₀ h₁ = powersToSlice K c := by
    rw [hid, Category.comp_id]
  rw [powersToSlice, altSlice.comp_lift] at e
  obtain ⟨eG, ev⟩ := altSlice.eq_of_lift_eq e
  refine ⟨diagramPointsLift U v hU, ?_, ?_⟩
  · refine diagramPoints_hom_ext ?_ ?_
    · rw [← diagramPointsEval_naturality, diagramPointsEval_lift]
      refine altSlice.hom_ext_cylinder ?_ ?_
      · rw [comp_whiskerRight, Category.assoc, hUc]
        exact eG
      · rw [Category.assoc, hU, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
          whiskerLeft_snd]
        exact (congrArg (snd K _ ≫ ·) ev).trans (diagramPointsEval_id_comp K _).symm
    · rw [Category.assoc, diagramPointsLift_hom, Category.id_comp]
      exact ev
  · rw [powersToSlice, altSlice.comp_lift, ← hid]
    congr 1
    · rw [← comp_whiskerRight_assoc, diagramPointsEval_naturality, Category.comp_id,
        diagramPointsEval_lift, hUc]
    · exact diagramPointsLift_hom _ _ _

end Slice

/-- **A strongly initial diagram in a fibration corepresented over `c` gives a colimit cocone on
the constant diagram at `c`.** -/
theorem exists_isColimitCocone_const_of_isStronglyInitial [Quasicategory C]
    (hq : SSet.leftFibrations q) {t : T _⦋0⦌} (ht : IsStronglyInitial t)
    {z : (powers K q).left _⦋0⦌} (hz : IsStronglyInitial z) :
    ∃ h : K ⊗ Δ[1] ⟶ C, ι₀ ≫ h = SSet.const (q.app _ t) ∧
      IsColimitCocone h ((powers K q).hom.app _ z) := by
  let c := q.app _ t
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const c
  let a : (altSlice p) _⦋0⦌ :=
    altSlice.coconeVertexOf (SSet.const c) c (comp_const _ _) (comp_const _ _)
  have ha : (altSlice.forget p).app _ a = c := SSet.yonedaEquiv_const c
  have hA := altSlice.leftFibrations_forget p
  have hai : IsStronglyInitial a := HomInitial.isStronglyInitial_identity c
  obtain ⟨g, hg, hgt⟩ := hA.exists_map_of_isStronglyInitial q ht a ha
  obtain ⟨f, hf, hfa⟩ := hq.exists_map_of_isStronglyInitial (altSlice.forget p) hai t ha.symm
  obtain ⟨H, h₀, h₁, hH⟩ := hq.exists_homotopy_of_isStronglyInitial ht (𝟙 T) (g ≫ f)
    (by rw [Category.id_comp, Category.assoc, hf, hg])
    ((congrArg (f.app _) hgt).trans hfa).symm
  obtain ⟨H', h₀', h₁', hH'⟩ :=
    hA.exists_homotopy_of_isStronglyInitial hai (𝟙 _) (f ≫ g)
    (by rw [Category.id_comp, Category.assoc, hg, hf])
    ((congrArg (g.app _) hfa).trans hgt).symm
  rw [Category.id_comp] at hH hH'
  have hz' :=
    (isEquivalence_powersMap (K := K) hq hA hg hf hH h₀ h₁ hH' h₀' h₁').isStronglyInitial_app hz
  have := isIso_powersToSlice K c
  have hσ := (isStronglyInitial_app_iff_of_isIso (powersToSlice K c) _).2 hz'
  let σ := (powersToSlice K c).app _ ((powersMap K g hg).app _ z)
  have hv : (altSlice.forget _).app _ σ = (powers K q).hom.app _ z :=
    (congrArg (fun φ => φ.app _ ((powersMap K g hg).app _ z))
      (altSlice.lift_forget' _ _ _ _ : powersToSlice K c ≫ _ = _)).trans
      (congrArg (fun φ : _ ⟶ C => φ.app _ z) (powersMap_hom g hg))
  obtain ⟨x, hx⟩ : ∃ x, x = (powers K q).hom.app _ z := ⟨_, rfl⟩
  rw [← hx] at hv ⊢
  obtain ⟨⟨⟨G, v⟩, hG₀, hG₁⟩, hGv⟩ :
      ∃ τ : (altSlice (SSet.const c : K ⟶ C)) _⦋0⦌, τ = σ := ⟨σ, rfl⟩
  dsimp only at hG₀ hG₁
  have hv' : v = SSet.const x :=
    ((Equiv.symm_apply_apply _ v).symm.trans (congrArg SSet.yonedaEquiv.symm
      ((congrArg (fun τ => (altSlice.forget _).app _ τ) hGv).trans hv))).trans
        (SSet.yonedaEquiv_symm_zero x)
  let s : K ⟶ K ⊗ Δ[0] := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  have hs : fst K Δ[0] ≫ s = 𝟙 _ := by
    ext : 1
    · simp [s]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hp : ι₀ ≫ (s ▷ Δ[1]) ≫ G = SSet.const c := by
    rw [ι₀_comp_assoc, hG₀, lift_fst_assoc, Category.id_comp]
  have hq₁ : ι₁ ≫ (s ▷ Δ[1]) ≫ G = SSet.const x := by
    rw [ι₁_comp_assoc, hG₁, hv', comp_const, comp_const]
  refine ⟨(s ▷ Δ[1]) ≫ G, hp,
    (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ x hp hq₁).2 ?_⟩
  refine (congrArg IsStronglyInitial (Eq.trans (altSlice.obj_ext ?_ ?_) hGv)).mpr hσ
  · change (fst K Δ[0] ▷ Δ[1]) ≫ (s ▷ Δ[1]) ≫ G = G
    rw [← comp_whiskerRight_assoc, hs, id_whiskerRight, Category.id_comp]
  · exact hv'.symm

end FoundationalLemmas.SigmaInfinity
