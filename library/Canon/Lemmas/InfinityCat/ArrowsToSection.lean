import Canon.Lemmas.InfinityCat.MarkedFamilies
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionArrows

/-!
# Arrows to the values of a section

Let `p : X ⟶ S` be a coCartesian fibration and `x : D ⟶ X` a map that sends all edges to
coCartesian ones.  The arrows in the fibres of `p` to the values of `x`, from objects with
coCartesian transition maps, form a left fibration over `D`.  Its sections are the arrows to `x`
between coCartesian sections over `D`.

## Main definitions and results

* `InfinityCat.arrowsToSection`: the arrows to the values of a section.
* `InfinityCat.arrowsToSection.homotopy`, `InfinityCat.arrowsToSection.exists_lift`: maps to them
  are homotopies.
* `InfinityCat.arrowsToSection.leftFibrations_proj`: the left fibration.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

variable {X S D L L' : SSet.{u}} {p : X ⟶ S}

section Single

variable {χ : D ⟶ S}

variable (p χ) in
/-- The objects of families with one member. -/
def singleValue : (markedFamilies p χ Δ[0] : SSet.{u}) ⟶ X :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ markedFamiliesMap (𝟙 _)

/-- The member of a map to the families with one member. -/
theorem comp_singleValue (h : L ⟶ (markedFamilies p χ Δ[0] : SSet.{u})) :
    h ≫ singleValue p χ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 L) ≫ markedFamiliesMap h := by
  have e := markedFamiliesMap_whiskerLeft (T := Δ[0]) h (𝟙 (markedFamilies p χ Δ[0] : SSet.{u}))
  rw [Category.comp_id] at e
  rw [e, singleValue, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ markedFamiliesMap _) ?_
  ext d x
  rfl

/-- The members lie over `χ`. -/
theorem singleValue_comp : singleValue p χ ≫ p = markedFamiliesProj p χ Δ[0] ≫ χ := by
  rw [singleValue, Category.assoc, markedFamiliesMap_comp, lift_snd_assoc, Category.id_comp,
    Category.id_comp]

/-- Maps to the families with one member are known on the members. -/
theorem single_hom_ext {h h' : L ⟶ (markedFamilies p χ Δ[0] : SSet.{u})}
    (e : h ≫ singleValue p χ = h' ≫ singleValue p χ)
    (e' : h ≫ markedFamiliesProj p χ Δ[0] = h' ≫ markedFamiliesProj p χ Δ[0]) : h = h' := by
  refine markedFamilies_hom_ext ?_ e'
  rw [comp_singleValue, comp_singleValue] at e
  have hid : snd (Δ[0] : SSet.{u}) L ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 L) = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  simpa only [← Category.assoc, hid, Category.id_comp] using
    congrArg (snd (Δ[0] : SSet.{u}) L ≫ ·) e

/-- The transition maps of the members are coCartesian. -/
theorem isCoCartesianEdge_singleValue (e : (markedFamilies p χ Δ[0] : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge p ((singleValue p χ).app _ e) := by
  have h := isCoCartesianEdge_markedFamiliesMap (𝟙 (markedFamilies p χ Δ[0] : SSet.{u}))
    (stdSimplex.obj₀Equiv.symm 0) e
  exact (congrArg (fun z => IsCoCartesianEdge p
    ((markedFamiliesMap (𝟙 (markedFamilies p χ Δ[0] : SSet.{u}))).app _ (z, e)))
    (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)).mp h

/-- A map over `χ` with coCartesian transition maps gives families with one member. -/
theorem exists_comp_singleValue_eq (N : L ⟶ X) (c : L ⟶ D) (hN : N ≫ p = c ≫ χ)
    (h : ∀ e : L _⦋1⦌, IsCoCartesianEdge p (N.app _ e)) :
    ∃ l : L ⟶ (markedFamilies p χ Δ[0] : SSet.{u}), l ≫ singleValue p χ = N ∧
      l ≫ markedFamiliesProj p χ Δ[0] = c := by
  obtain ⟨l, hl, hlc⟩ := exists_hom_markedFamilies (T := Δ[0]) (snd _ L ≫ N) c
    (by rw [Category.assoc, hN]) fun t e => h e
  exact ⟨l, by rw [comp_singleValue, hl, lift_snd_assoc, Category.id_comp], hlc⟩

end Single

variable {x : D ⟶ X}

variable (p x) in
/-- The arrows in the fibres to the values of `x`, from objects with coCartesian transition maps. -/
abbrev arrowsToSection : SSet.{u} :=
  sectionArrows p (singleValue p (x ≫ p)) (markedFamiliesProj p (x ≫ p) Δ[0] ≫ x)

namespace arrowsToSection

variable (p x) in
/-- The vertex at which an arrow is taken. -/
abbrev proj : arrowsToSection p x ⟶ D :=
  sectionArrows.proj _ _ _ ≫ markedFamiliesProj p (x ≫ p) Δ[0]

/-- A family of arrows, as a homotopy. -/
def homotopy (m : L ⟶ arrowsToSection p x) : L ⊗ Δ[1] ⟶ X :=
  (β_ L Δ[1]).hom ≫ sectionArrows.arrow m

/-- The homotopy of a composite. -/
theorem homotopy_comp (g : L' ⟶ L) (m : L ⟶ arrowsToSection p x) :
    homotopy (g ≫ m) = g ▷ Δ[1] ≫ homotopy m := by
  rw [homotopy, sectionArrows.arrow_comp, ← BraidedCategory.braiding_naturality_left_assoc]
  rfl

private theorem ι₀_braiding : ι₀ ≫ (β_ L Δ[1]).hom = endIncl 0 L := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

private theorem ι₁_braiding : ι₁ ≫ (β_ L Δ[1]).hom = endIncl 1 L := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

/-- The homotopy ends at the values of `x`. -/
theorem ι₁_homotopy (m : L ⟶ arrowsToSection p x) : ι₁ ≫ homotopy m = (m ≫ proj p x) ≫ x :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ι₁_braiding).trans (sectionArrows.endIncl_one_arrow m))

private theorem ι₀_homotopy (m : L ⟶ arrowsToSection p x) :
    ι₀ ≫ homotopy m = (m ≫ sectionArrows.proj _ _ _) ≫ singleValue p (x ≫ p) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ι₀_braiding).trans (sectionArrows.endIncl_zero_arrow m))

/-- The arrows lie in the fibres. -/
theorem homotopy_comp_proj (m : L ⟶ arrowsToSection p x) :
    homotopy m ≫ p = fst _ _ ≫ (m ≫ proj p x) ≫ x ≫ p := by
  rw [homotopy, Category.assoc, sectionArrows.arrow_comp_proj, singleValue_comp]
  simp

/-- The sources of the arrows have coCartesian transition maps. -/
theorem isCoCartesianEdge_homotopy (m : L ⟶ arrowsToSection p x) (e : L _⦋1⦌) :
    IsCoCartesianEdge p ((ι₀ ≫ homotopy m).app _ e) := by
  rw [ι₀_homotopy, NatTrans.comp_app_apply]
  exact isCoCartesianEdge_singleValue _

/-- **A homotopy of arrows in the fibres** to the values of `x` is one of a map to the arrows. -/
theorem exists_lift (c : L ⟶ D) (H : L ⊗ Δ[1] ⟶ X) (hp : H ≫ p = fst _ _ ≫ c ≫ x ≫ p)
    (h₁ : ι₁ ≫ H = c ≫ x)
    (h₀ : ∀ e : L _⦋1⦌, IsCoCartesianEdge p ((ι₀ ≫ H).app _ e)) :
    ∃ m : L ⟶ arrowsToSection p x, m ≫ proj p x = c ∧ homotopy m = H := by
  obtain ⟨l, hl, hlc⟩ := exists_comp_singleValue_eq (ι₀ ≫ H) c
    (by rw [Category.assoc, hp, ι₀_fst_assoc]) h₀
  obtain ⟨m, hm, hmH⟩ := sectionArrows.exists_lift (q := p) (a := singleValue p (x ≫ p))
    (b := markedFamiliesProj p (x ≫ p) Δ[0] ≫ x) l ((β_ _ _).hom ≫ H)
    (by rw [← ι₀_braiding, Category.assoc, SymmetricCategory.symmetry_assoc, hl])
    (by
      rw [← ι₁_braiding, Category.assoc, SymmetricCategory.symmetry_assoc, h₁]
      exact (congrArg (· ≫ x) hlc).symm)
    (by
      rw [Category.assoc, hp, singleValue_comp, CartesianMonoidalCategory.braiding_hom_fst_assoc]
      exact (congrArg (snd _ _ ≫ · ≫ x ≫ p) hlc).symm)
  exact ⟨m, (congrArg (· ≫ markedFamiliesProj p (x ≫ p) Δ[0]) hm).trans hlc, by
    rw [homotopy, hmH, SymmetricCategory.symmetry_assoc]⟩

/-- Maps to the arrows are known by their homotopies. -/
theorem hom_ext {m m' : L ⟶ arrowsToSection p x} (h : m ≫ proj p x = m' ≫ proj p x)
    (ha : homotopy m = homotopy m') : m = m' :=
  sectionArrows.hom_ext (single_hom_ext ((ι₀_homotopy m).symm.trans
    ((congrArg (ι₀ ≫ ·) ha).trans (ι₀_homotopy m'))) h) ((cancel_epi (β_ L Δ[1]).hom).1 ha)

/-- **The arrows to the values of a coCartesian section form a left fibration.** -/
theorem leftFibrations_proj [Quasicategory S] (hp : IsCoCartesianFibration p)
    (hx : ∀ e : D _⦋1⦌, IsCoCartesianEdge p (x.app _ e)) : SSet.leftFibrations (proj p x) :=
  MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (sectionArrows.leftFibrations_proj hp singleValue_comp isCoCartesianEdge_singleValue
      fun _ => hx _) (leftFibrations_markedFamiliesProj hp _ _)

end arrowsToSection

end InfinityCat
