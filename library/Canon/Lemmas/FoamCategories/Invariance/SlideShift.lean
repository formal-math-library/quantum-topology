/-
Shifts of the two-term complex of a half slide.
-/
import Canon.Lemmas.FoamCategories.Invariance.ShiftCentral
import Canon.Lemmas.FoamCategories.Invariance.SlideTwoTerm
import Canon.Lemmas.FoamCategories.Complexes.TwoTerm

/-!
# Shifts of the two-term complex of a half slide

Shifting the complex `E_j E_i{t} ⟶ E_i E_j{t - 1}` in the degrees `-t`, `1 - t` by `d` in both
degrees gives the same complex at `t + d` (`FoamCat.nonempty_killedShifted_slideTwoTerm`).

## Main results

* `FoamCat.nonempty_killedShifted_slideTwoTerm`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits
  HomologicalComplex

noncomputable section

namespace FoamCat

/-- The image of the translate of a morphism between images of idempotents, with the shift of the
target written differently. -/
theorem map_translation_idemMap_comp_eqToHom {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a b : B} {f g : a ⟶ b} {D : Type*} [Category D]
    (G : Idempotents.Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)) ⥤ D)
    {t t' s s' d : ℤ} (ht : t + d = t') (hs : s + d = s') (η : f ⟶ g)
    {hη : η ∈ Grading.deg f g (t - s)} {hη' : η ∈ Grading.deg f g (t' - s')}
    {e₀ : f ⟶ f} {e₁ : g ⟶ g} {he₀ : e₀ ≫ e₀ = e₀} {hd₀ : e₀ ∈ Grading.deg f f 0}
    {he₁ : e₁ ≫ e₁ = e₁} {hd₁ : e₁ ∈ Grading.deg g g 0} {hfix : e₀ ≫ η ≫ e₁ = η}
    (e₂ : G.obj ((translationKar _ _ d).obj (Shifted.idemObj f t e₀ he₀ hd₀)) =
      G.obj (Shifted.idemObj f t' e₀ he₀ hd₀))
    (e : G.obj ((translationKar _ _ d).obj (Shifted.idemObj g s e₁ he₁ hd₁)) =
      G.obj (Shifted.idemObj g s' e₁ he₁ hd₁)) :
    G.map ((translationKar _ _ d).map
        (idemMap (he := he₀) (hd := hd₀) (he' := he₁) (hd' := hd₁) η hη hfix)) ≫ eqToHom e =
      eqToHom e₂ ≫
        G.map (idemMap (he := he₀) (hd := hd₀) (he' := he₁) (hd' := hd₁) η hη' hfix) := by
  subst ht hs
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {k : Type u} [Field k] {n m : ℕ} (i j : Fin (m - 1)) (mu mu' : Fin m → ℤ)
  (hij : (glCartan m).cartan j i = -1)
  (hw : wordAct (act (glRoot m)) [((1 : ℤˣ), j), (1, i)] mu = mu') (t d : ℤ)

omit hij hw in
/-- The shift of the image of a morphism of `gl_m`. -/
theorem killedShiftFunctor_map_toKilled {P P' : GlCompletedHom (k := k) mu mu'} (φ : P ⟶ P') :
    (killedShiftFunctor (k := k) n mu mu' d).map ((toKilled (k := k) n mu mu').map φ) =
      (toKilled (k := k) n mu mu').map ((glShift (k := k) mu mu' d).map φ) :=
  rfl

/-- The shift of the crossing is the crossing at the shifted degree. -/
theorem killedShiftFunctor_map_killedCross
    (h : killedWord (k := k) n [((1 : ℤˣ), i), (1, j)] mu mu' (wordAct_swap_pair i j mu mu' hw)
        (t - 1 + d) =
      killedWord n [((1 : ℤˣ), i), (1, j)] mu mu' (wordAct_swap_pair i j mu mu' hw) (t + d - 1)) :
    (killedShiftFunctor (k := k) n mu mu' d).map (killedCross n i j mu mu' hij hw t) ≫ eqToHom h =
      killedCross n i j mu mu' hij hw (t + d) := by
  have hd : cell
      (homMk _ hw : U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu ⟶
        U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu')
      (homMk _ (wordAct_swap_pair i j mu mu' hw))
      (gen k (glRoot m) mu [] (Gen.cross j i) [])
      (gen_cross_mem_cells (k := k) (α := glRoot m) mu [] j i []) ∈
      (U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
        (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
        (glQ_isWeightedHomogeneous k)).deg _ _ 1 :=
    mk_mem_grading_deg _ _ _ (gen_cross_mem_homogeneousPart_gl i j mu hij)
  refine (congrArg (· ≫ eqToHom h) (killedShiftFunctor_map_toKilled mu mu' d _)).trans ?_
  refine (map_translation_idemMap_comp_eqToHom (B := CategorifiedGl.Diagrams k m)
    (t' := t + d) (s' := t + d - 1) (hη' := Grading.mem_of_eq (by ring) hd)
    (toKilled (k := k) n mu mu') rfl (show t - 1 + d = t + d - 1 by ring) _ rfl h).trans ?_
  exact Category.id_comp _

/-- **Shifts of the two-term complex of a half slide.** -/
theorem nonempty_killedShifted_slideTwoTerm :
    Nonempty ((killedShifted (slideTwoTerm k n i j mu mu' hij hw t) d).1 ≅
      (slideTwoTerm k n i j mu mu' hij hw (t + d)).1) := by
  have hR : (ComplexShape.up ℤ).Rel (-t) (1 - t) := by simp; ring
  have hR' : (ComplexShape.up ℤ).Rel (-(t + d)) (1 - (t + d)) := by simp; ring
  have hne : (-t : ℤ) ≠ 1 - t := by omega
  have h₁ : killedWord (k := k) n [((1 : ℤˣ), i), (1, j)] mu mu'
        (wordAct_swap_pair i j mu mu' hw) (t - 1 + d) =
      killedWord n [((1 : ℤˣ), i), (1, j)] mu mu' (wordAct_swap_pair i j mu mu' hw) (t + d - 1) :=
    congrArg _ (by ring)
  let F := killedShiftFunctor (k := k) n mu mu' d
  let f := killedCross (k := k) n i j mu mu' hij hw t
  let φ₀ := F.mapIso ((double f hR).XIsoOfEq (show -(t + d) + d = -t by ring) ≪≫
    doubleXIso₀ f hR)
  let φ₁ := F.mapIso ((double f hR).XIsoOfEq (show 1 - (t + d) + d = 1 - t by ring) ≪≫
    doubleXIso₁ f hR hne) ≪≫ eqToIso h₁
  have hu : d.negOnePow * d.negOnePow = 1 := Int.units_mul_self _
  refine nonempty_iso_double_of_isZero _ hR' _ φ₀
    ({ hom := d.negOnePow • φ₁.hom, inv := d.negOnePow • φ₁.inv
       hom_inv_id := by rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, hu,
         one_smul, Iso.hom_inv_id]
       inv_hom_id := by rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, hu,
         one_smul, Iso.inv_hom_id] } : _ ≅ _) ?_ fun q h₀ h₁ => ?_
  · have key : ∀ {C D : Type _} [Category C] [Category D] [Preadditive D] (G : C ⥤ D)
        {A A' B B' : C} {Z : D} (x : A ≅ A') (y : B ≅ B') (g : A' ⟶ B') (g' : G.obj A' ⟶ Z)
        (z : G.obj B' ≅ Z) (dd : A ⟶ B) (u : ℤˣ), dd = x.hom ≫ g ≫ y.inv →
        G.map g ≫ z.hom = g' →
        (G.mapIso x).inv ≫ (u • G.map dd) = g' ≫ (u • (G.mapIso y ≪≫ z).inv) := by
      intro C D _ _ _ G A A' B B' Z x y g g' z dd u hdd hg
      subst hdd hg
      simp [Linear.comp_units_smul, Functor.map_comp]
    have hd : ∀ {p p' : ℤ} (hp : p = -t) (hp' : p' = 1 - t),
        (double f hR).d p p' = ((double f hR).XIsoOfEq hp ≪≫ doubleXIso₀ f hR).hom ≫ f ≫
          ((double f hR).XIsoOfEq hp' ≪≫ doubleXIso₁ f hR hne).inv := by
      intro p p' hp hp'
      subst hp hp'
      simp [double_d f hR hne]
    exact key F _ _ f (killedCross n i j mu mu' hij hw (t + d)) (eqToIso h₁) _ d.negOnePow
      (hd _ _) (killedShiftFunctor_map_killedCross i j mu mu' hij hw t d h₁)
  · exact F.map_isZero (isZero_double_X f hR (q + d) (by omega) (by omega))

end FoamCat

end
