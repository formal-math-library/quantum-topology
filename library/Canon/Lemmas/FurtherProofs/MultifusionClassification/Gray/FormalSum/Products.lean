/-
The linear Gray category of formal finite sums of 1-morphisms.
-/
import Mathlib.Tactic.Ring
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FormalSum.Basic
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.GrayCore

/-!
# The linear Gray category of formal sums of 1-morphisms

The formal finite sums of the 1-morphisms of a linear Gray category are the 1-morphisms of a linear
Gray category with the same objects.

* `FurtherProofs.GrayCategories.FormalSum.grayCore D`: its products.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type}

namespace FormalSum

variable {D : GrayBox.{w, u} k ι} {i j l m : ι}

section

variable {x x' x'' x''' : D.hom i j} {y y' y'' y''' : D.hom j l}

/-- The product of 1- and 2-morphisms. -/
abbrev box (x x' : D.hom i j) (y y' : D.hom j l) :
    Biadditive (x ⟶ x') (y ⟶ y') (D.tensor x y ⟶ D.tensor x' y') where
  obj := D.box
  map := D.map
  map_id := D.map_id
  map_comp := D.map_comp
  map_add_left := D.map_add_left
  map_add_right := D.map_add_right

section

variable (F : FormalSum (x ⟶ x')) (G : FormalSum (y ⟶ y')) (F' : FormalSum (x' ⟶ x''))
  (G' : FormalSum (y' ⟶ y''))

/-- The comparison of products with composition. -/
def boxComp : (horiz _ _ _).prod ((box x x' y y').prod F G) ((box x' x'' y' y'').prod F' G') ≅
    (box x x'' y y'').prod ((horiz _ _ _).prod F F') ((horiz _ _ _).prod G G') :=
  monomialIso swap fun c => D.comp (F.term c.divNat.divNat) (G.term c.divNat.modNat)
    (F'.term c.modNat.divNat) (G'.term c.modNat.modNat) ≪≫ eqToIso (by
      dsimp only [swap, Equiv.coe_fn_mk]
      rw [pair_divNat, pair_modNat, pair_divNat, pair_modNat, pair_divNat, pair_modNat])

/-- The comparison has the entries with corresponding places only. -/
theorem isMonomial_boxComp : IsMonomial (boxComp F G F' G').hom swap := isMonomial_monomial _ _

variable {F G F' G'} in
/-- The entries of the comparison. -/
theorem cell_boxComp (c : Fin (F.size * G.size * (F'.size * G'.size))) {f : x ⟶ x'} {g : y ⟶ y'}
    {f' : x' ⟶ x''} {g' : y' ⟶ y''} (hf : F.term c.divNat.divNat = f)
    (hg : G.term c.divNat.modNat = g) (hf' : F'.term c.modNat.divNat = f')
    (hg' : G'.term c.modNat.modNat = g') :
    cell ((boxComp F G F' G').hom c (swap c)) = cell (D.comp f g f' g').hom := by
  subst hf hg hf' hg'
  rw [boxComp, monomialIso_hom, monomial_self, Iso.trans_hom, eqToIso.hom, cell_comp_eqToHom]

/-- The entries of a composite with the comparison. -/
theorem cell_comp_boxComp {H : FormalSum (D.tensor x y ⟶ D.tensor x'' y'')}
    (θ : H ⟶ (horiz _ _ _).prod ((box x x' y y').prod F G) ((box x' x'' y' y'').prod F' G'))
    (i : Fin H.size) (c : Fin (F.size * G.size * (F'.size * G'.size))) :
    cell ((θ ≫ (boxComp F G F' G').hom) i (swap c)) =
      cell (θ i c) ++ cell (D.comp (F.term c.divNat.divNat) (G.term c.divNat.modNat)
        (F'.term c.modNat.divNat) (G'.term c.modNat.modNat)).hom := by
  rw [boxComp, monomialIso_hom, comp_monomial_apply, Iso.trans_hom, eqToIso.hom, cell_comp,
    cell_comp_eqToHom]

end

/-- The comparison is natural. -/
theorem boxComp_natural {F₁ F₂ : FormalSum (x ⟶ x')} {G₁ G₂ : FormalSum (y ⟶ y')}
    {F₁' F₂' : FormalSum (x' ⟶ x'')} {G₁' G₂' : FormalSum (y' ⟶ y'')} (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂)
    (α' : F₁' ⟶ F₂') (β' : G₁' ⟶ G₂') :
    (horiz _ _ _).prodMap ((box _ _ _ _).prodMap α β) ((box _ _ _ _).prodMap α' β') ≫
        (boxComp F₂ G₂ F₂' G₂').hom =
      (boxComp F₁ G₁ F₁' G₁').hom ≫
        (box _ _ _ _).prodMap ((horiz _ _ _).prodMap α α') ((horiz _ _ _).prodMap β β') :=
  hom_ext fun c d => by
    obtain ⟨d, rfl⟩ := swap.surjective d
    refine cell_injective ?_
    rw [(isMonomial_boxComp F₁ G₁ F₁' G₁').comp_apply, cell_comp, cell_boxComp c rfl rfl rfl rfl,
      cell_comp_boxComp]
    refine (congrArg (· ++ _) (cell_horiz _ _).symm).trans ((D.map_horiz _ _ _ _).trans
      (congrArg (_ ++ ·) (D.map_congr ?_ ?_)))
    · rw [swap_divNat, swap_divNat, cell_horiz_apply, pair_divNat, pair_modNat, cell_horiz]
    · rw [swap_modNat, swap_modNat, cell_horiz_apply, pair_divNat, pair_modNat, cell_horiz]

/-- The comparison is associative. -/
theorem total_boxComp_assoc (F : FormalSum (x ⟶ x')) (G : FormalSum (y ⟶ y'))
    (F' : FormalSum (x' ⟶ x'')) (G' : FormalSum (y' ⟶ y'')) (F'' : FormalSum (x'' ⟶ x'''))
    (G'' : FormalSum (y'' ⟶ y''')) :
    total ((horiz _ _ _).prodMap (boxComp F G F' G').hom
        (𝟙 ((box _ _ _ _).prod F'' G'')) ≫
          (boxComp ((horiz _ _ _).prod F F') ((horiz _ _ _).prod G G') F'' G'').hom) =
      total ((horiz _ _ _).prodMap (𝟙 ((box _ _ _ _).prod F G))
        (boxComp F' G' F'' G'').hom ≫
          (boxComp F G ((horiz _ _ _).prod F' F'') ((horiz _ _ _).prod G' G'')).hom) := by
  refine IsMonomial.total_eq
    (((isMonomial_boxComp _ _ _ _).prodMap _ (isMonomial_id _)).comp (isMonomial_boxComp _ _ _ _))
    (((isMonomial_id _).prodMap _ (isMonomial_boxComp _ _ _ _)).comp (isMonomial_boxComp _ _ _ _))
    rfl rfl (heq_of_eq (prod_assoc _ _ _)) (heq_of_eq (congrArg₂ (box _ _ _ _).prod
      (prod_assoc F F' F'') (prod_assoc G G' G''))) fun c c' h => ⟨?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := index_assoc h
    simp only [val_eq, swap_divNat, swap_modNat, pair_divNat, pair_modNat, h₁, h₂, h₃, id]
    ring
  · obtain ⟨h₁, h₂, h₃⟩ := index_assoc h
    rw [IsMonomial.comp_apply ((isMonomial_boxComp _ _ _ _).prodMap _ (isMonomial_id _)),
      IsMonomial.comp_apply ((isMonomial_id _).prodMap _ (isMonomial_boxComp _ _ _ _)),
      cell_comp, cell_comp, cell_horiz_apply, cell_horiz_apply, id, id, id_apply_self,
      id_apply_self, cell_boxComp c.divNat rfl rfl rfl rfl, cell_boxComp c'.modNat rfl rfl rfl rfl,
      cell_boxComp (F := (horiz _ _ _).prod F F') (G := (horiz _ _ _).prod G G')
        (pair (swap c.divNat) c.modNat) (by rw [pair_divNat, swap_divNat, prod_term_pair])
        (by rw [pair_divNat, swap_modNat, prod_term_pair]) (by rw [pair_modNat])
        (by rw [pair_modNat]),
      cell_boxComp (F' := (horiz _ _ _).prod F' F'') (G' := (horiz _ _ _).prod G' G'')
        (pair c'.divNat (swap c'.modNat)) (by rw [pair_divNat]) (by rw [pair_divNat])
        (by rw [pair_modNat, swap_divNat, prod_term_pair])
        (by rw [pair_modNat, swap_modNat, prod_term_pair]), h₁, h₂, h₃]
    exact D.comp_assoc _ _ _ _ _ _

/-- The comparison is trivial when the second factor on the left is an identity. -/
theorem total_boxComp_one_left (F : FormalSum (x ⟶ x')) (G : FormalSum (y ⟶ y'))
    (G' : FormalSum (y' ⟶ y'')) : total (boxComp F G ⟨1, fun _ => 𝟙 x'⟩ G').hom =
      total (𝟙 ((box _ _ _ _).prod F ((horiz _ _ _).prod G G'))) := by
  have h₁ : (horiz _ _ _).prod ((box x x' y y').prod F G) ((box x' x' y' y'').prod
      ⟨1, fun _ => 𝟙 x'⟩ G') = (box _ _ _ _).prod F ((horiz _ _ _).prod G G') :=
    ext_term (by simp [Nat.mul_assoc]) fun c c' h => by
      obtain ⟨h₁, h₂, h₃⟩ := index_one_right h
      dsimp only
      rw [h₁, h₂, h₃]
      exact dom_eq (D.comp_id_left _ _ _)
  refine (isMonomial_boxComp _ _ _ _).total_eq (isMonomial_id _) rfl rfl (heq_of_eq h₁)
    (heq_of_eq (congrArg ((box _ _ _ _).prod · _) (prod_one F))) fun c c' h => ⟨?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := index_one_right h
    simp only [val_eq, swap_divNat, swap_modNat, pair_divNat, pair_modNat, h₁, h₂, h₃, id,
      Fin.val_eq_zero]
    ring
  · obtain ⟨h₁, h₂, h₃⟩ := index_one_right h
    rw [cell_boxComp c rfl rfl rfl rfl, h₁, h₂, h₃, D.comp_id_left, id, id_apply_self]

/-- The comparison is trivial when the first factor on the right is an identity. -/
theorem total_boxComp_one_right (F : FormalSum (x ⟶ x')) (F' : FormalSum (x' ⟶ x''))
    (G : FormalSum (y ⟶ y')) : total (boxComp F ⟨1, fun _ => 𝟙 y⟩ F' G).hom =
      total (𝟙 ((box _ _ _ _).prod ((horiz _ _ _).prod F F') G)) := by
  have h₁ : (horiz _ _ _).prod ((box x x' y y).prod F ⟨1, fun _ => 𝟙 y⟩)
      ((box x' x'' y y').prod F' G) = (box _ _ _ _).prod ((horiz _ _ _).prod F F') G :=
    ext_term (by simp [Nat.mul_assoc]) fun c c' h => by
      obtain ⟨h₁, h₂, h₃⟩ := index_one_left h
      dsimp only
      rw [h₁, h₂, h₃]
      exact dom_eq (D.comp_id_right _ _ _)
  refine (isMonomial_boxComp _ _ _ _).total_eq (isMonomial_id _) rfl rfl (heq_of_eq h₁)
    (heq_of_eq (congrArg ((box _ _ _ _).prod _) (one_prod G))) fun c c' h => ⟨?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := index_one_left h
    simp only [val_eq, swap_divNat, swap_modNat, pair_divNat, pair_modNat, h₁, h₂, h₃, id,
      Fin.val_eq_zero]
    ring
  · obtain ⟨h₁, h₂, h₃⟩ := index_one_left h
    rw [cell_boxComp c rfl rfl rfl rfl, h₁, h₂, h₃, D.comp_id_right, id, id_apply_self]

end

/-- The unit is a left unit for products of formal sums. -/
theorem unit_box {x x' : D.hom i j} (F : FormalSum (x ⟶ x')) :
    (box _ _ _ _).prod ⟨1, fun _ => 𝟙 (D.unit i)⟩ F ≍ F :=
  heq_of_term (cell_eq_iff.1 (D.unit_map (𝟙 (𝟙 x)))).1 (cell_eq_iff.1 (D.unit_map (𝟙 (𝟙 x')))).1
    (Nat.one_mul _) fun _ _ h => by
      rw [← index_one_mul h]
      exact (D.arr_box _ _).trans (D.unit_map _)

/-- The unit is a right unit for products of formal sums. -/
theorem box_unit {x x' : D.hom i j} (F : FormalSum (x ⟶ x')) :
    (box _ _ _ _).prod F ⟨1, fun _ => 𝟙 (D.unit j)⟩ ≍ F :=
  heq_of_term (cell_eq_iff.1 (D.map_unit (𝟙 (𝟙 x)))).1 (cell_eq_iff.1 (D.map_unit (𝟙 (𝟙 x')))).1
    (Nat.mul_one _) fun _ _ h => by
      rw [← index_mul_one h]
      exact (D.arr_box _ _).trans (D.map_unit _)

/-- The unit is a left unit for products of matrices. -/
theorem total_unit_map {x x' : D.hom i j} {F F' : FormalSum (x ⟶ x')} (α : F ⟶ F') :
    total ((box _ _ _ _).prodMap (𝟙 ⟨1, fun _ => 𝟙 (D.unit i)⟩) α) = total α :=
  total_eq (cell_eq_iff.1 (D.unit_map (𝟙 (𝟙 x)))).1 (cell_eq_iff.1 (D.unit_map (𝟙 (𝟙 x')))).1
    (unit_box F) (unit_box F') fun c c' d d' h h' => by
      rw [Biadditive.prodMap, Subsingleton.elim d.divNat c.divNat, id_apply_self,
        ← index_one_mul h, ← index_one_mul h']
      exact D.unit_map _

/-- The unit is a right unit for products of matrices. -/
theorem total_map_unit {x x' : D.hom i j} {F F' : FormalSum (x ⟶ x')} (α : F ⟶ F') :
    total ((box _ _ _ _).prodMap α (𝟙 ⟨1, fun _ => 𝟙 (D.unit j)⟩)) = total α :=
  total_eq (cell_eq_iff.1 (D.map_unit (𝟙 (𝟙 x)))).1 (cell_eq_iff.1 (D.map_unit (𝟙 (𝟙 x')))).1
    (box_unit F) (box_unit F') fun c c' d d' h h' => by
      rw [Biadditive.prodMap, Subsingleton.elim d.modNat c.modNat, id_apply_self,
        ← index_mul_one h, ← index_mul_one h']
      exact D.map_unit _

section

variable {x x' x'' : D.hom i j} {y y' y'' : D.hom j l} {z z' z'' : D.hom l m}

/-- Products of formal sums are associative. -/
theorem box_assoc (F : FormalSum (x ⟶ x')) (G : FormalSum (y ⟶ y')) (H : FormalSum (z ⟶ z')) :
    (box _ _ _ _).prod ((box _ _ _ _).prod F G) H ≍
      (box _ _ _ _).prod F ((box _ _ _ _).prod G H) :=
  heq_of_term (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (Nat.mul_assoc _ _ _) fun _ _ h => by
    obtain ⟨h₁, h₂, h₃⟩ := index_assoc h
    dsimp only
    rw [h₁, h₂, h₃, D.arr_box, D.arr_box, ← D.map_id, ← D.map_id]
    exact D.map_assoc _ _ _

/-- Products of matrices are associative. -/
theorem total_map_assoc {F F' : FormalSum (x ⟶ x')} {G G' : FormalSum (y ⟶ y')}
    {H H' : FormalSum (z ⟶ z')} (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H') :
    total ((box _ _ _ _).prodMap ((box _ _ _ _).prodMap α β) γ) =
      total ((box _ _ _ _).prodMap α ((box _ _ _ _).prodMap β γ)) :=
  total_eq (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (box_assoc F G H) (box_assoc F' G' H')
    fun _ _ _ _ h h' => by
      obtain ⟨h₁, h₂, h₃⟩ := index_assoc h
      obtain ⟨h₁', h₂', h₃'⟩ := index_assoc h'
      exact (D.map_assoc _ _ _).trans (D.map_congr (cell_congr α h₁ h₁')
        (D.map_congr (cell_congr β h₂ h₂') (cell_congr γ h₃ h₃')))

/-- The entries of a product of matrices. -/
theorem cell_box_apply {F F' : FormalSum (x ⟶ x')} {G G' : FormalSum (y ⟶ y')} (α : F ⟶ F')
    (β : G ⟶ G') (c : Fin (F.size * G.size)) (s : Fin F'.size) (t : Fin G'.size) :
    cell ((box x x' y y').prodMap α β c (pair s t)) = cell (D.map (α c.divNat s) (β c.modNat t)) :=
  D.map_congr (cell_congr α rfl (pair_divNat _ _)) (cell_congr β rfl (pair_modNat _ _))

/-- The comparison is compatible with products of three factors. -/
theorem total_boxComp_tensor (F : FormalSum (x ⟶ x')) (G : FormalSum (y ⟶ y'))
    (H : FormalSum (z ⟶ z')) (F' : FormalSum (x' ⟶ x'')) (G' : FormalSum (y' ⟶ y''))
    (H' : FormalSum (z' ⟶ z'')) :
    total ((boxComp ((box _ _ _ _).prod F G) H ((box _ _ _ _).prod F' G') H').hom ≫
        (box _ _ _ _).prodMap (boxComp F G F' G').hom (𝟙 ((horiz _ _ _).prod H H'))) =
      total ((boxComp F ((box _ _ _ _).prod G H) F' ((box _ _ _ _).prod G' H')).hom ≫
        (box _ _ _ _).prodMap (𝟙 ((horiz _ _ _).prod F F')) (boxComp G H G' H').hom) := by
  refine IsMonomial.total_eq
    ((isMonomial_boxComp _ _ _ _).comp ((isMonomial_boxComp _ _ _ _).prodMap _ (isMonomial_id _)))
    ((isMonomial_boxComp _ _ _ _).comp ((isMonomial_id _).prodMap _ (isMonomial_boxComp _ _ _ _)))
    (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (prod_heq (D.tensor_assoc _ _ _)
      (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (box_assoc _ _ _) (box_assoc _ _ _))
    (box_assoc _ _ _) fun c c' h => ?_
  obtain ⟨h₁, h₂, h₃⟩ := index_assoc (c := c.divNat) (c' := c'.divNat) (by simp [h, Nat.mul_assoc])
  obtain ⟨h₁', h₂', h₃'⟩ := index_assoc (c := c.modNat) (c' := c'.modNat)
    (by simp [h, Nat.mul_assoc])
  refine ⟨?_, ?_⟩
  · simp only [val_eq, swap_divNat, swap_modNat, pair_divNat, pair_modNat, h₁, h₂, h₃, h₁', h₂',
      h₃', id]
    ring
  · have e : ((box x x' y y').prod F G).term c.divNat.divNat =
        D.box (F.term c'.divNat.divNat) (G.term c'.divNat.modNat.divNat) := by
      dsimp only
      rw [h₁, h₂]
    have e' : ((box x' x'' y' y'').prod F' G').term c.modNat.divNat =
        D.box (F'.term c'.modNat.divNat) (G'.term c'.modNat.modNat.divNat) := by
      dsimp only
      rw [h₁', h₂']
    rw [(isMonomial_boxComp _ _ _ _).comp_apply, (isMonomial_boxComp _ _ _ _).comp_apply, cell_comp,
      cell_comp, cell_boxComp c e (congrArg H.term h₃) e' (congrArg H'.term h₃'),
      cell_boxComp c' rfl rfl rfl rfl, cell_box_apply, cell_box_apply, id, id, id_apply_self,
      id_apply_self]
    refine (congrArg (_ ++ ·) (D.map_congr (cell_boxComp _ ?_ ?_ ?_ ?_) (congrArg (fun t => arr t)
      ?_))).trans ((D.comp_tensor _ _ _ _ _ _).trans (congrArg (_ ++ ·) (D.map_congr
        (congrArg (fun t => arr t) ?_) (cell_boxComp _ ?_ ?_ ?_ ?_)).symm))
    · rw [swap_divNat, pair_divNat, h₁]
    · rw [swap_divNat, pair_divNat, h₂]
    · rw [swap_divNat, pair_modNat, h₁']
    · rw [swap_divNat, pair_modNat, h₂']
    · rw [swap_modNat, prod_term_pair, h₃, h₃']
    · rw [swap_divNat, prod_term_pair]
    · rw [swap_modNat, pair_divNat]
    · rw [swap_modNat, pair_divNat]
    · rw [swap_modNat, pair_modNat]
    · rw [swap_modNat, pair_modNat]

end

variable (D) in
/-- The linear Gray category of formal sums of 1-morphisms. -/
def grayCore : GrayCore.{w, u} k ι where
  hom i j := core (D.hom i j)
  unit := D.unit
  tensor := D.tensor
  box := (box _ _ _ _).prod
  map := (box _ _ _ _).prodMap
  map_id := (box _ _ _ _).prodMap_id
  map_comp := (box _ _ _ _).prodMap_comp
  map_add_left := (box _ _ _ _).prodMap_add_left
  map_add_right := (box _ _ _ _).prodMap_add_right
  map_smul_left _ _ _ := hom_ext fun _ _ => D.map_smul_left _ _ _
  map_smul_right _ _ _ := hom_ext fun _ _ => D.map_smul_right _ _ _
  box_one x y := congrArg (fun t => (⟨1, fun _ => t⟩ : FormalSum _)) (D.box_id x y)
  comp := boxComp
  comp_natural α β α' β' := (congrArg₂ (· ≫ ·) (horiz_eq _ _) rfl).trans
    ((boxComp_natural α β α' β').trans (congrArg₂ (fun s t => _ ≫ (box _ _ _ _).prodMap s t)
      (horiz_eq α α').symm (horiz_eq β β').symm))
  comp_assoc := total_boxComp_assoc
  comp_one_left := total_boxComp_one_left
  comp_one_right := total_boxComp_one_right
  unit_map := total_unit_map
  map_unit := total_map_unit
  map_assoc := total_map_assoc
  comp_tensor := total_boxComp_tensor

end FormalSum

end FurtherProofs.GrayCategories
