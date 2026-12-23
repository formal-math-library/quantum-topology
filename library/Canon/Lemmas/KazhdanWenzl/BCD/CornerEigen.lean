/-
The eigenvalues of the braiding on the vertices of degree two of a power tower with a corner rule.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.CornerObjects
import Canon.TensorCat.RSymbol

/-!
# The first two levels of a corner rule

The neighbour of the root is the generating object, and on the object of a neighbour of it the
braiding of the generating object is the eigenvalue of the step, times the scalar of the tower.

* `TubaWenzl.Tower.CornerRule.nonempty_iso_generator`: the generating object.
* `TubaWenzl.Tower.CornerRule.rSymbol_of_deg_eq_two`: the vertices of degree two.
* `TubaWenzl.Tower.CornerRule.rSymbol_unit`: the unit object.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory Limits KazhdanWenzl

universe w v u

variable {k : Type w} [Field k] {P : Param k}

namespace WalkRule

variable {Γ : WalkRule P}

/-- A neighbour of the root has degree one. -/
theorem deg_eq_one {b : Γ.V} (hb : b ∈ Γ.nbr Γ.root) : Γ.deg b = 1 := by
  rcases Γ.deg_nbr hb with h | h <;> rw [Γ.deg_root] at h <;> omega

/-- The root has only one neighbour. -/
theorem subsingleton_nbr_root : (Γ.nbr Γ.root : Set Γ.V).Subsingleton := fun b hb c hc =>
  Γ.val_injOn hb hc (by rw [deg_eq_one hb, Γ.deg_root]) (by rw [deg_eq_one hc, Γ.deg_root])
    (by rw [Γ.val_root hb, Γ.val_root hc])

end WalkRule

namespace Tower.CornerRule

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsIdempotentComplete C] [BraidedCategory C]
  {X : C} {T : Tower P fun n => End (lpow X n)} {Γ : WalkRule P} (K : T.CornerRule Γ)
  {p : ExactPairing X X} {γ : k}

/-- The neighbour of the root is the generating object. -/
theorem nonempty_iso_generator (hT : T.IsPowerTower p γ) {b : Γ.V} (hb : b ∈ Γ.nbr Γ.root) :
    Nonempty (K.obj (WalkRule.atLevel_root.succ hb) ≅ X) := by
  obtain ⟨s, r, hsr, -, hrs, -⟩ := K.exists_decomposition hT (WalkRule.atLevel_root (Γ := Γ))
  have : Subsingleton {c // c ∈ Γ.nbr Γ.root} :=
    ⟨fun x y => Subtype.ext (WalkRule.subsingleton_nbr_root x.2 y.2)⟩
  rw [Fintype.sum_subsingleton _ (⟨b, hb⟩ : {c // c ∈ Γ.nbr Γ.root})] at hrs
  exact ⟨⟨s ⟨b, hb⟩, r ⟨b, hb⟩, hsr _, hrs⟩ ≪≫ whiskerRightIso K.rootIso X ≪≫ λ_ X⟩

/-- The idempotent of the neighbour of the root is the identity. -/
theorem unit_one_eq_one (hT : T.IsPowerTower p γ) {b : Γ.V} (hb : b ∈ Γ.nbr Γ.root) :
    K.unit 1 b = 1 := by
  obtain ⟨i⟩ := K.nonempty_iso_generator hT hb
  let j : K.obj (WalkRule.atLevel_root.succ hb) ≅ lpow X 1 := i ≪≫ (λ_ X).symm
  obtain ⟨l, hl⟩ := K.exists_eq_smul_id _ (j.hom ≫ K.unit 1 b ≫ j.inv)
  have h1 : K.unit 1 b = l • 𝟙 (lpow X 1) := by
    rw [← cancel_epi j.hom, ← cancel_mono j.inv, Category.assoc]
    exact hl.trans (by simp)
  have hne := K.ne_zero (WalkRule.atLevel_root.succ hb)
  have hl0 : l ≠ 0 := fun h0 => hne (by rw [h1, h0, zero_smul])
  have h2 := K.unit_comp_unit (WalkRule.atLevel_root.succ hb)
  change K.unit 1 b ≫ K.unit 1 b = K.unit 1 b at h2
  rw [h1, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at h2
  have hl1 : l * l = l := smul_left_injective k
    (fun h0 => hne (by rw [h1, h0, smul_zero])) h2
  rw [h1, (mul_eq_left₀ hl0).1 hl1, one_smul]
  rfl

/-- The morphisms from the object of a neighbour of the generating object to the square of the
generating object form a line, on which the Jucys–Murphy element is the eigenvalue of the step. -/
theorem exists_line (hT : T.IsPowerTower p γ) {b : Γ.V} (hb : b ∈ Γ.nbr Γ.root) {c : Γ.V}
    (hc : c ∈ Γ.nbr b) :
    ∃ t : K.obj ((WalkRule.atLevel_root.succ hb).succ hc) ⟶ lpow X 2, t ≠ 0 ∧
      (∀ f, ∃ l : k, f = l • t) ∧ t ≫ T.jm 1 = Γ.val b c • t := by
  classical
  let h1 := WalkRule.atLevel_root.succ hb
  obtain ⟨s, r, hsr, hsr', hrs, hjm⟩ := K.exists_decomposition hT h1
  have hinv : K.proj h1 ▷ X ≫ K.incl h1 ▷ X = 𝟙 (lpow X 1 ⊗ X) := by
    rw [← comp_whiskerRight, K.proj_incl, K.unit_one_eq_one hT hb]
    exact id_whiskerRight _ _
  have hinv' : K.incl h1 ▷ X ≫ K.proj h1 ▷ X = 𝟙 _ := by
    rw [← comp_whiskerRight, K.incl_proj, id_whiskerRight]
  refine ⟨s ⟨c, hc⟩ ≫ K.incl h1 ▷ X, fun h0 => K.id_ne_zero (h1.succ hc) ?_, fun f => ?_,
    (Category.assoc _ _ _).trans (hjm _)⟩
  · rw [← hsr ⟨c, hc⟩, ← Category.comp_id (s ⟨c, hc⟩), ← hinv', ← Category.assoc, h0, zero_comp,
      zero_comp]
  · obtain ⟨l, hl⟩ := K.exists_eq_smul_id (h1.succ hc) (f ≫ K.proj h1 ▷ X ≫ r ⟨c, hc⟩)
    refine ⟨l, ?_⟩
    calc f = f ≫ K.proj h1 ▷ X ≫ (∑ d, r d ≫ s d) ≫ K.incl h1 ▷ X := by
          rw [hrs, Category.id_comp, hinv]; exact (Category.comp_id f).symm
      _ = ∑ d, (f ≫ K.proj h1 ▷ X ≫ r d) ≫ s d ≫ K.incl h1 ▷ X := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      _ = _ := by
          rw [Finset.sum_eq_single ⟨c, hc⟩]
          · rw [hl, Linear.smul_comp, Category.id_comp]
          · intro d _ hd
            rw [K.hom_eq_zero (h1.succ hc) (h1.succ d.2) (fun he => hd (Subtype.ext he.symm))
              (f ≫ K.proj h1 ▷ X ≫ r d), zero_comp]
          · exact fun h => absurd (Finset.mem_univ _) h

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
/-- Off the root the cup over a cap kills the object of a vertex of the second level. -/
theorem comp_e_eq_zero {c : Γ.V} (hc : Γ.AtLevel 2 c)
    (hne : c ≠ Γ.root) (f : K.obj hc ⟶ lpow X 2) : f ≫ T.e 0 = 0 := by
  obtain ⟨u, v, hvu, huv⟩ := K.back (WalkRule.atLevel_root (Γ := Γ))
  rw [K.unit_root, map_one, map_one, mul_one] at huv
  have h0 : Γ.AtLevel 2 Γ.root := WalkRule.atLevel_root.add_two
  have huv' : v ≫ u = P.d⁻¹ • T.e 0 := huv
  have hee : T.e 0 ≫ T.e 0 = P.d • T.e 0 := T.e_mul_e 0
  have h3 : u ≫ v = K.unit 2 Γ.root := hvu
  have h4 : (v ≫ u) ≫ v ≫ u = v ≫ u := by
    rw [huv', Linear.smul_comp, Linear.comp_smul, hee, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ P.d_ne, mul_one]
  have he : T.e 0 = P.d • (v ≫ K.unit 2 Γ.root ≫ u) := by
    rw [← h3, Category.assoc, ← Category.assoc v u, h4, huv', smul_smul,
      mul_inv_cancel₀ P.d_ne, one_smul]
  rw [he, ← K.proj_incl h0, Linear.comp_smul, Category.assoc]
  have hz : (f ≫ v ≫ K.proj h0) = 0 := K.hom_eq_zero hc h0 hne _
  rw [← Category.assoc, ← Category.assoc, Category.assoc f, hz, zero_comp, smul_zero]

omit [Preadditive C] [IsIdempotentComplete C] [MonoidalPreadditive C] in
/-- The square of the generating object, without the unit object in front. -/
theorem comp_lastTwo_braiding {Z : C} (f : Z ⟶ X ⊗ X) :
    (f ≫ (λ_ X).inv ▷ X) ≫ lastTwo (β_ X X).hom (lpow X 0) =
      (f ≫ (β_ X X).hom) ≫ (λ_ X).inv ▷ X := by
  rw [lastTwo_tensorUnit]
  simp

/-- The braiding on the object of a vertex of degree two. -/
theorem rSymbol_of_deg_eq_two (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {b : Γ.V}
    (hb : b ∈ Γ.nbr Γ.root) {c : Γ.V} (hc : c ∈ Γ.nbr b) (hdeg : Γ.deg c = 2) {Z : C}
    (i : Z ≅ K.obj (WalkRule.atLevel_deg c)) :
    Nontrivial (Z ⟶ X ⊗ X) ∧
      TensorCat.rSymbol k X X Z = (γ * Γ.val b c) • LinearMap.id := by
  let h2 := (WalkRule.atLevel_root.succ hb).succ hc
  obtain ⟨j⟩ := K.nonempty_iso_obj_deg hT hγ h2
  obtain ⟨t, ht, hspan, hjm⟩ := K.exists_line hT hb hc
  let l2 : lpow X 2 ≅ X ⊗ X := whiskerRightIso (λ_ X) X
  refine ⟨⟨⟨(i ≪≫ j.symm).hom ≫ t ≫ l2.hom, 0, fun h0 => ht ?_⟩⟩, LinearMap.ext fun f => ?_⟩
  · simpa using congrArg (fun x => (i ≪≫ j.symm).inv ≫ x ≫ l2.inv) h0
  · obtain ⟨l, hl⟩ := hspan ((i ≪≫ j.symm).inv ≫ f ≫ l2.inv)
    have hne : c ≠ Γ.root := fun he => by rw [he, Γ.deg_root] at hdeg; omega
    have he := K.comp_e_eq_zero h2 hne t
    have hg : t ≫ lastTwo (β_ X X).hom (lpow X 0) = (γ * Γ.val b c) • t := by
      have h1 : T.jm 1 = (1 - T.e 0) ≫ (T.g 0 : End (lpow X 2)) := by
        change (T.g 0 : End (lpow X 2)) * T.incl 1 0 * T.g 0 + (T.g 0 : End (lpow X 2)) *
          (1 - T.e 0) = _
        simp only [map_zero, mul_zero, zero_mul]
        exact zero_add _
      rw [h1, hT.g_eq] at hjm
      have h3 : t ≫ (1 - T.e 0) = t := by
        refine (Preadditive.comp_sub ..).trans ?_
        rw [he, sub_zero]
        exact Category.comp_id t
      rw [reassoc_of% h3, Linear.comp_smul] at hjm
      rw [mul_smul, ← hjm, smul_smul, mul_inv_cancel₀ hγ, one_smul]
    have hf : f = l • ((i ≪≫ j.symm).hom ≫ t ≫ l2.hom) := by
      rw [← Linear.comp_smul, ← Linear.smul_comp, ← hl]
      simp
    change f ≫ (β_ X X).hom = (γ * Γ.val b c) • f
    rw [← cancel_mono l2.inv]
    refine (comp_lastTwo_braiding f).symm.trans ?_
    rw [hf]
    simp only [Linear.smul_comp, Category.assoc, smul_smul]
    simp only [l2, whiskerRightIso_hom, whiskerRightIso_inv, ← comp_whiskerRight_assoc,
      Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
    rw [hg]
    simp only [Linear.comp_smul, smul_smul, mul_comm]
    simp

include K in
/-- The braiding on the unit object. -/
theorem rSymbol_unit (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {b : Γ.V}
    (hb : b ∈ Γ.nbr Γ.root) :
    Nontrivial (𝟙_ C ⟶ X ⊗ X) ∧
      TensorCat.rSymbol k X X (𝟙_ C) = Tower.unitEigenvalue k P γ • LinearMap.id := by
  have h2 := (WalkRule.atLevel_root.succ hb).succ (Γ.mem_nbr_symm hb)
  obtain ⟨e⟩ := K.nonempty_iso_obj_add_two hT hγ (WalkRule.atLevel_root (Γ := Γ))
  obtain ⟨t, -, hspan, -⟩ := K.exists_line hT hb (Γ.mem_nbr_symm hb)
  let i : 𝟙_ C ≅ K.obj h2 := K.rootIso.symm ≪≫ e.symm
  let l2 : lpow X 2 ≅ X ⊗ X := whiskerRightIso (λ_ X) X
  have hcup : p.coevaluation' ≠ 0 := fun h0 => by
    have hl := hT.loop
    rw [h0, zero_comp] at hl
    rcases smul_eq_zero.1 hl.symm with h | h
    · exact div_ne_zero P.d_ne (pow_ne_zero 2 hγ) h
    · refine K.id_ne_zero (WalkRule.atLevel_root (Γ := Γ)) ?_
      rw [← K.rootIso.hom_inv_id, ← Category.id_comp K.rootIso.inv, h, zero_comp, comp_zero]
  refine ⟨⟨⟨p.coevaluation', 0, hcup⟩⟩, LinearMap.ext fun f => ?_⟩
  have hline : ∀ g : 𝟙_ C ⟶ X ⊗ X, ∃ l : k, g = l • (i.hom ≫ t ≫ l2.hom) := fun g => by
    obtain ⟨l, hl⟩ := hspan (i.inv ≫ g ≫ l2.inv)
    exact ⟨l, by rw [← Linear.comp_smul, ← Linear.smul_comp, ← hl]; simp⟩
  obtain ⟨l, hl⟩ := hline f
  obtain ⟨l', hl'⟩ := hline p.coevaluation'
  have hl0 : l' ≠ 0 := fun h0 => hcup (by rw [hl', h0, zero_smul])
  have hf : f = (l * l'⁻¹) • p.coevaluation' := by
    rw [hl, hl', smul_smul, mul_assoc, inv_mul_cancel₀ hl0, mul_one]
  change f ≫ (β_ X X).hom = Tower.unitEigenvalue k P γ • f
  rw [hf, Linear.smul_comp, hT.cup_braiding hγ, smul_comm]

end Tower.CornerRule

end TubaWenzl
