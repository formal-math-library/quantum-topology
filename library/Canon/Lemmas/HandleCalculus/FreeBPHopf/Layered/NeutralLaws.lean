/-
The neutral element, the kinks, the integral element and the slides of a maximum.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Flip

/-!
# Neutral element, kinks and slides of a maximum

An element of `X ⊗ X` wound around the algebra and then multiplied through the antipode, or
through its inverse, on one factor is a single endomorphism of that factor.  For the copairing and
its inverse the twisted cocommutativity makes these endomorphisms one sided inverses in the
convolution monoid, so they are the antipode or its inverse composed with powers of the ribbon
morphism.  This gives the slides of a maximum over and under the chord it joins.

## Main results

* `RibbonData.unit_merge`, `merge_unit`, `kink`.
* `RibbonData.integral_close`, `integral_absorb`, `integral_turn`.
* `RibbonData.slide_right_over`, `slide_right_under`, `slide_left_over`, `slide_left_under`.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X] {Y : C}

/-- A left convolution inverse of the identity is the antipode. -/
theorem eq_antipode_of_left {g : X ⟶ X} (h : Δ[X] ≫ g ▷ X ≫ μ[X] = ε[X] ≫ η[X]) :
    g = 𝒮[X] := by
  refine left_inv_eq_right_inv (M := Conv X X) (a := 𝟙 X) ?_ ?_
  · change Δ[X] ≫ g ▷ X ≫ X ◁ 𝟙 X ≫ μ[X] = ε[X] ≫ η[X]
    simpa using h
  · change Δ[X] ≫ 𝟙 X ▷ X ≫ X ◁ 𝒮[X] ≫ μ[X] = ε[X] ≫ η[X]
    simp

/-- A right convolution inverse of the identity is the antipode. -/
theorem eq_antipode_of_right {g : X ⟶ X} (h : Δ[X] ≫ X ◁ g ≫ μ[X] = ε[X] ≫ η[X]) :
    g = 𝒮[X] := by
  refine (left_inv_eq_right_inv (M := Conv X X) (a := 𝟙 X) ?_ ?_).symm
  · change Δ[X] ≫ 𝒮[X] ▷ X ≫ X ◁ 𝟙 X ≫ μ[X] = ε[X] ≫ η[X]
    simp
  · change Δ[X] ≫ 𝟙 X ▷ X ≫ X ◁ g ≫ μ[X] = ε[X] ≫ η[X]
    simpa using h

/-- A left convolution inverse of the antipode is the identity. -/
theorem eq_id_of_antipode {g : X ⟶ X} (h : Δ[X] ≫ g ▷ X ≫ X ◁ 𝒮[X] ≫ μ[X] = ε[X] ≫ η[X]) :
    g = 𝟙 X := by
  refine left_inv_eq_right_inv (M := Conv X X) (a := 𝒮[X]) h ?_
  change Δ[X] ≫ 𝒮[X] ▷ X ≫ X ◁ 𝟙 X ≫ μ[X] = ε[X] ≫ η[X]
  simp

/-- A winding, a map of the free factor and the action make one map of the free factor. -/
theorem wind_act_left {a : X ⊗ Y ⟶ Y} (ha : IsModule a) (u : 𝟙_ C ⟶ X ⊗ X) (k : X ⟶ X) :
    wind u a ≫ k ▷ Y ≫ a =
      ((ρ_ X).inv ≫ X ◁ u ≫ (α_ X X X).inv ≫ (μ[X] ≫ k) ▷ X ≫ μ[X]) ▷ Y ≫ a := by
  simp only [wind, coact]
  calc _ = 𝟙 _ ⊗≫ X ◁ u ▷ Y ⊗≫ ((X ⊗ X) ◁ a ≫ (μ[X] ≫ k) ▷ Y) ≫ a := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ u ▷ Y ⊗≫ (μ[X] ≫ k) ▷ (X ⊗ Y) ⊗≫ (X ◁ a ≫ a) := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [show X ◁ a ≫ a = (α_ X X Y).inv ≫ μ[X] ▷ Y ≫ a by
          rw [ha.mul_act, Iso.inv_hom_id_assoc]]
        monoidal

/-- A winding around the algebra, a map of the algebra and the product make one map of it. -/
theorem wind_mul_right (u : 𝟙_ C ⟶ X ⊗ X) (k : X ⟶ X) :
    wind u μ[X] ≫ X ◁ k ≫ μ[X] = X ◁ (coact u μ[X] ≫ X ◁ k ≫ μ[X]) ≫ μ[X] := by
  simp only [wind]
  calc _ = 𝟙 _ ⊗≫ X ◁ coact u μ[X] ⊗≫ (μ[X] ▷ X ≫ X ◁ k) ⊗≫ μ[X] := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ coact u μ[X] ⊗≫ X ◁ X ◁ k ⊗≫ (μ[X] ▷ X ≫ μ[X]) := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.mul_assoc]
        monoidal

/-- The product through the antipode on the second factor, turned. -/
theorem antipode_braiding_mul :
    X ◁ 𝒮[X] ≫ (β_ X X).hom ≫ μ[X] = (β_ X X).hom ≫ 𝒮[X] ▷ X ≫ μ[X] := by
  rw [BraidedCategory.braiding_naturality_right_assoc]

/-- A chord whose left end moves one position to the right. -/
theorem relabel_fst {i q : ℕ} (h : q ≠ i) (h' : q ≠ i + 1) : relabel i (i, q) = (i + 1, q) := by
  simp [relabel, Equiv.swap_apply_of_ne_of_ne h h']

/-- A chord whose right end moves one position to the right. -/
theorem relabel_snd {i p : ℕ} (h : p ≠ i) (h' : p ≠ i + 1) : relabel i (p, i) = (p, i + 1) := by
  simp [relabel, Equiv.swap_apply_of_ne_of_ne h h']

namespace RibbonData

variable (K : RibbonData X)

/-- The ribbon morphism commutes with the inverse antipode. -/
theorem ribbon_antiInv : K.ribbon.hom ≫ K.antiInv = K.antiInv ≫ K.ribbon.hom := by
  calc _ = K.antiInv ≫ (𝒮[X] ≫ K.ribbon.hom) ≫ K.antiInv := by simp
    _ = _ := by
        rw [← K.ribbon_antipode]
        simp

/-- The inverse ribbon morphism commutes with the inverse antipode. -/
theorem ribbonInv_antiInv : K.ribbon.inv ≫ K.antiInv = K.antiInv ≫ K.ribbon.inv := by
  rw [Iso.inv_comp_eq, reassoc_of% K.ribbon_antiInv, Iso.hom_inv_id, Category.comp_id]

/-- Two ribbon morphisms before a product go after it. -/
theorem tensor_ribbon_mul :
    (K.ribbon.hom ⊗ₘ K.ribbon.hom) ≫ μ[X] = μ[X] ≫ K.ribbon.hom ≫ K.ribbon.hom := by
  rw [tensorHom_def, Category.assoc, K.mul_ribbon, reassoc_of% K.ribbon_mul]

/-- The inverse of the twisted cocommutativity. -/
theorem comul_braidingInv_eq : Δ[X] ≫ (β_ X X).inv =
    K.ribbon.inv ≫ Δ[X] ≫ (K.ribbon.hom ⊗ₘ K.ribbon.hom) ≫ wind K.wInv μ[X] := by
  rw [← reassoc_of% K.comul_braidingInv_wind, wind_wind IsModule.mul, K.w_wInv,
    wind_one IsModule.mul, Category.comp_id]

/-- The inverse antipode is a left inverse for the turned coproduct. -/
theorem comul_antiInv_mul_left :
    Δ[X] ≫ (β_ X X).inv ≫ K.antiInv ▷ X ≫ μ[X] = ε[X] ≫ η[X] := by
  have h := congrArg (· ≫ K.antiInv) (HopfObj.antipode_left X)
  simp only [Category.assoc, K.mul_antiInv, Integrals.one_antiInv] at h
  rw [BraidedCategory.braiding_inv_naturality_left_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, K.antipode_antiInv, Category.id_comp, tensorHom_id] at h
  exact h

/-- The inverse copairing wound around a factor and multiplied through the inverse antipode. -/
theorem wInv_antiInv_left :
    (ρ_ X).inv ≫ X ◁ K.wInv ≫ (α_ X X X).inv ≫ (μ[X] ≫ K.antiInv) ▷ X ≫ μ[X] =
      K.ribbon.inv ≫ 𝒮[X] ≫ K.ribbon.inv := by
  set T := (ρ_ X).inv ≫ X ◁ K.wInv ≫ (α_ X X X).inv ≫ (μ[X] ≫ K.antiInv) ▷ X ≫ μ[X]
  have h := K.comul_antiInv_mul_left
  rw [reassoc_of% K.comul_braidingInv_eq, wind_act_left IsModule.mul] at h
  have e : (K.ribbon.hom ⊗ₘ K.ribbon.hom) ≫ T ▷ X ≫ μ[X] =
      (K.ribbon.hom ≫ T ≫ K.ribbon.hom) ▷ X ≫ μ[X] := by
    rw [← tensorHom_id T, tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_def,
      Category.assoc, K.mul_ribbon, ← K.ribbon_mul, ← comp_whiskerRight_assoc, Category.assoc]
  rw [e, Iso.inv_comp_eq, reassoc_of% K.ribbon_counit] at h
  rw [← eq_antipode_of_left h]
  simp

/-- The inverse copairing acting on the algebra and multiplied through the inverse antipode. -/
theorem wInv_antiInv_right : coact K.wInv μ[X] ≫ X ◁ K.antiInv ≫ μ[X] =
    K.ribbon.inv ≫ 𝒮[X] ≫ K.ribbon.inv := by
  set T := coact K.wInv μ[X] ≫ X ◁ K.antiInv ≫ μ[X]
  have h := K.comul_antiInv_mul
  rw [reassoc_of% K.comul_braidingInv_eq, wind_mul_right] at h
  have e : (K.ribbon.hom ⊗ₘ K.ribbon.hom) ≫ X ◁ T ≫ μ[X] =
      X ◁ (K.ribbon.hom ≫ T ≫ K.ribbon.hom) ≫ μ[X] := by
    rw [← id_tensorHom X T, tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_def',
      Category.assoc, K.ribbon_mul, ← K.mul_ribbon, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc]
  rw [e, Iso.inv_comp_eq, reassoc_of% K.ribbon_counit] at h
  rw [← eq_antipode_of_right h]
  simp

/-- The copairing wound around a factor and multiplied through the antipode. -/
theorem w_antipode_left :
    (ρ_ X).inv ≫ X ◁ K.w ≫ (α_ X X X).inv ≫ (μ[X] ≫ 𝒮[X]) ▷ X ≫ μ[X] =
      K.antiInv ≫ K.ribbon.hom ≫ K.ribbon.hom := by
  set T := (ρ_ X).inv ≫ X ◁ K.w ≫ (α_ X X X).inv ≫ (μ[X] ≫ 𝒮[X]) ▷ X ≫ μ[X]
  have h : Δ[X] ≫ (β_ X X).inv ≫ T ▷ X ≫ μ[X] = ε[X] ≫ η[X] ≫ K.ribbon.hom ≫ K.ribbon.hom := by
    rw [← wind_act_left IsModule.mul, reassoc_of% K.comul_braidingInv_wind, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, K.ribbon_antipode, Category.comp_id,
      show (𝒮[X] ≫ K.ribbon.hom ⊗ₘ K.ribbon.hom) =
        𝒮[X] ▷ X ≫ (K.ribbon.hom ⊗ₘ K.ribbon.hom) by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp],
      Category.assoc, K.tensor_ribbon_mul, HopfObj.antipode_left_assoc, Iso.inv_comp_eq,
      reassoc_of% K.ribbon_counit]
  have h' := congrArg (𝒮[X] ≫ ·) h
  simp only [HopfObj.antipode_counit_assoc] at h'
  rw [reassoc_of% (HopfObj.antipode_comul X), BraidedCategory.braiding_inv_naturality_assoc,
    Iso.hom_inv_id_assoc, tensorHom_def, Category.assoc, whisker_exchange_assoc,
    ← comp_whiskerRight_assoc] at h'
  have g : 𝒮[X] ≫ T ≫ K.ribbon.inv ≫ K.ribbon.inv = 𝟙 X := by
    refine eq_id_of_antipode ?_
    have e : (K.ribbon.inv ≫ K.ribbon.inv) ▷ X ≫ X ◁ 𝒮[X] ≫ μ[X] =
        X ◁ 𝒮[X] ≫ μ[X] ≫ K.ribbon.inv ≫ K.ribbon.inv := by
      rw [← whisker_exchange_assoc, comp_whiskerRight, Category.assoc, K.ribbonInv_mul,
        reassoc_of% K.ribbonInv_mul]
    rw [← Category.assoc 𝒮[X], comp_whiskerRight, Category.assoc, e, reassoc_of% h']
    simp
  calc T = K.antiInv ≫ (𝒮[X] ≫ T ≫ K.ribbon.inv ≫ K.ribbon.inv) ≫ K.ribbon.hom ≫ K.ribbon.hom :=
      by simp
    _ = _ := by rw [g, Category.id_comp]

/-- The unit is neutral on the left. -/
theorem unit_merge {i : ℕ} {c : Chord} (h : IsPair (i, i + 1) c) (hc : Has c (i + 2)) :
    (λ_ X).inv ≫ η[X] ▷ X ≫ K.mergeMap (i + 1) (i, i + 1) c = 𝟙 X := by
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨la, lc, d₁, d₂, d₃, d₄⟩ := h
  simp only [Has] at *
  rcases hc with rfl | rfl
  · simp [mergeMap]
  · simp [mergeMap, IsModule.right.one_act, show c₁ ≠ i + 2 by omega, show ¬ i < c₁ by omega]

/-- The unit is neutral on the right. -/
theorem merge_unit {i : ℕ} {c : Chord} (h : IsPair c (i + 1, i + 2)) (hc : Has c i) :
    (ρ_ X).inv ≫ X ◁ η[X] ≫ K.mergeMap i c (i + 1, i + 2) = 𝟙 X := by
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨lc, la, d₁, d₂, d₃, d₄⟩ := h
  simp only [Has] at *
  rcases hc with rfl | rfl
  · simp only [mergeMap, if_true, show ¬ c₂ < c₁ + 2 by omega, if_false, antipode_braiding_mul]
    rw [BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right,
      ← comp_whiskerRight_assoc, HopfObj.one_antipode, MonObj.one_mul]
    simp
  · simp [mergeMap, show c₁ ≠ c₂ by omega]

/-- The two kinks agree. -/
theorem kink {i : ℕ} {c : Chord} (h : IsPair c (i, i + 2)) (hc : Has c (i + 1)) :
    (ρ_ X).inv ≫ X ◁ η[X] ≫ K.mergeMap (i + 1) c (i, i + 2) =
      (λ_ X).inv ≫ η[X] ▷ X ≫ K.mergeMap i (i, i + 2) c := by
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨lc, la, d₁, d₂, d₃, d₄⟩ := h
  simp only [Has] at *
  rcases hc with rfl | rfl
  · simp [mergeMap, show i ≠ i + 1 + 1 by omega, show i + 2 < c₂ by omega,
      ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right_assoc,
      braiding_tensorUnit_right]
  · simp [mergeMap, show i ≠ i + 1 + 1 by omega, show c₁ ≠ i + 1 by omega,
      show c₁ < i by omega, ← MonoidalCategory.whiskerLeft_comp_assoc,
      BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left]

/-- The closed integral element. -/
theorem integral_close : K.Lam ≫ K.lam = 𝟙 (𝟙_ C) :=
  K.Lam_lam

/-- The integral element absorbs a joined chord. -/
theorem integral_absorb (i : ℕ) :
    (λ_ X).inv ≫ K.Lam ▷ X ≫ K.mergeMap (i + 2) (i + 1, i + 2) (i, i + 3) = ε[X] ≫ K.Lam := by
  simp only [mergeMap, show ¬ i + 1 = i + 2 by omega, show ¬ i = i + 2 + 1 by omega,
    show ¬ i + 1 < i by omega, if_false, rightAct]
  rw [BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left,
    ← MonoidalCategory.whiskerLeft_comp_assoc, K.Lam_antipode, ← K.mul_Lam]
  simp

/-- The integral element turns around. -/
theorem integral_turn (i : ℕ) :
    η[X] ≫ (ρ_ X).inv ≫ X ◁ K.Lam ≫ K.mergeMap i (i, i + 3) (i + 1, i + 2) = K.Lam := by
  simp only [mergeMap, if_true, show ¬ i + 3 < i + 2 by omega, if_false, antipode_braiding_mul]
  rw [BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right,
    ← comp_whiskerRight_assoc, K.Lam_antipode]
  simp [K.Lam_mul]

/-- A maximum slides over the right chord it joins. -/
theorem slide_right_over {i : ℕ} {a : Chord} (h : IsPair a (i + 1, i + 2)) (ha : Has a i) :
    X ◁ K.flipMap true ≫ K.mergeMap (i + 1) (relabel i a) (i, i + 2) =
      K.mergeMap i a (i + 1, i + 2) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨la, lb, d₁, d₂, d₃, d₄⟩ := h
  simp only [Has] at *
  rcases ha with rfl | rfl
  · have r : relabel a₁ (a₁, a₂) = (a₁ + 1, a₂) := relabel_fst (by omega) (by omega)
    rw [r]
    simp only [mergeMap, flipMap, cond_true, if_true, show ¬ a₁ = a₁ + 1 + 1 by omega,
      if_false, show ¬ a₂ < a₁ + 2 by omega]
    rw [MonoidalCategory.whiskerLeft_comp_assoc,
      BraidedCategory.braiding_naturality_right_assoc X K.ribbon.inv, reassoc_of% K.ribbonInv_mul]
    simp
  · have r : relabel a₂ (a₁, a₂) = (a₁, a₂ + 1) := relabel_snd (by omega) (by omega)
    rw [r]
    simp only [mergeMap, flipMap, cond_true, if_true, show ¬ a₁ = a₂ + 1 by omega, if_false,
      show ¬ a₁ = a₂ by omega, show ¬ a₂ = a₂ + 1 + 1 by omega, show a₁ < a₂ by omega]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, K.ribbonInv_antiInv,
      K.antipode_antiInv_assoc, reassoc_of% K.mul_ribbonInv]
    simp

/-- A maximum slides under the right chord it joins. -/
theorem slide_right_under {i : ℕ} {a : Chord} (h : IsPair a (i + 1, i + 2)) (ha : Has a i) :
    X ◁ K.flipMap false ≫ K.exch a (i + 1, i + 2) ≫ K.exch (i, i + 2) (relabel i a) ≫
      K.mergeMap (i + 1) (relabel i a) (i, i + 2) = K.mergeMap i a (i + 1, i + 2) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨la, lb, d₁, d₂, d₃, d₄⟩ := h
  simp only [Has] at *
  rcases ha with rfl | rfl
  · have r : relabel a₁ (a₁, a₂) = (a₁ + 1, a₂) := relabel_fst (by omega) (by omega)
    rw [r, exch, exch, K.swap_of_gt (show a₁ < a₁ + 1 by omega),
      K.swap_of_gt (show a₁ < a₁ + 1 by omega),
      prefixAct_both (p := a₂) (by simp only; omega) (by simp only; omega),
      prefixAct_left (p := a₁ + 2) (by simp) (by simp only; omega)]
    simp only [mergeMap, flipMap, cond_false, if_true, show ¬ a₁ = a₁ + 1 + 1 by omega, if_false,
      show ¬ a₂ < a₁ + 2 by omega, Category.assoc, Iso.inv_hom_id_assoc]
    rw [BraidedCategory.braiding_naturality_right_assoc, antipode_braiding_mul,
      reassoc_of% K.cross_adjoint_cross]
    congr 1
    have e : elemAct K.w μ[X] μ[X] = 𝒮[X] ▷ X ≫ wind K.wInv μ[X] ≫ K.antiInv ▷ X := by
      rw [← Category.assoc, K.wInv_eq, ← elemAct_antipode, Category.assoc, ← comp_whiskerRight,
        K.antipode_antiInv, id_whiskerRight, Category.comp_id]
    simp only [e, Category.assoc]
    rw [reassoc_of% (wind_act_left IsModule.mul K.wInv K.antiInv), K.wInv_antiInv_left,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← K.ribbon_mul,
      ← comp_whiskerRight_assoc]
    simp
  · have r : relabel a₂ (a₁, a₂) = (a₁, a₂ + 1) := relabel_snd (by omega) (by omega)
    rw [r, exch, exch, K.swap_of_gt (show a₁ < a₂ + 1 by omega),
      K.swap_of_lt (by constructor <;> simp [ChordApart] <;> omega) (show a₁ < a₂ by omega),
      prefixAct_none (p := a₂) (by simp), K.cross_trivial,
      prefixAct_left (p := a₂ + 1) (by simp) (by simp)]
    simp only [mergeMap, flipMap, cond_false, if_true, show ¬ a₁ = a₂ + 1 by omega, if_false,
      show ¬ a₁ = a₂ by omega, show ¬ a₂ = a₂ + 1 + 1 by omega, show a₁ < a₂ by omega,
      crossInv, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% (wind_mul_right K.wInv K.antiInv), K.wInv_antiInv_right, ← K.mul_ribbon,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% K.ribbon_antiInv, Iso.hom_inv_id_assoc, K.antiInv_antipode,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A maximum slides over the left chord it joins. -/
theorem slide_left_over {i : ℕ} {b : Chord} (h : IsPair (i, i + 2) b) (hb : Has b (i + 1)) :
    K.exch (i, i + 2) b ≫ X ◁ K.flipMap true ≫ K.exch (relabel (i + 1) b) (i, i + 1) ≫
      K.mergeMap (i + 1) (i, i + 1) (relabel (i + 1) b) = K.mergeMap i (i, i + 2) b := by
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨la, lb, d₁, d₂, d₃, d₄⟩ := h
  simp only [Has] at *
  rcases hb with rfl | rfl
  · have r : relabel (i + 1) (i + 1, b₂) = (i + 2, b₂) := relabel_fst (by omega) (by omega)
    rw [r, exch, exch, K.swap_of_gt (show i < i + 1 by omega),
      K.swap_of_lt (by constructor <;> simp [ChordApart] <;> omega) (show i < i + 2 by omega),
      prefixAct_left (p := i + 2) (by simp) (by simp only; omega),
      prefixAct_none (p := i + 1) (by simp), K.crossInv_trivial]
    simp only [mergeMap, flipMap, cond_true, if_true, show ¬ i = i + 1 by omega, if_false,
      show i + 2 < b₂ by omega, cross, Category.assoc, Iso.hom_inv_id_assoc]
    rw [BraidedCategory.braiding_naturality_right_assoc, Iso.inv_hom_id_assoc,
      comp_whiskerRight_assoc, K.ribbonInv_mul,
      reassoc_of% (wind_act_left IsModule.mul K.w 𝒮[X]), K.w_antipode_left,
      ← K.ribbonInv_mul, ← K.ribbon_mul, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    simp
  · have r : relabel (i + 1) (b₁, i + 1) = (b₁, i + 2) := relabel_snd (by omega) (by omega)
    rw [r, exch, exch, K.swap_of_lt ⟨lb, la, d₁.symm, d₃.symm, d₂.symm, d₄.symm⟩
        (show b₁ < i by omega),
      K.swap_of_gt (show b₁ < i by omega),
      prefixAct_left (p := i + 1) (by simp) (by simp),
      prefixAct_both (p := i + 2) (by simp) (by simp)]
    have hg : IsLinear (adjointAct X) (adjointAct X) (K.flipMap true) := K.flipMap_linear true
    have hc : K.crossInv μ[X] ≫ K.cross (adjointAct X) =
        K.cross (rightAct X) ≫ (β_ X X).hom := by
      rw [K.cross_rightAct, K.cross_adjoint, K.rightMul_cross,
        reassoc_of% (K.crossInv_cross IsModule.mul)]
    simp only [mergeMap, if_true, show ¬ i = i + 1 by omega, if_false, show ¬ b₁ = i + 1 by omega,
      show ¬ b₁ = i + 1 + 1 by omega, show ¬ i < b₁ by omega, Category.assoc]
    rw [BraidedCategory.braiding_naturality_right_assoc, Iso.inv_hom_id_assoc,
      reassoc_of% (K.cross_natural hg), reassoc_of% hc]
    simp only [cross, Category.assoc, Iso.hom_inv_id_assoc]
    have hR : wind K.w (rightAct X) ≫ K.flipMap true ▷ X ≫ rightAct X =
        (K.antiInv ≫ K.ribbon.hom) ▷ X ≫ rightAct X := by
      rw [wind_act_left IsModule.right]
      congr 2
      simp only [flipMap, cond_true, comp_whiskerRight, Category.assoc, K.ribbonInv_mul]
      rw [← comp_whiskerRight_assoc, reassoc_of% K.w_antipode_left]
      simp
    rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id_assoc, hR,
      rightAct, BraidedCategory.braiding_naturality_left_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, K.ribbon_antipode,
      K.antiInv_antipode_assoc, K.mul_ribbon]

/-- A maximum slides under the left chord it joins. -/
theorem slide_left_under {i : ℕ} {b : Chord} (h : IsPair (i, i + 2) b) (hb : Has b (i + 1)) :
    K.flipMap false ▷ X ≫ K.mergeMap (i + 1) (i, i + 1) (relabel (i + 1) b) =
      K.mergeMap i (i, i + 2) b := by
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨la, lb, d₁, d₂, d₃, d₄⟩ := h
  simp only [Has] at *
  rcases hb with rfl | rfl
  · have r : relabel (i + 1) (i + 1, b₂) = (i + 2, b₂) := relabel_fst (by omega) (by omega)
    simp only [r, mergeMap, flipMap, cond_false, if_true, show ¬ i = i + 1 by omega, if_false,
      show i + 2 < b₂ by omega]
    rw [K.ribbon_antiInv, comp_whiskerRight_assoc, K.ribbon_mul]
  · have r : relabel (i + 1) (b₁, i + 1) = (b₁, i + 2) := relabel_snd (by omega) (by omega)
    simp only [r, mergeMap, flipMap, cond_false, if_true, show ¬ i = i + 1 by omega, if_false,
      show ¬ b₁ = i + 1 by omega, show ¬ b₁ = i + 1 + 1 by omega, show ¬ i < b₁ by omega, rightAct]
    rw [BraidedCategory.braiding_naturality_left_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, K.antiInv_antipode,
      Category.comp_id, K.mul_ribbon]

end RibbonData

end HandleCalculus.FreeBP
