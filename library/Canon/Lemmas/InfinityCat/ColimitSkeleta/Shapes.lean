import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.SliceLifting

/-!
# Slices under colimits of shapes

The fat slice under a diagram turns pushouts of shapes into pullbacks and colimits of shapes into
compatible families with a common vertex.  Restriction is written along a map of shapes commuting with the diagrams.

## Main results

* `InfinityCat.altSlice.restrictTo`: restriction of slices along a map of diagrams.
* `InfinityCat.altSlice.isPullback_restrictTo`: pushouts of shapes.
* `InfinityCat.altSlice.exists_glue`, `InfinityCat.altSlice.glue_ext`: colimits of shapes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.altSlice

variable {K L M C Z : SSet.{u}} {p : K ⟶ C}

/-- Restriction of slices along a map of diagrams. -/
noncomputable def restrictTo (i : L ⟶ K) {p' : L ⟶ C} (h : i ≫ p = p') :
    altSlice p ⟶ altSlice p' :=
  restrict i p ≫ eqToHom (by rw [h])

/-- Restriction along a map of diagrams, on maps given by cylinders. -/
theorem lift_restrictTo (i : L ⟶ K) {p' : L ⟶ C} (h : i ≫ p = p') (G : (K ⊗ Z) ⊗ Δ[1] ⟶ C)
    (v : Z ⟶ C) (h₀ : ι₀ ≫ G = fst K Z ≫ p) (h₁ : ι₁ ≫ G = snd K Z ≫ v) :
    lift G v h₀ h₁ ≫ restrictTo i h = lift ((i ▷ Z) ▷ Δ[1] ≫ G) v
      (by rw [ι₀_comp_assoc, h₀, whiskerRight_fst_assoc, h])
      (by rw [ι₁_comp_assoc, h₁, whiskerRight_snd_assoc]) := by
  subst h
  simp only [restrictTo, eqToHom_refl, Category.comp_id]
  exact lift_restrict i G v h₀ h₁

/-- Restriction keeps the vertex. -/
@[reassoc (attr := simp)]
theorem restrictTo_forget (i : L ⟶ K) {p' : L ⟶ C} (h : i ≫ p = p') :
    restrictTo i h ≫ forget p' = forget p := by
  subst h
  simp only [restrictTo, eqToHom_refl, Category.comp_id]
  exact restrict_forget i p

/-- Restriction along equal maps. -/
theorem restrictTo_congr {i i' : L ⟶ K} (e : i = i') {p' : L ⟶ C} (h : i ≫ p = p') :
    restrictTo i h = restrictTo i' (e ▸ h) := by
  subst e
  rfl

/-- Restrictions compose. -/
@[reassoc]
theorem restrictTo_comp (i : L ⟶ K) (j : M ⟶ L) {p' : L ⟶ C} (h : i ≫ p = p') {p'' : M ⟶ C}
    (h' : j ≫ p' = p'') :
    restrictTo i h ≫ restrictTo j h' =
      restrictTo (j ≫ i) (by rw [Category.assoc, h, h']) := by
  obtain ⟨G, v, h₀, h₁, hG⟩ := exists_lift_eq (𝟙 (altSlice p))
  rw [← Category.id_comp (restrictTo i h ≫ _), ← Category.id_comp (restrictTo (j ≫ i) _), ← hG,
    ← Category.assoc, lift_restrictTo, lift_restrictTo, lift_restrictTo]
  congr 1

/-- Restriction along the identity. -/
theorem restrictTo_id (h : 𝟙 K ≫ p = p) : restrictTo (𝟙 K) h = 𝟙 _ := by
  obtain ⟨G, v, h₀, h₁, hG⟩ := exists_lift_eq (𝟙 (altSlice p))
  rw [← Category.id_comp (restrictTo _ h)]
  conv_rhs => rw [← hG]
  conv_lhs => rw [← hG, lift_restrictTo]
  congr 1

/-- Restriction along an endomorphism equal to the identity. -/
theorem restrictTo_eq_id {i : K ⟶ K} (e : i = 𝟙 K) (h : i ≫ p = p) : restrictTo i h = 𝟙 _ := by
  subst e
  exact restrictTo_id h

/-- Two restrictions compose to the restriction along the composite. -/
theorem restrictTo_comp_eq (i : L ⟶ K) (j : M ⟶ L) {k : M ⟶ K} (e : j ≫ i = k) {p' : L ⟶ C}
    (h : i ≫ p = p') {p'' : M ⟶ C} (h' : j ≫ p' = p'') :
    restrictTo i h ≫ restrictTo j h' =
      restrictTo k (by rw [← e, Category.assoc, h, h']) := by
  subst e
  exact restrictTo_comp i j h h'

/-- Restriction along an isomorphism is one. -/
theorem isIso_restrictTo (i : L ⟶ K) [IsIso i] {p' : L ⟶ C} (h : i ≫ p = p') :
    IsIso (restrictTo i h) := by
  have h' : inv i ≫ p' = p := by rw [← h, IsIso.inv_hom_id_assoc]
  refine ⟨restrictTo (inv i) h', ?_, ?_⟩
  · rw [restrictTo_comp, restrictTo_congr (IsIso.inv_hom_id i), restrictTo_id]
  · rw [restrictTo_comp, restrictTo_congr (IsIso.hom_inv_id i), restrictTo_id]

/-- Restriction along a monomorphism is a left fibration. -/
theorem leftFibrations_restrictTo [Quasicategory C] (i : L ⟶ K) [Mono i] {p' : L ⟶ C}
    (h : i ≫ p = p') : leftFibrations (restrictTo i h) := by
  subst h
  simp only [restrictTo, eqToHom_refl, Category.comp_id]
  exact leftFibrations_restrict i p

/-- The functor that makes cylinders of families of cocones. -/
noncomputable abbrev cylinderFunctor (Z : SSet.{u}) : SSet.{u} ⥤ SSet.{u} :=
  tensorRight Z ⋙ tensorRight (Δ[1] : SSet.{u})

/-- A pushout of shapes gives a pullback of slices. -/
theorem isPullback_restrictTo {A B D : SSet.{u}} {f : B ⟶ A} {g : B ⟶ D} {r : A ⟶ K}
    {b : D ⟶ K} (sq : IsPushout f g r b) {pA : A ⟶ C} (hA : r ≫ p = pA) {pD : D ⟶ C}
    (hD : b ≫ p = pD) {pB : B ⟶ C} (hBA : f ≫ pA = pB) (hBD : g ≫ pD = pB) :
    IsPullback (restrictTo r hA) (restrictTo b hD) (restrictTo f hBA) (restrictTo g hBD) := by
  have w : restrictTo r hA ≫ restrictTo f hBA = restrictTo b hD ≫ restrictTo g hBD := by
    rw [restrictTo_comp, restrictTo_comp, restrictTo_congr sq.w]
  have hext : ∀ {Z : SSet.{u}} (x y : Z ⟶ altSlice p),
      x ≫ restrictTo r hA = y ≫ restrictTo r hA → x ≫ restrictTo b hD = y ≫ restrictTo b hD →
        x = y := fun {Z} x y h₁ h₂ => by
    obtain ⟨G, v, a₀, a₁, rfl⟩ := exists_lift_eq x
    obtain ⟨G', v', b₀, b₁, rfl⟩ := exists_lift_eq y
    simp only [lift_restrictTo] at h₁ h₂
    obtain ⟨hG, rfl⟩ := eq_of_lift_eq h₁
    congr 1
    exact (sq.map (cylinderFunctor Z)).hom_ext hG (eq_of_lift_eq h₂).1
  have hglue : ∀ {Z : SSet.{u}} (x : Z ⟶ altSlice pA) (y : Z ⟶ altSlice pD),
      x ≫ restrictTo f hBA = y ≫ restrictTo g hBD →
        ∃ z, z ≫ restrictTo r hA = x ∧ z ≫ restrictTo b hD = y := fun {Z} x y e => by
    obtain ⟨Ga, v, a₀, a₁, rfl⟩ := exists_lift_eq x
    obtain ⟨Gd, v', d₀, d₁, rfl⟩ := exists_lift_eq y
    simp only [lift_restrictTo] at e
    obtain ⟨hG, rfl⟩ := eq_of_lift_eq e
    have sqF := sq.map (cylinderFunctor Z)
    let G : (K ⊗ Z) ⊗ Δ[1] ⟶ C := sqF.desc Ga Gd hG
    have hr : (r ▷ Z) ▷ Δ[1] ≫ G = Ga := sqF.inl_desc _ _ _
    have hb : (b ▷ Z) ▷ Δ[1] ≫ G = Gd := sqF.inr_desc _ _ _
    have h₀ : ι₀ ≫ G = fst K Z ≫ p := (sq.map (tensorRight Z)).hom_ext
      (by
        change (r ▷ Z) ≫ ι₀ ≫ G = (r ▷ Z) ≫ _
        rw [← ι₀_comp_assoc, hr, a₀, whiskerRight_fst_assoc, hA])
      (by
        change (b ▷ Z) ≫ ι₀ ≫ G = (b ▷ Z) ≫ _
        rw [← ι₀_comp_assoc, hb, d₀, whiskerRight_fst_assoc, hD])
    have h₁ : ι₁ ≫ G = snd K Z ≫ v := (sq.map (tensorRight Z)).hom_ext
      (by
        change (r ▷ Z) ≫ ι₁ ≫ G = (r ▷ Z) ≫ _
        rw [← ι₁_comp_assoc, hr, a₁, whiskerRight_snd_assoc])
      (by
        change (b ▷ Z) ≫ ι₁ ≫ G = (b ▷ Z) ≫ _
        rw [← ι₁_comp_assoc, hb, d₁, whiskerRight_snd_assoc])
    refine ⟨lift G v h₀ h₁, ?_, ?_⟩
    · rw [lift_restrictTo]
      congr 1
    · rw [lift_restrictTo]
      congr 1
  exact ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => (hglue s.fst s.snd s.condition).choose)
    (fun s => (hglue s.fst s.snd s.condition).choose_spec.1)
    (fun s => (hglue s.fst s.snd s.condition).choose_spec.2)
    (fun s m h₁ h₂ => hext _ _ (h₁.trans (hglue s.fst s.snd s.condition).choose_spec.1.symm)
      (h₂.trans (hglue s.fst s.snd s.condition).choose_spec.2.symm))⟩⟩

section Colimit

universe w₁ w₂

variable {J : Type w₁} [Category.{w₂} J] {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
  (q : c.pt ⟶ C)

include hc in
/-- Two cylinders on a colimit of shapes are equal if they agree on every stage. -/
theorem cylinder_hom_ext
    {G G' : (c.pt ⊗ Z) ⊗ Δ[1] ⟶ C}
    (h : ∀ j, (c.ι.app j ▷ Z) ▷ Δ[1] ≫ G = (c.ι.app j ▷ Z) ▷ Δ[1] ≫ G') : G = G' :=
  (isColimitOfPreserves (cylinderFunctor Z) hc).hom_ext h

include hc in
/-- A compatible family of cocones with one vertex on the stages is a cocone on the colimit. -/
theorem exists_glue (v : Z ⟶ C)
    (a : ∀ j, Z ⟶ altSlice (c.ι.app j ≫ q)) (hv : ∀ j, a j ≫ forget _ = v)
    (h : ∀ ⦃i j⦄ (f : i ⟶ j), a j ≫ restrictTo (F.map f) (c.w_assoc f q) = a i) :
    ∃ g : Z ⟶ altSlice q, g ≫ forget q = v ∧
      ∀ j, g ≫ restrictTo (c.ι.app j) rfl = a j := by
  choose G v' h₀ h₁ hG using fun j => exists_lift_eq (a j)
  have hv' : ∀ j, v' j = v := fun j => by rw [← hv j, ← hG j, lift_forget']
  have hw : ∀ ⦃i j⦄ (f : i ⟶ j), (F.map f ▷ Z) ▷ Δ[1] ≫ G j = G i := fun i j f => by
    have e := h f
    rw [← hG j, ← hG i, lift_restrictTo] at e
    exact (eq_of_lift_eq e).1
  let D : Cocone (F ⋙ cylinderFunctor Z) :=
    ⟨C, { app := G
          naturality := fun i j f => (hw f).trans (Category.comp_id _).symm }⟩
  have hcyl := isColimitOfPreserves (cylinderFunctor Z) hc
  let g : (c.pt ⊗ Z) ⊗ Δ[1] ⟶ C := hcyl.desc D
  have hg : ∀ j, (c.ι.app j ▷ Z) ▷ Δ[1] ≫ g = G j := hcyl.fac D
  have e₀ : ι₀ ≫ g = fst c.pt Z ≫ q :=
    (isColimitOfPreserves (tensorRight Z) hc).hom_ext fun j => by
      change (c.ι.app j ▷ Z) ≫ ι₀ ≫ g = (c.ι.app j ▷ Z) ≫ _
      rw [← ι₀_comp_assoc, hg, h₀]
      exact (whiskerRight_fst_assoc _ _ _).symm
  have e₁ : ι₁ ≫ g = snd c.pt Z ≫ v :=
    (isColimitOfPreserves (tensorRight Z) hc).hom_ext fun j => by
      change (c.ι.app j ▷ Z) ≫ ι₁ ≫ g = (c.ι.app j ▷ Z) ≫ _
      rw [← ι₁_comp_assoc, hg, h₁, hv']
      exact (whiskerRight_snd_assoc _ _ _).symm
  refine ⟨lift g v e₀ e₁, lift_forget' _ _ _ _, fun j => ?_⟩
  rw [lift_restrictTo, ← hG j]
  congr 1
  · exact hg j
  · exact (hv' j).symm

include hc in
/-- A cocone on a colimit is determined by its vertex and its restrictions to the stages. -/
theorem glue_ext (f f' : Z ⟶ altSlice q)
    (hv : f ≫ forget q = f' ≫ forget q)
    (h : ∀ j, f ≫ restrictTo (c.ι.app j) rfl = f' ≫ restrictTo (c.ι.app j) rfl) : f = f' := by
  obtain ⟨G, v, a₀, a₁, rfl⟩ := exists_lift_eq f
  obtain ⟨G', v', b₀, b₁, rfl⟩ := exists_lift_eq f'
  rw [lift_forget', lift_forget'] at hv
  congr 1
  refine cylinder_hom_ext hc fun j => ?_
  have e := h j
  rw [lift_restrictTo, lift_restrictTo] at e
  exact (eq_of_lift_eq e).1

end Colimit

end InfinityCat.altSlice
