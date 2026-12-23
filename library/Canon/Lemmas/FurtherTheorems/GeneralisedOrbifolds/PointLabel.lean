/-
The labels of the points of a foam with a graph of bimodules with crossings.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.UnitObject
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleSlide
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualTau
import Canon.Lemmas.FurtherNotions.OrbifoldMoves
import Canon.FurtherTheorems.GeneralisedOrbifolds.PointLabel

/-!
# The labels of points

A strand of the unit colour beside a line, and a coupon that is an identity of such strands, change
nothing: the label of a point without strands is `α` or `ᾱ`.  A coupon that fits at the point of a
tetrahedron has exactly one label there.

* `FurtherTheorems.GeneralisedOrbifolds.isPointLabel_none`: the label without strands.
* `FurtherTheorems.GeneralisedOrbifolds.existsUnique_isPointLabel`: existence and uniqueness.
-/

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum

/-- Maps of strands that pass the crossings pass the whole point. -/
theorem crossing_conj {C : Type*} [Category* C] [MonoidalCategory C] {P Q P' Q' R S R' S' T : C}
    {τ : T ⊗ Q ⟶ Q ⊗ T} {a : T ⊗ T ⟶ T ⊗ T} {τ' : Q' ⊗ T ⟶ T ⊗ Q'}
    {g : P ⊗ Q ⟶ P' ⊗ Q'} {σ : T ⊗ S ⟶ S ⊗ T} {σ' : S' ⊗ T ⟶ T ⊗ S'}
    {h : R ⊗ S ⟶ R' ⊗ S'} {p : P ⟶ R} {q : Q ⟶ S} {p' : P' ⟶ R'} {q' : Q' ⟶ S'}
    (h1 : T ◁ q ≫ σ = τ ≫ q ▷ T) (h2 : (p ⊗ₘ q) ≫ h = g ≫ (p' ⊗ₘ q'))
    (h3 : q' ▷ T ≫ σ' = τ' ≫ T ◁ q') :
    (p ▷ T ⊗ₘ q ▷ T) ≫ crossing σ a σ' h = crossing τ a τ' g ≫ (p' ▷ T ⊗ₘ q' ▷ T) := by
  simp only [crossing, MonoidalCategory.tensorHom_def] at h2 ⊢
  calc
    _ = 𝟙 _ ⊗≫ p ▷ (T ⊗ (Q ⊗ T)) ⊗≫ R ◁ (T ◁ q ≫ σ) ▷ T ⊗≫ h ▷ (T ⊗ T) ⊗≫ (R' ⊗ S') ◁ a ⊗≫
          R' ◁ σ' ▷ T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (p ▷ (T ⊗ Q) ≫ R ◁ τ) ▷ T ⊗≫ R ◁ q ▷ (T ⊗ T) ⊗≫ h ▷ (T ⊗ T) ⊗≫
          (R' ⊗ S') ◁ a ⊗≫ R' ◁ σ' ▷ T ⊗≫ 𝟙 _ := by rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ τ ▷ T ⊗≫ ((p ▷ Q ≫ R ◁ q) ≫ h) ▷ (T ⊗ T) ⊗≫
          (R' ⊗ S') ◁ a ⊗≫ R' ◁ σ' ▷ T ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ τ ▷ T ⊗≫ g ▷ (T ⊗ T) ⊗≫ ((p' ▷ Q' ≫ R' ◁ q') ▷ (T ⊗ T) ≫
          (R' ⊗ S') ◁ a) ⊗≫ R' ◁ σ' ▷ T ⊗≫ 𝟙 _ := by rw [h2]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ τ ▷ T ⊗≫ g ▷ (T ⊗ T) ⊗≫ (P' ⊗ Q') ◁ a ⊗≫ p' ▷ (Q' ⊗ T ⊗ T) ⊗≫
          R' ◁ (q' ▷ T ≫ σ') ▷ T ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ τ ▷ T ⊗≫ g ▷ (T ⊗ T) ⊗≫ (P' ⊗ Q') ◁ a ⊗≫ (p' ▷ (Q' ⊗ T) ≫
          R' ◁ τ') ▷ T ⊗≫ R' ◁ T ◁ q' ▷ T ⊗≫ 𝟙 _ := by rw [h3]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

section Datum

variable (D : SpecialOrbifoldDatum k θ)

/-- The crossing back of `A`, with `ψ` before it. -/
theorem whiskerLeft_psi_unitTauBar (i : Fin 2) : D.T ◁ D.psi.hom ≫ D.unitTauBar i =
    (D.actAt i ≫ coLeft D.bimodule.actLeft) ≫ D.psi.inv ▷ D.T := by
  rw [unitTauBar_eq_psi, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp

/-- The crossing of `A`, with `ψ` after it. -/
theorem unitTau_whiskerLeft_psi (i : Fin 2) : D.unitTau i ≫ D.T ◁ D.psi.hom =
    D.psi.inv ▷ D.T ≫ D.bimodule.actLeft ≫ coRight (D.actAt i) := by
  rw [unitTau_eq_psi]
  simp

/-- The square of `ψ` on a line acts on the strand that its coaction gives. -/
theorem coLeft_weightLeft :
    coLeft D.bimodule.actLeft ≫ D.A ◁ D.weightLeft =
      coLeft D.bimodule.actLeft ≫ (D.psi.hom ≫ D.psi.hom) ▷ D.T := by
  have h : coLeft D.bimodule.actLeft ≫ D.A ◁ actLeftBy D.bimodule.actLeft D.psi.hom =
      coLeft D.bimodule.actLeft ≫ D.psi.hom ▷ D.T :=
    D.coLeft_actLeftBy ⟨D.psi_mul_left, D.psi_mul_right⟩
  rw [weightLeft, MonoidalCategory.whiskerLeft_comp, reassoc_of% h, ← whisker_exchange,
    reassoc_of% h, comp_whiskerRight]

/-- A region between a strand `P` and a line, with `ψ²`, closes up. -/
theorem loop_weight {P : C} {r : P ⊗ D.A ⟶ P} :
    P ◁ (coLeft D.bimodule.actLeft ≫ D.psi.inv ▷ D.T) ≫ (α_ _ _ _).inv ≫
      (contraction r μ[D.A] ⊗ₘ D.weightLeft) ≫ (α_ _ _ _).hom ≫
        P ◁ (D.psi.inv ▷ D.T ≫ D.bimodule.actLeft) = contraction r D.bimodule.actLeft := by
  have h1 : coLeft D.bimodule.actLeft ≫ D.psi.inv ▷ D.T ≫ D.A ◁ D.weightLeft =
      coLeft D.bimodule.actLeft ≫ D.psi.hom ▷ D.T := by
    rw [← whisker_exchange, reassoc_of% (coLeft_weightLeft D), ← comp_whiskerRight]
    simp
  have h2 : P ◁ D.psi.hom ≫ contraction r μ[D.A] ≫ P ◁ D.psi.inv = contraction r μ[D.A] := by
    have h := contraction_natural (r := r) (l := μ[D.A]) (r' := r) (l' := μ[D.A])
      (f := 𝟙 P) (g := D.psi.hom) (by simp) D.psi_mul_left.symm
    rw [id_tensorHom] at h
    rw [reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp]
    simp
  have h3 := whiskerLeft_contraction (A := D.A) (r := r) (l := μ[D.A]) (L := D.T)
    (f := D.bimodule.actLeft) (l' := D.bimodule.actLeft) D.bimodule.mul_actLeft
  have h4 := coLeft_act D.comul_mul D.bimodule.one_actLeft D.bimodule.mul_actLeft
  calc
    _ = 𝟙 _ ⊗≫ P ◁ (coLeft D.bimodule.actLeft ≫ D.psi.inv ▷ D.T ≫ D.A ◁ D.weightLeft) ⊗≫
          (contraction r μ[D.A] ≫ P ◁ D.psi.inv) ▷ D.T ⊗≫ P ◁ D.bimodule.actLeft := by
      rw [tensorHom_def']
      monoidal
    _ = 𝟙 _ ⊗≫ P ◁ coLeft D.bimodule.actLeft ⊗≫
          (P ◁ D.psi.hom ≫ contraction r μ[D.A] ≫ P ◁ D.psi.inv) ▷ D.T ⊗≫
            P ◁ D.bimodule.actLeft := by
      rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ coLeft D.bimodule.actLeft ⊗≫
          (contraction r μ[D.A] ▷ D.T ≫ (α_ _ _ _).hom ≫ P ◁ D.bimodule.actLeft) := by
      rw [h2]; monoidal
    _ = P ◁ (coLeft D.bimodule.actLeft ≫ D.bimodule.actLeft) ≫
          contraction r D.bimodule.actLeft := by
      rw [h3]; monoidal
    _ = _ := by rw [h4]; simp

/-- Strands `A` laid beside the lines, whose coupon is their identity, change nothing. -/
theorem crossing_unit (a : D.T ⊗ D.T ⟶ D.T ⊗ D.T) (i j : Fin 2)
    (h1 : contraction (D.actAt i) D.bimodule.actLeft ≫ a = a)
    (h2 : a ≫ contraction (D.actAt j) D.bimodule.actLeft = a)
    (h3 : actFirstLeft D.bimodule.actLeft D.T ≫ a = D.A ◁ a ≫ actFirstLeft D.bimodule.actLeft D.T) :
    (coLeft D.bimodule.actLeft ⊗ₘ coLeft D.bimodule.actLeft) ≫
        crossing (D.T ◁ D.psi.hom ≫ D.unitTauBar i) (D.weightLeft ▷ D.T ≫ a)
          (D.unitTau j ≫ D.T ◁ D.psi.hom) (contraction μ[D.A] μ[D.A]) =
      a ≫ (coLeft D.bimodule.actLeft ⊗ₘ coLeft D.bimodule.actLeft) := by
  have hK : coLeft D.bimodule.actLeft ▷ D.T ≫ (α_ _ _ _).hom ≫
        D.A ◁ contraction (D.actAt i) D.bimodule.actLeft =
      contraction (D.actAt i) D.bimodule.actLeft ≫ coLeft D.bimodule.actLeft ▷ D.T ≫
        (α_ _ _ _).hom := by
    have h := coLeft_natural (l := actFirstLeft D.bimodule.actLeft D.T)
      (l' := actFirstLeft D.bimodule.actLeft D.T)
      (f := contraction (D.actAt i) D.bimodule.actLeft) (by
        have := whiskerRight_contraction (L := D.A) (r := D.actAt i) (r' := D.actAt i)
          (f := D.bimodule.actLeft) (by rw [D.actLeft_actAt i]; simp) D.bimodule.actLeft
        simp only [actFirstLeft, Category.assoc]
        exact this)
    rw [coLeft_actFirstLeft] at h
    simpa using h.symm
  have ha : coLeft D.bimodule.actLeft ▷ D.T ≫ (α_ _ _ _).hom ≫ D.A ◁ a =
      a ≫ coLeft D.bimodule.actLeft ▷ D.T ≫ (α_ _ _ _).hom := by
    have h := coLeft_natural (l := actFirstLeft D.bimodule.actLeft D.T)
      (l' := actFirstLeft D.bimodule.actLeft D.T) (f := a) h3.symm
    rw [coLeft_actFirstLeft] at h
    simpa using h.symm
  have hj : a ≫ coRight (D.actAt j) ▷ D.T ≫ (α_ _ _ _).hom =
      a ≫ D.T ◁ coLeft D.bimodule.actLeft := by
    rw [← h2, Category.assoc, Category.assoc,
      contraction_coaction (D.actAt_mul j) D.bimodule.mul_actLeft]
  rw [crossing, whiskerLeft_psi_unitTauBar, unitTau_whiskerLeft_psi]
  calc
    _ = 𝟙 _ ⊗≫ coLeft D.bimodule.actLeft ▷ D.T ⊗≫
          D.A ◁ (D.T ◁ coLeft D.bimodule.actLeft ≫ (α_ _ _ _).inv ≫ D.actAt i ▷ D.T) ⊗≫
          (D.A ◁ (coLeft D.bimodule.actLeft ≫ D.psi.inv ▷ D.T) ≫ (α_ _ _ _).inv ≫
            (contraction μ[D.A] μ[D.A] ⊗ₘ D.weightLeft)) ▷ D.T ⊗≫
          D.A ◁ (D.A ◁ a ≫ D.psi.inv ▷ (D.T ⊗ D.T)) ⊗≫
          D.A ◁ (D.bimodule.actLeft ≫ coRight (D.actAt j)) ▷ D.T ⊗≫ 𝟙 _ := by
      simp only [MonoidalCategory.tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ (coLeft D.bimodule.actLeft ▷ D.T ≫ (α_ _ _ _).hom ≫
            D.A ◁ contraction (D.actAt i) D.bimodule.actLeft) ⊗≫
          (D.A ◁ (coLeft D.bimodule.actLeft ≫ D.psi.inv ▷ D.T) ≫ (α_ _ _ _).inv ≫
            (contraction μ[D.A] μ[D.A] ⊗ₘ D.weightLeft) ≫ (α_ _ _ _).hom ≫
              D.A ◁ D.psi.inv ▷ D.T) ▷ D.T ⊗≫
          D.A ◁ (D.A ◁ a ≫ actFirstLeft D.bimodule.actLeft D.T) ⊗≫
          D.A ◁ coRight (D.actAt j) ▷ D.T ⊗≫ 𝟙 _ := by
      rw [coLeft_contraction, whisker_exchange, actFirstLeft]; monoidal
    _ = 𝟙 _ ⊗≫ contraction (D.actAt i) D.bimodule.actLeft ⊗≫ (coLeft D.bimodule.actLeft ≫
          (D.A ◁ (coLeft D.bimodule.actLeft ≫ D.psi.inv ▷ D.T) ≫ (α_ _ _ _).inv ≫
            (contraction μ[D.A] μ[D.A] ⊗ₘ D.weightLeft) ≫ (α_ _ _ _).hom ≫
              D.A ◁ (D.psi.inv ▷ D.T ≫ D.bimodule.actLeft))) ▷ D.T ⊗≫
          D.A ◁ (a ≫ coRight (D.actAt j) ▷ D.T ≫ (α_ _ _ _).hom) ⊗≫ 𝟙 _ := by
      rw [hK, ← h3, actFirstLeft]; monoidal
    _ = 𝟙 _ ⊗≫ contraction (D.actAt i) D.bimodule.actLeft ⊗≫ (coLeft D.bimodule.actLeft ▷ D.T ≫
          (α_ _ _ _).hom ≫ D.A ◁ a) ⊗≫ D.A ◁ D.T ◁ coLeft D.bimodule.actLeft ⊗≫ 𝟙 _ := by
      rw [loop_weight, coLeft_contraction_mul, hj]; monoidal
    _ = (contraction (D.actAt i) D.bimodule.actLeft ≫ a) ≫
          (coLeft D.bimodule.actLeft ⊗ₘ coLeft D.bimodule.actLeft) := by
      rw [ha, MonoidalCategory.tensorHom_def]; monoidal
    _ = _ := by rw [h1]

end Datum

variable {D : SpecialOrbifoldDatum k θ} [MonoidalCategory D.CrossingObject]
  [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (CrossingObject.forget D).LaxMonoidal}

/-- Through a split quotient a map of the quotients has exactly one lift in the summand. -/
theorem existsUnique_lift {C : Type*} [Category* C] {X Y X' Y' : C} (p : X ⟶ Y) {p' : X' ⟶ Y'}
    {s' : Y' ⟶ X'} {c' : X' ⟶ X'} (hs : s' ≫ p' = 𝟙 _) (hc : p' ≫ s' = c') (f : Y ⟶ Y') :
    ∃! g : X ⟶ X', g ≫ p' = p ≫ f ∧ g ≫ c' = g := by
  subst hc
  refine ⟨p ≫ f ≫ s', ⟨by simp [hs], by simp [reassoc_of% hs]⟩, ?_⟩
  rintro g ⟨h1, h2⟩
  rw [← h2, reassoc_of% h1]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Each morphism of `C_A` is represented by exactly one morphism of `C`. -/
theorem existsUnique_represents (hL : D.IsCanonicalStructure θ' L) {P Q P' Q' : D.CrossingObject}
    (f : P ⊗ Q ⟶ P' ⊗ Q') : ∃! g, Represents L f g := by
  obtain ⟨t, ht, ht'⟩ := FurtherNotions.OrbifoldMoves.exists_section (hL.isTensorOver P' Q') D.comul_mul
  exact existsUnique_lift _ ht' ht f.1

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The identity of a product is represented by the contraction. -/
theorem represents_id (hL : D.IsCanonicalStructure θ' L) (P Q : D.CrossingObject) :
    Represents L (𝟙 (P ⊗ Q)) (contraction P.bimodule.actRight Q.bimodule.actLeft) := by
  obtain ⟨t, ht, ht'⟩ := FurtherNotions.OrbifoldMoves.exists_section (hL.isTensorOver P Q) D.comul_mul
  have h : ∀ {X Y : C} {p : X ⟶ Y} {s : Y ⟶ X} {c : X ⟶ X}, p ≫ s = c → s ≫ p = 𝟙 _ →
      c ≫ p = p ≫ 𝟙 _ ∧ c ≫ c = c := by
    rintro X Y p s _ rfl h
    simp [h, reassoc_of% h]
  exact h ht ht'

omit [BraidedCategory D.CrossingObject] [RightRigidCategory D.CrossingObject] in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The unit strand is laid beside a line by the coaction of `A`. -/
theorem addStrand_none {e : D.A ≅ (𝟙_ D.CrossingObject).X}
    (h1 : letI := L; η[D.A] ≫ e.hom = Functor.LaxMonoidal.ε (CrossingObject.forget D))
    (h2 : e.hom ▷ D.A ≫ (𝟙_ D.CrossingObject).bimodule.actRight = μ[D.A] ≫ e.hom) :
    addStrand L none = coLeft D.bimodule.actLeft ≫ e.hom ▷ D.T := by
  have h3 := contraction_natural (r := μ[D.A]) (l := D.bimodule.actLeft)
    (l' := D.bimodule.actLeft) (g := 𝟙 D.T) h2 (by simp)
  rw [tensorHom_id] at h3
  have h4 : (λ_ D.T).inv ≫ η[D.A] ▷ D.T ≫ contraction μ[D.A] D.bimodule.actLeft =
      coLeft D.bimodule.actLeft := by
    rw [← act_coLeft D.bimodule.mul_actLeft, reassoc_of% D.bimodule.one_actLeft,
      Iso.inv_hom_id_assoc]
  have h5 : addStrand L none = (λ_ D.T).inv ≫ (η[D.A] ≫ e.hom) ▷ D.T ≫
      contraction (𝟙_ D.CrossingObject).bimodule.actRight D.bimodule.actLeft :=
    congrArg (fun u : 𝟙_ C ⟶ (𝟙_ D.CrossingObject).X => (λ_ D.T).inv ≫ u ▷ D.T ≫ contraction
      (𝟙_ D.CrossingObject).bimodule.actRight D.bimodule.actLeft) h1.symm
  rw [h5, comp_whiskerRight, Category.assoc, h3, ← h4]
  simp only [Category.assoc]
  rfl

omit [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] in
/-- Strands of the unit colour and a coupon that is their identity change nothing in a point. -/
theorem comp_crossing_iff {X : D.CrossingObject} (e : D.A ≅ X.X)
    (hl : D.A ◁ e.hom ≫ X.bimodule.actLeft = μ[D.A] ≫ e.hom)
    (hr : e.hom ▷ D.A ≫ X.bimodule.actRight = μ[D.A] ≫ e.hom)
    (hτ : ∀ i, e.hom ▷ D.T ≫ X.tau i = D.unitTau i ≫ D.T ◁ e.hom)
    (hτ' : ∀ i, D.T ◁ e.hom ≫ X.tauBar i = D.unitTauBar i ≫ e.hom ▷ D.T)
    {u : D.T ⟶ X.X ⊗ D.T} (hu : u = coLeft D.bimodule.actLeft ≫ e.hom ▷ D.T)
    {p : D.T ⊗ D.T ⟶ D.T ⊗ D.T} {i j : Fin 2}
    (h1 : contraction (D.actAt i) D.bimodule.actLeft ≫ p = p)
    (h2 : p ≫ contraction (D.actAt j) D.bimodule.actLeft = p)
    (h3 : actFirstLeft D.bimodule.actLeft D.T ≫ p = D.A ◁ p ≫ actFirstLeft D.bimodule.actLeft D.T)
    (q : D.T ⊗ D.T ⟶ D.T ⊗ D.T) :
    q ≫ (u ⊗ₘ u) = (u ⊗ₘ u) ≫
      crossing (D.T ◁ actRightBy X.bimodule.actRight D.psi.hom ≫ X.tauBar i)
        (D.weightLeft ▷ D.T ≫ p)
        (X.tau j ≫ D.T ◁ actRightBy X.bimodule.actRight D.psi.hom)
        (contraction X.bimodule.actRight X.bimodule.actLeft) ↔ q = p := by
  have hψ : e.hom ≫ actRightBy X.bimodule.actRight D.psi.hom = D.psi.hom ≫ e.hom := by
    have h := actRightBy_naturality hr D.psi.hom
    rw [actRightBy_mul D.isCentralEnd_psi] at h
    exact h.symm
  have h4 := crossing_conj (P := D.A) (P' := D.A) (a := D.weightLeft ▷ D.T ≫ p)
    (τ := D.T ◁ D.psi.hom ≫ D.unitTauBar i) (τ' := D.unitTau j ≫ D.T ◁ D.psi.hom)
    (σ := D.T ◁ actRightBy X.bimodule.actRight D.psi.hom ≫ X.tauBar i)
    (σ' := X.tau j ≫ D.T ◁ actRightBy X.bimodule.actRight D.psi.hom)
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, hψ, MonoidalCategory.whiskerLeft_comp_assoc,
          hτ', Category.assoc]) (contraction_natural hr hl)
    (by rw [reassoc_of% hτ j, ← MonoidalCategory.whiskerLeft_comp, hψ,
          MonoidalCategory.whiskerLeft_comp, Category.assoc])
  have h5 : u ≫ e.inv ▷ D.T ≫ D.bimodule.actLeft = 𝟙 _ := by
    rw [hu, Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp, coLeft_act D.comul_mul D.bimodule.one_actLeft D.bimodule.mul_actLeft]
  have h6 : Mono (u ⊗ₘ u) := by
    refine (SplitMono.mk ((e.inv ▷ D.T ≫ D.bimodule.actLeft) ⊗ₘ (e.inv ▷ D.T ≫ D.bimodule.actLeft))
      ?_).mono
    rw [MonoidalCategory.tensorHom_comp_tensorHom, h5, MonoidalCategory.id_tensorHom_id]
  have h7 : (u ⊗ₘ u) = (coLeft D.bimodule.actLeft ⊗ₘ coLeft D.bimodule.actLeft) ≫
      (e.hom ▷ D.T ⊗ₘ e.hom ▷ D.T) := by rw [hu, MonoidalCategory.tensorHom_comp_tensorHom]
  rw [← cancel_mono (u ⊗ₘ u)]
  nth_rw 2 [h7]
  rw [Category.assoc, h4, reassoc_of% (crossing_unit D p i j h1 h2 h3), ← h7]

/-- Without strands the label of a point is `α` or `ᾱ`. -/
theorem isPointLabel_none (hL : D.IsCanonicalStructure θ' L) (o : ℤˣ) (a : Arrow C) :
    IsPointLabel L o (fun _ => none) (Arrow.mk (𝟙 (𝟙_ D.CrossingObject))) a ↔
      a = Arrow.mk (if o = 1 then D.alpha else D.alphaBar) := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := hL.unit
  have ha := addStrand_none h1 h3
  have key := fun p i j hp1 hp2 hp3 => comp_crossing_iff (p := p) (i := i) (j := j) e h2 h3 h4 h5 ha
    hp1 hp2 hp3
  have main : ∀ (p : D.T ⊗ D.T ⟶ D.T ⊗ D.T) (i j : Fin 2)
    (_ : contraction (D.actAt i) D.bimodule.actLeft ≫ p = p)
    (_ : p ≫ contraction (D.actAt j) D.bimodule.actLeft = p)
    (_ : actFirstLeft D.bimodule.actLeft D.T ≫ p = D.A ◁ p ≫ actFirstLeft D.bimodule.actLeft D.T),
    (∃ (f₀ : 𝟙_ D.CrossingObject ⊗ 𝟙_ D.CrossingObject ⟶ 𝟙_ D.CrossingObject ⊗ 𝟙_ D.CrossingObject)
      (g : (𝟙_ D.CrossingObject).X ⊗ (𝟙_ D.CrossingObject).X ⟶
        (𝟙_ D.CrossingObject).X ⊗ (𝟙_ D.CrossingObject).X)
      (a₀ : D.T ⊗ D.T ⟶ D.T ⊗ D.T),
      Arrow.mk (𝟙 (𝟙_ D.CrossingObject)) = Arrow.mk ((λ_ (𝟙_ D.CrossingObject)).inv ≫ f₀ ≫
        (λ_ (𝟙_ D.CrossingObject)).hom) ∧ Represents L f₀ g ∧ a = Arrow.mk a₀ ∧
      a₀ ≫ (addStrand L none ⊗ₘ addStrand L none) =
        (addStrand L none ⊗ₘ addStrand L none) ≫
          crossing (D.T ◁ actRightBy (𝟙_ D.CrossingObject).bimodule.actRight D.psi.hom ≫
            (𝟙_ D.CrossingObject).tauBar i) (D.weightLeft ▷ D.T ≫ p)
            ((𝟙_ D.CrossingObject).tau j ≫
              D.T ◁ actRightBy (𝟙_ D.CrossingObject).bimodule.actRight D.psi.hom) g) ↔
      a = Arrow.mk p := by
    intro p i j hp1 hp2 hp3
    constructor
    · rintro ⟨f₀, g, a₀, hf, hg, rfl, h⟩
      have hf' : f₀ = 𝟙 _ := by
        have := Arrow.mk_inj _ _ |>.1 hf
        rw [← cancel_epi (λ_ (𝟙_ D.CrossingObject)).inv,
          ← cancel_mono (λ_ (𝟙_ D.CrossingObject)).hom,
          Category.assoc, ← this]
        simp
      subst hf'
      obtain rfl :=
        (existsUnique_represents hL (𝟙 (𝟙_ D.CrossingObject ⊗ 𝟙_ D.CrossingObject))).unique
        hg (represents_id hL _ _)
      rw [(key p i j hp1 hp2 hp3 a₀).1 h]
    · rintro rfl
      exact ⟨𝟙 _, _, p, by simp, represents_id hL _ _, rfl, (key p i j hp1 hp2 hp3 p).2 rfl⟩
  by_cases h : o = 1
  · simp only [IsPointLabel, if_pos h]
    exact main D.alpha 1 0 D.contraction_alpha D.alpha_contraction D.alpha_left
  · simp only [IsPointLabel, if_neg h]
    exact main D.alphaBar 0 1 D.contraction_alphaBar D.alphaBar_contraction D.alphaBar_left

omit [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] in
/-- The point absorbs the contractions between the strands and the lines above it. -/
theorem crossing_contraction {P Q : C} {P' Q' : D.CrossingObject} {i : Fin 2}
    {τ : D.T ⊗ Q ⟶ Q ⊗ D.T} {p : D.T ⊗ D.T ⟶ D.T ⊗ D.T} {τ' : Q'.X ⊗ D.T ⟶ D.T ⊗ Q'.X}
    {g : P ⊗ Q ⟶ P'.X ⊗ Q'.X}
    (hl : actFirstLeft Q'.bimodule.actLeft D.T ≫ τ' =
      D.A ◁ τ' ≫ actFirstLeft D.bimodule.actLeft Q'.X)
    (hr : actSecondRight (D.actAt i) Q'.X ≫ τ' = τ' ▷ D.A ≫ actSecondRight Q'.bimodule.actRight D.T)
    (hp : p ≫ contraction (D.actAt i) D.bimodule.actLeft = p)
    (hg : g ≫ contraction P'.bimodule.actRight Q'.bimodule.actLeft = g) :
    crossing τ p τ' g ≫ (contraction P'.bimodule.actRight D.bimodule.actLeft ⊗ₘ
      contraction Q'.bimodule.actRight D.bimodule.actLeft) = crossing τ p τ' g := by
  have h1 := whiskerRight_contraction_below hr.symm
  have h2 := contraction_natural (f := 𝟙 P'.X) (g := τ') (r := P'.bimodule.actRight)
    (r' := P'.bimodule.actRight) (l := actFirstLeft Q'.bimodule.actLeft D.T)
    (l' := actFirstLeft D.bimodule.actLeft Q'.X) (by simp) hl.symm
  rw [contraction_actFirstLeft, contraction_actFirstLeft, id_tensorHom] at h2
  calc
    _ = 𝟙 _ ⊗≫ P ◁ τ ▷ D.T ⊗≫ (g ⊗ₘ p) ⊗≫
          P'.X ◁ (τ' ▷ D.T ≫ (α_ _ _ _).hom ≫
            D.T ◁ contraction Q'.bimodule.actRight D.bimodule.actLeft) ⊗≫
          contraction P'.bimodule.actRight D.bimodule.actLeft ▷ (Q'.X ⊗ D.T) ⊗≫ 𝟙 _ := by
      rw [crossing, MonoidalCategory.tensorHom_def' (contraction P'.bimodule.actRight _)]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ τ ▷ D.T ⊗≫ (g ⊗ₘ (p ≫ contraction (D.actAt i) D.bimodule.actLeft)) ⊗≫
          (P'.X ◁ τ' ≫ (α_ _ _ _).inv ≫
            contraction P'.bimodule.actRight D.bimodule.actLeft ▷ Q'.X ≫ (α_ _ _ _).hom) ▷ D.T ⊗≫
              𝟙 _ := by
      rw [h1, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ τ ▷ D.T ⊗≫
          ((g ≫ contraction P'.bimodule.actRight Q'.bimodule.actLeft) ⊗ₘ p) ⊗≫
            P'.X ◁ τ' ▷ D.T ⊗≫ 𝟙 _ := by
      rw [hp, h2, MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def']; monoidal
    _ = _ := by rw [hg, crossing]

omit [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] in
/-- So does the point with the crossings of `C_A` and their weights. -/
theorem crossing_tau_contraction {P Q : C} {P' Q' : D.CrossingObject} {i : Fin 2}
    {τ : D.T ⊗ Q ⟶ Q ⊗ D.T} {p : D.T ⊗ D.T ⟶ D.T ⊗ D.T} {g : P ⊗ Q ⟶ P'.X ⊗ Q'.X}
    (hp : p ≫ contraction (D.actAt i) D.bimodule.actLeft = p)
    (hg : g ≫ contraction P'.bimodule.actRight Q'.bimodule.actLeft = g) :
    crossing τ (D.weightLeft ▷ D.T ≫ p)
          (Q'.tau i ≫ D.T ◁ actRightBy Q'.bimodule.actRight D.psi.hom) g ≫
        (contraction P'.bimodule.actRight D.bimodule.actLeft ⊗ₘ
          contraction Q'.bimodule.actRight D.bimodule.actLeft) =
      crossing τ (D.weightLeft ▷ D.T ≫ p)
        (Q'.tau i ≫ D.T ◁ actRightBy Q'.bimodule.actRight D.psi.hom) g := by
  refine crossing_contraction ?_ ?_ (by rw [Category.assoc, hp]) hg
  · rw [reassoc_of% Q'.tau_left i, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      actFirstLeft_natural_snd]
  · rw [reassoc_of% Q'.tau_right i, comp_whiskerRight, Category.assoc,
      actSecondRight_natural_snd (g := actRightBy Q'.bimodule.actRight D.psi.hom)
        (whiskerRight_actRightBy Q'.bimodule.actRight_mul D.psi_mul_left D.psi_mul_right)]

omit [BraidedCategory D.CrossingObject] [RightRigidCategory D.CrossingObject] in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A line with a strand of the unit colour is a summand of the one with both beside each other. -/
theorem exists_comp_addStrand {e : D.A ≅ (𝟙_ D.CrossingObject).X}
    (h1 : letI := L; η[D.A] ≫ e.hom = Functor.LaxMonoidal.ε (CrossingObject.forget D))
    (h3 : e.hom ▷ D.A ≫ (𝟙_ D.CrossingObject).bimodule.actRight = μ[D.A] ≫ e.hom)
    (x : Option D.CrossingObject) :
    ∃ q, q ≫ addStrand L x =
      contraction (x.getD (𝟙_ _)).bimodule.actRight D.bimodule.actLeft := by
  cases x with
  | some X => exact ⟨_, Category.comp_id _⟩
  | none =>
    refine ⟨e.inv ▷ D.T ≫ D.bimodule.actLeft, ?_⟩
    have h4 := contraction_natural (r := μ[D.A]) (l := D.bimodule.actLeft)
      (l' := D.bimodule.actLeft) (g := 𝟙 D.T) h3 (by simp)
    rw [tensorHom_id] at h4
    have h5 : (e.inv ▷ D.T ≫ D.bimodule.actLeft) ≫ coLeft D.bimodule.actLeft ≫ e.hom ▷ D.T =
        contraction (𝟙_ D.CrossingObject).bimodule.actRight D.bimodule.actLeft := by
      rw [Category.assoc, reassoc_of% act_coLeft D.bimodule.mul_actLeft, ← h4,
        ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    exact (congrArg _ (addStrand_none h1 h3)).trans h5

omit [BraidedCategory D.CrossingObject] [RightRigidCategory D.CrossingObject] in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Adding strands of the unit colour loses nothing. -/
theorem mono_addStrand {e : D.A ≅ (𝟙_ D.CrossingObject).X}
    (h1 : letI := L; η[D.A] ≫ e.hom = Functor.LaxMonoidal.ε (CrossingObject.forget D))
    (h3 : e.hom ▷ D.A ≫ (𝟙_ D.CrossingObject).bimodule.actRight = μ[D.A] ≫ e.hom)
    (x y : Option D.CrossingObject) : Mono (addStrand L x ⊗ₘ addStrand L y) := by
  have key : ∀ x : Option D.CrossingObject, ∃ q, addStrand L x ≫ q = 𝟙 _ := by
    rintro (_ | X)
    · have h : (coLeft D.bimodule.actLeft ≫ e.hom ▷ D.T) ≫ e.inv ▷ D.T ≫ D.bimodule.actLeft =
          𝟙 D.T := by
        rw [Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
          Category.id_comp, coLeft_act D.comul_mul D.bimodule.one_actLeft D.bimodule.mul_actLeft]
      exact ⟨e.inv ▷ D.T ≫ D.bimodule.actLeft,
        (congrArg (· ≫ _) (addStrand_none h1 h3)).trans h⟩
    · exact ⟨𝟙 _, Category.comp_id _⟩
  obtain ⟨q, hq⟩ := key x
  obtain ⟨q', hq'⟩ := key y
  exact (SplitMono.mk (q ⊗ₘ q') (by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hq, hq',
      MonoidalCategory.id_tensorHom_id])).mono

/-- A coupon at a point has exactly one label, whatever the two crossings. -/
theorem existsUnique_meet (hL : D.IsCanonicalStructure θ' L) (x y x' y' : Option D.CrossingObject)
    {u u' : Fin 2} {p : D.T ⊗ D.T ⟶ D.T ⊗ D.T}
    (hp : p ≫ contraction (D.actAt u') D.bimodule.actLeft = p)
    (f : x.getD (𝟙_ _) ⊗ y.getD (𝟙_ _) ⟶ x'.getD (𝟙_ _) ⊗ y'.getD (𝟙_ _)) :
    ∃! a, ∃ (f₀ : x.getD (𝟙_ D.CrossingObject) ⊗ y.getD (𝟙_ _) ⟶ x'.getD (𝟙_ _) ⊗ y'.getD (𝟙_ _))
      (g : (x.getD (𝟙_ _)).X ⊗ (y.getD (𝟙_ _)).X ⟶ (x'.getD (𝟙_ _)).X ⊗ (y'.getD (𝟙_ _)).X)
      (a₀ : lineWith x ⊗ lineWith y ⟶ lineWith x' ⊗ lineWith y'),
      Arrow.mk ((mergeUnits x y).inv ≫ f ≫ (mergeUnits x' y').hom) =
        Arrow.mk ((mergeUnits x y).inv ≫ f₀ ≫ (mergeUnits x' y').hom) ∧
      Represents L f₀ g ∧ a = Arrow.mk a₀ ∧
      a₀ ≫ (addStrand L x' ⊗ₘ addStrand L y') =
        (addStrand L x ⊗ₘ addStrand L y) ≫
          crossing (D.T ◁ actRightBy (y.getD (𝟙_ _)).bimodule.actRight D.psi.hom ≫
              (y.getD (𝟙_ _)).tauBar u) (D.weightLeft ▷ D.T ≫ p)
            ((y'.getD (𝟙_ _)).tau u' ≫
              D.T ◁ actRightBy (y'.getD (𝟙_ _)).bimodule.actRight D.psi.hom) g := by
  obtain ⟨e, h1, -, h3, -, -⟩ := hL.unit
  obtain ⟨g, hg, hg'⟩ := existsUnique_represents hL f
  obtain ⟨q, hq⟩ := exists_comp_addStrand h1 h3 x'
  obtain ⟨q', hq'⟩ := exists_comp_addStrand h1 h3 y'
  have key := crossing_tau_contraction (P' := x'.getD (𝟙_ _)) (Q' := y'.getD (𝟙_ _))
    (τ := D.T ◁ actRightBy (y.getD (𝟙_ _)).bimodule.actRight D.psi.hom ≫ (y.getD (𝟙_ _)).tauBar u)
    hp hg.2
  refine ⟨Arrow.mk ((addStrand L x ⊗ₘ addStrand L y) ≫
      crossing (D.T ◁ actRightBy (y.getD (𝟙_ _)).bimodule.actRight D.psi.hom ≫
        (y.getD (𝟙_ _)).tauBar u) (D.weightLeft ▷ D.T ≫ p)
        ((y'.getD (𝟙_ _)).tau u' ≫ D.T ◁ actRightBy (y'.getD (𝟙_ _)).bimodule.actRight D.psi.hom)
        g ≫ (q ⊗ₘ q')),
    ⟨f, g, _, rfl, hg, rfl, ?_⟩, ?_⟩
  · rw [Category.assoc, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hq, hq', key]
  · rintro _ ⟨f₀, g₀, a₀, hf, hg₀, rfl, h⟩
    obtain rfl : f = f₀ := by
      have := Arrow.mk_inj _ _ |>.1 hf
      rwa [cancel_epi, cancel_mono] at this
    obtain rfl := hg' _ hg₀
    congr 1
    have := mono_addStrand h1 h3 x' y'
    rw [← cancel_mono (addStrand L x' ⊗ₘ addStrand L y'), h, Category.assoc, Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, hq, hq', key]

/-- Each coupon of `C_A` that fits at the point of a tetrahedron has exactly one label there. -/
theorem existsUnique_isPointLabel (hL : D.IsCanonicalStructure θ' L)
    (x : Fin 4 → Option D.CrossingObject) :
    (∀ f : (x 2).getD (𝟙_ _) ⊗ (x 0).getD (𝟙_ _) ⟶ (x 1).getD (𝟙_ _) ⊗ (x 3).getD (𝟙_ _),
      ∃! a, IsPointLabel L 1 x
        (Arrow.mk ((mergeUnits (x 2) (x 0)).inv ≫ f ≫ (mergeUnits (x 1) (x 3)).hom)) a) ∧
    ∀ f : (x 1).getD (𝟙_ _) ⊗ (x 3).getD (𝟙_ _) ⟶ (x 2).getD (𝟙_ _) ⊗ (x 0).getD (𝟙_ _),
      ∃! a, IsPointLabel L (-1) x
        (Arrow.mk ((mergeUnits (x 1) (x 3)).inv ≫ f ≫ (mergeUnits (x 2) (x 0)).hom)) a :=
  ⟨existsUnique_meet hL _ _ _ _ D.alpha_contraction,
    existsUnique_meet hL _ _ _ _ D.alphaBar_contraction⟩

end FurtherTheorems.GeneralisedOrbifolds
