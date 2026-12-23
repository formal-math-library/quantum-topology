/-
The label of a point that one strand of a graph passes.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.PointLabel

/-!
# Points with one strand

A strand that lies on the left of both lines passes their point beside `α` or `ᾱ`.  A strand that
crosses both lines crosses them by the crossings `τ̄` and `τ`, with the weights of the regions.

* `FurtherTheorems.GeneralisedOrbifolds.isPointLabel_beside`: a strand beside both lines.
* `FurtherTheorems.GeneralisedOrbifolds.isPointLabel_across`: a strand that crosses both lines.
-/

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

section Datum

variable (D : SpecialOrbifoldDatum k θ) {P : C} {r : P ⊗ D.A ⟶ P}

/-- A strand `P` on the left of both lines and a strand `A` beside the second line, with the
projector onto their product as coupon, pass the point of the lines as `P` does alone. -/
theorem crossing_beside (a : D.T ⊗ D.T ⟶ D.T ⊗ D.T) (i j : Fin 2)
    (h1 : contraction (D.actAt i) D.bimodule.actLeft ≫ a = a)
    (h2 : a ≫ contraction (D.actAt j) D.bimodule.actLeft = a)
    (h3 : actFirstLeft D.bimodule.actLeft D.T ≫ a =
      D.A ◁ a ≫ actFirstLeft D.bimodule.actLeft D.T) :
    (P ⊗ D.T) ◁ coLeft D.bimodule.actLeft ≫
        crossing (D.T ◁ D.psi.hom ≫ D.unitTauBar i) (D.weightLeft ▷ D.T ≫ a)
          (D.unitTau j ≫ D.T ◁ D.psi.hom) (contraction r μ[D.A]) =
      contraction r D.bimodule.actLeft ▷ D.T ≫ (α_ _ _ _).hom ≫ P ◁ a ≫ (α_ _ _ _).inv ≫
        (P ⊗ D.T) ◁ coLeft D.bimodule.actLeft := by
  have hj : a ≫ coRight (D.actAt j) ▷ D.T ≫ (α_ _ _ _).hom =
      a ≫ D.T ◁ coLeft D.bimodule.actLeft := by
    rw [← h2, Category.assoc, Category.assoc,
      contraction_coaction (D.actAt_mul j) D.bimodule.mul_actLeft]
  have hK : contraction r D.bimodule.actLeft ▷ D.T ≫ (α_ _ _ _).hom ≫
      P ◁ contraction (D.actAt i) D.bimodule.actLeft =
        (α_ _ _ _).hom ≫ P ◁ contraction (D.actAt i) D.bimodule.actLeft ≫ (α_ _ _ _).inv ≫
          contraction r D.bimodule.actLeft ▷ D.T ≫ (α_ _ _ _).hom := by
    have h := whiskerRight_contraction (L := D.A) (r := D.actAt i) (r' := D.actAt i)
      (f := D.bimodule.actLeft) (by rw [D.actLeft_actAt i]; simp) D.bimodule.actLeft
    rw [whiskerLeft_contraction r (l' := actFirstLeft D.bimodule.actLeft D.T) (by
      rw [actFirstLeft, h, Iso.hom_inv_id_assoc]), contraction_actFirstLeft]
  rw [crossing, whiskerLeft_psi_unitTauBar, unitTau_whiskerLeft_psi]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ (D.T ◁ coLeft D.bimodule.actLeft ≫ (α_ _ _ _).inv ≫ D.actAt i ▷ D.T) ⊗≫
          (P ◁ (coLeft D.bimodule.actLeft ≫ D.psi.inv ▷ D.T) ≫ (α_ _ _ _).inv ≫
            (contraction r μ[D.A] ⊗ₘ D.weightLeft)) ▷ D.T ⊗≫
          P ◁ (D.A ◁ a ≫ D.psi.inv ▷ (D.T ⊗ D.T)) ⊗≫
          P ◁ (D.bimodule.actLeft ≫ coRight (D.actAt j)) ▷ D.T ⊗≫ 𝟙 _ := by
      simp only [MonoidalCategory.tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ P ◁ contraction (D.actAt i) D.bimodule.actLeft ⊗≫
          (P ◁ (coLeft D.bimodule.actLeft ≫ D.psi.inv ▷ D.T) ≫ (α_ _ _ _).inv ≫
            (contraction r μ[D.A] ⊗ₘ D.weightLeft) ≫ (α_ _ _ _).hom ≫
              P ◁ D.psi.inv ▷ D.T) ▷ D.T ⊗≫
          P ◁ (D.A ◁ a ≫ actFirstLeft D.bimodule.actLeft D.T) ⊗≫
          P ◁ coRight (D.actAt j) ▷ D.T ⊗≫ 𝟙 _ := by
      rw [coLeft_contraction, whisker_exchange, actFirstLeft]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ contraction (D.actAt i) D.bimodule.actLeft ⊗≫
          (P ◁ (coLeft D.bimodule.actLeft ≫ D.psi.inv ▷ D.T) ≫ (α_ _ _ _).inv ≫
            (contraction r μ[D.A] ⊗ₘ D.weightLeft) ≫ (α_ _ _ _).hom ≫
              P ◁ (D.psi.inv ▷ D.T ≫ D.bimodule.actLeft)) ▷ D.T ⊗≫
          P ◁ (a ≫ coRight (D.actAt j) ▷ D.T ≫ (α_ _ _ _).hom) ⊗≫ 𝟙 _ := by
      rw [← h3, actFirstLeft]; monoidal
    _ = (α_ _ _ _).hom ≫ P ◁ contraction (D.actAt i) D.bimodule.actLeft ≫ (α_ _ _ _).inv ≫
          contraction r D.bimodule.actLeft ▷ D.T ≫ (α_ _ _ _).hom ≫ P ◁ a ≫
            P ◁ D.T ◁ coLeft D.bimodule.actLeft ≫ (α_ _ _ _).inv := by
      rw [loop_weight, hj]; monoidal
    _ = contraction r D.bimodule.actLeft ▷ D.T ≫ (α_ _ _ _).hom ≫
          P ◁ (contraction (D.actAt i) D.bimodule.actLeft ≫ a) ≫
            P ◁ D.T ◁ coLeft D.bimodule.actLeft ≫ (α_ _ _ _).inv := by
      rw [MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc]
      rw [reassoc_of% hK]
    _ = _ := by rw [h1]; monoidal

end Datum

variable {D : SpecialOrbifoldDatum k θ}

/-- A strand on the left of both lines passes their point beside it, also with a strand of the unit
colour beside the second line. -/
theorem crossing_whiskerRight {E : D.CrossingObject} (e : D.A ≅ E.X)
    (e2 : D.A ◁ e.hom ≫ E.bimodule.actLeft = μ[D.A] ≫ e.hom)
    (e3 : e.hom ▷ D.A ≫ E.bimodule.actRight = μ[D.A] ≫ e.hom)
    (e4 : ∀ i, e.hom ▷ D.T ≫ E.tau i = D.unitTau i ≫ D.T ◁ e.hom)
    (e5 : ∀ i, D.T ◁ e.hom ≫ E.tauBar i = D.unitTauBar i ≫ e.hom ▷ D.T)
    {u : D.T ⟶ E.X ⊗ D.T} (hu : u = coLeft D.bimodule.actLeft ≫ e.hom ▷ D.T)
    {X Y : D.CrossingObject} (h : X.X ⟶ Y.X) {a : D.T ⊗ D.T ⟶ D.T ⊗ D.T} {i j : Fin 2}
    (h1 : contraction (D.actAt i) D.bimodule.actLeft ≫ a = a)
    (h2 : a ≫ contraction (D.actAt j) D.bimodule.actLeft = a)
    (h3 : actFirstLeft D.bimodule.actLeft D.T ≫ a =
      D.A ◁ a ≫ actFirstLeft D.bimodule.actLeft D.T) :
    (contraction X.bimodule.actRight D.bimodule.actLeft ▷ D.T ≫ (α_ _ _ _).hom ≫ (h ⊗ₘ a) ≫
        (α_ _ _ _).inv) ≫ (𝟙 (Y.X ⊗ D.T) ⊗ₘ u) =
      (𝟙 (X.X ⊗ D.T) ⊗ₘ u) ≫
        crossing (D.T ◁ actRightBy E.bimodule.actRight D.psi.hom ≫ E.tauBar i)
          (D.weightLeft ▷ D.T ≫ a) (E.tau j ≫ D.T ◁ actRightBy E.bimodule.actRight D.psi.hom)
          (contraction X.bimodule.actRight E.bimodule.actLeft ≫ h ▷ E.X) := by
  have hψ : e.hom ≫ actRightBy E.bimodule.actRight D.psi.hom = D.psi.hom ≫ e.hom := by
    have h := actRightBy_naturality e3 D.psi.hom
    rw [actRightBy_mul D.isCentralEnd_psi] at h
    exact h.symm
  have h4 := crossing_conj (P := X.X) (P' := X.X) (a := D.weightLeft ▷ D.T ≫ a)
    (τ := D.T ◁ D.psi.hom ≫ D.unitTauBar i) (τ' := D.unitTau j ≫ D.T ◁ D.psi.hom)
    (σ := D.T ◁ actRightBy E.bimodule.actRight D.psi.hom ≫ E.tauBar i)
    (σ' := E.tau j ≫ D.T ◁ actRightBy E.bimodule.actRight D.psi.hom)
    (p := 𝟙 X.X) (p' := h) (q := e.hom) (q' := e.hom) (R := X.X) (R' := Y.X)
    (g := contraction X.bimodule.actRight μ[D.A])
    (h := contraction X.bimodule.actRight E.bimodule.actLeft ≫ h ▷ E.X)
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, hψ,
          MonoidalCategory.whiskerLeft_comp_assoc, e5, Category.assoc])
    (by
      have := contraction_natural (r := X.bimodule.actRight) (r' := X.bimodule.actRight)
        (l := μ[D.A]) (l' := E.bimodule.actLeft) (f := 𝟙 X.X) (g := e.hom) (by simp) e2
      rw [reassoc_of% this, MonoidalCategory.tensorHom_def' h, MonoidalCategory.id_tensorHom])
    (by rw [reassoc_of% e4 j, ← MonoidalCategory.whiskerLeft_comp, hψ,
          MonoidalCategory.whiskerLeft_comp, Category.assoc])
  have h5 := crossing_beside D (r := X.bimodule.actRight) a i j h1 h2 h3
  rw [id_whiskerRight, id_tensorHom] at h4
  rw [id_tensorHom, id_tensorHom, hu, MonoidalCategory.whiskerLeft_comp _ _ (e.hom ▷ D.T),
    MonoidalCategory.whiskerLeft_comp _ _ (e.hom ▷ D.T)]
  simp only [Category.assoc]
  rw [h4, reassoc_of% h5, MonoidalCategory.tensorHom_def' (h ▷ D.T), whisker_exchange,
    whisker_exchange_assoc, MonoidalCategory.tensorHom_def']
  monoidal

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A strand that crosses both lines passes their point on the left, also with a strand of the unit
colour beside the first line. -/
theorem crossing_whiskerLeft {E X Y : D.CrossingObject} (e : D.A ≅ E.X)
    (e3 : e.hom ▷ D.A ≫ E.bimodule.actRight = μ[D.A] ≫ e.hom)
    {u : D.T ⟶ E.X ⊗ D.T} (hu : u = coLeft D.bimodule.actLeft ≫ e.hom ▷ D.T)
    {τ : D.T ⊗ X.X ⟶ X.X ⊗ D.T} {τ' : Y.X ⊗ D.T ⟶ D.T ⊗ Y.X} {a : D.T ⊗ D.T ⟶ D.T ⊗ D.T}
    {h : X.X ⟶ Y.X} (h1 : D.A ◁ h ≫ Y.bimodule.actLeft = X.bimodule.actLeft ≫ h)
    (h2 : D.A ◁ τ ≫ actFirstLeft X.bimodule.actLeft D.T =
      actFirstLeft D.bimodule.actLeft X.X ≫ τ)
    (h3 : D.A ◁ τ' ≫ actFirstLeft D.bimodule.actLeft Y.X =
      actFirstLeft Y.bimodule.actLeft D.T ≫ τ') :
    ((α_ _ _ _).inv ≫ τ ▷ D.T ≫ (α_ _ _ _).hom ≫ (h ⊗ₘ a) ≫ (α_ _ _ _).inv ≫ τ' ▷ D.T ≫
        (α_ _ _ _).hom) ≫ (u ⊗ₘ 𝟙 (Y.X ⊗ D.T)) =
      (u ⊗ₘ 𝟙 (X.X ⊗ D.T)) ≫
        crossing τ a τ' (contraction E.bimodule.actRight X.bimodule.actLeft ≫ E.X ◁ h) := by
  have h4 := coLeft_natural h2
  have h5 := coLeft_natural h3
  have h6 := coLeft_natural h1
  rw [coLeft_actFirstLeft, coLeft_actFirstLeft] at h4 h5
  have h7 : coLeft X.bimodule.actLeft ≫ contraction μ[D.A] X.bimodule.actLeft =
      coLeft X.bimodule.actLeft := by
    rw [← act_coLeft X.bimodule.mul_actLeft,
      coLeft_act_assoc D.comul_mul X.bimodule.one_actLeft X.bimodule.mul_actLeft]
  have h8 := contraction_natural (r := μ[D.A]) (r' := E.bimodule.actRight)
    (l := X.bimodule.actLeft) (l' := X.bimodule.actLeft) (f := e.hom) (g := 𝟙 X.X) e3 (by simp)
  rw [tensorHom_id] at h8
  rw [tensorHom_id, tensorHom_id, hu, crossing]
  calc
    _ = 𝟙 _ ⊗≫ τ ▷ D.T ⊗≫ h ▷ (D.T ⊗ D.T) ⊗≫ Y.X ◁ a ⊗≫
          (τ' ≫ coLeft D.bimodule.actLeft ▷ Y.X ≫ (α_ _ _ _).hom) ▷ D.T ⊗≫
            e.hom ▷ (D.T ⊗ (Y.X ⊗ D.T)) ⊗≫ 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ τ ▷ D.T ⊗≫ h ▷ (D.T ⊗ D.T) ⊗≫
          (Y.X ◁ a ≫ coLeft Y.bimodule.actLeft ▷ (D.T ⊗ D.T)) ⊗≫
            D.A ◁ τ' ▷ D.T ⊗≫ e.hom ▷ (D.T ⊗ (Y.X ⊗ D.T)) ⊗≫ 𝟙 _ := by
      rw [h5]
      monoidal
    _ = 𝟙 _ ⊗≫ τ ▷ D.T ⊗≫ (h ≫ coLeft Y.bimodule.actLeft) ▷ (D.T ⊗ D.T) ⊗≫ D.A ◁ Y.X ◁ a ⊗≫
          D.A ◁ τ' ▷ D.T ⊗≫ e.hom ▷ (D.T ⊗ (Y.X ⊗ D.T)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ τ ▷ D.T ⊗≫ (coLeft X.bimodule.actLeft ≫ contraction μ[D.A] X.bimodule.actLeft) ▷
          (D.T ⊗ D.T) ⊗≫ (D.A ◁ (h ▷ (D.T ⊗ D.T) ⊗≫ Y.X ◁ a ⊗≫ τ' ▷ D.T) ≫ e.hom ▷ _) ⊗≫
            𝟙 _ := by
      rw [h6, h7]
      monoidal
    _ = 𝟙 _ ⊗≫ (τ ≫ coLeft X.bimodule.actLeft ▷ D.T ≫ (α_ _ _ _).hom) ▷ D.T ⊗≫
          (contraction μ[D.A] X.bimodule.actLeft ≫ e.hom ▷ X.X) ▷ (D.T ⊗ D.T) ⊗≫
            E.X ◁ (h ▷ (D.T ⊗ D.T) ⊗≫ Y.X ◁ a ⊗≫ τ' ▷ D.T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ coLeft D.bimodule.actLeft ▷ (X.X ⊗ D.T) ⊗≫
          (D.A ◁ (τ ▷ D.T) ≫ e.hom ▷ _) ⊗≫
          contraction E.bimodule.actRight X.bimodule.actLeft ▷ (D.T ⊗ D.T) ⊗≫
            E.X ◁ (h ▷ (D.T ⊗ D.T) ⊗≫ Y.X ◁ a ⊗≫ τ' ▷ D.T) ⊗≫ 𝟙 _ := by
      rw [h4, ← h8]
      monoidal
    _ = _ := by
      rw [whisker_exchange, MonoidalCategory.tensorHom_def]
      monoidal

variable [MonoidalCategory D.CrossingObject]
  [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (CrossingObject.forget D).LaxMonoidal}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A morphism beside a strand that goes on is represented by itself, on the summand. -/
theorem represents_whiskerRight (hL : D.IsCanonicalStructure θ' L) {X Y : D.CrossingObject}
    (h : X ⟶ Y) (Q : D.CrossingObject) :
    Represents L (h ▷ Q) (contraction X.bimodule.actRight Q.bimodule.actLeft ≫ h.1 ▷ Q.X) := by
  obtain ⟨h1, h2⟩ := represents_id hL X Q
  have h3 := contraction_natural (r := X.bimodule.actRight) (r' := Y.bimodule.actRight)
    (l := Q.bimodule.actLeft) (l' := Q.bimodule.actLeft) (f := h.1) (g := 𝟙 Q.X) h.2.2.1 (by simp)
  rw [tensorHom_id] at h3
  refine ⟨?_, by rw [Category.assoc, h3, reassoc_of% h2]⟩
  have key : ∀ {A A' B B' : C} {c : A ⟶ A} {f : A ⟶ A'} {m : A ⟶ B} {m' : A' ⟶ B'} {f' : B ⟶ B'},
      c ≫ m = m ≫ 𝟙 _ → f ≫ m' = m ≫ f' → (c ≫ f) ≫ m' = m ≫ f' := by
    intro A A' B B' c f m m' f' e1 e2
    rw [Category.assoc, e2, reassoc_of% e1]
  let _ := L
  exact key h1 (Functor.LaxMonoidal.μ_natural_left (CrossingObject.forget D) h Q)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A morphism on the right of a strand that goes on is represented by itself, on the summand. -/
theorem represents_whiskerLeft (hL : D.IsCanonicalStructure θ' L) {X Y : D.CrossingObject}
    (P : D.CrossingObject) (h : X ⟶ Y) :
    Represents L (P ◁ h) (contraction P.bimodule.actRight X.bimodule.actLeft ≫ P.X ◁ h.1) := by
  obtain ⟨h1, h2⟩ := represents_id hL P X
  have h3 := contraction_natural (r := P.bimodule.actRight) (r' := P.bimodule.actRight)
    (l := X.bimodule.actLeft) (l' := Y.bimodule.actLeft) (f := 𝟙 P.X) (g := h.1) (by simp) h.2.1
  rw [id_tensorHom] at h3
  refine ⟨?_, by rw [Category.assoc, h3, reassoc_of% h2]⟩
  have key : ∀ {A A' B B' : C} {c : A ⟶ A} {f : A ⟶ A'} {m : A ⟶ B} {m' : A' ⟶ B'} {f' : B ⟶ B'},
      c ≫ m = m ≫ 𝟙 _ → f ≫ m' = m ≫ f' → (c ≫ f) ≫ m' = m ≫ f' := by
    intro A A' B B' c f m m' f' e1 e2
    rw [Category.assoc, e2, reassoc_of% e1]
  let _ := L
  exact key h1 (Functor.LaxMonoidal.μ_natural_right (CrossingObject.forget D) P h)

/-- A strand on the left of both lines goes on beside the point `α` or `ᾱ`. -/
theorem isPointLabel_beside (hL : D.IsCanonicalStructure θ' L) {X Y : D.CrossingObject}
    (h : X ⟶ Y) (a : Arrow C) :
    (IsPointLabel L 1 ![none, some Y, some X, none] (Arrow.mk h) a ↔
      a = Arrow.mk (contraction X.bimodule.actRight D.bimodule.actLeft ▷ D.T ≫ (α_ _ _ _).hom ≫
        (h.1 ⊗ₘ D.alpha) ≫ (α_ _ _ _).inv)) ∧
    (IsPointLabel L (-1) ![none, some X, some Y, none] (Arrow.mk h) a ↔
      a = Arrow.mk (contraction X.bimodule.actRight D.bimodule.actLeft ▷ D.T ≫ (α_ _ _ _).hom ≫
        (h.1 ⊗ₘ D.alphaBar) ≫ (α_ _ _ _).inv)) := by
  have e0 : Arrow.mk h = Arrow.mk ((ρ_ X).inv ≫ h ▷ 𝟙_ _ ≫ (ρ_ Y).hom) := by simp
  have h1 := (existsUnique_isPointLabel hL ![none, some Y, some X, none]).1 (h ▷ 𝟙_ _)
  have h1' := (existsUnique_isPointLabel hL ![none, some X, some Y, none]).2 (h ▷ 𝟙_ _)
  obtain ⟨e, e1, e2, e3, e4, e5⟩ := hL.unit
  have h2 : IsPointLabel L 1 ![none, some Y, some X, none]
      (Arrow.mk ((ρ_ X).inv ≫ h ▷ 𝟙_ _ ≫ (ρ_ Y).hom)) (Arrow.mk _) :=
    ⟨h ▷ 𝟙_ _, _, _, rfl, represents_whiskerRight hL h _, rfl, crossing_whiskerRight e e2 e3 e4 e5
      (addStrand_none e1 e3) h.1 D.contraction_alpha D.alpha_contraction D.alpha_left⟩
  have h2' : IsPointLabel L (-1) ![none, some X, some Y, none]
      (Arrow.mk ((ρ_ X).inv ≫ h ▷ 𝟙_ _ ≫ (ρ_ Y).hom)) (Arrow.mk _) :=
    ⟨h ▷ 𝟙_ _, _, _, rfl, represents_whiskerRight hL h _, rfl, crossing_whiskerRight e e2 e3 e4 e5
      (addStrand_none e1 e3) h.1 D.contraction_alphaBar D.alphaBar_contraction D.alphaBar_left⟩
  rw [e0]
  exact ⟨⟨fun h3 => h1.unique h3 h2, fun h3 => h3 ▸ h2⟩,
    ⟨fun h3 => h1'.unique h3 h2', fun h3 => h3 ▸ h2'⟩⟩

/-- A strand that crosses both lines crosses the first by `τ̄` and the second by `τ`, and lies on the
left of the point `α` or `ᾱ` between, with the points of the regions. -/
theorem isPointLabel_across (hL : D.IsCanonicalStructure θ' L) {X Y : D.CrossingObject}
    (h : X ⟶ Y) (a : Arrow C) :
    let ψ (X : D.CrossingObject) := actRightBy X.bimodule.actRight D.psi.hom
    (IsPointLabel L 1 ![some X, none, none, some Y] (Arrow.mk h) a ↔
      a = Arrow.mk ((α_ _ _ _).inv ≫ (D.T ◁ ψ X ≫ X.tauBar 1) ▷ D.T ≫ (α_ _ _ _).hom ≫
        (h.1 ⊗ₘ D.weightLeft ▷ D.T ≫ D.alpha) ≫ (α_ _ _ _).inv ≫ (Y.tau 0 ≫ D.T ◁ ψ Y) ▷ D.T ≫
          (α_ _ _ _).hom)) ∧
    (IsPointLabel L (-1) ![some Y, none, none, some X] (Arrow.mk h) a ↔
      a = Arrow.mk ((α_ _ _ _).inv ≫ (D.T ◁ ψ X ≫ X.tauBar 0) ▷ D.T ≫ (α_ _ _ _).hom ≫
        (h.1 ⊗ₘ D.weightLeft ▷ D.T ≫ D.alphaBar) ≫ (α_ _ _ _).inv ≫ (Y.tau 1 ≫ D.T ◁ ψ Y) ▷ D.T ≫
          (α_ _ _ _).hom)) := by
  have e0 : Arrow.mk h = Arrow.mk ((λ_ X).inv ≫ 𝟙_ _ ◁ h ≫ (λ_ Y).hom) := by simp
  have h1 := (existsUnique_isPointLabel hL ![some X, none, none, some Y]).1 (𝟙_ _ ◁ h)
  have h1' := (existsUnique_isPointLabel hL ![some Y, none, none, some X]).2 (𝟙_ _ ◁ h)
  obtain ⟨e, e1, e2, e3, e4, e5⟩ := hL.unit
  have hl (i : Fin 2) (X : D.CrossingObject) :
      D.A ◁ (D.T ◁ actRightBy X.bimodule.actRight D.psi.hom ≫ X.tauBar i) ≫
        actFirstLeft X.bimodule.actLeft D.T = actFirstLeft D.bimodule.actLeft X.X ≫
          D.T ◁ actRightBy X.bimodule.actRight D.psi.hom ≫ X.tauBar i := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← X.tauBar_left i,
      reassoc_of% actFirstLeft_natural_snd]
  have hl' (i : Fin 2) (X : D.CrossingObject) :
      D.A ◁ (X.tau i ≫ D.T ◁ actRightBy X.bimodule.actRight D.psi.hom) ≫
        actFirstLeft D.bimodule.actLeft X.X = actFirstLeft X.bimodule.actLeft D.T ≫
          X.tau i ≫ D.T ◁ actRightBy X.bimodule.actRight D.psi.hom := by
    rw [reassoc_of% X.tau_left i, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      actFirstLeft_natural_snd]
  have h2 : IsPointLabel L 1 ![some X, none, none, some Y]
      (Arrow.mk ((λ_ X).inv ≫ 𝟙_ _ ◁ h ≫ (λ_ Y).hom)) (Arrow.mk _) :=
    ⟨𝟙_ _ ◁ h, _, _, rfl, represents_whiskerLeft hL _ h, rfl,
      crossing_whiskerLeft e e3 (addStrand_none e1 e3) h.2.1 (hl 1 X) (hl' 0 Y)⟩
  have h2' : IsPointLabel L (-1) ![some Y, none, none, some X]
      (Arrow.mk ((λ_ X).inv ≫ 𝟙_ _ ◁ h ≫ (λ_ Y).hom)) (Arrow.mk _) :=
    ⟨𝟙_ _ ◁ h, _, _, rfl, represents_whiskerLeft hL _ h, rfl,
      crossing_whiskerLeft e e3 (addStrand_none e1 e3) h.2.1 (hl 0 X) (hl' 1 Y)⟩
  rw [e0]
  exact ⟨⟨fun h3 => h1.unique h3 h2, fun h3 => h3 ▸ h2⟩,
    ⟨fun h3 => h1'.unique h3 h2', fun h3 => h3 ▸ h2'⟩⟩

end FurtherTheorems.GeneralisedOrbifolds
