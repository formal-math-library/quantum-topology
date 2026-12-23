/-
Squares over a 1-morphism that factor the naturality squares of a transformation.
-/
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ClassTransformation

/-!
# Squares that factor a transformation

Let `φ : G ⟶ F` and `ψ : G ⟶ F'` be transformations, and let `t` be a 1-morphism from `F R` to
`F' R` with `φ_R ≫ t ≅ ψ_R`. Squares over `t` at endomorphisms of `R` factor `ψ` when their pasting
with the squares of `φ` is a square of `ψ`. If 2-morphisms after `φ_R` are determined by their
whiskering, such squares inherit the laws of `ψ`.

## Main results

* `FurtherProofs.EmergentFermions.factor_naturality`,
  `FurtherProofs.EmergentFermions.factor_comp`: they are natural and multiplicative.
* `FurtherProofs.EmergentFermions.pasteOver_comm_of_factor`: they commute in pastings with the
  2-morphisms over `t` that the squares of `ψ` pass.
-/

universe w v v₁ u u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- A whiskering on the left is cancelled from a cube when the whiskering is injective. -/
theorem squareComm_of_whiskerLeft {D : Type u₁} [Bicategory.{w, v₁} D] {a b a' b' a₀ a₀' : D}
    {p : a ⟶ a'} {q : b ⟶ b'} {p₀ : a₀ ⟶ a₀'} {z : a₀ ⟶ a} {z' : a₀' ⟶ a'} (s : p₀ ≫ z' ≅ z ≫ p)
    (hz : ∀ {f g : a ⟶ b'} {η θ : f ⟶ g}, z ◁ η = z ◁ θ → η = θ) {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {n₁ : p ≫ x' ≅ x ≫ q} {n₂ : p ≫ y' ≅ y ≫ q} {σ : x ⟶ y} {σ' : x' ⟶ y'}
    (h : SquareComm (pasteNat s n₁) (pasteNat s n₂) (z ◁ σ) (z' ◁ σ')) : SquareComm n₁ n₂ σ σ' := by
  unfold SquareComm at *
  apply hz
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at h
  rw [← cancel_epi ((α_ p₀ z' x').inv ≫ s.hom ▷ x' ≫ (α_ z p x').hom),
    ← cancel_mono (α_ z y q).inv]
  calc _ = p₀ ◁ z' ◁ σ' ≫ (α_ p₀ z' y').inv ≫ s.hom ▷ y' ≫ (α_ z p y').hom ≫
        z ◁ n₂.hom ≫ (α_ z y q).inv := by
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]; bicategory
    _ = _ := by rw [h]; bicategory

variable {M : Type u} [Bicategory.{w, v} M] {D : Type u₁} [Bicategory.{w, v₁} D]
  {G G' F F' : M ⥤ᵖ D} {R : M} {φ : G ⟶ F} {t : F.obj R ⟶ F'.obj R}

section Factor

variable {ψ : G ⟶ F'} {γ : φ.app R ≫ t ≅ ψ.app R}

/-- The whiskering of a square over `t` that factors `ψ`. -/
theorem whiskerLeft_square {c : R ⟶ R} {x : F.map c ≫ t ≅ t ≫ F'.map c}
    (h : SquareComm (pasteNat (φ.naturality c) x) (ψ.naturality c) γ.hom γ.hom) :
    φ.app R ◁ x.hom = (α_ _ _ _).inv ≫ (φ.naturality c).inv ▷ t ≫ (α_ _ _ _).hom ≫
      G.map c ◁ γ.hom ≫ (ψ.naturality c).hom ≫ γ.inv ▷ F'.map c ≫ (α_ _ _ _).hom := by
  unfold SquareComm at h
  rw [reassoc_of% h, hom_inv_whiskerRight_assoc]
  simp [pasteNat]

/-- Squares over `t` that factor a transformation are natural. -/
theorem factor_naturality (hφ : ∀ {T : D} {p q : F.obj R ⟶ T} {η θ : p ⟶ q},
      φ.app R ◁ η = φ.app R ◁ θ → η = θ) {c d : R ⟶ R} {x : F.map c ≫ t ≅ t ≫ F'.map c}
    {y : F.map d ≫ t ≅ t ≫ F'.map d}
    (hx : SquareComm (pasteNat (φ.naturality c) x) (ψ.naturality c) γ.hom γ.hom)
    (hy : SquareComm (pasteNat (φ.naturality d) y) (ψ.naturality d) γ.hom γ.hom) (η : c ⟶ d) :
    F.map₂ η ▷ t ≫ y.hom = x.hom ≫ t ◁ F'.map₂ η := by
  apply hφ
  have h : φ.app R ◁ F.map₂ η ≫ (φ.naturality d).inv =
      (φ.naturality c).inv ≫ G.map₂ η ▷ φ.app R := by
    rw [Iso.comp_inv_eq, Category.assoc, φ.naturality_naturality, Iso.inv_hom_id_assoc]
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, whiskerLeft_square hx,
    whiskerLeft_square hy, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h,
    comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    ψ.naturality_naturality_assoc]
  simp [whisker_exchange_assoc]

/-- Squares over `t` that factor a transformation are multiplicative. -/
theorem factor_comp (hφ : ∀ {T : D} {p q : F.obj R ⟶ T} {η θ : p ⟶ q},
      φ.app R ◁ η = φ.app R ◁ θ → η = θ) {c d : R ⟶ R} {x : F.map c ≫ t ≅ t ≫ F'.map c}
    {y : F.map d ≫ t ≅ t ≫ F'.map d} {z : F.map (c ≫ d) ≫ t ≅ t ≫ F'.map (c ≫ d)}
    (hx : SquareComm (pasteNat (φ.naturality c) x) (ψ.naturality c) γ.hom γ.hom)
    (hy : SquareComm (pasteNat (φ.naturality d) y) (ψ.naturality d) γ.hom γ.hom)
    (hz : SquareComm (pasteNat (φ.naturality (c ≫ d)) z) (ψ.naturality (c ≫ d)) γ.hom γ.hom) :
    z.hom = pasteOver x.hom y.hom := by
  apply hφ
  rw [whiskerLeft_square hz, pasteOver, φ.naturality_comp_inv, ψ.naturality_comp_hom]
  symm
  calc _ = 𝟙 _ ⊗≫ φ.app R ◁ (F.mapComp c d).hom ▷ t ⊗≫ (φ.app R ≫ F.map c) ◁ y.hom ⊗≫
        (φ.app R ◁ x.hom) ▷ F'.map d ⊗≫ φ.app R ◁ t ◁ (F'.mapComp c d).inv := by bicategory
    _ = 𝟙 _ ⊗≫ φ.app R ◁ (F.mapComp c d).hom ▷ t ⊗≫ ((φ.app R ≫ F.map c) ◁ y.hom ≫
          (φ.naturality c).inv ▷ (t ≫ F'.map d)) ⊗≫ G.map c ◁ γ.hom ▷ F'.map d ⊗≫
            (ψ.naturality c).hom ▷ F'.map d ⊗≫ γ.inv ▷ F'.map c ▷ F'.map d ⊗≫
              φ.app R ◁ t ◁ (F'.mapComp c d).inv := by
        rw [whiskerLeft_square hx]; bicategory
    _ = 𝟙 _ ⊗≫ φ.app R ◁ (F.mapComp c d).hom ▷ t ⊗≫ (φ.naturality c).inv ▷ F.map d ▷ t ⊗≫
          G.map c ◁ (φ.app R ◁ y.hom) ⊗≫ G.map c ◁ γ.hom ▷ F'.map d ⊗≫
            (ψ.naturality c).hom ▷ F'.map d ⊗≫ γ.inv ▷ F'.map c ▷ F'.map d ⊗≫
              φ.app R ◁ t ◁ (F'.mapComp c d).inv := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ φ.app R ◁ (F.mapComp c d).hom ▷ t ⊗≫ (φ.naturality c).inv ▷ F.map d ▷ t ⊗≫
          G.map c ◁ (φ.naturality d).inv ▷ t ⊗≫ G.map c ◁ G.map d ◁ γ.hom ⊗≫
            G.map c ◁ (ψ.naturality d).hom ⊗≫ G.map c ◁ (γ.inv ≫ γ.hom) ▷ F'.map d ⊗≫
              (ψ.naturality c).hom ▷ F'.map d ⊗≫ γ.inv ▷ F'.map c ▷ F'.map d ⊗≫
                φ.app R ◁ t ◁ (F'.mapComp c d).inv := by
        rw [whiskerLeft_square hy]; bicategory
    _ = 𝟙 _ ⊗≫ φ.app R ◁ (F.mapComp c d).hom ▷ t ⊗≫ (φ.naturality c).inv ▷ F.map d ▷ t ⊗≫
          G.map c ◁ (φ.naturality d).inv ▷ t ⊗≫ ((G.mapComp c d).inv ≫ (G.mapComp c d).hom) ▷
            (φ.app R ≫ t) ⊗≫ (G.map c ≫ G.map d) ◁ γ.hom ⊗≫ G.map c ◁ (ψ.naturality d).hom ⊗≫
              (ψ.naturality c).hom ▷ F'.map d ⊗≫ (γ.inv ▷ (F'.map c ≫ F'.map d) ≫
                (φ.app R ≫ t) ◁ (F'.mapComp c d).inv) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ φ.app R ◁ (F.mapComp c d).hom ▷ t ⊗≫ (φ.naturality c).inv ▷ F.map d ▷ t ⊗≫
          G.map c ◁ (φ.naturality d).inv ▷ t ⊗≫ (G.mapComp c d).inv ▷ (φ.app R ≫ t) ⊗≫
            ((G.mapComp c d).hom ▷ (φ.app R ≫ t) ≫ (G.map c ≫ G.map d) ◁ γ.hom) ⊗≫
              G.map c ◁ (ψ.naturality d).hom ⊗≫ (ψ.naturality c).hom ▷ F'.map d ⊗≫
                ψ.app R ◁ (F'.mapComp c d).inv ⊗≫ γ.inv ▷ F'.map (c ≫ d) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange γ.inv]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Factor

/-- A square that passes a 2-morphism over `t` commutes with it in pastings. -/
theorem pasteOver_comm_of_squareComm {n b : R ⟶ R} {s : n ≫ b ≅ b ≫ n}
    {σ : F.map n ≫ t ≅ t ≫ F'.map n} {τ : F.map b ≫ t ⟶ t ≫ F'.map b}
    (h : SquareComm (pasteNat (F.mapSquare s) σ) (pasteNat σ (F'.mapSquare s)) τ τ) :
    F.map₂ s.hom ▷ t ≫ pasteOver τ σ.hom = pasteOver σ.hom τ ≫ t ◁ F'.map₂ s.hom := by
  unfold SquareComm at h
  have h' := congrArg (fun z => (F.mapComp n b).hom ▷ t ≫ (α_ _ _ _).hom ≫ z ≫ (α_ _ _ _).hom ≫
    t ◁ (F'.mapComp b n).inv) h
  simpa [pasteNat, Pseudofunctor.mapSquare, pasteOver] using h'.symm

/-- A square over `t` at `n` that factors a transformation `h ≫ φ'` commutes in pastings with every
2-morphism over `t` at `b`, if the squares of `h ≫ φ'` pass all 2-morphisms there. -/
theorem pasteOver_comm_of_factor {φ' : G' ⟶ F'} {h : G ⟶ G'} {n b : R ⟶ R}
    {γ : φ.app R ≫ t ≅ h.app R ≫ φ'.app R}
    (hφ : ∀ {T : D} {p q : F.obj R ⟶ T} {η θ : p ⟶ q}, φ.app R ◁ η = φ.app R ◁ θ → η = θ)
    (s : n ≫ b ≅ b ≫ n) {σ : F.map n ≫ t ≅ t ≫ F'.map n}
    (hσ : SquareComm (pasteNat (φ.naturality n) σ) (pasteNat (h.naturality n) (φ'.naturality n))
      γ.hom γ.hom)
    (H : ∀ ζ : h.app R ≫ G'.map b ≫ φ'.app R ⟶ h.app R ≫ G'.map b ≫ φ'.app R,
      SquareComm (pasteNat (h.naturality n) (pasteNat (G'.mapSquare s) (φ'.naturality n)))
        (pasteNat (h.naturality n) (pasteNat (G'.mapSquare s) (φ'.naturality n))) ζ ζ)
    (τ : F.map b ≫ t ⟶ t ≫ F'.map b) :
    F.map₂ s.hom ▷ t ≫ pasteOver τ σ.hom = pasteOver σ.hom τ ≫ t ◁ F'.map₂ s.hom := by
  refine pasteOver_comm_of_squareComm (squareComm_of_whiskerLeft (φ.naturality n) hφ ?_)
  let i : φ.app R ≫ F.map b ≫ t ≅ h.app R ≫ G'.map b ≫ φ'.app R :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (φ.naturality b).symm t ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (G.map b) γ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (h.naturality b) _ ≪≫
        α_ _ _ _
  let i' : φ.app R ≫ t ≫ F'.map b ≅ h.app R ≫ G'.map b ≫ φ'.app R :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso γ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (φ'.naturality b).symm
  have hi : SquareComm (pasteNat (φ.naturality n) (pasteNat (F.mapSquare s) σ))
      (pasteNat (h.naturality n) (pasteNat (G'.mapSquare s) (φ'.naturality n))) i.hom i.hom :=
    (SquareComm.associator_inv _ _ _).comp <|
      ((φ.naturality_inv_squareComm s).whiskerRight σ).comp <|
      (SquareComm.associator_hom _ _ _).comp <| (hσ.whiskerLeft (G.mapSquare s)).comp <|
      (SquareComm.associator_inv _ _ _).comp <|
      ((h.naturality_squareComm s).whiskerRight _).comp <| SquareComm.associator_hom _ _ _
  have hi' : SquareComm (pasteNat (φ.naturality n) (pasteNat σ (F'.mapSquare s)))
      (pasteNat (h.naturality n) (pasteNat (G'.mapSquare s) (φ'.naturality n))) i'.hom i'.hom :=
    (SquareComm.associator_inv _ _ _).comp <| (hσ.whiskerRight _).comp <|
      (SquareComm.associator_hom _ _ _).comp <| (φ'.naturality_inv_squareComm s).whiskerLeft _
  have := hi.comp ((H (i.inv ≫ φ.app R ◁ τ ≫ i'.hom)).comp (hi'.inv i' i'))
  simpa using this

end FurtherProofs.EmergentFermions

end
