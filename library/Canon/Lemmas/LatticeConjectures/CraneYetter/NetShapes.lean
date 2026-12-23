/-
The shapes of the vertices of the dual cellulation, read on nets.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.VertexShapes

/-!
# Vertices of nets of one of the shapes

An open vertex of selected curves whose words are two strands from the root edge, straight into
one leg or into both with an arc between them, is the local model of that shape: the bundle of an
edge with two selected points below is the product of the two points, an edge without selected
points carries the unit.

## Main definitions

* `LatticeConjectures.Modular.pairNetBundle`, `noneNetBundle`: the bundles of such edges.

## Main results

* `LatticeConjectures.Modular.netFamily_threeArc`, `netFamily_keepLeft`, `netFamily_fuseRight`.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

noncomputable section

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {act : P → Bool} {dir : E → D}
  {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {lab : P → M}
  {x₁ x₂ f₁ f₂ s₁ s₂ : Γ.SidePoint L.mid L.corner} {p q r : M × Bool} {e : E}

/-- The bundle of an edge with two selected points, both below, is that of the two points. -/
def pairNetBundle (h : bundleWord L act dir e = below [x₁, x₂]) (hx : pointLabel L lab x₁ = p)
    (hy : pointLabel L lab x₂ = q) :
    netBundle L act dir T lab e ≅ pointObj T p ⊗ pointObj T q :=
  eqToIso (congrArg (wordBundle T (pointLabel L lab)) h) ≪≫ pairBundle hx hy

variable (T lab) in
/-- An edge without selected points carries the unit. -/
def noneNetBundle (h : bundleWord L act dir e = below []) :
    netBundle L act dir T lab e ≅ 𝟙_ T.Obj :=
  eqToIso (congrArg (wordBundle T (pointLabel L lab)) h) ≪≫ noneBundle T (pointLabel L lab)

variable (B : T.Braiding) {d : D} {out : Bool}

/-- The open vertex of a net is that of its words. -/
theorem netFamily_app_eq (d : D) (out : Bool) (a b : T.Obj) :
    (netFamily L act dir lab B d out).app a b =
      (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab out) B
        ⟨bundleWord L act dir (Γ.edge d), bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)),
          bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)),
          cornerWord L act d out⟩).app a b := by
  dsimp only [netFamily, wordFamily, vertexCups, VertexWords.word, VertexWords.cornerIn, vertexWord,
    cornerSheet, netBundle, wordBundle, sheetPair, pointsPair]
  rfl

/-- **Two strands from the root, one into each leg, and an arc between the legs.** -/
theorem netFamily_threeArc (hR : bundleWord L act dir (Γ.edge d) = below [x₁, x₂])
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)) = below [f₁, f₂])
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)) = below [s₁, s₂])
    (hC : cornerWord L act d out = fun _ => [])
    (hp : pointLabel L lab x₁ = p) (hq : pointLabel L lab x₂ = q)
    (hr : pointLabel L lab f₂ = r) (c₁ : vertexChord L out (joinPoint x₁) = f₁)
    (c₂ : vertexChord L out (joinPoint x₂) = s₂) (c : vertexChord L out f₂ = s₁)
    (hf₁ : pointLabel L lab f₁ = p) (hs₁ : pointLabel L lab s₁ = opposite r)
    (hs₂ : pointLabel L lab s₂ = q)
    (hl : [joinPoint x₂, joinPoint x₁, f₁, f₂, s₁, s₂].Nodup)
    [ExactPairing (pointObj T r) (pointObj T (opposite r))]
    (hη : η_ (pointObj T r) (pointObj T (opposite r)) = cup r) (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((pairNetBundle h₁ hf₁ hr).hom ▷ a) ⊗ₘ ((pairNetBundle h₂ hs₁ hs₂).hom ▷ b)) =
      (pairNetBundle hR hp hq).hom ▷ (a ⊗ b) ≫
        LocalModel.threeArc (pointObj T p) (pointObj T q) a b
          (Y := pointObj T r) (Y' := pointObj T (opposite r)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have key : ∀ {wR w₁ w₂ : Bool → List (Γ.SidePoint L.mid L.corner)}
      {wC : Fin 3 → List (Γ.SidePoint L.mid L.corner)}
      (eR : wR = below [x₁, x₂]) (e₁ : w₁ = below [f₁, f₂]) (e₂ : w₂ = below [s₁, s₂]),
      wC = (fun _ => []) →
      (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab out) B
          ⟨wR, w₁, w₂, wC⟩).app a b ≫
        (((eqToIso (congrArg (wordBundle T _) e₁) ≪≫ pairBundle hf₁ hr).hom ▷ a) ⊗ₘ
          ((eqToIso (congrArg (wordBundle T _) e₂) ≪≫ pairBundle hs₁ hs₂).hom ▷ b)) =
        (eqToIso (congrArg (wordBundle T _) eR) ≪≫ pairBundle hp hq).hom ▷ (a ⊗ b) ≫
          LocalModel.threeArc (pointObj T p) (pointObj T q) a b
            (Y := pointObj T r) (Y' := pointObj T (opposite r)) := by
    intro wR w₁ w₂ wC eR e₁ e₂ eC
    subst eR e₁ e₂ eC
    simp only [eqToIso_refl, Iso.refl_trans]
    exact wordFamily_threeArc (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab out) B hp hq hr c₁ c₂ c hf₁ hs₁ hs₂ hl hη a b
  rw [netFamily_app_eq]
  exact key hR h₁ h₂ hC

/-- **Two strands from the root into the first leg.** -/
theorem netFamily_keepLeft (hR : bundleWord L act dir (Γ.edge d) = below [x₁, x₂])
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)) = below [f₁, f₂])
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)) = below [])
    (hC : cornerWord L act d out = fun _ => [])
    (hp : pointLabel L lab x₁ = p) (hq : pointLabel L lab x₂ = q)
    (c₁ : vertexChord L out (joinPoint x₁) = f₁) (c₂ : vertexChord L out (joinPoint x₂) = f₂)
    (hf₁ : pointLabel L lab f₁ = p) (hf₂ : pointLabel L lab f₂ = q)
    (hl : [joinPoint x₂, joinPoint x₁, f₁, f₂].Nodup) (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((pairNetBundle h₁ hf₁ hf₂).hom ▷ a) ⊗ₘ ((noneNetBundle T lab h₂).hom ▷ b)) =
      (pairNetBundle hR hp hq).hom ▷ (a ⊗ b) ≫
        LocalModel.keepLeft (pointObj T p ⊗ pointObj T q) a b := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have key : ∀ {wR w₁ w₂ : Bool → List (Γ.SidePoint L.mid L.corner)}
      {wC : Fin 3 → List (Γ.SidePoint L.mid L.corner)}
      (eR : wR = below [x₁, x₂]) (e₁ : w₁ = below [f₁, f₂]) (e₂ : w₂ = below []),
      wC = (fun _ => []) →
      (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab out) B
          ⟨wR, w₁, w₂, wC⟩).app a b ≫
        (((eqToIso (congrArg (wordBundle T _) e₁) ≪≫ pairBundle hf₁ hf₂).hom ▷ a) ⊗ₘ
          ((eqToIso (congrArg (wordBundle T _) e₂) ≪≫ noneBundle T _).hom ▷ b)) =
        (eqToIso (congrArg (wordBundle T _) eR) ≪≫ pairBundle hp hq).hom ▷ (a ⊗ b) ≫
          LocalModel.keepLeft (pointObj T p ⊗ pointObj T q) a b := by
    intro wR w₁ w₂ wC eR e₁ e₂ eC
    subst eR e₁ e₂ eC
    simp only [eqToIso_refl, Iso.refl_trans]
    exact wordFamily_keepLeft (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab out) B hp hq c₁ c₂ hf₁ hf₂ hl a b
  rw [netFamily_app_eq]
  exact key hR h₁ h₂ hC

/-- **Two strands from the root into the second leg, under the first.** -/
theorem netFamily_fuseRight (hR : bundleWord L act dir (Γ.edge d) = below [x₁, x₂])
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)) = below [])
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)) = below [s₁, s₂])
    (hC : cornerWord L act d out = fun _ => [])
    (hp : pointLabel L lab x₁ = p) (hq : pointLabel L lab x₂ = q)
    (c₁ : vertexChord L out (joinPoint x₁) = s₁) (c₂ : vertexChord L out (joinPoint x₂) = s₂)
    (hs₁ : pointLabel L lab s₁ = p) (hs₂ : pointLabel L lab s₂ = q)
    (hl : [joinPoint x₂, joinPoint x₁, s₁, s₂].Nodup) (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((noneNetBundle T lab h₁).hom ▷ a) ⊗ₘ ((pairNetBundle h₂ hs₁ hs₂).hom ▷ b)) =
      (pairNetBundle hR hp hq).hom ▷ (a ⊗ b) ≫
        adjointHom (LocalModel.fuseRight (pointObj T p ⊗ pointObj T q) a b) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have key : ∀ {wR w₁ w₂ : Bool → List (Γ.SidePoint L.mid L.corner)}
      {wC : Fin 3 → List (Γ.SidePoint L.mid L.corner)}
      (eR : wR = below [x₁, x₂]) (e₁ : w₁ = below []) (e₂ : w₂ = below [s₁, s₂]),
      wC = (fun _ => []) →
      (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab out) B
          ⟨wR, w₁, w₂, wC⟩).app a b ≫
        (((eqToIso (congrArg (wordBundle T _) e₁) ≪≫ noneBundle T _).hom ▷ a) ⊗ₘ
          ((eqToIso (congrArg (wordBundle T _) e₂) ≪≫ pairBundle hs₁ hs₂).hom ▷ b)) =
        (eqToIso (congrArg (wordBundle T _) eR) ≪≫ pairBundle hp hq).hom ▷ (a ⊗ b) ≫
          adjointHom (LocalModel.fuseRight (pointObj T p ⊗ pointObj T q) a b) := by
    intro wR w₁ w₂ wC eR e₁ e₂ eC
    subst eR e₁ e₂ eC
    simp only [eqToIso_refl, Iso.refl_trans]
    exact wordFamily_fuseRight (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab out) B hp hq c₁ c₂ hs₁ hs₂ hl a b
  rw [netFamily_app_eq]
  exact key hR h₁ h₂ hC

end

end LatticeConjectures.Modular
