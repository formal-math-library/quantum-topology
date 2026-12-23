import Canon.Lemmas.LatticeConjectures.CraneYetter.LoopGauge
import Canon.Lemmas.LatticeConjectures.CraneYetter.NetShapes
import Canon.Lemmas.LatticeConjectures.Modular.RingKill

/-!
# The shapes with an arc, or none, read on the labels of loops

Through the passage from the points of loops to their labels, two strands from the root with an
arc between the legs are the arc of the labels, and its adjoint the fused arc of the reversed
pairing; two strands that stay on the first leg stay there.

## Main results

* `LatticeConjectures.LocalModel.threeArc_naturality`, `keepLeft_naturality`: change of the
  strands.
* `LatticeConjectures.Modular.adjointHom_threeArc`: the arc seen from below.
* `LatticeConjectures.Modular.netFamily_threeArc_loop`, `netFamily_keepLeft_loop`: the shapes on
  nets, on labels.
-/

open CategoryTheory MonoidalCategory BraidedCategory FusionTheory CombinatorialMapB

universe v u

namespace LatticeConjectures.LocalModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Strands that stay on the first leg may be changed before or after. -/
theorem keepLeft_naturality {Z Z' : C} (f : Z ⟶ Z') (a b : C) :
    keepLeft Z a b ≫ ((f ▷ a) ⊗ₘ (𝟙 (𝟙_ C) ▷ b)) = f ▷ (a ⊗ b) ≫ keepLeft Z' a b := by
  simp only [keepLeft]
  monoidal

variable [BraidedCategory C]

/-- The strands and the arc between the legs may be changed before or after. -/
theorem threeArc_naturality {P P' S S' Y Y' W W' : C} [ExactPairing Y Y'] [ExactPairing W W']
    (φ : P ⟶ P') (ψ : S ⟶ S') (e : Y ⟶ W) (e' : Y' ⟶ W') (h : η_ Y Y' ≫ (e ⊗ₘ e') = η_ W W')
    (a b : C) :
    threeArc P S a b (Y := Y) (Y' := Y') ≫ (((φ ⊗ₘ e) ▷ a) ⊗ₘ ((e' ⊗ₘ ψ) ▷ b)) =
      (φ ⊗ₘ ψ) ▷ (a ⊗ b) ≫ threeArc P' S' a b (Y := W) (Y' := W') := by
  rw [threeArc, threeArc, ← h]
  simp only [tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ η_ Y Y' ▷ (S ⊗ a ⊗ b) ⊗≫
        ((P ⊗ Y) ◁ ((β_ a (Y' ⊗ S)).inv ▷ b) ≫ (φ ▷ Y) ▷ ((a ⊗ (Y' ⊗ S)) ⊗ b)) ⊗≫
        P' ◁ (e ▷ (a ⊗ (Y' ⊗ S)) ≫ W ◁ a ◁ (e' ▷ S ≫ W' ◁ ψ)) ▷ b ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ η_ Y Y' ▷ (S ⊗ a ⊗ b) ⊗≫
        (φ ▷ Y) ▷ ((Y' ⊗ S) ⊗ a ⊗ b) ⊗≫
        P' ◁ (Y ◁ ((β_ a (Y' ⊗ S)).inv ≫ a ◁ (e' ▷ S ≫ W' ◁ ψ)) ≫
          e ▷ (a ⊗ (W' ⊗ S'))) ▷ b ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange e]
      monoidal
    _ = 𝟙 _ ⊗≫ (P ◁ η_ Y Y' ≫ φ ▷ (Y ⊗ Y')) ▷ (S ⊗ a ⊗ b) ⊗≫
        P' ◁ (Y ◁ (e' ▷ S ≫ W' ◁ ψ) ▷ a ≫ (Y ◁ (β_ a (W' ⊗ S')).inv ≫
          e ▷ (a ⊗ (W' ⊗ S')))) ▷ b ⊗≫ 𝟙 _ := by
      rw [← braiding_inv_naturality_left]
      monoidal
    _ = 𝟙 _ ⊗≫ φ ▷ (S ⊗ a ⊗ b) ⊗≫
        P' ◁ (η_ Y Y' ▷ S ⊗≫ Y ◁ e' ▷ S ⊗≫ (Y ◁ (W' ◁ ψ) ≫ e ▷ (W' ⊗ S'))) ▷ (a ⊗ b) ⊗≫
        P' ◁ W ◁ (β_ a (W' ⊗ S')).inv ▷ b ⊗≫ 𝟙 _ := by
      rw [whisker_exchange φ, whisker_exchange e]
      monoidal
    _ = 𝟙 _ ⊗≫ φ ▷ (S ⊗ a ⊗ b) ⊗≫
        P' ◁ ((η_ Y Y' ≫ (Y ◁ e' ≫ e ▷ W')) ▷ S ≫ (W ⊗ W') ◁ ψ) ▷ (a ⊗ b) ⊗≫
        P' ◁ W ◁ (β_ a (W' ⊗ S')).inv ▷ b ⊗≫ 𝟙 _ := by
      rw [whisker_exchange e (W' ◁ ψ)]
      monoidal
    _ = _ := by
      rw [whisker_exchange e e', ← whisker_exchange]
      monoidal

end LatticeConjectures.LocalModel

namespace LatticeConjectures.Modular

open LocalModel

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- The arc between the legs, seen from below. -/
theorem adjointHom_threeArc {Y Y' : T.Obj} [ExactPairing Y Y'] [ExactPairing Y' Y]
    (h : adjointHom (η_ Y Y') = ε_ Y' Y) (P S a b : T.Obj) :
    letI := B.braidedCategory
    adjointHom (threeArc P S a b (Y := Y) (Y' := Y')) =
      fuseThreeArc P S a b (Y := Y) (Y' := Y') := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have e : threeArc P S a b (Y := Y) (Y' := Y') =
      (P ◁ (λ_ S).inv) ▷ (a ⊗ b) ≫ (P ◁ η_ Y Y' ▷ S) ▷ (a ⊗ b) ≫
        ((P ◁ (α_ Y Y' S).hom ≫ (α_ P Y (Y' ⊗ S)).inv) ▷ (a ⊗ b)) ≫ (α_ (P ⊗ Y) _ _).hom ≫
        (P ⊗ Y) ◁ ((α_ _ a b).inv ≫ (β_ a (Y' ⊗ S)).inv ▷ b ≫ (α_ a _ b).hom) ≫
        (α_ (P ⊗ Y) a _).inv := by
    simp only [threeArc]
    monoidal
  rw [e, fuseThreeArc, ← h]
  simp only [adjointHom_comp, adjointHom_whiskerRight, adjointHom_whiskerLeft,
    adjointHom_associator_hom, adjointHom_associator_inv, adjointHom_braiding_inv B,
    adjointHom_leftUnitor_inv, Category.assoc]
  monoidal

section Net

noncomputable section

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {Pq : Type*} {L : PlaquetteCurves Γ Pq} {act : Pq → Bool} {dir : E → D} {lab : Pq → M}
  {x₁ x₂ f₁ f₂ s₁ s₂ : Γ.SidePoint L.mid L.corner} {bx bm bz : Bool} {x m z : M} {d : D}
  {out : Bool}

attribute [local instance] labelPairing

/-- **Strands of two loops from the root, one into each leg, and an arc of a third.** -/
theorem netFamily_threeArc_loop (hR : bundleWord L act dir (Γ.edge d) = below [x₁, x₂])
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)) = below [f₁, f₂])
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)) = below [s₁, s₂])
    (hC : cornerWord L act d out = fun _ => [])
    (hx : pointLabel L lab x₁ = opposite (loopSeen T bx x))
    (hz : pointLabel L lab x₂ = loopSeen T bz z) (hm : pointLabel L lab f₂ = loopSeen T bm m)
    (c₁ : vertexChord L out (joinPoint x₁) = f₁) (c₂ : vertexChord L out (joinPoint x₂) = s₂)
    (c : vertexChord L out f₂ = s₁) (hf₁ : pointLabel L lab f₁ = opposite (loopSeen T bx x))
    (hs₁ : pointLabel L lab s₁ = opposite (loopSeen T bm m))
    (hs₂ : pointLabel L lab s₂ = loopSeen T bz z)
    (hl : [joinPoint x₂, joinPoint x₁, f₁, f₂, s₁, s₂].Nodup) (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((pairNetBundle h₁ hf₁ hm ≪≫ (loopBackIso T bx x ⊗ᵢ loopIso T bm m)).hom ▷ a) ⊗ₘ
          ((pairNetBundle h₂ hs₁ hs₂ ≪≫ (loopBackIso T bm m ⊗ᵢ loopIso T bz z)).hom ▷ b)) =
      (pairNetBundle hR hx hz ≪≫ (loopBackIso T bx x ⊗ᵢ loopIso T bz z)).hom ▷ (a ⊗ b) ≫
        threeArc (simpleObj T (T.dual x)) (simpleObj T z) a b
          (Y := simpleObj T m) (Y' := simpleObj T (T.dual m)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let _ : ExactPairing (pointObj T (loopSeen T bm m)) (pointObj T (opposite (loopSeen T bm m))) :=
    exactPairingCongr (loopIso T bm m) (loopBackIso T bm m)
  have hη : η_ (pointObj T (loopSeen T bm m)) (pointObj T (opposite (loopSeen T bm m))) =
      cup (loopSeen T bm m) := by
    change (labelCoevaluation m ≫ simpleObj T m ◁ (loopBackIso T bm m).inv) ≫
      (loopIso T bm m).inv ▷ _ = _
    rw [← cup_loopSeen bm m, Category.assoc, Category.assoc, ← tensorHom_def',
      tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id, Category.comp_id]
  simp only [Iso.trans_hom, tensorIso_hom, comp_whiskerRight, ← tensorHom_comp_tensorHom]
  rw [reassoc_of% netFamily_threeArc B hR h₁ h₂ hC hx hz hm c₁ c₂ c hf₁ hs₁ hs₂ hl hη a b,
    threeArc_naturality (h := show η_ _ _ ≫ _ = η_ (simpleObj T m) (simpleObj T (T.dual m)) from
      hη ▸ cup_loopSeen bm m)]
  rw [Category.assoc]

/-- **Strands of two loops from the root into the first leg.** -/
theorem netFamily_keepLeft_loop (hR : bundleWord L act dir (Γ.edge d) = below [x₁, x₂])
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)) = below [f₁, f₂])
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)) = below [])
    (hC : cornerWord L act d out = fun _ => [])
    (hx : pointLabel L lab x₁ = opposite (loopSeen T bx x))
    (hz : pointLabel L lab x₂ = loopSeen T bz z)
    (c₁ : vertexChord L out (joinPoint x₁) = f₁) (c₂ : vertexChord L out (joinPoint x₂) = f₂)
    (hf₁ : pointLabel L lab f₁ = opposite (loopSeen T bx x))
    (hf₂ : pointLabel L lab f₂ = loopSeen T bz z)
    (hl : [joinPoint x₂, joinPoint x₁, f₁, f₂].Nodup) (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((pairNetBundle h₁ hf₁ hf₂ ≪≫ (loopBackIso T bx x ⊗ᵢ loopIso T bz z)).hom ▷ a) ⊗ₘ
          ((noneNetBundle T lab h₂).hom ▷ b)) =
      (pairNetBundle hR hx hz ≪≫ (loopBackIso T bx x ⊗ᵢ loopIso T bz z)).hom ▷ (a ⊗ b) ≫
        keepLeft (simpleObj T (T.dual x) ⊗ simpleObj T z) a b := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp only [Iso.trans_hom, tensorIso_hom, comp_whiskerRight, Category.assoc]
  rw [← keepLeft_naturality ((loopBackIso T bx x).hom ⊗ₘ (loopIso T bz z).hom),
    ← reassoc_of% netFamily_keepLeft B hR h₁ h₂ hC hx hz c₁ c₂ hf₁ hf₂ hl a b,
    tensorHom_comp_tensorHom, id_whiskerRight, Category.comp_id]

end

end Net

end LatticeConjectures.Modular
