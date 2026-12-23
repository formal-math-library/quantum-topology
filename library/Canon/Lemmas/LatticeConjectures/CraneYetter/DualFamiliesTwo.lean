/-
The vertices of a tetrahedron with the lifted vertex in the third place, at labels.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.CornerNetShapes
import Canon.Lemmas.LatticeConjectures.CraneYetter.LoopGauge
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualFamilies
import Canon.Lemmas.LatticeConjectures.CraneYetter.IdleFace
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageModel
import Canon.Lemmas.LatticeConjectures.CraneYetter.TetrahedronValue
import Canon.Lemmas.LatticeConjectures.Modular.RingKill

/-!
# The nets at a tetrahedron at the third place of a vertex

The two vertices of a tetrahedron whose third vertex is lifted carry, for the loops of its three
edges there, the arc round the corner into the inner edge and the two strands turning round the
corner out of it.

## Main results

* `LatticeConjectures.Modular.netFamily_arcFirst_loop`,
  `LatticeConjectures.Modular.netFamily_cornerSecond_loop`: the two shapes on labels.
* `LatticeConjectures.DualCellulation.Gluing.exists_innerFamily_thirdPlace`: the two vertices.
* `LatticeConjectures.tetEntry_thirdPlace`: the factor of the tetrahedron.
-/

open CategoryTheory MonoidalCategory BraidedCategory FusionTheory

universe v u w

namespace LatticeConjectures

namespace LocalModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {Y Y' Y₂ Y₂' R R₂ S S₂ a b : C}

/-- The strands turning round the corner may be read through changes of the two strands. -/
theorem cornerTwo_naturality (g : R ⟶ R₂) (h : S ⟶ S₂) :
    (h ⊗ₘ g) ▷ (a ⊗ b) ≫ cornerTwo R₂ S₂ a b =
      cornerTwo R S a b ≫ (𝟙 _ ⊗ₘ ((g ⊗ₘ h) ▷ b)) := by
  simp only [cornerTwo, MonoidalCategory.tensorHom_def, id_whiskerRight, Category.id_comp]
  calc
    _ = 𝟙 _ ⊗≫ h ▷ R ▷ a ▷ b ⊗≫ S₂ ◁ (g ▷ a ≫ (β_ R₂ a).hom) ▷ b ⊗≫
        (β_ (a ⊗ R₂) S₂).inv ▷ b ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (h ▷ (R ⊗ a) ≫ S₂ ◁ (β_ R a).hom) ▷ b ⊗≫
        (S₂ ◁ (a ◁ g) ≫ (β_ (a ⊗ R₂) S₂).inv) ▷ b ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ S ◁ (β_ R a).hom ▷ b ⊗≫
        (h ▷ (a ⊗ R) ≫ (β_ (a ⊗ R) S₂).inv) ▷ b ⊗≫ a ◁ (g ▷ S₂ ▷ b) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, braiding_inv_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ S ◁ (β_ R a).hom ▷ b ⊗≫ (β_ (a ⊗ R) S).inv ▷ b ⊗≫
        a ◁ ((R ◁ h ≫ g ▷ S₂) ▷ b) ⊗≫ 𝟙 _ := by rw [braiding_inv_naturality_left]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The arc round the corner may be read through changes of the strands that keep its cap. -/
theorem fuseCornerCross_naturality [ExactPairing Y' Y] [ExactPairing Y₂' Y₂] (f : Y ⟶ Y₂)
    (f' : Y' ⟶ Y₂') (g : R ⟶ R₂) (h : S ⟶ S₂) (hf : (f ⊗ₘ f') ≫ ε_ Y₂' Y₂ = ε_ Y' Y) :
    ((f ⊗ₘ g) ▷ a ⊗ₘ (f' ⊗ₘ h) ▷ b) ≫ fuseCornerCross (Y := Y₂) (Y' := Y₂') R₂ S₂ a b =
      fuseCornerCross (Y := Y) (Y' := Y') R S a b ≫ (h ⊗ₘ g) ▷ (a ⊗ b) := by
  simp only [fuseCornerCross]
  have h₁ : ((f ⊗ₘ g) ▷ a ⊗ₘ (f' ⊗ₘ h) ▷ b) =
      𝟙 _ ⊗≫ f ▷ (R ⊗ a ⊗ Y' ⊗ S ⊗ b) ⊗≫
        Y₂ ◁ ((g ▷ a ▷ Y' ≫ (R₂ ⊗ a) ◁ f') ▷ (S ⊗ b)) ⊗≫
          (Y₂ ⊗ R₂ ⊗ a ⊗ Y₂') ◁ h ▷ b ⊗≫ 𝟙 _ := by
    simp only [MonoidalCategory.tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ f ▷ R ▷ a ▷ (Y' ⊗ S ⊗ b) ⊗≫
          ((Y₂ ◁ g ▷ a) ▷ (Y' ⊗ S ⊗ b)) ⊗≫ ((Y₂ ⊗ R₂) ⊗ a) ◁ f' ▷ S ▷ b ⊗≫
            ((Y₂ ⊗ R₂) ⊗ a) ◁ Y₂' ◁ h ▷ b ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by monoidal
  rw [h₁]
  calc
    _ = 𝟙 _ ⊗≫ f ▷ (R ⊗ a ⊗ Y' ⊗ S ⊗ b) ⊗≫ Y₂ ◁ g ▷ a ▷ Y' ▷ (S ⊗ b) ⊗≫
        Y₂ ◁ (((R₂ ⊗ a) ◁ f' ≫ (β_ (R₂ ⊗ a) Y₂').hom) ▷ (S ⊗ b)) ⊗≫
        ((Y₂ ⊗ Y₂') ◁ (((R₂ ⊗ a) ◁ h) ▷ b) ≫ ε_ Y₂' Y₂ ▷ (((R₂ ⊗ a) ⊗ S₂) ⊗ b)) ⊗≫
        ((β_ a R₂).inv ≫ (β_ R₂ a).inv) ▷ (S₂ ⊗ b) ⊗≫ (β_ (R₂ ⊗ a) S₂).hom ▷ b ⊗≫ 𝟙 _ := by
      have hx : (Y₂ ⊗ R₂ ⊗ a ⊗ Y₂') ◁ (h ▷ b) ⊗≫
          Y₂ ◁ ((β_ (R₂ ⊗ a) Y₂').hom ▷ (S₂ ⊗ b)) =
          𝟙 _ ⊗≫ Y₂ ◁ ((β_ (R₂ ⊗ a) Y₂').hom ▷ (S ⊗ b)) ⊗≫
            (Y₂ ⊗ Y₂') ◁ (((R₂ ⊗ a) ◁ h) ▷ b) ⊗≫ 𝟙 _ := by
        calc
          _ = 𝟙 _ ⊗≫ Y₂ ◁ (((R₂ ⊗ a) ⊗ Y₂') ◁ (h ▷ b) ≫
              (β_ (R₂ ⊗ a) Y₂').hom ▷ (S₂ ⊗ b)) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
      calc
        _ = 𝟙 _ ⊗≫ f ▷ (R ⊗ a ⊗ Y' ⊗ S ⊗ b) ⊗≫ Y₂ ◁ g ▷ a ▷ Y' ▷ (S ⊗ b) ⊗≫
            Y₂ ◁ ((R₂ ⊗ a) ◁ f' ▷ (S ⊗ b)) ⊗≫
            ((Y₂ ⊗ R₂ ⊗ a ⊗ Y₂') ◁ (h ▷ b) ⊗≫
              Y₂ ◁ ((β_ (R₂ ⊗ a) Y₂').hom ▷ (S₂ ⊗ b))) ⊗≫
            ε_ Y₂' Y₂ ▷ (R₂ ⊗ a ⊗ S₂ ⊗ b) ⊗≫
            ((β_ a R₂).inv ≫ (β_ R₂ a).inv) ▷ (S₂ ⊗ b) ⊗≫
            (β_ (R₂ ⊗ a) S₂).hom ▷ b ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [hx]; monoidal
    _ = 𝟙 _ ⊗≫ f ▷ (R ⊗ a ⊗ Y' ⊗ S ⊗ b) ⊗≫
        Y₂ ◁ (((g ▷ a) ▷ Y' ≫ (β_ (R₂ ⊗ a) Y').hom) ▷ (S ⊗ b)) ⊗≫
        Y₂ ◁ f' ▷ (R₂ ⊗ a ⊗ S ⊗ b) ⊗≫ ε_ Y₂' Y₂ ▷ (R₂ ⊗ a ⊗ S ⊗ b) ⊗≫
        ((R₂ ⊗ a) ◁ h ≫ ((β_ a R₂).inv ≫ (β_ R₂ a).inv) ▷ S₂) ▷ b ⊗≫
        (β_ (R₂ ⊗ a) S₂).hom ▷ b ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_right, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ (((R ⊗ a) ⊗ Y') ⊗ S ⊗ b) ≫
          Y₂ ◁ ((β_ (R ⊗ a) Y').hom ▷ (S ⊗ b))) ⊗≫
        Y₂ ◁ ((Y' ◁ (g ▷ a) ≫ f' ▷ (R₂ ⊗ a)) ▷ (S ⊗ b)) ⊗≫
        ε_ Y₂' Y₂ ▷ (R₂ ⊗ a ⊗ S ⊗ b) ⊗≫
        ((β_ a R₂).inv ≫ (β_ R₂ a).inv) ▷ S ▷ b ⊗≫
        (((R₂ ⊗ a) ◁ h) ≫ (β_ (R₂ ⊗ a) S₂).hom) ▷ b ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ ((β_ (R ⊗ a) Y').hom ▷ (S ⊗ b)) ⊗≫
        ((f ▷ Y' ≫ Y₂ ◁ f') ▷ (R ⊗ a ⊗ S ⊗ b)) ⊗≫
        ((Y₂ ⊗ Y₂') ◁ (g ▷ a ▷ (S ⊗ b)) ≫ ε_ Y₂' Y₂ ▷ ((R₂ ⊗ a) ⊗ S ⊗ b)) ⊗≫
        ((β_ a R₂).inv ≫ (β_ R₂ a).inv) ▷ S ▷ b ⊗≫
        (β_ (R₂ ⊗ a) S).hom ▷ b ⊗≫ h ▷ (R₂ ⊗ a ⊗ b) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange f ((β_ (R ⊗ a) Y').hom ▷ (S ⊗ b)),
        braiding_naturality_right]
      monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ ((β_ (R ⊗ a) Y').hom ▷ (S ⊗ b)) ⊗≫
        ε_ Y' Y ▷ (R ⊗ a ⊗ S ⊗ b) ⊗≫
        ((g ▷ a) ≫ (β_ a R₂).inv ≫ (β_ R₂ a).inv) ▷ S ▷ b ⊗≫
        (β_ (R₂ ⊗ a) S).hom ▷ b ⊗≫ h ▷ (R₂ ⊗ a ⊗ b) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← hf, MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ ((β_ (R ⊗ a) Y').hom ▷ (S ⊗ b)) ⊗≫
        ε_ Y' Y ▷ (R ⊗ a ⊗ S ⊗ b) ⊗≫
        ((β_ a R).inv ≫ (β_ R a).inv) ▷ S ▷ b ⊗≫
        ((g ▷ a) ▷ S ≫ (β_ (R₂ ⊗ a) S).hom) ▷ b ⊗≫ h ▷ (R₂ ⊗ a ⊗ b) ⊗≫ 𝟙 _ := by
      rw [braiding_inv_naturality_left_assoc, braiding_inv_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ ((β_ (R ⊗ a) Y').hom ▷ (S ⊗ b)) ⊗≫
        ε_ Y' Y ▷ (R ⊗ a ⊗ S ⊗ b) ⊗≫
        ((β_ a R).inv ≫ (β_ R a).inv) ▷ S ▷ b ⊗≫
        (β_ (R ⊗ a) S).hom ▷ b ⊗≫ ((S ◁ (g ▷ a) ≫ h ▷ (R₂ ⊗ a)) ▷ b) ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left]; monoidal
    _ = _ := by rw [whisker_exchange, MonoidalCategory.tensorHom_def]; monoidal
end LocalModel

namespace Modular

open CombinatorialMapB

noncomputable section

attribute [local instance] labelPairing

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {act : P → Bool} {dir : E → D}
  {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {lab : P → M}
  {r z c p q p' q' : Γ.SidePoint L.mid L.corner} (B : T.Braiding) {d : D} {out : Bool}
  {b₀ b₁ b₂ : Bool} {j₀ j₁ j₂ : M}

/-- Two points of loops, the first seen backwards, as labels. -/
abbrev backPairIso (T : FusionTheory M) (b b' : Bool) (j j' : M) :
    pointObj T (opposite (loopSeen T b j)) ⊗ pointObj T (loopSeen T b' j') ≅
      simpleObj T (T.dual j) ⊗ simpleObj T j' :=
  loopBackIso T b j ⊗ᵢ loopIso T b' j'

/-- Two points of loops, the second seen backwards, as labels. -/
abbrev pairBackIso (T : FusionTheory M) (b b' : Bool) (j j' : M) :
    pointObj T (loopSeen T b j) ⊗ pointObj T (opposite (loopSeen T b' j')) ≅
      simpleObj T j ⊗ simpleObj T (T.dual j') :=
  loopIso T b j ⊗ᵢ loopBackIso T b' j'

/-- **The strands turning round the corner on labels.** -/
theorem netFamily_cornerSecond_loop (hdir : Γ.IsBranching dir) (hd : Γ.IsRoot dir d)
    (hout : dir (Γ.edge d) = d ↔ out = true)
    (hR : bundleWord L act dir (Γ.edge d) = onePerSheet r z)
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)) = below [])
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)) = below [p', q'])
    (hC : cornerWord L act d out = ![[], [c], []])
    (hrq : vertexChord L out (joinPoint r) = q')
    (hzc : vertexChord L out (joinPoint z) = joinPoint c) (hcp : vertexChord L out c = p')
    (hx : pointLabel L lab r = opposite (loopSeen T b₂ j₂))
    (hy : pointLabel L lab z = loopSeen T b₁ j₁) (hp : pointLabel L lab p' = loopSeen T b₁ j₁)
    (hq : pointLabel L lab q' = opposite (loopSeen T b₂ j₂)) (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((noneNetBundle T lab h₁).hom ▷ a) ⊗ₘ
          ((pairNetBundle h₂ hp hq ≪≫ pairBackIso T b₁ b₂ j₁ j₂).hom ▷ b)) =
      (sheetsNetBundle hR hx hy ≪≫ backPairIso T b₂ b₁ j₂ j₁).hom ▷ (a ⊗ b) ≫
        (((bif b₁ then 1 else T.topologicalSpin B j₁) * star (T.topologicalSpin B j₁)) •
          LocalModel.cornerTwo (R := simpleObj T j₁) (S := simpleObj T (T.dual j₂)) (a := a)
            (b := b)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h := congrArg (· ≫ (𝟙 _ ⊗ₘ ((pairBackIso T b₁ b₂ j₁ j₂).hom ▷ b)))
    (netFamily_cornerSecond B hdir hd hout hR h₁ h₂ hC hrq hzc hcp hx hy hp hq a b)
  have hs : ((bif (loopSeen T b₁ j₁).2 then 1 else T.topologicalSpin B (loopSeen T b₁ j₁).1) *
      star (T.topologicalSpin B (loopSeen T b₁ j₁).1)) =
      ((bif b₁ then 1 else T.topologicalSpin B j₁) * star (T.topologicalSpin B j₁)) := by
    cases b₁ <;> simp [loopSeen, B.topologicalSpin_dual]
  simp only [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, ← comp_whiskerRight,
    Iso.trans_hom, Linear.smul_comp, Linear.comp_smul, tensorIso_hom,
    ← LocalModel.cornerTwo_naturality, ← comp_whiskerRight_assoc] at h ⊢
  rw [h, hs]

omit [Fintype D] [DecidableEq D] in
/-- A point and its opposite are paired with the adjoint of the cup for cap. -/
theorem exists_pairing_adjointHom_cup (w : M × Bool) :
    ∃ _ : ExactPairing (pointObj T (opposite w)) (pointObj T w),
      ε_ (pointObj T (opposite w)) (pointObj T w) = adjointHom (cup w) := by
  obtain ⟨s, _ | _⟩ := w
  · exact ⟨labelPairing s, (adjointHom_adjointHom _).symm⟩
  · exact ⟨labelPairingReverse s, rfl⟩

/-- **The arc round the corner on labels.** -/
theorem netFamily_arcFirst_loop (hdir : Γ.IsBranching dir) (hd : Γ.IsRoot dir d)
    (hout : dir (Γ.edge d) = d ↔ out = true)
    (hR : bundleWord L act dir (Γ.edge d) = onePerSheet r z)
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)) = below [p, q])
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)) = below [p', q'])
    (hC : cornerWord L act d out = ![[], [c], []])
    (hrq : vertexChord L out (joinPoint r) = q')
    (hzc : vertexChord L out (joinPoint z) = joinPoint c) (hqc : vertexChord L out q = c)
    (hpp : vertexChord L out p = p')
    (hx : pointLabel L lab r = opposite (loopSeen T b₂ j₂))
    (hy : pointLabel L lab z = loopSeen T b₁ j₁)
    (hp : pointLabel L lab p = opposite (loopSeen T b₀ j₀))
    (hq : pointLabel L lab q = loopSeen T b₁ j₁) (hp' : pointLabel L lab p' = loopSeen T b₀ j₀)
    (hq' : pointLabel L lab q' = opposite (loopSeen T b₂ j₂)) (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((pairNetBundle h₁ hp hq ≪≫ backPairIso T b₀ b₁ j₀ j₁).hom ▷ a) ⊗ₘ
          ((pairNetBundle h₂ hp' hq' ≪≫ pairBackIso T b₀ b₂ j₀ j₂).hom ▷ b)) =
      (sheetsNetBundle hR hx hy ≪≫ backPairIso T b₂ b₁ j₂ j₁).hom ▷ (a ⊗ b) ≫
        ((bif b₁ then 1 else T.topologicalSpin B j₁) •
          adjointHom (LocalModel.fuseCornerCross (Y := simpleObj T (T.dual j₀))
            (Y' := simpleObj T j₀) (R := simpleObj T j₁) (S := simpleObj T (T.dual j₂)) (a := a)
            (b := b))) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  obtain ⟨_, hε⟩ := exists_pairing_adjointHom_cup (T := T) (opposite (loopSeen T b₀ j₀))
  have e : opposite (opposite (loopSeen T b₀ j₀)) = loopSeen T b₀ j₀ := by cases b₀ <;> rfl
  let u : pointObj T (opposite (opposite (loopSeen T b₀ j₀))) ≅ simpleObj T j₀ :=
    pointEq e ≪≫ loopIso T b₀ j₀
  have h := netFamily_arcFirst B hdir hd hout hR h₁ h₂ hC hrq hzc hqc hpp hx hy hp hq
    (hp'.trans e.symm) hq' hε a b
  -- the cap of the pair of labels is that of the points
  have hu : adjointHom u.hom = u.inv := by
    simp only [u, Iso.trans_hom, Iso.trans_inv, adjointHom_comp, adjointHom_loopIso, pointEq,
      eqToIso.hom, eqToIso.inv, adjointHom_eqToHom]
  have adjointHom_inv_hom : ∀ {X Y : T.Obj} {i : X ≅ Y}, adjointHom i.hom = i.inv →
      adjointHom i.inv = i.hom := IsUnitaryIso.symm
  have hf : ((loopBackIso T b₀ j₀).inv ⊗ₘ u.inv) ≫
      ε_ (pointObj T (opposite (opposite (loopSeen T b₀ j₀))))
        (pointObj T (opposite (loopSeen T b₀ j₀))) =
      ε_ (simpleObj T j₀) (simpleObj T (T.dual j₀)) := by
    rw [hε, ← adjointHom_loopBackIso, ← hu, ← adjointHom_tensorHom, ← adjointHom_comp]
    refine Eq.trans (congrArg adjointHom ?_) (adjointHom_adjointHom (labelEvaluation j₀))
    refine Eq.trans ?_ (cup_opposite_loopSeen b₀ j₀)
    simp only [u, Iso.trans_hom, pointEq, eqToIso.hom, loopIso, eqToHom_trans]
  have hn := congrArg adjointHom (LocalModel.fuseCornerCross_naturality (a := a) (b := b)
    (loopBackIso T b₀ j₀).inv u.inv (loopIso T b₁ j₁).inv (loopBackIso T b₂ j₂).inv hf)
  simp only [adjointHom_comp, adjointHom_tensorHom, adjointHom_whiskerRight,
    adjointHom_inv_hom (adjointHom_loopBackIso b₀ j₀),
    adjointHom_inv_hom (adjointHom_loopIso b₁ j₁),
    adjointHom_inv_hom (adjointHom_loopBackIso b₂ j₂), adjointHom_inv_hom hu] at hn
  have h' := congrArg (· ≫ ((((loopBackIso T b₀ j₀).hom ⊗ₘ (loopIso T b₁ j₁).hom) ▷ a) ⊗ₘ
    ((u.hom ⊗ₘ (loopBackIso T b₂ j₂).hom) ▷ b))) h
  have hpair : (pairNetBundle (T := T) h₂ (hp'.trans e.symm) hq').hom ≫
      (u.hom ⊗ₘ (loopBackIso T b₂ j₂).hom) =
      (pairNetBundle h₂ hp' hq' ≪≫ pairBackIso T b₀ b₂ j₀ j₂).hom := by
    have key : ∀ (x : M × Bool) (e' : x = loopSeen T b₀ j₀) (g : pointLabel L lab p' = x),
        (pairNetBundle (T := T) h₂ g hq').hom ≫
            ((pointEq e' ≪≫ loopIso T b₀ j₀).hom ⊗ₘ (loopBackIso T b₂ j₂).hom) =
          (pairNetBundle h₂ (g.trans e') hq' ≪≫ pairBackIso T b₀ b₂ j₀ j₂).hom := by
      rintro _ rfl g
      simp only [pointEq, eqToIso_refl, Iso.refl_trans]
      rfl
    exact key _ e _
  have hs : (bif (loopSeen T b₁ j₁).2 then 1 else T.topologicalSpin B (loopSeen T b₁ j₁).1) =
      (bif b₁ then 1 else T.topologicalSpin B j₁) := by
    cases b₁ <;> simp [loopSeen, B.topologicalSpin_dual]
  simp only [Category.assoc, tensorHom_comp_tensorHom, ← comp_whiskerRight, hpair,
    Iso.trans_hom, Linear.smul_comp, Linear.comp_smul, tensorIso_hom, hn, hs,
    ← comp_whiskerRight_assoc] at h' ⊢
  exact h'

variable {e₀ e₁ e₂ : E}

/-- The strands turning round the corner, with the three edges named. -/
theorem netFamily_cornerSecond_edges (hdir : Γ.IsBranching dir) (hd : Γ.IsRoot dir d)
    (hout : dir (Γ.edge d) = d ↔ out = true) (he₀ : Γ.edge d = e₀)
    (he₁ : Γ.edge (Γ.firstLeg dir d) = e₁) (he₂ : Γ.edge (Γ.secondLeg dir d) = e₂)
    (hR : bundleWord L act dir e₀ = onePerSheet r z) (h₁ : bundleWord L act dir e₁ = below [])
    (h₂ : bundleWord L act dir e₂ = below [p', q']) (hC : cornerWord L act d out = ![[], [c], []])
    (hrq : vertexChord L out (joinPoint r) = q')
    (hzc : vertexChord L out (joinPoint z) = joinPoint c) (hcp : vertexChord L out c = p')
    (hx : pointLabel L lab r = opposite (loopSeen T b₂ j₂))
    (hy : pointLabel L lab z = loopSeen T b₁ j₁) (hp : pointLabel L lab p' = loopSeen T b₁ j₁)
    (hq : pointLabel L lab q' = opposite (loopSeen T b₂ j₂)) (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((eqToIso (congrArg (netBundle L act dir T lab) he₁) ≪≫ noneNetBundle T lab h₁).hom ▷ a) ⊗ₘ
          ((eqToIso (congrArg (netBundle L act dir T lab) he₂) ≪≫
            pairNetBundle h₂ hp hq ≪≫ pairBackIso T b₁ b₂ j₁ j₂).hom ▷ b)) =
      (eqToIso (congrArg (netBundle L act dir T lab) he₀) ≪≫
          sheetsNetBundle hR hx hy ≪≫ backPairIso T b₂ b₁ j₂ j₁).hom ▷ (a ⊗ b) ≫
        (((bif b₁ then 1 else T.topologicalSpin B j₁) * star (T.topologicalSpin B j₁)) •
          LocalModel.cornerTwo (R := simpleObj T j₁) (S := simpleObj T (T.dual j₂)) (a := a)
            (b := b)) := by
  subst he₀ he₁ he₂
  simpa only [eqToIso_refl, Iso.refl_trans] using
    netFamily_cornerSecond_loop B hdir hd hout hR h₁ h₂ hC hrq hzc hcp hx hy hp hq a b

/-- The arc round the corner, with the three edges named. -/
theorem netFamily_arcFirst_edges (hdir : Γ.IsBranching dir) (hd : Γ.IsRoot dir d)
    (hout : dir (Γ.edge d) = d ↔ out = true) (he₀ : Γ.edge d = e₀)
    (he₁ : Γ.edge (Γ.firstLeg dir d) = e₁) (he₂ : Γ.edge (Γ.secondLeg dir d) = e₂)
    (hR : bundleWord L act dir e₀ = onePerSheet r z)
    (h₁ : bundleWord L act dir e₁ = below [p, q]) (h₂ : bundleWord L act dir e₂ = below [p', q'])
    (hC : cornerWord L act d out = ![[], [c], []])
    (hrq : vertexChord L out (joinPoint r) = q')
    (hzc : vertexChord L out (joinPoint z) = joinPoint c) (hqc : vertexChord L out q = c)
    (hpp : vertexChord L out p = p')
    (hx : pointLabel L lab r = opposite (loopSeen T b₂ j₂))
    (hy : pointLabel L lab z = loopSeen T b₁ j₁)
    (hp : pointLabel L lab p = opposite (loopSeen T b₀ j₀))
    (hq : pointLabel L lab q = loopSeen T b₁ j₁) (hp' : pointLabel L lab p' = loopSeen T b₀ j₀)
    (hq' : pointLabel L lab q' = opposite (loopSeen T b₂ j₂)) (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((eqToIso (congrArg (netBundle L act dir T lab) he₁) ≪≫
            pairNetBundle h₁ hp hq ≪≫ backPairIso T b₀ b₁ j₀ j₁).hom ▷ a) ⊗ₘ
          ((eqToIso (congrArg (netBundle L act dir T lab) he₂) ≪≫
            pairNetBundle h₂ hp' hq' ≪≫ pairBackIso T b₀ b₂ j₀ j₂).hom ▷ b)) =
      (eqToIso (congrArg (netBundle L act dir T lab) he₀) ≪≫
          sheetsNetBundle hR hx hy ≪≫ backPairIso T b₂ b₁ j₂ j₁).hom ▷ (a ⊗ b) ≫
        ((bif b₁ then 1 else T.topologicalSpin B j₁) •
          adjointHom (LocalModel.fuseCornerCross (Y := simpleObj T (T.dual j₀))
            (Y' := simpleObj T j₀) (R := simpleObj T j₁) (S := simpleObj T (T.dual j₂)) (a := a)
            (b := b))) := by
  subst he₀ he₁ he₂
  simpa only [eqToIso_refl, Iso.refl_trans] using
    netFamily_arcFirst_loop B hdir hd hout hR h₁ h₂ hC hrq hzc hqc hpp hx hy hp hq hp' hq' a b

end

end Modular

namespace DualCellulation.Gluing

open CombinatorialMapB LatticeConjectures.Modular

variable {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q) [Fintype Tet]
  [DecidableEq Tet] {act : G.Plaquette → Bool} {σ : Tet} {s : Bool}
  (hact : ∀ y, act (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y)) =
    avoidsPlace 2 (G.pos σ) s y)

include hact

/-- The words where two strands of three come from the faces `3, 1`. -/
theorem exists_words_arc (hb : (G.pos σ ^^ s) = true) :
    ∃ r z c p q p' q' : G.Point,
      bundleWord (ofSystem G.dualSystem) act G.dualDir (G.dualMap.edge ((σ, s), 0)) =
          onePerSheet r z ∧
        bundleWord (ofSystem G.dualSystem) act G.dualDir
            (G.dualMap.edge (G.dualMap.firstLeg G.dualDir ((σ, s), 0))) = below [p, q] ∧
        bundleWord (ofSystem G.dualSystem) act G.dualDir
            (G.dualMap.edge (G.dualMap.secondLeg G.dualDir ((σ, s), 0))) = below [p', q'] ∧
        cornerWord (ofSystem G.dualSystem) act ((σ, s), 0) (!s) = ![[], [c], []] ∧
        vertexChord (ofSystem G.dualSystem) (!s) (joinPoint r) = q' ∧
        vertexChord (ofSystem G.dualSystem) (!s) (joinPoint z) = joinPoint c ∧
        vertexChord (ofSystem G.dualSystem) (!s) q = c ∧
        vertexChord (ofSystem G.dualSystem) (!s) p = p' := by
  have hj : Function.Involutive (joinPoint : G.Point → G.Point) :=
    (ofSystem G.dualSystem).isCurveFamily.involutive_join
  have hch : ∀ y, (ofSystem G.dualSystem).chord (G.localPoint σ s y) =
      G.localPoint σ s (localChord (G.pos σ) y) := G.chordPerm_localPoint σ s
  cases s
  · have hpos : G.pos σ = true := by simpa using hb
    rw [hpos] at hact hch
    refine ⟨G.localPoint σ false ⟨0, false, false, ⟨0, by decide⟩⟩,
      G.localPoint σ false ⟨0, false, true, ⟨0, by decide⟩⟩,
      G.localPoint σ false ⟨1, true, true, ⟨0, by decide⟩⟩,
      joinPoint (G.localPoint σ false ⟨1, false, false, ⟨1, by decide⟩⟩),
      joinPoint (G.localPoint σ false ⟨1, false, false, ⟨2, by decide⟩⟩),
      joinPoint (G.localPoint σ false ⟨2, false, false, ⟨0, by decide⟩⟩),
      joinPoint (G.localPoint σ false ⟨2, false, false, ⟨2, by decide⟩⟩),
      funext fun top => ?_, funext fun top => ?_, funext fun top => ?_,
      funext fun i => ?_, ?_, ?_, ?_, ?_⟩
    · exact (G.bundleWord_root hact top).trans (by cases top <;> rfl)
    · exact (G.bundleWord_firstLeg hact top).trans (by cases top <;> rfl)
    · exact (G.bundleWord_secondLeg hact top).trans (by cases top <;> rfl)
    · fin_cases i
      · exact G.cornerWord_outer (by decide)
      · exact (G.cornerWord_middle hact).trans rfl
      · exact G.cornerWord_outer (by decide)
    all_goals simp only [vertexChord, Bool.not_false, cond_true]
    all_goals
      first
        | erw [hj _, hch]
          rfl
  · have hpos : G.pos σ = false := by simpa using hb
    rw [hpos] at hact hch
    refine ⟨joinPoint (G.localPoint σ true ⟨0, false, false, ⟨2, by decide⟩⟩),
      joinPoint (G.localPoint σ true ⟨0, false, true, ⟨0, by decide⟩⟩),
      G.localPoint σ true ⟨1, true, false, ⟨0, by decide⟩⟩,
      G.localPoint σ true ⟨2, false, false, ⟨1, by decide⟩⟩,
      G.localPoint σ true ⟨2, false, false, ⟨0, by decide⟩⟩,
      G.localPoint σ true ⟨1, false, false, ⟨2, by decide⟩⟩,
      G.localPoint σ true ⟨1, false, false, ⟨0, by decide⟩⟩,
      funext fun top => ?_, funext fun top => ?_, funext fun top => ?_,
      funext fun i => ?_, ?_, ?_, ?_, ?_⟩
    · exact (G.bundleWord_root hact top).trans (by cases top <;> rfl)
    · exact (G.bundleWord_firstLeg hact top).trans (by cases top <;> rfl)
    · exact (G.bundleWord_secondLeg hact top).trans (by cases top <;> rfl)
    · fin_cases i
      · exact G.cornerWord_outer (by decide)
      · exact (G.cornerWord_middle hact).trans rfl
      · exact G.cornerWord_outer (by decide)
    all_goals simp only [vertexChord, Bool.not_true, cond_false]
    all_goals
      first
        | erw [hj _, hch]
          rfl
        | erw [hch]
          rfl

/-- The words where two strands of three go to the faces `2, 0`. -/
theorem exists_words_second (hb : (G.pos σ ^^ s) = false) :
    ∃ r z c p' q' : G.Point,
      bundleWord (ofSystem G.dualSystem) act G.dualDir (G.dualMap.edge ((σ, s), 0)) =
          onePerSheet r z ∧
        bundleWord (ofSystem G.dualSystem) act G.dualDir
            (G.dualMap.edge (G.dualMap.firstLeg G.dualDir ((σ, s), 0))) = below [] ∧
        bundleWord (ofSystem G.dualSystem) act G.dualDir
            (G.dualMap.edge (G.dualMap.secondLeg G.dualDir ((σ, s), 0))) = below [p', q'] ∧
        cornerWord (ofSystem G.dualSystem) act ((σ, s), 0) (!s) = ![[], [c], []] ∧
        vertexChord (ofSystem G.dualSystem) (!s) (joinPoint r) = q' ∧
        vertexChord (ofSystem G.dualSystem) (!s) (joinPoint z) = joinPoint c ∧
        vertexChord (ofSystem G.dualSystem) (!s) c = p' := by
  have hj : Function.Involutive (joinPoint : G.Point → G.Point) :=
    (ofSystem G.dualSystem).isCurveFamily.involutive_join
  have hch : ∀ y, (ofSystem G.dualSystem).chord (G.localPoint σ s y) =
      G.localPoint σ s (localChord (G.pos σ) y) := G.chordPerm_localPoint σ s
  cases s
  · have hpos : G.pos σ = false := by simpa using hb
    rw [hpos] at hact hch
    refine ⟨G.localPoint σ false ⟨0, false, false, ⟨0, by decide⟩⟩,
      G.localPoint σ false ⟨0, false, true, ⟨0, by decide⟩⟩,
      G.localPoint σ false ⟨1, true, true, ⟨0, by decide⟩⟩,
      joinPoint (G.localPoint σ false ⟨2, false, false, ⟨0, by decide⟩⟩),
      joinPoint (G.localPoint σ false ⟨2, false, false, ⟨2, by decide⟩⟩),
      funext fun top => ?_, funext fun top => ?_, funext fun top => ?_,
      funext fun i => ?_, ?_, ?_, ?_⟩
    · exact (G.bundleWord_root hact top).trans (by cases top <;> rfl)
    · exact (G.bundleWord_firstLeg hact top).trans (by cases top <;> rfl)
    · exact (G.bundleWord_secondLeg hact top).trans (by cases top <;> rfl)
    · fin_cases i
      · exact G.cornerWord_outer (by decide)
      · exact (G.cornerWord_middle hact).trans rfl
      · exact G.cornerWord_outer (by decide)
    all_goals simp only [vertexChord, Bool.not_false, cond_true]
    all_goals
      first
        | erw [hj _, hch]
          rfl
        | erw [G.joinPoint_localPoint_corner, hch]
          rfl
  · have hpos : G.pos σ = true := by simpa using hb
    rw [hpos] at hact hch
    refine ⟨joinPoint (G.localPoint σ true ⟨0, false, false, ⟨2, by decide⟩⟩),
      joinPoint (G.localPoint σ true ⟨0, false, true, ⟨0, by decide⟩⟩),
      G.localPoint σ true ⟨1, true, false, ⟨0, by decide⟩⟩,
      G.localPoint σ true ⟨1, false, false, ⟨2, by decide⟩⟩,
      G.localPoint σ true ⟨1, false, false, ⟨0, by decide⟩⟩,
      funext fun top => ?_, funext fun top => ?_, funext fun top => ?_,
      funext fun i => ?_, ?_, ?_, ?_⟩
    · exact (G.bundleWord_root hact top).trans (by cases top <;> rfl)
    · exact (G.bundleWord_firstLeg hact top).trans (by cases top <;> rfl)
    · exact (G.bundleWord_secondLeg hact top).trans (by cases top <;> rfl)
    · fin_cases i
      · exact G.cornerWord_outer (by decide)
      · exact (G.cornerWord_middle hact).trans rfl
      · exact G.cornerWord_outer (by decide)
    all_goals simp only [vertexChord, Bool.not_true, cond_false]
    all_goals
      first
        | erw [hj _, hch]
          rfl
        | erw [hch]
          rfl

omit hact

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {lab : G.Plaquette → M}

section

open FusionTheory

attribute [local instance] labelPairing

variable {f : Fin 4 → Tri} {x y w : M} {bx bm bw : Bool} {r z p₀ q₀ p₁ q₁ p₃ q₃ : G.Point}
  (hall : ∀ s y, act (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y)) =
    avoidsPlace 2 (G.pos σ) s y)

include hall in
/-- The points of the vertex where the arc is, among those of the faces. -/
theorem exists_corner_arc {s : Bool} (hf : G.face σ = f) (hb : (G.pos σ ^^ s) = true)
    (hw : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inl σ) = onePerSheet r z)
    (h₁ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 1)) = below [p₁, q₁])
    (h₃ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 3)) = below [p₃, q₃]) :
    ∃ c : G.Point,
      cornerWord (ofSystem G.dualSystem) act ((σ, s), 0) (!s) = ![[], [c], []] ∧
        vertexChord (ofSystem G.dualSystem) (!s) (joinPoint r) = q₁ ∧
        vertexChord (ofSystem G.dualSystem) (!s) (joinPoint z) = joinPoint c ∧
        vertexChord (ofSystem G.dualSystem) (!s) q₃ = c ∧
        vertexChord (ofSystem G.dualSystem) (!s) p₃ = p₁ := by
  obtain ⟨r', z', c, p, q, p', q', hR, hl₁, hl₂, hC, hrq, hzc, hqc, hpp⟩ :=
    G.exists_words_arc (fun y => hall s y) hb
  rw [G.edge_root σ s] at hR
  rw [(G.edge_legs σ s).1, statePair, hb, hf] at hl₁
  rw [(G.edge_legs σ s).2, statePair, hb, hf] at hl₂
  obtain rfl : r = r' := List.singleton_injective (congrFun (hw.symm.trans hR) false)
  obtain rfl : z = z' := List.singleton_injective (congrFun (hw.symm.trans hR) true)
  obtain ⟨rfl, rfl⟩ : p₃ = p ∧ q₃ = q := by simpa [below] using congrFun (h₃.symm.trans hl₁) false
  obtain ⟨rfl, rfl⟩ : p₁ = p' ∧ q₁ = q' := by
    simpa [below] using congrFun (h₁.symm.trans hl₂) false
  exact ⟨c, hC, hrq, hzc, hqc, hpp⟩

include hall in
/-- The points of the vertex where two strands turn, among those of the faces. -/
theorem exists_corner_second {s : Bool} (hf : G.face σ = f) (hb : (G.pos σ ^^ s) = false)
    (hw : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inl σ) = onePerSheet r z)
    (h₀ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 0)) = below [p₀, q₀]) :
    ∃ c : G.Point,
      cornerWord (ofSystem G.dualSystem) act ((σ, s), 0) (!s) = ![[], [c], []] ∧
        vertexChord (ofSystem G.dualSystem) (!s) (joinPoint r) = q₀ ∧
        vertexChord (ofSystem G.dualSystem) (!s) (joinPoint z) = joinPoint c ∧
        vertexChord (ofSystem G.dualSystem) (!s) c = p₀ := by
  obtain ⟨r', z', c, p', q', hR, -, hl₂, hC, hrq, hzc, hcp⟩ :=
    G.exists_words_second (fun y => hall s y) hb
  rw [G.edge_root σ s] at hR
  rw [(G.edge_legs σ s).2, statePair, hb, hf] at hl₂
  obtain rfl : r = r' := List.singleton_injective (congrFun (hw.symm.trans hR) false)
  obtain rfl : z = z' := List.singleton_injective (congrFun (hw.symm.trans hR) true)
  obtain ⟨rfl, rfl⟩ : p₀ = p' ∧ q₀ = q' := by
    simpa [below] using congrFun (h₀.symm.trans hl₂) false
  exact ⟨c, hC, hrq, hzc, hcp⟩

include hall in
/-- The two points on the inner edge, with their labels. -/
theorem exists_root_points (hf : G.face σ = f)
    (h₀ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 0)) = below [p₀, q₀])
    (l₀ : Modular.pointLabel (ofSystem G.dualSystem) lab p₀ = loopSeen T bm y)
    (m₀ : Modular.pointLabel (ofSystem G.dualSystem) lab q₀ = opposite (loopSeen T bw w)) :
    ∃ r z, bundleWord (ofSystem G.dualSystem) act G.dualDir (.inl σ) = onePerSheet r z ∧
      Modular.pointLabel (ofSystem G.dualSystem) lab r = opposite (loopSeen T bw w) ∧
      Modular.pointLabel (ofSystem G.dualSystem) lab z = loopSeen T bm y := by
  have hb : (G.pos σ ^^ G.pos σ) = false := by simp
  obtain ⟨r, z, -, -, -, hR, -⟩ := G.exists_words_second (fun y => hall (G.pos σ) y) hb
  rw [G.edge_root σ (G.pos σ)] at hR
  obtain ⟨c, -, hrq, hzc, hcp⟩ := G.exists_corner_second hall hf hb hR h₀
  refine ⟨r, z, hR, ?_, ?_⟩
  · rw [← m₀, ← hrq, pointLabel_vertexChord]
    erw [Modular.pointLabel_joinPoint]
    simp
  · have := congrArg (Modular.pointLabel (ofSystem G.dualSystem) lab) hzc
    rw [pointLabel_vertexChord] at this
    erw [Modular.pointLabel_joinPoint, Modular.pointLabel_joinPoint] at this
    rw [← l₀, ← hcp]
    erw [pointLabel_vertexChord]
    simpa using this

variable {h₀ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 0)) = below [p₀, q₀]}
  {l₀ : Modular.pointLabel (ofSystem G.dualSystem) lab p₀ = loopSeen T bm y}
  {m₀ : Modular.pointLabel (ofSystem G.dualSystem) lab q₀ = opposite (loopSeen T bw w)}
  {h₁ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 1)) = below [p₁, q₁]}
  {l₁ : Modular.pointLabel (ofSystem G.dualSystem) lab p₁ = loopSeen T bx x}
  {m₁ : Modular.pointLabel (ofSystem G.dualSystem) lab q₁ = opposite (loopSeen T bw w)}
  {h₂ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 2)) = below []}
  {h₃ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 3)) = below [p₃, q₃]}
  {l₃ : Modular.pointLabel (ofSystem G.dualSystem) lab p₃ = opposite (loopSeen T bx x)}
  {m₃ : Modular.pointLabel (ofSystem G.dualSystem) lab q₃ = loopSeen T bm y}
  {e : ∀ i, G.strings T act lab (.inr (f i)) ≅ ![simpleObj T y ⊗ simpleObj T (T.dual w),
    simpleObj T x ⊗ simpleObj T (T.dual w), 𝟙_ T.Obj,
    simpleObj T (T.dual x) ⊗ simpleObj T y] i}

include hall in
/-- **The shapes at the two vertices**, read on the bundles of the four faces: one change of
bundle on the inner edge serves both. -/
theorem exists_innerFamily_thirdPlace (B : T.Braiding) (hf : G.face σ = f)
    (e₀ : e 0 = pairNetBundle h₀ l₀ m₀ ≪≫ pairBackIso T bm bw y w)
    (e₁ : e 1 = pairNetBundle h₁ l₁ m₁ ≪≫ pairBackIso T bx bw x w)
    (e₂ : e 2 = noneNetBundle T lab h₂)
    (e₃ : e 3 = pairNetBundle h₃ l₃ m₃ ≪≫ backPairIso T bx bm x y) (a : Fin 4 → T.Obj)
    (N : ∀ b, (simpleObj T (T.dual w) ⊗ simpleObj T y) ⊗
        (a (sidePair b).1 ⊗ a (sidePair b).2) ⟶
      (![simpleObj T y ⊗ simpleObj T (T.dual w), simpleObj T x ⊗ simpleObj T (T.dual w), 𝟙_ T.Obj,
          simpleObj T (T.dual x) ⊗ simpleObj T y] (sidePair b).1 ⊗ a (sidePair b).1) ⊗
        (![simpleObj T y ⊗ simpleObj T (T.dual w), simpleObj T x ⊗ simpleObj T (T.dual w), 𝟙_ T.Obj,
          simpleObj T (T.dual x) ⊗ simpleObj T y] (sidePair b).2 ⊗ a (sidePair b).2))
    (hN₁ : letI := B.braidedCategory
      N true = (bif bm then 1 else T.topologicalSpin B y) • adjointHom
        (LocalModel.fuseCornerCross (simpleObj T y) (simpleObj T (T.dual w)) (a 3) (a 1)))
    (hN₀ : letI := B.braidedCategory
      N false = ((bif bm then 1 else T.topologicalSpin B y) * star (T.topologicalSpin B y)) •
        LocalModel.cornerTwo (simpleObj T y) (simpleObj T (T.dual w)) (a 2) (a 0)) :
    ∃ e' : G.strings T act lab (.inl σ) ≅ simpleObj T (T.dual w) ⊗ simpleObj T y,
      IsUnitaryIso e' ∧ ∀ s, (G.innerFamily act lab B σ s).app
          (a (statePair (G.pos σ) s).1) (a (statePair (G.pos σ) s).2) ≫
        (((eqToIso (congrArg (fun t => G.strings T act lab (.inr t)) (congrFun hf _)) ≪≫
            e (statePair (G.pos σ) s).1).hom ▷ _) ⊗ₘ
          ((eqToIso (congrArg (fun t => G.strings T act lab (.inr t)) (congrFun hf _)) ≪≫
            e (statePair (G.pos σ) s).2).hom ▷ _)) =
        e'.hom ▷ _ ≫ N (G.pos σ ^^ s) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  obtain ⟨r, z, hR, hr, hz⟩ := G.exists_root_points hall hf h₀ l₀ m₀
  refine ⟨sheetsNetBundle hR hr hz ≪≫ backPairIso T bw bm w y,
    (isUnitaryIso_sheetsNetBundle _ _ _).trans
      (isUnitaryIso_tensorIso (adjointHom_loopBackIso bw w) (adjointHom_loopIso bm y)),
    fun s => ?_⟩
  have key : ∀ b, (G.pos σ ^^ s) = b →
      ∀ (g₁ : G.dualMap.edge (G.dualMap.firstLeg G.dualDir ((σ, s), 0)) =
          .inr (f (sidePair b).1))
        (g₂ : G.dualMap.edge (G.dualMap.secondLeg G.dualDir ((σ, s), 0)) =
          .inr (f (sidePair b).2)),
      (netFamily (ofSystem G.dualSystem) act G.dualDir lab B ((σ, s), 0) (!s)).app
          (a (sidePair b).1) (a (sidePair b).2) ≫
        (((eqToIso (congrArg (G.strings T act lab) g₁) ≪≫ e (sidePair b).1).hom ▷ _) ⊗ₘ
          ((eqToIso (congrArg (G.strings T act lab) g₂) ≪≫ e (sidePair b).2).hom ▷ _)) =
      (eqToIso (congrArg (G.strings T act lab) (G.edge_root σ s)) ≪≫
        sheetsNetBundle hR hr hz ≪≫ backPairIso T bw bm w y).hom ▷ _ ≫ N b := by
    rintro (_ | _) hb g₁ g₂
    · obtain ⟨c, hC, hrq, hzc, hcp⟩ := G.exists_corner_second hall hf hb hR h₀
      dsimp only [sidePair, cond_false, cond_true]
      rw [hN₀, e₂, e₀]
      exact netFamily_cornerSecond_edges B G.dualDir_isBranching (G.isRoot_inner σ s)
        (G.dualDir_inner_iff σ s) (G.edge_root σ s) g₁ g₂ hR h₂ h₀ hC hrq hzc hcp hr hz l₀ m₀
        (a 2) (a 0)
    · obtain ⟨c, hC, hrq, hzc, hqc, hpp⟩ := G.exists_corner_arc hall hf hb hR h₁ h₃
      dsimp only [sidePair, cond_false, cond_true]
      rw [hN₁, e₃, e₁]
      exact netFamily_arcFirst_edges B G.dualDir_isBranching (G.isRoot_inner σ s)
        (G.dualDir_inner_iff σ s) (G.edge_root σ s) g₁ g₂ hR h₃ h₁ hC hrq hzc hqc hpp hr hz l₃ m₃
        l₁ m₁ (a 3) (a 1)
  have := G.innerFamily_app_of lab B _ _ _ (key _ rfl
    ((G.edge_legs σ s).1.trans (congrArg Sum.inr (congrFun hf _)))
    ((G.edge_legs σ s).2.trans (congrArg Sum.inr (congrFun hf _))))
  simp only [← Iso.trans_assoc, eqToIso_trans, eqToIso_refl, Iso.refl_trans] at this ⊢
  exact this

end

end DualCellulation.Gluing

noncomputable section

open LatticeConjectures.Modular Skein.Splittings DualCellulation PreAbstractSimplicialComplex
  CombinatorialMapB

attribute [local instance] labelPairing labelPairingReverse

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The quantum trace of the shapes at the two vertices is the local model at the third place. -/
theorem qtrace_thirdPlace (B : T.Braiding) (x y z : M) (b : Bool) {a₃ a₁ a₂ a₀ c₃ c₁ c₂ c₀ : M}
    (u : simpleObj T a₃ ⊗ simpleObj T a₁ ⟶ simpleObj T a₂ ⊗ simpleObj T a₀)
    (f₃ : simpleObj T c₃ ⟶ (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a₃)
    (f₁ : simpleObj T c₁ ⟶ (simpleObj T x ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a₁)
    (g₂ : 𝟙_ T.Obj ⊗ simpleObj T a₂ ⟶ simpleObj T c₂)
    (g₀ : (simpleObj T y ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a₀ ⟶ simpleObj T c₀)
    (hc : c₂ = a₂) (hg : g₂ ≫ eqToHom (congrArg (simpleObj T) hc) = (λ_ (simpleObj T a₂)).hom)
    (i : splitIndex T c₃ c₁ c₂ c₀) :
    letI := B.braidedCategory
    qtrace ((f₃ ⊗ₘ f₁) ≫
        adjointHom ((bif b then 1 else T.topologicalSpin B y) •
          adjointHom (LocalModel.fuseCornerCross (simpleObj T y) (simpleObj T (T.dual z))
            (simpleObj T a₃) (simpleObj T a₁))) ≫
        (simpleObj T (T.dual z) ⊗ simpleObj T y) ◁ u ≫
        (((bif b then 1 else T.topologicalSpin B y) * star (T.topologicalSpin B y)) •
          LocalModel.cornerTwo (simpleObj T y) (simpleObj T (T.dual z)) (simpleObj T a₂)
            (simpleObj T a₀)) ≫
        (g₂ ⊗ₘ g₀) ≫ theoryCouponDual i) =
      modelTrace₂ B x y z u f₃ f₁ g₀
        (theoryCouponDual (castIndex (ι := splitIndex T) rfl rfl hc rfl i)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst hc
  rw [eqToHom_refl, Category.comp_id] at hg
  subst hg
  have hθ : star (T.topologicalSpin B y) = (T.topologicalSpin B y)⁻¹ :=
    (inv_eq_of_mul_eq_one_left (B.star_topologicalSpin_mul y)).symm
  have hs : star (bif b then 1 else T.topologicalSpin B y) *
      ((bif b then 1 else T.topologicalSpin B y) * star (T.topologicalSpin B y)) =
        (T.topologicalSpin B y)⁻¹ := by
    rw [← mul_assoc]
    cases b
    · rw [cond_false, B.star_topologicalSpin_mul, one_mul, hθ]
    · rw [cond_true, star_one, one_mul, one_mul, hθ]
  rw [modelTrace₂, ← hs]
  simp only [adjointHom_smul, adjointHom_adjointHom, Linear.smul_comp, Linear.comp_smul,
    Modular.qtrace_smul, smul_smul]
  rw [mul_comm (star _)]
  rfl

variable {Y : Type w} [TopologicalSpace Y] {τ : TriangulationB Y}
  {G : DualCellulation.Gluing (Tet.{u} τ) (Tri τ) (Edg τ)}
  [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)]
  {oτ : τ.Orientation 3} (hG : IsGluingOf τ oτ G) {v : Fin τ.numVertices}
  {act : G.Plaquette → Bool}
  (hact : ∀ p, act p = true ↔ (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v)
  {ω : Edg τ → Bool} (j : EdgeAt v → M)
  (hω : ∀ (σ : Tet.{u} τ) (s : Bool) (y : LocalPoint),
    isExit (ofSystem G.dualSystem) (G.localPoint σ s y) =
      (ω (G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y))) !=
        localExit s y))

/-- **The factor of a tetrahedron at the third place of a vertex** between two states, at
junctions with their labels, is the local model read through the bundles of the triangles. -/
theorem tetEntry_thirdPlace (B : T.Braiding) {γ β : CraneYetter.State τ (splitIndex T)}
    (h : AgreeOff v γ β)
    (σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) (hv : σ.1.2.2.1 = v)
    (hpos : G.pos ⟨σ⟩ = true ↔ oτ.sign (τ.ordTetrahedronEquiv σ) = 1)
    (J : ∀ t, Junction T (G.strings T act (flowLabels G v T ω j) (.inr t)))
    (x₃ : (G.strings T act (flowLabels G v T ω j) (.inr σ.face3) ⊗
      simpleObj T (γ.1 σ.face3)).carrier (β.1 σ.face3))
    (x₁ : (G.strings T act (flowLabels G v T ω j) (.inr σ.face1) ⊗
      simpleObj T (γ.1 σ.face1)).carrier (β.1 σ.face1))
    (x₂ : (G.strings T act (flowLabels G v T ω j) (.inr σ.face2) ⊗
      simpleObj T (γ.1 σ.face2)).carrier (β.1 σ.face2))
    (x₀ : (G.strings T act (flowLabels G v T ω j) (.inr σ.face0) ⊗
      simpleObj T (γ.1 σ.face0)).carrier (β.1 σ.face0))
    (h₃ : J σ.face3 = ⟨_, _, x₃⟩) (h₁ : J σ.face1 = ⟨_, _, x₁⟩)
    (h₂ : J σ.face2 = ⟨_, _, x₂⟩) (h₀ : J σ.face0 = ⟨_, _, x₀⟩) :
    G.tetEntry (netKernels (ofSystem G.dualSystem) act (flowLabels G v T ω j) B G.dualBranching)
        (stateCoupons T G hG.1 γ) (stateCoupons T G hG.1 β) ⟨σ⟩ J =
      orientedValue oτ β σ
        (modelTrace₂ B (j ⟨σ.face3.edge1, Or.inr hv⟩) (j ⟨σ.face3.edge0, Or.inr hv⟩)
          (j ⟨σ.face0.edge0, Or.inl hv⟩) (theoryCoupon (γ.2 σ))
          (component x₃ ≫ (highTriangleBundle hG T j hω hact ⟨σ.face3, hv⟩).hom ▷ _)
          (component x₁ ≫ (midTriangleBundle hG T j hω hact ⟨σ.face1, hv⟩).hom ▷ _)
          ((midTriangleBundle hG T j hω hact ⟨σ.face0, hv⟩).inv ▷ _ ≫ coordinate x₀)
          (theoryCouponDual (castIndex (ι := splitIndex T) rfl rfl
            (h.label σ.face2 ((σ.2.1.trans σ.2.2.1).trans_eq hv).ne
              (σ.2.2.1.trans_eq hv).ne (hv.symm.trans_lt σ.2.2.2.1).ne').symm rfl
            (β.2 σ)))) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have n₁ : σ.1.1 ≠ v := ((σ.2.1.trans σ.2.2.1).trans_eq hv).ne
  have n₂ : σ.1.2.1 ≠ v := (σ.2.2.1.trans_eq hv).ne
  have n₃ : σ.1.2.2.2 ≠ v := (hv.symm.trans_lt σ.2.2.2.1).ne'
  have hoff : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr σ.face2) = below [] :=
    bundleWord_triangle_off hG hact n₁ n₂ n₃
  let e₂₃ : EdgeAt v := ⟨σ.face0.edge0, Or.inl hv⟩
  let e₁₂ : EdgeAt v := ⟨σ.face3.edge0, Or.inr hv⟩
  let b₁ := ω e₁₂.1 == decide (e₁₂.1.1.2 = v)
  let a : Fin 4 → T.Obj := fun i =>
    simpleObj T (γ.1 (![σ.face0, σ.face1, σ.face2, σ.face3] i))
  let P : Fin 4 → T.Obj := ![simpleObj T (j e₁₂) ⊗ simpleObj T (T.dual (j e₂₃)),
    simpleObj T (j ⟨σ.face3.edge1, Or.inr hv⟩) ⊗ simpleObj T (T.dual (j e₂₃)), 𝟙_ T.Obj,
    simpleObj T (T.dual (j ⟨σ.face3.edge1, Or.inr hv⟩)) ⊗ simpleObj T (j e₁₂)]
  let e : ∀ i, G.strings T act (flowLabels G v T ω j)
      (.inr (![σ.face0, σ.face1, σ.face2, σ.face3] i)) ≅ P i
    | 0 => midTriangleBundle hG T j hω hact ⟨σ.face0, hv⟩
    | 1 => midTriangleBundle hG T j hω hact ⟨σ.face1, hv⟩
    | 2 => noneNetBundle T (flowLabels G v T ω j) hoff
    | 3 => highTriangleBundle hG T j hω hact ⟨σ.face3, hv⟩
  have he : ∀ i, IsUnitaryIso (e i)
    | 0 => (isUnitaryIso_triangleBundles hG T (j := j) hω hact).2.1 _
    | 1 => (isUnitaryIso_triangleBundles hG T (j := j) hω hact).2.1 _
    | 2 => isUnitaryIso_noneNetBundle hoff
    | 3 => (isUnitaryIso_triangleBundles hG T (j := j) hω hact).2.2 _
  let N : ∀ b, (simpleObj T (T.dual (j e₂₃)) ⊗ simpleObj T (j e₁₂)) ⊗
        (a (Gluing.sidePair b).1 ⊗ a (Gluing.sidePair b).2) ⟶
      (P (Gluing.sidePair b).1 ⊗ a (Gluing.sidePair b).1) ⊗
        (P (Gluing.sidePair b).2 ⊗ a (Gluing.sidePair b).2)
    | true => (bif b₁ then 1 else T.topologicalSpin B (j e₁₂)) • adjointHom
        (LocalModel.fuseCornerCross (simpleObj T (j e₁₂)) (simpleObj T (T.dual (j e₂₃)))
          (a 3) (a 1))
    | false => ((bif b₁ then 1 else T.topologicalSpin B (j e₁₂)) *
        star (T.topologicalSpin B (j e₁₂))) •
        LocalModel.cornerTwo (simpleObj T (j e₁₂)) (simpleObj T (T.dual (j e₂₃))) (a 2) (a 0)
  exact (G.exists_innerFamily_thirdPlace (σ := ⟨σ⟩)
    (fun s y => act_localPoint hG hact (k := 2) hv s y) B (hG.1 ⟨σ⟩)
    (e := e) rfl rfl rfl rfl a N rfl rfl).elim fun _ he₀ => by
    refine (tetEntry_eq_orientedValue hG.1
      (netKernels (ofSystem G.dualSystem) act (flowLabels G v T ω j) B G.dualBranching) γ β ⟨σ⟩
      hpos _ (G.vertexKernel_netKernels (flowLabels G v T ω j) B ⟨σ⟩) he₀.1 he N he₀.2 J x₃ x₁ x₂
      x₀ h₃ h₁ h₂ h₀).trans (congrArg (orientedValue oτ β σ) ?_)
    refine qtrace_thirdPlace B _ _ _ b₁ _ _ _ _ _ _ ?_ (β.2 σ)
    generalize h.label σ.face2 n₁ n₂ n₃ = hl
    revert x₂ hl
    generalize β.1 σ.face2 = c
    intro x _ hl
    subst hl
    exact (Category.comp_id _).trans (whiskerRight_noneNetBundle_coordinate hoff x)

end

end LatticeConjectures
