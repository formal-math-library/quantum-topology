/-
The two vertices of a tetrahedron at the second place of the lifted vertex.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.CornerNetShapes
import Canon.Lemmas.LatticeConjectures.CraneYetter.LocalModel
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualFamilies
import Canon.Lemmas.LatticeConjectures.CraneYetter.IdleFace
import Canon.Lemmas.LatticeConjectures.CraneYetter.LoopGauge
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageHentry
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageModel
import Canon.Lemmas.LatticeConjectures.CraneYetter.TetrahedronValue

/-!
# The nets at a tetrahedron at the second place of a vertex

The two vertices of a tetrahedron whose second vertex is lifted carry, for the loops of its three
edges there, the strands that stay on one leg and the arc round the corner between the legs. So
the factor of the tetrahedron between two states is the model of that place, with the spin of the
loop of the middle edge inverted.

## Main results

* `LatticeConjectures.Modular.netFamily_cornerFirst_labels`,
  `LatticeConjectures.Modular.netFamily_arcSecond_labels`: the two shapes on labels.
* `LatticeConjectures.DualCellulation.Gluing.innerFamily_secondPlace`: the two vertices.
* `LatticeConjectures.tetEntry_secondPlace`: the factor of a tetrahedron at the second place.
-/

open CategoryTheory MonoidalCategory

namespace LatticeConjectures.LocalModel

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {P P₂ R R₂ Y Y' Z Z' a b : C}

/-- The vertex with the strands on the first leg may be read through changes of the strands. -/
theorem fuseCornerOne_naturality (f : P ⟶ P₂) (g : R ⟶ R₂) (a b : C) :
    ((f ⊗ₘ g) ▷ a ⊗ₘ 𝟙 (𝟙_ C ⊗ b)) ≫ fuseCornerOne P₂ R₂ a b =
      fuseCornerOne P R a b ≫ (f ⊗ₘ g) ▷ (a ⊗ b) := by
  have h : (g ▷ a) ≫ (β_ a R₂).inv ≫ (β_ R₂ a).inv =
      ((β_ a R).inv ≫ (β_ R a).inv) ≫ g ▷ a := by
    rw [BraidedCategory.braiding_inv_naturality_left_assoc,
      BraidedCategory.braiding_inv_naturality_right, Category.assoc]
  simp only [fuseCornerOne, tensorHom_id, MonoidalCategory.tensorHom_def f g]
  calc
    _ = 𝟙 (((P ⊗ R) ⊗ a) ⊗ (𝟙_ C ⊗ b)) ⊗≫ f ▷ (R ⊗ a ⊗ b) ⊗≫
        P₂ ◁ (g ▷ a ≫ (β_ a R₂).inv ≫ (β_ R₂ a).inv) ▷ b ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ (R ⊗ a ⊗ b) ≫
          P₂ ◁ ((α_ R a b).inv ≫ ((β_ a R).inv ≫ (β_ R a).inv) ▷ b)) ⊗≫
        P₂ ◁ g ▷ (a ⊗ b) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The vertex with an arc may be read through changes of the strands that keep the creation of
the arc. -/
theorem cornerPair_naturality [ExactPairing Y Y'] [ExactPairing Z Z'] (f : P ⟶ P₂) (g : R ⟶ R₂)
    {h : Y ⟶ Z} {h' : Y' ⟶ Z'} (hη : η_ Y Y' ≫ (h ⊗ₘ h') = η_ Z Z') (a b : C) :
    (f ⊗ₘ g) ▷ (a ⊗ b) ≫ cornerPair P₂ R₂ a b (Y := Z) (Y' := Z') =
      cornerPair P R a b (Y := Y) (Y' := Y') ≫
        ((f ⊗ₘ h) ▷ a ⊗ₘ (g ⊗ₘ h') ▷ b) := by
  have inner : g ▷ (a ⊗ b) ⊗≫ (β_ R₂ a).hom ▷ b ⊗≫ η_ Z Z' ▷ (a ⊗ R₂ ⊗ b) ⊗≫
        Z ◁ ((β_ (a ⊗ R₂) Z').inv ▷ b) =
      𝟙 _ ⊗≫ (β_ R a).hom ▷ b ⊗≫ η_ Y Y' ▷ (a ⊗ R ⊗ b) ⊗≫
        Y ◁ ((β_ (a ⊗ R) Y').inv ▷ b) ⊗≫ h ▷ ((a ⊗ R) ⊗ Y' ⊗ b) ⊗≫
          Z ◁ (a ◁ g) ▷ (Y' ⊗ b) ⊗≫ Z ◁ (a ⊗ R₂) ◁ h' ▷ b ⊗≫ 𝟙 _ := by
    rw [← hη, MonoidalCategory.tensorHom_def h h']
    calc
      _ = 𝟙 _ ⊗≫ (g ▷ a ≫ (β_ R₂ a).hom) ▷ b ⊗≫ η_ Y Y' ▷ (a ⊗ R₂ ⊗ b) ⊗≫
          (h ▷ Y' ≫ Z ◁ h') ▷ (a ⊗ R₂ ⊗ b) ⊗≫ Z ◁ ((β_ (a ⊗ R₂) Z').inv ▷ b) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (β_ R a).hom ▷ b ⊗≫
          ((𝟙_ C) ◁ ((a ◁ g) ▷ b ≫ (α_ a R₂ b).hom) ≫ η_ Y Y' ▷ (a ⊗ R₂ ⊗ b)) ⊗≫
          (h ▷ Y' ≫ Z ◁ h') ▷ (a ⊗ R₂ ⊗ b) ⊗≫ Z ◁ ((β_ (a ⊗ R₂) Z').inv ▷ b) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_left]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ R a).hom ▷ b ⊗≫ η_ Y Y' ▷ ((a ⊗ R) ⊗ b) ⊗≫
          (Y ◁ ((Y' ◁ ((a ◁ g) ▷ b)) ≫ h' ▷ ((a ⊗ R₂) ⊗ b)) ≫ h ▷ (Z' ⊗ (a ⊗ R₂) ⊗ b)) ⊗≫
          Z ◁ ((β_ (a ⊗ R₂) Z').inv ▷ b) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, MonoidalCategory.whiskerLeft_comp Y, Category.assoc, whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ (β_ R a).hom ▷ b ⊗≫ η_ Y Y' ▷ ((a ⊗ R) ⊗ b) ⊗≫
          h ▷ (Y' ⊗ (a ⊗ R) ⊗ b) ⊗≫
          Z ◁ (((h' ⊗ₘ (a ◁ g)) ≫ (β_ (a ⊗ R₂) Z').inv) ▷ b) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, MonoidalCategory.tensorHom_def']; monoidal
      _ = 𝟙 _ ⊗≫ (β_ R a).hom ▷ b ⊗≫ η_ Y Y' ▷ ((a ⊗ R) ⊗ b) ⊗≫
          (h ▷ (Y' ⊗ (a ⊗ R) ⊗ b) ≫
            Z ◁ ((α_ Y' (a ⊗ R) b).inv ≫ (β_ (a ⊗ R) Y').inv ▷ b)) ⊗≫
          Z ◁ ((a ◁ g) ▷ Y' ≫ (a ⊗ R₂) ◁ h') ▷ b ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_inv_naturality, MonoidalCategory.tensorHom_def (a ◁ g)]
        monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ f ▷ (R ⊗ a ⊗ b) ⊗≫ P₂ ◁ (g ▷ (a ⊗ b) ⊗≫ (β_ R₂ a).hom ▷ b ⊗≫
        η_ Z Z' ▷ (a ⊗ R₂ ⊗ b) ⊗≫ Z ◁ ((β_ (a ⊗ R₂) Z').inv ▷ b)) ⊗≫ 𝟙 _ := by
      simp only [cornerPair, MonoidalCategory.tensorHom_def f g]; monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ (R ⊗ a ⊗ b) ≫ P₂ ◁ (𝟙 (R ⊗ a ⊗ b) ⊗≫ (β_ R a).hom ▷ b ⊗≫
          η_ Y Y' ▷ (a ⊗ R ⊗ b) ⊗≫ Y ◁ ((β_ (a ⊗ R) Y').inv ▷ b))) ⊗≫
        P₂ ◁ (h ▷ ((a ⊗ R) ⊗ Y' ⊗ b) ⊗≫
          Z ◁ (a ◁ g) ▷ (Y' ⊗ b) ⊗≫ Z ◁ (a ⊗ R₂) ◁ h' ▷ b) ⊗≫ 𝟙 _ := by
      rw [inner]; monoidal
    _ = _ := by
      rw [← whisker_exchange]
      simp only [cornerPair, MonoidalCategory.tensorHom_def]
      monoidal

end LatticeConjectures.LocalModel

namespace LatticeConjectures.Modular

open FusionTheory CombinatorialMapB

noncomputable section

universe u'

variable {D : Type u'} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {act : P → Bool} {dir : E → D}
  {M : Type u'} [Fintype M] [DecidableEq M] {T : FusionTheory M} {lab : P → M}
  {r z c p q p' q' : Γ.SidePoint L.mid L.corner} {x y w : M × Bool}

variable (B : T.Braiding) {d : D} {out : Bool}

/-- **The strands stay on the first leg, that of the top sheet round the corner.** -/
theorem netFamily_cornerFirst (hdir : Γ.IsBranching dir) (hd : Γ.IsRoot dir d)
    (hout : dir (Γ.edge d) = d ↔ out = true)
    (hR : bundleWord L act dir (Γ.edge d) = onePerSheet r z)
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)) = below [p, q])
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)) = below [])
    (hC : cornerWord L act d out = ![[], [c], []])
    (hr : pointLabel L lab r = x) (hz : pointLabel L lab z = y)
    (c₁ : vertexChord L out (joinPoint r) = p) (c₂ : vertexChord L out (joinPoint z) = joinPoint c)
    (c₃ : vertexChord L out q = c) (hp : pointLabel L lab p = x) (hq : pointLabel L lab q = y)
    (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((pairNetBundle h₁ hp hq).hom ▷ a) ⊗ₘ ((noneNetBundle T lab h₂).hom ▷ b)) =
      (bif y.2 then 1 else T.topologicalSpin B y.1) •
        ((sheetsNetBundle hR hr hz).hom ▷ (a ⊗ b) ≫
          adjointHom (LocalModel.fuseCornerOne (pointObj T x) (pointObj T y) a b)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hc : (pointLabel L lab c).2 = !y.2 := by
    rw [← c₃, pointLabel_vertexChord, hq]
  have hn : ∀ top, ((VertexWords.mk (onePerSheet r z) (below [p, q]) (below [])
      ![[], [c], []]).word joinPoint top).Nodup := fun top => by
    rw [← hR, ← h₁, ← h₂, ← hC]
    exact (isCups_vertexCups (T := T) (lab := lab) (act := act) hdir hd hout top).1
  have key : ∀ {wR w₁ w₂ : Bool → List (Γ.SidePoint L.mid L.corner)}
      {wC : Fin 3 → List (Γ.SidePoint L.mid L.corner)}
      (eR : wR = onePerSheet r z) (e₁ : w₁ = below [p, q]) (e₂ : w₂ = below []),
      wC = ![[], [c], []] →
      (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab out) B
          ⟨wR, w₁, w₂, wC⟩).app a b ≫
        (((eqToIso (congrArg (wordBundle T _) e₁) ≪≫ pairBundle hp hq).hom ▷ a) ⊗ₘ
          ((eqToIso (congrArg (wordBundle T _) e₂) ≪≫ noneBundle T _).hom ▷ b)) =
        (bif y.2 then 1 else T.topologicalSpin B y.1) •
          ((eqToIso (congrArg (wordBundle T _) eR) ≪≫ sheetsBundle hr hz).hom ▷ (a ⊗ b) ≫
            adjointHom (LocalModel.fuseCornerOne (pointObj T x) (pointObj T y) a b)) := by
    intro wR w₁ w₂ wC eR e₁ e₂ eC
    subst eR e₁ e₂ eC
    simp only [eqToIso_refl, Iso.refl_trans]
    refine (wordFamily_cornerFirst (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab out) B hr hz c₁ c₂ c₃ hp hq hn a b).trans ?_
    rw [hc, Bool.cond_not]
  rw [netFamily_app_eq]
  exact key hR h₁ h₂ hC

/-- **A strand to each leg and an arc round the corner, the strand below on the first leg.** -/
theorem netFamily_arcSecond (hdir : Γ.IsBranching dir) (hd : Γ.IsRoot dir d)
    (hout : dir (Γ.edge d) = d ↔ out = true)
    (hR : bundleWord L act dir (Γ.edge d) = onePerSheet r z)
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)) = below [p, q])
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)) = below [p', q'])
    (hC : cornerWord L act d out = ![[], [c], []])
    (hr : pointLabel L lab r = x) (hz : pointLabel L lab z = y)
    (c₁ : vertexChord L out (joinPoint r) = p) (c₂ : vertexChord L out (joinPoint z) = joinPoint c)
    (c₃ : vertexChord L out c = p') (c₄ : vertexChord L out q = q')
    (hp : pointLabel L lab p = x) (hq : pointLabel L lab q = w)
    (hp' : pointLabel L lab p' = y) (hq' : pointLabel L lab q' = opposite w)
    [ExactPairing (pointObj T w) (pointObj T (opposite w))]
    (hη : η_ (pointObj T w) (pointObj T (opposite w)) = cup w) (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((pairNetBundle h₁ hp hq).hom ▷ a) ⊗ₘ ((pairNetBundle h₂ hp' hq').hom ▷ b)) =
      ((bif y.2 then 1 else T.topologicalSpin B y.1) *
          star (T.topologicalSpin B y.1)) •
        ((sheetsNetBundle hR hr hz).hom ▷ (a ⊗ b) ≫
          LocalModel.cornerPair (pointObj T x) (pointObj T y) a b
            (Y := pointObj T w) (Y' := pointObj T (opposite w))) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hc : (pointLabel L lab c).2 = !y.2 := by
    rw [← hp', ← c₃, pointLabel_vertexChord, Bool.not_not]
  have hn : ∀ top, ((VertexWords.mk (onePerSheet r z) (below [p, q]) (below [p', q'])
      ![[], [c], []]).word joinPoint top).Nodup := fun top => by
    rw [← hR, ← h₁, ← h₂, ← hC]
    exact (isCups_vertexCups (T := T) (lab := lab) (act := act) hdir hd hout top).1
  have key : ∀ {wR w₁ w₂ : Bool → List (Γ.SidePoint L.mid L.corner)}
      {wC : Fin 3 → List (Γ.SidePoint L.mid L.corner)}
      (eR : wR = onePerSheet r z) (e₁ : w₁ = below [p, q]) (e₂ : w₂ = below [p', q']),
      wC = ![[], [c], []] →
      (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab out) B
          ⟨wR, w₁, w₂, wC⟩).app a b ≫
        (((eqToIso (congrArg (wordBundle T _) e₁) ≪≫ pairBundle hp hq).hom ▷ a) ⊗ₘ
          ((eqToIso (congrArg (wordBundle T _) e₂) ≪≫ pairBundle hp' hq').hom ▷ b)) =
        ((bif y.2 then 1 else T.topologicalSpin B y.1) *
            star (T.topologicalSpin B y.1)) •
          ((eqToIso (congrArg (wordBundle T _) eR) ≪≫ sheetsBundle hr hz).hom ▷ (a ⊗ b) ≫
            LocalModel.cornerPair (pointObj T x) (pointObj T y) a b
              (Y := pointObj T w) (Y' := pointObj T (opposite w))) := by
    intro wR w₁ w₂ wC eR e₁ e₂ eC
    subst eR e₁ e₂ eC
    simp only [eqToIso_refl, Iso.refl_trans]
    refine (wordFamily_arcSecond (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab out) B hr hz c₁ c₂ c₃ c₄ hp hq hp' hq' hn hη a b).trans ?_
    rw [hc, Bool.cond_not]
  rw [netFamily_app_eq]
  exact key hR h₁ h₂ hC

/-! ### In labels -/

variable (T) in
/-- The point opposite to the opposite of a loop's point as the label of its edge. -/
def loopTurnIso (b : Bool) (j : M) :
    pointObj T (opposite (opposite (loopSeen T b j))) ≅ simpleObj T j :=
  eqToIso ((congrArg (pointObj T) (show opposite (opposite (loopSeen T b j)) = loopSeen T b j by
    cases b <;> rfl)).trans (pointObj_loopSeen b j))

variable {bx bm bz : Bool} {jx jy jz : M}

/-- **The vertex with the strands on the first leg, in labels.** -/
theorem netFamily_cornerFirst_labels (hdir : Γ.IsBranching dir) (hd : Γ.IsRoot dir d)
    (hout : dir (Γ.edge d) = d ↔ out = true)
    (hR : bundleWord L act dir (Γ.edge d) = onePerSheet r z)
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)) = below [p, q])
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)) = below [])
    (hC : cornerWord L act d out = ![[], [c], []])
    (c₁ : vertexChord L out (joinPoint r) = p) (c₂ : vertexChord L out (joinPoint z) = joinPoint c)
    (c₃ : vertexChord L out q = c) (hr : pointLabel L lab r = loopSeen T bx jx)
    (hz : pointLabel L lab z = opposite (loopSeen T bm jy))
    (hp : pointLabel L lab p = loopSeen T bx jx)
    (hq : pointLabel L lab q = opposite (loopSeen T bm jy)) (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((pairNetBundle h₁ hp hq ≪≫ (loopIso T bx jx ⊗ᵢ loopBackIso T bm jy)).hom ▷ a) ⊗ₘ
          ((noneNetBundle T lab h₂).hom ▷ b)) =
      (sheetsNetBundle hR hr hz ≪≫ (loopIso T bx jx ⊗ᵢ loopBackIso T bm jy)).hom ▷ (a ⊗ b) ≫
        adjointHom (star (bif bm then T.topologicalSpin B jy else 1) •
          LocalModel.fuseCornerOne (simpleObj T jx) (simpleObj T (T.dual jy)) a b) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hs : (bif (opposite (loopSeen T bm jy)).2 then 1
      else T.topologicalSpin B (opposite (loopSeen T bm jy)).1) =
        bif bm then T.topologicalSpin B jy else 1 := by
    cases bm <;> rfl
  have h := netFamily_cornerFirst B hdir hd hout hR h₁ h₂ hC hr hz c₁ c₂ c₃ hp hq a b
  rw [hs] at h
  have e := congrArg adjointHom (LocalModel.fuseCornerOne_naturality
    (loopIso T bx jx).inv (loopBackIso T bm jy).inv a b)
  rw [adjointHom_comp, adjointHom_comp, adjointHom_tensorHom, adjointHom_whiskerRight,
    adjointHom_whiskerRight, adjointHom_tensorHom, adjointHom_id, ← adjointHom_loopIso,
    ← adjointHom_loopBackIso, adjointHom_adjointHom, adjointHom_adjointHom] at e
  simp only [Iso.trans_hom, tensorIso_hom, comp_whiskerRight, adjointHom_smul, star_star,
    Linear.comp_smul, Category.assoc]
  rw [← Category.comp_id ((noneNetBundle T lab h₂).hom ▷ b), ← tensorHom_comp_tensorHom,
    reassoc_of% h, Linear.smul_comp, Category.assoc, e]

/-- **The vertex with an arc round the corner, in labels.** -/
theorem netFamily_arcSecond_labels (hdir : Γ.IsBranching dir) (hd : Γ.IsRoot dir d)
    (hout : dir (Γ.edge d) = d ↔ out = true)
    (hR : bundleWord L act dir (Γ.edge d) = onePerSheet r z)
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)) = below [p, q])
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)) = below [p', q'])
    (hC : cornerWord L act d out = ![[], [c], []])
    (c₁ : vertexChord L out (joinPoint r) = p) (c₂ : vertexChord L out (joinPoint z) = joinPoint c)
    (c₃ : vertexChord L out c = p') (c₄ : vertexChord L out q = q')
    (hr : pointLabel L lab r = loopSeen T bx jx)
    (hz : pointLabel L lab z = opposite (loopSeen T bm jy))
    (hp : pointLabel L lab p = loopSeen T bx jx)
    (hq : pointLabel L lab q = opposite (loopSeen T bz jz))
    (hp' : pointLabel L lab p' = opposite (loopSeen T bm jy))
    (hq' : pointLabel L lab q' = loopSeen T bz jz) (a b : T.Obj) :
    letI := B.braidedCategory
    letI := labelPairingReverse (T := T) jz
    (netFamily L act dir lab B d out).app a b ≫
        (((pairNetBundle h₁ hp hq ≪≫ (loopIso T bx jx ⊗ᵢ loopBackIso T bz jz)).hom ▷ a) ⊗ₘ
          ((pairNetBundle h₂ hp' hq' ≪≫ (loopBackIso T bm jy ⊗ᵢ loopIso T bz jz)).hom ▷ b)) =
      (sheetsNetBundle hR hr hz ≪≫ (loopIso T bx jx ⊗ᵢ loopBackIso T bm jy)).hom ▷ (a ⊗ b) ≫
        (((bif bm then T.topologicalSpin B jy else 1) * star (T.topologicalSpin B jy)) •
          LocalModel.cornerPair (simpleObj T jx) (simpleObj T (T.dual jy)) a b
            (Y := simpleObj T (T.dual jz)) (Y' := simpleObj T jz)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let _ := labelPairingReverse (T := T) jz
  let w := opposite (loopSeen T bz jz)
  let _ : ExactPairing (pointObj T w) (pointObj T (opposite w)) :=
    exactPairingCongr (loopBackIso T bz jz) (loopTurnIso T bz jz)
  have hcong : η_ (pointObj T w) (pointObj T (opposite w)) ≫
      ((loopBackIso T bz jz).hom ⊗ₘ (loopTurnIso T bz jz).hom) =
        η_ (simpleObj T (T.dual jz)) (simpleObj T jz) := by
    change ((η_ _ _ ≫ _ ◁ (loopTurnIso T bz jz).inv) ≫ (loopBackIso T bz jz).inv ▷ _) ≫ _ = _
    simp [w, MonoidalCategory.tensorHom_def]
  have hη : η_ (pointObj T w) (pointObj T (opposite w)) = cup w := by
    rw [← cancel_mono ((loopBackIso T bz jz).hom ⊗ₘ (loopTurnIso T bz jz).hom), hcong]
    exact (cup_opposite_loopSeen bz jz).symm
  have hw : loopSeen T bz jz = opposite w := by cases bz <;> rfl
  have hs : (bif (opposite (loopSeen T bm jy)).2 then 1
      else T.topologicalSpin B (opposite (loopSeen T bm jy)).1) *
        star (T.topologicalSpin B (opposite (loopSeen T bm jy)).1) =
      (bif bm then T.topologicalSpin B jy else 1) * star (T.topologicalSpin B jy) := by
    cases bm <;> simp [loopSeen, B.topologicalSpin_dual]
  have hb : ∀ (x y : M × Bool) (h : x = y) (h₂' : pointLabel L lab q' = x)
      (e : pointObj T y ≅ simpleObj T jz),
      pairNetBundle h₂ hp' h₂' ≪≫ (loopBackIso T bm jy ⊗ᵢ (pointEq h ≪≫ e)) =
        pairNetBundle h₂ hp' (h₂'.trans h) ≪≫ (loopBackIso T bm jy ⊗ᵢ e) := by
    rintro x _ rfl h₂' e
    simp [pointEq]
  have hE : pairNetBundle h₂ hp' hq' ≪≫ (loopBackIso T bm jy ⊗ᵢ loopIso T bz jz) =
      pairNetBundle h₂ hp' (hq'.trans hw) ≪≫
        (loopBackIso T bm jy ⊗ᵢ loopTurnIso T bz jz) := by
    rw [← hb _ _ hw hq']
    congr 2
    simp [loopIso, loopTurnIso, pointEq]
  have h := netFamily_arcSecond B hdir hd hout hR h₁ h₂ hC hr hz c₁ c₂ c₃ c₄ hp hq hp'
    (hq'.trans hw) hη a b
  rw [hs] at h
  rw [hE]
  simp only [Iso.trans_hom, tensorIso_hom, comp_whiskerRight, Category.assoc]
  rw [← tensorHom_comp_tensorHom, reassoc_of% h, Linear.smul_comp, Category.assoc,
    Linear.comp_smul, Linear.comp_smul, LocalModel.cornerPair_naturality _ _ hcong]

end

end LatticeConjectures.Modular

namespace LatticeConjectures.DualCellulation

open FusionTheory LatticeConjectures.Modular CombinatorialMapB

/-- The point of the inner edge below. -/
def innerBelow (s : Bool) : LocalPoint :=
  bif s then ⟨0, false, false, ⟨0, by decide⟩⟩ else ⟨0, false, false, ⟨2, by decide⟩⟩

/-- The point of the inner edge above. -/
def innerAbove : LocalPoint :=
  ⟨0, false, true, ⟨0, by decide⟩⟩

/-- The point of the corner between the legs in a sheet. -/
def middleCorner (top : Bool) : LocalPoint :=
  ⟨1, true, top, ⟨0, by cases top <;> decide⟩⟩

/-- The points of a leg at the second place, in the order of the leg. -/
def legPoints (s : Bool) : Fin 3 → Fin 3 → LocalPoint
  | k, i => if h : k = 0 then innerAbove else ⟨k, false, false, Fin.cast (by
      simp [sideCount, h]) (bif s then i.rev else i)⟩

-- deciding the table needs a larger search for instances
set_option synthInstance.maxSize 4000 in
/-- The selected lists at the two vertices, at the second place. -/
theorem secondPlace_table : ∀ pos s : Bool,
    (localSide 0 false false s).filter (avoidsPlace 1 pos s) = [innerBelow s] ∧
    (localSide 0 false true s).filter (avoidsPlace 1 pos s) = [innerAbove] ∧
    (localSide 1 true (!s) (!s)).filter (avoidsPlace 1 pos s) = [middleCorner (!s)] ∧
    (localSide (firstDart s) false true (!s)).filter (avoidsPlace 1 pos s) = [] ∧
    (localSide (secondDart s) false true (!s)).filter (avoidsPlace 1 pos s) = [] ∧
    (localSide (firstDart s) false false (!s)).filter (avoidsPlace 1 pos s) =
      [legPoints s (firstDart s) 0, legPoints s (firstDart s) 2] ∧
    (localSide (secondDart s) false false (!s)).filter (avoidsPlace 1 pos s) =
      (bif pos ^^ s then [] else [legPoints s (secondDart s) 0, legPoints s (secondDart s) 1]) ∧
    localChord pos (innerBelow s) = legPoints s (firstDart s) 0 ∧
    localChord pos innerAbove = middleCorner true ∧
    ((pos ^^ s) = true → localChord pos (legPoints s (firstDart s) 2) = middleCorner false) ∧
    ((pos ^^ s) = false → localChord pos (middleCorner false) = legPoints s (secondDart s) 0 ∧
      localChord pos (legPoints s (firstDart s) 2) = legPoints s (secondDart s) 1) := by
  decide

noncomputable section

namespace Gluing

universe u v w

variable {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q) [Fintype Tet]
  [DecidableEq Tet]

/-- A point on a leg at a vertex as the point of the edge. -/
def legEnd (σ : Tet) (s : Bool) (y : LocalPoint) : G.Point :=
  (bif !s then joinPoint else id) (G.localPoint σ s y)

/-- A point on the inner edge at a vertex as the point of the edge. -/
def innerEnd (σ : Tet) (s : Bool) (y : LocalPoint) : G.Point :=
  (bif s then joinPoint else id) (G.localPoint σ s y)

variable {act : G.Plaquette → Bool} {σ : Tet}
  (hsel : ∀ s y, act (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y)) =
    avoidsPlace 1 (G.pos σ) s y)

include hsel

/-- The words of the root and of the corners at the second place. -/
theorem secondPlace_root (s : Bool) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (G.dualMap.edge ((σ, s), 0)) =
        onePerSheet (G.innerEnd σ s (innerBelow s)) (G.innerEnd σ s innerAbove) ∧
      cornerWord (ofSystem G.dualSystem) act ((σ, s), 0) (!s) =
        ![[], [G.localPoint σ s (middleCorner (!s))], []] := by
  obtain ⟨h₀, h₁, hc, -⟩ := secondPlace_table (G.pos σ) s
  constructor
  · funext top
    rw [G.bundleWord_root (hsel s)]
    cases top
    · rw [h₀]; rfl
    · rw [h₁]; rfl
  · funext i
    by_cases hi : i = 1
    · subst hi
      rw [G.cornerWord_middle (hsel s), hc]
      rfl
    · rw [G.cornerWord_outer hi]
      fin_cases i <;> first | rfl | exact absurd rfl hi

/-- The words of the legs at the second place. -/
theorem secondPlace_legs (s : Bool) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir
          (G.dualMap.edge (G.dualMap.firstLeg G.dualDir ((σ, s), 0))) =
        below [G.legEnd σ s (legPoints s (firstDart s) 0),
          G.legEnd σ s (legPoints s (firstDart s) 2)] ∧
      bundleWord (ofSystem G.dualSystem) act G.dualDir
          (G.dualMap.edge (G.dualMap.secondLeg G.dualDir ((σ, s), 0))) =
        below (bif G.pos σ ^^ s then [] else
          [G.legEnd σ s (legPoints s (secondDart s) 0),
            G.legEnd σ s (legPoints s (secondDart s) 1)]) := by
  obtain ⟨-, -, -, h₁, h₂, h₁', h₂', -⟩ := secondPlace_table (G.pos σ) s
  constructor <;> funext top
  · rw [G.bundleWord_firstLeg (hsel s)]
    cases top
    · rw [h₁']; rfl
    · rw [h₁]; rfl
  · rw [G.bundleWord_secondLeg (hsel s)]
    cases top
    · rw [h₂']; cases G.pos σ ^^ s <;> rfl
    · rw [h₂]; rfl

omit hsel

/-- A chord of the root, seen as a chord of the net. -/
theorem vertexChord_innerEnd (σ : Tet) (s : Bool) {y y' : LocalPoint}
    (h : localChord (G.pos σ) y = y') :
    vertexChord (ofSystem G.dualSystem) (!s) (joinPoint (G.innerEnd σ s y)) =
      G.legEnd σ s y' := by
  refine (congrArg _ ?_).trans (G.vertexChord_endPoint σ s (!s) h)
  cases s
  · rfl
  · exact joinPoint_joinPoint _

omit [DecidableEq Tet] in
/-- The corner in the sheet of the vertex. -/
theorem legEnd_middleCorner (σ : Tet) (s : Bool) :
    G.legEnd σ s (middleCorner false) = G.localPoint σ s (middleCorner (!s)) := by
  cases s <;> rfl

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

variable (T) in
/-- The strands of the loops on the four faces at the second place. -/
def secondBundle (x y z : M) : Fin 4 → T.Obj
  | 0 => simpleObj T (T.dual y) ⊗ simpleObj T z
  | 1 => 𝟙_ T.Obj
  | 2 => simpleObj T x ⊗ simpleObj T (T.dual z)
  | 3 => simpleObj T x ⊗ simpleObj T (T.dual y)

attribute [local instance] labelPairingReverse

variable (B : T.Braiding)

/-- The models of the two pairs of faces at the second place. -/
def secondModel (d : Bool) (x y z : M) (a : Fin 4 → T.Obj) : ∀ b,
    (simpleObj T x ⊗ simpleObj T (T.dual y)) ⊗ (a (sidePair b).1 ⊗ a (sidePair b).2) ⟶
      (secondBundle T x y z (sidePair b).1 ⊗ a (sidePair b).1) ⊗
        (secondBundle T x y z (sidePair b).2 ⊗ a (sidePair b).2)
  | true =>
    letI := B.braidedCategory
    adjointHom (star (bif d then T.topologicalSpin B y else 1) •
      LocalModel.fuseCornerOne (simpleObj T x) (simpleObj T (T.dual y)) (a 3) (a 1))
  | false =>
    letI := B.braidedCategory
    ((bif d then T.topologicalSpin B y else 1) * star (T.topologicalSpin B y)) •
      LocalModel.cornerPair (simpleObj T x) (simpleObj T (T.dual y)) (a 2) (a 0)
        (Y := simpleObj T (T.dual z)) (Y' := simpleObj T z)

variable {lab : G.Plaquette → M} {bx bm bz : Bool} {jx jy jz : M}
  {x₃ y₃ x₂ z₂ y₀ z₀ r₀ w₀ : G.Point}
  (hx₃ : Modular.pointLabel (ofSystem G.dualSystem) lab x₃ = loopSeen T bx jx)
  (hy₃ : Modular.pointLabel (ofSystem G.dualSystem) lab y₃ = opposite (loopSeen T bm jy))
  (hx₂ : Modular.pointLabel (ofSystem G.dualSystem) lab x₂ = loopSeen T bx jx)
  (hz₂ : Modular.pointLabel (ofSystem G.dualSystem) lab z₂ = opposite (loopSeen T bz jz))
  (hy₀ : Modular.pointLabel (ofSystem G.dualSystem) lab y₀ = opposite (loopSeen T bm jy))
  (hz₀ : Modular.pointLabel (ofSystem G.dualSystem) lab z₀ = loopSeen T bz jz)

section Faces

variable {f : Fin 4 → Tri}
  (h₃ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 3)) = below [x₃, y₃])
  (h₁ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 1)) = below [])
  (h₂ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 2)) = below [x₂, z₂])
  (h₀ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 0)) = below [y₀, z₀])

/-- The changes of the bundles of the four faces to the strands of the loops. -/
def secondFaces : ∀ i, G.strings T act lab (.inr (f i)) ≅ secondBundle T jx jy jz i
  | 0 => pairNetBundle h₀ hy₀ hz₀ ≪≫ (loopBackIso T bm jy ⊗ᵢ loopIso T bz jz)
  | 1 => noneNetBundle T lab h₁
  | 2 => pairNetBundle h₂ hx₂ hz₂ ≪≫ (loopIso T bx jx ⊗ᵢ loopBackIso T bz jz)
  | 3 => pairNetBundle h₃ hx₃ hy₃ ≪≫ (loopIso T bx jx ⊗ᵢ loopBackIso T bm jy)

end Faces

variable
  (h₃ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (G.face σ 3)) = below [x₃, y₃])
  (h₁ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (G.face σ 1)) = below [])
  (h₂ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (G.face σ 2)) = below [x₂, z₂])
  (h₀ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (G.face σ 0)) = below [y₀, z₀])

variable
  (hI : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inl σ) = onePerSheet r₀ w₀)
  (hr : Modular.pointLabel (ofSystem G.dualSystem) lab r₀ = loopSeen T bx jx)
  (hw : Modular.pointLabel (ofSystem G.dualSystem) lab w₀ = opposite (loopSeen T bm jy))

include hsel in
/-- The vertex of the faces `2, 0`: an arc round the corner. -/
theorem innerFamily_secondPlace_arc (a : Fin 4 → T.Obj) (s : Bool) (hb : (G.pos σ ^^ s) = false)
    (e₁ : G.dualMap.edge (G.dualMap.firstLeg G.dualDir ((σ, s), 0)) =
      .inr (G.face σ (sidePair false).1))
    (e₂ : G.dualMap.edge (G.dualMap.secondLeg G.dualDir ((σ, s), 0)) =
      .inr (G.face σ (sidePair false).2)) :
    ((netFamily (ofSystem G.dualSystem) act G.dualDir lab B ((σ, s), 0) (!s)).restrict
          (eqToHom (congrArg (G.strings T act lab) (G.edge_root σ s).symm))
          (eqToHom (congrArg (G.strings T act lab) e₁))
          (eqToHom (congrArg (G.strings T act lab) e₂))).app (a (sidePair false).1)
            (a (sidePair false).2) ≫
        (((G.secondFaces hx₃ hy₃ hx₂ hz₂ hy₀ hz₀ h₃ h₁ h₂ h₀ (sidePair false).1).hom ▷ _) ⊗ₘ
          ((G.secondFaces hx₃ hy₃ hx₂ hz₂ hy₀ hz₀ h₃ h₁ h₂ h₀ (sidePair false).2).hom ▷ _)) =
      (sheetsNetBundle hI hr hw ≪≫ (loopIso T bx jx ⊗ᵢ loopBackIso T bm jy)).hom ▷ _ ≫
        secondModel B bm jx jy jz a false := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  obtain ⟨hR, hC⟩ := G.secondPlace_root hsel s
  obtain ⟨hl₁, hl₂⟩ := G.secondPlace_legs hsel s
  obtain ⟨-, -, -, -, -, -, -, c₁, c₂, -, ha⟩ := secondPlace_table (G.pos σ) s
  have hd : G.dualMap.IsRoot G.dualDir ((σ, s), 0) := G.isRoot_inner σ s
  have hI' : onePerSheet r₀ w₀ =
      onePerSheet (G.innerEnd σ s (innerBelow s)) (G.innerEnd σ s innerAbove) :=
    hI.symm.trans (G.edge_root σ s ▸ hR)
  obtain rfl : r₀ = G.innerEnd σ s (innerBelow s) := by simpa [onePerSheet] using congrFun hI' false
  obtain rfl : w₀ = G.innerEnd σ s innerAbove := by simpa [onePerSheet] using congrFun hI' true
  have hp := G.vertexChord_innerEnd σ s c₁
  have hz : vertexChord (ofSystem G.dualSystem) (!s) (joinPoint (G.innerEnd σ s innerAbove)) =
      joinPoint (G.localPoint σ s (middleCorner (!s))) :=
    (G.vertexChord_innerEnd σ s c₂).trans (by cases s <;> rfl)
  obtain ⟨ha₁, ha₂⟩ := ha hb
  rw [hb, cond_false] at hl₂
  have hl₁' := (e₁ ▸ hl₁ : _ = below _)
  have hl₂' := (e₂ ▸ hl₂ : _ = below _)
  obtain ⟨rfl, hz'⟩ := List.cons.inj (congrFun (h₂.symm.trans hl₁') false)
  obtain ⟨rfl, -⟩ := List.cons.inj hz'
  obtain ⟨rfl, hz''⟩ := List.cons.inj (congrFun (h₀.symm.trans hl₂') false)
  obtain ⟨rfl, -⟩ := List.cons.inj hz''
  have hc₃ : vertexChord (ofSystem G.dualSystem) (!s) (G.localPoint σ s (middleCorner (!s))) =
      G.legEnd σ s (legPoints s (secondDart s) 0) := by
    rw [← G.legEnd_middleCorner]
    exact G.vertexChord_endPoint σ s (!s) ha₁
  exact restrict_app_eq
    (netFamily_arcSecond_labels B G.dualDir_isBranching hd (G.dualDir_inner_iff σ s) hR hl₁
      hl₂ hC hp hz hc₃ (G.vertexChord_endPoint σ s (!s) ha₂) hr hw hx₂ hz₂ hy₀ hz₀ _ _)
    (by rw [← Iso.trans_assoc, G.sheetsNetBundle_cast (G.edge_root σ s).symm])
    (by rw [← Iso.trans_assoc, G.pairNetBundle_cast lab e₁.symm]; rfl)
    (by rw [← Iso.trans_assoc, G.pairNetBundle_cast lab e₂.symm]; rfl)

include hsel in
/-- The vertex of the faces `3, 1`: the strands stay on the first leg. -/
theorem innerFamily_secondPlace_keep (a : Fin 4 → T.Obj) (s : Bool) (hb : (G.pos σ ^^ s) = true)
    (e₁ : G.dualMap.edge (G.dualMap.firstLeg G.dualDir ((σ, s), 0)) =
      .inr (G.face σ (sidePair true).1))
    (e₂ : G.dualMap.edge (G.dualMap.secondLeg G.dualDir ((σ, s), 0)) =
      .inr (G.face σ (sidePair true).2)) :
    ((netFamily (ofSystem G.dualSystem) act G.dualDir lab B ((σ, s), 0) (!s)).restrict
          (eqToHom (congrArg (G.strings T act lab) (G.edge_root σ s).symm))
          (eqToHom (congrArg (G.strings T act lab) e₁))
          (eqToHom (congrArg (G.strings T act lab) e₂))).app (a (sidePair true).1)
            (a (sidePair true).2) ≫
        (((G.secondFaces hx₃ hy₃ hx₂ hz₂ hy₀ hz₀ h₃ h₁ h₂ h₀ (sidePair true).1).hom ▷ _) ⊗ₘ
          ((G.secondFaces hx₃ hy₃ hx₂ hz₂ hy₀ hz₀ h₃ h₁ h₂ h₀ (sidePair true).2).hom ▷ _)) =
      (sheetsNetBundle hI hr hw ≪≫ (loopIso T bx jx ⊗ᵢ loopBackIso T bm jy)).hom ▷ _ ≫
        secondModel B bm jx jy jz a true := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  obtain ⟨hR, hC⟩ := G.secondPlace_root hsel s
  obtain ⟨hl₁, hl₂⟩ := G.secondPlace_legs hsel s
  obtain ⟨-, -, -, -, -, -, -, c₁, c₂, hk, -⟩ := secondPlace_table (G.pos σ) s
  have hd : G.dualMap.IsRoot G.dualDir ((σ, s), 0) := G.isRoot_inner σ s
  have hI' : onePerSheet r₀ w₀ =
      onePerSheet (G.innerEnd σ s (innerBelow s)) (G.innerEnd σ s innerAbove) :=
    hI.symm.trans (G.edge_root σ s ▸ hR)
  obtain rfl : r₀ = G.innerEnd σ s (innerBelow s) := by simpa [onePerSheet] using congrFun hI' false
  obtain rfl : w₀ = G.innerEnd σ s innerAbove := by simpa [onePerSheet] using congrFun hI' true
  have hp := G.vertexChord_innerEnd σ s c₁
  have hz : vertexChord (ofSystem G.dualSystem) (!s) (joinPoint (G.innerEnd σ s innerAbove)) =
      joinPoint (G.localPoint σ s (middleCorner (!s))) :=
    (G.vertexChord_innerEnd σ s c₂).trans (by cases s <;> rfl)
  rw [hb, cond_true] at hl₂
  have hl₁' := (e₁ ▸ hl₁ : _ = below _)
  obtain ⟨rfl, hy'⟩ := List.cons.inj (congrFun (h₃.symm.trans hl₁') false)
  obtain ⟨rfl, -⟩ := List.cons.inj hy'
  have hc₃ : vertexChord (ofSystem G.dualSystem) (!s)
      (G.legEnd σ s (legPoints s (firstDart s) 2)) =
      G.localPoint σ s (middleCorner (!s)) :=
    (G.vertexChord_endPoint σ s (!s) (hk hb)).trans (G.legEnd_middleCorner σ s)
  exact restrict_app_eq
    (netFamily_cornerFirst_labels B G.dualDir_isBranching hd (G.dualDir_inner_iff σ s) hR hl₁
      hl₂ hC hp hz hc₃ hr hw hx₃ hy₃ _ _)
    (by rw [← Iso.trans_assoc, G.sheetsNetBundle_cast (G.edge_root σ s).symm])
    (by rw [← Iso.trans_assoc, G.pairNetBundle_cast lab e₁.symm]; rfl)
    ((G.noneNetBundle_cast e₂.symm _).trans rfl)

include hsel in
/-- **The two vertices at the second place.** -/
theorem innerFamily_secondPlace (a : Fin 4 → T.Obj) (s : Bool) :
    (G.innerFamily act lab B σ s).app (a (statePair (G.pos σ) s).1) (a (statePair (G.pos σ) s).2) ≫
        (((G.secondFaces hx₃ hy₃ hx₂ hz₂ hy₀ hz₀ h₃ h₁ h₂ h₀ (statePair (G.pos σ) s).1).hom ▷ _) ⊗ₘ
          ((G.secondFaces hx₃ hy₃ hx₂ hz₂ hy₀ hz₀ h₃ h₁ h₂ h₀
            (statePair (G.pos σ) s).2).hom ▷ _)) =
      (sheetsNetBundle hI hr hw ≪≫ (loopIso T bx jx ⊗ᵢ loopBackIso T bm jy)).hom ▷ _ ≫
        secondModel B bm jx jy jz a (G.pos σ ^^ s) := by
  have key : ∀ (b : Bool) (_ : (G.pos σ ^^ s) = b)
      (e₁ : G.dualMap.edge (G.dualMap.firstLeg G.dualDir ((σ, s), 0)) =
        .inr (G.face σ (sidePair b).1))
      (e₂ : G.dualMap.edge (G.dualMap.secondLeg G.dualDir ((σ, s), 0)) =
        .inr (G.face σ (sidePair b).2)),
      ((netFamily (ofSystem G.dualSystem) act G.dualDir lab B ((σ, s), 0) (!s)).restrict
          (eqToHom (congrArg (G.strings T act lab) (G.edge_root σ s).symm))
          (eqToHom (congrArg (G.strings T act lab) e₁))
          (eqToHom (congrArg (G.strings T act lab) e₂))).app (a (sidePair b).1) (a (sidePair b).2) ≫
        (((G.secondFaces hx₃ hy₃ hx₂ hz₂ hy₀ hz₀ h₃ h₁ h₂ h₀ (sidePair b).1).hom ▷ _) ⊗ₘ
          ((G.secondFaces hx₃ hy₃ hx₂ hz₂ hy₀ hz₀ h₃ h₁ h₂ h₀ (sidePair b).2).hom ▷ _)) =
      (sheetsNetBundle hI hr hw ≪≫ (loopIso T bx jx ⊗ᵢ loopBackIso T bm jy)).hom ▷ _ ≫
        secondModel B bm jx jy jz a b := by
    rintro (_ | _) hb e₁ e₂
    · exact G.innerFamily_secondPlace_arc hsel B hx₃ hy₃ hx₂ hz₂ hy₀ hz₀ h₃ h₁ h₂ h₀ hI hr hw a s
        hb e₁ e₂
    · exact G.innerFamily_secondPlace_keep hsel B hx₃ hy₃ hx₂ hz₂ hy₀ hz₀ h₃ h₁ h₂ h₀ hI hr hw a s
        hb e₁ e₂
  exact key _ rfl (G.edge_legs σ s).1 (G.edge_legs σ s).2

include hsel in
/-- The two vertices at the second place, at faces named by an equality. -/
theorem innerFamily_secondPlace_face {f : Fin 4 → Tri} (hf : G.face σ = f)
    (k₃ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 3)) = below [x₃, y₃])
    (k₁ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 1)) = below [])
    (k₂ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 2)) = below [x₂, z₂])
    (k₀ : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr (f 0)) = below [y₀, z₀])
    (a : Fin 4 → T.Obj) (s : Bool) :
    (G.innerFamily act lab B σ s).app (a (statePair (G.pos σ) s).1) (a (statePair (G.pos σ) s).2) ≫
        (((eqToIso (congrArg (fun t => G.strings T act lab (.inr t)) (congrFun hf _)) ≪≫
            G.secondFaces hx₃ hy₃ hx₂ hz₂ hy₀ hz₀ k₃ k₁ k₂ k₀
              (statePair (G.pos σ) s).1).hom ▷ _) ⊗ₘ
          ((eqToIso (congrArg (fun t => G.strings T act lab (.inr t)) (congrFun hf _)) ≪≫
            G.secondFaces hx₃ hy₃ hx₂ hz₂ hy₀ hz₀ k₃ k₁ k₂ k₀
              (statePair (G.pos σ) s).2).hom ▷ _)) =
      (sheetsNetBundle hI hr hw ≪≫ (loopIso T bx jx ⊗ᵢ loopBackIso T bm jy)).hom ▷ _ ≫
        secondModel B bm jx jy jz a (G.pos σ ^^ s) := by
  subst hf
  simp only [eqToIso_refl, Iso.refl_trans]
  exact G.innerFamily_secondPlace hsel B hx₃ hy₃ hx₂ hz₂ hy₀ hz₀ k₃ k₁ k₂ k₀ hI hr hw a s

end Gluing

end

end LatticeConjectures.DualCellulation

namespace LatticeConjectures

open DualCellulation LatticeConjectures.Modular PreAbstractSimplicialComplex FusionTheory
  CombinatorialMapB Skein.Splittings CraneYetter DualCellulation.Gluing

noncomputable section

universe u w w'

attribute [local instance] labelPairingReverse

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- The chain through the two vertices at the second place is the model of that place. -/
theorem qtrace_secondModel {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
    {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P} {act : P → Bool}
    {dir : E → D} {lab : P → M} {e : E} (h : bundleWord L act dir e = below []) (d : Bool)
    {x y z c₃ c₁ c₂ c₀ : M} (a : Fin 4 → M)
    (u : simpleObj T (a 3) ⊗ simpleObj T (a 1) ⟶ simpleObj T (a 2) ⊗ simpleObj T (a 0))
    (f₃ : simpleObj T c₃ ⟶ (simpleObj T x ⊗ simpleObj T (T.dual y)) ⊗ simpleObj T (a 3))
    (x₁ : (netBundle L act dir T lab e ⊗ simpleObj T (a 1)).carrier c₁)
    (g₂ : (simpleObj T x ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T (a 2) ⟶ simpleObj T c₂)
    (g₀ : (simpleObj T (T.dual y) ⊗ simpleObj T z) ⊗ simpleObj T (a 0) ⟶ simpleObj T c₀)
    (k : splitIndex T c₃ c₁ c₂ c₀) (hc : c₁ = a 1) :
    qtrace ((f₃ ⊗ₘ (component x₁ ≫ (noneNetBundle T lab h).hom ▷ _)) ≫
        adjointHom (secondModel B d x y z (fun i => simpleObj T (a i)) true) ≫
        (simpleObj T x ⊗ simpleObj T (T.dual y)) ◁ u ≫
        secondModel B d x y z (fun i => simpleObj T (a i)) false ≫ (g₂ ⊗ₘ g₀) ≫
        theoryCouponDual k) =
      modelTrace₁ B x y z u f₃ g₂ g₀
        (theoryCouponDual (castIndex (ι := splitIndex T) rfl hc rfl rfl k)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst hc
  rw [component_whiskerRight_noneNetBundle h x₁]
  change qtrace ((f₃ ⊗ₘ (λ_ (simpleObj T (a 1))).inv) ≫
      adjointHom (adjointHom (star (bif d then T.topologicalSpin B y else 1) •
        LocalModel.fuseCornerOne (simpleObj T x) (simpleObj T (T.dual y))
          (simpleObj T (a 3)) (simpleObj T (a 1)))) ≫
      (simpleObj T x ⊗ simpleObj T (T.dual y)) ◁ u ≫
      (((bif d then T.topologicalSpin B y else 1) * star (T.topologicalSpin B y)) •
        LocalModel.cornerPair (simpleObj T x) (simpleObj T (T.dual y)) (simpleObj T (a 2))
          (simpleObj T (a 0)) (Y := simpleObj T (T.dual z)) (Y' := simpleObj T z)) ≫
      (g₂ ⊗ₘ g₀) ≫ theoryCouponDual k) =
    (T.topologicalSpin B y)⁻¹ * qtrace ((f₃ ⊗ₘ (λ_ (simpleObj T (a 1))).inv) ≫
      LocalModel.fuseCornerOne _ _ _ _ ≫ (simpleObj T x ⊗ simpleObj T (T.dual y)) ◁ u ≫
      LocalModel.cornerPair _ _ _ _ ≫ (g₂ ⊗ₘ g₀) ≫ theoryCouponDual k)
  simp only [adjointHom_adjointHom, Linear.smul_comp, Linear.comp_smul, qtrace_smul]
  rw [inv_eq_of_mul_eq_one_left (B.star_topologicalSpin_mul y)]
  cases d
  · simp
  · simp only [cond_true]
    linear_combination
      (star (T.topologicalSpin B y) * qtrace ((f₃ ⊗ₘ (λ_ (simpleObj T (a 1))).inv) ≫
        LocalModel.fuseCornerOne _ _ _ _ ≫ (simpleObj T x ⊗ simpleObj T (T.dual y)) ◁ u ≫
        LocalModel.cornerPair _ _ _ _ ≫ (g₂ ⊗ₘ g₀) ≫ theoryCouponDual k)) *
        B.star_topologicalSpin_mul y

variable {Y : Type w} [TopologicalSpace Y] {τ : TriangulationB Y}
  {G : DualCellulation.Gluing (Tet.{u} τ) (Tri τ) (Edg τ)}
  [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)]
  {oτ : τ.Orientation 3} {v : Fin τ.numVertices} {ω : Edg τ → Bool} {j : EdgeAt v → M}
  {act : G.Plaquette → Bool}

/-- The two points of the inner edge below a tetrahedron whose second vertex is lifted carry the
loops of its two edges to the first and the third vertex. -/
theorem pointLabel_innerEnd_secondPlace (hG : IsGluingOf τ oτ G)
    (hω : ∀ (σ : Tet.{u} τ) (s : Bool) (y : LocalPoint),
      isExit (ofSystem G.dualSystem) (G.localPoint σ s y) =
        (ω (G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y))) !=
          localExit s y))
    (σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) (hv : σ.1.2.1 = v) :
    pointLabel (ofSystem G.dualSystem) (flowLabels G v T ω j)
          (G.innerEnd ⟨σ⟩ false (innerBelow false)) =
        edgePoint T ω j ⟨σ.face3.edge2, Or.inr hv⟩ ∧
      pointLabel (ofSystem G.dualSystem) (flowLabels G v T ω j)
          (G.innerEnd ⟨σ⟩ false innerAbove) =
        opposite (edgePoint T ω j ⟨σ.face3.edge0, Or.inl hv⟩) := by
  constructor
  · refine (pointLabel_localPoint_flow T hω ⟨σ⟩ false (innerBelow false) ⟨σ.face3.edge2, Or.inr hv⟩
      (Subtype.ext (hG.2.2 _ _ _ 0 1 (facePair_lt _ _ _) (by decide) ?_ ?_ ?_ ?_))).trans ?_
    any_goals (rw [(by decide : ∀ pos, facePair pos false (innerBelow false) = (2, 3))]; decide)
    rw [show decide (σ.face3.edge2.1.2 = v) = true from decide_eq_true hv]
    rfl
  · refine (pointLabel_localPoint_flow T hω ⟨σ⟩ false innerAbove ⟨σ.face3.edge0, Or.inl hv⟩
      (Subtype.ext (hG.2.2 _ _ _ 1 2 (facePair_lt _ _ _) (by decide) ?_ ?_ ?_ ?_))).trans ?_
    any_goals (rw [(by decide : ∀ pos, facePair pos false innerAbove = (0, 3))]; decide)
    rw [show decide (σ.face3.edge0.1.2 = v) = false from
      decide_eq_false (hv.symm.trans_lt σ.2.2.1).ne']
    rfl

/-- **The factor of a tetrahedron whose second vertex is lifted** is the oriented value of the
model of that place at the images of its junctions. -/
theorem tetEntry_secondPlace (hG : IsGluingOf τ oτ G)
    (hω : ∀ (σ : Tet.{u} τ) (s : Bool) (y : LocalPoint),
      isExit (ofSystem G.dualSystem) (G.localPoint σ s y) =
        (ω (G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y))) !=
          localExit s y))
    (hact : ∀ p, act p = true ↔ (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v)
    (γ β : CraneYetter.State τ (splitIndex T)) (h : AgreeOff v γ β)
    (σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) (hv : σ.1.2.1 = v)
    (J : ∀ t, Junction T
      (netBundle (ofSystem G.dualSystem) act G.dualDir T (flowLabels G v T ω j) (.inr t)))
    (x₃ : (netBundle (ofSystem G.dualSystem) act G.dualDir T (flowLabels G v T ω j)
      (.inr σ.face3) ⊗ simpleObj T (γ.1 σ.face3)).carrier (β.1 σ.face3))
    (x₁ : (netBundle (ofSystem G.dualSystem) act G.dualDir T (flowLabels G v T ω j)
      (.inr σ.face1) ⊗ simpleObj T (γ.1 σ.face1)).carrier (β.1 σ.face1))
    (x₂ : (netBundle (ofSystem G.dualSystem) act G.dualDir T (flowLabels G v T ω j)
      (.inr σ.face2) ⊗ simpleObj T (γ.1 σ.face2)).carrier (β.1 σ.face2))
    (x₀ : (netBundle (ofSystem G.dualSystem) act G.dualDir T (flowLabels G v T ω j)
      (.inr σ.face0) ⊗ simpleObj T (γ.1 σ.face0)).carrier (β.1 σ.face0))
    (h₃ : J σ.face3 = ⟨_, _, x₃⟩) (h₁ : J σ.face1 = ⟨_, _, x₁⟩)
    (h₂ : J σ.face2 = ⟨_, _, x₂⟩) (h₀ : J σ.face0 = ⟨_, _, x₀⟩) :
    G.tetEntry (netKernels (ofSystem G.dualSystem) act (flowLabels G v T ω j) B G.dualBranching)
        (stateCoupons T G hG.1 γ) (stateCoupons T G hG.1 β) ⟨σ⟩ J =
      orientedValue oτ β σ (modelTrace₁ B (j ⟨σ.face3.edge2, Or.inr hv⟩)
        (j ⟨σ.face3.edge0, Or.inl hv⟩) (j ⟨σ.face2.edge0, Or.inl hv⟩)
        (theoryCoupon (γ.2 σ))
        (component x₃ ≫ (midTriangleBundle hG T j hω hact ⟨σ.face3, hv⟩).hom ▷ _)
        ((midTriangleBundle hG T j hω hact ⟨σ.face2, hv⟩).inv ▷ _ ≫ coordinate x₂)
        ((lowTriangleBundle hG T j hω hact ⟨σ.face0, hv⟩).inv ▷ _ ≫ coordinate x₀)
        (theoryCouponDual (castIndex (ι := splitIndex T) rfl
          (h.label σ.face1 (σ.2.1.trans_eq hv).ne (hv.symm.trans_lt σ.2.2.1).ne'
            (hv.symm.trans_lt (σ.2.2.1.trans σ.2.2.2.1)).ne').symm rfl rfl (β.2 σ)))) := by
  let ex : EdgeAt v := ⟨σ.face3.edge2, Or.inr hv⟩
  let ey : EdgeAt v := ⟨σ.face3.edge0, Or.inl hv⟩
  let ez : EdgeAt v := ⟨σ.face2.edge0, Or.inl hv⟩
  have hsel := act_localPoint hG hact (σ := ⟨σ⟩) (k := 1) hv
  have hI := G.edge_root ⟨σ⟩ false ▸ (G.secondPlace_root hsel false).1
  obtain ⟨hr, hw⟩ := pointLabel_innerEnd_secondPlace (j := j) (T := T) hG hω σ hv
  have hn : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr σ.face1) = below [] :=
    bundleWord_triangle_off hG hact (σ.2.1.trans_eq hv).ne (hv.symm.trans_lt σ.2.2.1).ne'
      (hv.symm.trans_lt (σ.2.2.1.trans σ.2.2.2.1)).ne'
  let e : ∀ i, G.strings T act (flowLabels G v T ω j)
      (.inr (![σ.face0, σ.face1, σ.face2, σ.face3] i)) ≅ secondBundle T (j ex) (j ey) (j ez) i
    | 0 => lowTriangleBundle hG T j hω hact ⟨σ.face0, hv⟩
    | 1 => noneNetBundle T _ hn
    | 2 => midTriangleBundle hG T j hω hact ⟨σ.face2, hv⟩
    | 3 => midTriangleBundle hG T j hω hact ⟨σ.face3, hv⟩
  have hu := isUnitaryIso_triangleBundles hG T hω hact (j := j)
  refine (tetEntry_eq_orientedValue hG.1 _ γ β ⟨σ⟩ (hG.pos_eq_true_iff ⟨σ⟩) _
    (G.vertexKernel_netKernels _ B ⟨σ⟩)
    (e₀ := sheetsNetBundle hI hr hw ≪≫ (loopIso T _ (j ex) ⊗ᵢ loopBackIso T _ (j ey)))
    ((isUnitaryIso_sheetsNetBundle _ _ _).trans
      (isUnitaryIso_tensorIso (adjointHom_loopIso _ _) (adjointHom_loopBackIso _ _)))
    (e := e) ?_
    (secondModel B (ω ey.1 == decide (ey.1.1.2 = v)) (j ex) (j ey) (j ez)
      (fun i => simpleObj T (γ.1 (![σ.face0, σ.face1, σ.face2, σ.face3] i))))
    ?_ J x₃ x₁ x₂ x₀ h₃ h₁ h₂ h₀).trans ?_
  · intro i
    fin_cases i
    exacts [hu.1 _, isUnitaryIso_noneNetBundle _, hu.2.1 _, hu.2.1 _]
  · intro s
    have m₃ := trianglePoints_mid hG T j hω hact σ.face3 hv
    have m₂ := trianglePoints_mid hG T j hω hact σ.face2 hv
    have l₀ := trianglePoints_low hG T j hω hact σ.face0 hv
    exact G.innerFamily_secondPlace_face hsel B m₃.2.1 m₃.2.2 m₂.2.1 m₂.2.2 l₀.2.1 l₀.2.2
      hI hr hw (hG.1 ⟨σ⟩) m₃.1 hn m₂.1 l₀.1
      (fun i => simpleObj T (γ.1 (![σ.face0, σ.face1, σ.face2, σ.face3] i))) s
  · exact congrArg (orientedValue oτ β σ) (qtrace_secondModel B hn _
      (fun i => γ.1 (![σ.face0, σ.face1, σ.face2, σ.face3] i)) _ _ x₁ _ _ _ _)

/-- The factor at the second place with the junctions off the vertex completed by the labels of
the first state. -/
theorem DualCellulation.stageTetEntry_secondPlace [DecidableEq G.Plaquette] (hG : IsGluingOf τ oτ G)
    (hω : ∀ (σ : Tet.{u} τ) (s : Bool) (y : LocalPoint),
      isExit (ofSystem G.dualSystem) (G.localPoint σ s y) =
        (ω (G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y))) !=
          localExit s y))
    (γ β : CraneYetter.State τ (splitIndex T)) (h : AgreeOff v γ β)
    (x : ∀ t : {t // TriangleHasVertex v t},
      (G.strings T (vertexCurves G v) (flowLabels G v T ω j) (.inr t.1) ⊗
        simpleObj T (γ.1 t.1)).carrier (β.1 t.1))
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.1 = v}) :
    stageTetEntry T B hG γ β ω j ⟨⟨σ.1⟩, Or.inr (Or.inl σ.2)⟩ (fun t => ⟨_, _, x t⟩) =
      orientedValue oτ β σ.1 (modelTrace₁ B (j ⟨σ.1.face3.edge2, Or.inr σ.2⟩)
        (j ⟨σ.1.face3.edge0, Or.inl σ.2⟩) (j ⟨σ.1.face2.edge0, Or.inl σ.2⟩)
        (theoryCoupon (γ.2 σ.1))
        (component (x ⟨σ.1.face3, Or.inr (Or.inl σ.2)⟩) ≫
          (midTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face3, σ.2⟩).hom ▷ _)
        ((midTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face2, σ.2⟩).inv ▷ _ ≫
          coordinate (x ⟨σ.1.face2, Or.inr (Or.inl σ.2)⟩))
        ((lowTriangleBundle hG T j hω vertexCurves_eq_true_iff ⟨σ.1.face0, σ.2⟩).inv ▷ _ ≫
          coordinate (x ⟨σ.1.face0, Or.inl σ.2⟩))
        (theoryCouponDual (castIndex (ι := splitIndex T) rfl
          (h.label σ.1.face1 (σ.1.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.1).ne'
            (σ.2.symm.trans_lt (σ.1.2.2.1.trans σ.1.2.2.2.1)).ne').symm rfl rfl (β.2 σ.1)))) := by
  obtain ⟨x₁, hx₁⟩ := exists_completeJunctions_eq hG vertexCurves_eq_true_iff
    (flowLabels G v T ω j) (fun t => ⟨β.1 t.1, γ.1 t.1, x t⟩) (t := σ.1.face1)
    (not_or.2 ⟨(σ.1.2.1.trans_eq σ.2).ne, not_or.2 ⟨(σ.2.symm.trans_lt σ.1.2.2.1).ne',
      (σ.2.symm.trans_lt (σ.1.2.2.1.trans σ.1.2.2.2.1)).ne'⟩⟩)
    (h.label σ.1.face1 (σ.1.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.1).ne'
      (σ.2.symm.trans_lt (σ.1.2.2.1.trans σ.1.2.2.2.1)).ne')
  exact tetEntry_secondPlace B hG hω vertexCurves_eq_true_iff γ β h σ.1 σ.2 _ _ x₁ _ _
    (completeJunctions_of_hasVertex hG _ _ _ _ ⟨σ.1.face3, Or.inr (Or.inl σ.2)⟩) hx₁
    (completeJunctions_of_hasVertex hG _ _ _ _ ⟨σ.1.face2, Or.inr (Or.inl σ.2)⟩)
    (completeJunctions_of_hasVertex hG _ _ _ _ ⟨σ.1.face0, Or.inl σ.2⟩)

end

end LatticeConjectures
