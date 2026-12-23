import Canon.Lemmas.LatticeConjectures.CraneYetter.CornerExchange

/-!
# Vertices with a corner between the legs

At the vertices of a lift of the second or third vertex of a tetrahedron the selected curves show
one point in each sheet of the root, two points below on one or both legs and one point on the
corner between the legs. The open vertices of these four shapes are the vertices of the local
model, up to the fold of the corner point and, where the corner turns towards the second leg, the
twist of its strand.

## Main definitions

* `LatticeConjectures.Modular.sheetsBundle`: the root of these shapes as a product of two points.

## Main results

* `LatticeConjectures.Modular.wordFamily_cornerFirst`,
  `LatticeConjectures.Modular.wordFamily_cornerSecond`,
  `LatticeConjectures.Modular.wordFamily_arcSecond`,
  `LatticeConjectures.Modular.wordFamily_arcFirst`.
-/

open CategoryTheory MonoidalCategory FusionTheory LatticeConjectures.LocalModel
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

/-- One point in each sheet. -/
def onePerSheet {α : Type*} (r z : α) (top : Bool) : List α :=
  bif top then [z] else [r]

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} {σ τ : α → α}

/-- The bundle of one point in each sheet. -/
noncomputable def sheetsBundle {r z : α} {x y : M × Bool} (hr : pt r = x) (hz : pt z = y) :
    wordBundle T pt (onePerSheet r z) ≅ pointObj T x ⊗ pointObj T y :=
  (ρ_ _ ≪≫ pointEq hr) ⊗ᵢ (ρ_ _ ≪≫ pointEq hz)

/-- The cap of an end straightens its cup on the other side. -/
theorem endCap_cup_zigzag : ∀ p : M × Bool,
    pointObj T (opposite p) ◁ cup p ≫ (α_ _ _ _).inv ≫ endCap T p ▷ pointObj T (opposite p) =
      (ρ_ (pointObj T (opposite p))).hom ≫ (λ_ (pointObj T (opposite p))).inv
  | (s, true) => label_coevaluation_evaluation s
  | (s, false) => by
    have h := congrArg adjointHom (label_evaluation_coevaluation (T := T) s)
    simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
      adjointHom_leftUnitor, adjointHom_rightUnitor_inv,
      show adjointHom (α_ (simpleObj T s) (simpleObj T (T.dual s)) (simpleObj T s)).hom =
        (α_ _ _ _).inv from isUnitaryIso_associator _ _ _,
      Category.assoc] at h
    exact h

/-- A cup and the cap of its second point straighten. -/
theorem cup_adjointHom_zigzag : ∀ (p : M × Bool) (hp : opposite (opposite p) = p),
    (λ_ (pointObj T (opposite (opposite p)))).inv ≫
        cup p ▷ pointObj T (opposite (opposite p)) ⊗≫
          pointObj T p ◁ adjointHom (cup (opposite p)) ≫ (ρ_ _).hom =
      eqToHom (congrArg (pointObj T) hp) := by
  have key : ∀ {A A' : T.Obj} (η : 𝟙_ T.Obj ⟶ A ⊗ A') (ε' : A' ⊗ A ⟶ 𝟙_ T.Obj),
      η ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ ε' = (λ_ A).hom ≫ (ρ_ A).inv →
      (λ_ A).inv ≫ η ▷ A ⊗≫ A ◁ ε' ≫ (ρ_ A).hom = 𝟙 A := fun η ε' h => by
    simp [monoidalComp, reassoc_of% h]
  rintro ⟨s, _ | _⟩ hp
  · exact key _ _ (cup_endCap_zigzag (s, false))
  · have e : adjointHom (cup (T := T) (opposite (s, true))) = endCap T (s, true) :=
      adjointHom_adjointHom _
    rw [e]
    exact key _ _ (cup_endCap_zigzag (s, true))

/-- The strand that turns round the corner into the first leg, seen from above. -/
theorem adjointHom_fuseCornerOne (B : T.Braiding) (P R a b : T.Obj) :
    letI := B.braidedCategory
    adjointHom (fuseCornerOne P R a b) =
      𝟙 _ ⊗≫ P ◁ ((β_ R a).hom ≫ (β_ a R).hom) ▷ b ⊗≫ 𝟙 _ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp [fuseCornerOne, monoidalComp, adjointHom_comp, adjointHom_whiskerLeft,
    adjointHom_whiskerRight, adjointHom_braiding_inv B, adjointHom_associator_hom,
    adjointHom_associator_inv, adjointHom_leftUnitor]

/-- The arc and the strand round the corner, seen from above. -/
theorem adjointHom_fuseCornerCross (B : T.Braiding) (Y Y' R S a b : T.Obj) [ExactPairing Y' Y] :
    letI := B.braidedCategory
    adjointHom (fuseCornerCross (Y := Y) (Y' := Y') R S a b) =
      𝟙 _ ⊗≫ (β_ (R ⊗ a) S).inv ▷ b ⊗≫ ((β_ R a).hom ≫ (β_ a R).hom) ▷ (S ⊗ b) ⊗≫
        adjointHom (ε_ Y' Y) ▷ (R ⊗ a ⊗ S ⊗ b) ⊗≫ Y ◁ (β_ (R ⊗ a) Y').inv ▷ (S ⊗ b) ⊗≫ 𝟙 _ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp [fuseCornerCross, monoidalComp, adjointHom_comp, adjointHom_whiskerLeft,
    adjointHom_whiskerRight, adjointHom_braiding_inv B, adjointHom_braiding_hom B,
    adjointHom_associator_hom, adjointHom_associator_inv, adjointHom_leftUnitor]

variable (hσ : ∀ a, pt (σ a) = opposite (pt a)) (hτ : ∀ a, pt (τ a) = opposite (pt a))
  (B : T.Braiding)

/-- A cup against the fold of a point across it. -/
theorem straightCorner_eq {q : α} {z : α} (ht : pt z = pt (σ (τ q))) (h : pt z = pt q) :
    letI := B.braidedCategory
    (λ_ _).inv ≫ cupAt hτ q ▷ pointObj T (pt z) ⊗≫
      pointObj T (pt q) ◁ (pointObj T (pt (τ q)) ◁ (pointEq ht).hom ≫ foldCap hσ B (τ q)) ≫
        (ρ_ _).hom =
      (bif (pt (τ q)).2 then T.topologicalSpin B (pt q).1 else 1) • (pointEq h).hom := by
  have key : ∀ (p w w' z : M × Bool) (e₁ : opposite p = w) (e₂ : opposite w = w') (ht : z = w')
      (h : z = p),
      (λ_ _).inv ≫ (cup p ≫ pointObj T p ◁ eqToHom (congrArg (pointObj T) e₁)) ▷ pointObj T z ⊗≫
        pointObj T p ◁ (pointObj T w ◁ eqToHom (congrArg (pointObj T) ht) ≫
          adjointHom (cup w ≫ pointObj T w ◁ eqToHom (congrArg (pointObj T) e₂))) ≫
          (ρ_ _).hom = eqToHom (congrArg (pointObj T) h) := by
    rintro p w w' z rfl rfl rfl h
    simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
    exact cup_adjointHom_zigzag p h
  have hcap : (λ_ _).inv ≫ cupAt hτ q ▷ pointObj T (pt z) ⊗≫
      pointObj T (pt q) ◁ (pointObj T (pt (τ q)) ◁ (pointEq ht).hom ≫ capAt hσ (τ q)) ≫
        (ρ_ _).hom = (pointEq (T := T) h).hom := by
    simpa [pointEq, cupAt, capAt] using key (pt q) (pt (τ q)) (pt (σ (τ q))) (pt z) (hτ q).symm
      (hσ (τ q)).symm ht h
  rw [foldCap, show (pt (τ q)).1 = (pt q).1 by rw [hτ], ← hcap]
  simp only [monoidalComp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]

/-- The crossing before the cap is the other cap. -/
theorem braiding_comp_adjointHom_cup (p : M × Bool) :
    letI := B.braidedCategory
    (β_ (pointObj T (opposite p)) (pointObj T p)).hom ≫ adjointHom (cup p) =
      star (T.topologicalSpin B p.1) • endCap T p := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h := congrArg (fun f => (β_ (pointObj T (opposite p)) (pointObj T p)).hom ≫ f)
    (braiding_inv_comp_endCap B p)
  simp only [Iso.hom_inv_id_assoc, Linear.comp_smul] at h
  rw [h, smul_smul, B.star_topologicalSpin_mul, one_smul]

/-- A cup turned round the fold of a point. -/
theorem turnedCorner_eq {c : α} {z : α} (ht : pt z = pt (σ c)) (h : pt z = pt (τ c)) :
    letI := B.braidedCategory
    (pointEq (T := T) ht).hom ≫ (ρ_ _).inv ≫ pointObj T (pt (σ c)) ◁ cupAt hτ c ⊗≫
        ((β_ (pointObj T (pt (σ c))) (pointObj T (pt c))).hom ≫ foldCap hσ B c) ▷ _ ≫ (λ_ _).hom =
      ((bif (pt c).2 then T.topologicalSpin B (pt (τ c)).1 else 1) *
        star (T.topologicalSpin B (pt (τ c)).1)) • (pointEq h).hom := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have key : ∀ (p w w' z : M × Bool) (e₁ : opposite p = w) (e₂ : opposite p = w') (ht : z = w')
      (h : z = w),
      eqToHom (congrArg (pointObj T) ht) ≫ (ρ_ _).inv ≫
          pointObj T w' ◁ (cup p ≫ pointObj T p ◁ eqToHom (congrArg (pointObj T) e₁)) ⊗≫
          ((β_ (pointObj T w') (pointObj T p)).hom ≫
            adjointHom (cup p ≫ pointObj T p ◁ eqToHom (congrArg (pointObj T) e₂))) ▷ _ ≫
            (λ_ _).hom =
        star (T.topologicalSpin B p.1) • eqToHom (congrArg (pointObj T) h) := by
    rintro p w w' z rfl rfl rfl h
    simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp,
      braiding_comp_adjointHom_cup, MonoidalLinear.smul_whiskerRight, monoidalComp,
      Linear.smul_comp, Linear.comp_smul]
    congr 1
    have hz := endCap_cup_zigzag (T := T) p
    simp [reassoc_of% hz]
  have hcap : (pointEq (T := T) ht).hom ≫ (ρ_ _).inv ≫ pointObj T (pt (σ c)) ◁ cupAt hτ c ⊗≫
      ((β_ (pointObj T (pt (σ c))) (pointObj T (pt c))).hom ≫ capAt hσ c) ▷ _ ≫ (λ_ _).hom =
      star (T.topologicalSpin B (pt c).1) • (pointEq h).hom := by
    simpa [pointEq, cupAt, capAt] using key (pt c) (pt (τ c)) (pt (σ c)) (pt z) (hτ c).symm
      (hσ c).symm ht h
  rw [foldCap, show (pt (τ c)).1 = (pt c).1 by rw [hτ], mul_smul, ← hcap]
  simp only [monoidalComp, Linear.comp_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

variable {r z c p q p' q' : α} {x y w : M × Bool} (hr : pt r = x) (hz : pt z = y)

omit hσ hτ in
/-- The root of a vertex with a corner as two points, the scalar of the corner in front. -/
theorem corner_root (s : ℂ) {a b X : T.Obj}
    (F : (pointObj T x ⊗ pointObj T y) ⊗ (a ⊗ b) ⟶ X) :
    ((ρ_ (pointObj T (pt r))).hom ⊗ₘ (ρ_ (pointObj T (pt z))).hom) ▷ (a ⊗ b) ≫
        ((pointEq (T := T) hr).hom ⊗ₘ s • (pointEq (T := T) hz).hom) ▷ (a ⊗ b) ≫ F =
      s • ((sheetsBundle hr hz).hom ▷ (a ⊗ b) ≫ F) := by
  rw [tensorHom_def ((pointEq (T := T) hr).hom), MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    ← tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    ← comp_whiskerRight_assoc, tensorHom_comp_tensorHom]
  rfl

/-- **The strands stay on the first leg, the second turning round the corner**. -/
theorem wordFamily_cornerFirst (hrp : τ (σ r) = p) (hzc : τ (σ z) = σ c) (hqc : τ q = c)
    (hp : pt p = x) (hq : pt q = y)
    (hn : ∀ top, ((VertexWords.mk (onePerSheet r z) (below [p, q]) (below [])
      ![[], [c], []]).word σ top).Nodup) (a b : T.Obj) :
    letI := B.braidedCategory
    (wordFamily hσ hτ B ⟨onePerSheet r z, below [p, q], below [], ![[], [c], []]⟩).app a b ≫
        (((pairBundle hp hq).hom ▷ a) ⊗ₘ ((noneBundle T pt).hom ▷ b)) =
      (bif (pt c).2 then T.topologicalSpin B y.1 else 1) • ((sheetsBundle hr hz).hom ▷ (a ⊗ b) ≫
        adjointHom (fuseCornerOne (pointObj T x) (pointObj T y) a b)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst hrp hqc hp hq
  refine (congrArg (· ≫ _) (wordFamily_corner hσ hτ B r z (τ q) hzc [τ (σ r), q] []
    (archHom τ (cupAt hτ) (σ r) (l₁ := []) (l₂ := [q, τ q]) (𝟙 _)
      (archHom τ (cupAt hτ) q (l₁ := []) (l₂ := []) (𝟙 _) (𝟙 _))) (hn false) (hn true)
    (.arch _ .nil (.arch _ .nil .nil)) a b)).trans ?_
  refine (congrArg (fun u => (((u ≫ _) ⊗ₘ _) ▷ _ ≫ _) ≫ _) (capBend_arch_one hσ hτ r
    (l₁ := []) (l₂ := [q, τ q]) _ _)).trans ?_
  have hj : (noneBundle T pt).hom = (ρ_ (𝟙_ T.Obj)).hom ≫ 𝟙 _ :=
    (unitors_equal (C := T.Obj)).trans (Category.comp_id _).symm
  rw [hj]
  refine (corner_transfer (foldCap hσ B (τ q)) (ρ_ (pointObj T (pt r))).hom
    (ρ_ (pointObj T (pt z))).hom _ _ (pointEq rfl ⊗ᵢ (ρ_ _ ≪≫ pointEq rfl)).hom (𝟙 (𝟙_ T.Obj))
    ((pointEq (T := T) hr).hom ⊗≫ pointObj T (pt (τ (σ r))) ◁ cupAt hτ q ⊗≫
      𝟙 ((pointObj T (pt (τ (σ r))) ⊗ pointObj T (pt q)) ⊗
        (pointObj T (pt (τ q)) ⊗ 𝟙_ T.Obj)))
    (pointEq (T := T) ((pt_partner hσ hτ z).trans (congrArg pt hzc))).hom ?_ ?_ a b).trans ?_
  · simp only [archHom, prefixWith, appendIso_nil_hom, appendIso_nil_inv, appendIso_cons_hom,
      List.nil_append, List.cons_append, partnerIso, wordObj,
      pointEq, eqToIso.hom, eqToIso_refl, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
    monoidal
  · simp only [partnerIso, pointEq, eqToIso.hom, eqToHom_trans]
  rw [corner_shapeFirst _ _ _ _ _ (straightCorner_eq hσ hτ B
    ((pt_partner hσ hτ z).trans (congrArg pt hzc)) hz), adjointHom_fuseCornerOne]
  exact corner_root hr hz _ _

/-- **Both strands go to the second leg round the corner**. -/
theorem wordFamily_cornerSecond (hrq : τ (σ r) = q') (hzc : τ (σ z) = σ c) (hcp : τ c = p')
    (hp : pt p' = y) (hq : pt q' = x)
    (hn : ∀ top, ((VertexWords.mk (onePerSheet r z) (below []) (below [p', q'])
      ![[], [c], []]).word σ top).Nodup) (a b : T.Obj) :
    letI := B.braidedCategory
    (wordFamily hσ hτ B ⟨onePerSheet r z, below [], below [p', q'], ![[], [c], []]⟩).app a b ≫
        (((noneBundle T pt).hom ▷ a) ⊗ₘ ((pairBundle hp hq).hom ▷ b)) =
      ((bif (pt c).2 then T.topologicalSpin B y.1 else 1) * star (T.topologicalSpin B y.1)) •
        ((sheetsBundle hr hz).hom ▷ (a ⊗ b) ≫
          cornerTwo (pointObj T y) (pointObj T x) a b) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst hrq hcp hp hq
  refine (congrArg (· ≫ _) (wordFamily_corner hσ hτ B r z c hzc [] [τ c, τ (σ r)]
    (archHom τ (cupAt hτ) (σ r) (l₁ := [c, τ c]) (l₂ := [])
      (archHom τ (cupAt hτ) c (l₁ := []) (l₂ := []) (𝟙 _) (𝟙 _)) (𝟙 _)) (hn false) (hn true)
    (.arch _ (.arch _ .nil .nil) .nil) a b)).trans ?_
  refine (congrArg (fun u => (((u ≫ _) ⊗ₘ _) ▷ _ ≫ _) ≫ _) (capBend_arch_one hσ hτ r
    (l₁ := [c, τ c]) (l₂ := []) _ _)).trans ?_
  have hi : (noneBundle T pt).hom = (ρ_ (𝟙_ T.Obj)).hom ≫ 𝟙 _ :=
    (unitors_equal (C := T.Obj)).trans (Category.comp_id _).symm
  rw [hi]
  refine (corner_transfer (foldCap hσ B c) (ρ_ (pointObj T (pt r))).hom
    (ρ_ (pointObj T (pt z))).hom _ _ (𝟙 (𝟙_ T.Obj)) (pointEq rfl ⊗ᵢ (ρ_ _ ≪≫ pointEq rfl)).hom
    ((pointEq (T := T) hr).hom ⊗≫ cupAt hτ c ▷ pointObj T (pt (τ (σ r))) ⊗≫
      𝟙 (𝟙_ T.Obj ⊗ (pointObj T (pt c) ⊗ pointObj T (pt (τ c)) ⊗ pointObj T (pt (τ (σ r))))))
    (pointEq (T := T) ((pt_partner hσ hτ z).trans (congrArg pt hzc))).hom ?_ ?_ a b).trans ?_
  · simp only [archHom, prefixWith, appendIso_nil_hom, appendIso_nil_inv, appendIso_cons_hom,
      appendIso_cons_inv, List.nil_append, List.cons_append, partnerIso, wordObj,
      pointEq, eqToIso.hom, eqToIso_refl, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
    monoidal
  · simp only [partnerIso, pointEq, eqToIso.hom, eqToHom_trans]
  rw [corner_shapeSecond _ _ _ _ _ (turnedCorner_eq hσ hτ B
    ((pt_partner hσ hτ z).trans (congrArg pt hzc)) hz)]
  exact corner_root hr hz _ _

/-- **A strand to each leg and an arc round the corner, the root strand below on the first
leg**. -/
theorem wordFamily_arcSecond (hrp : τ (σ r) = p) (hzc : τ (σ z) = σ c) (hcp : τ c = p')
    (hqq : τ q = q') (hp : pt p = x) (hq : pt q = w) (hp' : pt p' = y)
    (hq' : pt q' = opposite w)
    (hn : ∀ top, ((VertexWords.mk (onePerSheet r z) (below [p, q]) (below [p', q'])
      ![[], [c], []]).word σ top).Nodup)
    [ExactPairing (pointObj T w) (pointObj T (opposite w))]
    (hη : η_ (pointObj T w) (pointObj T (opposite w)) = cup w) (a b : T.Obj) :
    letI := B.braidedCategory
    (wordFamily hσ hτ B ⟨onePerSheet r z, below [p, q], below [p', q'], ![[], [c], []]⟩).app a b ≫
        (((pairBundle hp hq).hom ▷ a) ⊗ₘ ((pairBundle hp' hq').hom ▷ b)) =
      ((bif (pt c).2 then T.topologicalSpin B y.1 else 1) * star (T.topologicalSpin B y.1)) •
        ((sheetsBundle hr hz).hom ▷ (a ⊗ b) ≫
          cornerPair (Y := pointObj T w) (Y' := pointObj T (opposite w)) (pointObj T x)
            (pointObj T y) a b) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst hrp hcp hqq hp hq hp'
  refine (congrArg (· ≫ _) (wordFamily_corner hσ hτ B r z c hzc [τ (σ r), q] [τ c, τ q]
    (archHom τ (cupAt hτ) (σ r) (l₁ := []) (l₂ := [q, c, τ c, τ q]) (𝟙 _)
      (archHom τ (cupAt hτ) q (l₁ := [c, τ c]) (l₂ := [])
        (archHom τ (cupAt hτ) c (l₁ := []) (l₂ := []) (𝟙 _) (𝟙 _)) (𝟙 _))) (hn false) (hn true)
    (.arch _ .nil (.arch _ (.arch _ .nil .nil) .nil)) a b)).trans ?_
  refine (congrArg (fun u => (((u ≫ _) ⊗ₘ _) ▷ _ ≫ _) ≫ _) (capBend_arch_one hσ hτ r
    (l₁ := []) (l₂ := [q, c, τ c, τ q]) _ _)).trans ?_
  refine (corner_transfer (foldCap hσ B c) (ρ_ (pointObj T (pt r))).hom
    (ρ_ (pointObj T (pt z))).hom _ _ (pointEq rfl ⊗ᵢ (ρ_ _ ≪≫ pointEq rfl)).hom
    (pointEq rfl ⊗ᵢ (ρ_ _ ≪≫ pointEq hq')).hom
    ((pointEq (T := T) hr).hom ⊗≫ pointObj T (pt (τ (σ r))) ◁
        η_ (pointObj T (pt q)) (pointObj T (opposite (pt q))) ⊗≫
      (pointObj T (pt (τ (σ r))) ⊗ pointObj T (pt q)) ◁
        ((λ_ _).inv ≫ cupAt hτ c ▷ pointObj T (opposite (pt q))) ⊗≫
      𝟙 ((pointObj T (pt (τ (σ r))) ⊗ pointObj T (pt q)) ⊗
        (pointObj T (pt c) ⊗ (pointObj T (pt (τ c)) ⊗ pointObj T (opposite (pt q))))))
    (pointEq (T := T) ((pt_partner hσ hτ z).trans (congrArg pt hzc))).hom ?_ ?_ a b).trans ?_
  · simp only [archHom, prefixWith, appendIso_nil_hom, appendIso_nil_inv, appendIso_cons_hom,
      appendIso_cons_inv, List.nil_append, List.cons_append, cupAt, partnerIso, wordObj, hη,
      pointEq, eqToIso.hom, eqToIso_refl, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
    generalize_proofs
    generalize pt (τ q) = q₁ at *
    subst_vars
    simp only [eqToHom_refl, Category.comp_id]
    monoidal
  · simp only [partnerIso, pointEq, eqToIso.hom, eqToHom_trans]
  rw [corner_shapeArcSecond _ _ _ _ _ (turnedCorner_eq hσ hτ B
    ((pt_partner hσ hτ z).trans (congrArg pt hzc)) hz)]
  exact corner_root hr hz _ _

/-- **A strand to each leg and an arc round the corner, the root strand below on the second
leg**. -/
theorem wordFamily_arcFirst (hrq : τ (σ r) = q') (hzc : τ (σ z) = σ c) (hqc : τ q = c)
    (hpp : τ p = p') (hp : pt p = w) (hq : pt q = y) (hp' : pt p' = opposite w)
    (hq' : pt q' = x)
    (hn : ∀ top, ((VertexWords.mk (onePerSheet r z) (below [p, q]) (below [p', q'])
      ![[], [c], []]).word σ top).Nodup)
    [ExactPairing (pointObj T (opposite w)) (pointObj T w)]
    (hε : ε_ (pointObj T (opposite w)) (pointObj T w) = adjointHom (cup w)) (a b : T.Obj) :
    letI := B.braidedCategory
    (wordFamily hσ hτ B ⟨onePerSheet r z, below [p, q], below [p', q'], ![[], [c], []]⟩).app a b ≫
        (((pairBundle hp hq).hom ▷ a) ⊗ₘ ((pairBundle hp' hq').hom ▷ b)) =
      (bif (pt c).2 then T.topologicalSpin B y.1 else 1) • ((sheetsBundle hr hz).hom ▷ (a ⊗ b) ≫
        adjointHom (fuseCornerCross (Y := pointObj T w) (Y' := pointObj T (opposite w))
          (pointObj T y) (pointObj T x) a b)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst hrq hqc hpp hp hq hq'
  refine (congrArg (· ≫ _) (wordFamily_corner hσ hτ B r z (τ q) hzc [p, q] [τ p, τ (σ r)]
    (archHom τ (cupAt hτ) (σ r) (l₁ := [p, q, τ q, τ p]) (l₂ := [])
      (archHom τ (cupAt hτ) p (l₁ := [q, τ q]) (l₂ := [])
        (archHom τ (cupAt hτ) q (l₁ := []) (l₂ := []) (𝟙 _) (𝟙 _)) (𝟙 _)) (𝟙 _))
    (hn false) (hn true) (.arch _ (.arch _ (.arch _ .nil .nil) .nil) .nil) a b)).trans ?_
  refine (congrArg (fun u => (((u ≫ _) ⊗ₘ _) ▷ _ ≫ _) ≫ _) (capBend_arch_one hσ hτ r
    (l₁ := [p, q, τ q, τ p]) (l₂ := []) _ _)).trans ?_
  refine (corner_transfer (foldCap hσ B (τ q)) (ρ_ (pointObj T (pt r))).hom
    (ρ_ (pointObj T (pt z))).hom _ _ (pointEq rfl ⊗ᵢ (ρ_ _ ≪≫ pointEq rfl)).hom
    (pointEq hp' ⊗ᵢ (ρ_ _ ≪≫ pointEq rfl)).hom
    ((pointEq (T := T) hr).hom ⊗≫ cup (pt p) ▷ pointObj T (pt (τ (σ r))) ⊗≫
      pointObj T (pt p) ◁ cupAt hτ q ▷
        (pointObj T (opposite (pt p)) ⊗ pointObj T (pt (τ (σ r)))) ⊗≫
      𝟙 ((pointObj T (pt p) ⊗ pointObj T (pt q)) ⊗
        (pointObj T (pt (τ q)) ⊗ (pointObj T (opposite (pt p)) ⊗ pointObj T (pt (τ (σ r)))))))
    (pointEq (T := T) ((pt_partner hσ hτ z).trans (congrArg pt hzc))).hom ?_ ?_ a b).trans ?_
  · simp only [archHom, prefixWith, appendIso_nil_hom, appendIso_nil_inv, appendIso_cons_hom,
      appendIso_cons_inv, List.nil_append, List.cons_append, cupAt, partnerIso, wordObj,
      pointEq, eqToIso.hom, eqToIso_refl, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
    generalize_proofs
    generalize pt (τ p) = p₁ at *
    subst_vars
    simp only [eqToHom_refl, Category.comp_id]
    monoidal
  · simp only [partnerIso, pointEq, eqToIso.hom, eqToHom_trans]
  rw [corner_shapeArcFirst _ _ _ _ _ _ (straightCorner_eq hσ hτ B
    ((pt_partner hσ hτ z).trans (congrArg pt hzc)) hz), adjointHom_fuseCornerCross, hε,
    adjointHom_adjointHom]
  exact corner_root hr hz _ _

end LatticeConjectures.Modular
