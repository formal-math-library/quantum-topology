import Canon.Lemmas.LatticeConjectures.Modular.NestedCap
import Canon.Lemmas.LatticeConjectures.Modular.PlanarCoupon
import Canon.Lemmas.LatticeConjectures.Modular.RingPlanar

/-!
# The value of one sheet of a vertex with rings

The planar word of a vertex with rings on its three edges, paired with chains on its three
corners, is zero unless the mirrored chain of the root and the chains round the vertex are
matched by the chords, and then the product of the chord weights times `√(d_h / d_g) d_g`, `g`
and `h` the gaps at the two ends of the root.

## Main definitions and results

* `LatticeConjectures.Modular.firstBlock`, `LatticeConjectures.Modular.middleBlock`: chains out
  of the unit into the bundles of the corners.
* `LatticeConjectures.Modular.sheet_value`: the value.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u v w

namespace LatticeConjectures.Modular

section Monoidal

variable {C : Type w} [Category.{v} C] [MonoidalCategory C]

/-- A creation straightens with its annihilation round a change. -/
theorem bend_slide {A E Q Y : C} (η : 𝟙_ C ⟶ E ⊗ Q) (ε : Q ⊗ E ⟶ 𝟙_ C)
    (h : η ▷ E ≫ (α_ E Q E).hom ≫ E ◁ ε = (λ_ E).hom ≫ (ρ_ E).inv) (G : Y ⟶ E) :
    ((ρ_ A).inv ≫ A ◁ η ≫ (α_ A E Q).inv) ▷ Y ≫ (α_ (A ⊗ E) Q Y).hom ≫
        (A ⊗ E) ◁ (Q ◁ G ≫ ε) ≫ (ρ_ (A ⊗ E)).hom = A ◁ G := by
  calc _ = A ◁ (((λ_ Y).inv ≫ η ▷ Y ≫ (α_ E Q Y).hom ≫ E ◁ (Q ◁ G)) ≫ E ◁ ε ≫
        (ρ_ E).hom) := by monoidal
    _ = A ◁ (G ≫ (λ_ E).inv ≫ (η ▷ E ≫ (α_ E Q E).hom ≫ E ◁ ε) ≫ (ρ_ E).hom) := by
        rw [insert_naturality]
        simp only [Category.assoc]
    _ = _ := by rw [h]; simp

/-- The bent legs against three blocks: the blocks follow one another. -/
theorem legsBend_comp {L K₀ A K₁ B K₂ E EA qA EB qB G : C} (ηA : 𝟙_ C ⟶ EA ⊗ qA)
    (εA : qA ⊗ EA ⟶ 𝟙_ C)
    (hA : ηA ▷ EA ≫ (α_ EA qA EA).hom ≫ EA ◁ εA = (λ_ EA).hom ≫ (ρ_ EA).inv)
    (ηB : 𝟙_ C ⟶ EB ⊗ qB) (εB : qB ⊗ EB ⟶ 𝟙_ C)
    (hB : ηB ▷ EB ≫ (α_ EB qB EB).hom ≫ EB ◁ εB = (λ_ EB).hom ≫ (ρ_ EB).inv)
    (F₀ : K₀ ⊗ (A ⊗ EA) ⟶ G) (εL : L ⊗ G ⟶ 𝟙_ C) (F₁ : K₁ ⊗ (B ⊗ EB) ⟶ EA)
    (F₂ : K₂ ⊗ E ⟶ EB) :
    legsBend ηA ηB ≫ (((α_ L K₀ (A ⊗ EA)).hom ≫ L ◁ F₀ ≫ εL) ⊗ₘ
        (((qA ◁ F₁ ≫ εA) ⊗ₘ (qB ◁ F₂ ≫ εB)) ≫ (λ_ _).hom)) ≫ (λ_ _).hom =
      L ◁ ((α_ K₀ _ E).hom ≫ K₀ ◁ ((α_ A _ E).hom ≫ A ◁ ((α_ K₁ _ E).hom ≫
        K₁ ◁ (α_ B K₂ E).hom ≫ K₁ ◁ (B ◁ F₂) ≫ F₁)) ≫ F₀) ≫ εL := by
  calc _ = L ◁ ((α_ K₀ _ E).hom ≫ K₀ ◁ ((α_ A _ E).hom ≫
        A ◁ ((α_ K₁ _ E).hom ≫ K₁ ◁ (α_ B K₂ E).hom))) ≫ (α_ L K₀ _).inv ≫
      (L ⊗ K₀) ◁ (((ρ_ A).inv ≫ A ◁ ηA ≫ (α_ A EA qA).inv) ▷ _ ≫ (α_ (A ⊗ EA) qA _).hom ≫
        (A ⊗ EA) ◁ (qA ◁ (K₁ ◁ (((ρ_ B).inv ≫ B ◁ ηB ≫ (α_ B EB qB).inv) ▷ _ ≫
          (α_ (B ⊗ EB) qB _).hom ≫ (B ⊗ EB) ◁ (qB ◁ F₂ ≫ εB) ≫ (ρ_ _).hom) ≫ F₁) ≫ εA) ≫
            (ρ_ _).hom) ≫ (α_ L K₀ _).hom ≫ L ◁ F₀ ≫ εL := by
        simp only [legsBend, tensorHom_def']
        monoidal
    _ = _ := by
        rw [bend_slide ηB εB hB, bend_slide ηA εA hA]
        monoidal

/-- The word inside the root ring, followed by a morphism of what it leaves. -/
theorem rootInsert_comp {L S E R X G J : C} (η : 𝟙_ C ⟶ L ⊗ G) (c : G ⟶ S ⊗ E)
    (n : 𝟙_ C ⟶ R ⊗ X) (ev : S ⊗ R ⟶ 𝟙_ C) (F : X ⊗ E ⟶ J) (ε : L ⊗ J ⟶ 𝟙_ C) :
    rootInsert (η ≫ L ◁ c) n ev ≫ L ◁ F ≫ ε =
      η ≫ L ◁ (c ≫ S ◁ ((λ_ E).inv ≫ n ▷ E ≫ (α_ R X E).hom ≫ R ◁ F) ≫ (α_ S R J).inv ≫
        ev ▷ J ≫ (λ_ J).hom) ≫ ε := by
  calc _ = η ≫ L ◁ (c ≫ S ◁ ((λ_ E).inv ≫ n ▷ E ≫ (α_ R X E).hom) ≫ (α_ S R (X ⊗ E)).inv ≫
        ev ▷ (X ⊗ E) ≫ (λ_ (X ⊗ E)).hom ≫ F) ≫ ε := by
        unfold rootInsert
        monoidal
    _ = _ := by
        rw [← leftUnitor_naturality, ← whisker_exchange_assoc,
          ← associator_inv_naturality_right_assoc]
        simp only [whiskerLeft_comp, Category.assoc]

end Monoidal

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool}

/-- A ring scaled at its chain scales the word inside it. -/
theorem rootInsert_smul {L S E R X : T.Obj} (k : ℂ) (eR : 𝟙_ T.Obj ⟶ L ⊗ (S ⊗ E))
    (n : 𝟙_ T.Obj ⟶ R ⊗ X) (ev : S ⊗ R ⟶ 𝟙_ T.Obj) :
    rootInsert (k • eR) n ev = k • rootInsert eR n ev :=
  Linear.smul_comp ..

/-- The block of a corner with the leg behind it, out of the unit. -/
noncomputable def firstBlock {w₀ wA : List α} {g k h : M} (t : Chain T pt w₀ g k)
    (a : Chain T pt wA k h) :
    𝟙_ T.Obj ⟶ (simpleObj T (T.dual g) ⊗ pointsObj T pt w₀) ⊗
      (pointsObj T pt wA ⊗ simpleObj T h) :=
  adjointHom (labelEvaluation g) ≫
    simpleObj T (T.dual g) ◁ (chainVec t ≫ pointsObj T pt w₀ ◁ chainVec a) ≫ (α_ _ _ _).inv

/-- The block of the corner between the legs with the second leg, out of the unit. -/
noncomputable def middleBlock {w₁ wB : List α} {g k h : M} (t : Chain T pt w₁ g k)
    (b : Chain T pt wB k h) :
    𝟙_ T.Obj ⟶ simpleObj T (T.dual g) ⊗
      (pointsObj T pt w₁ ⊗ (pointsObj T pt wB ⊗ simpleObj T h)) :=
  adjointHom (labelEvaluation g) ≫
    simpleObj T (T.dual g) ◁ (chainVec t ≫ pointsObj T pt w₁ ◁ chainVec b)

/-- The adjoint of a first block. -/
theorem adjointHom_firstBlock {w₀ wA : List α} {g k h : M} (t : Chain T pt w₀ g k)
    (a : Chain T pt wA k h) :
    adjointHom (firstBlock t a) = (α_ _ _ _).hom ≫ simpleObj T (T.dual g) ◁
      (pointsObj T pt w₀ ◁ adjointHom (chainVec a) ≫ adjointHom (chainVec t)) ≫
        labelEvaluation g := by
  simp only [firstBlock, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_adjointHom,
    adjointHom_associator_inv, Category.assoc]

/-- The adjoint of a middle block. -/
theorem adjointHom_middleBlock {w₁ wB : List α} {g k h : M} (t : Chain T pt w₁ g k)
    (b : Chain T pt wB k h) :
    adjointHom (middleBlock t b) = simpleObj T (T.dual g) ◁
      (pointsObj T pt w₁ ◁ adjointHom (chainVec b) ≫ adjointHom (chainVec t)) ≫
        labelEvaluation g := by
  simp only [middleBlock, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_adjointHom]

/-- The adjoint of the coupon of a chain. -/
theorem adjointHom_coupon {l : List α} {g h : M} (c : Chain T pt l g h) :
    adjointHom (coupon c) =
      simpleObj T (T.dual g) ◁ adjointHom (chainVec c) ≫ labelEvaluation g := by
  rw [coupon, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_adjointHom]

/-- The adjoint of a concatenated chain is the adjoints of its parts, the last first. -/
theorem adjointHom_chainVec_chainAppend {l₁ l₂ : List α} {g k h : M} (c : Chain T pt l₁ g k)
    (d : Chain T pt l₂ k h) :
    adjointHom (chainVec (chainAppend T pt l₁ l₂ g h ⟨k, c, d⟩)) =
      (appendIso (fun a => pointObj T (pt a)) l₁ l₂).hom ▷ simpleObj T h ≫ (α_ _ _ _).hom ≫
        pointsObj T pt l₁ ◁ adjointHom (chainVec d) ≫ adjointHom (chainVec c) := by
  rw [chainVec_chainAppend]
  simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
    adjointHom_associator_inv, adjointHom_appendIso_inv, Category.assoc]

/-- Five chains round a vertex, one after another. -/
noncomputable def cornerChain {w₀ wA w₁ wB w₂ : List α} {gu k₀ h₁ k₁ h₂ hu : M}
    (t₀ : Chain T pt w₀ gu k₀) (a : Chain T pt wA k₀ h₁) (t₁ : Chain T pt w₁ h₁ k₁)
    (b : Chain T pt wB k₁ h₂) (t₂ : Chain T pt w₂ h₂ hu) :
    Chain T pt (w₀ ++ (wA ++ (w₁ ++ (wB ++ w₂)))) gu hu :=
  chainAppend T pt w₀ (wA ++ (w₁ ++ (wB ++ w₂))) gu hu ⟨k₀, t₀,
    chainAppend T pt wA (w₁ ++ (wB ++ w₂)) k₀ hu ⟨h₁, a,
      chainAppend T pt w₁ (wB ++ w₂) h₁ hu ⟨k₁, t₁,
        chainAppend T pt wB w₂ k₁ hu ⟨h₂, b, t₂⟩⟩⟩⟩

variable [DecidableEq α] {σ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a))

open scoped Classical in
/-- The cups of a matched word against a chain on the second part of the word: the matched chains
on the first part. -/
theorem IsCups.comp_adjointHom_chainVec_right (hinv : Function.Involutive σ)
    {l₁ l₂ : List α} (hl : (l₁ ++ l₂).Nodup) {f : 𝟙_ T.Obj ⟶ pointsObj T pt (l₁ ++ l₂)}
    (hf : IsCups (obj := fun a => pointObj T (pt a)) σ (cupAt hσ) (l₁ ++ l₂) f) {k h : M}
    (x : Chain T pt l₂ k h) :
    (λ_ (simpleObj T h)).inv ≫ f ▷ simpleObj T h ≫
        (appendIso (fun a => pointObj T (pt a)) l₁ l₂).hom ▷ simpleObj T h ≫ (α_ _ _ _).hom ≫
          pointsObj T pt l₁ ◁ adjointHom (chainVec x) =
      ∑ e : Chain T pt l₁ h k,
        (if Matched σ (chainAppend T pt l₁ l₂ h h ⟨k, e, x⟩) then
          (chordWeight σ (chainAppend T pt l₁ l₂ h h ⟨k, e, x⟩) : ℂ) else 0) • chainVec e := by
  set F := (λ_ (simpleObj T h)).inv ≫ f ▷ simpleObj T h ≫
    (appendIso (fun a => pointObj T (pt a)) l₁ l₂).hom ▷ simpleObj T h ≫ (α_ _ _ _).hom ≫
      pointsObj T pt l₁ ◁ adjointHom (chainVec x) with hF
  calc F = F ≫ ∑ g, ∑ e : Chain T pt l₁ g k, adjointHom (chainVec e) ≫ chainVec e := by
        rw [sum_adjointHom_chainVec_comp, Category.comp_id]
    _ = ∑ e : Chain T pt l₁ h k, (F ≫ adjointHom (chainVec e)) ≫ chainVec e := by
        rw [Preadditive.comp_sum, Finset.sum_eq_single h]
        · simp only [Preadditive.comp_sum, Category.assoc]
        · intro g _ hg
          rw [Preadditive.comp_sum]
          refine Finset.sum_eq_zero fun e _ => ?_
          rw [← Category.assoc, hom_simpleObj_eq_zero (Ne.symm hg) (F ≫ adjointHom (chainVec e)),
            Limits.zero_comp]
        · simp
    _ = _ := Finset.sum_congr rfl fun e _ => by
        have key : F ≫ adjointHom (chainVec e) = (λ_ (simpleObj T h)).inv ≫ f ▷ simpleObj T h ≫
            adjointHom (chainVec (chainAppend T pt l₁ l₂ h h ⟨k, e, x⟩)) := by
          rw [adjointHom_chainVec_chainAppend, hF]
          simp only [Category.assoc]
        rw [key, IsCups.comp_adjointHom_chainVec hσ hinv hl hf, Linear.smul_comp,
          Category.id_comp]

variable {ρ : α → α} (hρ : ∀ a, pt (ρ a) = opposite (pt a))

/-- The chain round a sheet: the root mirrored, then the five chains round the vertex. -/
noncomputable def sheetChain {wS w₀ wA w₁ wB w₂ : List α} {gu hu k₀ h₁ k₁ h₂ : M}
    (cu : Chain T pt wS gu hu) (t₀ : Chain T pt w₀ gu k₀) (a : Chain T pt wA k₀ h₁)
    (t₁ : Chain T pt w₁ h₁ k₁) (b : Chain T pt wB k₁ h₂) (t₂ : Chain T pt w₂ h₂ hu) :
    Chain T pt ((wS.map ρ).reverse ++ (w₀ ++ (wA ++ (w₁ ++ (wB ++ w₂))))) hu hu :=
  chainAppend T pt ((wS.map ρ).reverse) (w₀ ++ (wA ++ (w₁ ++ (wB ++ w₂)))) hu hu
    ⟨gu, chainMirrorOnto hρ cu (acc := []) (⟨⟨⟩, rfl⟩ : Chain T pt [] gu gu),
      cornerChain t₀ a t₁ b t₂⟩

open scoped Classical in
/-- **The value of a sheet.** The word of a vertex inside the ring of its root, the legs bent,
against the blocks of its three corners. -/
theorem sheet_value (hinv : Function.Involutive σ) {wS w₀ wA w₁ wB w₂ : List α}
    (hl : ((wS.map ρ).reverse ++ (w₀ ++ (wA ++ (w₁ ++ (wB ++ w₂))))).Nodup)
    {f : 𝟙_ T.Obj ⟶ pointsObj T pt ((wS.map ρ).reverse ++ (w₀ ++ (wA ++ (w₁ ++ (wB ++ w₂)))))}
    (hf : IsCups (obj := fun a => pointObj T (pt a)) σ (cupAt hσ) _ f)
    {gu hu k₀ k₁ h₁ h₂ : M} (cu : Chain T pt wS gu hu) (t₀ : Chain T pt w₀ gu k₀)
    (a : Chain T pt wA k₀ h₁) (t₁ : Chain T pt w₁ h₁ k₁) (b : Chain T pt wB k₁ h₂)
    (t₂ : Chain T pt w₂ h₂ hu) :
    rootInsert (coupon cu) (f ≫ sixSplit (fun x => pointObj T (pt x)) _ w₀ wA w₁ wB w₂)
        (nestedCap hρ wS []) ≫
      legsBend (labelCoevaluation h₁) (labelCoevaluation h₂) ≫
        (adjointHom (firstBlock t₀ a) ⊗ₘ
          ((adjointHom (middleBlock t₁ b) ⊗ₘ adjointHom (coupon t₂)) ≫ (λ_ _).hom)) ≫
            (λ_ _).hom =
      ((if Matched σ (sheetChain hρ cu t₀ a t₁ b t₂) then
          (chordWeight σ (sheetChain hρ cu t₀ a t₁ b t₂) : ℂ) else 0) *
        (√(T.qdim hu / T.qdim gu) : ℂ) * (T.qdim gu : ℂ)) • 𝟙 (𝟙_ T.Obj) := by
  unfold sheetChain
  set x := cornerChain t₀ a t₁ b t₂ with hx
  rw [adjointHom_firstBlock, adjointHom_middleBlock, adjointHom_coupon,
    legsBend_comp (labelCoevaluation h₁) (labelEvaluation h₁) (label_evaluation_coevaluation h₁)
      (labelCoevaluation h₂) (labelEvaluation h₂) (label_evaluation_coevaluation h₂)]
  unfold coupon
  refine (rootInsert_comp _ _ _ _ _ _).trans ?_
  have hn' : (λ_ (simpleObj T hu)).inv ≫
        (f ≫ sixSplit (fun x => pointObj T (pt x)) (wS.map ρ).reverse w₀ wA w₁ wB w₂) ▷
            simpleObj T hu ≫
          (α_ _ _ _).hom ≫ pointsObj T pt (wS.map ρ).reverse ◁ ((α_ _ _ _).hom ≫
            pointsObj T pt w₀ ◁
            ((α_ _ _ _).hom ≫ pointsObj T pt wA ◁ ((α_ _ _ _).hom ≫
              pointsObj T pt w₁ ◁ (α_ _ _ _).hom ≫
              pointsObj T pt w₁ ◁ (pointsObj T pt wB ◁ adjointHom (chainVec t₂)) ≫
              pointsObj T pt w₁ ◁ adjointHom (chainVec b) ≫ adjointHom (chainVec t₁))) ≫
            pointsObj T pt w₀ ◁ adjointHom (chainVec a) ≫ adjointHom (chainVec t₀)) =
        (λ_ (simpleObj T hu)).inv ≫ f ▷ simpleObj T hu ≫
          (appendIso (fun x => pointObj T (pt x)) (wS.map ρ).reverse _).hom ▷ simpleObj T hu ≫
            (α_ _ _ _).hom ≫
            pointsObj T pt (wS.map ρ).reverse ◁ adjointHom (chainVec x) := by
    rw [hx]
    simp only [cornerChain, adjointHom_chainVec_chainAppend, sixSplit]
    monoidal
  erw [hn', IsCups.comp_adjointHom_chainVec_right hσ hinv hl hf]
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  have hev : ∀ e : Chain T pt (wS.map ρ).reverse hu gu,
      chainVec cu ≫ pointsObj T pt wS ◁ chainVec e ≫ (α_ _ _ _).inv ≫
        nestedCap hρ wS [] ▷ simpleObj T gu ≫ (λ_ (simpleObj T gu)).hom =
      (if e = chainMirrorOnto hρ cu (acc := []) (⟨⟨⟩, rfl⟩ : Chain T pt [] gu gu)
        then (√(T.qdim hu / T.qdim gu) : ℂ) else 0) • 𝟙 (simpleObj T gu) := by
    intro e
    have h := chainVec_comp_nestedCap hρ wS cu [] (k := gu) e
    have : Subsingleton (Chain T pt [] gu gu) := ⟨fun _ _ => Subtype.ext rfl⟩
    rw [Fintype.sum_subsingleton _ (⟨⟨⟩, rfl⟩ : Chain T pt [] gu gu)] at h
    calc _ = (chainVec cu ≫ pointsObj T pt wS ◁ chainVec e ≫ (α_ _ _ _).inv ≫
          nestedCap hρ wS [] ▷ simpleObj T gu) ≫ (λ_ (simpleObj T gu)).hom := by
          erw [Category.assoc, Category.assoc, Category.assoc]
      _ = _ := by
          erw [h]
          rw [Linear.smul_comp, chainVec, eqToHom_refl, Category.id_comp]
          erw [Iso.inv_hom_id]
          congr 2
  refine (Finset.sum_eq_single (chainMirrorOnto hρ cu (acc := [])
    (⟨⟨⟩, rfl⟩ : Chain T pt [] gu gu)) (fun e _ he => ?_)
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · erw [hev, if_neg he]
    simp
  · erw [hev, if_pos rfl]
    simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id, Category.id_comp]
    rw [adjointHom_labelEvaluation_comp, smul_smul, smul_smul, mul_assoc]

end LatticeConjectures.Modular
