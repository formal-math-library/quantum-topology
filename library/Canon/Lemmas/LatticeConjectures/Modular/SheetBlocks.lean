import Canon.Lemmas.LatticeConjectures.Modular.CapValue
import Canon.Lemmas.LatticeConjectures.Modular.ChainVacuum
import Canon.Lemmas.LatticeConjectures.Modular.RingCaps
import Canon.Lemmas.LatticeConjectures.Modular.SheetValue

/-!
# The corners of a vertex with rings as sums over chains

In each sheet a corner bundle of a vertex with rings projects onto its vacuum summands as a sum
over the chains on its words. So the word of the vertex paired through these projections under
three caps is a sum over chains on the two sheets of the chord weights times the three caps.

## Main definitions and results

* `LatticeConjectures.Modular.vacuumProjection_firstBlock`,
  `LatticeConjectures.Modular.vacuumProjection_middleBlock`: the projections as sums.
* `LatticeConjectures.Modular.sheetWeight`: the chord weight of the chain round a sheet.
* `LatticeConjectures.Modular.qtrace_caps_ringVertex`: the sum over chains.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u w

namespace LatticeConjectures.Modular

section Product

variable {C : Type*} [Category C] [MonoidalCategory C] {L S E R K₀ A K₁ B K₂ EA qA EB qB : C × C}
  (eR : 𝟙_ (C × C) ⟶ L ⊗ (S ⊗ E)) (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
  (ev : S ⊗ R ⟶ 𝟙_ (C × C)) (a : 𝟙_ (C × C) ⟶ EA ⊗ qA) (b : 𝟙_ (C × C) ⟶ EB ⊗ qB)

/-- The bottom sheet of a word inside a ring with bent legs is the word of that sheet. -/
theorem rootInsert_legsBend_fst : (rootInsert eR n ev ≫ legsBend a b).1 =
    rootInsert eR.1 n.1 ev.1 ≫ legsBend a.1 b.1 := rfl

/-- The top sheet of a word inside a ring with bent legs is the word of that sheet. -/
theorem rootInsert_legsBend_snd : (rootInsert eR n ev ≫ legsBend a b).2 =
    rootInsert eR.2 n.2 ev.2 ≫ legsBend a.2 b.2 := rfl

end Product

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type w}
  {pt : α → M × Bool}

variable (T pt) in
/-- Two chains with a common gap between them. -/
abbrev ChainPair (l₁ l₂ : List α) (g h : M) : Type u :=
  Σ k : M, Chain T pt l₁ g k × Chain T pt l₂ k h

/-- Pairs of chains with a common gap are complete on two words before the last gap. -/
theorem sum_adjointHom_chainPair_comp (l₁ l₂ : List α) (h : M) :
    ∑ g, ∑ x : ChainPair T pt l₁ l₂ g h,
        adjointHom (chainVec x.2.1 ≫ pointsObj T pt l₁ ◁ chainVec x.2.2) ≫
          (chainVec x.2.1 ≫ pointsObj T pt l₁ ◁ chainVec x.2.2) =
      𝟙 (pointsObj T pt l₁ ⊗ (pointsObj T pt l₂ ⊗ simpleObj T h)) := by
  calc _ = ∑ k, ∑ a : Chain T pt l₂ k h, pointsObj T pt l₁ ◁ adjointHom (chainVec a) ≫
        (∑ g, ∑ t : Chain T pt l₁ g k, adjointHom (chainVec t) ≫ chainVec t) ≫
          pointsObj T pt l₁ ◁ chainVec a := by
        simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Preadditive.comp_sum,
          Preadditive.sum_comp, adjointHom_comp, adjointHom_whiskerLeft, Category.assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.sum_congr rfl fun g _ =>
          Finset.sum_comm).trans Finset.sum_comm
    _ = pointsObj T pt l₁ ◁ ∑ k, ∑ a : Chain T pt l₂ k h, adjointHom (chainVec a) ≫ chainVec a := by
        simp only [sum_adjointHom_chainVec_comp l₁, Category.id_comp, whiskerLeft_sum,
          whiskerLeft_comp]
    _ = _ := by rw [sum_adjointHom_chainVec_comp, whiskerLeft_id]

/-- The projection of the bundle between two legs onto its vacuum summands. -/
theorem vacuumProjection_middleBlock (l₁ l₂ : List α) (g h : M) :
    vacuumProjection (simpleObj T (T.dual g) ⊗
        (pointsObj T pt l₁ ⊗ (pointsObj T pt l₂ ⊗ simpleObj T h))) =
      ∑ x : ChainPair T pt l₁ l₂ g h, (T.qdim g : ℂ)⁻¹ •
        (adjointHom (middleBlock x.2.1 x.2.2) ≫ middleBlock x.2.1 x.2.2) :=
  vacuumProjection_dual_tensor
    (fun g' (x : ChainPair T pt l₁ l₂ g' h) => chainVec x.2.1 ≫ pointsObj T pt l₁ ◁ chainVec x.2.2)
    (sum_adjointHom_chainPair_comp l₁ l₂ h) g

/-- The projection of the bundle before the first leg onto its vacuum summands. -/
theorem vacuumProjection_firstBlock (l₁ l₂ : List α) (g h : M) :
    vacuumProjection ((simpleObj T (T.dual g) ⊗ pointsObj T pt l₁) ⊗
        (pointsObj T pt l₂ ⊗ simpleObj T h)) =
      ∑ x : ChainPair T pt l₁ l₂ g h, (T.qdim g : ℂ)⁻¹ •
        (adjointHom (firstBlock x.2.1 x.2.2) ≫ firstBlock x.2.1 x.2.2) := by
  set i := (α_ (simpleObj T (T.dual g)) (pointsObj T pt l₁) (pointsObj T pt l₂ ⊗ simpleObj T h))
  have hn := vacuumProjection_natural i.hom
  rw [vacuumProjection_middleBlock] at hn
  calc _ = (vacuumProjection _ ≫ i.hom) ≫ i.inv := by simp
    _ = _ := by
        rw [hn]
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
        refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
        simp only [firstBlock, middleBlock, adjointHom_comp, adjointHom_associator_inv, i,
          Category.assoc]

variable [DecidableEq α] {σ ρ : α → α} (hρ : ∀ a, pt (ρ a) = opposite (pt a))

open scoped Classical in
/-- The chord weight of the chain round a sheet, zero unless it is matched. -/
noncomputable def sheetWeight (σ : α → α) {wS w₀ wA w₁ wB w₂ : List α} {gu hu h₁ h₂ : M}
    (cu : Chain T pt wS gu hu)
    (b : ChainPair T pt w₀ wA gu h₁ × ChainPair T pt w₁ wB h₁ h₂ × Chain T pt w₂ h₂ hu) : ℂ :=
  if Matched σ (sheetChain hρ cu b.1.2.1 b.1.2.2 b.2.1.2.1 b.2.1.2.2 b.2.2) then
    (chordWeight σ (sheetChain hρ cu b.1.2.1 b.1.2.2 b.2.1.2.1 b.2.1.2.2 b.2.2) : ℂ)
  else 0

variable (hσ : ∀ a, pt (σ a) = opposite (pt a)) {wS w₀ wA w₁ wB w₂ : List α}

/-- The value of a sheet, the word of its root ring scaled, on the blocks of its corners. -/
theorem qtrace_sheet (hinv : Function.Involutive σ)
    (hl : ((wS.map ρ).reverse ++ (w₀ ++ (wA ++ (w₁ ++ (wB ++ w₂))))).Nodup)
    {f : 𝟙_ T.Obj ⟶ pointsObj T pt ((wS.map ρ).reverse ++ (w₀ ++ (wA ++ (w₁ ++ (wB ++ w₂)))))}
    (hf : IsCups (obj := fun a => pointObj T (pt a)) σ (cupAt hσ) _ f)
    {gu hu h₁ h₂ : M} (z : ℂ) (cu : Chain T pt wS gu hu)
    (b : ChainPair T pt w₀ wA gu h₁ × ChainPair T pt w₁ wB h₁ h₂ × Chain T pt w₂ h₂ hu) :
    qtrace ((rootInsert (z • coupon cu)
          (f ≫ sixSplit (fun x => pointObj T (pt x)) _ w₀ wA w₁ wB w₂) (nestedCap hρ wS []) ≫
        legsBend (labelCoevaluation h₁) (labelCoevaluation h₂)) ≫
      (adjointHom (firstBlock b.1.2.1 b.1.2.2) ⊗ₘ
        ((adjointHom (middleBlock b.2.1.2.1 b.2.1.2.2) ⊗ₘ adjointHom (coupon b.2.2)) ≫
          (λ_ _).hom)) ≫ (λ_ _).hom) =
      sheetWeight hρ σ cu b * (z * ((√(T.qdim hu / T.qdim gu) * T.qdim gu : ℝ) : ℂ)) := by
  erw [rootInsert_smul, Linear.smul_comp, Linear.smul_comp, Category.assoc,
    sheet_value hσ hρ hinv hl hf, smul_smul, qtrace_smul, qtrace_unit]
  rw [sheetWeight, Complex.ofReal_mul]
  ring

/-- The word of a vertex with rings paired through the vacuum summands of its corners, under
three caps: a sum over chains of the two sheets. -/
theorem qtrace_caps_ringVertex (B : T.Braiding) (hinv : Function.Involutive σ)
    {wR w0 wA' w1 wB' w2 : Bool → List α}
    (hl : ∀ t, ((((wR t).map ρ).reverse) ++
      (w0 t ++ (wA' t ++ (w1 t ++ (wB' t ++ w2 t))))).Nodup)
    (f : ∀ t, 𝟙_ T.Obj ⟶ pointsObj T pt
      ((((wR t).map ρ).reverse) ++ (w0 t ++ (wA' t ++ (w1 t ++ (wB' t ++ w2 t))))))
    (hf : ∀ t, IsCups (obj := fun a => pointObj T (pt a)) σ (cupAt hσ) _ (f t))
    (gR hR hA hB : M) (cb : Chain T pt (wR false) (T.dual gR) (T.dual hR))
    (ct : Chain T pt (wR true) gR hR)
    (k₀ : ((simpleObj T (T.dual (T.dual gR)) ⊗ pointsObj T pt (w0 false)) ⊗
        (pointsObj T pt (wA' false) ⊗ simpleObj T (T.dual hA))) ⊗
      ((simpleObj T (T.dual gR) ⊗ pointsObj T pt (w0 true)) ⊗
        (pointsObj T pt (wA' true) ⊗ simpleObj T hA)) ⟶ 𝟙_ T.Obj)
    (k₁ : (simpleObj T (T.dual (T.dual hA)) ⊗ (pointsObj T pt (w1 false) ⊗
        (pointsObj T pt (wB' false) ⊗ simpleObj T (T.dual hB)))) ⊗
      (simpleObj T (T.dual hA) ⊗ (pointsObj T pt (w1 true) ⊗
        (pointsObj T pt (wB' true) ⊗ simpleObj T hB))) ⟶ 𝟙_ T.Obj)
    (k₂ : (simpleObj T (T.dual (T.dual hB)) ⊗
        (pointsObj T pt (w2 false) ⊗ simpleObj T (T.dual hR))) ⊗
      (simpleObj T (T.dual hB) ⊗ (pointsObj T pt (w2 true) ⊗ simpleObj T hR)) ⟶ 𝟙_ T.Obj) :
    letI := B.braidedCategory
    letI := rimPairing (T := T) hA
    letI := rimPairing (T := T) hB
    let LR := leftRim T gR
    let K₀ := ringBundle T pt pt (w0 false) (w0 true)
    let A := ringBundle T pt pt (wA' false) (wA' true)
    let K₁ := ringBundle T pt pt (w1 false) (w1 true)
    let B' := ringBundle T pt pt (wB' false) (wB' true)
    let K₂ := ringBundle T pt pt (w2 false) (w2 true)
    qtrace (ε (tensor T.Obj) ≫
        (tensor T.Obj).map
          ((ringVertexWord (ringWord gR hR cb ct)
              ((f false ≫ sixSplit (fun x => pointObj T (pt x)) _ _ _ _ _ _,
                f true ≫ sixSplit (fun x => pointObj T (pt x)) _ _ _ _ _ _) :
                𝟙_ (T.Obj × T.Obj) ⟶ ringBundle T pt pt ((wR false).map ρ).reverse
                  ((wR true).map ρ).reverse ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B' ⊗ K₂)))))
              ((nestedCap hρ (wR false) [], nestedCap hρ (wR true) []) :
                ringBundle T pt pt (wR false) (wR true) ⊗
                  ringBundle T pt pt ((wR false).map ρ).reverse ((wR true).map ρ).reverse ⟶
                    𝟙_ (T.Obj × T.Obj))
              (rimPair T hA) (leftRim T hA) (rimPair T hB) (leftRim T hB) ≫ (λ_ _).hom ≫
            ((LR ⊗ K₀) ⊗ (A ⊗ rimPair T hA)) ◁ ((λ_ _).hom ≫
              (leftRim T hA ⊗ (K₁ ⊗ (B' ⊗ rimPair T hB))) ◁
                (λ_ (leftRim T hB ⊗ (K₂ ⊗ rimPair T hR))).hom)) ≫
            (vacuumPair _ ⊗ₘ vacuumPair _ ⊗ₘ vacuumPair _)) ≫
          δ (tensor T.Obj) _ _ ≫ k₀ ▷ _ ≫ (λ_ _).hom ≫
            δ (tensor T.Obj) _ _ ≫ k₁ ▷ _ ≫ (λ_ _).hom ≫ k₂) =
      ∑ b : ChainPair T pt (w0 false) (wA' false) (T.dual gR) (T.dual hA) ×
          ChainPair T pt (w1 false) (wB' false) (T.dual hA) (T.dual hB) ×
            Chain T pt (w2 false) (T.dual hB) (T.dual hR),
        ∑ c : ChainPair T pt (w0 true) (wA' true) gR hA ×
          ChainPair T pt (w1 true) (wB' true) hA hB × Chain T pt (w2 true) hB hR,
        ((T.qdim hR * (√(T.qdim hR / T.qdim gR) * T.qdim gR) /
            (T.qdim gR * T.qdim hA * T.qdim hB) ^ 2 : ℝ) : ℂ) *
          (sheetWeight hρ σ cb b * sheetWeight hρ σ ct c) *
          (qtrace ((λ_ _).inv ≫ (firstBlock b.1.2.1 b.1.2.2 ⊗ₘ firstBlock c.1.2.1 c.1.2.2) ≫ k₀) *
            qtrace ((λ_ _).inv ≫
              (middleBlock b.2.1.2.1 b.2.1.2.2 ⊗ₘ middleBlock c.2.1.2.1 c.2.1.2.2) ≫ k₁) *
            qtrace ((λ_ _).inv ≫ (coupon b.2.2 ⊗ₘ coupon c.2.2) ≫ k₂)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let _ := rimPairing (T := T) hA
  let _ := rimPairing (T := T) hB
  intro LR K₀ A K₁ B' K₂
  rw [ringVertexWord_eq_planar]
  refine (qtrace_caps_vacuumPair B (K₀ := (LR ⊗ K₀) ⊗ (A ⊗ rimPair T hA))
    (K₁ := leftRim T hA ⊗ (K₁ ⊗ (B' ⊗ rimPair T hB)))
    (K₂ := leftRim T hB ⊗ (K₂ ⊗ rimPair T hR))
    (fun _ => _) (fun x : ChainPair T pt (w0 false) (wA' false) (T.dual gR) (T.dual hA) =>
      firstBlock x.2.1 x.2.2) (vacuumProjection_firstBlock _ _ _ _)
    (fun _ => _) (fun x : ChainPair T pt (w0 true) (wA' true) gR hA =>
      firstBlock x.2.1 x.2.2) (vacuumProjection_firstBlock _ _ _ _)
    (fun _ => _) (fun x : ChainPair T pt (w1 false) (wB' false) (T.dual hA) (T.dual hB) =>
      middleBlock x.2.1 x.2.2) (vacuumProjection_middleBlock _ _ _ _)
    (fun _ => _) (fun x : ChainPair T pt (w1 true) (wB' true) hA hB =>
      middleBlock x.2.1 x.2.2) (vacuumProjection_middleBlock _ _ _ _)
    (fun _ => _) (fun x : Chain T pt (w2 false) (T.dual hB) (T.dual hR) => coupon x)
    (vacuumProjection_chains_dual pt _ _ _)
    (fun _ => _) (fun x : Chain T pt (w2 true) hB hR => coupon x)
    (vacuumProjection_chains_dual pt _ _ _) _ k₀ k₁ k₂).trans ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  have e₁ : (ringWord gR hR cb ct).1 = (√(T.qdim hR / T.qdim gR) : ℂ) • coupon cb :=
    (congrArg (_ ≫ ·) (MonoidalLinear.whiskerLeft_smul ..)).trans (Linear.comp_smul ..)
  have e₂ : (ringWord gR hR cb ct).2 = (1 : ℂ) • coupon ct := (one_smul ..).symm
  have c₁ : ∀ h, letI := rimPairing (T := T) h
      η_ (rimPair T h) (leftRim T h) = (labelCoevaluation (T.dual h), labelCoevaluation h) :=
    fun _ => rfl
  rw [rootInsert_legsBend_fst, rootInsert_legsBend_snd, e₁, e₂]
  erw [c₁ hA, c₁ hB]
  dsimp only
  refine Eq.trans (congrArg₂ (HMul.hMul : ℂ → ℂ → ℂ) rfl (congrArg₂ (HMul.hMul : ℂ → ℂ → ℂ)
    (qtrace_sheet hρ hσ hinv (hl false) (hf false) _ cb b)
    (qtrace_sheet hρ hσ hinv (hl true) (hf true) 1 ct c))) ?_
  simp only [qdim_dual]
  have hsq : (√(T.qdim hR / T.qdim gR) * (√(T.qdim hR / T.qdim gR) * T.qdim gR) : ℝ) =
      T.qdim hR := by
    rw [← mul_assoc, Real.mul_self_sqrt (div_pos (T.qdim_pos _) (T.qdim_pos _)).le,
      div_mul_cancel₀ _ (T.qdim_pos gR).ne']
  rw [show ((√(T.qdim hR / T.qdim gR) : ℂ) * ((√(T.qdim hR / T.qdim gR) * T.qdim gR : ℝ) : ℂ)) =
    (T.qdim hR : ℂ) from by rw [← Complex.ofReal_mul, hsq]]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
  ring

end LatticeConjectures.Modular
