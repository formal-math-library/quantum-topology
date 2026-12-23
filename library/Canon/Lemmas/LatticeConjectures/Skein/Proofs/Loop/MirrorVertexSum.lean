/-
The content of a stack box at a fusion vertex, read in junctions.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.MirrorContent
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MirrorVertexKernel
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.VertexSum
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.MirrorWord
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.PointCorners
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.MirroredRows

/-!
# The content of a fusion vertex read in junctions

Let labels of the points at a vertex show the words of the selected curves at a fusion root, seen
from across the sides. Then the old coupon with the created cups, the lanes of a mirrored vertex,
the rest of the vertex and the lanes at the two heads, on the rows of these labels and read
through windows and the three end maps in junctions, is the combination of the new coupons by the
entries of the kernel of the net and the ratio of the weights.

## Main results

* `LatticeConjectures.Skein.mirrorVertexRow_eq_sum_rootFactor`: the content as coupons.
-/

open CategoryTheory MonoidalCategory Limits CombinatorialMapB FusionTheory

noncomputable section

namespace LatticeConjectures.Skein

universe u v w t

open LatticeConjectures.Modular LabelledLanes ThickGraph Splittings
open scoped CategoryTheory.Prod

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P : Type*}
  [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {σ : Splittings B θ S}
  (ν : Vacuum σ) (e : ∀ p, (realFunctor T S).obj (pointObj T p) ≅ pointColour S p)
  (L : PlaquetteCurves Γ P) (act : P → Bool) (lab : P → M)
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {b : {dir : E → D // Γ.IsBranching dir}} (G : ThickGraph Γ) (hΓ : Γ.IsTrivalent)
  (c : (x : E ⊕ V) → T.SiteBasis Γ x) (k : ∀ e, EdgeChoice b (netBundle L act b.1 T lab) c e)

omit [Fintype M] [DecidableEq M] [Preadditive C] [Linear ℂ C] [BraidedCategory C]
  [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C] in
/-- A stack that ends in lanes at two heads, followed by windows and maps at three legs. -/
theorem stack_comp_headLanes {X N L₁ Z A A' A'' B B' B'' Q Q' H H' U U' U'' W : C}
    (x : 𝟙_ C ⟶ X) (n : X ⟶ N) (l : N ⟶ L₁) (z : L₁ ⟶ Z) (w : Z ⟶ A ⊗ (B ⊗ Q)) (p : A ⟶ A')
    (q : B ⟶ B') (u : A' ⟶ A'') (u' : B' ⟶ B'') (gA : A ⟶ H) (gB : B ⟶ H') (gQ : Q ⟶ Q')
    (p' : H ⟶ A'') (q' : H' ⟶ B'') (a : A'' ⟶ U) (b : B'' ⟶ U') (c : Q' ⟶ U'')
    (r : U ⊗ (U' ⊗ U'') ⟶ W) (hp : p ≫ u = gA ≫ p') (hq : q ≫ u' = gB ≫ q') :
    (x ≫ n ≫ l ≫ z ≫ w ≫ (p ⊗ₘ (q ⊗ₘ 𝟙 Q))) ≫
        ((u ≫ a) ⊗ₘ ((u' ≫ b) ⊗ₘ (gQ ≫ c))) ≫ r =
      ((x ≫ n ≫ l ≫ z ≫ w) ≫ (gA ⊗ₘ (gB ⊗ₘ gQ))) ≫
        ((p' ≫ a) ⊗ₘ ((q' ≫ b) ⊗ₘ c)) ≫ r := by
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
    Category.id_comp, reassoc_of% hp, reassoc_of% hq]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- **The content of a fusion vertex.** On rows of labels that show the words at the root seen
from across the sides, the coupon with the created cups, the lanes of a mirrored vertex, the rest
of the vertex and the lanes at the heads, followed by windows and end maps in junctions, is the
combination of the new coupons. -/
theorem mirrorVertexRow_eq_sum_rootFactor (hθ : TensorCat.IsRibbon θ)
    (hcup : letI := ν.realMonoidal
      ∀ p, Functor.LaxMonoidal.ε (realFunctor T S) ≫ (realFunctor T S).map (Modular.cup p) ≫
          Functor.OplaxMonoidal.δ (realFunctor T S) (pointObj T p) (pointObj T (opposite p)) ≫
            ((e p).hom ⊗ₘ (e (opposite p)).hom) = pointCup θ S p)
    (v : V) {x₀ : VertexVector T b.2 hΓ (configLabel b.1 c) v}
    (hx : localConfig Γ b.1 c v =
      stateConfig Γ b.1 v (vertexState T b.2 hΓ (configLabel b.1 c) v x₀))
    (ho : b.1 (Γ.edge (rootDart b.2 hΓ v)) = rootDart b.2 hΓ v)
    (row : (S (k (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))).1)ᘁ ⊗
        ((S (k (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v)))).1)ᘁ ⊗
          S (k (Γ.edge (rootDart b.2 hΓ v))).1) ⟶
      G.coupColour (G.alongBranching b.1) (fun e => S (choiceLabel c k e)) v)
    (hrow : ∀ i, G.vertexBasis b.2 hΓ σ (choiceLabel c k) v i = σ.fusionCoupon _ _ _ i ≫ row)
    {α β : Type u} {pt : α → M × Bool} {rim : α → α} (hrim : ∀ a, pt (rim a) = opposite (pt a))
    {τ : β → β} {i : β → α} {f : β → Γ.SidePoint L.mid L.corner} (hi : Function.Injective i)
    (hf : Function.Injective f) (hp : ∀ y, pt (i y) = Modular.pointLabel L lab (f y))
    {chord : α → α} (hci : ∀ y, chord (i y) = i (τ y))
    (hcf : ∀ y, L.chord (f y) = f (τ y))
    {cup : ∀ a, 𝟙_ C ⟶ pointColour S (pt a) ⊗ pointColour S (pt (chord a))}
    (hcupα : ∀ y (e : pt (chord (i y)) = opposite (pt (i y))),
      cup (i y) = pointCup θ S (pt (i y)) ≫
        pointColour S (pt (i y)) ◁ eqToHom (congrArg (pointColour S) e).symm)
    {wA wB wR : Bool → List α} {w₀ w₁ w₂ : List α} {la lb lc : α}
    (h₀ : w₀.map pt = ((cornerWord L act (rootDart b.2 hΓ v) true 2).map joinPoint).reverse.map
      (Modular.pointLabel L lab))
    (h₁ : w₁.map pt = ((cornerWord L act (rootDart b.2 hΓ v) true 1).map joinPoint).reverse.map
      (Modular.pointLabel L lab))
    (h₂ : w₂.map pt = ((cornerWord L act (rootDart b.2 hΓ v) true 0).map joinPoint).reverse.map
      (Modular.pointLabel L lab))
    (hA : ∀ top, (wA top).map pt =
      ((bundleWord L act b.1 (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v))) top).map
        joinPoint).reverse.map (Modular.pointLabel L lab))
    (hB : ∀ top, (wB top).map pt =
      ((bundleWord L act b.1 (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v))) top).map
        joinPoint).reverse.map (Modular.pointLabel L lab))
    (hR : ∀ top, (wR top).map pt =
      (bundleWord L act b.1 (Γ.edge (rootDart b.2 hΓ v)) top).map (Modular.pointLabel L lab))
    {m : Bool → List β} (hm : ∀ top, (m top).Nodup)
    (hmi : ∀ top, (m top).map i =
      ((bif top then w₀.map rim else w₀) ++ (wA top ++ ((bif top then w₁.map rim else w₁) ++
        (wB top ++ bif top then w₂.map rim else w₂)))) ++ wR top)
    (hmf : ∀ top, (m top).map f =
      (((cornerSheet L act (rootDart b.2 hΓ v) true 2 top).map joinPoint).reverse ++
        (((bundleWord L act b.1 (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v))) top).map
            joinPoint).reverse ++
          (((cornerSheet L act (rootDart b.2 hΓ v) true 1 top).map joinPoint).reverse ++
            (((bundleWord L act b.1 (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v))) top).map
                joinPoint).reverse ++
              ((cornerSheet L act (rootDart b.2 hΓ v) true 0 top).map joinPoint).reverse)))) ++
        bundleWord L act b.1 (Γ.edge (rootDart b.2 hΓ v)) top)
    {gB : 𝟙_ C ⟶ wordObj (fun a => pointColour S (pt a)) ((m false).map i)}
    {gT : 𝟙_ C ⟶ wordObj (fun a => pointColour S (pt a)) ((m true).map i)}
    (hgB : IsCups chord cup _ gB) (hgT : IsCups chord cup _ gT)
    {φ : 𝟙_ C ⟶ labelObj (pointLabel S pt) (((FreeMonoidalCategory.of la).tensor
      (.of lb)).tensor (.of lc))}
    {ea : labelObj (pointLabel S pt) (.of la) ⟶
      (S (configLabel b.1 c (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))))ᘁ}
    {eb : labelObj (pointLabel S pt) (.of lb) ⟶
      (S (configLabel b.1 c (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v)))))ᘁ}
    {ec : labelObj (pointLabel S pt) (.of lc) ⟶
      S (configLabel b.1 c (Γ.edge (rootDart b.2 hΓ v)))}
    (hφ : φ ≫ ((ea ⊗ₘ eb) ⊗ₘ ec) = σ.fusionCoupon _ _ _ x₀ ≫ (α_ _ _ _).inv) :
    let tA := (listTree (wA false), listTree (wA true))
    let tB := (listTree (wB false), listTree (wB true))
    let tR := (listTree (wR false), listTree (wR true))
    let Q := restPair rim tA tB w₀ w₁ w₂
    let nB : 𝟙_ C ⟶ labelObj (pointLabel S pt) (Q.1.tensor tR.1) :=
      gB ≫ (wordWindow S (pt' := pt) (l' := LabelledLanes.labels (Q.1.tensor tR.1))
        (by simp [Q, tR, tA, tB, hmi, labels_listTree, LabelledLanes.labels])).hom ≫
        (flatten (pointLabel S pt) (Q.1.tensor tR.1)).inv
    let nT : 𝟙_ C ⟶ labelObj (pointLabel S pt) (Q.2.tensor tR.2) :=
      gT ≫ (wordWindow S (pt' := pt) (l' := LabelledLanes.labels (Q.2.tensor tR.2))
        (by simp [Q, tR, tA, tB, hmi, labels_listTree, LabelledLanes.labels])).hom ≫
        (flatten (pointLabel S pt) (Q.2.tensor tR.2)).inv
    (φ ≫ create (q := sheetObj (pointLabel S pt) (sheetTensor Q tR)) (nB ×ₘ nT) _ ≫
        mirrorValue S (pointCap θ S) hrim tR tA tB (.of la) (.of lb) (.of lc) w₀ w₁ w₂) ≫
      (((ea ⊗ₘ ((rowWindow S (hA true)).hom ⊗ₘ (rowWindow S (hA false)).hom)) ≫
          ν.rootEnd e (pointLabel_joinPoint lab) (bundleWord L act b.1 _) (k _).2) ⊗ₘ
        (((eb ⊗ₘ ((rowWindow S (hB true)).hom ⊗ₘ (rowWindow S (hB false)).hom)) ≫
            ν.rootEnd e (pointLabel_joinPoint lab) (bundleWord L act b.1 _) (k _).2) ⊗ₘ
          ((((rowWindow S (hR false)).hom ⊗ₘ (rowWindow S (hR true)).hom) ⊗ₘ ec) ≫
            ν.legEnd e (bundleWord L act b.1 _) (k _).2))) ≫ row =
      ∑ l, (rootFactor Γ b v (netKernels L act lab B b) l (localConfig Γ b.1 c v)
          (fun d => (k (Γ.edge d)).junction) * weightRatio b c v l) •
        G.vertexCoupon b.2 hΓ σ (choiceLabel c k) v l := by
  intro tA tB tR Q nB nT
  obtain ⟨hrv, hr⟩ := rootDart_spec b.2 hΓ v
  obtain ⟨g, hg, hn⟩ := ν.exists_isCups_mirrorRowWord e L act b.1 lab hcup b.2 hr ho
  have hj : ∀ {w : List α} {w' : List (Γ.SidePoint L.mid L.corner)},
      w.map pt = (w'.map joinPoint).reverse.map (Modular.pointLabel L lab) →
      (w.map rim).map pt =
        ((w'.map joinPoint).map joinPoint).reverse.map (Modular.pointLabel L lab) :=
    fun {w w'} h => by
      have h' := congrArg (List.map opposite) h
      simpa [List.map_map, List.map_reverse, Function.comp_def, hrim, pointLabel_joinPoint,
        opposite] using h'
  have hfold : ∀ {w : List α} {w' : List (Γ.SidePoint L.mid L.corner)}
      (h : w.map pt = (w'.map joinPoint).reverse.map (Modular.pointLabel L lab)),
      cornerFold S (pointCap θ S) hrim w =
        ((rowWindow S h).hom ⊗ₘ (rowWindow S (hj h)).hom) ≫
          cornerCap (ν.rowCap e (partnerCap θ S (pointLabel_joinPoint lab)
              L.isCurveFamily.involutive_join) _)
            (ν.rimCupImage (pointLabel_joinPoint lab) w') := fun {w w'} h => by
    have hj' : (w.map rim).map pt =
        ((w'.map joinPoint).reverse.map joinPoint).map (Modular.pointLabel L lab) := by
      simp [hj h, List.map_reverse]
    rw [Splittings.Vacuum.cornerCap_rimCupImage _ ν e L.isCurveFamily.involutive_join hcup,
      cornerFold, ← rimEval_wordWindow S (pointCap θ S) hrim (pointLabel_joinPoint lab) h hj']
    refine (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans ?_
    simp only [rimPartners, tensor_map, tensorHom_comp_tensorHom_assoc]
    erw [Category.comp_id]
    refine congrArg (fun z => (_ ⊗ₘ z) ≫ _) ?_
    exact (congrArg ((treeIso _ _).inv ≫ ·) (eqToHom_trans
      (wordObj_eq_of_map_eq S (hj h)) (congrArg (wordObj fun x => pointColour S
        (Modular.pointLabel L lab x)) List.map_reverse.symm)).symm).trans
          (Category.assoc _ _ _).symm
  rw [← mirroredVertex_eq_sum_rootFactor ν e L act lab G hΓ c k hθ _ _
    (isSwappedPair_partnerCap (pointLabel_joinPoint lab) L.isCurveFamily.involutive_join hθ)
    (evalTranspose_partnerCap (pointLabel_joinPoint lab) L.isCurveFamily.involutive_join hθ)
    v hx ho row hrow]
  refine Eq.trans ?_ (congrArg (· ≫ _) (create_passFirst_eq_mirroredVertex
      (Z' := sheetObj (pointLabel S pt) tR)
      (K₀' := sheetObj (pointLabel S pt) (cornerPair rim w₀))
      (A' := sheetObj (pointLabel S pt) tA) (K₁' := sheetObj (pointLabel S pt) (cornerPair rim w₁))
      (B' := sheetObj (pointLabel S pt) tB) (K₂' := sheetObj (pointLabel S pt) (cornerPair rim w₂))
      (g₀ := ((rowWindow S h₀).hom, (rowWindow S (hj h₀)).hom))
      (gA := ((rowWindow S (hA false)).hom, (rowWindow S (hA true)).hom))
      (g₁ := ((rowWindow S h₁).hom, (rowWindow S (hj h₁)).hom))
      (gB := ((rowWindow S (hB false)).hom, (rowWindow S (hB true)).hom))
      (g₂ := ((rowWindow S h₂).hom, (rowWindow S (hj h₂)).hom))
      (gZ := ((rowWindow S (hR false)).hom, (rowWindow S (hR true)).hom))
      (n' := (nB ×ₘ nT)) ?_ (hfold h₀) (hfold h₁) (hfold h₂) hφ))
  · exact stack_comp_headLanes φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ row
      (headLanes_naturality (q := sheetObj (pointLabel S pt) tA)
        ((rowWindow S (hA false)).hom ×ₘ (rowWindow S (hA true)).hom) ea).symm
      (headLanes_naturality (q := sheetObj (pointLabel S pt) tB)
        ((rowWindow S (hB false)).hom ×ₘ (rowWindow S (hB true)).hom) eb).symm
  · rw [hn]
    refine Prod.ext ?_ ?_
    · exact IsCups.comp_flatten_window S (pointLabel_chord lab) hi hf hp hci hcf hcupα
        _ _ _ (hmf false) (hm false) hgB (hg false)
        (rowWindow_five S h₀ (hA false) h₁ (hB false) h₂)
        (rowWindow_eq_flatten_id S (hR false)) |>.trans
          (congrArg (fun z => g false ≫ _ ≫ z) (tensorHom_id _ _))
    · exact IsCups.comp_flatten_window S (pointLabel_chord lab) hi hf hp hci hcf hcupα
        _ _ _ (hmf true) (hm true) hgT (hg true)
        (rowWindow_five S (hj h₀) (hA true) (hj h₁) (hB true) (hj h₂))
        (rowWindow_eq_flatten_id S (hR true)) |>.trans
          (congrArg (fun z => g true ≫ _ ≫ z) (tensorHom_id _ _))

end LatticeConjectures.Skein
