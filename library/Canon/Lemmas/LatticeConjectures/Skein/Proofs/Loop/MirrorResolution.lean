/-
The content of the box of a fusion vertex, resolved.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MirrorVertexSum
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MirrorWords
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.VertexResolution

/-!
# The content of a fusion vertex resolved

The diagram in the box of a fusion vertex has a value that does not depend on the choices on the
bands. Read through the maps at the ends of the bands of a choice it is the combination of the
new coupons by the entries of the kernel of the net and the ratio of the weights.

## Main results

* `LatticeConjectures.Skein.ThickGraph.exists_isCups_loopWord_mirror`: the cups of the two sheets.
* `LatticeConjectures.Skein.ThickGraph.exists_mirrorResolution`: the content of a fusion vertex.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory RibbonDiagramB Limits
open RibbonGraphB
open LatticeConjectures.Modular LatticeConjectures.Skein.LabelledLanes
open scoped CategoryTheory.Prod

noncomputable section

namespace LatticeConjectures.Skein.ThickGraph

universe u v w

variable {M D : Type u} [Fintype D] [DecidableEq D] {V E F P : Type*} [DecidableEq P]
  {Γ : CombinatorialMapB D V E F}
  (G : ThickGraph Γ) [Fintype M] [DecidableEq M] {T : FusionTheory M} [Fintype E]
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}
  {σ : Splittings B θ S} (ν : σ.Vacuum)
  (pe : ∀ q, (realFunctor T S).obj (pointObj T q) ≅ pointColour S q)
  (L : PlaquetteCurves Γ P) (p : P) (s : M) {b : {dir : E → D // Γ.IsBranching dir}}
  {c : (x : E ⊕ V) → T.SiteBasis Γ x} (htail : G.tail = b.1)

omit [Fintype M] [DecidableEq M] [Fintype E] [Preadditive C] [Linear ℂ C] [BraidedCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C] in
/-- **The maps at a vertex on three rows**, when on each the map at its leg is known. -/
theorem rowTransport_comp_windowEnds {n : E → ℕ} {a : ∀ e, Fin (n e) → C × Bool} {up : E → Bool}
    {col : E → C} {v : V} {U₀ U₁ U₂ : FreeMonoidalCategory (C × Bool)}
    (h : ends (U₀.tensor (U₁.tensor U₂)) =
      ends ((G.windowRow a v 0).tensor ((G.windowRow a v 1).tensor (G.windowRow a v 2))))
    (h₀ : ends U₀ = ends (listRow (G.endList a (Γ.rot (Γ.rot (G.base v))))))
    (h₁ : ends U₁ = ends (listRow (G.endList a (Γ.rot (G.base v)))))
    (h₂ : ends U₂ = ends (listRow (G.endList a (G.base v))))
    (f : ∀ d, obj (listRow (G.endList a d)) ⟶
      obj (FreeMonoidalCategory.of (G.legEnd up col d)))
    {B₀ B₁ B₂ : C} {x₀ : obj U₀ ⟶ B₀} {x₁ : obj U₁ ⟶ B₁} {x₂ : obj U₂ ⟶ B₂}
    {q₀ : B₀ = _} {q₁ : B₁ = _} {q₂ : B₂ = _}
    (hx₀ : (rowTransport h₀).hom ≫ f _ = x₀ ≫ eqToHom q₀)
    (hx₁ : (rowTransport h₁).hom ≫ f _ = x₁ ≫ eqToHom q₁)
    (hx₂ : (rowTransport h₂).hom ≫ f _ = x₂ ≫ eqToHom q₂)
    (h' : B₀ ⊗ (B₁ ⊗ B₂) = G.coupColour up col v) :
    (rowTransport h).hom ≫ G.windowEnds a up col f v ≫ eqToHom (G.obj_vertexRow up col v) =
      (x₀ ⊗ₘ (x₁ ⊗ₘ x₂)) ≫ eqToHom h' := by
  have key : ∀ {R₀ R₁ R₂ A₀ A₁ A₂ Q₀ Q₁ Q₂ Y : C} {r₀ : R₀ ⟶ A₀} {r₁ : R₁ ⟶ A₁} {r₂ : R₂ ⟶ A₂}
      {f₀ : A₀ ⟶ Q₀} {f₁ : A₁ ⟶ Q₁} {f₂ : A₂ ⟶ Q₂} {B₀ B₁ B₂ : C} {x₀ : R₀ ⟶ B₀}
      {x₁ : R₁ ⟶ B₁} {x₂ : R₂ ⟶ B₂} {q₀ : B₀ = Q₀} {q₁ : B₁ = Q₁} {q₂ : B₂ = Q₂},
      r₀ ≫ f₀ = x₀ ≫ eqToHom q₀ → r₁ ≫ f₁ = x₁ ≫ eqToHom q₁ → r₂ ≫ f₂ = x₂ ≫ eqToHom q₂ →
      ∀ (h : Q₀ ⊗ (Q₁ ⊗ Q₂) = Y) (h' : B₀ ⊗ (B₁ ⊗ B₂) = Y),
      (r₀ ⊗ₘ (r₁ ⊗ₘ r₂)) ≫ (f₀ ⊗ₘ (f₁ ⊗ₘ f₂)) ≫ eqToHom h =
        (x₀ ⊗ₘ (x₁ ⊗ₘ x₂)) ≫ eqToHom h' := by
    intro R₀ R₁ R₂ A₀ A₁ A₂ Q₀ Q₁ Q₂ Y r₀ r₁ r₂ f₀ f₁ f₂ B₀ B₁ B₂ x₀ x₁ x₂ q₀ q₁ q₂ e₀ e₁ e₂ h h'
    subst q₀ q₁ q₂ h
    simp [tensorHom_comp_tensorHom, e₀, e₁, e₂]
  exact (congrArg (· ≫ _) ((rowTransport_tensor h₀ (congrArg₂ (· ++ ·) h₁ h₂) h).trans
    (congrArg (_ ⊗ₘ ·) (rowTransport_tensor h₁ h₂ _)))).trans (key hx₀ hx₁ hx₂ _ _)

omit [Fintype E] [HasFiniteBiproducts C] [DecidableEq P] in
/-- **The coupon of a fusion vertex on the row of its legs**, two of them bracketed first. -/
theorem vertexCoupon_comp_rowIso_three [DecidableEq V] (hΓ : Γ.IsTrivalent) {v : V}
    (hbase : G.base v = rootDart b.2 hΓ v)
    (ho : b.1 (Γ.edge (rootDart b.2 hΓ v)) = rootDart b.2 hΓ v)
    {x₀ : VertexVector T b.2 hΓ (configLabel b.1 c) v}
    (hx : localConfig Γ b.1 c v =
      stateConfig Γ b.1 v (vertexState T b.2 hΓ (configLabel b.1 c) v x₀))
    {p₀ p₁ p₂ : C × Bool}
    (hC : G.coupColour (G.alongBranching b.1) (fun e => S (configLabel b.1 c e)) v =
      tensorList (endObjs (((FreeMonoidalCategory.of p₀).tensor (.of p₁)).tensor (.of p₂))))
    (ea : signedObj p₀ =
      (S (configLabel b.1 c (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))))ᘁ)
    (eb : signedObj p₁ =
      (S (configLabel b.1 c (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v)))))ᘁ)
    (ec : signedObj p₂ = S (configLabel b.1 c (Γ.edge (rootDart b.2 hΓ v)))) :
    (G.vertexCoupon b.2 hΓ σ (configLabel b.1 c) v (localConfig Γ b.1 c v) ≫ eqToHom hC ≫
        (rowIso (((FreeMonoidalCategory.of p₀).tensor (.of p₁)).tensor (.of p₂))).hom) ≫
      ((eqToHom ea ⊗ₘ eqToHom eb) ⊗ₘ eqToHom ec) =
      σ.fusionCoupon _ _ _ x₀ ≫ (α_ _ _ _).inv := by
  have key : ∀ {X o₀ o₁ o₂ a₀ a₁ a₂ : C} (f : 𝟙_ C ⟶ a₀ ⊗ (a₁ ⊗ a₂))
      (h : a₀ ⊗ (a₁ ⊗ a₂) = X) (h' : X = o₀ ⊗ (o₁ ⊗ o₂)) (r : o₀ ⊗ (o₁ ⊗ o₂) ⟶ (o₀ ⊗ o₁) ⊗ o₂)
      (x : o₀ = a₀) (y : o₁ = a₁) (z : o₂ = a₂), r = (α_ o₀ o₁ o₂).inv →
      ((f ≫ eqToHom h) ≫ eqToHom h' ≫ r) ≫ ((eqToHom x ⊗ₘ eqToHom y) ⊗ₘ eqToHom z) =
        f ≫ (α_ a₀ a₁ a₂).inv := by
    rintro X o₀ o₁ o₂ a₀ a₁ a₂ f rfl h' r rfl rfl rfl rfl
    simp
  have h₀ : (S (configLabel b.1 c (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))))ᘁ ⊗
      ((S (configLabel b.1 c (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v)))))ᘁ ⊗
        S (configLabel b.1 c (Γ.edge (rootDart b.2 hΓ v)))) =
      G.coupColour (G.alongBranching b.1) (fun e => S (configLabel b.1 c e)) v := by
    rw [← ea, ← eb, ← ec, hC]
    rfl
  rw [hx, G.vertexCoupon_stateConfig, vertexBasis_eq_fusionCoupon G hΓ σ _ v hbase ho h₀]
  exact key _ h₀ hC _ ea eb ec (rowIso_three _ _ _)

omit [Fintype E] in
include ν in
/-- **The cups of the chords in one sheet** at a root that goes out. -/
theorem exists_isCups_loopWord_mirror
    (hcup : letI := ν.realMonoidal
      ∀ q, Functor.LaxMonoidal.ε (realFunctor T S) ≫ (realFunctor T S).map (Modular.cup q) ≫
          Functor.OplaxMonoidal.δ (realFunctor T S) (pointObj T q) (pointObj T (opposite q)) ≫
            ((pe q).hom ⊗ₘ (pe (opposite q)).hom) = pointCup θ S q)
    {r : D} (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r) (up : E → Bool) (col : E → M)
    (top : Bool) :
    ∃ g, IsCups (obj := fun a => pointColour S (G.wordPoint s up col a)) wordChord
      (pointCupAt θ S (G.wordPoint_chord s up col)) ((loopWord L p r top).map Sum.inl) g := by
  obtain ⟨g, hg, -⟩ := ν.exists_isCups_mirrorRowWord pe L (fun q => decide (q = p)) b.1
    (fun _ => s) hcup b.2 hr ho
  obtain ⟨g', hg'⟩ := IsCups.exists_pullback
    (obj := fun q => pointColour S (Modular.pointLabel L (fun _ => s) q))
    (pointCupAt θ S (pointLabel_chord fun _ => s)) Function.injective_id (fun _ => rfl) (hg top)
    (loopWord L p r top) (by rw [List.map_id, loopWord_mirror b.2 hr ho top])
  obtain ⟨g'', hg'', -⟩ := Reflection.isCups_map
    (Sum.inl : Γ.SidePoint L.mid L.corner → WordLabel L)
    (fun a => pointColour S (G.wordPoint s up col a)) (σ' := wordChord)
    (cup' := pointCupAt θ S (G.wordPoint_chord s up col))
    (fun _ => HEq.rfl) hg' (fun _ _ => rfl)
  exact ⟨g'', hg''⟩

omit [Fintype M] [DecidableEq M] [Fintype E] [Preadditive C] [Linear ℂ C] [BraidedCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C] [MonoidalCategory C]
  [RightRigidCategory C] [DecidableEq P] in
/-- The value of a stack followed by maps at the legs, reassembled from the readings of the cups
and of the maps. -/
theorem stackValue_split {I O A B W₁ W₂ W₃ Q Q' Y : C} {a : I ⟶ O} {n n' : O ⟶ A} {u : A ⟶ B}
    {w : B ⟶ W₁} {t : W₁ ⟶ W₂} {t' : W₂ ⟶ W₃} {f : W₃ ⟶ Q} {h : Q = Y} {h' : Q' = Y}
    {R : W₁ ⟶ Q'} (hn : n = n') (hR : (t ≫ t') ≫ f ≫ eqToHom h = R ≫ eqToHom h') :
    (((a ≫ n ≫ u ≫ w ≫ t) ≫ t') ≫ f) ≫ eqToHom h = (a ≫ n' ≫ u ≫ w) ≫ R ≫ eqToHom h' := by
  simp only [Category.assoc] at hR ⊢
  rw [hn, hR]

omit [Fintype M] [DecidableEq M] [Fintype E] in
include htail in
/-- **The legs at a root that goes out**: their edges are those of the branching, the tail of the
root is the vertex, and the windows show the bundles of the selected curves on these edges. -/
theorem legs_windows_mirror {v : V} {r : D} (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r)
    (hbase : G.base v = r) (up : E → Bool) (col : E → M) :
    (Γ.edge (Γ.rot (Γ.rot (G.base v))) = Γ.edge (Γ.secondLeg b.1 r) ∧
      Γ.edge (Γ.rot (G.base v)) = Γ.edge (Γ.firstLeg b.1 r) ∧ Γ.edge (G.base v) = Γ.edge r) ∧
    (G.tail (Γ.edge (Γ.rot (Γ.rot (G.base v)))) ≠ Γ.rot (Γ.rot (G.base v)) ∧
      G.tail (Γ.edge (Γ.rot (G.base v))) ≠ Γ.rot (G.base v) ∧
      G.tail (Γ.edge (G.base v)) = G.base v) ∧
    (∀ top, ((loopSide L p (Γ.rot (Γ.rot (G.base v))) false top).map Sum.inl).map
        (G.wordPoint s up col) =
      ((bundleWord L (fun q => decide (q = p)) b.1 (Γ.edge (Γ.secondLeg b.1 r)) top).map
        joinPoint).reverse.map (Modular.pointLabel L fun _ => s)) ∧
    (∀ top, ((loopSide L p (Γ.rot (G.base v)) false top).map Sum.inl).map (G.wordPoint s up col) =
      ((bundleWord L (fun q => decide (q = p)) b.1 (Γ.edge (Γ.firstLeg b.1 r)) top).map
        joinPoint).reverse.map (Modular.pointLabel L fun _ => s)) ∧
    ∀ top, ((loopSide L p (G.base v) false top).map Sum.inl).map (G.wordPoint s up col) =
      (bundleWord L (fun q => decide (q = p)) b.1 (Γ.edge r) top).map
        (Modular.pointLabel L fun _ => s) := by
  obtain ⟨h₁, h₂⟩ := legs_of_root_tail (Γ := Γ) ho
  obtain ⟨g₁, g₂⟩ := heads_of_root_tail hr ho
  subst hbase
  rw [htail]
  exact ⟨⟨congrArg Γ.edge h₂.symm, congrArg Γ.edge h₁.symm, rfl⟩, ⟨g₂, g₁, ho⟩,
    map_wordPoint_bundle_second G s up col b.2 hr ho,
    map_wordPoint_bundle_first G s up col b.2 hr ho, map_wordPoint_bundle_root G s up col ho⟩

/-- **The content of a fusion vertex resolved.** At a root that goes out of its vertex, with the
ribbons along the branching, the box of the vertex holds a diagram from nothing to the top row
with one value, and through the maps at the ends of the bands of a choice this value is the
combination of the new coupons by the entries of the kernel and the ratio of the weights. -/
theorem exists_mirrorResolution [DecidableEq V] (hθ : TensorCat.IsRibbon θ)
    (hΓ : Γ.IsTrivalent)
    (hcup : letI := ν.realMonoidal
      ∀ q, Functor.LaxMonoidal.ε (realFunctor T S) ≫ (realFunctor T S).map (Modular.cup q) ≫
          Functor.OplaxMonoidal.δ (realFunctor T S) (pointObj T q) (pointObj T (opposite q)) ≫
            ((pe q).hom ⊗ₘ (pe (opposite q)).hom) = pointCup θ S q)
    (K : StackProfile) (hK : 17 / 16 < K.upright 1) {v : V}
    (hplace : ∀ i : TopLabel L p v, K.across (G.topPlace L p v i) = G.topPosition i.1)
    (hbase : G.base v = rootDart b.2 hΓ v)
    (ho : b.1 (Γ.edge (rootDart b.2 hΓ v)) = rootDart b.2 hΓ v)
    (hc : T.IsAdmissibleAt Γ b.1 c v) :
    ∃ φ₀ : 𝟙_ C ⟶ obj (G.topRow L p v (S s) true (G.alongBranching b.1)
        fun e => S (T.dartLabel Γ c (b.1 e))),
      (∃ Λ₀ : Diagram (boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit))
          (boundary (G.topRow L p v (S s) true (G.alongBranching b.1)
            fun e => S (T.dartLabel Γ c (b.1 e)))),
        Λ₀.figure.map (K.stackBox G v) =
          G.lowLayer L p (S s) true (G.alongBranching b.1)
              (fun e => S (T.dartLabel Γ c (b.1 e)))
              (fun w => G.vertexCoupon b.2 hΓ σ (configLabel b.1 c) w (localConfig Γ b.1 c w)) v ⊔
            G.crossLayer L p (S s) true (G.alongBranching b.1)
              (fun e => S (T.dartLabel Γ c (b.1 e))) v ⊔
            G.topLayer L (K.upright 1) p (S s) true (G.alongBranching b.1)
              (fun e => S (T.dartLabel Γ c (b.1 e))) v ∧
        ∀ hA hB, Λ₀.presentedVal hθ hA hB =
          (rowEval (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit)).hom ≫
            ((λ_ (𝟙_ C)).hom ≫ φ₀) ≫ (rowEval _).inv) ∧
      ∀ k : ∀ e, EdgeChoice b (netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e,
        ((φ₀ ≫ (rowTransport (ends_topRow_eq_windows
            (line := fun e j => (G.lineAt L p e j).1)
            (fun i => ⟨(G.lineAt L p _).symm ⟨i, rfl⟩, by rw [Equiv.apply_symm_apply]⟩)
            (fun e j => (G.lineAt L p e j).2) (fun e => strictAnti_bandU e)
            (fun _ _ => rfl))).hom) ≫
          G.windowEnds (G.bandColour L p (S s) true (G.alongBranching b.1)
              fun e => S (T.dartLabel Γ c (b.1 e)))
            (G.alongBranching b.1) (fun e => S (k e).1)
            (G.endMap (G.bandColour L p (S s) true (G.alongBranching b.1)
                fun e => S (T.dartLabel Γ c (b.1 e)))
              (G.alongBranching b.1) (fun e => S (k e).1)
              (G.choiceTail S L p s htail ν pe k) (G.choiceHead S L p s htail ν pe k)) v) ≫
          eqToHom (G.obj_vertexRow (G.alongBranching b.1) (fun e => S (k e).1) v) =
        ∑ l, (rootFactor Γ b v
            (Modular.netKernels L (fun q => decide (q = p)) (fun _ => s) B b)
            l (localConfig Γ b.1 c v) (fun d => (k (Γ.edge d)).junction) *
          weightRatio b c v l) • G.vertexCoupon b.2 hΓ σ (choiceLabel c k) v l := by
  classical
  obtain ⟨x₀, hx⟩ := exists_localConfig_eq_vertexState (T := T) b.2 hΓ c hc
  obtain ⟨hrv, hr⟩ := rootDart_spec b.2 hΓ v
  obtain ⟨⟨hA₀, hA₁, hA₂⟩, ⟨ht₀, ht₁, ht₂⟩, hA, hB, hR⟩ := G.legs_windows_mirror L p s htail
    (v := v) hr ho hbase (G.alongBranching b.1) (configLabel b.1 c)
  set d₀ := Γ.rot (Γ.rot (G.base v))
  set d₁ := Γ.rot (G.base v)
  set pt : WordLabel L → M × Bool := G.wordPoint s (G.alongBranching b.1) (configLabel b.1 c)
  have hptσ : ∀ a, pt (wordPartner a) = opposite (pt a) := G.wordPoint_partner s _ _
  have hptd : ∀ d, pt (Sum.inr (d, true)) = (_, _) := G.wordPoint_leg s b.2 _
  let wA : Bool → List (WordLabel L) := fun top => (loopSide L p d₀ false top).map Sum.inl
  let wB : Bool → List (WordLabel L) := fun top => (loopSide L p d₁ false top).map Sum.inl
  let wR : Bool → List (WordLabel L) := fun top => (loopSide L p (G.base v) false top).map Sum.inl
  have hw := map_wordPoint_cornerLabels (L := L) (p := p) G s (G.alongBranching b.1)
    (configLabel b.1 c) (rootDart b.2 hΓ v)
  -- the cups of the chords in the two sheets
  have hcups := fun top => exists_isCups_loopWord_mirror G ν pe L p s hcup
    (r := G.base v) (hbase ▸ hr) (hbase ▸ ho) (G.alongBranching b.1) (configLabel b.1 c) top
  choose g hg using hcups
  let w₀ := cornerLabels L p d₀
  let w₁ := cornerLabels L p d₁
  let w₂ := cornerLabels L p (G.base v)
  let tA := windowPair L p d₀
  let tB := windowPair L p d₁
  let tR := windowPair L p (G.base v)
  have hmi := labels_restPair_loopWord (L := L) (p := p) (G.base v)
  obtain ⟨F, κ, hF, hκ, hval⟩ := exists_passFirst_vertexBody_eq hθ S (pointCap θ S) hptσ
    involutive_wordPartner (rank := G.wordRank) (a := legTree L d₀) (b := legTree L d₁)
    (c := legTree L (G.base v)) (G.isSheeted_windowPair (G.base v)) (G.isSheeted_windowPair d₀)
    (G.isSheeted_windowPair d₁) (G.isMiddle_legTree d₀) (G.isMiddle_legTree d₁)
    (G.wordRank_cornerLabels d₀) (G.wordRank_cornerLabels d₁) (G.wordRank_cornerLabels (G.base v))
  obtain ⟨hC, hT, Λ, hfig, hpres⟩ := K.exists_vertexStack G hθ hK hplace s
    (G.alongBranching b.1) (configLabel b.1 c)
    (fun w => G.vertexCoupon b.2 hΓ σ (configLabel b.1 c) w (localConfig Γ b.1 c w))
    (WC := ((legTree L d₀).tensor (legTree L d₁)).tensor (legTree L (G.base v)))
    (W' := mirrorOutRow tR tA tB (legTree L d₀) (legTree L d₁) (legTree L (G.base v)))
    (hmi false).symm (hmi true).symm
    (by simp [LabelledLanes.labels, legDarts, d₀, d₁])
    (G.highWord_eq_labels_mirror pt ht₀ ht₁ ht₂).symm
    (by simp [legDarts, legWindow, d₀, d₁, ht₀, ht₁, ht₂, LabelledLanes.labels, labels_listTree,
      tR, tA, tB])
    (isCups_comp_wordWindow (hmi false) (hg false)) (isCups_comp_wordWindow (hmi true) (hg true))
    hF hκ
  refine ⟨_, ⟨Λ, hfig, fun hA' hB' => hpres hA' hB'⟩, fun k => ?_⟩
  -- the windows at the three legs
  obtain ⟨e₀, ea, ea', hea⟩ := G.exists_endMap_eq_rootEnd (wα := wA) (a₀ := Sum.inr (d₀, true))
    ν pe htail k ht₀ hA₀ hA (by rw [hptd, decide_eq_false (htail ▸ ht₀), hA₀])
  obtain ⟨e₁, eb, eb', heb⟩ := G.exists_endMap_eq_rootEnd (wα := wB) (a₀ := Sum.inr (d₁, true))
    ν pe htail k ht₁ hA₁ hB (by rw [hptd, decide_eq_false (htail ▸ ht₁), hA₁])
  obtain ⟨e₂, ec, ec', hec⟩ := G.exists_endMap_eq_legEnd (wα := wR)
    (a₀ := Sum.inr (G.base v, true)) ν pe htail k ht₂ hA₂ hR
    (by rw [hptd, decide_eq_true (htail ▸ ht₂), hA₂])
  have hrow : (S (k (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))).1)ᘁ ⊗
      ((S (k (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v)))).1)ᘁ ⊗
        S (k (Γ.edge (rootDart b.2 hΓ v))).1) =
      G.coupColour (G.alongBranching b.1) (fun e => S (choiceLabel c k e)) v :=
    (congrArg₂ (· ⊗ ·) ea' (congrArg₂ (· ⊗ ·) eb' ec')).trans
      (G.obj_vertexRow (G.alongBranching b.1) (fun e => S (k e).1) v)
  refine Eq.trans ?_ (mirrorVertexRow_eq_sum_rootFactor ν pe L (fun q => decide (q = p))
    (fun _ => s) G hΓ c k hθ hcup v hx ho (eqToHom hrow)
    (fun i => vertexBasis_eq_fusionCoupon G hΓ σ (choiceLabel c k) v hbase ho hrow i)
    hptσ (i := Sum.inl) (f := id) Sum.inl_injective Function.injective_id (fun _ => rfl)
    (chord := wordChord) (fun _ => rfl) (fun _ => rfl)
    (cup := pointCupAt θ S (G.wordPoint_chord s (G.alongBranching b.1) (configLabel b.1 c)))
    (fun _ _ => rfl)
    (w₀ := w₀) (w₁ := w₁) (w₂ := w₂) (la := Sum.inr (d₀, true)) (lb := Sum.inr (d₁, true))
    (lc := Sum.inr (G.base v, true))
    (by simpa [w₀, d₀, hbase, Modular.wordCorner] using hw 2)
    (by simpa [w₁, d₁, hbase, Modular.wordCorner] using hw 1)
    (by simpa [w₂, hbase, Modular.wordCorner] using hw 0)
    hA hB hR (m := fun top => loopWord L p (G.base v) top) (fun top => nodup_loopWord G v top)
    (fun top => map_inl_loopWord_mirror (G.base v) top)
    (fun top => (List.map_id _).trans (by rw [hbase]; exact loopWord_mirror b.2 hr ho top))
    (hg false) (hg true) (ea := eqToHom ea) (eb := eqToHom eb) (ec := eqToHom ec)
    (φ := G.vertexCoupon b.2 hΓ σ (configLabel b.1 c) v (localConfig Γ b.1 c v) ≫ eqToHom hC ≫
      (rowIso (labelRow (pointLabel S pt) _)).hom)
    (G.vertexCoupon_comp_rowIso_three hΓ hbase ho hx hC ea eb ec))
  rw [hval]
  refine stackValue_split ?_ ?_
  · exact congrArg₂ (fun x y => create (x ×ₘ y) _) (Category.assoc _ _ _) (Category.assoc _ _ _)
  refine (congrArg (· ≫ _) (rowTransport_trans _ _)).trans ?_
  exact G.rowTransport_comp_windowEnds _ e₀ e₁ e₂ _ hea heb hec hrow

end LatticeConjectures.Skein.ThickGraph
