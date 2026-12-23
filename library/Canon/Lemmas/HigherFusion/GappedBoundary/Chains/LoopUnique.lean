/-
Two categories of double loops at one object are braided equivalent.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.BraidedComparison
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.LoopFunctors
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.LoopHorizontal

/-!
# Uniqueness of the braided category of double loops

Let `c` and `c'` exhibit `B` and `B'` as categories of endomorphisms of the identity of an object
`x` of a complete fold Segal space.  The monoidal functor `B ⥤ B'` that carries the comparisons of
composition to one another also carries composition along `x` to composition along `x`: both
readings out of the pairs of columns differ by a monoidal isomorphism, which the unit laws make
the comparison of the functor.  So the functor is braided.

* `HigherFusion.exists_braided_of_loopComparisons`: the braided equivalence, with its comparison
  to the double loops.
-/

universe u v w v' w'

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}

section Cells

variable (X x) in
/-- The loop at a cell of a grid. -/
def cellArrow {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ b)
    (T : hoCat (gridSpace X x a b)) :
    hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) :=
  (hoCat.map (chainEdge (X.idHom x) g)).obj ((hoCat.map (gridColumn X x f)).obj T)

/-- A single edge of a column, read from the chain of grids. -/
theorem pushArrow_chainEdge_single {a : SimplexCategory} (f : ⦋1⦌ ⟶ a)
    (T : hoCat (gridSpace X x a ⦋1⦌)) :
    (pushArrow (chainEdge x f) (objMap_chainEdge_idChain x f)).obj
        ((edgeArrow (endChainSpace X x a) (idChain X x a) (𝟙 ⦋1⦌)).obj T) =
      cellArrow X x f (𝟙 ⦋1⦌) T :=
  (edgeArrow_obj_push (chainEdge x f) (objMap_chainEdge_idChain x f) (𝟙 ⦋1⦌) T).symm

/-- The cells of the image of a grid. -/
theorem cellArrow_gridMap {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b)
    {f : ⦋1⦌ ⟶ a'} {g : ⦋1⦌ ⟶ b'} {c : ⦋1⦌ ⟶ a} {d : ⦋1⦌ ⟶ b} (hc : f ≫ φ = c) (hd : g ≫ ψ = d)
    (T : hoCat (gridSpace X x a b)) :
    cellArrow X x c d T = cellArrow X x f g ((hoCat.map (gridMap X x φ ψ)).obj T) := by
  subst hc hd
  have h := congrArg (fun m => (hoCat.map m).obj T)
    (show gridColumn X x (f ≫ φ) ≫ chainEdge (X.idHom x) (g ≫ ψ) =
        gridMap X x φ ψ ≫ gridColumn X x f ≫ chainEdge (X.idHom x) g by
      rw [← Category.assoc (gridMap X x φ ψ), gridMap_comp_gridColumn, Category.assoc,
        endChainsMap_comp_chainEdge])
  simp only [hoCat.map_comp] at h
  exact h

/-- The pairs of columns of the grids two long along `x` are all pairs of loops. -/
theorem isEquivalence_columnArrows (hX : IsCompleteNFoldSegal X) :
    ((pushArrow (chainEdge x (SimplexCategory.δ (2 : Fin 3)))
        (objMap_chainEdge_idChain x _)).prod'
      (pushArrow (chainEdge x (SimplexCategory.δ (0 : Fin 3)))
        (objMap_chainEdge_idChain x _))).IsEquivalence := by
  have hAF := isEquivalence_columnPair hX x
  have := isEquivalence_map_endChainsOneToHom (X.idHom x)
  let A := ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (2 : Fin 3)))
  let F := ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (0 : Fin 3)))
  let G := hoCat.map (endChainsOneToHom (X.idHom x))
  have hG : (G.prod G).IsEquivalence :=
    (G.asEquivalence.prod G.asEquivalence).isEquivalence_functor
  have h : A.prod' F ⋙ G.prod G = hoCat.map (endChainsOneToHom (idChain X x ⦋2⦌)) ⋙
      (pushArrow (chainEdge x (SimplexCategory.δ (2 : Fin 3)))
        (objMap_chainEdge_idChain x _)).prod'
      (pushArrow (chainEdge x (SimplexCategory.δ (0 : Fin 3)))
        (objMap_chainEdge_idChain x _)) := by
    exact (congrArg₂ Functor.prod' (pushChain_comp_endChainsOneToHom _ _)
      (pushChain_comp_endChainsOneToHom _ _) :)
  have hc := @Functor.isEquivalence_trans _ _ _ _ _ _ (A.prod' F) (G.prod G) hAF hG
  rw [h] at hc
  exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ _ _
    (isEquivalence_map_endChainsOneToHom (idChain X x ⦋2⦌)) hc

/-- Every loop is a single cell. -/
theorem isEquivalence_cellSingle (hX : IsCompleteNFoldSegal X) :
    (hoCat.map (gridColumn X x (b := ⦋1⦌) (𝟙 ⦋1⦌)) ⋙
      hoCat.map (chainEdge (X.idHom x) (𝟙 ⦋1⦌))).IsEquivalence := by
  have : (hoCat.map (gridColumn X x (b := ⦋1⦌) (𝟙 ⦋1⦌))).IsEquivalence :=
    isEquivalence_column_one hX x
  have : (hoCat.map (chainEdge (X.idHom x) (𝟙 ⦋1⦌))).IsEquivalence :=
    isEquivalence_edgeSingle (X.idHom x)
  infer_instance

end Cells

section Generic

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B']
  {A : Type*} [Category A] {G : A ⥤ B} {G' : A ⥤ B'} {H : B ⥤ B'} (α : G ⋙ H ≅ G')
  (θ : ∀ a b, H.obj (a ⊗ b) ⟶ H.obj a ⊗ H.obj b)

/-- A square of comparisons, moved along equalities. -/
theorem comparison_transport {p q r p' q' r' : A} (ep : p' = p) (eq : q' = q) (er : r' = r)
    {η : G.obj p ⊗ G.obj q ⟶ G.obj r} {η' : G'.obj p ⊗ G'.obj q ⟶ G'.obj r}
    (h : θ (G.obj p) (G.obj q) ≫ (α.hom.app p ⊗ₘ α.hom.app q) ≫ η' =
      H.map η ≫ α.hom.app r)
    {ea : G.obj p' = G.obj p} {eb : G.obj q' = G.obj q} {ec : G.obj r = G.obj r'}
    {ea' : G'.obj p' = G'.obj p} {eb' : G'.obj q' = G'.obj q} {ec' : G'.obj r = G'.obj r'}
    {K : G.obj p' ⊗ G.obj q' ⟶ G.obj r'} {K' : G'.obj p' ⊗ G'.obj q' ⟶ G'.obj r'}
    (hK : K = (eqToHom ea ⊗ₘ eqToHom eb) ≫ η ≫ eqToHom ec)
    (hK' : K' = (eqToHom ea' ⊗ₘ eqToHom eb') ≫ η' ≫ eqToHom ec') :
    θ (G.obj p') (G.obj q') ≫ (α.hom.app p' ⊗ₘ α.hom.app q') ≫ K' =
      H.map K ≫ α.hom.app r' := by
  subst ep eq er hK hK'
  simpa using h

/-- A comparison of composition with the unit, as a comparison with the unit. -/
theorem comparison_unit_right
    (hn : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
      H.map (f ⊗ₘ g) ≫ θ a' b' = θ a b ≫ (H.map f ⊗ₘ H.map g))
    {a q : B} {a' q' : B'} (U : 𝟙_ B ≅ q) (U' : 𝟙_ B' ≅ q') (αa : H.obj a ≅ a')
    (αq : H.obj q ⟶ q') {K : a ⊗ q ⟶ a} {K' : a' ⊗ q' ⟶ a'}
    (e : (ρ_ a).hom = a ◁ U.hom ≫ K) (e' : (ρ_ a').hom = a' ◁ U'.hom ≫ K')
    (h : θ a q ≫ (αa.hom ⊗ₘ αq) ≫ K' = H.map K ≫ αa.hom) :
    θ a (𝟙_ B) ≫ H.obj a ◁ (H.map U.hom ≫ αq ≫ U'.inv) ≫ (ρ_ (H.obj a)).hom =
      H.map (ρ_ a).hom := by
  have hK : K' = a' ◁ U'.inv ≫ (ρ_ a').hom := by simp [e']
  have h₁ : H.map (a ◁ U.hom) ≫ θ a q = θ a (𝟙_ B) ≫ H.obj a ◁ H.map U.hom := by
    simpa using hn (𝟙 a) U.hom
  rw [hK] at h
  rw [← cancel_mono αa.hom, e, H.map_comp]
  simp only [Category.assoc]
  rw [← h, reassoc_of% h₁]
  simp only [tensorHom_def, whiskerLeft_comp, Category.assoc]
  rw [← rightUnitor_naturality]
  simp only [whisker_exchange_assoc]

/-- A comparison of composition with the unit, as a comparison with the unit. -/
theorem comparison_unit_left
    (hn : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
      H.map (f ⊗ₘ g) ≫ θ a' b' = θ a b ≫ (H.map f ⊗ₘ H.map g))
    {a q : B} {a' q' : B'} (U : 𝟙_ B ≅ q) (U' : 𝟙_ B' ≅ q') (αa : H.obj a ≅ a')
    (αq : H.obj q ⟶ q') {K : q ⊗ a ⟶ a} {K' : q' ⊗ a' ⟶ a'}
    (e : (λ_ a).hom = U.hom ▷ a ≫ K) (e' : (λ_ a').hom = U'.hom ▷ a' ≫ K')
    (h : θ q a ≫ (αq ⊗ₘ αa.hom) ≫ K' = H.map K ≫ αa.hom) :
    θ (𝟙_ B) a ≫ (H.map U.hom ≫ αq ≫ U'.inv) ▷ H.obj a ≫ (λ_ (H.obj a)).hom =
      H.map (λ_ a).hom := by
  have hK : K' = U'.inv ▷ a' ≫ (λ_ a').hom := by simp [e']
  have h₁ : H.map (U.hom ▷ a) ≫ θ q a = θ (𝟙_ B) a ≫ H.map U.hom ▷ H.obj a := by
    simpa using hn U.hom (𝟙 a)
  rw [hK] at h
  rw [← cancel_mono αa.hom, e, H.map_comp]
  simp only [Category.assoc]
  rw [← h, reassoc_of% h₁]
  simp only [tensorHom_def', comp_whiskerRight, Category.assoc]
  rw [← leftUnitor_naturality]
  simp only [← whisker_exchange_assoc]

/-- A comparison at the unit is that of a monoidal functor, once it is at two units. -/
theorem comparison_eq_delta_right [H.Monoidal]
    (hn : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
      H.map (f ⊗ₘ g) ≫ θ a' b' = θ a b ≫ (H.map f ⊗ₘ H.map g))
    (h₁ : θ (𝟙_ B) (𝟙_ B) = δ H (𝟙_ B) (𝟙_ B)) {w : H.obj (𝟙_ B) ⟶ 𝟙_ B'}
    (hw : ∀ b, ∃ b₀, Nonempty (b₀ ≅ b) ∧
      θ b₀ (𝟙_ B) ≫ H.obj b₀ ◁ w ≫ (ρ_ (H.obj b₀)).hom = H.map (ρ_ b₀).hom)
    (a : B) : θ a (𝟙_ B) = δ H a (𝟙_ B) := by
  have hb : ∀ b, θ b (𝟙_ B) ≫ H.obj b ◁ w ≫ (ρ_ (H.obj b)).hom = H.map (ρ_ b).hom := by
    intro b
    obtain ⟨b₀, ⟨e⟩, h⟩ := hw b
    have hn' : H.map (e.hom ▷ 𝟙_ B) ≫ θ b (𝟙_ B) =
        θ b₀ (𝟙_ B) ≫ H.map e.hom ▷ H.obj (𝟙_ B) := by simpa using hn e.hom (𝟙 (𝟙_ B))
    rw [← cancel_epi (H.map (e.hom ▷ 𝟙_ B)), reassoc_of% hn', ← whisker_exchange_assoc,
      rightUnitor_naturality, ← H.map_comp, rightUnitor_naturality, H.map_comp, ← h]
    simp only [Category.assoc]
  have hη : w = η H := by
    have h := (hb (𝟙_ B)).trans (Functor.OplaxMonoidal.right_unitality_hom H (𝟙_ B)).symm
    rw [h₁, cancel_epi, cancel_mono] at h
    replace h := congrArg (fun m => ε H ▷ H.obj (𝟙_ B) ≫ m) h
    simpa [← whisker_exchange, cancel_epi, cancel_mono] using h
  subst hη
  have h := (hb a).trans (Functor.OplaxMonoidal.right_unitality_hom H a).symm
  rwa [cancel_mono] at h

/-- A comparison at the unit is that of a monoidal functor, once it is at two units. -/
theorem comparison_eq_delta_left [H.Monoidal]
    (hn : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
      H.map (f ⊗ₘ g) ≫ θ a' b' = θ a b ≫ (H.map f ⊗ₘ H.map g))
    (h₁ : θ (𝟙_ B) (𝟙_ B) = δ H (𝟙_ B) (𝟙_ B)) {w : H.obj (𝟙_ B) ⟶ 𝟙_ B'}
    (hw : ∀ b, ∃ b₀, Nonempty (b₀ ≅ b) ∧
      θ (𝟙_ B) b₀ ≫ w ▷ H.obj b₀ ≫ (λ_ (H.obj b₀)).hom = H.map (λ_ b₀).hom)
    (a : B) : θ (𝟙_ B) a = δ H (𝟙_ B) a := by
  have hb : ∀ b, θ (𝟙_ B) b ≫ w ▷ H.obj b ≫ (λ_ (H.obj b)).hom = H.map (λ_ b).hom := by
    intro b
    obtain ⟨b₀, ⟨e⟩, h⟩ := hw b
    have hn' : H.map (𝟙_ B ◁ e.hom) ≫ θ (𝟙_ B) b =
        θ (𝟙_ B) b₀ ≫ H.obj (𝟙_ B) ◁ H.map e.hom := by simpa using hn (𝟙 (𝟙_ B)) e.hom
    rw [← cancel_epi (H.map (𝟙_ B ◁ e.hom)), reassoc_of% hn', whisker_exchange_assoc,
      leftUnitor_naturality, ← H.map_comp, leftUnitor_naturality, H.map_comp, ← h]
    simp only [Category.assoc]
  have hη : w = η H := by
    have h := (hb (𝟙_ B)).trans (Functor.OplaxMonoidal.left_unitality_hom H (𝟙_ B)).symm
    rw [h₁, cancel_epi, cancel_mono] at h
    replace h := congrArg (fun m => H.obj (𝟙_ B) ◁ ε H ≫ m) h
    simpa [whisker_exchange, cancel_epi, cancel_mono] using h
  subst hη
  have h := (hb a).trans (Functor.OplaxMonoidal.left_unitality_hom H a).symm
  rwa [cancel_mono] at h

/-- A comparison transported back along the equalities it was transported along. -/
theorem transport_inv {a b r a' b' r' : B} {ea : a' = a} {eb : b' = b} {er : r = r'}
    {K : a ⊗ b ⟶ r} {η : a' ⊗ b' ⟶ r'}
    (h : η = (eqToHom ea ⊗ₘ eqToHom eb) ≫ K ≫ eqToHom er) :
    K = (eqToHom ea.symm ⊗ₘ eqToHom eb.symm) ≫ η ≫ eqToHom er.symm := by
  subst ea eb er h; simp

/-- A comparison conjugated by the components at the two ends of a map. -/
theorem conjugate_eq {p q : A} (g : p ⟶ q) {U : 𝟙_ B ⟶ G.obj p} {V : 𝟙_ B ⟶ G.obj q}
    {U' : G'.obj p ⟶ 𝟙_ B'} {V' : G'.obj q ⟶ 𝟙_ B'} (h : U ≫ G.map g = V)
    (h' : G'.map g ≫ V' = U') :
    H.map U ≫ α.hom.app p ≫ U' = H.map V ≫ α.hom.app q ≫ V' := by
  rw [← h, ← h', H.map_comp, Category.assoc]
  exact (congrArg (H.map U ≫ ·) (α.hom.naturality_assoc g V')).symm

omit [MonoidalCategory B] in
/-- Images of identities can be removed from a comparison. -/
theorem strip_id {a b : B} {s a' b' r : B'} {t : s ⟶ H.obj a ⊗ H.obj b} {f : H.obj a ⟶ a'}
    {g : H.obj b ⟶ b'} {k : a' ⊗ b' ⟶ r} {m : s ⟶ r}
    (h : t ≫ ((H.map (𝟙 a) ≫ f) ⊗ₘ (H.map (𝟙 b) ≫ g)) ≫ k = m) :
    t ≫ (f ⊗ₘ g) ≫ k = m := by
  simpa using h

end Generic

section Readings

variable {m : ℕ} {Y Y' : NUpleSimplicialSpace.{u} (m + 2)} {y : Y.Obj} {y' : Y'.Obj}
  {C₀ : Type w} [Category.{v} C₀] [MonoidalCategory C₀]
  {C₁ : Type w'} [Category.{v'} C₁] [MonoidalCategory C₁]

/-- The comparison of a composite of maps of readings, at an arrow. -/
theorem readingApp_comp {C₂ : Type*} [Category C₂] [MonoidalCategory C₂]
    {R₀ : EndReading Y y C₀} {R₁ : EndReading Y y C₁} {R₂ : EndReading Y y C₂} {F : C₀ ⥤ C₁}
    {F' : C₁ ⥤ C₂} (γ : R₀.realize ⋙ F ≅ R₁.realize) (β : R₁.realize ⋙ F' ≅ R₂.realize)
    (p : hoCat (Y.homSpace y y)) :
    (readingApp R₀ R₂ (readingCompIso γ β) p).hom =
      F'.map (readingApp R₀ R₁ γ p).hom ≫ (readingApp R₁ R₂ β p).hom :=
  rfl

/-- The comparison of the first projection, at an arrow. -/
theorem readingApp_fst (R : EndReading Y y C₀) (R' : EndReading Y y C₁)
    (p : hoCat (Y.homSpace y y)) :
    (readingApp (R.prod R') R (readingFstIso R R') p).hom = 𝟙 (R.realize.obj p) :=
  rfl

/-- The comparison of the second projection, at an arrow. -/
theorem readingApp_snd (R : EndReading Y y C₀) (R' : EndReading Y y C₁)
    (p : hoCat (Y.homSpace y y)) :
    (readingApp (R.prod R') R' (readingSndIso R R') p).hom = 𝟙 (R'.realize.obj p) :=
  rfl

/-- A pulled-back comparison, at an arrow. -/
theorem readingApp_pull (g : Y ⟶ Y') (h : objMap g y = y') {R₀ : EndReading Y' y' C₀}
    {R : EndReading Y' y' C₁} {F : C₀ ⥤ C₁} (γ : R₀.realize ⋙ F ≅ R.realize)
    (p : hoCat (Y.homSpace y y)) :
    (readingApp (R₀.pull g h) (R.pull g h) (readingPullIso g h γ) p).hom =
      γ.hom.app ((pushArrow g h).obj p) :=
  rfl

end Readings

section Unique

variable {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B'] [BraidedCategory B']
  (c : GridComparisons X x B) (c' : GridComparisons X x B')

attribute [local instance] prodFstMonoidal prodSndMonoidal

variable {H : B ⥤ B'} [H.Monoidal] {α : c.realize ⋙ H ≅ c'.realize}

omit c c' in
/-- A monoidal comparison of a monoidal functor with the tensor product is that of the functor at
two units and respects the interchanges. -/
theorem comparison_of_monoidal
    (θ : tensor B ⋙ H ⟶
      (CategoryTheory.Prod.fst B B ⋙ H).prod' (CategoryTheory.Prod.snd B B ⋙ H) ⋙ tensor B')
    (hθ : NatTrans.IsMonoidal θ) :
    θ.app (𝟙_ B, 𝟙_ B) = δ H (𝟙_ B) (𝟙_ B) ∧
      ∀ a b a' b' : B, μ H (a ⊗ b) (a' ⊗ b') ≫ H.map (tensorμ a b a' b') ≫
          θ.app (a ⊗ a', b ⊗ b') =
        (θ.app (a, b) ⊗ₘ θ.app (a', b')) ≫ tensorμ (H.obj a) (H.obj b) (H.obj a') (H.obj b') ≫
          (μ H a a' ⊗ₘ μ H b b') := by
  let K := (CategoryTheory.Prod.fst B B ⋙ H).prod' (CategoryTheory.Prod.snd B B ⋙ H)
  have hε : ε K = Prod.mkHom (ε H) (ε H) := by
    ext <;> simp [K] <;> exact (congrArg (ε H ≫ ·) (H.map_id _)).trans (Category.comp_id _)
  have hμ : ∀ p q : B × B, μ K p q = Prod.mkHom (μ H p.1 q.1) (μ H p.2 q.2) := fun p q => by
    ext <;> simp [K] <;> exact (congrArg (μ H _ _ ≫ ·) (H.map_id _)).trans (Category.comp_id _)
  refine ⟨?_, fun a b a' b' => ?_⟩
  · have h := hθ.unit
    change ε (tensor B ⋙ H) ≫ θ.app (𝟙_ B, 𝟙_ B) = ε (K ⋙ tensor B') at h
    rw [comp_ε, comp_ε, tensor_ε, tensor_ε, hε, Category.assoc] at h
    change _ = (λ_ (𝟙_ B')).inv ≫ (ε H ⊗ₘ ε H) at h
    rw [← cancel_epi (H.map (λ_ (𝟙_ B)).inv), ← cancel_epi (ε H), h,
      ← reassoc_of% (left_unitality_inv H (𝟙_ B)), Functor.Monoidal.μ_δ, Category.comp_id,
      tensorHom_def', leftUnitor_inv_naturality_assoc]
  · have h := hθ.tensor (a, b) (a', b')
    change μ (tensor B ⋙ H) (a, b) (a', b') ≫ θ.app (a ⊗ a', b ⊗ b') =
      (θ.app (a, b) ⊗ₘ θ.app (a', b')) ≫ μ (K ⋙ tensor B') (a, b) (a', b') at h
    rw [comp_μ, comp_μ, tensor_μ, tensor_μ, hμ, Category.assoc] at h
    exact h

/-- The comparison of composition along `x` on chains of one, unfolded. -/
theorem horizontalApp_hom (T : hoCat (gridSpace X x ⦋1 + 1⦌ ⦋1⦌)) :
    (horizontalApp c T).hom =
      (eqToHom (edgeReading_obj_single c _ T) ⊗ₘ eqToHom (edgeReading_obj_single c _ T)) ≫
        (c.horizontalIso.app T).hom ≫ eqToHom (edgeReading_obj_single c _ T).symm :=
  by simp only [horizontalApp, Iso.trans_hom, MonoidalCategory.tensorIso_hom, eqToIso.hom]

omit [H.Monoidal] in
/-- A square of comparisons at three loops equal to the cells of a grid is the square at the
cells. -/
theorem comparison_at_cells (θ : ∀ a b, H.obj (a ⊗ b) ⟶ H.obj a ⊗ H.obj b)
    (W : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌))
    {p q r : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x))}
    (tp : p = cellArrow X x (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌) W)
    (tq : q = cellArrow X x (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) W)
    (tr : r = cellArrow X x (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) W)
    {η : c.realize.obj p ⊗ c.realize.obj q ⟶ c.realize.obj r}
    {η' : c'.realize.obj p ⊗ c'.realize.obj q ⟶ c'.realize.obj r}
    (h : θ (c.realize.obj p) (c.realize.obj q) ≫ (α.hom.app p ⊗ₘ α.hom.app q) ≫ η' =
      H.map η ≫ α.hom.app r)
    (hK : (c.horizontalIso.app W).hom = (eqToHom (congrArg c.realize.obj tp.symm) ⊗ₘ
      eqToHom (congrArg c.realize.obj tq.symm)) ≫ η ≫ eqToHom (congrArg c.realize.obj tr))
    (hK' : (c'.horizontalIso.app W).hom = (eqToHom (congrArg c'.realize.obj tp.symm) ⊗ₘ
      eqToHom (congrArg c'.realize.obj tq.symm)) ≫ η' ≫ eqToHom (congrArg c'.realize.obj tr)) :
    θ (c.realize.obj (cellArrow X x (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌) W))
        (c.realize.obj (cellArrow X x (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) W)) ≫
      (α.hom.app (cellArrow X x (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌) W) ⊗ₘ
        α.hom.app (cellArrow X x (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) W)) ≫
          (c'.horizontalIso.app W).hom =
      H.map (c.horizontalIso.app W).hom ≫
        α.hom.app (cellArrow X x (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) W) :=
  comparison_transport α θ tp.symm tq.symm tr.symm h hK hK'

/-- **Composition along `x` is carried to composition along `x`**, up to a natural monoidal
comparison of the functor with the tensor product. -/
theorem exists_horizontal_comparison (hX : IsCompleteNFoldSegal X)
    (hH : IsReadingMap c.toEndComparisons.toReading c'.toEndComparisons.toReading H α) :
    ∃ θ : ∀ a b, H.obj (a ⊗ b) ⟶ H.obj a ⊗ H.obj b,
      (∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
        H.map (f ⊗ₘ g) ≫ θ a' b' = θ a b ≫ (H.map f ⊗ₘ H.map g)) ∧
      θ (𝟙_ B) (𝟙_ B) = δ H (𝟙_ B) (𝟙_ B) ∧
      (∀ a b a' b' : B, μ H (a ⊗ b) (a' ⊗ b') ≫ H.map (tensorμ a b a' b') ≫
          θ (a ⊗ a') (b ⊗ b') =
        (θ a b ⊗ₘ θ a' b') ≫ tensorμ (H.obj a) (H.obj b) (H.obj a') (H.obj b') ≫
          (μ H a a' ⊗ₘ μ H b b')) ∧
      ∀ W : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌),
        θ (c.realize.obj (cellArrow X x (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌) W))
            (c.realize.obj (cellArrow X x (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) W)) ≫
          (α.hom.app (cellArrow X x (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌) W) ⊗ₘ
            α.hom.app (cellArrow X x (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) W)) ≫
              (c'.horizontalIso.app W).hom =
          H.map (c.horizontalIso.app W).hom ≫
            α.hom.app (cellArrow X x (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) W) := by
  have hS : IsSegalChains (endChainSpace X x ⦋1 + 1⦌) (idChain X x ⦋1 + 1⦌) :=
    isSegalChains _ (isCompleteNFoldSegal_endChainSpace hX x 2)
  have hcol := isEquivalence_columnArrows (x := x) hX
  let P := (edgeReading c (SimplexCategory.δ (2 : Fin 3))).prod
    (edgeReading c (SimplexCategory.δ (0 : Fin 3)))
  have : (c.realize.prod c.realize).IsEquivalence :=
    have := c.isEquivalence
    (c.realize.asEquivalence.prod c.realize.asEquivalence).isEquivalence_functor
  have : P.realize.IsEquivalence :=
    (inferInstance : ((pushArrow (chainEdge x (SimplexCategory.δ (2 : Fin 3)))
        (objMap_chainEdge_idChain x _)).prod'
      (pushArrow (chainEdge x (SimplexCategory.δ (0 : Fin 3)))
        (objMap_chainEdge_idChain x _)) ⋙ c.realize.prod c.realize).IsEquivalence)
  let K : B × B ⥤ B' × B' :=
    (CategoryTheory.Prod.fst B B ⋙ H).prod' (CategoryTheory.Prod.snd B B ⋙ H)
  have h₁ := (isReadingMap_horizontal c).comp
    (hH.pull (chainEdge x (SimplexCategory.δ (1 : Fin 3))) (objMap_chainEdge_idChain x _))
  have h₂ := (((IsReadingMap.fst _ _).comp
      (hH.pull (chainEdge x (SimplexCategory.δ (2 : Fin 3))) (objMap_chainEdge_idChain x _))).prod'
    ((IsReadingMap.snd _ _).comp
      (hH.pull (chainEdge x (SimplexCategory.δ (0 : Fin 3))) (objMap_chainEdge_idChain x _)))).comp
    (isReadingMap_horizontal c')
  let γ := readingCompIso (R₀ := P) (horizontalReadingIso c)
    (readingPullIso (R₀ := c.toEndComparisons.toReading) (R := c'.toEndComparisons.toReading)
      (chainEdge x (SimplexCategory.δ (1 : Fin 3))) (objMap_chainEdge_idChain x _) α)
  let β := readingCompIso (R₀ := P) (readingPairIso
      (readingCompIso (readingFstIso _ _) (readingPullIso (R₀ := c.toEndComparisons.toReading)
        (R := c'.toEndComparisons.toReading) (chainEdge x (SimplexCategory.δ (2 : Fin 3)))
        (objMap_chainEdge_idChain x _) α))
      (readingCompIso (readingSndIso _ _) (readingPullIso (R₀ := c.toEndComparisons.toReading)
        (R := c'.toEndComparisons.toReading) (chainEdge x (SimplexCategory.δ (0 : Fin 3)))
        (objMap_chainEdge_idChain x _) α)))
    (horizontalReadingIso c')
  obtain ⟨θ₀, hmon, happ⟩ : ∃ θ₀ : tensor B ⋙ H ⟶ K ⋙ tensor B', NatTrans.IsMonoidal θ₀ ∧
      ∀ p, θ₀.app (P.realize.obj p) ≫ (readingApp _ _ β p).hom = (readingApp _ _ γ p).hom :=
    ⟨_, isMonoidal_readingMapIso (R₀ := P) hS h₁ h₂, fun p => readingMapIso_app (α := γ) p⟩
  obtain ⟨h₀, ht⟩ := comparison_of_monoidal θ₀ hmon
  refine ⟨fun a b => θ₀.app (a, b), fun {a a' b b'} f g => θ₀.naturality (Prod.mkHom f g),
    h₀, ht, fun W => ?_⟩
  have e := happ ((edgeArrow (endChainSpace X x ⦋1 + 1⦌) (idChain X x ⦋1 + 1⦌) (𝟙 ⦋1⦌)).obj W)
  simp only [P, β, γ, readingApp_comp, readingApp_readingPairIso, readingApp_horizontal_single,
    readingApp_fst, readingApp_snd] at e
  let W' : hoCat (endChainSpace (endChainSpace X x ⦋1 + 1⦌) (idChain X x ⦋1 + 1⦌) ⦋1⦌) := W
  let A (i : Fin 3) := (pushArrow (chainEdge x (SimplexCategory.δ i))
    (objMap_chainEdge_idChain x _)).obj
      ((edgeArrow (endChainSpace X x ⦋1 + 1⦌) (idChain X x ⦋1 + 1⦌) (𝟙 ⦋1⦌)).obj W')
  change θ₀.app (c.realize.obj (A 2), c.realize.obj (A 0)) ≫
      ((H.map (𝟙 (c.realize.obj (A 2))) ≫ α.hom.app (A 2)) ⊗ₘ
        (H.map (𝟙 (c.realize.obj (A 0))) ≫ α.hom.app (A 0))) ≫ (horizontalApp c' W).hom =
    H.map (horizontalApp c W).hom ≫ α.hom.app (A 1) at e
  replace e := strip_id e
  have t0 : A 0 = cellArrow X x (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) W :=
      pushArrow_chainEdge_single _ W
  have t2 : A 2 = cellArrow X x (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌) W :=
    pushArrow_chainEdge_single _ W
  have t1 : A 1 = cellArrow X x (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) W :=
    pushArrow_chainEdge_single _ W
  let η : c.realize.obj (A 2) ⊗ c.realize.obj (A 0) ⟶ c.realize.obj (A 1) :=
    (horizontalApp c W').hom
  let η' : c'.realize.obj (A 2) ⊗ c'.realize.obj (A 0) ⟶ c'.realize.obj (A 1) :=
    (horizontalApp c' W').hom
  let K₂ : c.realize.obj (cellArrow X x (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌) W) ⊗
      c.realize.obj (cellArrow X x (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) W) ⟶
        c.realize.obj (cellArrow X x (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) W) :=
    (c.horizontalIso.app W).hom
  have hK : K₂ = (eqToHom (congrArg c.realize.obj t2.symm) ⊗ₘ
      eqToHom (congrArg c.realize.obj t0.symm)) ≫ η ≫ eqToHom (congrArg c.realize.obj t1) := by
    exact transport_inv (η := η) (K := K₂) (horizontalApp_hom c W)
  have e' : θ₀.app (c.realize.obj (A 2), c.realize.obj (A 0)) ≫
      (α.hom.app (A 2) ⊗ₘ α.hom.app (A 0)) ≫ η' = H.map η ≫ α.hom.app (A 1) := e
  have hK' : (show c'.realize.obj (cellArrow X x (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌) W) ⊗
        c'.realize.obj (cellArrow X x (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) W) ⟶
          c'.realize.obj (cellArrow X x (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) W) from
        (c'.horizontalIso.app W).hom) = (eqToHom (congrArg c'.realize.obj t2.symm) ⊗ₘ
      eqToHom (congrArg c'.realize.obj t0.symm)) ≫ η' ≫ eqToHom (congrArg c'.realize.obj t1) :=
    transport_inv (η := η') (horizontalApp_hom c' W)
  exact comparison_at_cells c c' (fun a b => θ₀.app (a, b)) W t2 t0 t1 e' hK hK'

/-- The unit along `x` and the right unit law of composition along `x`, on cells. -/
theorem horizontalRightUnitor_cell (T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌)) :
    let W := (hoCat.map (gridMap X x (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T
    let Z := (hoCat.map (gridMap X x (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T
    ∃ (ea : cellArrow X x (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) T =
        cellArrow X x (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌) W)
      (eq : cellArrow X x (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌) Z =
        cellArrow X x (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) W)
      (er : cellArrow X x (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) W =
        cellArrow X x (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) T),
      (ρ_ (c.realize.obj (cellArrow X x (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) T))).hom =
        _ ◁ (c.horizontalUnitIso.app Z).hom ≫
          (eqToHom (congrArg c.realize.obj ea) ⊗ₘ eqToHom (congrArg c.realize.obj eq)) ≫
            (c.horizontalIso.app W).hom ≫ eqToHom (congrArg c.realize.obj er) := by
  intro W Z
  have ea := cellArrow_gridMap (X := X) (x := x) (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋1⦌)
    (f := SimplexCategory.δ (2 : Fin 3)) (c := 𝟙 ⦋1⦌) (by ext i; fin_cases i <;> rfl)
    (Category.id_comp (𝟙 ⦋1⦌)) T
  have er := cellArrow_gridMap (X := X) (x := x) (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋1⦌)
    (f := SimplexCategory.δ (1 : Fin 3)) (c := 𝟙 ⦋1⦌) (by ext i; fin_cases i <;> rfl)
    (Category.id_comp (𝟙 ⦋1⦌)) T
  have eq := (cellArrow_gridMap (X := X) (x := x) (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌)
      (f := SimplexCategory.σ (0 : Fin 1)) rfl (Category.id_comp (𝟙 ⦋1⦌)) T).symm.trans
    (cellArrow_gridMap (X := X) (x := x) (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋1⦌)
      (f := SimplexCategory.δ (0 : Fin 3)) (by ext i; fin_cases i <;> rfl)
      (Category.id_comp (𝟙 ⦋1⦌)) T)
  refine ⟨ea, eq, er.symm, (c.horizontalRightUnitor_eq T).trans ?_⟩
  simp only [horizontalIsoAt, cellCompIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.tensorIso_hom, eqToIso.hom, eqToIso.inv, Category.assoc,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, eqToHom_trans]
  rfl

/-- The unit along `x` and the left unit law of composition along `x`, on cells. -/
theorem horizontalLeftUnitor_cell (T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌)) :
    let W := (hoCat.map (gridMap X x (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T
    let Z := (hoCat.map (gridMap X x (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T
    ∃ (eq : cellArrow X x (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌) Z =
        cellArrow X x (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌) W)
      (ea : cellArrow X x (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) T =
        cellArrow X x (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) W)
      (er : cellArrow X x (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) W =
        cellArrow X x (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) T),
      (λ_ (c.realize.obj (cellArrow X x (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) T))).hom =
        (c.horizontalUnitIso.app Z).hom ▷ _ ≫
          (eqToHom (congrArg c.realize.obj eq) ⊗ₘ eqToHom (congrArg c.realize.obj ea)) ≫
            (c.horizontalIso.app W).hom ≫ eqToHom (congrArg c.realize.obj er) := by
  intro W Z
  have ea := cellArrow_gridMap (X := X) (x := x) (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌)
    (f := SimplexCategory.δ (0 : Fin 3)) (c := 𝟙 ⦋1⦌) (by ext i; fin_cases i <;> rfl)
    (Category.id_comp (𝟙 ⦋1⦌)) T
  have er := cellArrow_gridMap (X := X) (x := x) (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌)
    (f := SimplexCategory.δ (1 : Fin 3)) (c := 𝟙 ⦋1⦌) (by ext i; fin_cases i <;> rfl)
    (Category.id_comp (𝟙 ⦋1⦌)) T
  have eq := (cellArrow_gridMap (X := X) (x := x) (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌)
      (f := SimplexCategory.σ (0 : Fin 1)) rfl (Category.id_comp (𝟙 ⦋1⦌)) T).symm.trans
    (cellArrow_gridMap (X := X) (x := x) (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌)
      (f := SimplexCategory.δ (2 : Fin 3)) (by ext i; fin_cases i <;> rfl)
      (Category.id_comp (𝟙 ⦋1⦌)) T)
  refine ⟨eq, ea, er.symm, (c.horizontalLeftUnitor_eq T).trans ?_⟩
  simp only [horizontalIsoAt, cellCompIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.tensorIso_hom, eqToIso.hom, eqToIso.inv, Category.assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, eqToHom_trans]
  rfl

end Unique

section Main

variable {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B'] [BraidedCategory B']
  (c : GridComparisons X x B) (c' : GridComparisons X x B')

/-- **Two categories of double loops at one object are braided equivalent**, compatibly with
their comparisons to the double loops. -/
theorem exists_braided_of_loopComparisons (hX : IsCompleteNFoldSegal X) :
    ∃ (H : B ⥤ B') (_ : H.Braided), H.IsEquivalence ∧ Nonempty (c.realize ⋙ H ≅ c'.realize) := by
  let R₀ := c.toEndComparisons.toReading
  let R := c'.toEndComparisons.toReading
  have hS : IsSegalChains (X.homSpace x x) (X.idHom x) :=
    isSegalChains _ (PairEquivalence.isCompleteNFoldSegal_homSpace hX x x)
  have : R₀.realize.IsEquivalence := c.isEquivalence
  have := c'.isEquivalence
  let H := EndReading.functor R₀ R
  let _ : H.Monoidal := EndReading.functorMonoidal R₀ R hS
  have : c.realize.IsEquivalence := c.isEquivalence
  have hHe : H.IsEquivalence :=
    inferInstanceAs (c.realize.inv ⋙ c'.realize).IsEquivalence
  let α : c.realize ⋙ H ≅ c'.realize := EndReading.functorIso R₀ R
  obtain ⟨θ, hn, h₁, ht, hW⟩ := exists_horizontal_comparison c c' hX (H := H) (α := α)
    (EndReading.isReadingMap_functor R₀ R hS)
  let u (Z : hoCat (gridSpace X x ⦋0⦌ ⦋1⦌)) : H.obj (𝟙_ B) ⟶ 𝟙_ B' :=
    H.map (c.horizontalUnitIso.app Z).hom ≫
      α.hom.app (cellArrow X x (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌) Z) ≫
        (c'.horizontalUnitIso.app Z).inv
  have hu : ∀ Z Z', u Z = u Z' := fun Z Z' => by
    obtain ⟨f⟩ : Nonempty (Z ⟶ Z') :=
      (unique_hom_rowZero hX x Z Z').map fun e => e.default
    exact conjugate_eq α _ ((c.horizontalUnitIso.hom.naturality f).symm.trans (Category.id_comp _))
      ((c'.horizontalUnitIso.inv.naturality f).trans (Category.comp_id _))
  have hsurj : ∀ b : B, ∃ T, Nonempty (c.realize.obj (cellArrow X x (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) T) ≅ b) :=
    fun b => by
      have := isEquivalence_cellSingle (x := x) hX
      have := c.isEquivalence
      exact ⟨_, ⟨((hoCat.map (gridColumn X x (b := ⦋1⦌) (𝟙 ⦋1⦌)) ⋙
        hoCat.map (chainEdge (X.idHom x) (𝟙 ⦋1⦌))) ⋙ c.realize).objObjPreimageIso b⟩⟩
  obtain ⟨T₀, -⟩ := hsurj (𝟙_ B)
  have hr : ∀ a, θ a (𝟙_ B) = δ H a (𝟙_ B) := by
    refine comparison_eq_delta_right θ hn h₁
      (w := u ((hoCat.map (gridMap X x (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T₀))
      fun b => ?_
    obtain ⟨T, hT⟩ := hsurj b
    refine ⟨_, hT, ?_⟩
    rw [hu _ ((hoCat.map (gridMap X x (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T)]
    obtain ⟨ea, eq, er, e⟩ := horizontalRightUnitor_cell c T
    obtain ⟨ea', eq', er', e'⟩ := horizontalRightUnitor_cell c' T
    exact comparison_unit_right θ hn _ _ (α.app _) _ e e'
      (comparison_transport α θ ea eq er.symm (hW _) rfl rfl)
  have hl : ∀ a, θ (𝟙_ B) a = δ H (𝟙_ B) a := by
    refine comparison_eq_delta_left θ hn h₁
      (w := u ((hoCat.map (gridMap X x (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T₀))
      fun b => ?_
    obtain ⟨T, hT⟩ := hsurj b
    refine ⟨_, hT, ?_⟩
    rw [hu _ ((hoCat.map (gridMap X x (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T)]
    obtain ⟨eq, ea, er, e⟩ := horizontalLeftUnitor_cell c T
    obtain ⟨eq', ea', er', e'⟩ := horizontalLeftUnitor_cell c' T
    exact comparison_unit_left θ hn _ _ (α.app _) _ e e'
      (comparison_transport α θ eq ea er.symm (hW _) rfl rfl)
  exact ⟨H, { toMonoidal := inferInstance
              braided := fun b d => map_braiding_of_interchange H θ hn hr hl ht b d }, hHe, ⟨α⟩⟩

end Main

end HigherFusion
