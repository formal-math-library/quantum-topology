/-
Images of half-braidings along the second factor of a composite.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageFirstFactor
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PairComposite

/-!
# Images along the second factor of a composite

Let `J` and `H` be composable monoidal homomorphisms, of which `J` is an equivalence of
2-categories. If a half-braiding has an image along `J` and another one along `J` followed by `H`,
then the latter is the image of the former along `H`. The same holds for odd pairs.

* `FurtherProofs.EmergentFermions.BraidingCells.ImageData.exists_of_comp`
* `FurtherProofs.EmergentFermions.OddCells.IsImage.of_comp_right`
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open SymBicatComp (compMonoidal)

/-- A commuting pair of a pasting whose second square commutes splits at the middle leg. -/
theorem FarTopology.Fusion.LegsComm.of_pasteNat_right {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {a b c a' b' c' : B} {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} {u u₂ : a ⟶ a'}
    {v v₂ : b ⟶ b'} {w w₂ : c ⟶ c'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂}
    {n' : v ≫ y' ≅ y ≫ w} {m' : v₂ ≫ y' ≅ y ≫ w₂} (hy : Bicategory.IsEquivalence y') {r : u ⟶ u₂}
    {s : v ⟶ v₂} {t : w ⟶ w₂}
    (h : LegsComm (Bicategory.pasteNat n n') (Bicategory.pasteNat m m') r t)
    (h' : LegsComm n' m' s t) : LegsComm n m r s := by
  unfold LegsComm at h h' ⊢
  refine hy.whiskerRight_injective ?_
  simp only [Bicategory.pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at h
  rw [associator_inv_naturality_left_assoc, cancel_epi, comp_whiskerLeft] at h
  simp only [Iso.inv_hom_id_assoc] at h
  rw [← whiskerLeft_comp_assoc, ← h', whiskerLeft_comp_assoc] at h
  rw [comp_whiskerRight, comp_whiskerRight, ← cancel_mono (α_ x v₂ y').hom,
    ← cancel_mono (x ◁ m'.hom), ← cancel_mono (α_ x y w₂).inv]
  simpa using h

/-- Cells over cells along a composite and along its first factor lie over one another along the
second factor. -/
theorem CategoryTheory.Pseudofunctor.OverCell.of_composite_right {A : Type u₁}
    [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B] {D : Type u₃}
    [Bicategory.{w₃, v₃} D] {F : A ⥤ᵖ B} {G : B ⥤ᵖ D} {P P' : D} {Q Q' : B} {X Y : A}
    {e₁ : P ⟶ G.obj Q} {e₁' : P' ⟶ G.obj Q'} {e₂ : Q ⟶ F.obj X} {e₂' : Q' ⟶ F.obj Y}
    {e : P ⟶ (F.comp G).obj X} {e' : P' ⟶ (F.comp G).obj Y} {ε : e₁ ≫ G.map e₂ ≅ e}
    {ε' : e₁' ≫ G.map e₂' ≅ e'} {u v : P ⟶ P'} {u₁ v₁ : Q ⟶ Q'} {p q : X ⟶ Y}
    {N₁ : u ≫ e₁' ≅ e₁ ≫ G.map u₁} {N₂ : u₁ ≫ e₂' ≅ e₂ ≫ F.map p}
    {N : u ≫ e' ≅ e ≫ (F.comp G).map p} {M₁ : v ≫ e₁' ≅ e₁ ≫ G.map v₁}
    {M₂ : v₁ ≫ e₂' ≅ e₂ ≫ F.map q} {M : v ≫ e' ≅ e ≫ (F.comp G).map q}
    (he : Bicategory.IsEquivalence e₂') {t : u ⟶ v} {t₁ : u₁ ⟶ v₁} {s : p ⟶ q}
    (hN : SquareComm (Bicategory.pasteNat N₁ (G.mapSquare N₂)) N ε.hom ε'.hom)
    (hM : SquareComm (Bicategory.pasteNat M₁ (G.mapSquare M₂)) M ε.hom ε'.hom)
    (h₂ : F.OverCell N₂ M₂ t₁ s) (h : (F.comp G).OverCell N M t s) : G.OverCell N₁ M₁ t t₁ :=
  FarTopology.Fusion.LegsComm.of_pasteNat_right
    (SymBicatGeneral.isEquivalence_pseudofunctor_map G he)
    (LegsComm.congr_ends ε.symm ε'.symm (SquareComm.inv ε ε' hN) (SquareComm.inv ε ε' hM) h)
    (G.mapSquare_legsComm h₂)

namespace FurtherProofs.EmergentFermions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {S₀ : TensorAssociator A} {S : TensorAssociator B}
  {S' : TensorAssociator D} {U₀ : TensorUnit S₀} {U : TensorUnit S} {U' : TensorUnit S'}
  {J : MonoidalHomomorphismData U₀ U} {H : MonoidalHomomorphismData U U'}

section Factors

variable {a : B} {b : A} {z : D} {Y : BraidingCells S₀ b} {X : BraidingCells S a}
  {Z : BraidingCells S' z} {e : z ⟶ H.obj a} {f : a ⟶ J.obj b} {g : z ⟶ (compMonoidal J H).obj b}
  {sX : BraidSquares H e X.app Z.app} {sY : BraidSquares (compMonoidal J H) g Y.app Z.app}
  {sJ : BraidSquares J f Y.app X.app} {ε : e ≫ H.map f ≅ g} {u u' : D} {w w' : B} {x x' : A}
  {i : u ⟶ H.obj w} {i' : u' ⟶ H.obj w'} {j : w ⟶ J.obj x} {j' : w' ⟶ J.obj x'}
  {k : u ⟶ (compMonoidal J H).obj x} {k' : u' ⟶ (compMonoidal J H).obj x'} {s : i ≫ H.map j ≅ k}
  {s' : i' ≫ H.map j' ≅ k'}

/-- The naturality squares lie over one another along second factors. -/
theorem IsFactor.natural_right (hf : Bicategory.IsEquivalence f)
    (hJ : SquaresNatural sJ Y.squares X.squares) (hY : SquaresNatural sY Y.squares Z.squares)
    (hj : Bicategory.IsEquivalence j) (hj' : Bicategory.IsEquivalence j')
    (hk : Bicategory.IsEquivalence k) (hm : IsFactor sX sY ε s (sJ j))
    (hm' : IsFactor sX sY ε s' (sJ j')) {p : u ⟶ u'} {q : w ⟶ w'} {r : x ⟶ x'}
    (n : p ≫ i' ≅ i ≫ H.map q) (n' : q ≫ j' ≅ j ≫ J.map r) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver e) n) (sX i'))
      (H.toPseudofunctor.compOver (sX i) (H.tensorSquare n (H.toPseudofunctor.idOver e)))
      (Z.squares p).hom (X.squares q).hom := by
  have hn := conjSquare_squareComm (pasteNat n (H.toPseudofunctor.mapSquare n')) s s'
  exact .of_composite_right (isEquivalence_tensorEnd hj' hf)
    (Pseudofunctor.compOver_composite
      (compTensorSquare (Pseudofunctor.idOver_composite ε) hn) hm')
    (Pseudofunctor.compOver_composite hm
      (compTensorSquare hn (Pseudofunctor.idOver_composite ε)))
    (hJ j j' hj n') (hY k k' hk _)

/-- The monoidality cells lie over one another along second factors. -/
theorem IsFactor.monoidal_right (hf : Bicategory.IsEquivalence f)
    (hJ : SquaresMonoidal sJ Y.monoidality X.monoidality)
    (hY : SquaresMonoidal sY Y.monoidality Z.monoidality) (hj : Bicategory.IsEquivalence j)
    (hj' : Bicategory.IsEquivalence j') (hk : Bicategory.IsEquivalence k)
    (hk' : Bicategory.IsEquivalence k') (hm : IsFactor sX sY ε s (sJ j))
    (hm' : IsFactor sX sY ε s' (sJ j'))
    (hm'' : IsFactor sX sY ε (compTensorEnd s s') (sJ (J.tensorEnd j j'))) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquareAt e i i')
        (H.toPseudofunctor.compOver (sX (H.tensorEnd i i')) (H.ωSquareAt i i' e)))
      (H.toPseudofunctor.compOver (H.tensorSquare (sX i) (H.toPseudofunctor.idOver i'))
        (H.toPseudofunctor.compOver (H.ωSquareAt i e i')
          (H.tensorSquare (H.toPseudofunctor.idOver i) (sX i'))))
      (Z.monoidality u u').hom (X.monoidality w w').hom :=
  .of_composite_right (isEquivalence_tensorEnd hj (isEquivalence_tensorEnd hj' hf))
    (Pseudofunctor.compOver_composite (compωSquareAt J H ε s s')
      (Pseudofunctor.compOver_composite hm'' (compωSquareAt J H s s' ε)))
    (Pseudofunctor.compOver_composite (compTensorSquare hm (Pseudofunctor.idOver_composite s'))
      (Pseudofunctor.compOver_composite (compωSquareAt J H s ε s')
        (compTensorSquare (Pseudofunctor.idOver_composite s) hm')))
    (hJ j j' hj hj') (hY k k' hk hk')

/-- The first factor of a square does not depend on the second one. -/
theorem IsFactor.congr_right [∀ a b : A, (J.toPseudofunctor.mapFunctor a b).IsEquivalence]
    (hX : SquaresNatural sX X.squares Z.squares) (hJ : SquaresNatural sJ Y.squares X.squares)
    (hY : SquaresNatural sY Y.squares Z.squares) {j' : w ⟶ J.obj x'}
    {k' : u ⟶ (compMonoidal J H).obj x'} (s' : i ≫ H.map j' ≅ k') (hi : Bicategory.IsEquivalence i)
    (hj : Bicategory.IsEquivalence j) (hk : Bicategory.IsEquivalence k)
    (hm : IsFactor sX sY ε s (sJ j)) : IsFactor sX sY ε s' (sJ j') := by
  obtain ⟨r, ⟨n'⟩⟩ := J.toPseudofunctor.exists_over hj (𝟙 w) j'
  have hn := conjSquare_squareComm
    (pasteNat (H.toPseudofunctor.idOver i) (H.toPseudofunctor.mapSquare n')) s s'
  have h := (Pseudofunctor.OverCell.composite_squareComm_iff
    (hX i i hi (H.toPseudofunctor.idOver i)) (hJ j j' hj n') (hY k k' hk (conjSquare _ s s'))).2
      (Pseudofunctor.compOver_composite hm
        (compTensorSquare hn (Pseudofunctor.idOver_composite ε)))
  exact Pseudofunctor.of_compOver_composite
    (SymBicatGeneral.isEquivalence_tensorHom S' (IsEquivalence.id z) (IsEquivalence.id u))
    (compTensorSquare (Pseudofunctor.idOver_composite ε) hn) h

end Factors

variable (hJ : ∀ b : B, ∃ (a : A) (i : b ⟶ J.obj a), Bicategory.IsEquivalence i)

include hJ

/-- **The second factor of an image along a composite.** -/
theorem BraidingCells.ImageData.exists_of_comp
    [∀ a b : A, (J.toPseudofunctor.mapFunctor a b).IsEquivalence] {a : B} {b : A} {z : D}
    {Y : BraidingCells S₀ b} {X : BraidingCells S a} {Z : BraidingCells S' z}
    (E : Y.ImageData J X) (E' : Y.ImageData (compMonoidal J H) Z) :
    ∃ (F : X.ImageData H Z) (ε : F.hom ≫ H.map E.hom ≅ E'.hom), ∀ ⦃u : D⦄ ⦃w : B⦄ ⦃x : A⦄
      (i : u ⟶ H.obj w) (j : w ⟶ J.obj x), Bicategory.IsEquivalence i →
        IsFactor F.squares E'.squares ε (Iso.refl (i ≫ H.map j)) (E.squares j) := by
  have hH {a b : B} {f : a ⟶ b} (hf : Bicategory.IsEquivalence f) :
      Bicategory.IsEquivalence (H.map f) :=
    SymBicatGeneral.isEquivalence_pseudofunctor_map H.toPseudofunctor hf
  obtain ⟨r, ⟨η⟩, ⟨μ⟩⟩ := id (hH E.isEquivalence)
  let ε : (E'.hom ≫ r) ≫ H.map E.hom ≅ E'.hom := α_ _ _ _ ≪≫ whiskerLeftIso _ μ ≪≫ ρ_ _
  choose x j hj using hJ
  choose σ hσ using fun (u : D) (w : B) (i : u ⟶ H.obj w) => exists_pasteNat_right
    (hH (isEquivalence_tensorEnd (H := J) (hj w) E.isEquivalence))
    (H.toPseudofunctor.mapSquare (E.squares (j w)))
    (conjSquare (E'.squares (i ≫ H.map (j w))) (compTensorEnd ε (Iso.refl _)).symm
      (compTensorEnd (Iso.refl _) ε).symm)
  have h₁ ⦃u : D⦄ ⦃w : B⦄ (i : u ⟶ H.obj w) :
      IsFactor σ E'.squares ε (Iso.refl (i ≫ H.map (j w))) (E.squares (j w)) := by
    unfold IsFactor
    rw [hσ u w i]
    exact SquareComm.inv _ _ (conjSquare_squareComm _ _ _)
  have hn : SquaresNatural σ X.squares Z.squares := fun u u' w w' i i' hi p q n => by
    obtain ⟨r, ⟨n'⟩⟩ := J.toPseudofunctor.exists_over (hj w) q (j w')
    exact (h₁ i).natural_right E.isEquivalence E.natural E'.natural (hj w) (hj w')
      (hi.comp (hH (hj w))) (h₁ i') n n'
  have h₂ ⦃u : D⦄ ⦃w : B⦄ ⦃x : A⦄ (i : u ⟶ H.obj w) {j : w ⟶ J.obj x}
      {k : u ⟶ (compMonoidal J H).obj x} (s : i ≫ H.map j ≅ k) (hi : Bicategory.IsEquivalence i) :
      IsFactor σ E'.squares ε s (E.squares j) :=
    (h₁ i).congr_right hn E.natural E'.natural s hi (hj w) (hi.comp (hH (hj w)))
  exact ⟨⟨_, E'.isEquivalence.comp ⟨_, ⟨μ.symm⟩, ⟨η.symm⟩⟩, σ, hn, fun u u' w w' i i' hi hi' =>
    (h₁ i).monoidal_right E.isEquivalence E.monoidal E'.monoidal (hj w) (hj w')
      (hi.comp (hH (hj w))) (hi'.comp (hH (hj w'))) (h₁ i')
      (h₂ _ _ (isEquivalence_tensorEnd hi hi'))⟩, ε, fun _ _ _ i _ hi => h₂ i _ hi⟩

/-- Cells over cells along a composite and along its first factor lie over one another along the
second factor. -/
theorem exists_cellsOver_of_comp {P P' : D} {Q Q' : B} {R R' : A} {e : P ⟶ H.obj Q}
    {f : Q ⟶ J.obj R} {g : P ⟶ (compMonoidal J H).obj R} {e' : P' ⟶ H.obj Q'} {f' : Q' ⟶ J.obj R'}
    {g' : P' ⟶ (compMonoidal J H).obj R'} {hZ : BraidFamily S' P} {hX : BraidFamily S Q}
    {hY : BraidFamily S₀ R} {kZ : BraidFamily S' P'} {kX : BraidFamily S Q'}
    {kY : BraidFamily S₀ R'} {sX : BraidSquares H e hX hZ} {sJ : BraidSquares J f hY hX}
    {sK : BraidSquares (compMonoidal J H) g hY hZ} {ε : e ≫ H.map f ≅ g}
    {tX : BraidSquares H e' kX kZ} {tJ : BraidSquares J f' kY kX}
    {tK : BraidSquares (compMonoidal J H) g' kY kZ} {ε' : e' ≫ H.map f' ≅ g'}
    (hf : Bicategory.IsEquivalence f')
    (hs : ∀ ⦃u : D⦄ ⦃w : B⦄ ⦃x : A⦄ (i : u ⟶ H.obj w) (j : w ⟶ J.obj x),
      Bicategory.IsEquivalence i → SquareComm (pasteNat (sX i) (H.mapSquare (sJ j)))
        (sK (i ≫ H.map j)) (compTensorEnd ε (Iso.refl _)).hom (compTensorEnd (Iso.refl _) ε).hom)
    (ht : ∀ ⦃u : D⦄ ⦃w : B⦄ ⦃x : A⦄ (i : u ⟶ H.obj w) (j : w ⟶ J.obj x),
      Bicategory.IsEquivalence i → SquareComm (pasteNat (tX i) (H.mapSquare (tJ j)))
        (tK (i ≫ H.map j)) (compTensorEnd ε' (Iso.refl _)).hom (compTensorEnd (Iso.refl _) ε').hom)
    {p : P ⟶ P'} {q : Q ⟶ Q'} {r : R ⟶ R'} {m : q ≫ f' ≅ f ≫ J.map r}
    {N : p ≫ g' ≅ g ≫ (compMonoidal J H).map r} {γZ : CellOver S' hZ kZ p}
    {γX : CellOver S hX kX q} {γY : CellOver S₀ hY kY r} (h₁ : CellsOver sK tK N γY γZ)
    (h₂ : CellsOver sJ tJ m γY γX) : ∃ n : p ≫ e' ≅ e ≫ H.map q, CellsOver sX tX n γX γZ := by
  obtain ⟨n, hn⟩ := exists_pasteNat_right
    (SymBicatGeneral.isEquivalence_pseudofunctor_map H.toPseudofunctor hf)
    (H.toPseudofunctor.mapSquare m) (conjSquare N ε.symm ε'.symm)
  have hN : SquareComm (pasteNat n (H.mapSquare m)) N ε.hom ε'.hom :=
    hn ▸ SquareComm.inv _ _ (conjSquare_squareComm N ε.symm ε'.symm)
  refine ⟨n, fun u w i hi => ?_⟩
  obtain ⟨x, j, hj⟩ := hJ w
  have hi' := Pseudofunctor.idOver_composite (F := J.toPseudofunctor) (G := H.toPseudofunctor)
    (Iso.refl (i ≫ H.map j))
  exact .of_composite_right (isEquivalence_tensorEnd hj hf)
    (Pseudofunctor.compOver_composite (compTensorSquare hN hi') (ht i j hi))
    (Pseudofunctor.compOver_composite (hs i j hi) (compTensorSquare hi' hN)) (h₂ j hj)
    (h₁ _ (hi.comp (SymBicatGeneral.isEquivalence_pseudofunctor_map H.toPseudofunctor hj)))

/-- **Images of odd pairs along the second factor of a composite.** -/
theorem OddCells.IsImage.of_comp_right
    [∀ a b : A, (J.toPseudofunctor.mapFunctor a b).IsEquivalence] {Y : OddCells S₀}
    {X : OddCells S} {Z : OddCells S'} (h : Y.IsImage J X) (h' : Y.IsImage (compMonoidal J H) Z) :
    X.IsImage H Z := by
  obtain ⟨E, F, na, nm, nl, ha, hm, hl⟩ := h
  obtain ⟨E', F', na', nm', nl', ha', hm', hl'⟩ := h'
  obtain ⟨G, ε, hG⟩ := E.exists_of_comp hJ E'
  obtain ⟨G', ε', hG'⟩ := F.exists_of_comp hJ F'
  obtain ⟨ma, h₁⟩ := exists_cellsOver_of_comp hJ F.isEquivalence
    (fun _ _ _ i j hi => tensorBraidSquares_composite (hG i j hi) (hG' i j hi)) hG' ha' ha
  obtain ⟨mm, h₂⟩ := exists_cellsOver_of_comp hJ E.isEquivalence
    (fun _ _ _ i j hi => tensorBraidSquares_composite (hG' i j hi) (hG' i j hi)) hG hm' hm
  obtain ⟨ml, h₃⟩ := exists_cellsOver_of_comp hJ F.isEquivalence hG' hG' hl' hl
  exact ⟨G, G', ma, mm, ml, h₁, h₂, h₃⟩

end FurtherProofs.EmergentFermions
