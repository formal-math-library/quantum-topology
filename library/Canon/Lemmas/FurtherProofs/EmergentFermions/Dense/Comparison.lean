/-
The tensor products of the images of a monoidal homomorphism compare through a pseudofunctor.
-/
import Canon.Lemmas.Bicategory.OverTriangle
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DeloopingTransportChain

/-!
# Comparing tensor products at images

Let `H` and `K` be monoidal homomorphisms out of the same monoidal bicategory and `G` a
pseudofunctor between their targets, with an equivalence `τ` from `K` to `H` followed by `G`. Then
the tensor products of images of `H` compare through `G`: the comparison of `K` lies over that
of `H`.

## Main definitions and results

* `FurtherProofs.EmergentFermions.exists_comparison_images`: the comparison.
* `FurtherProofs.EmergentFermions.IsMultiplicative`: the 2-morphisms between images of `H` and
  those between images of `K` over them respect tensor products.
* `FurtherProofs.EmergentFermions.comparison_images_natural`: in this case the comparison is
  natural for all 2-morphisms between images.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory TensorComparison Pseudofunctor.StrongTrans HigherFusion.Reduction
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- An equivalence divides by equivalences on both sides. -/
theorem exists_equivalence_between {a a' b b' : D} {s : a ⟶ a'} {u : b' ⟶ b} {l : a ⟶ b}
    (hs : Bicategory.IsEquivalence s) (hu : Bicategory.IsEquivalence u)
    (hl : Bicategory.IsEquivalence l) :
    ∃ t : a' ⟶ b', Bicategory.IsEquivalence t ∧ Nonempty (l ≅ (s ≫ t) ≫ u) := by
  obtain ⟨s', ⟨η⟩, ⟨ε⟩⟩ := hs
  obtain ⟨u', ⟨η'⟩, ⟨ε'⟩⟩ := hu
  exact ⟨s' ≫ l ≫ u', Bicategory.IsEquivalence.comp ⟨s, ⟨ε.symm⟩, ⟨η.symm⟩⟩
      (hl.comp ⟨u, ⟨ε'.symm⟩, ⟨η'.symm⟩⟩),
    ⟨(λ_ l).symm ≪≫ whiskerRightIso η l ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso s (whiskerLeftIso s' ((ρ_ l).symm ≪≫ whiskerLeftIso l ε'.symm ≪≫
        (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm⟩⟩

/-- A square pasted before two squares cancels if its first end is an equivalence. -/
theorem legsComm_cancel_pasteNat {a b c a' b' c' : D} {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c}
    {y' : b' ⟶ c'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {w w₂ : c ⟶ c'} {n : u ≫ x' ≅ x ≫ v}
    {m : u₂ ≫ x' ≅ x ≫ v₂} {n' : v ≫ y' ≅ y ≫ w} {m' : v₂ ≫ y' ≅ y ≫ w₂} {r : u ⟶ u₂} {s : v ⟶ v₂}
    {t : w ⟶ w₂} (hx : Bicategory.IsEquivalence x) (h : LegsComm n m r s)
    (h' : LegsComm (pasteNat n n') (pasteNat m m') r t) : LegsComm n' m' s t := by
  obtain ⟨z, -, ⟨e⟩⟩ := hx
  refine whiskerLeft_cancel_of_retract e ?_
  have h₁ : (r ▷ x' ≫ m.hom) ▷ y' = (n.hom ≫ x ◁ s) ▷ y' := congrArg (· ▷ y') h
  simp only [LegsComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at h'
  rw [comp_whiskerRight, comp_whiskerRight] at h₁
  rw [← cancel_epi ((α_ u x' y').inv ≫ n.hom ▷ y' ≫ (α_ x v y').hom),
    ← cancel_mono (α_ x y w₂).inv]
  calc
    _ = (α_ u x' y').inv ≫ (n.hom ▷ y' ≫ (x ◁ s) ▷ y') ≫ (α_ x v₂ y').hom ≫ x ◁ m'.hom ≫
          (α_ x y w₂).inv := by simp
    _ = r ▷ (x' ≫ y') ≫ (α_ u₂ x' y').inv ≫ m.hom ▷ y' ≫ (α_ x v₂ y').hom ≫ x ◁ m'.hom ≫
          (α_ x y w₂).inv := by rw [← h₁]; simp
    _ = _ := by rw [h']; simp

variable {G : M ⥤ᵖ D} {a a' b b' : M} {p p₂ : a ⟶ a'} {q : a ⟶ b} {q' : a' ⟶ b'} {r r₂ : b ⟶ b'}
  {x x' y y' : D} {k k₂ : x ⟶ x'} {χ : x ⟶ y} {χ' : x' ⟶ y'} {l l₂ : y ⟶ y'} {s : x ⟶ G.obj a}
  {s' : x' ⟶ G.obj a'} {t : y ⟶ G.obj b} {t' : y' ⟶ G.obj b'} {n : k ≫ s' ≅ s ≫ G.map p}
  {n₂ : k₂ ≫ s' ≅ s ≫ G.map p₂} {h : p ≫ q' ≅ q ≫ r} {h₂ : p₂ ≫ q' ≅ q ≫ r₂}
  {N : k ≫ χ' ≅ χ ≫ l} {N₂ : k₂ ≫ χ' ≅ χ ≫ l₂} {m : l ≫ t' ≅ t ≫ G.map r}
  {m₂ : l₂ ≫ t' ≅ t ≫ G.map r₂}

/-- Two pasted squares that agree along isomorphisms of their ends give a cell over a cell. -/
theorem overCell_of_squareComm (σ : χ ≫ t ≅ s ≫ G.map q) (σ' : χ' ≫ t' ≅ s' ≫ G.map q')
    (hσ : SquareComm (pasteNat n (G.mapSquare h)) (pasteNat N m) σ.inv σ'.inv) :
    G.OverCell (G.compOver n σ') (G.compOver σ m) N.hom h.hom :=
  Pseudofunctor.overCell_compOver_compOver_iff.2
    (LegsComm.of_cube (w := σ.symm) (w' := σ'.symm) hσ)

/-- A cell lies over a cell if the cells around them do. -/
theorem overCell_of_cube {σ : χ ≫ t ≅ s ≫ G.map q} {σ' : χ' ≫ t' ≅ s' ≫ G.map q'} {κ : k ⟶ k₂}
    {η : p ⟶ p₂} {ξ : l ⟶ l₂} {ζ : r ⟶ r₂} (hq : Bicategory.IsEquivalence (G.map q'))
    (hn : G.OverCell (G.compOver n σ') (G.compOver σ m) N.hom h.hom)
    (hn₂ : G.OverCell (G.compOver n₂ σ') (G.compOver σ m₂) N₂.hom h₂.hom)
    (hN : LegsComm N N₂ κ ξ) (hh : LegsComm h h₂ η ζ) (hm : G.OverCell m m₂ ξ ζ) :
    G.OverCell n n₂ κ η := by
  refine Pseudofunctor.OverCell.cancel_right (Q := σ') hq (LegsComm.of_eq
    ((hn.comp (hm.whiskerLeft σ)).comp (Pseudofunctor.OverCell.inv hn₂)) ?_ (congrArg G.map₂ ?_))
  · exact ((Iso.eq_comp_inv _).2 hN).symm
  · exact ((Iso.eq_comp_inv _).2 hh).symm

end Plain

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MA : MonoidalBicategory A} {MM : MonoidalBicategory M}
  {MD : MonoidalBicategory D} (H : MonoidalHomomorphism MA MM) (K : MonoidalHomomorphism MA MD)
  (G : M ⥤ᵖ D) (τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp G)

/-- The square of a comparison along `G`, after two squares of `τ`. -/
abbrev tensorUnder {a b a' b' : A} {x x' : D}
    {t : MD.tensorObj (G.obj (H.obj a)) (G.obj (H.obj b)) ⟶ x}
    {t' : MD.tensorObj (G.obj (H.obj a')) (G.obj (H.obj b')) ⟶ x'} {y : x ⟶ x'}
    (f : a ⟶ a') (g : b ⟶ b')
    (n : MD.tensorHom (G.map (H.map f)) (G.map (H.map g)) ≫ t' ≅ t ≫ y) :
    MD.tensorHom (K.map f) (K.map g) ≫ MD.tensorHom (τ.app a') (τ.app b') ≫ t' ≅
      (MD.tensorHom (τ.app a) (τ.app b) ≫ t) ≫ y :=
  pasteNat (MD.tensorNat (τ.naturality f) (τ.naturality g)) n

/-- **The tensor products of the images of `H` compare through `G`.** -/
theorem exists_comparison_images (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a)) :
    ∃ (t : (H.toPseudofunctor.prod H.toPseudofunctor).comp ((G.prod G).comp MD.tensor) ⟶
        (H.toPseudofunctor.prod H.toPseudofunctor).comp (MM.tensor.comp G))
      (square : ∀ a b : A, K.χApp a b ≫ τ.app (MA.tensorObj a b) ≅
        (MD.tensorHom (τ.app a) (τ.app b) ≫ t.app (a, b)) ≫ G.map (H.χApp a b)),
      (∀ X, Bicategory.IsEquivalence (t.app X)) ∧
      ∀ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b'),
        G.OverCell
          (G.compOver (tensorUnder H K G τ f g (t.naturality (f ×ₘ g))) (square a' b'))
          (G.compOver (square a b) (τ.naturality (MA.tensorHom f g)))
          (tensorComparisonNat K.χ.hom f g).hom (tensorComparisonNat H.χ.hom f g).hom := by
  let HH := H.toPseudofunctor.prod H.toPseudofunctor
  let s : (K.toPseudofunctor.prod K.toPseudofunctor).comp MD.tensor ⟶
      HH.comp ((G.prod G).comp MD.tensor) :=
    assocTarget (P := HH) (Q := G.prod G) (T := MD.tensor)
      (postWhisker (prodTransformation τ τ) MD.tensor)
  let u : HH.comp (MM.tensor.comp G) ⟶ MA.tensor.comp (H.toPseudofunctor.comp G) :=
    assocTarget (assocSource (P := HH) (Q := MM.tensor) (T := G) (postWhisker H.χ.hom G))
  let l : (K.toPseudofunctor.prod K.toPseudofunctor).comp MD.tensor ⟶
      MA.tensor.comp (H.toPseudofunctor.comp G) := K.χ.hom ≫ preWhisker MA.tensor τ
  have hs : ∀ X, Bicategory.IsEquivalence (s.app X) := fun X =>
    isEquivalence_map MD.tensor (isEquivalence_prod (hτ X.1) (hτ X.2))
  have hu : ∀ X, Bicategory.IsEquivalence (u.app X) := fun X =>
    isEquivalence_map G (TensorComparison.isEquivalence_app H.χ X).1
  have hl : ∀ X, Bicategory.IsEquivalence (l.app X) := fun X =>
    (TensorComparison.isEquivalence_app K.χ X).1.comp (hτ _)
  obtain ⟨t, ⟨t', ⟨η⟩, ⟨ε⟩⟩, ⟨m⟩⟩ := exists_equivalence_between (isEquivalence_of_app s hs)
    (isEquivalence_of_app u hu) (isEquivalence_of_app l hl)
  exact ⟨t, fun a b => ⟨m.hom.as.app (a, b), m.inv.as.app (a, b),
    congrArg (fun n => n.as.app (a, b)) m.hom_inv_id,
    congrArg (fun n => n.as.app (a, b)) m.inv_hom_id⟩,
    fun X => (TensorComparison.isEquivalence_app (.mkOfAdjointifyCounit η ε) X).1,
    fun f g => overCell_of_squareComm (D := D) _ _ (m.inv.as.naturality (f ×ₘ g))⟩

/-- The comparison along `τ` of the 2-morphisms between images respects their tensor products. -/
def IsMultiplicative : Prop :=
  ∀ {a b a' b' : A} {f g : a ⟶ b} {f' g' : a' ⟶ b'} (η : H.map f ⟶ H.map g)
    (η' : H.map f' ⟶ H.map g'), ∃ (κ : K.map f ⟶ K.map g) (κ' : K.map f' ⟶ K.map g')
      (ζ : H.map (MA.tensorHom f f') ⟶ H.map (MA.tensorHom g g'))
      (ξ : K.map (MA.tensorHom f f') ⟶ K.map (MA.tensorHom g g')),
      G.OverCell (τ.naturality f) (τ.naturality g) κ η ∧
      G.OverCell (τ.naturality f') (τ.naturality g') κ' η' ∧
      LegsComm (tensorComparisonNat H.χ.hom f f') (tensorComparisonNat H.χ.hom g g')
        (MM.tensorHom₂ η η') ζ ∧
      LegsComm (tensorComparisonNat K.χ.hom f f') (tensorComparisonNat K.χ.hom g g')
        (MD.tensorHom₂ κ κ') ξ ∧
      G.OverCell (τ.naturality (MA.tensorHom f f')) (τ.naturality (MA.tensorHom g g')) ξ ζ

/-- **The comparison at images is natural for all 2-morphisms between images.** -/
theorem comparison_images_natural (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a))
    (hm : IsMultiplicative H K G τ)
    {t : (H.toPseudofunctor.prod H.toPseudofunctor).comp ((G.prod G).comp MD.tensor) ⟶
        (H.toPseudofunctor.prod H.toPseudofunctor).comp (MM.tensor.comp G)}
    (square : ∀ a b : A, K.χApp a b ≫ τ.app (MA.tensorObj a b) ≅
        (MD.tensorHom (τ.app a) (τ.app b) ≫ t.app (a, b)) ≫ G.map (H.χApp a b))
    (hs : ∀ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b'),
        G.OverCell
          (G.compOver (tensorUnder H K G τ f g (t.naturality (f ×ₘ g))) (square a' b'))
          (G.compOver (square a b) (τ.naturality (MA.tensorHom f g)))
          (tensorComparisonNat K.χ.hom f g).hom (tensorComparisonNat H.χ.hom f g).hom)
    {X Y : A × A} {f g : X ⟶ Y}
    (η : (H.toPseudofunctor.prod H.toPseudofunctor).map f ⟶
      (H.toPseudofunctor.prod H.toPseudofunctor).map g) :
    ((G.prod G).comp MD.tensor).map₂ η ▷ t.app Y ≫ (t.naturality g).hom =
      (t.naturality f).hom ≫ t.app X ◁ (MM.tensor.comp G).map₂ η := by
  obtain ⟨κ, κ', ζ, ξ, hκ, hκ', hζ, hξ, h⟩ := hm η.1 η.2
  exact legsComm_cancel_pasteNat
    (isEquivalence_map MD.tensor (isEquivalence_prod (hτ X.1) (hτ X.2))) (MD.tensorNat_legs hκ hκ')
    (overCell_of_cube (isEquivalence_map G (TensorComparison.isEquivalence_app H.χ Y).1)
      (hs f.1 f.2) (hs g.1 g.2) hξ hζ h)

end FurtherProofs.EmergentFermions

end
