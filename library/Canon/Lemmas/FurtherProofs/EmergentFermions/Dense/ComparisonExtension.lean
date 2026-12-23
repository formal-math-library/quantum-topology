/-
Comparisons of tensor products extend from the images of a dense monoidal homomorphism.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Comparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Equivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Extension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.TensorCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeAssociativity

/-!
# Extending comparisons of tensor products

Let `H` and `K` be monoidal homomorphisms out of the same monoidal bicategory and `G` a
pseudofunctor between their targets, with an equivalence `τ` from `K` to `H` followed by `G`. If the
images of `H` cover all objects, and every 1-morphism between images is a retract of an image, then
tensor products compare through `G` everywhere, and the comparison of `K` lies over that of `H`
(`FurtherProofs.EmergentFermions.exists_comparison_over`).
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory Limits TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- 2-morphisms between legs commute with two squares if they do with squares at isomorphic ends. -/
theorem legsComm_of_ends {a b a' b' : Q} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {x y : a ⟶ b}
    {x' y' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {n₂ : u₂ ≫ x' ≅ x ≫ v₂} {m : u ≫ y' ≅ y ≫ v}
    {m₂ : u₂ ≫ y' ≅ y ≫ v₂} (i : x ≅ y) {i' : x' ⟶ y'} (h : SquareComm n m i.hom i')
    (h₂ : SquareComm n₂ m₂ i.hom i') {s : u ⟶ u₂} {t : v ⟶ v₂} (hm : LegsComm m m₂ s t) :
    LegsComm n n₂ s t := by
  unfold SquareComm LegsComm at *
  rw [← cancel_mono (i.hom ▷ v₂), Category.assoc, ← h₂, ← whisker_exchange_assoc, hm,
    reassoc_of% h, ← whisker_exchange]
  simp

/-- Comparisons over a pseudofunctor after their common side is replaced. -/
theorem core_overChange (F : P ⥤ᵖ Q) {a a' b b' c c' : Q} {X Y Z W : P} {x : a ⟶ b} {x' : a' ⟶ b'}
    {y y₂ : b ⟶ F.obj X} {y' y₂' : b' ⟶ F.obj Y} {z : c ⟶ F.obj Z} {z' : c' ⟶ F.obj W}
    {u : a ⟶ a'} {v : b ⟶ b'} {p : X ⟶ Y} {T : u ≫ x' ≅ x ≫ v} {n : v ≫ y' ≅ y ≫ F.map p}
    {n₂ : v ≫ y₂' ≅ y₂ ≫ F.map p} {i : y ≅ y₂} {i' : y' ≅ y₂'} (hn : SquareComm n n₂ i.hom i'.hom)
    {r : a ⟶ c} {r' : a' ⟶ c'} {q : X ⟶ Z} {q' : Y ⟶ W} {S : r ≫ z ≅ (x ≫ y₂) ≫ F.map q}
    {S' : r' ≫ z' ≅ (x' ≫ y₂') ≫ F.map q'} {o : c ⟶ c'} {l : Z ⟶ W} {N : o ≫ z' ≅ z ≫ F.map l}
    {κ : u ≫ r' ⟶ r ≫ o} {ζ : p ≫ q' ⟶ q ≫ l}
    (h : F.OverCell (F.compOver (pasteNat T n₂) S') (F.compOver S N) κ ζ) :
    F.OverCell (F.compOver (pasteNat T n) (S' ≪≫ whiskerRightIso (whiskerLeftIso x' i'.symm) _))
      (F.compOver (S ≪≫ whiskerRightIso (whiskerLeftIso x i.symm) _) N) κ ζ := by
  have h₀ : SquareComm (S ≪≫ whiskerRightIso (whiskerLeftIso x i.symm) (F.map q)) S
      (whiskerLeftIso x i).hom (𝟙 z) := by
    simp [SquareComm]
  have h₁ : SquareComm (S' ≪≫ whiskerRightIso (whiskerLeftIso x' i'.symm) (F.map q')) S'
      (whiskerLeftIso x' i').hom (𝟙 z') := by
    simp [SquareComm]
  have h₂ : SquareComm N N (𝟙 z) (𝟙 z') := by simp [SquareComm]
  exact legsComm_of_ends (whiskerLeftIso x i) (squareComm_compOver F (hn.whiskerLeft T) h₁)
    (squareComm_compOver F h₀ h₂) h

end Plain

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MA : MonoidalBicategory A} {MM : MonoidalBicategory M}
  {MD : MonoidalBicategory D} (H : MonoidalHomomorphism MA MM) (K : MonoidalHomomorphism MA MD)
  (G : M ⥤ᵖ D) (τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp G) {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [∀ a b : M, (G.mapFunctor a b).Additive]

/-- **The tensor products compare through `G` everywhere.** -/
theorem exists_comparison_over (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a))
    (hobj : ∀ X : M, ∃ c : ObjectCover H.obj X, ∑ i, c.part i = 𝟙 (𝟙 X))
    (hmor : ∀ {a b : A} (x : H.obj a ⟶ H.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (H.map f)))
    (hm : IsMultiplicative H K G τ) (hMM : MM.IsLinear k) (hMD : MD.IsLinear k)
    (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] :
    ∃ (χ : Bicategory.Equivalence ((G.prod G).comp MD.tensor) (MM.tensor.comp G))
      (square : ∀ a b : A, K.χApp a b ≫ τ.app (MA.tensorObj a b) ≅
        (MD.tensorHom (τ.app a) (τ.app b) ≫ χApp χ.hom (H.obj a) (H.obj b)) ≫ G.map (H.χApp a b)),
      ∀ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b'),
        G.OverCell
          (G.compOver (tensorUnder H K G τ f g (χNat χ.hom (H.map f) (H.map g))) (square a' b'))
          (G.compOver (square a b) (τ.naturality (MA.tensorHom f g)))
          (tensorComparisonNat K.χ.hom f g).hom (tensorComparisonNat H.χ.hom f g).hom := by
  have := hMD.toLocallyLinear
  obtain ⟨t, square, ht, hs⟩ := exists_comparison_images H K G τ hτ
  obtain ⟨s, e, he⟩ := exists_squares_of_retract t
    (fun {a b} x => by
      obtain ⟨f, ⟨r⟩⟩ := hmor x.1
      obtain ⟨g, ⟨r'⟩⟩ := hmor x.2
      exact ⟨f ×ₘ g, ⟨r.i ×ₘ r'.i, r.r ×ₘ r'.r, Prod.ext r.retract r'.retract⟩⟩)
    (comparison_images_natural H K G τ hτ hm square hs)
  have hR : ∀ X : M × M, ∃ c : ObjectCover
      (H.toPseudofunctor.prod H.toPseudofunctor).obj X,
      c.Splits ((G.prod G).comp MD.tensor) ∧ c.Splits (MM.tensor.comp G) := by
    rintro ⟨X, Y⟩
    obtain ⟨c, hc⟩ := hobj X
    obtain ⟨d, hd⟩ := hobj Y
    have hc' : c.Splits (Pseudofunctor.id M) := hc
    have hd' : d.Splits (Pseudofunctor.id M) := hd
    exact ⟨c.prod d, (hc'.comp G).tensor hMD (hd'.comp G), (hc'.tensor hMM hd').comp G⟩
  obtain ⟨θ, e', he'⟩ := s.exists_extension k hR hD
  let i (a b : A) : χApp θ (H.obj a) (H.obj b) ≅ t.app (a, b) := e' (a, b) ≪≫ e (a, b)
  have hi {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b') : SquareComm (χNat θ (H.map f) (H.map g))
      (t.naturality (f ×ₘ g)) (i a b).hom (i a' b').hom := by
    let n := s.naturality (i := (a, b)) (j := (a', b')) (H.map f ×ₘ H.map g)
    have h₁ : SquareComm (θ.naturality (H.map f ×ₘ H.map g)) n (e' (a, b)).hom (e' (a', b')).hom :=
      he' (i := (a, b)) (j := (a', b')) _
    have h₂ : SquareComm n (t.naturality (f ×ₘ g)) (e (a, b)).hom (e (a', b')).hom :=
      he (a := (a, b)) (b := (a', b')) (f ×ₘ g)
    exact h₁.comp h₂
  obtain ⟨σ, ⟨u⟩, ⟨v⟩⟩ := Pseudofunctor.StrongTrans.isEquivalence_of_app θ
    (isEquivalence_app_of_cover k hR hD θ fun X => IsEquivalence.of_iso (i X.1 X.2).symm (ht X))
  refine ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u v, fun a b => square a b ≪≫
    whiskerRightIso (whiskerLeftIso _ (i a b).symm) _, fun {a b a' b'} f g => ?_⟩
  exact core_overChange (Q := D) G (hi f g) (hs f g)

end FurtherProofs.EmergentFermions

end
