import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.LanglandsTheory.Family.PartPointsGlue
import Canon.Lemmas.LanglandsTheory.Hecke.UniversalMiddle
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.LeafDetection

/-!
# CoCartesian values at the middle level of a triangle

In a triangle of a family on correspondences the value from the start to the middle level of an
output is coCartesian at the points that stay in place in the base when the values of the
positions of the middle level under the output are.

## Main results

* `LanglandsTheory.isCoCartesianEdge_initialPush`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open LanglandsTheory.Hecke (leafStart leafEnd leafPush toLeafStart toLeafEnd)

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {σ : ComposableArrows O 2}
  {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {s : partPoints ω σ ⟶ E}

/-- **CoCartesian values at the middle level** from those at its positions. -/
theorem isCoCartesianEdge_initialPush [Quasicategory B] (hp : IsCoCartesianFamily p)
    (hW : leftFibrations (lift ω β)) (hs : IsCorrespondenceSection ω β p σ s)
    (c : Fin (π.obj (σ.obj 2)).card)
    (h₁ : ∀ (i : Fin (middlePart (π := π) c).leaves.card) (b : B _⦋0⦌)
      (e : (partPoints ω σ) _⦋1⦌),
      (partsToBase ω β σ).app _ e = (ComposableArrows.mk₁ (leafPush i), B.σ 0 b) →
        IsCoCartesianEdge p (s.app _ e))
    (b : B _⦋0⦌) (e : (partPoints ω σ) _⦋1⦌)
    (he : (partsToBase ω β σ).app _ e = (ComposableArrows.mk₁ (initialPush c), B.σ 0 b)) :
    IsCoCartesianEdge p (s.app _ e) := by
  have hq := leftFibrations_partsToBase σ hW
  let q := partsToBase ω β σ
  let N := nerve (SubOperation π σ)
  have hps : ∀ {d} (z : (partPoints ω σ).obj d), p.app d (s.app d z) =
      ((q.app d z).2, (nerveMap (SubOperation.toFinPtd σ) : N ⟶ NFin.{w}).app d (q.app d z).1) :=
    fun {d} z => ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 d) z
  have hx₀ : q.app _ ((partPoints ω σ).δ 1 e) = (nerveEquiv.symm (initialPart c), b) := by
    rw [δ_naturality_apply, he]
    exact Prod.ext (ComposableArrows.ext₀ rfl) (δ_comp_σ_succ_apply (i := (0 : Fin 1)) b)
  refine isCoCartesianEdge_of_positions hp (n := (middlePart (π := π) c).leaves.card) (b := b)
    ?_ ?_ fun i => ?_
  · rw [hps, he]
  · rw [← δ_naturality_apply, hps, δ_naturality_apply, he]
    exact ComposableArrows.ext₀ rfl
  have hsrc : ∀ {x y : SubOperation π σ} (f : x ⟶ y),
      (N ⊗ B).δ 1 (ComposableArrows.mk₁ f, B.σ 0 b) = (nerveEquiv.symm x, b) := fun f =>
    Prod.ext (ComposableArrows.ext₀ rfl) (δ_comp_σ_succ_apply (i := (0 : Fin 1)) b)
  have htgt : ∀ {x y : SubOperation π σ} (f : x ⟶ y),
      (N ⊗ B).δ 0 (ComposableArrows.mk₁ f, B.σ 0 b) = (nerveEquiv.symm y, b) := fun f =>
    Prod.ext (ComposableArrows.ext₀ rfl) (δ_comp_σ_self_apply (i := (0 : Fin 1)) b)
  obtain ⟨g', hg'₁, hg'⟩ : ∃ g : (partPoints ω σ) _⦋1⦌,
      (partPoints ω σ).δ 1 g = (partPoints ω σ).δ 1 e ∧
        q.app _ g = (ComposableArrows.mk₁ (toLeafStart i ≫ leafPush i), B.σ 0 b) := by
    obtain ⟨y, g, -, hg⟩ := hq.exists_edge_lift ((partPoints ω σ).δ 1 e)
      (b := (nerveEquiv.symm (leafEnd i), b))
      (Edge.mk (X := N ⊗ B) (ComposableArrows.mk₁ (toLeafStart i ≫ leafPush i), B.σ 0 b)
        ((hsrc _).trans hx₀.symm) (htgt _))
    exact ⟨g.edge, g.src_eq, hg⟩
  obtain ⟨δ', hδ'₁, hδ'⟩ : ∃ g : (partPoints ω σ) _⦋1⦌,
      (partPoints ω σ).δ 1 g = (partPoints ω σ).δ 1 e ∧
        q.app _ g = (ComposableArrows.mk₁ (toLeafStart i), B.σ 0 b) := by
    obtain ⟨y, g, -, hg⟩ := hq.exists_edge_lift ((partPoints ω σ).δ 1 e)
      (b := (nerveEquiv.symm (leafStart i), b))
      (Edge.mk (X := N ⊗ B) (ComposableArrows.mk₁ (toLeafStart i), B.σ 0 b)
        ((hsrc _).trans hx₀.symm) (htgt _))
    exact ⟨g.edge, g.src_eq, hg⟩
  have hsub : initialPush c ≫ toLeafEnd i = toLeafStart i ≫ leafPush i :=
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  have hdeg : ∀ j : Fin 3, B.δ j (B.σ 0 (B.σ 0 b)) = B.σ 0 b := fun j => by
    simp only [SimplicialObject.δ, SimplicialObject.σ, ← ConcreteCategory.comp_apply,
      ← B.map_comp, ← op_comp]
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => B.map φ.op b) (Subsingleton.elim _ _)
  have hpair : ∀ (j : Fin 3) (x : N _⦋2⦌) (y : B _⦋2⦌) (x' : N _⦋1⦌) (y' : B _⦋1⦌),
      N.δ j x = x' → B.δ j y = y' → (N ⊗ B).δ j (x, y) = (x', y') :=
    fun _ _ _ _ _ h h' => Prod.ext h h'
  obtain ⟨t₁, ht₁₂, ht₁₁, ht₁⟩ := hq.exists_triangle e g'
    ((ComposableArrows.mk₂ (initialPush c) (toLeafEnd i), B.σ 0 (B.σ 0 b)) : (N ⊗ B) _⦋2⦌)
    hg'₁.symm
    ((hpair 2 _ _ _ _ (nerve.δ₂_mk₂_eq _ _) (hdeg 2)).trans he.symm)
    ((hpair 1 _ _ _ _ ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁ hsub))
      (hdeg 1)).trans hg'.symm)
  obtain ⟨t₂, ht₂₂, ht₂₁, ht₂⟩ := hq.exists_triangle δ' g'
    ((ComposableArrows.mk₂ (toLeafStart i) (leafPush i), B.σ 0 (B.σ 0 b)) : (N ⊗ B) _⦋2⦌)
    (hδ'₁.trans hg'₁.symm)
    ((hpair 2 _ _ _ _ (nerve.δ₂_mk₂_eq _ _) (hdeg 2)).trans hδ'.symm)
    ((hpair 1 _ _ _ _ (nerve.δ₁_mk₂_eq _ _) (hdeg 1)).trans hg'.symm)
  have hlev : ∀ (z : (partPoints ω σ) _⦋1⦌) {x y : SubOperation π σ} (f : x ⟶ y),
      (q.app _ z).1 = ComposableArrows.mk₁ f → x.level = y.level →
        IsCoCartesianEdge p (s.app _ z) := fun z x y f hz h => hs.2 _ (by
    change SubOperation.IsLevelEdge (q.app _ z).1
    rw [hz]
    exact h)
  have := quasicategory_tensor_NFin B
  have hinner : InnerFibration p := hp.1.1
  have hg'c : IsCoCartesianEdge p (s.app _ g') := by
    have := IsCoCartesianEdge.long_of_triangle hinner (s.app _ t₂)
      (by rw [← δ_naturality_apply, ht₂₂]
          exact hlev δ' _ (congrArg Prod.fst hδ') rfl)
      (by rw [← δ_naturality_apply]
          refine h₁ i b _ ?_
          rw [δ_naturality_apply, ht₂]
          exact hpair 0 _ _ _ _ (nerve.δ₀_mk₂_eq _ _) (hdeg 0))
    rwa [← δ_naturality_apply, ht₂₁] at this
  refine ⟨s.app _ t₁, by rw [← δ_naturality_apply, ht₁₂], ?_, ?_, ?_, ?_⟩
  · rw [hps, ht₁]
    change B.σ 0 (B.σ 0 b) = B.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op b
    simp only [SimplicialObject.σ, ← ConcreteCategory.comp_apply, ← B.map_comp, ← op_comp]
    exact congrArg (fun φ : ⦋2⦌ ⟶ ⦋0⦌ => B.map φ.op b) (Subsingleton.elim _ _)
  · rw [← δ_naturality_apply]
    refine hlev _ (toLeafEnd i) ?_ rfl
    rw [δ_naturality_apply, ht₁]
    exact nerve.δ₀_mk₂_eq _ _
  · rw [← δ_naturality_apply, hps, δ_naturality_apply, ht₁]
    rw [hpair 0 _ _ _ _ (nerve.δ₀_mk₂_eq _ _) (hdeg 0)]
    refine ComposableArrows.ext₁ rfl (congrArg FinPtd.of.{w}
      (Hecke.card_leaves_of_level_eq (x := leafEnd i) rfl)) ?_
    change (SubOperation.toFinPtd σ).map (toLeafEnd i) =
      𝟙 _ ≫ FinPtd.rho.{w} _ i ≫ eqToHom _
    rw [← Hecke.toFinPtd_map_toLeafEnd i, Category.id_comp]
    exact ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))).symm
  · rw [← δ_naturality_apply, ht₁₁]
    exact hg'c

end LanglandsTheory

end
