import Canon.Lemmas.LanglandsTheory.Sections.SideEdges
import Canon.Lemmas.LanglandsTheory.Sections.SquareEdges

/-!
# Squares of counits as triangles of a family

Two triangles of a family on correspondences with common long side form a square from a pulled-back
edge to a coCartesian one.  When its sides over identities are final among arrows from pulled-back
objects and sections descend at an output and at its inputs, the pulled-back edge is coCartesian
along the step to that output.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.Sections.UnderFamily.isCoCartesianEdge_advancePoints_of_triangles`.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral InfinityCat.Operators
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory.Sections.UnderFamily

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' K : SSet.{w}}
  [Quasicategory B] {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} [IsIso (lift ω' β')]
  {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {ρ₀ : Operation π}
  [Quasicategory (correspondenceFamily ω β p)] [Quasicategory (correspondenceFamily ω' β' p)]
  [InnerFibration (correspondenceFamily.proj ω β p)]
  [InnerFibration (correspondenceFamily.proj ω' β' p)]

variable (P : UnderFamily ω β a ρ₀) (hq : IsCoCartesianFamily p) (g : W ⟶ W')
  (hgω : g ≫ ω' = ω) (hgβ : g ≫ β' = β)

/-- An edge is final among the arrows from pulled-back objects. -/
abbrev FactorsPulledBack (η₀ : (correspondenceFamily ω β p) _⦋1⦌)
    (m₀ : (correspondenceFamily ω' β' p) _⦋0⦌) : Prop :=
  ∀ (d) (η : Edge ((correspondenceFamily.pullback p g hgω hgβ).app _ m₀) d), η.edge = η₀ →
    ∀ x, Function.Bijective fun t :
        HomotopyCategory.mk (V := (truncation 2).obj (correspondenceFamily ω' β' p)) x ⟶
          HomotopyCategory.mk m₀ =>
      (mapHomotopyCategory ((truncation 2).map
        (correspondenceFamily.pullback p g hgω hgβ))).map t ≫
          HomotopyCategory.homMk η.toTruncated

include hq in
/-- **A pulled-back edge that a square of counits compares with a coCartesian one is coCartesian
along the step to an output.** -/
theorem isCoCartesianEdge_advancePoints_of_triangles
    {Γ : Colours (isOperatorCategory_sectionsIndex hq a) ⥤
      Colours (isOperatorCategory_sectionsIndex hq (𝟙 B))}
    (adj : colourFunctor (isOperatorCategory_sectionsIndex hq (𝟙 B))
      (isOperatorCategory_sectionsIndex hq a)
      (sectionsOperatorMap hq a (Category.comp_id a)) ⊣ Γ)
    (hproj : ∀ Z A, IsIso (adj.projectionMap Z A)) {c : ComposableArrows O 1}
    {tA tB : (correspondenceFamily ω β p) _⦋2⦌} (htA : tA.1 = idChain c) (htB : tB.1 = preChain c)
    (ε : (correspondenceFamily ω' β' p) _⦋1⦌)
    (hε : (correspondenceFamily ω β p).δ 2 tA =
      (correspondenceFamily.pullback p g hgω hgβ).app _ ε)
    (hdiag : (correspondenceFamily ω β p).δ 1 tA = (correspondenceFamily ω β p).δ 1 tB)
    (hlast : ∀ e, IsCoCartesianEdge p
      (((correspondenceFamily ω β p).δ 0 tB).2.1.app (op ⦋1⦌) e))
    (hfin₀ : FactorsPulledBack g hgω hgβ ((correspondenceFamily ω β p).δ 2 tB)
      ((correspondenceFamily ω' β' p).δ 1 ε))
    (hfin₁ : FactorsPulledBack g hgω hgβ ((correspondenceFamily ω β p).δ 0 tA)
      ((correspondenceFamily ω' β' p).δ 0 ε))
    (r : Fin (π.obj (ε.1.obj 1)).card)
    (u : ρ₀ ⟶ (SubOperation.toOperation ε.1).obj (inputPart ε.1 r))
    (b₀ : Fin (π.obj (ε.1.obj 0)).card) (hb₀ : b₀ ∈ (inputPart ε.1 r).leaves)
    (hdin : ∀ u : ρ₀ ⟶ positionOperation (ComposableArrows.mk₀ (ε.1.obj 0)) b₀,
      MarkedPair.Descends p (positionBase ω β (ComposableArrows.mk₀ (ε.1.obj 0)) b₀)
        (positionLift (P.pointsAt u) (P.pointsAt_toOperation u)))
    (hdout : ∀ u : ρ₀ ⟶ positionOperation (ComposableArrows.mk₀ (ε.1.obj 1)) r,
      MarkedPair.Descends p (positionBase ω β (ComposableArrows.mk₀ (ε.1.obj 1)) r)
        (positionLift (P.pointsAt u) (P.pointsAt_toOperation u)))
    (hiso : ∀ b ∈ (inputPart ε.1 r).leaves, b ≠ b₀ → MarkedPair.Descends p
      (positionBase ω' β' (ComposableArrows.mk₀ (ε.1.obj 0)) b)
      (mapPosition (ComposableArrows.mk₀ (ε.1.obj 0)) g hgω b))
    (v : (partSpace ω' (inputPart ε.1 r)) _⦋0⦌) :
    IsCoCartesianEdge p (ε.2.1.app _ ((advancePoints ω' ε.1 r).app _
      ((partSpace ω' (inputPart ε.1 r)).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])))) := by
  obtain ⟨σA, sA, hsA⟩ := tA
  obtain rfl : σA = idChain c := htA
  obtain ⟨σB, sB, hsB⟩ := tB
  obtain rfl : σB = preChain c := htB
  obtain ⟨σε, sε, hsε⟩ := ε
  obtain rfl : σε = (idChain c).whiskerLeft
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor :=
    (congrArg Sigma.fst hε).symm
  obtain ⟨s₀, hs₀, t₀, ht₀, hm₀, hside₀, hvertex₀, hf₀⟩ := exists_sideSections hq.1 g hgω hgβ
    (σ₀ := ComposableArrows.mk₀ (c.obj 0))
    ((correspondenceFamily ω β p).δ 2 ⟨preChain c, sB, hsB⟩)
    (ComposableArrows.ext₁ rfl rfl
      ((c.map_id 0).trans ((Category.id_comp _).trans (Category.comp_id _)).symm))
    ((correspondenceFamily ω' β' p).δ 1 ⟨_, sε, hsε⟩)
    ((δ_naturality_apply _ _ _).trans ((congrArg _ hε.symm).trans
      ((δ_comp_δ_self_apply (i := (1 : Fin 2)) _).symm.trans
        ((congrArg ((correspondenceFamily ω β p).δ 1) hdiag).trans
          (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl _).symm))))
    hfin₀
  obtain ⟨s₁, hs₁, t₁, ht₁, hm₁, hside₁, hvertex₁, hf₁⟩ := exists_sideSections hq.1 g hgω hgβ
    (σ₀ := ComposableArrows.mk₀ (c.obj 1))
    ((correspondenceFamily ω β p).δ 0 ⟨idChain c, sA, hsA⟩)
    (ComposableArrows.ext₁ rfl rfl
      ((c.map_id 1).trans ((Category.id_comp _).trans (Category.comp_id _)).symm))
    ((correspondenceFamily ω' β' p).δ 0 ⟨_, sε, hsε⟩)
    ((δ_naturality_apply _ _ _).trans ((congrArg _ hε.symm).trans
      (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) _)))
    hfin₁
  have hleaf : b₀ ∈ (inputPart c r).leaves := SubOperation.mem_leaves.2
    (SubOperation.mem_leaves.1 hb₀)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Finset.card_pos.2 ⟨_, hleaf⟩)
  let ι := (inputPart c r).leaves.orderIsoOfFin hn
  let i₀ := ι.symm ⟨b₀, hleaf⟩
  have hi₀ : (inputPart c r).leaves.orderEmbOfFin hn i₀ = b₀ :=
    congrArg Subtype.val (ι.apply_symm_apply ⟨b₀, hleaf⟩)
  refine P.isCoCartesianEdge_advancePoints_of_square hq g hgω hgβ adj hproj (c := c) r hn i₀
    hsA hsB hsε (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hε).2)) hdiag hlast u u HEq.rfl
    HEq.rfl hs₀ ht₀ hside₀ hvertex₀ hm₀ hf₀ hs₁ ht₁ hside₁ hvertex₁ hm₁ hf₁ (b₀ := b₀) hi₀ hdin
    (r₁ := r) rfl hdout (fun i hi => hiso _ (SubOperation.mem_leaves.2 (SubOperation.mem_leaves.1
      ((inputPart c r).leaves.orderEmbOfFin_mem hn i))) fun h => hi ?_) v
  exact ((inputPart c r).leaves.orderEmbOfFin hn).injective (h.trans hi₀.symm)

end LanglandsTheory.Sections.UnderFamily

end
