import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.LanglandsTheory.Rigidity.Proofs.DiscreteMapSpaces

/-!
# Functors with discrete mapping spaces between their values

Two maps into a quasicategory whose values have discrete mapping spaces are naturally equivalent
as soon as they are so in the homotopy category: no coherence is left to supply.  Over the nerve
of a category the equivalence is one over the base when the given arrows are vertical.

## Main results

* `LanglandsTheory.exists_transformation_of_natural`.
* `LanglandsTheory.areNaturallyEquivalentOver_of_discrete`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  MorphismProperty InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)

namespace LanglandsTheory

variable {C P : SSet.{u}} [Quasicategory P]

/-- Into a quasicategory with discrete mapping spaces a natural family of classes of edges is the
family of components of a transformation. -/
theorem exists_transformation_of_natural
    (hfill : ∀ (x y : P _⦋0⦌) (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u}) ⟶ P.mapSpace x y),
      ∃ σ : Δ[n + 2] ⟶ P.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β)
    (F G : C ⟶ P) (e : ∀ x : C _⦋0⦌, Edge (F.app _ x) (G.app _ x))
    (hnat : ∀ {x y : C _⦋0⦌} (a : Edge x y),
      HomotopyCategory.homMk (e x).toTruncated ≫ HomotopyCategory.homMk (a.map G).toTruncated =
        HomotopyCategory.homMk (a.map F).toTruncated ≫ HomotopyCategory.homMk (e y).toTruncated) :
    ∃ (h : C ⊗ Δ[1] ⟶ P) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G),
      ∀ x, HomotopyCategory.homMk (component h h₀ h₁ x).toTruncated =
        HomotopyCategory.homMk (e x).toTruncated := by
  obtain ⟨η, hη, hlift⟩ := exists_trivialFibration_toNerve hfill
  obtain ⟨ηC, hηC⟩ := exists_toNerve_homotopyCategory C
  let F' := mapHomotopyCategory ((truncation 2).map F)
  let G' := mapHomotopyCategory ((truncation 2).map G)
  have hedge : ∀ {A : SSet.{u}} (θ : A ⟶ nerve ((truncation 2).obj A).HomotopyCategory),
      (∀ {x y : A _⦋0⦌} (a : Edge x y), Arrow.mk (nerve.homEquiv (a.map θ)) =
        Arrow.mk (HomotopyCategory.homMk a.toTruncated)) → ∀ {x y : A _⦋0⦌} (a : Edge x y),
      θ.app _ a.edge = ComposableArrows.mk₁ (HomotopyCategory.homMk a.toTruncated) :=
    fun {A} θ hθ {x y} a => ((nerve.mk₁_homEquiv_apply (a.map θ)).trans
      (ComposableArrows.mk₁_hom _)).symm.trans
        (congrArg (fun t : Arrow _ => ComposableArrows.mk₁ t.hom) (hθ a))
  have hvtx : ∀ x : C _⦋0⦌, ηC.app _ x = nerveEquiv.symm (HomotopyCategory.mk x) := fun x =>
    nerveEquiv.injective ((congrArg Arrow.leftFunc.obj (hηC (Edge.id x))).trans
      (nerveEquiv.apply_symm_apply _).symm)
  let α : F' ⟶ G' := HomotopyCategory.mkNatTrans (F := F') (G := G')
    (fun x => HomotopyCategory.homMk (e x).toTruncated) (fun x y a => by
      have hF : F'.map (HomotopyCategory.homMk a) =
          HomotopyCategory.homMk (a.map ((truncation 2).map F)) :=
        Truncated.mapHomotopyCategory_homMk _ _
      have hG : G'.map (HomotopyCategory.homMk a) =
          HomotopyCategory.homMk (a.map ((truncation 2).map G)) :=
        Truncated.mapHomotopyCategory_homMk _ _
      rw [hF, hG]
      exact (hnat (Edge.ofTruncated a)).symm)
  have hsq : ∀ (R : C ⟶ P),
      ηC ≫ nerveMap (mapHomotopyCategory ((truncation 2).map R)) = R ≫ η := fun R => by
    refine hom_ext_of_app_one fun s => ?_
    let a : Edge (C.δ 1 s) (C.δ 0 s) := Edge.mk' s
    change (nerveMap _).app _ (ηC.app _ a.edge) = η.app _ (a.map R).edge
    rw [hedge ηC hηC a, hedge η hη (a.map R)]
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine (Truncated.mapHomotopyCategory_homMk _ _).trans ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  let W₀ : (C ⊗ Δ[1]).Subcomplex := Subcomplex.range (ι₀ : C ⟶ C ⊗ Δ[1])
  let W₁ : (C ⊗ Δ[1]).Subcomplex := Subcomplex.range (ι₁ : C ⟶ C ⊗ Δ[1])
  have bsq : Subcomplex.BicartSq (W₀ ⊓ W₁) W₀ W₁ (W₀ ⊔ W₁) := ⟨rfl, rfl⟩
  have hemp : IsEmpty (((W₀ ⊓ W₁ : (C ⊗ Δ[1]).Subcomplex) : SSet.{u}) _⦋0⦌) := by
    refine ⟨fun w ↦ ?_⟩
    obtain ⟨w, ⟨x, hx⟩, ⟨y, hy⟩⟩ := w
    have h01 : stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2) = stdSimplex.obj₀Equiv.symm 1 :=
      (congrArg Prod.snd ((ι₀_app_zero x).symm.trans (hx.trans
        (hy.symm.trans (ι₁_app_zero y)))))
    exact absurd (stdSimplex.obj₀Equiv.symm.injective h01) (by decide)
  let θ : ((W₀ ⊔ W₁ : (C ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⟶ P :=
    bsq.isPushout.desc (W₀.ι ≫ fst _ _ ≫ F) (W₁.ι ≫ fst _ _ ≫ G)
      (hom_ext_of_isEmpty_vertex _ _)
  let b : C ⊗ Δ[1] ⟶ nerve ((truncation 2).obj P).HomotopyCategory :=
    (ηC ▷ Δ[1]) ≫ nerveHomotopy α
  have hb₀ : ι₀ ≫ b = F ≫ η := by
    rw [ι₀_comp_assoc, ι₀_nerveHomotopy]
    exact hsq F
  have hb₁ : ι₁ ≫ b = G ≫ η := by
    rw [ι₁_comp_assoc, ι₁_nerveHomotopy]
    exact hsq G
  have hθ₀ : Subcomplex.homOfLE bsq.le₂₄ ≫ θ = W₀.ι ≫ fst _ _ ≫ F :=
    bsq.isPushout.inl_desc _ _ _
  have hθ₁ : Subcomplex.homOfLE bsq.le₃₄ ≫ θ = W₁.ι ≫ fst _ _ ≫ G :=
    bsq.isPushout.inr_desc _ _ _
  have sq : CommSq θ (W₀ ⊔ W₁ : (C ⊗ Δ[1]).Subcomplex).ι η b := ⟨by
    apply bsq.isPushout.hom_ext
    · rw [reassoc_of% hθ₀, ← cancel_epi (Subcomplex.toRange (ι₀ : C ⟶ C ⊗ Δ[1]))]
      exact (ι₀_fst_assoc C (F ≫ η)).trans hb₀.symm
    · rw [reassoc_of% hθ₁, ← cancel_epi (Subcomplex.toRange (ι₁ : C ⟶ C ⊗ Δ[1]))]
      exact (ι₁_fst_assoc C (G ≫ η)).trans hb₁.symm⟩
  have := hlift _ (monomorphisms.infer_property (W₀ ⊔ W₁ : (C ⊗ Δ[1]).Subcomplex).ι)
  have e₀ : (ι₀ : C ⟶ C ⊗ Δ[1]) = (Subcomplex.toRange ι₀ ≫ Subcomplex.homOfLE bsq.le₂₄) ≫
      (W₀ ⊔ W₁ : (C ⊗ Δ[1]).Subcomplex).ι := rfl
  have e₁ : (ι₁ : C ⟶ C ⊗ Δ[1]) = (Subcomplex.toRange ι₁ ≫ Subcomplex.homOfLE bsq.le₃₄) ≫
      (W₀ ⊔ W₁ : (C ⊗ Δ[1]).Subcomplex).ι := rfl
  have h₀ : ι₀ ≫ sq.lift = F := by
    rw [e₀, Category.assoc, sq.fac_left, Category.assoc, hθ₀]
    exact ι₀_fst_assoc C F
  have h₁ : ι₁ ≫ sq.lift = G := by
    rw [e₁, Category.assoc, sq.fac_left, Category.assoc, hθ₁]
    exact ι₁_fst_assoc C G
  refine ⟨sq.lift, h₀, h₁, fun x => Arrow.mk_injective _ _ ?_⟩
  refine (congrArg (fun t : ComposableArrows _ 1 => Arrow.mk t.hom)
    ((hedge η hη (component sq.lift h₀ h₁ x)).symm.trans ?_ :
      ComposableArrows.mk₁ (HomotopyCategory.homMk (component sq.lift h₀ h₁ x).toTruncated) =
        ComposableArrows.mk₁ (HomotopyCategory.homMk (e x).toTruncated)))
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  rw [Category.assoc, sq.fac_right]
  change SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ (ηC ▷ Δ[1]) ≫ nerveHomotopy α) = _
  rw [← Category.assoc, lift_whiskerRight, const_comp, hvtx, component_nerveHomotopy]
  rfl

variable {B : Type u} [Category.{v} B] {C D : SSet.{max u v}} [Quasicategory D]

/-- Two maps whose values lie in a class with discrete mapping spaces and that are related, over
the nerve of a category, by vertical invertible edges, natural in the homotopy category, are
naturally equivalent over that base. -/
theorem areNaturallyEquivalentOver_of_discrete (q : D ⟶ nerve B) (Q : Set (D _⦋0⦌))
    (hfill : ∀ (x y : (InfinityCat.fullSubcomplex D Q : SSet.{max u v}) _⦋0⦌) (n : ℕ)
      (β : (∂Δ[n + 2] : SSet.{max u v}) ⟶ (InfinityCat.fullSubcomplex D Q : SSet.{max u v}).mapSpace
        x y),
      ∃ σ : Δ[n + 2] ⟶ (InfinityCat.fullSubcomplex D Q : SSet.{max u v}).mapSpace x y,
        ∂Δ[n + 2].ι ≫ σ = β)
    (F G : C ⟶ D) (hF : ∀ x, F.app _ x ∈ Q) (hG : ∀ x, G.app _ x ∈ Q) (hq : F ≫ q = G ≫ q)
    (e : ∀ x : C _⦋0⦌, Edge (F.app _ x) (G.app _ x))
    (hvert : ∀ x, q.app _ (e x).edge = (nerve B).σ 0 (q.app _ (F.app _ x)))
    (hinv : ∀ x, IsIso (HomotopyCategory.homMk (e x).toTruncated))
    (hnat : ∀ {x y : C _⦋0⦌} (a : Edge x y),
      HomotopyCategory.homMk (e x).toTruncated ≫ HomotopyCategory.homMk (a.map G).toTruncated =
        HomotopyCategory.homMk (a.map F).toTruncated ≫ HomotopyCategory.homMk (e y).toTruncated) :
    AreNaturallyEquivalentOver q F G := by
  have := innerFibration_of_quasicategory_nerve q
  have hι : IsFullyFaithful (InfinityCat.fullSubcomplex D Q).ι := isFullyFaithful_fullSubcomplex_ι Q
  let j := mapHomotopyCategory ((truncation 2).map (InfinityCat.fullSubcomplex D Q).ι)
  have hfF : Subcomplex.range F ≤ InfinityCat.fullSubcomplex D Q := range_le_fullSubcomplex F hF
  have hfG : Subcomplex.range G ≤ InfinityCat.fullSubcomplex D Q := range_le_fullSubcomplex G hG
  let F₁ := Subcomplex.lift F hfF
  let G₁ := Subcomplex.lift G hfG
  have hmem : ∀ x, (e x).edge ∈ (InfinityCat.fullSubcomplex D Q).obj (op ⦋1⦌) := fun x v => by
    obtain rfl | rfl : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
      obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
        ⟨v.toOrderHom 0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun a => congrArg v.toOrderHom (Subsingleton.elim (α := Fin 1) a 0)))⟩
      fin_cases i
      · exact Or.inl (by ext a; fin_cases a; rfl)
      · exact Or.inr (by ext a; fin_cases a; rfl)
    · exact ((e x).src_eq.symm ▸ hF x :)
    · exact ((e x).tgt_eq.symm ▸ hG x :)
  let e₁ : ∀ x, Edge (F₁.app _ x) (G₁.app _ x) := fun x =>
    Edge.mk ⟨(e x).edge, hmem x⟩ (Subtype.ext (e x).src_eq) (Subtype.ext (e x).tgt_eq)
  have hj : ∀ {x y : (InfinityCat.fullSubcomplex D Q : SSet.{max u v}) _⦋0⦌} (a : Edge x y),
      j.map (HomotopyCategory.homMk a.toTruncated) =
        HomotopyCategory.homMk (a.map (InfinityCat.fullSubcomplex D Q).ι).toTruncated := fun a =>
    Truncated.mapHomotopyCategory_homMk _ _
  obtain ⟨h, h₀, h₁, hh⟩ := exists_transformation_of_natural hfill F₁ G₁ e₁ (fun {x y} a =>
    (MappingClass.bijective_map_of_isHomotopyEquivalence _ (isFullyFaithful_iff.1 hι _ _)).1 (by
      change j.map _ = j.map _
      rw [j.map_comp, j.map_comp, hj, hj, hj, hj]
      exact hnat a))
  have hc : ∀ x, HomotopyCategory.homMk
      (component (h ≫ (InfinityCat.fullSubcomplex D Q).ι) (f := F) (g := G)
        (by rw [reassoc_of% h₀]; rfl) (by rw [reassoc_of% h₁]; rfl) x).toTruncated =
      HomotopyCategory.homMk (e x).toTruncated := fun x => by
    refine Eq.trans ?_ ((hj _).symm.trans ((congrArg j.map (hh x)).trans (hj _)))
    refine congrArg HomotopyCategory.homMk (congrArg Edge.toTruncated (Edge.ext ?_))
    exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _)
  refine areNaturallyEquivalentOver_of_transformation (h ≫ (InfinityCat.fullSubcomplex D Q).ι)
    ?_ ?_ ?_
    ((MapEdge.isInvertibleTransformation_iff _ _ _).2 fun x => hc x ▸ hinv x)
  · rw [reassoc_of% h₀]; rfl
  · rw [reassoc_of% h₁]; rfl
  · refine cylinder_hom_ext ?_ ?_ fun x => ?_
    · rw [Category.assoc, reassoc_of% h₀, ι₀_fst_assoc]
      rfl
    · rw [Category.assoc, reassoc_of% h₁, ι₁_fst_assoc, hq]
      rfl
    · rw [← component_eq_app_σ, ← component_eq_app_σ, component_fst_comp]
      have key : ∀ {a b a' b' : D _⦋0⦌} (d : Edge a b) (d' : Edge a' b'),
          Arrow.mk ((indexFunctor q).map (HomotopyCategory.homMk d.toTruncated)) =
            Arrow.mk ((indexFunctor q).map (HomotopyCategory.homMk d'.toTruncated)) →
          q.app _ d.edge = q.app _ d'.edge := fun d d' hd => by
        rw [indexFunctor_map, indexFunctor_map] at hd
        exact (mk₁_arrowBelow (p := q) d).symm.trans
          ((congrArg (fun t : Arrow _ => ComposableArrows.mk₁ t.hom) hd).trans
            (mk₁_arrowBelow (p := q) d'))
      refine Eq.trans ?_ ((key _ _ (congrArg (fun m => Arrow.mk ((indexFunctor q).map m))
        (hc x))).trans (hvert x))
      exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
        (SSet.yonedaEquiv_comp _ _)

end LanglandsTheory
