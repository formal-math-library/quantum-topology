import Canon.Lemmas.InfinityCat.InterchangeComponents
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.UniversalArrowEdges

/-!
# The value of an exterior product on morphisms

Let `ev : M ⊗ x ⟶ x'` be an evaluation.  A morphism `φ : S ⟶ M` names `f : x ⟶ x'` when acting by
`φ` on `x` and evaluating is the unit constraint of `x` followed by `f`.  Let `ψ : S ⟶ N` name
`g : y ⟶ y'` in the same way.  Then the morphism `S ⟶ M ⊗ N` given by `φ` and `ψ` names the image
of `(f, g)` under `P` by the exterior product of the two evaluations.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 7.4.

## Main results

* `InfinityCat.exists_square_iff_homMk`: triangles with a common long edge.
* `InfinityCat.IsMappingObject.exists_square`: points of a mapping object name the morphisms.
* `InfinityCat.IsExternalEvaluation.IsComposite.exists_square`: the value on morphisms.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

open TwoCells (timesQCat)
open LocalizationExistence (pairEdge pairCompStruct)

/-- Triangles on two pairs of edges with a common long edge exist exactly when the composites
agree in the homotopy category. -/
theorem exists_square_iff_homMk {X : SSet.{u}} [Quasicategory X] {a b b' c : X _⦋0⦌}
    (f : Edge a b) (g : Edge b c) (f' : Edge a b') (g' : Edge b' c) :
    (∃ σ τ : X _⦋2⦌, X.δ 2 σ = f.edge ∧ X.δ 0 σ = g.edge ∧ X.δ 2 τ = f'.edge ∧
      X.δ 0 τ = g'.edge ∧ X.δ 1 σ = X.δ 1 τ) ↔
      HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
        HomotopyCategory.homMk f'.toTruncated ≫ HomotopyCategory.homMk g'.toTruncated := by
  constructor
  · rintro ⟨σ, τ, s₂, s₀, t₂, t₀, h⟩
    let r : Edge a c := Edge.mk (X.δ 1 σ)
      ((δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).trans ((congrArg (X.δ 1) s₂).trans f.src_eq))
      ((δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).symm.trans
        ((congrArg (X.δ 0) s₀).trans g.tgt_eq))
    exact ((TwoCells.nonempty_compStruct_iff f g r).1 ⟨Edge.CompStruct.mk σ s₂ s₀ rfl⟩).trans
      ((TwoCells.nonempty_compStruct_iff f' g' r).1 ⟨Edge.CompStruct.mk τ t₂ t₀ h.symm⟩).symm
  · intro h
    obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated)
    obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff f g r).2 hr.symm
    obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff f' g' r).2 (h.symm.trans hr.symm)
    exact ⟨σ.simplex, τ.simplex, σ.d₂, σ.d₀, τ.d₂, τ.d₀, σ.d₁.trans τ.d₁.symm⟩

/-- The component of a unit constraint as an edge. -/
noncomputable def IsUnitConstraint.edge {U C : SSet.{u}} {S : U _⦋0⦌} {a : U ⊗ C ⟶ C}
    {η : C ⊗ Δ[1] ⟶ C} (h : IsUnitConstraint S a η) (x : C _⦋0⦌) :
    Edge (a.app (op ⦋0⦌) (S, x)) x :=
  Edge.mk (componentSimplex η x)
    ((δ_one_component η x).trans ((congrArg (fun f : C ⟶ C => f.app (op ⦋0⦌) x) h.1).trans
      (congrArg (fun s => a.app (op ⦋0⦌) (s, x)) (const_app_zero S x))))
    ((δ_zero_component η x).trans (congrArg (fun f : C ⟶ C => f.app (op ⦋0⦌) x) h.2.1))

/-- **Points of a mapping object name the morphisms.** -/
theorem IsMappingObject.exists_square {U C : SSet.{u}} [Quasicategory U] [Quasicategory C]
    {S : U _⦋0⦌} {a : U ⊗ C ⟶ C} {η : C ⊗ Δ[1] ⟶ C} (hη : IsUnitConstraint S a η) {x x' : C _⦋0⦌}
    {M : U _⦋0⦌} {ev : Edge (a.app (op ⦋0⦌) (M, x)) x'} (h : IsMappingObject a x ev)
    (f : Edge x x') : ∃ φ : Edge S M, ∃ σ τ : C _⦋2⦌,
      C.δ 2 σ = a.app (op ⦋1⦌) (φ.edge, C.σ 0 x) ∧ C.δ 0 σ = ev.edge ∧
      C.δ 2 τ = componentSimplex η x ∧ C.δ 0 τ = f.edge ∧ C.δ 1 σ = C.δ 1 τ := by
  have : Quasicategory U.op := JoyalHorn.quasicategory_op
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (hη.edge x).toTruncated ≫ HomotopyCategory.homMk f.toTruncated)
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff (hη.edge x) f r).2 hr.symm
  obtain ⟨g, hg⟩ := IsUniversalArrow.exists_compStruct h (y := opObjEquiv.symm S)
    (opEdge (tensorWithEdge a x r))
  obtain ⟨φ, rfl⟩ := exists_opEdge_eq g
  obtain ⟨t⟩ := (nonempty_compStruct_opEdge_iff (Edge.map φ (tensorWith a x))
    (tensorWithEdge a x ev) (tensorWithEdge a x r)).1 hg
  refine ⟨φ, t.simplex, τ.simplex, t.d₂.trans ?_, t.d₀, τ.d₂, τ.d₀, t.d₁.trans τ.d₁.symm⟩
  exact congrArg (fun s => a.app (op ⦋1⦌) (φ.edge, s))
    (congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ => C.map k.op x) (Subsingleton.elim _ _))

variable {U C D T : SSet.QCat.{u}} {S : U.obj _⦋0⦌} {aU : U.obj ⊗ U.obj ⟶ U.obj}
  {ηU : U.obj ⊗ Δ[1] ⟶ U.obj} {aC : U.obj ⊗ C.obj ⟶ C.obj} {ηC : C.obj ⊗ Δ[1] ⟶ C.obj}
  {aD : U.obj ⊗ D.obj ⟶ D.obj} {ηD : D.obj ⊗ Δ[1] ⟶ D.obj} {aT : U.obj ⊗ T.obj ⟶ T.obj}
  {ηT : T.obj ⊗ Δ[1] ⟶ T.obj} {P : C.obj ⊗ D.obj ⟶ T.obj}

/-- **The value on morphisms.** -/
theorem IsExternalEvaluation.IsComposite.exists_square (hU : IsUnitConstraint S aU ηU)
    (hC : IsUnitConstraint S aC ηC) (hD : IsUnitConstraint S aD ηD) (hT : IsUnitConstraint S aT ηT)
    {M N : U.obj _⦋0⦌} {x x' : C.obj _⦋0⦌} {y y' : D.obj _⦋0⦌}
    {evC : Edge (aC.app (op ⦋0⦌) (M, x)) x'} {evD : Edge (aD.app (op ⦋0⦌) (N, y)) y'}
    {ε : Edge (aT.app (op ⦋0⦌) (aU.app (op ⦋0⦌) (M, N), P.app (op ⦋0⦌) (x, y)))
      (P.app (op ⦋0⦌) (x', y'))}
    (h : IsExternalEvaluation.IsComposite S aU ηU aC ηC aD ηD aT ηT P evC evD ε)
    {φ : Edge S M} {ψ : Edge S N} {f : Edge x x'} {g : Edge y y'}
    {χ : Edge S (aU.app (op ⦋0⦌) (M, N))}
    (hf : ∃ σ τ : C.obj _⦋2⦌, C.obj.δ 2 σ = aC.app (op ⦋1⦌) (φ.edge, C.obj.σ 0 x) ∧
      C.obj.δ 0 σ = evC.edge ∧ C.obj.δ 2 τ = componentSimplex ηC x ∧ C.obj.δ 0 τ = f.edge ∧
      C.obj.δ 1 σ = C.obj.δ 1 τ)
    (hg : ∃ σ τ : D.obj _⦋2⦌, D.obj.δ 2 σ = aD.app (op ⦋1⦌) (ψ.edge, D.obj.σ 0 y) ∧
      D.obj.δ 0 σ = evD.edge ∧ D.obj.δ 2 τ = componentSimplex ηD y ∧ D.obj.δ 0 τ = g.edge ∧
      D.obj.δ 1 σ = D.obj.δ 1 τ)
    (hχ : ∃ ρ : U.obj _⦋2⦌, U.obj.δ 2 ρ = componentSimplex ηU S ∧ U.obj.δ 0 ρ = χ.edge ∧
      U.obj.δ 1 ρ = aU.app (op ⦋1⦌) (φ.edge, ψ.edge)) :
    ∃ σ τ : T.obj _⦋2⦌,
      T.obj.δ 2 σ = aT.app (op ⦋1⦌) (χ.edge, T.obj.σ 0 (P.app (op ⦋0⦌) (x, y))) ∧
      T.obj.δ 0 σ = ε.edge ∧ T.obj.δ 2 τ = componentSimplex ηT (P.app (op ⦋0⦌) (x, y)) ∧
      T.obj.δ 0 τ = P.app (op ⦋1⦌) (f.edge, g.edge) ∧ T.obj.δ 1 σ = T.obj.δ 1 τ := by
  have : Quasicategory T.obj := T.property
  have : Quasicategory U.obj := U.property
  obtain ⟨θ, hθ, ρ₀, s₂, s₀, s₁⟩ := h
  obtain ⟨σC, τC, c₂, c₀, c₂', c₀', hc⟩ := hf
  obtain ⟨σD, τD, d₂, d₀, d₂', d₀', hd⟩ := hg
  obtain ⟨ρ, r₂, r₀, r₁⟩ := hχ
  let p := P.app (op ⦋0⦌) (x, y)
  let F := interchangeSource aU aT P
  let G := interchangeTarget aC aD P
  let e₀ := TwoCells.componentEdge (f := F) (g := G) θ hθ.1 hθ.2.1 ((S, S), (x, y))
  let e₁ := TwoCells.componentEdge (f := F) (g := G) θ hθ.1 hθ.2.1 ((M, N), (x, y))
  let κ := pairEdge (pairEdge φ ψ) (pairEdge (Edge.id x) (Edge.id y))
  let q := (pairEdge evC evD).map P
  let r := (pairEdge f g).map P
  let u := (pairEdge (hC.edge x) (hD.edge y)).map P
  let v := (pairEdge (hU.edge S) (Edge.id p)).map aT
  let w := (pairEdge χ (Edge.id p)).map aT
  refine (exists_square_iff_homMk w ε (hT.edge p) r).2 ?_
  -- naturality of the interchange
  have h₁ : HomotopyCategory.homMk (κ.map F.hom).toTruncated ≫
      HomotopyCategory.homMk e₁.toTruncated = HomotopyCategory.homMk e₀.toTruncated ≫
        HomotopyCategory.homMk (κ.map G.hom).toTruncated := by
    have k := TwoCells.app_natural (TwoCells.twoCell (f := F) (g := G) θ hθ.1 hθ.2.1)
      (HomotopyCategory.homMk κ.toTruncated)
    refine (congrArg₂ (· ≫ ·) (Truncated.mapHomotopyCategory_homMk _ _)
      (TwoCells.app_twoCell _ _ _ _)).symm.trans (k.trans ?_)
    exact congrArg₂ (· ≫ ·) (TwoCells.app_twoCell _ _ _ _) (Truncated.mapHomotopyCategory_homMk _ _)
  have h₂ : HomotopyCategory.homMk e₁.toTruncated ≫ HomotopyCategory.homMk q.toTruncated =
      HomotopyCategory.homMk ε.toTruncated :=
    (TwoCells.nonempty_compStruct_iff e₁ q ε).1 ⟨Edge.CompStruct.mk ρ₀ s₂ s₀ s₁⟩
  have h₃ : HomotopyCategory.homMk (κ.map G.hom).toTruncated ≫
      HomotopyCategory.homMk q.toTruncated =
        HomotopyCategory.homMk u.toTruncated ≫ HomotopyCategory.homMk r.toTruncated := by
    refine (exists_square_iff_homMk (κ.map G.hom) q u r).1
      ⟨P.app (op ⦋2⦌) (σC, σD), P.app (op ⦋2⦌) (τC, τD), ?_, ?_, ?_, ?_, ?_⟩
    · exact (δ_naturality_apply P 2 _).symm.trans
        (congrArg₂ (fun s t => P.app (op ⦋1⦌) (s, t)) c₂ d₂)
    · exact (δ_naturality_apply P 0 _).symm.trans
        (congrArg₂ (fun s t => P.app (op ⦋1⦌) (s, t)) c₀ d₀)
    · exact (δ_naturality_apply P 2 _).symm.trans
        (congrArg₂ (fun s t => P.app (op ⦋1⦌) (s, t)) c₂' d₂')
    · exact (δ_naturality_apply P 0 _).symm.trans
        (congrArg₂ (fun s t => P.app (op ⦋1⦌) (s, t)) c₀' d₀')
    · exact (δ_naturality_apply P 1 _).symm.trans
        ((congrArg₂ (fun s t => P.app (op ⦋1⦌) (s, t)) hc hd).trans
          (δ_naturality_apply P 1 ((τC, τD) : (C.obj ⊗ D.obj : SSet.{u}) _⦋2⦌)))
  have h₄ : HomotopyCategory.homMk v.toTruncated ≫ HomotopyCategory.homMk (hT.edge p).toTruncated =
      HomotopyCategory.homMk e₀.toTruncated ≫ HomotopyCategory.homMk u.toTruncated :=
    (exists_square_iff_homMk v (hT.edge p) e₀ u).1 (hθ.2.2.2 x y)
  have h₅ : HomotopyCategory.homMk v.toTruncated ≫ HomotopyCategory.homMk w.toTruncated =
      HomotopyCategory.homMk (κ.map F.hom).toTruncated := by
    have k := (TwoCells.nonempty_compStruct_iff v w
      ((pairEdge ((pairEdge φ ψ).map aU) (Edge.id p)).map aT)).1
        ⟨(pairCompStruct (Edge.CompStruct.mk (e₀₁ := hU.edge S) (e₁₂ := χ)
          (e₀₂ := (pairEdge φ ψ).map aU) ρ r₂ r₀ r₁) (Edge.CompStruct.idComp (Edge.id p))).map aT⟩
    refine k.trans (congrArg (fun e => HomotopyCategory.homMk (Edge.toTruncated e)) (Edge.ext ?_))
    exact congrArg (fun t => aT.app (op ⦋1⦌) (aU.app (op ⦋1⦌) (φ.edge, ψ.edge), t))
      (σ_naturality_apply P 0 ((x, y) : (C.obj ⊗ D.obj : SSet.{u}) _⦋0⦌)).symm
  have hv : IsIso (HomotopyCategory.homMk v.toTruncated) :=
    (isInvertibleEdge_iff_isIso_class v).1 ((Operators.isInvertibleEdge_of_fst_snd _
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' (componentSimplex ηU S)) rfl (hU.2.2 S))
      (isInvertibleEdge_of_edge_eq (f := Edge.id p) rfl (isInvertibleEdge_id _))).map aT)
  refine (cancel_epi (HomotopyCategory.homMk v.toTruncated)).1 ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg₂ (· ≫ ·) h₅ h₂.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₄.symm).trans (Category.assoc _ _ _))

end InfinityCat
