/-
Unions of graph claspers: those of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Union
import Canon.Published2.GraphClasper.Union

/-!
# Unions of graph claspers

The proofs and the official files each form the union of two disjoint graph claspers.  A graph
clasper of the proofs is given by charts, an official one by a surface with an atlas of star charts,
and an atlas turns an official clasper into one of the proofs.  This file shows that the two unions
correspond: the atlases of two disjoint official claspers form together an atlas of the official
union, and the clasper of the proofs given by this atlas is the union, in the sense of the proofs,
of those given by the two atlases, with the constituents in another order.

## Main result

* `Published2.Links.GraphClasper.exists_union_toOtherClasper`
-/

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.GraphClasper

open Clasper (IsAtlas kindOf sumInl sumInr placeInl placeInr sumEnds sumChart chartDomain
  constituentEquiv endPlace)
open Clasper.ModelBridge (forthModel)

section Index

variable {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}

/-- The constituents of two decomposed surfaces together are those of the first and those of the
second. -/
theorem bijective_sumInl_sumInr : Bijective (Sum.elim sumInl sumInr :
    (Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁) ⊕ (Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂) →
      Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂)) :=
  ⟨Clasper.sumInl_injective.sumElim Clasper.sumInr_injective Clasper.sumInl_ne_sumInr,
    Clasper.forall_sumConstituent (fun c => ⟨.inl c, rfl⟩) fun c => ⟨.inr c, rfl⟩⟩

/-- The constituents of two decomposed surfaces, numbered one surface after the other, and
numbered kind by kind. -/
theorem exists_renumbering : ∃ σ : Fin (a₁ + (b₁ + c₁) + (a₂ + (b₂ + c₂))) ≃
      Fin (a₁ + a₂ + (b₁ + b₂ + (c₁ + c₂))),
    (∀ v, constituentEquiv _ _ _ (σ (finSumFinEquiv (.inl v))) =
      sumInl (constituentEquiv a₁ b₁ c₁ v)) ∧
    ∀ v, constituentEquiv _ _ _ (σ (finSumFinEquiv (.inr v))) =
      sumInr (constituentEquiv a₂ b₂ c₂ v) := by
  refine ⟨finSumFinEquiv.symm.trans (((constituentEquiv a₁ b₁ c₁).sumCongr
    (constituentEquiv a₂ b₂ c₂)).trans ((Equiv.ofBijective _ bijective_sumInl_sumInr).trans
      (constituentEquiv _ _ _).symm)), fun v => ?_, fun v => ?_⟩
  all_goals
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rfl

/-- A constituent of the first surface keeps its kind. -/
theorem kindOf_sumInl (c : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁) :
    kindOf (sumInl c : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂)) = kindOf c := by
  rcases c with l | d | v <;> rfl

/-- A constituent of the second surface keeps its kind. -/
theorem kindOf_sumInr (c : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂) :
    kindOf (sumInr c : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂)) = kindOf c := by
  rcases c with l | d | v <;> rfl

/-- The place of an end of a constituent of the first surface. -/
theorem endPlace_sumInl (c : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁) (j : Fin (kindOf c).numEnds)
    (j' : Fin (kindOf (sumInl c : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂))).numEnds)
    (h : (j : ℕ) = j') : endPlace (sumInl c) j' = placeInl (endPlace c j) := by
  rcases c with l | d | v
  · rfl
  · rfl
  · obtain rfl : j = j' := Fin.ext h
    rfl

/-- The place of an end of a constituent of the second surface. -/
theorem endPlace_sumInr (c : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂) (j : Fin (kindOf c).numEnds)
    (j' : Fin (kindOf (sumInr c : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂))).numEnds)
    (h : (j : ℕ) = j') : endPlace (sumInr c) j' = placeInr (endPlace c j) := by
  rcases c with l | d | v
  · rfl
  · rfl
  · obtain rfl : j = j' := Fin.ext h
    rfl

variable {e₁ e₂ : ℕ} {X : Type*}
  (ends₁ : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ × Fin 3 ≃ Fin e₁ × Bool)
  (ends₂ : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ × Fin 3 ≃ Fin e₂ × Bool)
  (χ₁ : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ → ℝ × ℂ → X) (χ₂ : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ → ℝ × ℂ → X)

/-- The place at an end of an edge of the first surface. -/
theorem sumEnds_symm_castAdd (e : Fin e₁) (b : Bool) :
    (sumEnds ends₁ ends₂).symm (Fin.castAdd e₂ e, b) = placeInl (ends₁.symm (e, b)) := by
  rw [Equiv.symm_apply_eq, Clasper.sumEnds_placeInl, Equiv.apply_symm_apply]

/-- The place at an end of an edge of the second surface. -/
theorem sumEnds_symm_natAdd (e : Fin e₂) (b : Bool) :
    (sumEnds ends₁ ends₂).symm (Fin.natAdd e₁ e, b) = placeInr (ends₂.symm (e, b)) := by
  rw [Equiv.symm_apply_eq, Clasper.sumEnds_placeInr, Equiv.apply_symm_apply]

/-- The band of an edge of the first surface. -/
theorem bandChart_castAdd (e : Fin e₁) :
    IsAtlas.bandChart (sumEnds ends₁ ends₂) (sumChart χ₁ χ₂) (Fin.castAdd e₂ e) =
      IsAtlas.bandChart ends₁ χ₁ e := by
  funext q
  rw [IsAtlas.bandChart, sumEnds_symm_castAdd, Clasper.endConstituent_placeInl,
    Clasper.endSlot_placeInl, Clasper.sumChart_sumInl]
  rfl

/-- The band of an edge of the second surface. -/
theorem bandChart_natAdd (e : Fin e₂) :
    IsAtlas.bandChart (sumEnds ends₁ ends₂) (sumChart χ₁ χ₂) (Fin.natAdd e₁ e) =
      IsAtlas.bandChart ends₂ χ₂ e := by
  funext q
  rw [IsAtlas.bandChart, sumEnds_symm_natAdd, Clasper.endConstituent_placeInr,
    Clasper.endSlot_placeInr, Clasper.sumChart_sumInr]
  rfl

end Index

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}

/-- **The unions of graph claspers agree.**  Let `G₁` and `G₂` be disjoint official graph claspers
with atlases `h₁` and `h₂` that cover disjoint sets; by
`Published2.GraphClasper.exists_isSurgeryTube_disjoint` there are such atlases.  Together they form
an atlas of the official union.  The clasper `P` of the proofs given by this atlas is the union, in
the sense of the proofs, of the claspers `P₁` and `P₂` given by `h₁` and `h₂`, up to the bijection
`σ` of the constituents: the kinds, the charts and the ends of the edges are the same. -/
theorem exists_union_toOtherClasper {G₁ G₂ : Clasper.GraphClasper o γ}
    (hG : Disjoint G₁.carrier G₂.carrier)
    {ends₁ : Fin G₁.numLeaves ⊕ Fin G₁.numDiskLeaves ⊕ Fin G₁.numNodes × Fin 3 ≃
      Fin G₁.numEdges × Bool} {twist₁ : Fin G₁.numEdges → Bool}
    {χ₁ : Fin G₁.numLeaves ⊕ Fin G₁.numDiskLeaves ⊕ Fin G₁.numNodes → ℝ × ℂ → M}
    {ends₂ : Fin G₂.numLeaves ⊕ Fin G₂.numDiskLeaves ⊕ Fin G₂.numNodes × Fin 3 ≃
      Fin G₂.numEdges × Bool} {twist₂ : Fin G₂.numEdges → Bool}
    {χ₂ : Fin G₂.numLeaves ⊕ Fin G₂.numDiskLeaves ⊕ Fin G₂.numNodes → ℝ × ℂ → M}
    (h₁ : IsAtlas o γ G₁.leaf G₁.diskLeaf G₁.node G₁.edge ends₁ twist₁ χ₁)
    (h₂ : IsAtlas o γ G₂.leaf G₂.diskLeaf G₂.node G₂.edge ends₂ twist₂ χ₂)
    (hd : Disjoint (⋃ c, χ₁ c '' chartDomain c) (⋃ c, χ₂ c '' chartDomain c)) :
    let P₁ := h₁.toOtherClasper forthModel
    let P₂ := h₂.toOtherClasper forthModel
    let G := Published2.GraphClasper.union G₁ G₂ hG
    ∃ (hP : Disjoint P₁.region P₂.region)
      (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge (sumEnds ends₁ ends₂)
        (Fin.append twist₁ twist₂) (sumChart χ₁ χ₂))
      (σ : Fin (P₁.union P₂ hP).numConstituents ≃
        Fin (h.toOtherClasper forthModel).numConstituents),
      let P := h.toOtherClasper forthModel
      (∀ v, P.kind (σ v) = P₁.unionKind P₂ v ∧
        P.constituentChart (σ v) = (P₁.union P₂ hP).constituentChart v) ∧
      P.edgeChart = (P₁.union P₂ hP).edgeChart ∧
      ∀ v (i : Fin (P₁.unionKind P₂ v).numEnds) (j : Fin (P.kind (σ v)).numEnds),
        (i : ℕ) = j → P.endEquiv ⟨σ v, j⟩ = P₁.unionEnds P₂ ⟨v, i⟩ := by
  intro P₁ P₂ G
  have hP : Disjoint P₁.region P₂.region :=
    hd.mono (h₁.region_toOtherClasper_subset _) (h₂.region_toOtherClasper_subset _)
  have h := h₁.sum h₂ fun c p c' p' hp hp' heq => disjoint_left.1 hd
    (mem_iUnion.2 ⟨c, p, hp, rfl⟩) (mem_iUnion.2 ⟨c', p', hp', heq.symm⟩)
  obtain ⟨σ, hl, hr⟩ := exists_renumbering (a₁ := G₁.numLeaves) (b₁ := G₁.numDiskLeaves)
    (c₁ := G₁.numNodes) (a₂ := G₂.numLeaves) (b₂ := G₂.numDiskLeaves) (c₂ := G₂.numNodes)
  have hplace : ∀ {c c' : Fin (G₁.numLeaves + G₂.numLeaves) ⊕
      Fin (G₁.numDiskLeaves + G₂.numDiskLeaves) ⊕ Fin (G₁.numNodes + G₂.numNodes)} (_ : c = c')
      (j : Fin (kindOf c).numEnds) (j' : Fin (kindOf c').numEnds), (j' : ℕ) = j →
        endPlace c j = endPlace c' j' := by
    rintro c _ rfl j j' e
    rw [Fin.ext e]
  let F (c) := sumChart χ₁ χ₂ c ∘ forthModel.chart (kindOf c) ∘ forthModel.squeeze (kindOf c)
  refine ⟨hP, h, σ, fun v => ?_, funext fun e => ?_, fun v i j hij => ?_⟩
  · obtain ⟨v | v, rfl⟩ := finSumFinEquiv.surjective v
    · refine ⟨(congrArg kindOf (hl v)).trans ((kindOf_sumInl _).trans
        (Canon.GraphClasper.unionKind_left v).symm), (congrArg F (hl v)).trans (Eq.trans ?_
          (congrArg (Sum.elim P₁.constituentChart P₂.constituentChart)
            (finSumFinEquiv.symm_apply_apply (.inl v))).symm)⟩
      show sumChart χ₁ χ₂ (sumInl _) ∘ _ = _
      rw [Clasper.sumChart_sumInl, kindOf_sumInl]
      rfl
    · refine ⟨(congrArg kindOf (hr v)).trans ((kindOf_sumInr _).trans
        (Canon.GraphClasper.unionKind_right v).symm), (congrArg F (hr v)).trans (Eq.trans ?_
          (congrArg (Sum.elim P₁.constituentChart P₂.constituentChart)
            (finSumFinEquiv.symm_apply_apply (.inr v))).symm)⟩
      show sumChart χ₁ χ₂ (sumInr _) ∘ _ = _
      rw [Clasper.sumChart_sumInr, kindOf_sumInr]
      rfl
  · obtain ⟨e | e, rfl⟩ := finSumFinEquiv.surjective e
    · refine Eq.trans ?_ (congrArg (Sum.elim P₁.edgeChart P₂.edgeChart)
        (finSumFinEquiv.symm_apply_apply (.inl e))).symm
      show IsAtlas.bandChart (sumEnds ends₁ ends₂) (sumChart χ₁ χ₂) (Fin.castAdd _ e) ∘
        forthModel.edge (Fin.append twist₁ twist₂ (Fin.castAdd _ e)) ∘ forthModel.edgeSqueeze = _
      rw [Fin.append_left, bandChart_castAdd]
      rfl
    · refine Eq.trans ?_ (congrArg (Sum.elim P₁.edgeChart P₂.edgeChart)
        (finSumFinEquiv.symm_apply_apply (.inr e))).symm
      show IsAtlas.bandChart (sumEnds ends₁ ends₂) (sumChart χ₁ χ₂) (Fin.natAdd _ e) ∘
        forthModel.edge (Fin.append twist₁ twist₂ (Fin.natAdd _ e)) ∘ forthModel.edgeSqueeze = _
      rw [Fin.append_right, bandChart_natAdd]
      rfl
  · show sumEnds ends₁ ends₂ (endPlace (constituentEquiv _ _ _ (σ v)) j) = _
    obtain ⟨v | v, rfl⟩ := finSumFinEquiv.surjective v
    · have hi : (P₁.unionKind P₂ (finSumFinEquiv (.inl v))).numEnds =
          (kindOf (constituentEquiv _ _ _ v)).numEnds :=
        congrArg _ (Canon.GraphClasper.unionKind_left v)
      have hj := congrArg (fun c => (kindOf c).numEnds) (hl v)
      exact ((congrArg (sumEnds ends₁ ends₂) ((hplace (hl v) j (Fin.cast hj j) rfl).trans
        (endPlace_sumInl _ (Fin.cast hi i) (Fin.cast hj j) hij))).trans
          (Clasper.sumEnds_placeInl _ _ _)).trans (Canon.GraphClasper.unionEnds_left v i).symm
    · have hi : (P₁.unionKind P₂ (finSumFinEquiv (.inr v))).numEnds =
          (kindOf (constituentEquiv _ _ _ v)).numEnds :=
        congrArg _ (Canon.GraphClasper.unionKind_right v)
      have hj := congrArg (fun c => (kindOf c).numEnds) (hr v)
      exact ((congrArg (sumEnds ends₁ ends₂) ((hplace (hr v) j (Fin.cast hj j) rfl).trans
        (endPlace_sumInr _ (Fin.cast hi i) (Fin.cast hj j) hij))).trans
          (Clasper.sumEnds_placeInr _ _ _)).trans (Canon.GraphClasper.unionEnds_right v i).symm

end Published2.Links.GraphClasper
