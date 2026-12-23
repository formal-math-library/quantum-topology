import Canon.HigherFusion.Condensation.Free
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.LoopingReplacement
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal

/-!
# Coherent transformations into a full subobject

A coherent transformation into an n-uple simplicial space all of whose values at objects lie in a
set of path components factors through the full subobject on them, and only such a one does. So
the coherent transformations into the full subobject are a union of path components of those into
the whole space.

## Main definitions

* `HigherFusion.objectComponents F X S`: the components of transformations with objects in `S`.

## Main results

* `HigherFusion.postcomp_fullSubι_mem`
* `HigherFusion.exists_postcomp_fullSubι_eq`
* `HigherFusion.isIso_toObjectComponents`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace HigherFusion

variable {n : ℕ} {F X : NUpleSimplicialSpace.{u} n}

/-- The components of transformations `F ⟶ X` all of whose values at objects lie in `S`. -/
def objectComponents (F X : NUpleSimplicialSpace.{u} n)
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))) : Set (SSet.π₀ (coherentNat F X)) :=
  {c | ∀ p : F.Obj, SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) p) c ∈ S}

variable {S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))}

/-- At a vertex, the value of a family on a chain is that on its vertex, carried along the
chain. -/
theorem CoherentFamily.app_vertex {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}
    (φ : (coherentNat F G) _⦋0⦌) {m : ℕ} (σ : ComposableArrows D m) (j : Fin (m + 1))
    (p : (F.obj σ.left) _⦋0⦌) (e : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ((φ.1 m σ).app (op ⦋0⦌) (p, SSet.stdSimplex.obj₀Equiv.symm j, e)) =
      (G.map (σ.map (homOfLE (Fin.le_last j)))).app (op ⦋0⦌)
        ((coherentNat.evalAt (σ.obj j) ((F.map (σ.map (homOfLE (Fin.zero_le j)))).app _ p)).app _
          φ) := by
  have hθ : (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).toOrderHom (0 : Fin 1) = j := rfl
  have h := φ.2.eq_of_eq (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) σ
    (τ := ComposableArrows.mk₀ (σ.obj j)) (ComposableArrows.ext₀ rfl)
    (σ.map (homOfLE (Fin.zero_le j))) (σ.map (homOfLE (Fin.le_last j)))
    (Category.comp_id _).symm (Category.id_comp _).symm
  have h' := congrArg
    (fun t => t.app (op ⦋0⦌) (p, SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1), e)) h
  have hv : (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
        (SSet.stdSimplex.obj₀Equiv.symm j : (Δ[m] : SSet.{u}) _⦋0⦌) := by
    refine SSet.stdSimplex.objEquiv.injective ?_
    ext i
    fin_cases i
    rfl
  refine ((congrArg (fun t => (φ.1 m σ).app (op ⦋0⦌) (p, t, e)) hv.symm).trans h'.symm).trans ?_
  refine congrArg ((G.map (σ.map (homOfLE (Fin.le_last j)))).app (op ⦋0⦌)) ?_
  obtain rfl : e = SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
  refine congrArg ((φ.1 0 (ComposableArrows.mk₀ (σ.obj j))).app (op ⦋0⦌)) ?_
  exact Prod.ext ((SSet.yonedaEquiv_const _).symm) (Prod.ext ((SSet.yonedaEquiv_const _).symm)
    (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))

/-- **Transformations with objects in `S`.** All values of a coherent family with objects in `S`
lie in the full subobject on `S`. -/
theorem CoherentFamily.mem_fullSubLevel {L : SimplexCategoryᵒᵖ}
    (φ : (coherentNat F X).obj L)
    (h : φ ∈ (componentsSubcomplex _ (objectComponents F X S)).obj L) {m : ℕ}
    (σ : ComposableArrows (Fin n → SimplexCategory)ᵒᵖ m) {J : SimplexCategoryᵒᵖ}
    (z : (F.obj σ.left ⊗ Δ[m] ⊗ SSet.stdSimplex.obj L.unop).obj J) :
    (φ.1 m σ).app J z ∈ (fullSubLevel X S σ.right.unop).obj J := by
  intro v i
  rw [vertex, ← NatTrans.naturality_apply (X.map v.op), ← NatTrans.naturality_apply (φ.1 m σ)]
  obtain ⟨p, t, l⟩ := z
  let θ := (SimplexCategory.const ⦋0⦌ J.unop i).op
  let q : Fin (L.unop.len + 1) := SSet.stdSimplex.obj₀Equiv ((SSet.stdSimplex.obj L.unop).map θ l)
  obtain ⟨j, hj⟩ : ∃ j, SSet.stdSimplex.obj₀Equiv.symm j = (Δ[m] : SSet.{u}).map θ t :=
    ⟨SSet.stdSimplex.obj₀Equiv ((Δ[m] : SSet.{u}).map θ t), Equiv.symm_apply_apply _ _⟩
  -- the vertex `q` of the family
  let ψ : (coherentNat F X) _⦋0⦌ := vertex φ q
  have hψ : SSet.π₀.mk ψ ∈ objectComponents F X S := h q
  have e : (φ.1 m σ).app (op ⦋0⦌) ((F.obj σ.left).map θ p, (Δ[m] : SSet.{u}).map θ t,
      (SSet.stdSimplex.obj L.unop).map θ l) =
      (ψ.1 m σ).app (op ⦋0⦌) ((F.obj σ.left).map θ p, SSet.stdSimplex.obj₀Equiv.symm j,
        SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) := by
    rw [hj]
    refine congrArg (fun w => (φ.1 m σ).app (op ⦋0⦌) (_, _, w)) ?_
    refine SSet.stdSimplex.obj₀Equiv.injective ?_
    rfl
  change SSet.π₀.mk ((X.map v.op).app (op ⦋0⦌) ((φ.1 m σ).app (op ⦋0⦌) ((F.obj σ.left).map θ p,
      (Δ[m] : SSet.{u}).map θ t, (SSet.stdSimplex.obj L.unop).map θ l))) ∈ S
  rw [e, CoherentFamily.app_vertex]
  have e' := coherentNat.π₀_mk_evalAt_map ψ
    (σ.map (homOfLE (Fin.le_last j)) ≫ v.op) ((F.map (σ.map (homOfLE (Fin.zero_le j)))).app _
      ((F.obj σ.left).map θ p))
  rw [X.map_comp] at e'
  exact e' ▸ hψ _

/-- The transformations into the full subobject have objects in `S`. -/
theorem postcomp_fullSubι_mem {L : SimplexCategoryᵒᵖ}
    (φ : (coherentNat F (fullSub X S)).obj L) :
    (coherentNat.postcomp F (fullSubι X S)).app L φ ∈
      (componentsSubcomplex _ (objectComponents F X S)).obj L := by
  intro i p
  rw [vertex, ← NatTrans.naturality_apply (coherentNat.postcomp F (fullSubι X S)), SSet.mapπ₀_mk]
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    (coherentNat.postcomp_evalAt (F := F) (fullSubι X S) (op (zeroIndex n)) p) (op ⦋0⦌))
    ((coherentNat F (fullSub X S)).map (SimplexCategory.const ⦋0⦌ L.unop i).op φ)
  refine (congrArg (fun t => SSet.π₀.mk t ∈ S) e).mpr ?_
  have hm := ((coherentNat.evalAt (op (zeroIndex n)) p).app _
    ((coherentNat F (fullSub X S)).map (SimplexCategory.const ⦋0⦌ L.unop i).op φ)).2 (𝟙 _) 0
  rw [op_id, CategoryTheory.Functor.map_id] at hm
  change SSet.π₀.mk (vertex _ 0) ∈ S at hm
  rwa [vertex, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
    CategoryTheory.Functor.map_id] at hm

/-- The comparison from the transformations into the full subobject to the union of components. -/
def toObjectComponents (F X : NUpleSimplicialSpace.{u} n)
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))) :
    coherentNat F (fullSub X S) ⟶ componentsSubcomplex _ (objectComponents F X S) where
  app L := ↾fun φ => ⟨(coherentNat.postcomp F (fullSubι X S)).app L φ, postcomp_fullSubι_mem φ⟩
  naturality _ _ _ := rfl

/-- A transformation with objects in `S` factors through the full subobject. -/
theorem exists_postcomp_fullSubι_eq {L : SimplexCategoryᵒᵖ} (φ : (coherentNat F X).obj L)
    (h : φ ∈ (componentsSubcomplex _ (objectComponents F X S)).obj L) :
    ∃ ψ, (coherentNat.postcomp F (fullSubι X S)).app L ψ = φ := by
  refine ⟨⟨fun m σ =>
    { app := fun J => ↾fun z => ⟨(φ.1 m σ).app J z, CoherentFamily.mem_fullSubLevel φ h σ z⟩
      naturality := fun J J' θ => by
        refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_
        exact NatTrans.naturality_apply (φ.1 m σ) θ z }, ?_⟩, rfl⟩
  intro k m θ σ
  ext J z
  refine Subtype.ext ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (φ.2 k m θ σ) J) z
  exact h

/-- The transformations into the full subobject are those with objects in `S`. -/
instance isIso_toObjectComponents (F X : NUpleSimplicialSpace.{u} n)
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))) : IsIso (toObjectComponents F X S) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun L => (isIso_iff_bijective _).2 ⟨fun φ φ' h => ?_, fun φ => ?_⟩
  · refine Subtype.ext (funext fun m => funext fun σ => ?_)
    ext J z
    exact Subtype.ext (congrArg (fun t => (t.1.1 m σ).app J z) h)
  · obtain ⟨ψ, hψ⟩ := exists_postcomp_fullSubι_eq φ.1 φ.2
    exact ⟨ψ, Subtype.ext hψ⟩

end HigherFusion
