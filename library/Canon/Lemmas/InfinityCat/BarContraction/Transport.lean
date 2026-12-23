import Canon.Lemmas.InfinityCat.ModuleUnit.CylinderEnds
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Transport along natural transformations

Let `p : X ⟶ N(D)` be a coCartesian fibration and `f : F₀ ⟶ F₁`, `g : F₁ ⟶ F₂` natural
transformations of functors `C ⥤ D`.  Transport along `f ≫ g` of a map `K ⟶ X` over `F₀` agrees,
by an invertible homotopy over the constant one, with transport along `g` of its transport along
`f`.

See more: Lurie, *Higher topos theory*, Section 2.4.4 and Proposition 3.1.2.1.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_invertible_transport_trans`: composites.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C D : Type u} [Category.{0} C] [Category.{0} D] {K X : SSet.{u}} {p : X ⟶ nerve D}

/-- **Transport along a composite of transformations** is transport along the second of
transport along the first, up to an invertible homotopy over the constant one. -/
theorem IsCoCartesianFibration.exists_invertible_transport_trans
    (hp : IsCoCartesianFibration p) {F₀ F₁ F₂ : C ⥤ D} (f : F₀ ⟶ F₁) (g : F₁ ⟶ F₂) (k : F₀ ⟶ F₂)
    (hk : f ≫ g = k) (c : K ⟶ nerve C) {a h h' : K ⊗ Δ[1] ⟶ X}
    (hap : a ≫ p = c ▷ Δ[1] ≫ nerveHomotopy f)
    (ha : ∀ v : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ a)))
    (hhp : h ≫ p = c ▷ Δ[1] ≫ nerveHomotopy k)
    (hh : ∀ v : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h)))
    (hh'p : h' ≫ p = c ▷ Δ[1] ≫ nerveHomotopy g)
    (hh' : ∀ v : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h')))
    (h₀ : ι₀ ≫ h = ι₀ ≫ a) (h₁ : ι₀ ≫ h' = ι₁ ≫ a) :
    ∃ m : K ⊗ Δ[1] ⟶ X, ι₀ ≫ m = ι₁ ≫ h ∧ ι₁ ≫ m = ι₁ ≫ h' ∧
      m ≫ p = fst _ _ ≫ c ≫ nerveMap F₂ ∧ IsInvertibleTransformation m := by
  have hpi := hp.1
  have hsq : f ≫ g = k ≫ 𝟙 F₂ := by rw [hk, Category.comp_id]
  let B : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve D := c ▷ Δ[1] ▷ Δ[1] ≫ nerveSquare f (𝟙 F₂) k g hsq
  let A := cylinderEnds K
  obtain ⟨l, hl₁, hl₂, hl₃, hl₄⟩ := hp.exists_coCartesian_homotopy_of_mono A.ι a B
    (cylinderEnds.desc ![h, h'])
    (by rw [ι₀_comp_assoc, ι₀_nerveSquare, hap])
    (cylinderEnds.hom_ext fun j => by
      rw [cylinderEnds.incl_desc_assoc, ← comp_whiskerRight_assoc, cylinderEnds.incl_ι,
        ← comp_whiskerRight_assoc,
        show lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ c ▷ Δ[1] =
          c ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), comp_whiskerRight_assoc]
      fin_cases j
      · exact hhp.trans (congrArg (c ▷ Δ[1] ≫ ·) (zero_nerveSquare _ _ _ _ hsq)).symm
      · exact hh'p.trans (congrArg (c ▷ Δ[1] ≫ ·) (one_nerveSquare _ _ _ _ hsq)).symm)
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_
      rw [cylinderEnds.eq_incl w]
      generalize stdSimplex.asOrderHom w.1.2 0 = j
      refine Eq.trans (congrArg (fun ψ : K ⟶ X => ψ.app d w.1.1)
        (show cylinderEnds.incl K j ≫ ι₀ ≫ cylinderEnds.desc ![h, h'] =
          cylinderEnds.incl K j ≫ A.ι ≫ a from ?_)) rfl
      rw [← ι₀_comp_assoc, cylinderEnds.incl_desc, cylinderEnds.incl_ι_assoc]
      fin_cases j
      · exact h₀
      · exact h₁)
    (fun v => by
      rw [cylinderEnds.eq_incl v]
      generalize stdSimplex.asOrderHom v.1.2 0 = j
      rw [← const_comp, ← lift_whiskerRight_assoc, cylinderEnds.incl_desc]
      fin_cases j
      · exact hh _
      · exact hh' _)
  have hend : ∀ j : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ ι₁ ≫ l =
      ι₁ ≫ ![h, h'] j := fun j => by
    rw [← cylinderEnds.incl_ι_assoc, ← ι₁_comp_assoc A.ι, hl₂, ← ι₁_comp_assoc,
      cylinderEnds.incl_desc]
  have hbase : (ι₁ ≫ l) ≫ p = fst _ _ ≫ c ≫ nerveMap F₂ := by
    rw [Category.assoc, hl₁, ι₁_comp_assoc, ι₁_nerveSquare, nerveHomotopy_id,
      whiskerRight_fst_assoc]
  refine ⟨ι₁ ≫ l, hend 0, hend 1, hbase, fun v => ?_⟩
  let e : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]))
  have hco : IsCoCartesianEdge p ((ι₁ ≫ l).app _ e) := by
    refine isCoCartesianEdge_app_end hpi l e ?_ hl₄
    rw [hl₃]
    exact (SSet.yonedaEquiv_comp (lift (SSet.const v) (𝟙 Δ[1])) a) ▸ ha v
  have hdeg : p.app _ ((ι₁ ≫ l).app _ e) = (nerve D).σ 0 ((c ≫ nerveMap F₂).app _ v) := by
    refine Eq.trans ?_ (component_fst_comp (c ≫ nerveMap F₂) v)
    rw [← hbase]
    rfl
  obtain ⟨I⟩ := hco.invStruct_of_degenerate hdeg
  have e' : (ι₁ ≫ l).app _ e = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ ι₁ ≫ l) :=
    (SSet.yonedaEquiv_comp _ _).symm
  exact e' ▸ ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat
