import Canon.Lemmas.InfinityCat.CartesianFactor

/-!
# Cartesian edges are strongly Cartesian in the homotopy category

## Main results

* `InfinityCat.IsCartesianEdge.exists_comp_eq`: factorisations through a Cartesian edge.
* `InfinityCat.IsCartesianEdge.isStronglyCartesian_homMk`: the class of a Cartesian edge.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {D : Type u} [Category.{v} D] {X : SSet.{max u v}} {p : X ⟶ nerve D}

/-- A morphism into the target of a Cartesian edge factors through it over any factorisation of the
arrow below it. -/
theorem IsCartesianEdge.exists_comp_eq {a b c : X _⦋0⦌} {e : Edge b c}
    (he : SSet.IsCartesianEdge p e.edge) (f : Edge a c)
    (φ : nerveEquiv (p.app _ a) ⟶ nerveEquiv (p.app _ b))
    (h : φ ≫ arrowBelow p e = arrowBelow p f) :
    ∃ r : Edge a b, arrowBelow p r = φ ∧ Nonempty (Edge.CompStruct r e f) := by
  let t : (nerve D) _⦋2⦌ := ComposableArrows.mk₂ φ (arrowBelow p e)
  obtain ⟨σ, h₀, h₁, hσ⟩ := IsCartesianEdge.exists_two_simplex he f.edge
    (f.tgt_eq.trans e.tgt_eq.symm) t ((nerve.δ₀_mk₂_eq _ _).trans (mk₁_arrowBelow p e))
    ((nerve.δ₁_mk₂_eq _ _).trans ((congrArg ComposableArrows.mk₁ h).trans (mk₁_arrowBelow p f)))
  let r : Edge a b := Edge.mk (X.δ 2 σ)
    ((δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl σ).trans
      ((congrArg (X.δ 1) h₁).trans f.src_eq))
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).trans
      ((congrArg (X.δ 1) h₀).trans e.src_eq))
  refine ⟨r, ?_, ⟨Edge.CompStruct.mk σ rfl h₀ h₁⟩⟩
  have hr : r.map p = nerve.homEquiv.symm φ :=
    Edge.ext (((δ_naturality_apply p 2 σ).trans (congrArg _ hσ)).trans (nerve.δ₂_mk₂_eq _ _))
  rw [arrowBelow, hr, Equiv.apply_symm_apply]

/-- **The class of a Cartesian edge is strongly Cartesian.** -/
theorem IsCartesianEdge.isStronglyCartesian_homMk [Quasicategory X] {b c : X _⦋0⦌} {e : Edge b c}
    (he : SSet.IsCartesianEdge p e.edge) {R S : D} (f : R ⟶ S)
    (h : p.app _ e.edge = ComposableArrows.mk₁ f) :
    (indexFunctor p).IsStronglyCartesian f (HomotopyCategory.homMk e.toTruncated) := by
  have := isHomLift_homMk p e f h
  refine { universal_property' := fun {a} g φ' hφ' => ?_ }
  obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective a
  obtain ⟨f', rfl⟩ := TwoCells.exists_homMk_eq φ'
  subst_hom_lift (indexFunctor p) f (HomotopyCategory.homMk e.toTruncated)
  have hf' : g ≫ arrowBelow p e = arrowBelow p f' :=
    (congrArg (g ≫ ·) (indexFunctor_map p e).symm).trans
      ((IsHomLift.eq_of_isHomLift (indexFunctor p)
        (g ≫ (indexFunctor p).map (HomotopyCategory.homMk e.toTruncated))
        (HomotopyCategory.homMk f'.toTruncated)).trans (indexFunctor_map p f'))
  obtain ⟨r, hr, ⟨s⟩⟩ := IsCartesianEdge.exists_comp_eq he f' g hf'
  refine ⟨HomotopyCategory.homMk r.toTruncated, ⟨?_, ?_⟩, fun χ ⟨hχ, hc⟩ => ?_⟩
  · rw [← hr, ← indexFunctor_map p r]
    exact IsHomLift.map _ _
  · exact HomotopyCategory.homMk_comp_homMk s.toTruncated
  · obtain ⟨r', rfl⟩ := TwoCells.exists_homMk_eq χ
    refine IsCartesianEdge.eq_of_comp_eq he ?_
      (hc.trans (HomotopyCategory.homMk_comp_homMk s.toTruncated).symm)
    rw [hr, ← indexFunctor_map p r']
    exact (IsHomLift.eq_of_isHomLift (indexFunctor p) g _).symm

end InfinityCat
