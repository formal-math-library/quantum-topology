import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.ModuleUnit.CylinderEnds
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare

/-!
# Transport along a composite

For a coCartesian fibration over the nerve of a category, transport along a composite morphism
agrees with transport along the second after transport along the first (Lurie, *Higher topos
theory*, Section 2.4.4): the square with an identity as its bottom side is transported, with the
two given transports prescribed over its vertical sides, and the end is an invertible
transformation.

## Main results

* `InfinityCat.IsCoCartesianFibration.areNaturallyEquivalent_transport_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {D : Type u} [Category.{0} D] {K X : SSet.{u}} {p : X ⟶ nerve D}

/-- Transport along a composite is transport along the second morphism of transport along the
first. -/
theorem IsCoCartesianFibration.areNaturallyEquivalent_transport_comp
    (hp : IsCoCartesianFibration p) {x y z : D} (f : x ⟶ y) (g : y ⟶ z) (k : x ⟶ z)
    (hk : f ≫ g = k) {a h h' : K ⊗ Δ[1] ⟶ X}
    (ha : IsCoCartesianTransformation p (ComposableArrows.mk₁ f) a)
    (hh : IsCoCartesianTransformation p (ComposableArrows.mk₁ k) h)
    (hh' : IsCoCartesianTransformation p (ComposableArrows.mk₁ g) h')
    (h₀ : ι₀ ≫ h = ι₀ ≫ a) (h₁ : ι₀ ≫ h' = ι₁ ≫ a)
    {b b' : K ⟶ fibre p (nerveEquiv.symm z)} (hb : ι₁ ≫ h = b ≫ (fibre p _).ι)
    (hb' : ι₁ ≫ h' = b' ≫ (fibre p _).ι) : AreNaturallyEquivalent b b' := by
  have : Quasicategory (nerve D) := inferInstance
  have hpi := hp.1
  let c : D ⥤ D ⥤ D := Functor.const D
  let α : c.obj x ⟶ c.obj y := c.map f
  let β : c.obj z ⟶ c.obj z := c.map (𝟙 z)
  let θ₀ : c.obj x ⟶ c.obj z := c.map k
  let θ₁ : c.obj y ⟶ c.obj z := c.map g
  have hsq : α ≫ θ₁ = θ₀ ≫ β := by
    simp only [α, β, θ₀, θ₁, ← Functor.map_comp, hk, Category.comp_id]
  let cx : K ⟶ nerve D := SSet.const (nerveEquiv.symm x)
  let B : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve D := cx ▷ Δ[1] ▷ Δ[1] ≫ nerveSquare α β θ₀ θ₁ hsq
  have hside : ∀ {T : SSet.{u}} {v w : D} (m : v ⟶ w),
      (SSet.const (nerveEquiv.symm x) : T ⟶ nerve D) ▷ Δ[1] ≫ nerveHomotopy (c.map m) =
        snd T Δ[1] ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ m) := fun m =>
    const_whiskerRight_nerveHomotopy _ _ _
  let A := cylinderEnds K
  obtain ⟨l, hl₁, hl₂, hl₃, hl₄⟩ := hp.exists_coCartesian_homotopy_of_mono A.ι a B
    (cylinderEnds.desc ![h, h'])
    (by rw [ι₀_comp_assoc, ι₀_nerveSquare, ha.1]; exact hside f)
    (cylinderEnds.hom_ext fun j => by
      rw [cylinderEnds.incl_desc_assoc, ← comp_whiskerRight_assoc, cylinderEnds.incl_ι,
        ← comp_whiskerRight_assoc,
        show lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ cx ▷ Δ[1] =
          cx ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), comp_whiskerRight_assoc]
      fin_cases j
      · exact hh.1.trans ((congrArg (cx ▷ Δ[1] ≫ ·) (zero_nerveSquare α β θ₀ θ₁ hsq)).trans
          (hside k)).symm
      · exact hh'.1.trans ((congrArg (cx ▷ Δ[1] ≫ ·) (one_nerveSquare α β θ₀ θ₁ hsq)).trans
          (hside g)).symm)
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
      · exact hh.2 _
      · exact hh'.2 _)
  have hend : ∀ j : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ ι₁ ≫ l =
      ι₁ ≫ ![h, h'] j := fun j => by
    rw [← cylinderEnds.incl_ι_assoc, ← ι₁_comp_assoc A.ι, hl₂, ← ι₁_comp_assoc,
      cylinderEnds.incl_desc]
  have hbase : (ι₁ ≫ l) ≫ p = SSet.const (nerveEquiv.symm z) := by
    rw [Category.assoc, hl₁, ι₁_comp_assoc, ι₁_nerveSquare]
    refine (hside (𝟙 z)).trans ?_
    have hz : SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (𝟙 z)) =
        (SSet.const (nerveEquiv.symm z) : Δ[1] ⟶ nerve D) := by
      refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
      refine (nerve.σ₀_mk₀_eq z).symm.trans ?_
      exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => (nerve D).map g.op (nerveEquiv.symm z))
        (Subsingleton.elim _ _)
    exact (congrArg (snd K Δ[1] ≫ ·) hz).trans (comp_const _ _)
  refine areNaturallyEquivalent_fibre (ι₁ ≫ l) ((hend 0).trans hb) ((hend 1).trans hb') hbase
    fun v => ?_
  let e : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]))
  have hco : IsCoCartesianEdge p ((ι₁ ≫ l).app _ e) := by
    refine isCoCartesianEdge_app_end hpi l e ?_ hl₄
    rw [hl₃]
    exact (SSet.yonedaEquiv_comp (lift (SSet.const v) (𝟙 Δ[1])) a) ▸ ha.2 v
  have hdeg : p.app _ ((ι₁ ≫ l).app _ e) = (nerve D).σ 0 (nerveEquiv.symm z) := by
    refine (congrArg (fun ψ : K ⊗ Δ[1] ⟶ nerve D => ψ.app _ e) hbase).trans ?_
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => (nerve D).map g.op (nerveEquiv.symm z))
      (Subsingleton.elim _ _)
  obtain ⟨I⟩ := hco.invStruct_of_degenerate hdeg
  have e' : (ι₁ ≫ l).app _ e = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ ι₁ ≫ l) :=
    (SSet.yonedaEquiv_comp _ _).symm
  exact e' ▸ ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat
