import Canon.Lemmas.InfinityCat.CartesianAdjunction
import Canon.Lemmas.InfinityCat.PrLLimits.ColimitClause
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebraDictionary
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveAlgebras
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FreeAlgebraAffine

/-!
# Free algebras and restriction to the ground ring

Base change from the ground ring to a semifree algebra is left adjoint to restriction, and
restriction reflects invertible edges of algebras over one semifree algebra.  A connective algebra
over the ground ring that restricts from an algebra over itself has a connective base change, on
the maps out of which restriction is an equivalence.

## Main results

* `LanglandsSpectral.exists_adjunction_groundRestriction`
* `LanglandsSpectral.isInvertibleEdge_of_map_coreflection`
* `LanglandsSpectral.exists_cartesianEdge_unit_of_isInvertibleEdge`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]
  {U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1})}
  {H : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
  (h₀ : ι₀ ≫ H = U ≫ (groundAlgebras k).ι) (h₁ : ι₁ ≫ H = 𝟙 _)
  (hH : ∀ B, SSet.IsCartesianEdge (algebraFamilyProj k) (homotopyTrace H B))

include h₀ h₁ hH

/-- The restriction of a connective algebra is connective. -/
theorem mem_connectiveAlgebras_coreflection {B : (algebraFamily k : SSet.{u + 1}) _⦋0⦌}
    (hB : B ∈ connectiveAlgebras k) :
    (groundAlgebras k).ι.app _ (U.app _ B) ∈ connectiveAlgebras k :=
  mem_connectiveAlgebras_of_isCartesianEdge (MapEdge.component H h₀ h₁ B) (hH B) hB

/-- An edge that restriction to the ground ring makes invertible is Cartesian. -/
theorem isCartesianEdge_of_map_coreflection {B B' : (algebraFamily k : SSet.{u + 1}) _⦋0⦌}
    (e : Edge B B') (he : InfinityCat.IsInvertibleEdge (e.map U)) :
    SSet.IsCartesianEdge (algebraFamilyProj k) e.edge := by
  have := quasicategory_algebraFamily k
  have := innerFibration_algebraFamilyProj k
  have := quasicategory_dgAlgebra k
  have := quasicategory_groundAlgebras k
  have hnat := homMk_component_square H h₀ h₁ e
  obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (V := (truncation 2).obj (algebraFamily k : SSet.{u + 1}))
        (e.map (U ≫ (groundAlgebras k).ι)).toTruncated ≫
      HomotopyCategory.homMk (MapEdge.component H h₀ h₁ B').toTruncated)
  have hc : SSet.IsCartesianEdge (algebraFamilyProj k)
      (e.map (U ≫ (groundAlgebras k).ι)).edge :=
    isCartesianEdge_of_isInvertibleEdge inferInstance _
      (InfinityCat.isInvertibleEdge_of_edge_eq (f := (e.map U).map (groundAlgebras k).ι) rfl
        (InfinityCat.IsInvertibleEdge.map he _))
  have hwc : SSet.IsCartesianEdge (algebraFamilyProj k) w.edge :=
    isCartesianEdge_of_homMk_comp hw.symm hc (hH B')
  exact isCartesianEdge_of_homMk_comp_left (hnat.trans hw.symm) (hH B) hwc

/-- **Restriction to the ground ring reflects invertible edges over one semifree algebra.** -/
theorem isInvertibleEdge_of_map_coreflection {v : (DGAlgebra k) _⦋0⦌}
    {x y : (InfinityCat.fibre (algebraFamilyProj k) v : SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
    (he : InfinityCat.IsInvertibleEdge
      ((e.map (InfinityCat.fibre (algebraFamilyProj k) v).ι).map U)) :
    InfinityCat.IsInvertibleEdge e := by
  have := quasicategory_algebraFamily k
  have := innerFibration_algebraFamilyProj k
  have := quasicategory_dgAlgebra k
  have hdeg : (algebraFamilyProj k).app _
      ((InfinityCat.fibre (algebraFamilyProj k) v).ι.app _ e.edge) = (DGAlgebra k).σ 0 v :=
    (congrArg (fun φ => φ.app _ e.edge) (fibre_ι_comp _ _)).trans
      (SSet.const_app_one_eq_σ v e.edge)
  let e' := e.map (InfinityCat.fibre (algebraFamilyProj k) v).ι
  have hinv := IsCartesianEdge.isInvertibleEdge_of_degenerate inferInstance e'
    (isCartesianEdge_of_map_coreflection h₀ h₁ hH e' he) hdeg
  exact InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    (Straightening.isInvertibleEdge_fibre (isCoCartesianFibration_algebraFamilyProj k) _
      (isCoCartesianEdge_of_isInvertibleEdge inferInstance (Edge.mk' _)
        ((InfinityCat.isInvertibleEdge_iff_edge _).1
          (InfinityCat.isInvertibleEdge_of_edge_eq (f := e') rfl hinv))))

/-- **Base change from the ground ring is left adjoint to restriction.** -/
theorem exists_adjunction_groundRestriction (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    [hC : Quasicategory (groundAlgebras k : SSet.{u + 1})]
    [hD : Quasicategory
      (InfinityCat.fibre (algebraFamilyProj k) (algebraVertex R) : SSet.{u + 1})] :
    ∃ T : (groundAlgebras k : SSet.{u + 1}) ⟶
        (InfinityCat.fibre (algebraFamilyProj k) (algebraVertex R) : SSet.{u + 1}),
      IsAssociatedFunctor (algebraFamilyProj k)
          (algebraEdge (R := groundSemifree k) (fromGround R.1)) T ∧
        Nonempty (InfinityCat.Adjunction
          (ObjectProperty.homMk T : (⟨_, hC⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hD⟩)
          (ObjectProperty.homMk
            ((InfinityCat.fibre (algebraFamilyProj k) (algebraVertex R)).ι ≫ U))) := by
  have := quasicategory_algebraFamily k
  have := innerFibration_algebraFamilyProj k
  have := quasicategory_dgAlgebra k
  let g := algebraVertex (groundSemifree k)
  let v := algebraVertex R
  let ιv := (InfinityCat.fibre (algebraFamilyProj k) v).ι
  let f : Edge g v := algebraEdge (R := groundSemifree k) (fromGround R.1)
  obtain ⟨T, hT⟩ := (isCoCartesianFibration_algebraFamilyProj k).exists_isAssociatedFunctor f
  obtain ⟨h, hh, hh₀, hh₁⟩ := id hT
  let e : (Δ[1] : SSet.{u + 1}) ⟶ DGAlgebra k := SSet.yonedaEquiv.symm f.edge
  have he₀ : e.app _ (stdSimplex.obj₀Equiv.symm 0) = g :=
    (yonedaEquiv_symm_app_zero _).trans f.src_eq
  have he₁ : e.app _ (stdSimplex.obj₀Equiv.symm 1) = v :=
    (yonedaEquiv_symm_app_one _).trans f.tgt_eq
  choose q hq₀ hqp hq using fun d :
      (InfinityCat.fibre (algebraFamilyProj k) v : SSet.{u + 1}) _⦋0⦌ =>
    exists_pointwise_cartesianEdge k d.1 f.edge
      (f.tgt_eq.trans ((vertex_mem_fibre_iff _ _ _).1 d.2).symm)
  obtain ⟨G, h', ⟨adj⟩, -, h'₀, h'₁, h'q⟩ := exists_adjunction_of_isCartesianEdge
    (p := algebraFamilyProj k) (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) e (groundAlgebras k).ι
    (fun g hg => ⟨Subcomplex.lift g (range_le_fibre _ _ _ (hg.trans (congrArg SSet.const he₀))),
      Subcomplex.lift_ι _ _⟩)
    ιv ((fibre_ι_comp _ v).trans (congrArg SSet.const he₁.symm))
    (fun g hg => ⟨Subcomplex.lift g (range_le_fibre _ _ _ (hg.trans (congrArg SSet.const he₁))),
      Subcomplex.lift_ι _ _⟩)
    (ObjectProperty.homMk T) h (by rw [Equiv.apply_symm_apply]; exact hh) hh₀ hh₁
    q (fun d => (hqp d).trans (Equiv.apply_symm_apply _ _).symm) hq₀ fun d => (hq d).1
  refine ⟨T, hT, nonempty_adjunction_of_areNaturallyEquivalent_right adj ?_⟩
  refine areNaturallyEquivalent_of_cartesian_coreflection (isStronglyInitial_groundSemifree k)
    (h₁ := h') (h₂ := ιv ▷ Δ[1] ≫ H) h'₀ ?_ ?_ (fun z => ?_) fun z => ?_
  · rw [ι₀_comp_assoc, h₀]
    exact (Category.assoc _ _ _).symm
  · rw [h'₁, ι₁_comp_assoc, h₁, Category.comp_id]
  · rw [homotopyTrace, h'q]
    exact (hq z).1
  · rw [homotopyTrace_whiskerRight]
    exact hH _

/-- **An algebra over the ground ring that is the restriction of an algebra over itself** has a
Cartesian edge to it and receives an edge from the ground ring over itself. -/
theorem exists_cartesianEdge_unit_of_isInvertibleEdge
    {b : (groundAlgebras k : SSet.{u + 1}) _⦋0⦌} {A₀ : (DGAlgebra k) _⦋0⦌}
    (e : Edge b ((unitAlgebras k ≫ U).app _ A₀)) (he : InfinityCat.IsInvertibleEdge e) :
    ∃ η₀ : Edge ((groundAlgebras k).ι.app _ b) ((unitAlgebras k).app _ A₀),
      SSet.IsCartesianEdge (algebraFamilyProj k) η₀.edge ∧
        Nonempty (Edge ((unitAlgebras k).app _ (algebraVertex (groundSemifree k)))
          ((groundAlgebras k).ι.app _ b)) := by
  have := quasicategory_algebraFamily k
  have := innerFibration_algebraFamilyProj k
  have := quasicategory_dgAlgebra k
  let ε : Edge ((groundAlgebras k).ι.app _ (U.app _ ((unitAlgebras k).app _ A₀)))
      ((unitAlgebras k).app _ A₀) :=
    MapEdge.component H h₀ h₁ ((unitAlgebras k).app _ A₀)
  let a : Edge ((groundAlgebras k).ι.app _ b)
      ((groundAlgebras k).ι.app _ (U.app _ ((unitAlgebras k).app _ A₀))) :=
    e.map (groundAlgebras k).ι
  obtain ⟨η₀, hη₀⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (V := (truncation 2).obj (algebraFamily k : SSet.{u + 1}))
        a.toTruncated ≫ HomotopyCategory.homMk ε.toTruncated)
  have ha : SSet.IsCartesianEdge (algebraFamilyProj k) a.edge :=
    isCartesianEdge_of_isInvertibleEdge inferInstance a (InfinityCat.IsInvertibleEdge.map he _)
  have hη : SSet.IsCartesianEdge (algebraFamilyProj k) η₀.edge :=
    isCartesianEdge_of_homMk_comp hη₀.symm ha (hH _)
  refine ⟨η₀, hη, ?_⟩
  let g := algebraVertex (groundSemifree k)
  have hs : ∀ R : (DGAlgebra k) _⦋0⦌,
      (algebraFamilyProj k).app _ ((unitAlgebras k).app _ R) = R := fun R =>
    congrArg (fun φ => φ.app _ R) (unitAlgebras_comp_proj k)
  let w : Edge g A₀ := (η₀.map (algebraFamilyProj k)).ofEq
    ((vertex_mem_fibre_iff _ _ _).1 b.2) (hs A₀)
  let t : (DGAlgebra k) _⦋2⦌ := (DGAlgebra k).σ 0 w.edge
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := IsCartesianEdge.exists_two_simplex hη
    (w.map (unitAlgebras k)).edge ((w.map (unitAlgebras k)).tgt_eq.trans η₀.tgt_eq.symm) t
    (δ_comp_σ_self_apply (n := 1) 0 _)
    ((δ_comp_σ_succ_apply (n := 1) 0 _).trans
      (congrArg (fun φ => φ.app _ w.edge) (unitAlgebras_comp_proj k)).symm)
  exact ⟨Edge.mk ((algebraFamily k : SSet.{u + 1}).δ 2 σ)
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).symm.trans
      ((congrArg _ hσ₁).trans (w.map (unitAlgebras k)).src_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).trans
      ((congrArg _ hσ₀).trans η₀.src_eq))⟩

end LanglandsSpectral

end
