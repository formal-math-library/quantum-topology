/-
The Reshetikhin–Turaev numbers of connected manifolds for a category with one simple object.
-/
import Canon.Lemmas.DGGPR.PresentedCoupons
import Canon.Lemmas.FurtherTheory.UnitColours.Evaluation
import Canon.Lemmas.RibbonDiagram.CouponRows
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# Numbers of manifolds for a category with one simple object

In a modular category whose simple objects are all isomorphic to the unit object, with the root one
of its dimension, a connected closed 3-manifold with a ribbon graph has the invariant one when the
colours of the graph are isomorphic to the unit object by morphisms that its coupons respect.

## Main definitions

* `FurtherTheory.UnitColours.IsUnitalGraph`: such graphs.

## Main results

* `FurtherTheory.UnitColours.gaussSum_eq_one`: the Gauss sums are one.
* `FurtherTheory.UnitColours.eq_one_of_isGraphInvariant`: the invariants of these graphs.
-/

universe w v u

open CategoryTheory MonoidalCategory Set TensorCat DGGPR
open ReshetikhinTuraev (IsGraphInvariant surgeryFactor anomalyFactor)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.UnitColours

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The simple objects have dimension one. -/
theorem ribbonScalarDim_out (hθ : IsPremodular k θ)
    (hC : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) (a : SimpleClass C) :
    ribbonScalarDim k θ a.out = 1 := by
  obtain ⟨e⟩ := hC a.out inferInstance
  rw [ribbonScalarDim_eq_of_iso k θ e,
    hθ.2.1.ribbonScalarDim_unit k (id_ne_zero_of_bijective_algebraMap hθ.1.unit_end)]

/-- The Gauss sums are one. -/
theorem gaussSum_eq_one (hθ : IsPremodular k θ)
    (hC : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) (ε : ℤˣ) : gaussSum k θ ε = 1 := by
  have := hθ.1
  have := IsFusion.simple_unit k C
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  rw [hθ.gaussSum_eq ε, gaussSumAux_eq_sum_of_complete k (fun _ : Unit => 𝟙_ C)
    (fun _ _ _ => rfl) (fun X hX => ⟨(), hC X hX⟩) θ ε]
  simp [hθ.2.1.twistScalar_unit k h1, hθ.2.1.ribbonScalarDim_unit k h1]

variable {t : ∀ V : C, V ⟶ 𝟙_ C} {s : ∀ V : C, 𝟙_ C ⟶ V} {S S' : DecoratedSurface C}
  {W : BordismB S.surface S'.surface}

variable (t s) in
/-- The colours of the graph are isomorphic to the unit object and its coupons respect the given
morphisms between them. -/
def IsUnitalGraph (G : CobordismGraph (S := S) (S' := S') W) : Prop :=
  (∀ z ∈ G.figure.1, Nonempty (z.2.2.2 ≅ 𝟙_ C)) ∧ ∀ c, IsUnital t s (G.diagram.couponRow c)

/-- **The invariant of a connected closed manifold with such a graph is one.** -/
theorem eq_one_of_isGraphInvariant (hC : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C))
    (hts : ∀ V : C, Nonempty (V ≅ 𝟙_ C) → t V ≫ s V = 𝟙 V ∧ s V ≫ t V = 𝟙 (𝟙_ C))
    {G : CobordismGraph (S := S) (S' := S') W} (hG : IsUnitalGraph t s G)
    {T : RibbonGraphB.InManifold C W.orientation} (hT : T.figure = G.figure) {n : ℤ} {z : k}
    (hz : IsGraphInvariant k θ 1 T n z) : z = 1 := by
  obtain ⟨⟨hmod, -⟩, -, hfin, m, L, Tb, φ, Λ, κ, F, hP, hF, rfl⟩ := hz
  have hp := hmod.1
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_bijective_algebraMap hp.1.unit_end
  have hrib : ∀ z ∈ Λ.figure.1, (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, z.1 ≠ Λ.strand (κ i) s) →
      Nonempty (z.2.2.2 ≅ 𝟙_ C) := fun z hz hn => by
    refine hG.1 _ ((congrArg Prod.fst (hP.2.2.2.symm.trans hT)).subset ⟨z, ⟨hz, fun i s hs =>
      hn i (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ (hs.trans ?_)⟩, rfl⟩)
    have hper := (Λ.annular_periodic (κ i) (hP.2.2.1 i).1).1
    exact (by simpa using (hper.sub_zsmul_eq (x := s) ⌊s⌋).symm)
  have hval : ∀ col, F col = 1 := fun col => by
    obtain ⟨Λ', E, hre, hE, he⟩ := hF col
    have hV : ∀ V ∈ RibbonDiagramB.strandColours E, Nonempty (V ≅ 𝟙_ C) := fun V hV => by
      obtain ⟨D, hD, hdef⟩ := hE
      have hV' := RibbonDiagramB.strandColours_subset_colours_figure E hV
      rw [← hD, hdef.colours_eq] at hV'
      obtain ⟨z, hz, rfl⟩ := hV'
      rw [hre.2] at hz
      obtain ⟨X, hX, ⟨hn, e⟩ | ⟨i, s, -, -, e⟩⟩ := hz
      · exact e ▸ hrib _ hX hn
      · rw [e]
        exact hC _ inferInstance
    have hE' : RibbonDiagramB.eval θ E = 𝟙 (𝟙_ C) := by
      refine eval_eq_id θ hp.2.1.app_unit E (fun x hx => ?_) (fun V h => (hts V (hV V h)).1)
        fun V h => (hts V (hV V h)).2
      obtain ⟨c, rfl⟩ := hE.exists_couponRow_eq hx
      obtain ⟨c, hc⟩ := hre.exists_couponRow_eq (fun i => (hP.2.2.1 i).1) c
      obtain ⟨c', harr, hlegs⟩ := CobordismGraph.exists_coupon_of_isSurgeryPresentation hT hP c
      have h := hG.2 c'
      rwa [← hc, show Λ.couponRow c = G.diagram.couponRow c' from
        Prod.ext (hlegs false) (Prod.ext (hlegs true) harr)]
    rw [hE'] at he
    refine smul_left_injective k h1 (he.symm.trans (one_smul k _).symm)
  have := hp.1
  let _ : Unique (SimpleClass C) :=
    { default := SimpleClass.unit k C
      uniq := fun a => SimpleClass.eq_of_nonempty_out_iso <| by
        obtain ⟨e⟩ := hC a.out inferInstance
        obtain ⟨e'⟩ := hC (SimpleClass.unit k C).out inferInstance
        exact ⟨e ≪≫ e'.symm⟩ }
  have hsum : ∑ col : Fin m → SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) * F col =
      1 := by
    rw [Fintype.sum_unique, hval, mul_one]
    exact Finset.prod_eq_one fun j _ => ribbonScalarDim_out hp hC _
  rw [hsum]
  simp [anomalyFactor, surgeryFactor, gaussSum_eq_one hp hC]

end FurtherTheory.UnitColours
