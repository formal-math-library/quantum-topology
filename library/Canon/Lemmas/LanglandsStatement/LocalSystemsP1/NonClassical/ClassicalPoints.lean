/-
The self-intersection of a map on points over ordinary algebras.
-/
import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.Prestack
import Canon.InfinityCat.EquivalenceOver
import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.LeftStraighten.PushforwardRetract
import Canon.Lemmas.InfinityCat.LocallyContractibleFibres
import Canon.Lemmas.InfinityCat.RigidifiedFibre
import Canon.Lemmas.InfinityCat.UniversalMapFactor

/-!
# The self-intersection of a map on points over ordinary algebras

The first projection of the fibre product by paths of `z` with itself is a left fibration, and the
diagonal is a section of it.  If its fibres over points over ordinary algebras are contractible,
first projection followed by diagonal is homotopic to the identity on those points.  It is enough
that this holds over the points of a set, when every point over an ordinary algebra is the apex of
a cone, along which source and target are local, whose base lands in the set.  For the set of
images of an object with contractible fibres this follows from the rigidified fibre product being
contractible over ordinary algebras.

## Main results

* `NonClassicalClause.areNaturallyEquivalentOver_classicalPoints_diagonal`
* `NonClassicalClause.exists_filler_fst_of_locally`
* `NonClassicalClause.areNaturallyEquivalentOver_classicalPoints_diagonal_of_rigidified`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open DerivedGeometry InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace LanglandsStatement.LocalSystemsP1.NonClassicalClause

variable {k : Type u} [CommRing k] {U V : Over (animatedAlgebras k : SSet.{u + 1})} (z : U ⟶ V)

/-- The first projection of the fibre product by paths of left fibrations is a left fibration. -/
theorem leftFibrations_fst (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) :
    leftFibrations (pathFibreProduct.fst z z).left :=
  leftHornInclusions.{u + 1}.rlp.comp_mem _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _
      hV.leftFibrations_ends)
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _ hU)

/-- If the first projection has contractible fibres over points over ordinary algebras, first
projection followed by diagonal is homotopic to the identity on points over ordinary algebras. -/
theorem areNaturallyEquivalentOver_classicalPoints_diagonal (hU : leftFibrations U.hom)
    (hV : leftFibrations V.hom)
    (hfib : ∀ (y : U.left _⦋0⦌) (R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌),
      U.hom.app _ y = (animatedAlgebras.ofAlgebraFunctor k).app _ R →
      ∀ (n : ℕ) (u : (∂Δ[n] : SSet.{u + 1}) ⟶ (pathFibreProduct z z).left),
        u ≫ (pathFibreProduct.fst z z).left = SSet.const y →
        ∃ w : Δ[n] ⟶ (pathFibreProduct z z).left,
          ∂Δ[n].ι ≫ w = u ∧ w ≫ (pathFibreProduct.fst z z).left = SSet.const y) :
    AreNaturallyEquivalentOver (pathFibreProduct z z).hom
      (classicalPointsInclusion (pathFibreProduct z z) ≫ pathFibreProduct.fst z z ≫
        pathFibreProduct.lift (𝟙 U) (𝟙 U) rfl).left
      (classicalPointsInclusion (pathFibreProduct z z)).left := by
  have := animatedAlgebras.quasicategory k
  let C := classicalPoints (pathFibreProduct z z)
  let c : C.left ⟶ (pathFibreProduct z z).left :=
    (classicalPointsInclusion (pathFibreProduct z z)).left
  let r := (pathFibreProduct.fst z z).left
  let d : U.left ⟶ (pathFibreProduct z z).left :=
    (pathFibreProduct.lift (f := z) (g := z) (𝟙 U) (𝟙 U) rfl).left
  have hdr : d ≫ r = 𝟙 U.left :=
    (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
  let q := pullback.snd r (c ≫ r)
  have hq : leftFibrations q :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _
      (leftFibrations_fst z hU hV)
  have hq' : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp q := by
    refine hq.rlp_monomorphisms_of_fibres fun a n u hu => ?_
    have ha : U.hom.app _ (r.app _ (c.app _ a)) =
        (animatedAlgebras.ofAlgebraFunctor k).app _ a.1.2 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (Over.w (pathFibreProduct.fst z z)) _) _).trans a.2
    obtain ⟨w, hw, hwr⟩ := hfib _ a.1.2 ha n (u ≫ pullback.fst r (c ≫ r)) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hu, SSet.const_comp]
      rfl)
    refine ⟨pullback.lift w (SSet.const a) (by rw [hwr, SSet.const_comp]; rfl), ?_,
      pullback.lift_snd _ _ _⟩
    exact pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hw])
      (by rw [Category.assoc, pullback.lift_snd, SSet.comp_const, hu])
  let s₁ : C.left ⟶ pullback r (c ≫ r) := pullback.lift c (𝟙 _) (Category.id_comp _).symm
  let s₂ : C.left ⟶ pullback r (c ≫ r) := pullback.lift (c ≫ r ≫ d) (𝟙 _)
    (by rw [Category.assoc, Category.assoc, hdr, Category.comp_id, Category.id_comp])
  obtain ⟨H, hH, hH₀, hH₁, -⟩ :=
    LeftStraighten.exists_contraction_of_section hq' (s := s₂) (pullback.lift_snd _ _ _)
  let K : C.left ⊗ Δ[1] ⟶ (pathFibreProduct z z).left :=
    (s₁ ▷ Δ[1]) ≫ H ≫ pullback.fst r (c ≫ r)
  have hL := pathFibreProduct.leftFibrations_hom z z hU hU hV
  refine CatTransfer.areNaturallyEquivalentOver_symm
    (leftFibrations.isCoCartesianFibration hL)
    (areNaturallyEquivalentOver_of_overHomotopy (T := C) hL K ?_ ?_ ?_)
  · rw [ι₀_comp_assoc, reassoc_of% hH₀]
    exact pullback.lift_fst _ _ _
  · rw [ι₁_comp_assoc, reassoc_of% hH₁]
    simp only [s₁, s₂, q, pullback.lift_snd_assoc, pullback.lift_fst, Category.id_comp]
    rfl
  · have hh : r ≫ U.hom = (pathFibreProduct z z).hom := Over.w (pathFibreProduct.fst z z)
    have hc : c ≫ (pathFibreProduct z z).hom = C.hom := Over.w (classicalPointsInclusion _)
    simp only [K, Category.assoc, ← hh, pullback.condition_assoc]
    rw [reassoc_of% hH, whiskerRight_fst_assoc]
    simp only [s₁, q, pullback.lift_snd_assoc, Category.id_comp, hh, hc]

/-- Fillers in the fibre of the first projection over a point over an ordinary algebra, when it is
the apex of a cone, along which source and target are local, whose base lands in a set of points
over ordinary algebras with contractible fibres. -/
theorem exists_filler_fst_of_locally (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)
    (P : Set (U.left _⦋0⦌))
    (hP : ∀ x ∈ P, ∀ R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌,
      U.hom.app _ x = (animatedAlgebras.ofAlgebraFunctor k).app _ R →
      ∀ (n : ℕ) (u : (∂Δ[n] : SSet.{u + 1}) ⟶ (pathFibreProduct z z).left),
        u ≫ (pathFibreProduct.fst z z).left = SSet.const x →
        ∃ w : Δ[n] ⟶ (pathFibreProduct z z).left,
          ∂Δ[n].ι ≫ w = u ∧ w ≫ (pathFibreProduct.fst z z).left = SSet.const x)
    {y : U.left _⦋0⦌}
    (hloc : ∃ (K K' : Over (animatedAlgebras k : SSet.{u + 1})) (g : K ⟶ K') (_ : Mono g.left)
      (b : K' ⟶ U) (t : K'.left _⦋0⦌), Restricts g (pathFibreProduct z z) ∧ Restricts g U ∧
        leftAnodyne (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ K'.left) ∧ b.left.app _ t = y ∧
        ∀ s : K.left _⦋0⦌, (g.left ≫ b.left).app _ s ∈ P ∧
          ∃ R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌,
            K.hom.app _ s = (animatedAlgebras.ofAlgebraFunctor k).app _ R)
    (n : ℕ) (u : (∂Δ[n] : SSet.{u + 1}) ⟶ (pathFibreProduct z z).left)
    (hu : u ≫ (pathFibreProduct.fst z z).left = SSet.const y) :
    ∃ w : Δ[n] ⟶ (pathFibreProduct z z).left,
      ∂Δ[n].ι ≫ w = u ∧ w ≫ (pathFibreProduct.fst z z).left = SSet.const y := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨K, K', g, hg, b, t, hgL, hgU, ht, hty, hbase⟩ := hloc
  have hr := leftFibrations_fst z hU hV
  refine leftFibrations.exists_filler_of_locally (pathFibreProduct.leftFibrations_hom z z hU hU hV)
    hU (pathFibreProduct.fst z z) hr ⟨K, K', g, hg, b, t, hgL, hgU, ht, hty, fun s => ?_⟩ n u hu
  obtain ⟨hs, R, hR⟩ := hbase s
  have hx : U.hom.app _ ((g.left ≫ b.left).app _ s) =
      (animatedAlgebras.ofAlgebraFunctor k).app _ R :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (g ≫ b)) _) s).trans hR
  let x : (Δ[0] : SSet.{u + 1}) ⟶ U.left := SSet.const ((g.left ≫ b.left).app _ s)
  have hp : leftFibrations (pullback.snd (pathFibreProduct.fst z z).left x) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hr
  refine hp.rlp_monomorphisms_of_fibres fun a m v hv => ?_
  have hxc : ∀ {Z : SSet.{u + 1}}, (SSet.const a : Z ⟶ Δ[0]) ≫ x =
      SSet.const ((g.left ≫ b.left).app _ s) := fun {Z} => SSet.comp_const _ _
  obtain ⟨w, hw, hwr⟩ := hP _ hs R hx m (v ≫ pullback.fst _ x) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hv, hxc])
  refine ⟨pullback.lift w (SSet.const a) (hwr.trans hxc.symm), ?_, pullback.lift_snd _ _ _⟩
  exact pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hw])
    (by rw [Category.assoc, pullback.lift_snd, SSet.comp_const, hv])

/-- If the rigidified fibre product is contractible over ordinary algebras and every point over an
ordinary algebra is locally rigidified, first projection followed by diagonal is homotopic to the
identity on points over ordinary algebras. -/
theorem areNaturallyEquivalentOver_classicalPoints_diagonal_of_rigidified
    (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)
    {T : Over (animatedAlgebras k : SSet.{u + 1})}
    (hT : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp T.hom) (π : T ⟶ U)
    (hZ : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (pullback.snd (pathFibreProduct (pathFibreProduct.fst z z) π).hom
        (animatedAlgebras.ofAlgebraFunctor k)))
    (hloc : ∀ (y : U.left _⦋0⦌) (R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌),
      U.hom.app _ y = (animatedAlgebras.ofAlgebraFunctor k).app _ R →
      ∃ (K K' : Over (animatedAlgebras k : SSet.{u + 1})) (g : K ⟶ K') (_ : Mono g.left)
        (b : K' ⟶ U) (t : K'.left _⦋0⦌), Restricts g (pathFibreProduct z z) ∧ Restricts g U ∧
          leftAnodyne (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ K'.left) ∧ b.left.app _ t = y ∧
          ∀ s : K.left _⦋0⦌, (∃ a : T.left _⦋0⦌, π.left.app _ a = (g.left ≫ b.left).app _ s) ∧
            ∃ S : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌,
              K.hom.app _ s = (animatedAlgebras.ofAlgebraFunctor k).app _ S) :
    AreNaturallyEquivalentOver (pathFibreProduct z z).hom
      (classicalPointsInclusion (pathFibreProduct z z) ≫ pathFibreProduct.fst z z ≫
        pathFibreProduct.lift (𝟙 U) (𝟙 U) rfl).left
      (classicalPointsInclusion (pathFibreProduct z z)).left := by
  refine areNaturallyEquivalentOver_classicalPoints_diagonal z hU hV fun y R hy =>
    exists_filler_fst_of_locally z hU hV (Set.range (π.left.app (op ⦋0⦌))) ?_ ?_
  · rintro x ⟨a, rfl⟩ S hS n u hu
    exact pathFibreProduct.exists_filler_fibre_of_rigidified _ π
      (pathFibreProduct.leftFibrations_hom z z hU hU hV) hU (leftFibrations_fst z hU hV) hT _ hZ a S
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w π) _) a).symm.trans hS) n u hu
  · obtain ⟨K, K', g, hg, b, t, h₁, h₂, h₃, h₄, h₅⟩ := hloc y R hy
    exact ⟨K, K', g, hg, b, t, h₁, h₂, h₃, h₄, fun s => ⟨(h₅ s).1, (h₅ s).2⟩⟩

end LanglandsStatement.LocalSystemsP1.NonClassicalClause

end
