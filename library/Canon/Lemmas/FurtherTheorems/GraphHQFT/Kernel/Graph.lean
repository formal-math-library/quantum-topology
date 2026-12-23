/-
The graph HQFT of a state sum on coloured graphs.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Theory
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Kernel.FramedProduct

/-!
# The graph HQFT of a state sum on coloured graphs

A state sum on coloured surfaces gives every surface a vector space by frames and every coloured
cobordism a matrix in any two frames.

* `FurtherTheory.GraphHQFT.Kernel`: the spaces and the matrices with their laws.
* `Kernel.theory`: the graph HQFT that they form.
* `Kernel.value_theory`: its value on a coloured graph in a closed manifold is an entry.
* `Kernel.isNondegenerate`: it is non-degenerate if the columns of the matrices from the empty
  surface span.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT Matrix TopologicalSpace
open FurtherTheorems.GraphHQFT (FramedSpace)
open scoped Kronecker TensorProduct Manifold

universe w w' v' v u s t

noncomputable section

/-- A subspace of a space given by frames is the whole space if every linear form on the coordinates
in a frame that vanishes on it vanishes on all vectors. -/
theorem FurtherTheorems.GraphHQFT.FramedSpace.eq_top_of_coord {K : Type w} [Field K]
    (A : FramedSpace.{w, s, t} K) (a : A.Frame) {R : Submodule K A.space}
    (h : ∀ l : A.State a → K, (∀ y ∈ R, l ⬝ᵥ A.coord a y = 0) → l ᵥ* A.change a a = 0) :
    R = ⊤ := by
  classical
  by_contra hR
  obtain ⟨f, hf, h'⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hR)
  have hl v : (fun i => f (A.ofCoord a (Pi.single i 1))) ⬝ᵥ v = f (A.ofCoord a v) := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm, -Finset.univ_eq_attach]
  refine hf (LinearMap.ext fun y => ?_)
  rw [← A.ofCoord_coord a y, ← A.change_mulVec_coord a a, ← hl, dotProduct_mulVec, h,
    zero_dotProduct, LinearMap.zero_apply]
  exact fun y hy => by rw [hl, A.ofCoord_coord, h' hy]

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C]

set_option linter.checkUnivs false in
/-- The spaces and matrices of a state sum on coloured surfaces and coloured cobordisms.  The laws
of matrices are asked for some frames, as they then hold for all. -/
structure Kernel (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G) where
  /-- The space of a coloured surface. -/
  framed : ColouredSurface S φ → FramedSpace.{w, s, t} k
  /-- The matrices of a coloured cobordism. -/
  hom {M N : ColouredSurface S φ} : ColouredCobordism M N → (framed M).Hom (framed N)
  hom_iso {M N : ColouredSurface S φ} {P Q : ColouredCobordism M N}
    (f : P.toColouredXGraph.Iso Q.toColouredXGraph) :
    (P.CarriesEnds Q f.toDiffeomorph fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h) →
      ∃ a b, (hom Q).mat a b = (hom P).mat a b
  hom_stabilise {M N : ColouredSurface S φ} {P : ColouredCobordism M N} {Γ : RibbonGraph P.space}
    (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support) (s t) :
    P.CarriesEnds ⟨P.toColouredXGraph.stabilise J h, s, t⟩ id
        (fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) →
      ∃ a b, (hom (.mk (P.toColouredXGraph.stabilise J h) s t)).mat a b = (hom P).mat a b
  hom_conjugate {M N : ColouredSurface S φ} {P : ColouredCobordism M N} (κ : G)
    (D : Clopens P.space.W) (s t) :
    (∃ w ∈ P.graph.support, D = connectedComponent w) →
      Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W) →
        P.CarriesEnds ⟨P.toColouredXGraph.conjugateOn κ D, s, t⟩ id
            (fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) →
          ∃ b c, (hom (.mk (P.toColouredXGraph.conjugateOn κ D) s t)).mat b c = (hom P).mat b c
  hom_cylinder {M : ColouredSurface S φ} {W : ColouredCobordism M M} : W.Cylinder →
    ∃ a b, (hom W).mat a b = (framed M).change a b
  hom_composite {L M N : ColouredSurface S φ} {P : ColouredCobordism L M}
    {R : ColouredCobordism M N} {Q : ColouredCobordism L N} : P.Composite R Q →
      ∃ a b c, (hom Q).mat a c = (hom R).mat b c * (hom P).mat a b
  /-- The space of a disjoint union is a tensor product. -/
  product {M N L : ColouredSurface S φ} : M.DisjointUnion N L →
    (framed M).Product (framed N) (framed L)
  hom_union {L L' L'' M M' M'' : ColouredSurface S φ} {D₀ : L.DisjointUnion L' L''}
    {D₁ : M.DisjointUnion M' M''} {P : ColouredCobordism L M} {P' : ColouredCobordism L' M'}
    {Q : ColouredCobordism L'' M''} : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q → ∃ a b a' b',
      ((hom Q).mat ((product D₀).frame a b) ((product D₁).frame a' b')).submatrix
        ((product D₁).state a' b').symm ((product D₀).state a b).symm =
          (hom P).mat a a' ⊗ₖ (hom P').mat b b'
  product_symm {M N L : ColouredSurface S φ} (D : M.DisjointUnion N L) :
    ∃ a b, (framed L).IsRenamed ((product D).frame a b) ((product D.symm).frame b a) fun i =>
      ((product D).state a b).symm ((product D.symm).state b a i).swap
  product_assoc {L M N LM MN LMN : ColouredSurface S φ} (D₁ : L.DisjointUnion M LM)
    (D₂ : LM.DisjointUnion N LMN) (E₁ : M.DisjointUnion N MN) (E₂ : L.DisjointUnion MN LMN)
    (hL hM hN) : D₁.i.trans D₂.i hL = E₂.i → D₁.j.trans D₂.i hM = E₁.i.trans E₂.j rfl →
      D₂.j = E₁.j.trans E₂.j hN → ∃ a b c,
        (framed LMN).IsRenamed ((product D₂).frame ((product D₁).frame a b) c)
          ((product E₂).frame a ((product E₁).frame b c)) fun i =>
            ((product D₂).state _ c).symm (((product D₁).state a b).symm
              (((product E₂).state a _ i).1,
                ((product E₁).state b c ((product E₂).state a _ i).2).1),
              ((product E₁).state b c ((product E₂).state a _ i).2).2)
  isUnit {M : ColouredSurface S φ} : IsEmpty M.M → (framed M).IsUnit
  product_unit {M N : ColouredSurface S φ} (D : M.DisjointUnion N M) (hM) : IsEmpty N.M →
    D.i = .refl M hM → ∃ a b,
      (framed M).IsRenamed a ((product D).frame a b) fun i => ((product D).state a b i).1

namespace Kernel

variable {S : BraidedGCrossed k G C} {T : PointedEilenbergMacLaneOne G X x}
  (Z : Kernel.{w, w', v', v, u, s, t} S T.fundamentalGroupEquiv)

/-- Cobordisms that represent the same morphism have the same linear map. -/
theorem toLinear_eq_of_sameMorphism {M N : ColouredSurface S T.fundamentalGroupEquiv}
    {P Q : ColouredCobordism M N} (h : P.SameMorphism Q) :
    (Z.hom P).toLinear = (Z.hom Q).toLinear := by
  induction h with
  | rel P Q h =>
    obtain ⟨f, h⟩ | ⟨Γ, J, hJ, s, t, rfl, h⟩ | ⟨κ, D, s, t, hD, hb, rfl, h⟩ := h
    · obtain ⟨a, b, h⟩ := Z.hom_iso f h
      exact FramedSpace.Hom.toLinear_eq a b h.symm
    · obtain ⟨a, b, h⟩ := Z.hom_stabilise J hJ s t h
      exact FramedSpace.Hom.toLinear_eq a b h.symm
    · obtain ⟨b, c, h⟩ := Z.hom_conjugate κ D s t hD hb h
      exact FramedSpace.Hom.toLinear_eq b c h.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **The graph HQFT of a state sum.** -/
def theory : FurtherTheory.GraphHQFT S T where
  space M := ModuleCat.of k (Z.framed M).space
  map W := (Z.hom W).toLinear
  map_same := Z.toLinear_eq_of_sameMorphism
  map_cylinder hW := by
    obtain ⟨a, b, h⟩ := Z.hom_cylinder hW
    exact FramedSpace.Hom.toLinear_eq_id a b h
  map_composite hW := by
    obtain ⟨a, b, c, h⟩ := Z.hom_composite hW
    exact FramedSpace.Hom.toLinear_eq_comp a b c h
  unionIso D := (Z.product D).equiv
  map_union {_ _ _ _ _ _ D₀ D₁ _ _ _} hW := by
    obtain ⟨a, b, a', b', h⟩ := Z.hom_union hW
    exact LinearMap.ext ((Z.product D₀).equiv_toLinear (Z.product D₁) a b a' b' h)
  unionIso_symm D := by
    obtain ⟨a, b, h⟩ := Z.product_symm D
    exact LinearEquiv.ext ((Z.product D).equiv_swap (Z.product D.symm) a b h)
  unionIso_assoc D₁ D₂ E₁ E₂ _ _ _ h₁ h₂ h₃ := by
    obtain ⟨a, b, c, h⟩ := Z.product_assoc D₁ D₂ E₁ E₂ _ _ _ h₁ h₂ h₃
    exact LinearEquiv.ext (FramedSpace.Product.equiv_assoc _ _ _ _ a b c h)
  unitIso _ hM := (Z.isUnit hM).equiv
  unionIso_unit D hN _ hi := by
    obtain ⟨a, b, h⟩ := Z.product_unit D _ hN hi
    exact LinearEquiv.ext ((Z.product D).equiv_unit (Z.isUnit hN) a b h)

/-- The value on a coloured graph in a closed manifold is the entry of its matrix in any frames. -/
theorem value_theory (P : ColouredXGraph S T.fundamentalGroupEquiv) (h) (a b i j) :
    Z.theory.value P h = (Z.hom (P.toCobordism h)).mat a b i j :=
  ((Z.isUnit inferInstance).equiv_toLinear (Z.isUnit inferInstance) (Z.hom _) a b j i 1).trans
    (mul_one _)

/-- The graph HQFT is non-degenerate if every linear form on the coordinates in some frame that
vanishes on the columns of the matrices from the empty surface vanishes on all vectors. -/
theorem isNondegenerate (h : ∀ M, ∃ a b, ∀ l : (Z.framed M).State a → k,
    (∀ W : ColouredCobordism (.empty S _) M, l ᵥ* (Z.hom W).mat b a = 0) →
      l ᵥ* (Z.framed M).change a a = 0) : Z.theory.IsNondegenerate := fun M => by
  obtain ⟨a, b, h⟩ := h M
  refine (Z.framed M).eq_top_of_coord a (R := ⨆ W, LinearMap.range (Z.hom W).toLinear)
    fun l hl => h l fun W => dotProduct_eq_zero _ fun v => ?_
  rw [← dotProduct_mulVec, ← (Z.hom W).mat_change b b, ← mulVec_mulVec,
    ← (Z.framed _).coord_ofCoord b b v, ← (Z.hom W).coord_toLinear]
  exact hl _ (Submodule.mem_iSup_of_mem W ⟨_, rfl⟩)

end Kernel

end FurtherTheory.GraphHQFT
