/-
The pieces of the fibres of the second projection on twisted pairs.
-/
import Canon.Lemmas.LanglandsSatake.Exact.FibreStrata
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# The fibres of the second projection on twisted pairs

In a product of two lattice ambients the pairs `(g, g h)` with `g` over `Gr^l` and `h` over `Gr^m`
meet the fibre of the second projection over a point of `Gr^ν` in a set with closure of dimension
at most `d`, a number depending only on `l`, `m` and `ν`, with `⟨2ρ, ν⟩ + 2 d ≤ ⟨2ρ, l + m⟩`
whenever some fibre is not empty.

## Main results

* `LanglandsSatake.isClosedImmersion_prodLift_point`: the fibre over a rational point.
* `LanglandsSatake.loopPoint_eq_of_loopClosedPoint_eq`: rational points are their closed points.
* `LanglandsSatake.exists_pairs_fibre_bound`: the bound.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace
open LanglandsStatement (MatrixRealisation)

universe u

namespace LanglandsSatake

section Point

variable {k : Type u} [Field k]

/-- The point `Spec k` with the identity structure map written through the algebra map. -/
abbrev rationalPointObj : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))

/-- The structure map of `rationalPointObj` is the identity. -/
theorem rationalPointObj_hom : (rationalPointObj (k := k)).hom = 𝟙 _ := by
  simp only [Over.mk_hom, Algebra.algebraMap_self]
  exact Spec.map_id _

/-- The map of a scheme over `k` to the point. -/
def toRationalPoint (Z : Over (Spec (CommRingCat.of k))) : Z ⟶ rationalPointObj :=
  Over.homMk Z.hom ((congrArg (Z.hom ≫ ·) rationalPointObj_hom).trans (Category.comp_id _))

/-- The inclusion `x ↦ (x, y)` of the fibre over a rational point of a separated scheme is a closed
immersion. -/
theorem isClosedImmersion_prodLift_point (Z Y : Over (Spec (CommRingCat.of k)))
    [IsSeparated Y.hom] (y : rationalPointObj ⟶ Y) :
    IsClosedImmersion (prod.lift (𝟙 Z) (toRationalPoint Z ≫ y)).left := by
  have : IsSeparated (prod.fst : Z ⨯ Y ⟶ Z).left := by
    rw [← Over.prodLeftIsoPullback_hom_fst]
    infer_instance
  have h : (prod.lift (𝟙 Z) (toRationalPoint Z ≫ y)).left ≫ (prod.fst : Z ⨯ Y ⟶ Z).left = 𝟙 _ := by
    rw [← Over.comp_left, prod.lift_fst]
    rfl
  have : IsClosedImmersion ((prod.lift (𝟙 Z) (toRationalPoint Z ≫ y)).left ≫
      (prod.fst : Z ⨯ Y ⟶ Z).left) := by rw [h]; infer_instance
  exact IsClosedImmersion.of_comp _ (prod.fst : Z ⨯ Y ⟶ Z).left

/-- Two rational points of a scheme locally of finite type over an algebraically closed field agree
when their closed points do. -/
theorem eq_of_closedPoint_eq [IsAlgClosed k] {Y : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType Y.hom] {p q : rationalPointObj ⟶ Y}
    (h : p.left.base (IsLocalRing.closedPoint k) = q.left.base (IsLocalRing.closedPoint k)) :
    p = q :=
  Over.OverMorphism.ext (ext_of_apply_closedPoint_eq Y.hom
    ((Over.w p).trans rationalPointObj_hom) ((Over.w q).trans rationalPointObj_hom) h)

end Point

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- Loops with one closed point have one rational point. -/
theorem loopPoint_eq_of_loopClosedPoint_eq {N : ℕ} {g g' : LoopGroup k H k}
    (h : ρ.loopClosedPoint N g = ρ.loopClosedPoint N g') :
    ρ.loopPoint N g = ρ.loopPoint N g' :=
  haveI := ρ.smooth_latticeAmbient N k
  eq_of_closedPoint_eq h

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X)
  (hG : HopfAlgebra.IsReductive k H)
include hG

/-- **Semismallness of the second projection on twisted pairs.** -/
theorem exists_pairs_fibre_bound {l m ν : X →+ ℤ} (hl : P.IsDominant l) (hm : P.IsDominant m)
    (hν : P.IsDominant ν) (M M' : ℕ) :
    ∃ d : ℕ, ∀ γ : LoopGroup k H k, ρ.IsBounded M' γ →
      loopQuotientPoint k H (CommAlgCat.of k k) γ ∈ P.arcOrbit ν →
      let F : Set (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient M' k).left :=
        ((fun p : LoopGroup k H k × LoopGroup k H k =>
            (prod.lift (ρ.loopPoint M p.1) (ρ.loopPoint M' (p.1 * p.2))).left.base
              (IsLocalRing.closedPoint k)) ''
          {p | ρ.IsBounded M p.1 ∧ ρ.IsBounded M' (p.1 * p.2) ∧
            loopQuotientPoint k H (CommAlgCat.of k k) p.1 ∈ P.arcOrbit l ∧
            loopQuotientPoint k H (CommAlgCat.of k k) p.2 ∈ P.arcOrbit m}) ∩
        (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient M' k ⟶ _).left ⁻¹'
          {ρ.loopClosedPoint M' γ}
      (F.Nonempty → ν P.twoRho + 2 * d ≤ l P.twoRho + m P.twoRho) ∧
        topologicalKrullDim ↥(closure F) ≤ d := by
  refine ⟨((l + m - ν) P.twoRho).toNat / 2, fun γ hγ hmem => ?_⟩
  obtain ⟨W, hW, hpts, hdim⟩ := exists_fibre_piece P hG ρ (N := M) hl hm hν hmem
  intro F
  have := ρ.smooth_latticeAmbient M k
  have := ρ.smooth_latticeAmbient M' k
  have := ρ.isProper_latticeAmbient M' k
  let i := prod.lift (𝟙 (ρ.latticeAmbient M k))
    (toRationalPoint (ρ.latticeAmbient M k) ≫ ρ.loopPoint M' γ)
  have : IsClosedImmersion i.left := isClosedImmersion_prodLift_point _ _ _
  have hF : F ⊆ i.left.base '' W := by
    rintro _ ⟨⟨⟨g, h⟩, ⟨hg, hgh, hgl, hhm⟩, rfl⟩, hy⟩
    have hsnd : ρ.loopClosedPoint M' (g * h) = ρ.loopClosedPoint M' γ := by
      refine Eq.trans ?_ hy
      have e := prod.lift_snd (ρ.loopPoint M g) (ρ.loopPoint M' (g * h))
      exact (congrArg (fun f => f.left.base (IsLocalRing.closedPoint k)) e).symm
    refine ⟨ρ.loopClosedPoint M g, (hpts.superset ⟨g, ⟨hg, hgl, ?_⟩, rfl⟩).1, ?_⟩
    · have hc := loopQuotientPoint_ground_eq_iff.1
        ((ρ.loopClosedPoint_eq_iff_class hG P hgh hγ).1 hsnd)
      rw [mul_inv_rev, mul_assoc, ← loopQuotientPoint_ground_eq_iff] at hc
      exact hc ▸ hhm
    · have e : ρ.loopPoint M g ≫ i =
          prod.lift (ρ.loopPoint M g) (ρ.loopPoint M' (g * h)) := by
        rw [loopPoint_eq_of_loopClosedPoint_eq ρ hsnd]
        refine prod.hom_ext ?_ ?_
        · rw [Category.assoc, prod.lift_fst, prod.lift_fst, Category.comp_id]
        · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← Category.assoc]
          refine (congrArg (· ≫ _) (Over.OverMorphism.ext ?_)).trans (Category.id_comp _)
          exact (Over.w (ρ.loopPoint M g)).trans rationalPointObj_hom
      exact congrArg (fun f => f.left.base (IsLocalRing.closedPoint k)) e
  have hcl : closure F ⊆ i.left.base '' closure W :=
    closure_minimal (hF.trans (Set.image_mono subset_closure))
      (i.left.isClosedEmbedding.isClosedMap _ isClosed_closure)
  have hle : topologicalKrullDim ↥(closure F) ≤ topologicalKrullDim ↥(closure W) :=
    (topologicalKrullDim_mono hcl).trans
      (((i.left.isClosedEmbedding.isEmbedding.homeomorphImage
        (closure W)).isHomeomorph.topologicalKrullDim_eq).symm.le)
  rcases hdim with h | ⟨d, hd, hd'⟩
  · rw [h, Set.image_empty] at hF
    refine ⟨fun ⟨z, hz⟩ => (hF hz).elim, ?_⟩
    rw [Set.subset_empty_iff.1 hF, closure_empty]
    exact (Order.krullDim_eq_bot_iff.2 ⟨fun C =>
      C.isIrreducible'.nonempty.elim fun x _ => x.2.elim⟩).trans_le bot_le
  · simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply] at hd ⊢
    refine ⟨fun _ => by omega, hle.trans (hd'.trans ?_)⟩
    exact_mod_cast (show d ≤ (l P.twoRho + m P.twoRho - ν P.twoRho).toNat / 2 by omega)

end LanglandsSatake

end
