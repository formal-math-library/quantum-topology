import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Model
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.LanglandsSatake.GLTwoMinuscule
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.LanglandsStatement.Satake.BoundedPoints
import Canon.Lemmas.LanglandsStatement.Satake.WindowModel

/-!
# The point of a central cocharacter of `GL₂`

For a cocharacter `l` with equal values the loop `t^l` is scalar, so its orbit is one point, which
is closed, and in each ambient of a level of `t^l` the Schubert variety is the closed point of
`t^l`, the image of a section of the ambient over the field.

## Main results

* `LanglandsSatake.glTwo_central_variety`, `LanglandsSatake.glTwo_central_boundary`.
* `LanglandsSatake.loopClosedPoint_glTwo_eq_iff`, `LanglandsSatake.exists_closedImmersion_point`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry LanglandsStatement MatrixRealisation HopfPoint
open HopfAlgebra.GLTwoBorelTorus

namespace LanglandsSatake

universe u

attribute [local instance] zariskiTopologyPoints

/-- The point of a loop is the image of a smooth point under a closed immersion. -/
theorem exists_closedImmersion_point {k : Type u} [Field k] [IsAlgClosed k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (N : ℕ) (g : LoopGroup k H k) :
    ∃ (Z : Over (Spec (CommRingCat.of k))) (f : Z ⟶ ρ.latticeAmbient N k),
      Smooth Z.hom ∧ IsClosedImmersion f.left ∧ Set.range f.left = {ρ.loopClosedPoint N g} := by
  let Z : Over (Spec (CommRingCat.of k)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  let f : Z ⟶ ρ.latticeAmbient N k := ρ.loopPoint N g
  have hiso : IsIso Z.hom := by
    show IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k)))
    rw [show CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) from rfl, Spec.map_id]
    infer_instance
  have := ρ.isProper_latticeAmbient N k
  have : IsClosedImmersion (f.left ≫ (ρ.latticeAmbient N k).hom) := by
    rw [Over.w f]
    infer_instance
  have : Subsingleton Z.left := Z.hom.homeomorph.subsingleton
  refine ⟨Z, f, inferInstance, IsClosedImmersion.of_comp f.left (ρ.latticeAmbient N k).hom, ?_⟩
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨IsLocalRing.closedPoint k, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact congrArg f.left.base (Subsingleton.elim z _)

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

/-- On the standard lattices two loops of level `N` give one point exactly when they have one
class. -/
theorem loopClosedPoint_glTwo_eq_iff {N : ℕ} {g g' : LoopGroup k (G k) k}
    (hg : (GLTwoSchubert.standard k).IsBounded N g)
    (hg' : (GLTwoSchubert.standard k).IsBounded N g') :
    (GLTwoSchubert.standard k).loopClosedPoint N g =
        (GLTwoSchubert.standard k).loopClosedPoint N g' ↔
      loopQuotientPoint k (G k) (CommAlgCat.of k k) g =
        loopQuotientPoint k (G k) (CommAlgCat.of k k) g' := by
  have := connectedSpace_glTwo k
  have hG := isReductive_glTwo k
  have := hG.1
  obtain ⟨ι, _, D, b, F, -, -, -, μ, -, -, -, -, -, -, -, -, -, -, -, hμ⟩ :=
    (glTwo k).exists_latticeModel hG
  obtain ⟨n, _, V, hgen, hband, hwin⟩ := (GLTwoSchubert.standard k).exists_windowModel D.torus
  exact IsModel.loopClosedPoint_eq_iff ⟨hgen, hμ, hband, hwin⟩ hg hg'

variable {l : ℤ × ℤ →+ ℤ}

omit [CharZero k] in
/-- The orbit of a central cocharacter is its point. -/
theorem glTwo_central_arcOrbit (hl : l (1, 0) = l (0, 1)) :
    (glTwo k).arcOrbit l = {(glTwo k).grassmannianPoint l} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp [HopfAlgebra.BorelTorus.grassmannianPoint]⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  refine loopQuotientPoint_ground_eq_iff.2 ⟨a⁻¹, ?_⟩
  have key : (glTwo k).loopPoint l * ArcGroup.toLoopGroup k (G k) k a =
      ArcGroup.toLoopGroup k (G k) k a * (glTwo k).loopPoint l := by
    refine (GLTwoSchubert.loopMatrix k k).injective (Units.ext ?_)
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, GLTwo.matrixEquiv_apply,
      GLTwoSchubert.loopPoint_matrix]
    fin_cases i <;> fin_cases j <;> simp [e, hl, mul_comm]
  rw [map_inv, ← key, eq_inv_mul_iff_mul_eq]
  group

/-- The orbit of a central cocharacter is closed. -/
theorem glTwo_central_closure (hl : l (1, 0) = l (0, 1)) :
    closure ((glTwo k).arcOrbit l) = (glTwo k).arcOrbit l := by
  have := connectedSpace_glTwo k
  refine subset_antisymm ?_ subset_closure
  rw [(glTwo k).closure_arcOrbit_eq (isReductive_glTwo k)
    ((glTwo_isDominant_iff k l).2 hl.ge)]
  exact Set.iUnion₂_subset fun ν hν =>
    eq_of_dominanceLE_of_le_add_one k (l := l) (by omega) hν.1 hν.2 ▸ subset_rfl

variable {N : ℕ}

/-- The Schubert variety of a central cocharacter is the closed point of `t^l`. -/
theorem glTwo_central_variety (hl : l (1, 0) = l (0, 1))
    (hb : (GLTwoSchubert.standard k).IsBounded N ((glTwo k).loopPoint l)) :
    (GLTwoSchubert.standard k).schubertVariety (glTwo k) N l =
      {(GLTwoSchubert.standard k).loopClosedPoint N ((glTwo k).loopPoint l)} := by
  have : (GLTwoSchubert.standard k).schubertPoints (glTwo k) N l =
      {(GLTwoSchubert.standard k).loopClosedPoint N ((glTwo k).loopPoint l)} := by
    refine Set.eq_singleton_iff_unique_mem.2
      ⟨⟨_, ⟨hb, 1, by simp⟩, rfl⟩, ?_⟩
    rintro _ ⟨g, ⟨hg, hgo⟩, rfl⟩
    rw [glTwo_central_arcOrbit k hl] at hgo
    exact (loopClosedPoint_glTwo_eq_iff k hg hb).2 hgo
  rw [schubertVariety, this]
  exact ((GLTwoSchubert.standard k).isClosed_loopClosedPoint _).closure_eq

/-- The boundary of a central cocharacter is empty at every level. -/
theorem glTwo_central_boundary (hl : l (1, 0) = l (0, 1)) :
    (GLTwoSchubert.standard k).levelPoints N
      (closure ((glTwo k).arcOrbit l) \ (glTwo k).arcOrbit l) = ∅ := by
  rw [glTwo_central_closure k hl, Set.sdiff_self]
  exact Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun g hg => hg.2)

end LanglandsSatake

end
