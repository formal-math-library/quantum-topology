/-
Composing subspaces with the relation of a matrix.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.ExtendClosedImmersion
import Canon.Lemmas.AlgebraicGeometry.SigmaClosedImmersion
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Canon.Lemmas.LanglandsStatement.Satake.AmbientPoints
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Grafting subspaces on a relation

Let the rows of `X` and of `Y` together be independent, in that the matrix `[X; Y]` has a right
inverse.  Sending the span of the rows of `M` to the span of the rows of `M * X` and of `Y` is a
closed immersion of disjoint unions of Grassmannians: adding coordinate lines followed by a
substitution.  For families it gives a closed immersion of lattice ambient varieties.

## Main definitions

* `LanglandsSatake.graftFactor`: the map of one factor.
* `LanglandsSatake.graftAmbient`: the map of lattice ambient varieties.

## Main results

* `LanglandsSatake.isClosedImmersion_graftFactor`, `LanglandsSatake.isClosedImmersion_graftAmbient`.
* `LanglandsSatake.chartPoint_graftFactor`, `LanglandsSatake.ambientPoint_graftAmbient`: the
  values on points.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake

variable {K : Type u} [CommRing K] {ι κ : Type u} [Fintype ι] [Fintype κ] {b : ℕ}

/-- The dimensions after adding `b` rows still fit. -/
theorem graft_dim_lt (hb : Fintype.card ι + b ≤ Fintype.card κ)
    (d : Fin (Fintype.card ι + 1)) : d.1 + b < Fintype.card κ + 1 := by
  have := d.2
  omega

section Factor

variable [DecidableEq ι] (hb : Fintype.card ι + b ≤ Fintype.card κ)
  (G : Matrix (ι ⊕ Fin b) κ K) (hG : ∃ D : Matrix κ (ι ⊕ Fin b) K, G * D = 1)

/-- The span of the rows of `M` goes to that of the rows of `[M 0; 0 1] * G`. -/
def graftFactor : latticeFactor K ι ⟶ latticeFactor K κ :=
  Over.homMk (Sigma.desc fun d : Fin (Fintype.card ι + 1) =>
      (Grassmannian.extend K ι d.1 b ≫ Grassmannian.substitution (d.1 + b) (RingHom.id K) G hG) ≫
        latticeFactorι K κ ⟨d.1 + b, graft_dim_lt hb d⟩)
    (Sigma.hom_ext _ _ fun d => by
      dsimp only [latticeFactor, grassmannianScheme, Over.mk_left, Over.mk_hom]
      erw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, latticeFactorι_hom, Category.assoc]
      refine (congrArg (Grassmannian.extend K ι d.1 b ≫ ·)
        (Grassmannian.substitution_toBase (d.1 + b) (RingHom.id K) G hG)).trans ?_
      simp [Grassmannian.extend_toBase])

/-- The map on one Grassmannian. -/
theorem latticeFactorι_graftFactor (d : Fin (Fintype.card ι + 1)) :
    latticeFactorι K ι d ≫ (graftFactor hb G hG).left =
      (Grassmannian.extend K ι d.1 b ≫ Grassmannian.substitution (d.1 + b) (RingHom.id K) G hG) ≫
        latticeFactorι K κ ⟨d.1 + b, graft_dim_lt hb d⟩ :=
  Sigma.ι_desc (fun d : Fin (Fintype.card ι + 1) =>
      (Grassmannian.extend K ι d.1 b ≫ Grassmannian.substitution (d.1 + b) (RingHom.id K) G hG) ≫
        latticeFactorι K κ ⟨d.1 + b, graft_dim_lt hb d⟩) d

/-- Grafting is a closed immersion on one factor. -/
theorem isClosedImmersion_graftFactor : IsClosedImmersion (graftFactor hb G hG).left := by
  let e : Fin (Fintype.card ι + 1) → Fin (Fintype.card κ + 1) :=
    fun d => ⟨d.1 + b, graft_dim_lt hb d⟩
  exact isClosedImmersion_sigmaDesc_ι
    (fun d : Fin (Fintype.card ι + 1) => Grassmannian.scheme K ι d.1)
    (fun d : Fin (Fintype.card κ + 1) => Grassmannian.scheme K κ d.1) e
    (fun _ _ hab => Fin.ext (Nat.add_right_cancel (congrArg Fin.val hab)))
    (fun d => Grassmannian.extend K ι d.1 b ≫
      Grassmannian.substitution (d.1 + b) (RingHom.id K) G hG) fun d => by
    have := Grassmannian.isClosedImmersion_extend K ι d.1 b
    have := Grassmannian.isClosedImmersion_substitution (d.1 + b) (RingHom.id K) G
      Function.surjective_id hG
    infer_instance

/-- The value on the point of a matrix. -/
theorem chartPoint_graftFactor {R : Type u} [CommRing R] [Algebra K R]
    (d : Fin (Fintype.card ι + 1)) (M : Matrix (Fin d) ι R) (J : Fin d → ι)
    (h : IsUnit (M.submatrix id J).det) (J' : Fin (d.1 + b) → κ)
    (h' : IsUnit ((Grassmannian.blockMatrix M b * G.map (algebraMap K R)).submatrix id J').det) :
    (Grassmannian.chartPoint M J h ≫ latticeFactorι K ι d) ≫ (graftFactor hb G hG).left =
      Grassmannian.chartPoint (Grassmannian.blockMatrix M b * G.map (algebraMap K R)) J' h' ≫
        latticeFactorι K κ ⟨d.1 + b, graft_dim_lt hb d⟩ := by
  have hblock : IsUnit ((Grassmannian.blockMatrix M b).submatrix id
      (Sum.map J id ∘ finSumFinEquiv.symm)).det := by
    rwa [Grassmannian.det_blockMatrix_submatrix]
  refine (Category.assoc _ _ _).trans ((congrArg (Grassmannian.chartPoint M J h ≫ ·)
    (latticeFactorι_graftFactor hb G hG d)).trans ?_)
  rw [← Category.assoc, ← Category.assoc, Grassmannian.chartPoint_extend M J h _ hblock,
    Grassmannian.chartPoint_substitution (RingHom.comp_id _) G hG _ _ hblock J' h']

end Factor

section Ambient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {A B : ℕ} {b : Fin ρ.count → ℕ}
  (hb : ∀ j, Fintype.card (ρ.Slots j A) + b j ≤ Fintype.card (ρ.Slots j B))
  (G : ∀ j, Matrix (ρ.Slots j A ⊕ Fin (b j)) (ρ.Slots j B) K)
  (hG : ∀ j, ∃ D : Matrix (ρ.Slots j B) (ρ.Slots j A ⊕ Fin (b j)) K, G j * D = 1)

/-- Grafting in every representation. -/
def graftAmbient : ρ.latticeAmbient A K ⟶ ρ.latticeAmbient B K :=
  Limits.Pi.map fun j => graftFactor (hb j) (G j) (hG j)

/-- The map on one factor. -/
theorem graftAmbient_factor (j : Fin ρ.count) :
    (graftAmbient ρ hb G hG).left ≫ ρ.ambientFactor B K j =
      ρ.ambientFactor A K j ≫ (graftFactor (hb j) (G j) (hG j)).left :=
  congrArg Over.Hom.left (Pi.map_π (fun j => graftFactor (hb j) (G j) (hG j)) j)

/-- Grafting is a closed immersion of lattice ambient varieties. -/
theorem isClosedImmersion_graftAmbient : IsClosedImmersion (graftAmbient ρ hb G hG).left := by
  have : ∀ j, Mono (graftFactor (hb j) (G j) (hG j)) := fun j => by
    have := isClosedImmersion_graftFactor (hb j) (G j) (hG j)
    exact Over.mono_of_mono_left _
  have : Mono (graftAmbient ρ hb G hG) := Pi.map_mono _
  have : Mono (graftAmbient ρ hb G hG).left := Over.mono_left_of_mono _
  have hprop : IsProper (graftAmbient ρ hb G hG).left := by
    have : IsProper ((graftAmbient ρ hb G hG).left ≫ (ρ.latticeAmbient B K).hom) := by
      rw [Over.w]
      infer_instance
    exact IsProper.of_comp _ (ρ.latticeAmbient B K).hom
  exact (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨hprop, inferInstance⟩

/-- The value on the point of a family of matrices. -/
theorem ambientPoint_graftAmbient {R : Type u} [CommRing R] [Algebra K R] {d : ρ.AmbientDim A}
    (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j A) R) (J : ∀ j, Fin (d j) → ρ.Slots j A)
    (h : ∀ j, IsUnit ((M j).submatrix id (J j)).det)
    (J' : ∀ j, Fin ((d j).1 + b j) → ρ.Slots j B)
    (h' : ∀ j, IsUnit ((Grassmannian.blockMatrix (M j) (b j) *
      (G j).map (algebraMap K R)).submatrix id (J' j)).det) :
    ρ.ambientPoint (K := K) A M J h ≫ (graftAmbient ρ hb G hG).left =
      ρ.ambientPoint (K := K) B (d := fun j => ⟨(d j).1 + b j, graft_dim_lt (hb j) (d j)⟩)
        (fun j => Grassmannian.blockMatrix (M j) (b j) * (G j).map (algebraMap K R)) J' h' := by
  refine ρ.ambient_hom_ext B ?_ fun j => ?_
  · rw [Category.assoc, Over.w, MatrixRealisation.ambientPoint_hom,
      MatrixRealisation.ambientPoint_hom]
  · rw [Category.assoc, graftAmbient_factor, ← Category.assoc,
      MatrixRealisation.ambientPoint_factor, MatrixRealisation.ambientPoint_factor]
    exact chartPoint_graftFactor (hb j) (G j) (hG j) (d j) (M j) (J j) (h j) (J' j) (h' j)

end Ambient

end LanglandsSatake

end
