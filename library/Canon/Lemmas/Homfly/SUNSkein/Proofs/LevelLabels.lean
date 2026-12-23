/-
The modular category of Andersen and Ueno: Blanchet's category with the labels of `Γ_{N,K}`.
-/
import Canon.Homfly.SUNSkein.Proofs
import Canon.Lemmas.TensorCat.SubcategoryModular

/-!
# The category `H^{SU(N)}_K` with the labels of `Γ_{N,K}`

Andersen and Ueno label the points of an object by the Young diagrams of `Γ_{N,K}`, those with
fewer than `N` rows and first row of length at most `K`.  Blanchet's category
`Homfly.SUNSkeinCategory` has further labels, for instance the column with `N` cells.  The category
of Andersen and Ueno is its full subcategory on the rows of points labelled by `Γ_{N,K}`: the
morphisms between two such rows are the same, and so are the negligible ones, as the definition of
a negligible morphism speaks of these two rows only.  It is modular, with the same data.

## Main definitions

* `Homfly.SUNSkeinCategory.levelCategory N K x s`: the category with the labels of `Γ_{N,K}`.
* `Homfly.SUNSkeinCategory.levelPoint x s μ`: the point labelled `μ`.

## Main results

* `Homfly.SUNSkeinCategory.levelCategory_modular`: this category is modular.
-/

universe w v u

open CategoryTheory MonoidalCategory YoungDiagram

noncomputable section

namespace TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (P : ObjectProperty C)

/-- An object of a full subcategory is simple when it is so in the category. -/
theorem isSimpleObject_fullSubcategory {X : P.FullSubcategory} (h : IsSimpleObject k X.obj) :
    IsSimpleObject k X := by
  refine ⟨fun a b hab => h.1 (congrArg InducedCategory.Hom.hom hab), fun f => ?_⟩
  obtain ⟨a, ha⟩ := h.2 f.hom
  exact ⟨a, P.hom_ext ha⟩

/-- A dominating family with members in a full subcategory dominates it. -/
theorem dominates_fullSubcategory {J : Type*} {S : J → P.FullSubcategory}
    (h : Dominates k fun j => (S j).obj) : Dominates k S := by
  intro X Y f
  have key : ∀ g ∈ Submodule.span k {g : X.obj ⟶ Y.obj |
      ∃ (j : J) (a : X.obj ⟶ (S j).obj) (b : (S j).obj ⟶ Y.obj), g = a ≫ b},
      (ObjectProperty.homMk g : X ⟶ Y) ∈ Submodule.span k {g : X ⟶ Y |
        ∃ (j : J) (a : X ⟶ S j) (b : S j ⟶ Y), g = a ≫ b} := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨j, a, b, rfl⟩ := hg
      exact Submodule.subset_span ⟨j, ObjectProperty.homMk a, ObjectProperty.homMk b, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add g g' _ _ hg hg' => exact Submodule.add_mem _ hg hg'
    | smul c g _ hg => exact Submodule.smul_mem _ c hg
  exact key _ (h _ _ f.hom)

end TensorCat

namespace Homfly.SUNSkeinCategory

variable {N K : ℕ}

/-- The objects of `H^{SU(N)}_K`: the rows of points, each with a sign and a label in `Γ_{N,K}`. -/
def levelRows (N K : ℕ) (x s : ℂˣ) : ObjectProperty (SUNSkeinCategory ℂ N x s) :=
  signedRows fun μ : admissible N K => young x s μ.1

instance (x s : ℂˣ) : (levelRows N K x s).IsMonoidal :=
  isMonoidal_signedRows _

/-- The category `H^{SU(N)}_K` of Andersen and Ueno: rows of points with labels in `Γ_{N,K}`. -/
def levelCategory (N K : ℕ) (x s : ℂˣ) : LinearMonoidalCat.{0, 0, 0} ℂ where
  carrier := (levelRows N K x s).FullSubcategory

instance (x s : ℂˣ) : BraidedCategory (levelCategory N K x s) :=
  inferInstanceAs (BraidedCategory (levelRows N K x s).FullSubcategory)

instance (x s : ℂˣ) : RightRigidCategory (levelCategory N K x s) :=
  (levelRows N K x s).rightRigidFullSubcategory fun _ => signedRows_rightDual _

/-- The twist of `H^{SU(N)}_K`, that of Blanchet's category. -/
def levelTwist (N K : ℕ) (x s : ℂˣ) : 𝟭 (levelCategory N K x s) ≅ 𝟭 (levelCategory N K x s) :=
  TensorCat.restrictTwist (levelRows N K x s) (twist x s)

/-- The point labelled by a diagram of `Γ_{N,K}`. -/
def levelPoint (x s : ℂˣ) (μ : admissible N K) : levelCategory N K x s :=
  (⟨young x s μ.1, signedRows_self _ μ⟩ : (levelRows N K x s).FullSubcategory)

/-- **The category with the labels of `Γ_{N,K}` is modular.**  It is a ribbon category, its points
labelled by single diagrams are simple and pairwise not isomorphic, they dominate, the empty
diagram is the unit object, the dual of `μ` is `μ†`, and the matrix of the invariants of the Hopf
link coloured by the diagrams is invertible. -/
theorem levelCategory_modular (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ)
    (hs : IsPrimitiveRoot s (2 * (N + K))) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) [Fintype (admissible N K)]
    [DecidableEq (admissible N K)] :
    TensorCat.IsRibbon (levelTwist N K x s) ∧
      (∀ μ, IsSimpleObject ℂ (levelPoint (N := N) (K := K) x s μ)) ∧
      (∀ μ ν, Nonempty (levelPoint (N := N) (K := K) x s μ ≅ levelPoint x s ν) → μ = ν) ∧
      TensorCat.Dominates ℂ (levelPoint (N := N) (K := K) x s) ∧
      (∃ h : ⊥ ∈ admissible N K,
        Nonempty (levelPoint x s ⟨⊥, h⟩ ≅ 𝟙_ (levelCategory N K x s))) ∧
      (∀ μ : admissible N K, ∃ h : sunDual N μ.1 ∈ admissible N K,
        Nonempty ((levelPoint x s μ)ᘁ ≅ levelPoint x s ⟨sunDual N μ.1, h⟩)) ∧
      (Matrix.of fun μ ν : admissible N K => TensorCat.endScalar ℂ
        (TensorCat.sPairing (levelTwist N K x s) (levelPoint x s μ) (levelPoint x s ν))).det ≠ 0 := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8⟩ := sunSkeinCategory_modular_proved N K hN hK x s hs hxs hx
  refine ⟨TensorCat.isRibbon_restrictTwist _ _ (fun _ => signedRows_rightDual _) h1,
    fun μ => TensorCat.isSimpleObject_fullSubcategory _ (h2 μ.1 μ.2),
    fun μ ν ⟨e⟩ => Subtype.ext (h3 μ.1 μ.2 ν.1 ν.2 ⟨(levelRows N K x s).ι.mapIso e⟩),
    TensorCat.dominates_fullSubcategory _ h5, ⟨?_, ?_⟩, fun μ => ?_, ?_⟩
  · have : (∃ m, m ≤ K) ∧ ∃ m, m < N := ⟨⟨0, K.zero_le⟩, 0, by omega⟩
    simpa [admissible, rowLen, colLen] using this
  · exact h6.map fun e => (levelRows N K x s).isoMk e
  · obtain ⟨h, ⟨e⟩⟩ := h7 μ.1 μ.2
    exact ⟨h, ⟨(levelRows N K x s).isoMk e⟩⟩
  · classical
    have h := h8 (admissible N K).toFinset fun μ => Set.mem_toFinset
    let e : admissible N K ≃ (admissible N K).toFinset := Equiv.subtypeEquivRight fun μ => by simp
    rw [← Matrix.det_submatrix_equiv_self e] at h
    convert h using 2
    ext μ ν
    exact TensorCat.endScalar_fullSubcategory ℂ (levelRows N K x s) _

end Homfly.SUNSkeinCategory

end
