/-
Single homeomorphisms of the interval in actions by evaluation.
-/
import Canon.Lemmas.FurtherNotions.BlobComplex.Evaluation
import Canon.Lemmas.StatementNotions.OneBall.Maps
import Canon.Lemmas.StatementNotions.PLBlobChain.Fields
import Canon.Lemmas.StatementNotions.PLFields.Functions

/-!
# Single homeomorphisms of the interval in actions by evaluation

If the families of homeomorphisms of the unit interval act on the blob complex of the cylinder
`Y × [0, 1]` by evaluation, then a single homeomorphism `f` acts as `Y × f`.  So it does not act as
the identity if all functions are fields, whether `Y` has a boundary or not.

## Main results

* `FurtherNotions.BlobComplex.IsEvaluationMap.nonempty_homotopy`: on products of `Y` with families of
  homeomorphisms of the interval all evaluation maps agree up to homotopy.
* `FurtherNotions.BlobComplex.ActsByEvaluation.isPushMap`: the action of single homeomorphisms.
* `FurtherNotions.BlobComplex.not_actsByEvaluation_of_vertexChain_eq`: if every single homeomorphism
  acts as the identity, then the families do not act by evaluation.
-/

open CategoryTheory MonoidalCategory Opposite Set Simplicial
open ChainFactorization PLBlob LocalRelations StatementNotions.ChainPairing FieldTheoryResults.BlobAction

universe w

noncomputable section

namespace FurtherNotions.BlobComplex

variable {K : Type w} [CommRing K] {k : ℕ} {Y : Manifold k}

section

variable {S : SystemOfFields (k + 1)} {U : LocalRelations S K}
  {C : Set (S.Field (Y.cylinder .unit).boundary)}

/-- **On products all evaluation maps agree up to homotopy.** -/
theorem IsEvaluationMap.nonempty_homotopy
    {e e' : cylinderHomeoChains K Y ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (he : IsEvaluationMap (Y := Y) U e) (he' : IsEvaluationMap (Y := Y) U e') :
    Nonempty (Homotopy (SSet.chainComplexMap (homeosToProducts Y) (ModuleCat.of K K) ▷ _ ≫ e)
      (SSet.chainComplexMap (homeosToProducts Y) (ModuleCat.of K K) ▷ _ ≫ e')) :=
  let ⟨H⟩ := he.nonempty_homotopy_trivialAction
  he'.nonempty_homotopy_trivialAction.map fun H' => H.trans H'.symm

/-- In an action by evaluation a single homeomorphism `f` of the interval acts as `Y × f`: it
carries the blobs, the field and the labels of a diagram along. -/
theorem ActsByEvaluation.isPushMap
    {a : (embeddingChains K ∅).X ⊗ U.blobComplex C ⟶ U.blobComplex C} (ha : ActsByEvaluation U a)
    {f : OneBall.unit ⟶ .unit} {φ : (embeddings ∅) _⦋0⦌} (hφ : ∀ t x, φ.1 t x = f.1 x) :
    IsPushMap (.homeo (Y.cylinderHomeo f)) ((λ_ _).inv ≫ vertexChain K φ ▷ _ ≫ a) := by
  obtain ⟨e, he, h⟩ := ha
  obtain ⟨τ, hτ⟩ := exists_isProductFamily (Y := Y) (σ := φ) fun t x =>
    (EquivLike.surjective f.1 x).imp fun z hz => (hφ t z).trans hz
  have h' {p n : ℕ} (hn : 0 + p = n) (b : (U.blobComplex C).X p) :
      pairing a hn (simplexChain K ⟨φ⟩) b = pairing e hn (simplexChain K ⟨τ⟩) b := by
    subst hn
    exact h φ τ hτ b
  have hae : vertexChain K φ ▷ U.blobComplex C ≫ a = (λ_ _).hom ≫ ((λ_ _).inv ≫
      unitHom (simplexChain K ⟨τ⟩ : (cylinderHomeoChains K Y).X 0) ▷ _ ≫ e) :=
    (unit_left_iff _ _ _).2 fun {n} b => (h' (zero_add n) b).trans
      ((unit_left_iff _ _ _).1 (Iso.hom_inv_id_assoc (λ_ _) _).symm b)
  rw [hae, Iso.inv_hom_id_assoc]
  exact he (Y.cylinderHomeo f) τ fun t => funext fun q =>
    Manifold.cylinder_ext (((hτ t).2 q).2.trans (hφ t _)) ((hτ t).2 q).1

end

variable [Nontrivial K] {U : LocalRelations (functions (k + 1) Bool) K} {y : Y} (hy : y ∉ Y.rim)
  {C : Set ((functions (k + 1) Bool).Field (Y.cylinder .unit).boundary)}
  (hC : ⟨fun _ => false, k.le_succ⟩ ∈ C)
include hy hC

/-- If all functions to a set with two elements are fields, then a homeomorphism of the interval
that moves a point does not act as the identity on the blob complex of the cylinder over `Y`. -/
theorem not_isPushMap_cylinderHomeo_id {f : OneBall.unit ⟶ OneBall.unit} {s} (hs : f.1 s ≠ s) :
    ¬IsPushMap (.homeo (Y.cylinderHomeo f)) (𝟙 (U.blobComplex C)) := by
  classical
  let S := functions (k + 1) Bool
  let q : Y.cylinder .unit := ⟨Fin.cons s.1 y.1, s.2, y.2⟩
  let u : S.Field (Y.cylinder .unit) := ⟨fun p => decide (p = q), le_rfl⟩
  have hq : q ∉ range (Y.cylinder .unit).incl := by
    rw [Y.mem_range_cylinder_incl]
    rintro (⟨z, hz⟩ | ⟨z, hz⟩ | ⟨z, hz⟩)
    · obtain rfl : OneBall.unit.first = s := congrArg (Y.cylinderHeight .unit) hz
      exact hs (PLBlob.OneBall.map_first f)
    · obtain rfl : OneBall.unit.last = s := congrArg (Y.cylinderHeight .unit) hz
      exact hs (PLBlob.OneBall.map_last f)
    · obtain rfl : Y.bdryIncl (Y.bdry.cylinderProj _ z) = y := congrArg (Y.cylinderProj .unit) hz
      exact hy (Y.bdryIncl_mem_rim _)
  have hb : S.bd u = ⟨fun _ => false, k.le_succ⟩ := S.restricts_incl_iff.1 <|
    funext fun x => (decide_eq_false fun h => hq ⟨x, h⟩).symm
  have hu : S.bd u ∈ C := hb ▸ hC
  intro h
  obtain ⟨B, w, -, ⟨hw, hwC⟩, -, -⟩ := h 0 .ofIsEmpty u 0 (isDiagram_empty (by simp) hu)
  have h2 : u = w := ofField_injOn hu hwC
    ((Category.comp_id _).symm.trans (h.ofField_comp hu hw.restricts_proj))
  have h3 : u.1 (Y.cylinderHomeo f q) = true :=
    h2 ▸ (congrFun hw.restricts_proj q).symm.trans (decide_eq_true rfl)
  exact hs (congrArg (Y.cylinderHeight .unit) (of_decide_eq_true h3))

/-- If all functions to a set with two elements are fields, and every single homeomorphism of the
interval acts as the identity on the blob complex of the cylinder over `Y`, then the families of
homeomorphisms do not act by evaluation. -/
theorem not_actsByEvaluation_of_vertexChain_eq
    {a : (embeddingChains K ∅).X ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (ha : ∀ φ, vertexChain K φ ▷ _ ≫ a = (λ_ _).hom) : ¬ActsByEvaluation U a := by
  intro h
  obtain ⟨f, hf⟩ := OneBall.exists_map_half
  obtain ⟨φ, hφ⟩ := exists_embedding zero_lt_one le_rfl le_rfl f (T := ∅) nofun
  have h1 := h.isPushMap fun t x => Subtype.ext (hφ t x)
  rw [ha, Iso.inv_hom_id] at h1
  let s : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  refine not_isPushMap_cylinderHomeo_id hy hC (s := s) (fun e => ?_) h1
  have h2 := (hf s rfl).symm.trans (congrArg Subtype.val e)
  norm_num [s] at h2

end FurtherNotions.BlobComplex

end
