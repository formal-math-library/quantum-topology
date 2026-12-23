/-
Cylinders that rename the vertices of defect surfaces.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.Bordism.Relabel
import Canon.DefectTQFT.RTDefect.Theory
import Canon.Bordism.Monoidal
import Canon.Lemmas.DefectTQFT.Bord.StructureMaps
import Canon.Lemmas.DefectTQFT.RTDefect.EmptyModels
import Canon.Lemmas.DefectTQFT.RTDefect.Sums
import Canon.Lemmas.DefectTQFT.RTDefect.SurfaceCylinder
import Canon.Lemmas.Bordism.Cylinder

/-!
# Cylinders that rename the vertices of defect surfaces

A diffeomorphism of surfaces that carries one triangulation onto another, the vertices renamed,
gives a cylinder that renames them.  So the rebracketing, the exchange and the removal of an empty
summand of disjoint unions are defect cobordisms, and cylinders have disjoint unions.

## Main results

* `FurtherTheory.RTDefect.exists_renamingCylinder`: the cylinder.
* `FurtherTheory.RTDefect.exists_swap`, `FurtherTheory.RTDefect.exists_half`,
  `FurtherTheory.RTDefect.exists_assoc`: the structure cylinders.
* `FurtherTheory.RTDefect.isUnion_of_toHom_eq_id`: disjoint unions of cylinders.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB DefectTQFT DefectTQFT.RTDefect Finset

noncomputable section

universe u

namespace FurtherTheory.RTDefect

variable {D : DefectData.{u} 3}

/-- The points of the realisation of a defect surface. -/
abbrev Points (S : DefectSurface D) : Type :=
  ↥(⋃ s ∈ S.triangulation.faces, AbstractSimplicialComplex.closedFace s)

/-- The map `g` carries the triangulation of `S` onto that of `S'`, the vertices renamed by `f`. -/
def Renames (S S' : DefectSurface D) (f : ℕ → ℕ) (g : S.surface.carrier → S'.surface.carrier) :
    Prop :=
  ∀ y' : Points S', ∃ y : Points S,
    g (S.triangulation.toHomeomorph y) = S'.triangulation.toHomeomorph y' ∧
      ∀ i j, S'.vertex j = f (S.vertex i) → y'.1 j = y.1 i

/-- The inverse map carries the triangulation back. -/
theorem Renames.symm {S S' : DefectSurface D} {f f' : ℕ → ℕ}
    {g : S.surface.carrier ≃ S'.surface.carrier} (h : Renames S S' f g)
    (hf : Set.InjOn f S.shape.complex.vertices) (hN : S'.shape.complex = S.shape.complex.map f)
    (hf' : ∀ v ∈ S.shape.complex.vertices, f' (f v) = v) : Renames S' S f' g.symm := fun y => by
  obtain ⟨y₀, hy₀, hc⟩ :=
    h (S'.triangulation.toHomeomorph.symm (g (S.triangulation.toHomeomorph y)))
  rw [Homeomorph.apply_symm_apply] at hy₀
  obtain rfl := S.triangulation.toHomeomorph.injective (g.injective hy₀)
  refine ⟨_, ?_, fun i j hij => (hc j i ?_).symm⟩
  · rw [Homeomorph.apply_symm_apply, g.symm_apply_apply]
  · have hi : S'.vertex i ∈ S'.shape.complex.vertices := StratifiedComplex.mem_vertices_of_mem
      ((S'.isRealisation.2.2.1 {i}).1 (S'.triangulation.singleton_mem i)) (by simp)
    rw [hN, StratifiedComplex.vertices_map hf] at hi
    obtain ⟨v, hv, hvi⟩ := hi
    rw [hij, ← hvi, hf' v hv]

/-- A diffeomorphism that carries the triangulation of `S` onto that of `S'`, the vertices renamed
by `f`, gives a cylinder that renames them. -/
theorem exists_renamingCylinder (S S' : DefectSurface D) (f : ℕ → ℕ)
    (hf : Set.InjOn f S.shape.complex.vertices)
    (hN : S'.shape.complex = S.shape.complex.map f)
    (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hg : S.surface.orientation.Preserves S'.surface.orientation g) (h : Renames S S' f g) :
    ∃ A : DefectCobordism S S', A.IsRenaming f ∧
      A.toBordismB = (BordismB.cylinder S.surface).relabelOut g hg := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := S.isRealisation
  obtain ⟨T, w, hT, hin, hout⟩ :=
    exists_cylinderTriangulation S.surface S.shape S.triangulation S.vertex h1 h2 h3 h4 h5
  refine ⟨{ toExtendedBordismB := ⟨(BordismB.cylinder S.surface).relabelOut g hg, 0⟩
            shape := DefectBordism.renumber f hf hN
            triangulation := T
            vertex := w
            isRealisation := hT
            in_compat := hin
            out_compat := fun y' z hz => ?_ },
    ⟨rfl, Prebordism.CollarEquiv.refl (DefectBordism.renumber f hf hN).hasEnds⟩, rfl⟩
  obtain ⟨y, hy, hcoord⟩ := h y'
  have hc : ∀ i j, w j = (DefectBordism.cylinder S.shape).outMap (S.vertex i) →
      (z : Fin T.numVertices → ℝ) j = y.1 i := fun i j hij => by
    have hi : S.vertex i ∈ S.shape.complex.vertices :=
      StratifiedComplex.mem_vertices_of_mem
        ((h3 {i}).1 (S.triangulation.singleton_mem i)) (by simp)
    have hfi : f (S.vertex i) ∈ S'.shape.complex.vertices := by
      rw [hN, StratifiedComplex.vertices_map hf]
      exact ⟨_, hi, rfl⟩
    obtain ⟨t, ht, hit⟩ : ∃ t ∈ S'.shape.complex.faces, f (S.vertex i) ∈ t :=
      ⟨_, hfi, Finset.mem_singleton_self _⟩
    obtain ⟨j', hj'⟩ := S'.isRealisation.2.2.2.1 t ht hit
    rw [← hcoord i j' hj']
    refine hz j' j (hij.trans ?_)
    show 3 * S.vertex i + 2 = 3 * Function.invFunOn f S.shape.complex.vertices (S'.vertex j') + 2
    rw [hj', hf.leftInvOn_invFunOn hi]
  refine (hout y z hc).trans ?_
  change (BordismB.cylinder S.surface).outEnd (S.triangulation.toHomeomorph y) =
    (BordismB.cylinder S.surface).outEnd (g.symm (S'.triangulation.toHomeomorph y'))
  rw [← hy, g.symm_apply_apply]

/-- The disjoint union of two defect surfaces on the disjoint union of their triangulations. -/
abbrev sumSurface (S T : DefectSurface D) : DefectSurface D where
  toExtendedSurface := S.toExtendedSurface.sum T.toExtendedSurface
  shape := S.shape.tensor T.shape
  triangulation := sumTriangulation S T
  vertex := sumVertex S T
  isRealisation := isRealisation_sum S T

/-- It is their disjoint union. -/
theorem isSum_sumSurface (S T : DefectSurface D) :
    DefectSurface.IsSum S T (sumSurface S T) := by
  obtain ⟨U, hU⟩ := exists_isSum S T
  refine ⟨_, _, isRealisation_sum S T, rfl, ?_⟩
  constructor <;> intro y z hz
  · refine Eq.trans (congrArg _ (Subtype.ext (funext fun k => ?_)))
      (S.triangulation.sum_toHomeomorph_inl T.triangulation y)
    induction k using Fin.addCases with
    | left i => exact (hz i _ (sumVertex_castAdd S T i)).trans (Fin.append_left _ _ i).symm
    | right j =>
      obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 y.2
      obtain ⟨t, -, hz'⟩ := Set.mem_iUnion₂.1 z.2
      exact (last_eq_zero hz'.1.2 hz'.1.1 (fun i => hz i _ (sumVertex_castAdd S T i)) hy.1.2
        j).trans (Fin.append_right y.1 (0 : Fin T.triangulation.numVertices → ℝ) j).symm
  · refine Eq.trans (congrArg _ (Subtype.ext (funext fun k => ?_)))
      (S.triangulation.sum_toHomeomorph_inr T.triangulation y)
    induction k using Fin.addCases with
    | left i =>
      obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 y.2
      obtain ⟨t, -, hz'⟩ := Set.mem_iUnion₂.1 z.2
      exact (first_eq_zero hz'.1.2 hz'.1.1 (fun j => hz j _ (sumVertex_natAdd S T j)) hy.1.2
        i).trans (Fin.append_left (0 : Fin S.triangulation.numVertices → ℝ) y.1 i).symm
    | right j => exact (hz j _ (sumVertex_natAdd S T j)).trans (Fin.append_right _ _ j).symm

/-- Every point of a disjoint union lies in one summand. -/
theorem exists_eq_inl_or_inr (S T : DefectSurface D) (z : Points (sumSurface S T)) :
    (∃ y : Points S, z = S.triangulation.sumRealizationMap T.triangulation (Sum.inl y)) ∨
      ∃ y : Points T, z = S.triangulation.sumRealizationMap T.triangulation (Sum.inr y) := by
  obtain ⟨y | y, hy⟩ := (S.triangulation.bijective_sumRealizationMap T.triangulation).2 z
  · exact Or.inl ⟨y, hy.symm⟩
  · exact Or.inr ⟨y, hy.symm⟩

/-- The exchange of the summands of a disjoint union carries one triangulation onto the other. -/
theorem renames_swap (S T : DefectSurface D) : Renames (sumSurface S T) (sumSurface T S) swapRename
    (ClosedOrientedManifold.sumComm S.surface T.surface) := fun y' => by
  rcases exists_eq_inl_or_inr T S y' with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · refine ⟨S.triangulation.sumRealizationMap T.triangulation (Sum.inr y), ?_, fun i j h => ?_⟩
    · exact (congrArg (ClosedOrientedManifold.sumComm S.surface T.surface)
        (S.triangulation.sum_toHomeomorph_inr T.triangulation y)).trans
          (T.triangulation.sum_toHomeomorph_inl S.triangulation y).symm
    · show Fin.append y.1 0 j = Fin.append (0 : Fin S.triangulation.numVertices → ℝ) y.1 i
      change sumVertex T S j = swapRename (sumVertex S T i) at h
      induction i using Fin.addCases <;> induction j using Fin.addCases <;>
        simp only [sumVertex_castAdd, sumVertex_natAdd, swapRename] at h
      · split_ifs at h <;> omega
      · simp
      · rename_i a b
        simp [T.isRealisation.2.1 (show T.vertex b = T.vertex a by split_ifs at h <;> omega)]
      · split_ifs at h <;> omega
  · refine ⟨S.triangulation.sumRealizationMap T.triangulation (Sum.inl y), ?_, fun i j h => ?_⟩
    · exact (congrArg (ClosedOrientedManifold.sumComm S.surface T.surface)
        (S.triangulation.sum_toHomeomorph_inl T.triangulation y)).trans
          (T.triangulation.sum_toHomeomorph_inr S.triangulation y).symm
    · show Fin.append (0 : Fin T.triangulation.numVertices → ℝ) y.1 j = Fin.append y.1 0 i
      change sumVertex T S j = swapRename (sumVertex S T i) at h
      induction i using Fin.addCases <;> induction j using Fin.addCases <;>
        simp only [sumVertex_castAdd, sumVertex_natAdd, swapRename] at h
      · split_ifs at h <;> omega
      · rename_i a b
        simp [S.isRealisation.2.1 (show S.vertex b = S.vertex a by split_ifs at h <;> omega)]
      · simp
      · split_ifs at h <;> omega

/-- The exchange of the summands of a disjoint union is a cylinder. -/
theorem exists_swap (S T : DefectSurface D) :
    ∃ B : DefectCobordism (sumSurface S T) (sumSurface T S), B.IsRenaming swapRename :=
  (exists_renamingCylinder _ _ _ injective_swapRename.injOn (DefectObj.complex_swap _ _) _
    (ClosedOrientedManifold.preserves_sumComm _ _) (renames_swap S T)).imp fun _ h => h.1

/-- The removal of an empty second summand carries one triangulation onto the other. -/
theorem renames_half (S : DefectSurface D) : Renames (sumSurface S (emptyDefectSurface D)) S
    (fun v => v / 2) (ClosedOrientedManifold.sumEmpty S.surface) := by
  intro y
  refine ⟨S.triangulation.sumRealizationMap (emptyDefectSurface D).triangulation (Sum.inl y), ?_,
    fun i j h => ?_⟩
  · exact congrArg (ClosedOrientedManifold.sumEmpty S.surface)
      (S.triangulation.sum_toHomeomorph_inl (emptyDefectSurface D).triangulation y)
  · show y.1 j = Fin.append y.1 0 i
    change S.vertex j = sumVertex S (emptyDefectSurface D) i / 2 at h
    induction i using Fin.addCases with
    | left a =>
      rw [sumVertex_castAdd] at h
      simp [S.isRealisation.2.1 (show S.vertex j = S.vertex a by omega)]
    | right a => exact a.elim0

/-- An empty second summand is removed by a cylinder. -/
theorem exists_half (S : DefectSurface D) :
    ∃ A : DefectCobordism (sumSurface S (emptyDefectSurface D)) S,
      A.IsRenaming fun v => v / 2 :=
  (exists_renamingCylinder (sumSurface S (emptyDefectSurface D)) S _
    (DefectObj.injOn_half_tensorEmpty S.shape) (DefectObj.complex_half_tensorEmpty S.shape)
    (ClosedOrientedManifold.sumEmpty S.surface) (ClosedOrientedManifold.preserves_sumEmpty _)
    (renames_half S)).imp fun _ h => h.1

/-- The rebracketing of three summands carries one triangulation onto the other. -/
theorem renames_assoc (R S T : DefectSurface D) :
    Renames (sumSurface (sumSurface R S) T) (sumSurface R (sumSurface S T)) assocRename
      (ClosedOrientedManifold.sumAssoc R.surface S.surface T.surface) := fun y' => by
  have e₁ : ∀ a : ℕ, assocRename (2 * (2 * a)) = 2 * a := fun a => by
    unfold assocRename; split_ifs <;> omega
  have e₂ : ∀ a : ℕ, assocRename (2 * (2 * a + 1)) = 2 * (2 * a) + 1 := fun a => by
    unfold assocRename; split_ifs <;> omega
  have e₃ : ∀ a : ℕ, assocRename (2 * a + 1) = 2 * (2 * a + 1) + 1 := fun a => by
    unfold assocRename; split_ifs <;> omega
  have hl : ∀ a, sumVertex R (sumSurface S T)
      (Fin.castAdd (sumTriangulation S T).numVertices a) = 2 * R.vertex a :=
    sumVertex_castAdd R (sumSurface S T)
  have hr : ∀ b, sumVertex R (sumSurface S T)
      (Fin.natAdd R.triangulation.numVertices b) = 2 * sumVertex S T b + 1 :=
    sumVertex_natAdd R (sumSurface S T)
  have key : ∀ (i : Fin (sumSurface (sumSurface R S) T).triangulation.numVertices)
      (j : Fin (sumSurface R (sumSurface S T)).triangulation.numVertices),
      (sumSurface R (sumSurface S T)).vertex j =
        assocRename ((sumSurface (sumSurface R S) T).vertex i) →
      (∃ a, i = Fin.castAdd _ (Fin.castAdd _ a) ∧ j = Fin.castAdd _ a) ∨
        (∃ b, i = Fin.castAdd _ (Fin.natAdd _ b) ∧ j = Fin.natAdd _ (Fin.castAdd _ b)) ∨
          ∃ c, i = Fin.natAdd _ c ∧ j = Fin.natAdd _ (Fin.natAdd _ c) := by
    intro i j h
    change sumVertex R (sumSurface S T) j = assocRename (sumVertex (sumSurface R S) T i) at h
    induction i using Fin.addCases with
    | left i =>
      rw [sumVertex_castAdd] at h
      change _ = assocRename (2 * sumVertex R S i) at h
      induction i using Fin.addCases <;> induction j using Fin.addCases <;>
        simp only [sumVertex_castAdd, sumVertex_natAdd, hl, hr, e₁, e₂] at h
      · rename_i a a'
        exact Or.inl ⟨a, rfl, congrArg _ (R.isRealisation.2.1
          (show R.vertex a' = R.vertex a by omega))⟩
      · omega
      · omega
      · rename_i b x
        induction x using Fin.addCases <;> simp only [sumVertex_castAdd, sumVertex_natAdd] at h
        · rename_i b'
          exact Or.inr (Or.inl ⟨b, rfl, congrArg _ (congrArg _ (S.isRealisation.2.1
            (show S.vertex b' = S.vertex b by omega)))⟩)
        · omega
    | right c =>
      rw [sumVertex_natAdd, e₃] at h
      induction j using Fin.addCases <;> simp only [hl, hr] at h
      · omega
      · rename_i x
        induction x using Fin.addCases <;> simp only [sumVertex_castAdd, sumVertex_natAdd] at h
        · omega
        · rename_i c'
          exact Or.inr (Or.inr ⟨c, rfl, congrArg _ (congrArg _ (T.isRealisation.2.1
            (show T.vertex c' = T.vertex c by omega)))⟩)
  rcases exists_eq_inl_or_inr R (sumSurface S T) y' with ⟨y, rfl⟩ | ⟨w, rfl⟩
  · refine ⟨(sumSurface R S).triangulation.sumRealizationMap T.triangulation
      (Sum.inl (R.triangulation.sumRealizationMap S.triangulation (Sum.inl y))), ?_,
      fun i j h => ?_⟩
    · exact (congrArg (ClosedOrientedManifold.sumAssoc R.surface S.surface T.surface)
        (((sumSurface R S).triangulation.sum_toHomeomorph_inl T.triangulation _).trans
          (congrArg Sum.inl (R.triangulation.sum_toHomeomorph_inl S.triangulation y)))).trans
        (R.triangulation.sum_toHomeomorph_inl (sumSurface S T).triangulation y).symm
    · show Fin.append y.1 0 j = Fin.append (Fin.append y.1 0) 0 i
      rcases key i j h with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
      · refine (Fin.append_left _ _ _).trans
          (Eq.trans ?_ ((Fin.append_left _ _ _).trans (Fin.append_left _ _ _)).symm)
        rfl
      · refine (Fin.append_right _ _ _).trans
          (Eq.trans ?_ ((Fin.append_left _ _ _).trans (Fin.append_right _ _ _)).symm)
        rfl
      · refine (Fin.append_right _ _ _).trans
          (Eq.trans ?_ (Fin.append_right _ _ _).symm)
        rfl
  rcases exists_eq_inl_or_inr S T w with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · refine ⟨(sumSurface R S).triangulation.sumRealizationMap T.triangulation
      (Sum.inl (R.triangulation.sumRealizationMap S.triangulation (Sum.inr y))), ?_,
      fun i j h => ?_⟩
    · exact (congrArg (ClosedOrientedManifold.sumAssoc R.surface S.surface T.surface)
        (((sumSurface R S).triangulation.sum_toHomeomorph_inl T.triangulation _).trans
          (congrArg Sum.inl (R.triangulation.sum_toHomeomorph_inr S.triangulation y)))).trans
        ((R.triangulation.sum_toHomeomorph_inr (sumSurface S T).triangulation _).trans
          (congrArg Sum.inr (S.triangulation.sum_toHomeomorph_inl T.triangulation y))).symm
    · show Fin.append 0 (Fin.append y.1 0) j = Fin.append (Fin.append 0 y.1) 0 i
      rcases key i j h with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
      · refine (Fin.append_left _ _ _).trans
          (Eq.trans ?_ ((Fin.append_left _ _ _).trans (Fin.append_left _ _ _)).symm)
        rfl
      · refine ((Fin.append_right _ _ _).trans (Fin.append_left _ _ _)).trans
          (Eq.trans ?_ ((Fin.append_left _ _ _).trans (Fin.append_right _ _ _)).symm)
        rfl
      · refine ((Fin.append_right _ _ _).trans (Fin.append_right _ _ _)).trans
          (Eq.trans ?_ (Fin.append_right _ _ _).symm)
        rfl
  · refine ⟨(sumSurface R S).triangulation.sumRealizationMap T.triangulation (Sum.inr y), ?_,
      fun i j h => ?_⟩
    · exact (congrArg (ClosedOrientedManifold.sumAssoc R.surface S.surface T.surface)
        ((sumSurface R S).triangulation.sum_toHomeomorph_inr T.triangulation y)).trans
        ((R.triangulation.sum_toHomeomorph_inr (sumSurface S T).triangulation _).trans
          (congrArg Sum.inr (S.triangulation.sum_toHomeomorph_inr T.triangulation y))).symm
    · show Fin.append 0 (Fin.append 0 y.1) j = Fin.append 0 y.1 i
      rcases key i j h with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
      · refine (Fin.append_left _ _ _).trans
          (Eq.trans ?_ (Fin.append_left _ _ _).symm)
        rfl
      · refine ((Fin.append_right _ _ _).trans (Fin.append_left _ _ _)).trans
          (Eq.trans ?_ (Fin.append_left _ _ _).symm)
        rfl
      · refine ((Fin.append_right _ _ _).trans (Fin.append_right _ _ _)).trans
          (Eq.trans ?_ (Fin.append_right _ _ _).symm)
        rfl

/-- The rebracketing of three summands is a cylinder. -/
theorem exists_assoc (R S T : DefectSurface D) :
    ∃ A : DefectCobordism (sumSurface (sumSurface R S) T) (sumSurface R (sumSurface S T)),
      A.IsRenaming assocRename :=
  (exists_renamingCylinder _ _ _ injective_assocRename.injOn (DefectObj.complex_assoc _ _ _) _
    (ClosedOrientedManifold.preserves_sumAssoc _ _ _) (renames_assoc R S T)).imp fun _ h => h.1

/-- Cylinders over two surfaces, of any weights, and the cylinder of the sum of the weights over
their disjoint union form a disjoint union. -/
theorem isUnion_of_toHom_eq_id {S T U : DefectSurface D} (hU : DefectSurface.IsSum S T U)
    (I : DefectCobordism S S) (J : DefectCobordism T T) (K : DefectCobordism U U)
    (hI : I.shape.toHom = 𝟙 S.shape) (hJ : J.shape.toHom = 𝟙 T.shape)
    (hK : K.shape.toHom = 𝟙 U.shape) (hw : K.weight = I.weight + J.weight) :
    DefectCobordism.IsUnion I J K := by
  obtain ⟨_, _, _, rfl, -⟩ := hU
  refine ⟨hw, ?_⟩
  have h : K.shape.toHom = I.shape.toHom ⊗ₘ J.shape.toHom := by
    rw [hI, hJ]
    exact hK.trans (id_tensorHom_id S.shape T.shape).symm
  exact Quotient.exact h

end FurtherTheory.RTDefect

end
