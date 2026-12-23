/-
Defect surfaces and cobordisms under a change of Lagrangian subspaces.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.DefectTQFT.RTDefect.Theory
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.DefectTQFT.RTDefect.SurfaceCylinder
import Canon.Lemmas.LinearAlgebra.MaslovVanishing

/-!
# Change of Lagrangian subspaces

The weightless cylinders between two Lagrangian subspaces of one defect surface, there and back,
compose to the identity, so their maps in a theory are inverse isomorphisms.  In a theory that
takes no notice of weights they intertwine the maps of a cobordism read between any subspaces.

## Main results

* `FurtherTheory.exists_iso_withLagrangian`: the isomorphism of state spaces.
* `FurtherTheory.map_withEnds`: its naturality in a theory blind to weights.
-/

open CategoryTheory BordismB LinearMap.BilinForm QuadraticMap DefectTQFT DefectTQFT.RTDefect
  AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheory

variable {D : DefectData.{u} 3} {S T : DefectSurface D}

/-- The defect surface with another Lagrangian subspace. -/
abbrev withLagrangian (S : DefectSurface D)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L) : DefectSurface D where
  toExtendedSurface := ⟨S.surface, L, hL⟩
  shape := S.shape
  triangulation := S.triangulation
  vertex := S.vertex
  isRealisation := S.isRealisation

/-- The defect cobordism read between other Lagrangian subspaces, with another weight. -/
abbrev withEnds (M : DefectCobordism S T)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L)
    (L' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hL' : T.surface.IsLagrangianB L') (n : ℤ) :
    DefectCobordism (withLagrangian S L hL) (withLagrangian T L' hL') where
  toExtendedBordismB := ⟨M.toBordismB, n⟩
  shape := M.shape
  triangulation := M.triangulation
  vertex := M.vertex
  isRealisation := M.isRealisation
  in_compat := M.in_compat
  out_compat := M.out_compat

/-- There is a cylinder over the decorated surface, of every weight. -/
theorem exists_cylinder (S : DefectSurface D) (n : ℤ) :
    ∃ I : DefectCobordism S S, I.toExtendedBordismB = ⟨BordismB.cylinder S.surface, n⟩ ∧
      I.shape = DefectBordism.cylinder S.shape := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := S.isRealisation
  obtain ⟨T, w, hT, hin, hout⟩ :=
    exists_cylinderTriangulation S.surface S.shape S.triangulation S.vertex h1 h2 h3 h4 h5
  exact ⟨{ toExtendedBordismB := ⟨BordismB.cylinder S.surface, n⟩
           shape := DefectBordism.cylinder S.shape
           triangulation := T
           vertex := w
           isRealisation := hT
           in_compat := hin
           out_compat := hout }, rfl, rfl⟩

/-- A cobordism of weight zero that represents the identity is an identity cylinder. -/
theorem isRenaming_id_of_toHom {I : DefectCobordism S S} (hw : I.weight = 0)
    (h : I.shape.toHom = 𝟙 S.shape) : I.IsRenaming id :=
  ⟨hw, Quotient.exact (h.trans (DefectObj.renameHom_eq_id
    (hf := Set.injOn_id _) (hN := StratifiedComplex.map_id.symm) fun _ _ => rfl).symm)⟩

/-- The Maslov index vanishes when the outer subspaces are one isotropic subspace. -/
theorem maslovIndexB_outer_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) {L₁ L : Submodule ℝ V} (h₁ : ∀ a ∈ L₁, ∀ b ∈ L₁, B a b = 0) :
    B.maslovIndexB L₁ L L₁ = 0 := by
  have h0 : maslovForm B L₁ L L₁ = 0 := by
    ext x
    obtain ⟨⟨x₁, x₂⟩, hx⟩ := x
    have hx' : x₁ ∈ L₁ ∧ x₂ ∈ L ∧ x₁ + x₂ ∈ L₁ := by
      simpa [maslovDomain, Submodule.mem_prod, and_assoc] using hx
    have := h₁ x₂ (by simpa using L₁.sub_mem hx'.2.2 hx'.1) _ hx'.2.2
    simpa [maslovForm] using this
  have hneg : -(0 : QuadraticForm ℝ (maslovDomain L₁ L L₁)) = 0 := by
    ext x
    simp
  have h1 : sigNeg (0 : QuadraticForm ℝ (maslovDomain L₁ L L₁)) =
      sigPos (0 : QuadraticForm ℝ (maslovDomain L₁ L L₁)) := by
    rw [← sigPos_neg, hneg]
  rw [maslovIndexB, h0, h1, sub_self]

/-- Cylinders between three Lagrangian subspaces of one surface compose with the Maslov
correction of the weights. -/
theorem isGluing_cylinders (I : DefectCobordism S S)
    (hIe : I.toExtendedBordismB = ⟨BordismB.cylinder S.surface, 0⟩)
    (hIs : I.shape = DefectBordism.cylinder S.shape)
    {L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (h₁ : S.surface.IsLagrangianB L₁) (h₂ : S.surface.IsLagrangianB L₂)
    (h₃ : S.surface.IsLagrangianB L₃)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hβ : S.surface.IsCupPairing (p := 1) (q := 1) ℝ β) (n₁ n₂ n : ℤ)
    (hn : n = n₁ + n₂ - β.maslovIndexB L₁ L₂ L₃) :
    DefectCobordism.IsGluing (withEnds I L₁ h₁ L₂ h₂ n₁) (withEnds I L₂ h₂ L₃ h₃ n₂)
      (withEnds I L₁ h₁ L₃ h₃ n) := by
  obtain ⟨⟨W, m⟩, P, T, v, hr, hin, hout⟩ := I
  cases hIe
  subst hIs
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_cylinder_self (BordismB.cylinder S.surface)
  refine ⟨⟨j₁, j₂, hj, β, hβ, ?_⟩, ?_⟩
  · show n = n₁ + n₂ - β.maslovIndexB ((BordismB.cylinder S.surface).pushLagrangian L₁) L₂
      ((BordismB.cylinder S.surface).pullLagrangian L₃)
    rw [show (BordismB.cylinder S.surface).pushLagrangian L₁ = L₁ from
        map_comap_map_inEnd_cylinder _ _,
      show (BordismB.cylinder S.surface).pullLagrangian L₃ = L₃ from
        map_comap_map_outEnd_cylinder _ _]
    exact hn
  · exact (DefectBordism.toHom_eq_toHom_iff (W := DefectBordism.cylinder S.shape)
      (V := (DefectBordism.cylinder S.shape).comp (DefectBordism.cylinder S.shape))).1 (by
      rw [← DefectBordism.toHom_comp, DefectBordism.toHom_cylinder, Category.comp_id])

/-- A cylinder from one Lagrangian subspace to a second followed by one back to the first
has the weight of the identity. -/
theorem isGluing_return (I : DefectCobordism S S)
    (hIe : I.toExtendedBordismB = ⟨BordismB.cylinder S.surface, 0⟩)
    (hIs : I.shape = DefectBordism.cylinder S.shape)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L)
    (L' : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL' : S.surface.IsLagrangianB L') :
    DefectCobordism.IsGluing (withEnds I L hL L' hL' 0) (withEnds I L' hL' L hL 0)
      (withEnds I L hL L hL 0) := by
  obtain ⟨β, hβ, hB⟩ := id hL
  exact isGluing_cylinders I hIe hIs hL hL' hL hβ 0 0 0
    (by rw [maslovIndexB_outer_self β hB.1]; rfl)

variable {k : Type v} [Field k] {N : ℕ} (Z : DefectTheory k D N)

/-- In every theory the weightless cylinder between two Lagrangian subspaces of one surface is an
isomorphism. -/
theorem exists_iso_withLagrangian (S : DefectSurface D)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L) :
    ∃ (M : DefectCobordism S (withLagrangian S L hL))
      (e : Z.obj S ≅ Z.obj (withLagrangian S L hL)),
      M.toExtendedBordismB = ⟨BordismB.cylinder S.surface, 0⟩ ∧
        M.shape = DefectBordism.cylinder S.shape ∧ e.hom = Z.map M := by
  obtain ⟨I, hIe, hIs⟩ := exists_cylinder S 0
  have hid : ∀ L₁ h₁, Z.map (withEnds I L₁ h₁ L₁ h₁ 0) = 𝟙 _ := fun L₁ h₁ =>
    Z.map_id _ _ (isRenaming_id_of_toHom rfl
      ((congrArg DefectBordism.toHom hIs).trans (DefectBordism.toHom_cylinder _)))
  refine ⟨withEnds I S.lagrangian S.isLagrangian L hL 0,
    ⟨Z.map (withEnds I S.lagrangian S.isLagrangian L hL 0),
      Z.map (withEnds I L hL S.lagrangian S.isLagrangian 0), ?_, ?_⟩, ?_, hIs, rfl⟩
  · exact (Z.map_comp _ _ _ (isGluing_return I hIe hIs _ _ _ _)).symm.trans (hid _ _)
  · exact (Z.map_comp _ _ _ (isGluing_return I hIe hIs _ _ _ _)).symm.trans (hid _ _)
  · obtain ⟨⟨W, n⟩, P, T, v, hr, hin, hout⟩ := I
    cases hIe
    rfl

/-- A cylinder followed by a cobordism is that cobordism with some weight. -/
theorem exists_isGluing_cylinder_left (M : DefectCobordism S T) (I : DefectCobordism S S)
    (hIe : I.toExtendedBordismB = ⟨BordismB.cylinder S.surface, 0⟩)
    (hIs : I.shape = DefectBordism.cylinder S.shape)
    (L₀ : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL₀ : S.surface.IsLagrangianB L₀)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L)
    (L' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hL' : T.surface.IsLagrangianB L') (n : ℤ) :
    ∃ w, DefectCobordism.IsGluing (withEnds I L₀ hL₀ L hL 0) (withEnds M L hL L' hL' n)
      (withEnds M L₀ hL₀ L' hL' w) := by
  obtain ⟨⟨W, m⟩, P, T₁, v, hr, hin, hout⟩ := I
  cases hIe
  subst hIs
  obtain ⟨i₁, i₂, hi⟩ := exists_isGluing_cylinder_self M.toBordismB
  obtain ⟨β, hβ, -⟩ := id hL
  refine ⟨0 + n - β.maslovIndexB ((BordismB.cylinder S.surface).pushLagrangian L₀) L
    (M.toBordismB.pullLagrangian L'), ⟨i₁, i₂, hi, β, hβ, ?_⟩, ?_⟩
  · rfl
  · exact (DefectBordism.toHom_eq_toHom_iff (W := M.shape)
      (V := (DefectBordism.cylinder S.shape).comp M.shape)).1 (by
      rw [← DefectBordism.toHom_comp, DefectBordism.toHom_cylinder, Category.id_comp])

/-- A cobordism followed by a cylinder is that cobordism with some weight. -/
theorem exists_isGluing_cylinder_right (M : DefectCobordism S T) (J : DefectCobordism T T)
    (hJe : J.toExtendedBordismB = ⟨BordismB.cylinder T.surface, 0⟩)
    (hJs : J.shape = DefectBordism.cylinder T.shape)
    (L₀ : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL₀ : S.surface.IsLagrangianB L₀)
    (L : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hL : T.surface.IsLagrangianB L)
    (L' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hL' : T.surface.IsLagrangianB L') (n : ℤ) :
    ∃ w, DefectCobordism.IsGluing (withEnds M L₀ hL₀ L hL n) (withEnds J L hL L' hL' 0)
      (withEnds M L₀ hL₀ L' hL' w) := by
  obtain ⟨⟨W, m⟩, P, T₁, v, hr, hin, hout⟩ := J
  cases hJe
  subst hJs
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_self_cylinder M.toBordismB
  obtain ⟨γ, hγ, -⟩ := id hL
  refine ⟨n + 0 - γ.maslovIndexB (M.toBordismB.pushLagrangian L₀) L
    ((BordismB.cylinder T.surface).pullLagrangian L'), ⟨j₁, j₂, hj, γ, hγ, ?_⟩, ?_⟩
  · rfl
  · exact (DefectBordism.toHom_eq_toHom_iff (W := M.shape)
      (V := M.shape.comp (DefectBordism.cylinder T.shape))).1 (by
      rw [← DefectBordism.toHom_comp, DefectBordism.toHom_cylinder, Category.comp_id])

/-- In a theory blind to weights the cylinders intertwine the maps of a cobordism read between
any Lagrangian subspaces and with any weight. -/
theorem map_withEnds
    (hZ : ∀ {A B : DefectSurface D} (M M' : DefectCobordism A B),
      M.shape.Equivalent M'.shape → Z.map M = Z.map M')
    (M : DefectCobordism S T)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L)
    (L' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hL' : T.surface.IsLagrangianB L') (n : ℤ)
    (I : DefectCobordism S S) (hIe : I.toExtendedBordismB = ⟨BordismB.cylinder S.surface, 0⟩)
    (hIs : I.shape = DefectBordism.cylinder S.shape)
    (J : DefectCobordism T T) (hJe : J.toExtendedBordismB = ⟨BordismB.cylinder T.surface, 0⟩)
    (hJs : J.shape = DefectBordism.cylinder T.shape) :
    Z.map (withEnds I S.lagrangian S.isLagrangian L hL 0) ≫ Z.map (withEnds M L hL L' hL' n) =
      Z.map M ≫ Z.map (withEnds J T.lagrangian T.isLagrangian L' hL' 0) := by
  obtain ⟨w, hw⟩ := exists_isGluing_cylinder_left M I hIe hIs S.lagrangian S.isLagrangian L hL
    L' hL' n
  obtain ⟨w', hw'⟩ := exists_isGluing_cylinder_right M J hJe hJs S.lagrangian S.isLagrangian
    T.lagrangian T.isLagrangian L' hL' M.weight
  exact (Z.map_comp _ _ _ hw).symm.trans ((hZ (withEnds M S.lagrangian S.isLagrangian L' hL' w)
    (withEnds M S.lagrangian S.isLagrangian L' hL' w')
    (DefectBordism.toHom_eq_toHom_iff.1 rfl)).trans (Z.map_comp _ _ _ hw'))

end FurtherTheory

end
