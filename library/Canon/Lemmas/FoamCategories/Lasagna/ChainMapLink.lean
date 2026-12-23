/-
Chain maps of foam complexes as morphisms of the complexes of Mathlib.
-/
import Canon.FoamCategories.Lasagna.LinkHomology

/-!
# Chain maps of foam complexes and the complexes of Mathlib

The complex of a drawn diagram is also a `CochainComplex` of Mathlib, `GlFoam.DrawnDiagram.complex`.
Its morphisms that move the quantum degree by `d` are the chain maps `FoamCat.GradedChainMap`, and
inverses up to homotopy in the one sense are inverses up to homotopy in the other.
-/

open CategoryTheory GlFoam

namespace FoamCat.GradedChainMap

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ}

/-- The differential of the complex is that of the diagram. -/
theorem complex_d_hom (D : DrawnDiagram) (i i' : ℤ) :
    ((D.complex N ℤ).1.d i i').hom = D.differential N ℤ i i' := by
  by_cases h : i' = i + 1
  · subst h
    simp [DrawnDiagram.complex]
    rfl
  · rw [D.differential_eq_zero N ℤ h, (D.complex N ℤ).1.shape i i' (fun e => h e.symm)]
    rfl

/-- The morphism of complexes given by a graded chain map. -/
noncomputable def toHom (f : GradedChainMap N D D' d) :
    (D.complex N ℤ).1 ⟶ (D'.complex N ℤ).1 where
  f i := ModuleCat.ofHom (f.toFun i)
  comm' i i' _ := ModuleCat.hom_ext <|
    (congrArg (LinearMap.comp · (f.toFun i)) (complex_d_hom D' i i')).trans <|
      (f.comm i i').trans (congrArg ((f.toFun i').comp ·) (complex_d_hom D i i')).symm

/-- Maps of chains are a graded chain map of degree `d` exactly when they are a morphism of the
complexes of Mathlib that moves the quantum degree by `d`. -/
theorem exists_toFun_eq_iff (F : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i) :
    (∃ f : GradedChainMap N D D' d, f.toFun = F) ↔
      (∃ φ : (D.complex N ℤ).1 ⟶ (D'.complex N ℤ).1, ∀ i, (φ.f i).hom = F i) ∧
        ∀ i j, ∀ x ∈ D.chainPart N ℤ i j, F i x ∈ D'.chainPart N ℤ i (j + d) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨⟨f.toHom, fun _ => rfl⟩, f.shifts⟩
  · rintro ⟨⟨φ, hφ⟩, hF⟩
    refine ⟨⟨F, fun i i' => ?_, hF⟩, rfl⟩
    have h := congrArg ModuleCat.Hom.hom (φ.comm i i')
    rw [← hφ, ← hφ, ← complex_d_hom, ← complex_d_hom]
    exact h

/-- A chain map of the complex of a diagram is homotopic to the identity by maps that keep the
quantum degree exactly when it is so in the sense of Mathlib. -/
theorem exists_homotopy_iff (φ : (D.complex N ℤ).1 ⟶ (D.complex N ℤ).1)
    (F : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ i) (hF : ∀ i, (φ.f i).hom = F i) :
    (∃ h : ∀ i i', D.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ i',
      (∀ i i', i' + 1 ≠ i → h i i' = 0) ∧
      (∀ i i' j, ∀ x ∈ D.chainPart N ℤ i j, h i i' x ∈ D.chainPart N ℤ i' j) ∧
      ∀ i, F i - LinearMap.id =
        (D.differential N ℤ (i - 1) i).comp (h i (i - 1)) +
          (h (i + 1) i).comp (D.differential N ℤ i (i + 1))) ↔
    ∃ H : Homotopy φ (𝟙 (D.complex N ℤ).1), ∀ i,
      let u : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ (i - 1) := (H.hom i (i - 1)).hom
      KeepsDegree (u.restrictScalars ℤ) (D.chainPart N ℤ i) (D.chainPart N ℤ (i - 1)) := by
  have hcomm : ∀ (H : ∀ i i', (D.complex N ℤ).1.X i ⟶ (D.complex N ℤ).1.X i')
      (h : ∀ i i', D.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ i') (_ : ∀ i i', (H i i').hom = h i i')
      (i : ℤ), φ.f i = dNext i H + prevD i H + (𝟙 (D.complex N ℤ).1 : _ ⟶ _).f i ↔
        F i - LinearMap.id = (D.differential N ℤ (i - 1) i).comp (h i (i - 1)) +
          (h (i + 1) i).comp (D.differential N ℤ i (i + 1)) := by
    intro H h hH i
    rw [dNext_eq H (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq H (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1),
      ← hF, ← complex_d_hom, ← complex_d_hom, ← hH, ← hH]
    constructor
    · intro e
      refine sub_eq_iff_eq_add.2 ((congrArg ModuleCat.Hom.hom e).trans ?_)
      exact congrArg (· + LinearMap.id) (add_comm _ _)
    · intro e
      refine ModuleCat.hom_ext ((sub_eq_iff_eq_add.1 e).trans ?_)
      exact congrArg (· + LinearMap.id) (add_comm _ _)
  constructor
  · rintro ⟨h, h0, hdeg, hh⟩
    refine ⟨⟨fun i i' => ModuleCat.ofHom (h i i'), fun i i' hi => ?_, fun i =>
      (hcomm _ h (fun _ _ => rfl) i).2 (hh i)⟩, fun i j => ?_⟩
    · exact ModuleCat.hom_ext (h0 i i' hi)
    · rintro _ ⟨x, hx, rfl⟩
      exact hdeg i (i - 1) j x hx
  · rintro ⟨H, hH⟩
    refine ⟨fun i i' => (H.hom i i').hom, fun i i' hi => ?_, fun i i' j x hx => ?_, fun i =>
      (hcomm H.hom _ (fun _ _ => rfl) i).1 (H.comm i)⟩
    · exact congrArg ModuleCat.Hom.hom (H.zero i i' hi)
    · by_cases hi : i' + 1 = i
      · obtain rfl : i' = i - 1 := by omega
        exact hH i j ⟨x, hx, rfl⟩
      · have h0 : (show D.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ i' from (H.hom i i').hom) = 0 :=
          congrArg ModuleCat.Hom.hom (H.zero i i' hi)
        exact (congrArg (· ∈ D.chainPart N ℤ i' j) (LinearMap.congr_fun h0 x)).mpr
          (Submodule.zero_mem _)

/-- Two diagrams have chain maps that are inverse to each other up to homotopies keeping the degree
exactly when their complexes are homotopy equivalent in the sense of `GradedHomotopyEquivalent`. -/
theorem exists_isHomotopyInverse_iff :
    (∃ (f : GradedChainMap N D D' 0) (g : GradedChainMap N D' D 0), f.IsHomotopyInverse g) ↔
      DrawnDiagram.GradedHomotopyEquivalent N ℤ D D' := by
  constructor
  · rintro ⟨f, g, h, h'⟩
    obtain ⟨H, hH⟩ := (exists_homotopy_iff (f.toHom ≫ g.toHom) _ fun _ => rfl).1 h
    obtain ⟨H', hH'⟩ := (exists_homotopy_iff (g.toHom ≫ f.toHom) _ fun _ => rfl).1 h'
    have key : ∀ {E E' : DrawnDiagram} (f : GradedChainMap N E E' 0) (i : ℤ),
        KeepsDegree ((f.toFun i).restrictScalars ℤ) (E.chainPart N ℤ i) (E'.chainPart N ℤ i) := by
      rintro E E' f i j _ ⟨x, hx, rfl⟩
      exact add_zero j ▸ f.shifts i j x hx
    exact ⟨⟨f.toHom, g.toHom, H, H'⟩, fun i => ⟨key f i, key g i, hH i, hH' i⟩⟩
  · rintro ⟨e, he⟩
    obtain ⟨f, hf⟩ := (exists_toFun_eq_iff (d := 0) fun i => (e.hom.f i).hom).2
      ⟨⟨e.hom, fun _ => rfl⟩, fun i j x hx => (add_zero j).symm ▸ (he i).1 j ⟨x, hx, rfl⟩⟩
    obtain ⟨g, hg⟩ := (exists_toFun_eq_iff (d := 0) fun i => (e.inv.f i).hom).2
      ⟨⟨e.inv, fun _ => rfl⟩, fun i j x hx => (add_zero j).symm ▸ (he i).2.1 j ⟨x, hx, rfl⟩⟩
    refine ⟨f, g, ?_, ?_⟩
    · exact (exists_homotopy_iff (e.hom ≫ e.inv) _ fun i => by rw [hf, hg]; rfl).2
        ⟨e.homotopyHomInvId, fun i => (he i).2.2.1⟩
    · exact (exists_homotopy_iff (e.inv ≫ e.hom) _ fun i => by rw [hf, hg]; rfl).2
        ⟨e.homotopyInvHomId, fun i => (he i).2.2.2⟩

end FoamCat.GradedChainMap
