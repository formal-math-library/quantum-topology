/-
Cylinders over a surface with one marked point.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Cobordism
import Canon.Lemmas.FurtherTheory.GraphHQFT.PinnedSurface

/-!
# Cylinders over a surface with one marked point

The cylinder over a surface with one marked point, with a vertical arc or with two vertical arcs and
a coupon between them, is a coloured `G`-cobordism.  The map of the surface extends over the marked
point, and the colours are lines.

## Main definitions

* `FurtherTheory.GraphHQFT.strand`: the cylinder with one arc.
* `FurtherTheory.GraphHQFT.beaded`: the cylinder with two arcs and a coupon between them.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {M : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2} {i : ℝ × ℝ → M.M}
  (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i))
  (h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism)
  {X : Type*} [TopologicalSpace X] {x : X} {G A : Type} [CommGroup G] [CommGroup A]
  (φ : FundamentalGroup.Concat X x ≃* G) (a : A) (f : C(M.M, X)) (hf : ∀ m ∈ M.basepoints, f m = x)

/-- The cylinder with one arc.  The surface below is identified with its colours by the scalar
`u`. -/
def strand (u : ℚˣ) : ColouredCobordism (pin hi h φ a f hf) (pin hi h φ a f hf) where
  toColouredXGraph := strandLine φ a hi h f hf
  source :=
    { toDiffeomorph := .refl (𝓡 2) M.M ∞
      isPreserving := M.orientation.isPreserving_id
      image_basepoints := image_id _
      mem_marks := fun _ => slice_mem_column hi h
      tip := fun _ => ((0 : Fin 1), false)
      apply_mark := by
        rintro ⟨_, rfl⟩
        exact congrArg₂ M.slice (projIcc_left _).symm (third_half 0).symm
      direction_eq := by
        rintro ⟨_, rfl⟩
        exact sameRay_framing hi ⊥ fun z => congrArg₂ M.slice (projIcc_left _) (third_half z)
      sign_eq := fun _ => rfl
      mapClass_eq := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ _ hw =>
        congrArg (fun w => f (pair (M := M) w).2) hw.symm⟩
      colourIso := fun _ _ _ => PointedSkel.scalarIso rfl u
      colourIso_comp := by
        intros
        ext
        exact PointedSkel.hom_ext (mul_comm _ _) }
  target :=
    { toDiffeomorph := .refl (𝓡 2) M.M ∞
      isPreserving := M.orientation.isPreserving_id
      image_basepoints := image_id _
      mem_marks := fun _ => slice_mem_column hi h
      tip := fun _ => ((0 : Fin 1), true)
      apply_mark := by
        rintro ⟨_, rfl⟩
        exact congrArg₂ M.slice (projIcc_right _).symm (third_half 0).symm
      direction_eq := by
        rintro ⟨_, rfl⟩
        exact sameRay_framing hi ⊤ fun z => congrArg₂ M.slice (projIcc_right _) (third_half z)
      sign_eq := fun _ => rfl
      mapClass_eq := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ _ hw =>
        congrArg (fun w => f (pair (M := M) w).2) hw.symm⟩
      colourIso := fun _ _ _ => PointedSkel.scalarIso rfl 1
      colourIso_comp := by
        intros
        ext
        exact PointedSkel.hom_ext (mul_comm _ _) }

/-- The arcs of the cylinder with a coupon at the boundary. -/
theorem seam_arc_level {t : Icc (0 : ℝ) 1} {o : Bool} (ht : (t : ℝ) = level o) (z : ℝ) :
    (seam hi h).arc (if o then (1 : Fin 2) else (0 : Fin 2)) (1 / 2, level o, z) =
      M.slice t (i (1 / 2, z)) := by
  have h₀ : seamHeight ((if o then (1 : Fin 2) else (0 : Fin 2)) = 1) (level o) = level o := by
    cases o <;> simp [seamHeight, level, shorten_zero]
  exact congrArg₂ M.slice ((congrArg (projIcc 0 1 zero_le_one) (h₀.trans ht.symm)).trans
    (projIcc_val _ t)) (third_half z)

/-- The cylinder with two arcs and a coupon between them, coloured by the scalar `c`. -/
def beaded (c : ℚ) : ColouredCobordism (pin hi h φ a f hf) (pin hi h φ a f hf) where
  toColouredXGraph := seamLine φ a hi h f hf c
  source :=
    { toDiffeomorph := .refl (𝓡 2) M.M ∞
      isPreserving := M.orientation.isPreserving_id
      image_basepoints := image_id _
      mem_marks := fun _ => slice_mem_seam hi h (.inl rfl)
      tip := fun _ => ((0 : Fin 2), false)
      apply_mark := by
        rintro ⟨_, rfl⟩
        exact (seam_arc_level hi h (t := ⊥) (o := false) rfl 0).symm
      direction_eq := by
        rintro ⟨_, rfl⟩
        exact sameRay_framing hi ⊥ (seam_arc_level hi h (t := ⊥) (o := false) rfl)
      sign_eq := fun _ => rfl
      mapClass_eq := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ _ hw =>
        congrArg (fun w => f (pair (M := M) w).2) hw.symm⟩
      colourIso := fun _ _ _ => PointedSkel.scalarIso rfl 1
      colourIso_comp := by
        intros
        ext
        exact PointedSkel.hom_ext (mul_comm _ _) }
  target :=
    { toDiffeomorph := .refl (𝓡 2) M.M ∞
      isPreserving := M.orientation.isPreserving_id
      image_basepoints := image_id _
      mem_marks := fun _ => slice_mem_seam hi h (.inr rfl)
      tip := fun _ => ((1 : Fin 2), true)
      apply_mark := by
        rintro ⟨_, rfl⟩
        exact (seam_arc_level hi h (t := ⊤) (o := true) rfl 0).symm
      direction_eq := by
        rintro ⟨_, rfl⟩
        exact sameRay_framing hi ⊤ (seam_arc_level hi h (t := ⊤) (o := true) rfl)
      sign_eq := fun _ => rfl
      mapClass_eq := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ _ hw =>
        congrArg (fun w => f (pair (M := M) w).2) hw.symm⟩
      colourIso := fun _ _ _ => PointedSkel.scalarIso rfl 1
      colourIso_comp := by
        intros
        ext
        exact PointedSkel.hom_ext (mul_comm _ _) }

end FurtherTheory.GraphHQFT
