/-
Rings in place of disks inside embedded cubes.
-/
import Canon.Lemmas.Kirby.DiskValue.Parts
import Canon.Lemmas.Kirby.DiskValue.RingedMotion

/-!
# Rings in embedded cubes

A diagram of strands with disks is seen in disjoint embedded cubes that keep the levels.  Rings in
place of the disks in these cubes are rings in the whole diagram.

## Main results

* `Kirby.DiskValue.isRinged_of_cubes`: rings in the cubes.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff

universe w v u

noncomputable section

namespace Kirby.DiskValue

section Figures

variable {C : Type u} [Category.{v} C] {ι : Type*} {T T' : Figure C} {U U' : ι → Figure C}
  {φ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K : ι → Set (ℝ × ℝ × ℝ)}

/-- Two figures that agree outside some cubes, and in each cube outside a smaller set, agree outside
all these sets. -/
theorem outside_eq_of_meetsIn (h : ∀ i, MeetsIn T (φ i) (U i)) (h' : ∀ i, MeetsIn T' (φ i) (U' i))
    (hK : ∀ i, outside (K i) (U i) = outside (K i) (U' i))
    (hT : outside (⋃ i, φ i '' Icc 0 1) T = outside (⋃ i, φ i '' Icc 0 1) T') :
    outside (⋃ i, φ i '' K i) T = outside (⋃ i, φ i '' K i) T' := by
  have key : ∀ {T T' : Figure C} {U U' : ι → Figure C}, (∀ i, MeetsIn T (φ i) (U i)) →
      (∀ i, MeetsIn T' (φ i) (U' i)) → (∀ i, outside (K i) (U i) = outside (K i) (U' i)) →
      outside (⋃ i, φ i '' Icc 0 1) T = outside (⋃ i, φ i '' Icc 0 1) T' →
        outside (⋃ i, φ i '' K i) T ≤ outside (⋃ i, φ i '' K i) T' := by
    intro T T' U U' h h' hK hT
    constructor
    · rintro z ⟨hz, hz'⟩
      refine ⟨?_, hz'⟩
      by_cases h1 : z.1 ∈ ⋃ i, φ i '' Icc 0 1
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
        obtain ⟨v, hv, rfl⟩ := (h i).1.le ⟨hz, hi⟩
        have h2 : v ∈ (outside (K i) (U i)).1 := ⟨hv, fun h2 => hz' (mem_iUnion.2 ⟨i, _, h2, rfl⟩)⟩
        rw [hK] at h2
        exact ((h' i).1.ge ⟨v, h2.1, rfl⟩).1
      · have h2 : z ∈ (outside (⋃ i, φ i '' Icc 0 1) T).1 := ⟨hz, h1⟩
        rw [hT] at h2
        exact h2.1
    · rintro w ⟨hw, hw'⟩
      refine ⟨?_, hw'⟩
      by_cases h1 : Disjoint (range w.1) (⋃ i, φ i '' Icc 0 1)
      · have h2 : w ∈ (outside (⋃ i, φ i '' Icc 0 1) T).2 := ⟨hw, h1⟩
        rw [hT] at h2
        exact h2.1
      · obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.1 h1
        obtain ⟨i, hi⟩ := mem_iUnion.1 hp'
        obtain ⟨v, hv, rfl⟩ := (h i).2.le ⟨hw, p, hp, hi⟩
        have h2 : v ∈ (outside (K i) (U i)).2 := by
          refine ⟨hv, disjoint_left.2 ?_⟩
          rintro _ ⟨q, rfl⟩ h2
          exact disjoint_left.1 hw' ⟨q, rfl⟩ (mem_iUnion.2 ⟨i, _, h2, rfl⟩)
        rw [hK] at h2
        exact ((h' i).2.ge ⟨v, h2.1, rfl⟩).1
  exact le_antisymm (key h h' hK hT) (key h' h (fun i => (hK i).symm) hT.symm)

end Figures

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {A B : Boundary E.Obj} {D R : Diagram A B}

/-- A window in an embedded cube is a window. -/
theorem IsWindow.comp {S : Diagram A B} {T : Figure E.Obj} {Δ : Set (ℝ × ℝ × ℝ)}
    {Ω φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : Boundary E.Obj} (h : IsWindow S.figure Δ Ω X)
    (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ (Icc 0 1))
    (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, φ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ φ x (1, 0, 0)) (fderiv ℝ φ x (0, 1, 0)) (fderiv ℝ φ x (0, 0, 1)))
    (hlev : ∃ h r : ℝ, 0 < r ∧ ∀ x, (φ x).2.2 = h + r * x.2.2) (hT : MeetsIn T φ S.figure) :
    IsWindow T (φ '' Δ) (φ ∘ Ω) X where
  contDiff := hφ.comp h.contDiff
  injOn := hinj.comp h.injOn fun x hx => openCube_subset_Icc (h.mem_openCube x hx)
  mem_openCube x hx := hmem _ (openCube_subset_Icc (h.mem_openCube x hx))
  det_pos x hx := det3_comp_pos (h.contDiff.differentiable (by simp) _)
    (hφ.differentiable (by simp) _) (h.det_pos x hx)
    (hdet _ (openCube_subset_Icc (h.mem_openCube x hx)))
  level := by
    obtain ⟨a, r, hr, h1⟩ := h.level
    obtain ⟨b, s, hs, h2⟩ := hlev
    exact ⟨b + s * a, s * r, mul_pos hs hr, fun x => by rw [Function.comp_apply, h2, h1]; ring⟩
  isCentred := h.isCentred
  meetsIn := hT.comp h.meetsIn (hφ.differentiable (by simp)) (h.contDiff.differentiable (by simp))
    hinj (image_subset_iff.2 fun x hx => openCube_subset_Icc (h.mem_openCube x hx))
    S.mem_Icc_of_mem_figure
  disk := by
    obtain ⟨r, hr, hΔ, hX⟩ := h.disk
    exact ⟨r, hr, by rw [image_comp, ← hΔ], hX⟩

/-- **Rings in embedded cubes.**  In disjoint embedded cubes the diagram `R` has rings in place of
disks, and outside the cubes it agrees with the diagram `D` of strands. -/
theorem isRinged_of_cubes {ι : Type} [Finite ι] {P Q : ι → Boundary E.Obj}
    {S L : ∀ i, Diagram (P i) (Q i)} {𝒟 : ι → Set (Set (ℝ × ℝ × ℝ))}
    {φ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : ∀ i, IsRinged (S i) (L i) (𝒟 i))
    (hD : D.graph.coupons = 0) (hc : IsColoured ⟨strand⟩ D) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hinj : ∀ i, InjOn (φ i) (Icc 0 1))
    (hmem : ∀ i, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, φ i x ∈ openCube)
    (hdet : ∀ i, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < det3 (fderiv ℝ (φ i) x (1, 0, 0))
      (fderiv ℝ (φ i) x (0, 1, 0)) (fderiv ℝ (φ i) x (0, 0, 1)))
    (hlev : ∀ i, ∃ h r : ℝ, 0 < r ∧ ∀ x, (φ i x).2.2 = h + r * x.2.2)
    (hdisj : Pairwise fun i j => Disjoint (φ i '' Icc 0 1) (φ j '' Icc 0 1))
    (hDφ : ∀ i, MeetsIn D.figure (φ i) (S i).figure)
    (hRφ : ∀ i, MeetsIn R.figure (φ i) (L i).figure)
    (hout : outside (⋃ i, φ i '' Icc 0 1) R.figure = outside (⋃ i, φ i '' Icc 0 1) D.figure) :
    IsRinged D R (⋃ i, (φ i '' ·) '' 𝒟 i) := by
  choose _ _ n Δ Ω X F hΔ hd ho h using h
  have hΩ := fun i k => (h i k).2.choose
  have hsub : ∀ i k, Ω i k '' Icc 0 1 ⊆ Icc 0 1 := fun i k =>
    image_subset_iff.2 fun x hx => openCube_subset_Icc ((hΩ i k).mem_openCube x hx)
  refine isRinged_of_finite (ι := Σ i, Fin (n i)) hD hc (fun k => φ k.1 '' Δ k.1 k.2)
    (fun k => φ k.1 ∘ Ω k.1 k.2) (fun k => X k.1 k.2) (fun k => F k.1 k.2) ?_ ?_ ?_ fun k =>
      ⟨(hRφ k.1).comp (h k.1 k.2).1 ((hφ k.1).differentiable (by simp))
        ((hΩ k.1 k.2).contDiff.differentiable (by simp)) (hinj k.1) (hsub k.1 k.2)
          (L k.1).mem_Icc_of_mem_figure,
        (hΩ k.1 k.2).comp (hφ k.1) (hinj k.1) (hmem k.1) (hdet k.1) (hlev k.1) (hDφ k.1),
        (h k.1 k.2).2.choose_spec⟩
  · ext Δ
    simp only [hΔ, mem_iUnion, mem_image, mem_range, exists_exists_eq_and, Sigma.exists]
  · rintro ⟨i, k⟩ ⟨j, l⟩ hne
    simp only [image_comp]
    obtain rfl | hij := eq_or_ne i j
    · exact (hd i fun e => hne (congrArg (Sigma.mk i) e)).image (hinj i) (hsub i k) (hsub i l)
    · exact (hdisj hij).mono (image_mono (hsub i k)) (image_mono (hsub j l))
  · have hK : (⋃ k : Σ i, Fin (n i), (φ k.1 ∘ Ω k.1 k.2) '' Icc 0 1) =
        ⋃ i, φ i '' ⋃ k, Ω i k '' Icc 0 1 := by
      simp only [iUnion_sigma, image_comp, image_iUnion]
    rw [hK]
    exact outside_eq_of_meetsIn hRφ hDφ ho hout

end Kirby.DiskValue

end
