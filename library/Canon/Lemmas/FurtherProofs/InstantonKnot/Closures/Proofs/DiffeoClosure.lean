/-
Closures of diffeomorphic sutured manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureSides
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SuturedHomeomorph

/-!
# Closures of diffeomorphic sutured manifolds

A closure of a sutured manifold is also one of every diffeomorphic sutured manifold, on the same
closed manifold and with the same surface.

## Main definition

* `InstantonKnot.IsSuturedHomeomorph.closure`: the closure for the first sutured manifold.
-/

open Set Topology Module
open scoped Manifold ContDiff
open Sutured

noncomputable section

namespace FurtherProofs.InstantonKnot.IsSuturedHomeomorph

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M']
  [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {μ : M ≃ₜ M'}
  {e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli} {r : Fin γ.numAnnuli → Circle ≃ₜ Circle} {H : Type*}
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {oY : Manifold.Orientation I Y}

variable (h : IsSuturedHomeomorph γ γ' μ e r)
include h

theorem apply_mem_corners (x : M) : μ x ∈ γ'.corners ↔ x ∈ γ.corners := by
  have key (i) (p : Circle × ℝ) (hp : p.2 = 1 ∨ p.2 = -1) :
      μ (γ.collar i p) = γ'.collar (e i) (r i p.1, p.2) :=
    h.apply_collar i p.1 p.2 (by rcases hp with hp | hp <;> simp [hp])
  constructor
  · intro hx
    obtain ⟨i, ⟨z, t⟩, hp, hpx⟩ := mem_iUnion.1 hx
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨z, rfl⟩ := (r i).surjective z
    exact mem_iUnion.2 ⟨i, (z, t), hp, μ.injective ((key i (z, t) hp).trans hpx)⟩
  · intro hx
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨e i, (r i p.1, p.2), hp, (key i p hp).symm⟩

/-- The annuli in which a point of the second manifold lies. -/
theorem exists_collar_of_apply {C : γ'.Closure oY} {x : M} {t : Icc (-1 : ℝ) 1} {y : C.T}
    (hx : ∃ i z, y = C.edge i z ∧ μ x = γ'.collar i (z, (t : ℝ))) :
    ∃ i z, y = C.edge (e i) (r i z) ∧ x = γ.collar i (z, (t : ℝ)) := by
  obtain ⟨i, z, hy, hz⟩ := hx
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨z, rfl⟩ := (r i).surjective z
  exact ⟨i, z, hy, μ.injective (hz.trans (h.apply_collar i z t t.2).symm)⟩

/-- The differential of the inclusion of the first sutured manifold. -/
theorem mfderiv_inclM_comp (hs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ μ) (C : γ'.Closure oY) {x : M}
    (hx : x ∉ γ.corners) (v : TangentSpace (𝓡∂ 3) x) : mfderiv (𝓡∂ 3) I (C.inclM ∘ μ) x v =
      mfderiv (𝓡∂ 3) I C.inclM (μ x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) μ x v) := by
  have h1 : MDifferentiableAt (𝓡∂ 3) I C.inclM (μ x) :=
    (contMDiffAt_inclM C fun h2 => hx ((h.apply_mem_corners x).1 h2)).mdifferentiableAt (by simp)
  rw [mfderiv_comp x h1 (hs.mdifferentiable (by simp) x)]
  rfl

theorem image_comp_rPlus {A : Type*} (f : M' → A) : (f ∘ μ) '' γ.rPlus = f '' γ'.rPlus := by
  rw [image_comp, h.image_rPlus]

theorem image_comp_rMinus {A : Type*} (f : M' → A) : (f ∘ μ) '' γ.rMinus = f '' γ'.rMinus := by
  rw [image_comp, h.image_rMinus]

/-- **A closure of a sutured manifold** is one of every diffeomorphic sutured manifold. -/
def closure (hs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ μ) (ho : o.Preserves o' μ) (C : γ'.Closure oY) :
    γ.Closure oY where
  T := C.T
  genusT := C.genusT
  isOfType := by
    have h1 : γ.numAnnuli = γ'.numAnnuli := Fin.equiv_iff_eq.1 ⟨e⟩
    exact h1 ▸ C.isOfType
  edge i := (C.edge (e i)).comp (r i)
  edge_isEmbedding i := (C.edge_isEmbedding (e i)).comp (r i).isEmbedding
  edge_disjoint i j hij := (C.edge_disjoint (e.injective.ne hij)).mono
    (range_comp_subset_range (r i) _) (range_comp_subset_range (r j) _)
  boundary_eq := C.boundary_eq.trans <|
    (e.surjective.iUnion_comp fun i => range (C.edge i)).symm.trans
      (iUnion_congr fun i => ((r i).surjective.range_comp (C.edge (e i))).symm)
  inclM := C.inclM.comp ⟨μ, μ.continuous⟩
  inclT := C.inclT
  glue i z t := (C.glue (e i) (r i z) t).trans
    (congrArg C.inclM (h.apply_collar i z t t.2).symm)
  cover := by
    rw [← C.cover]
    exact congrArg (· ∪ range C.inclT) (μ.surjective.range_comp C.inclM)
  injOn_inclM_plus x hx y hy k := μ.injective (C.injOn_inclM_plus
    (fun hx' => hx ((h.apply_mem_rMinus x).1 hx')) (fun hy' => hy ((h.apply_mem_rMinus y).1 hy')) k)
  injOn_inclM_minus x hx y hy k := μ.injective (C.injOn_inclM_minus
    (fun hx' => hx ((h.apply_mem_rPlus x).1 hx')) (fun hy' => hy ((h.apply_mem_rPlus y).1 hy')) k)
  injOn_inclT_plus := C.injOn_inclT_plus
  injOn_inclT_minus := C.injOn_inclT_minus
  meet_plus x hx t ht y k := h.exists_collar_of_apply
    (C.meet_plus (μ x) (fun hx' => hx ((h.apply_mem_rMinus x).1 hx')) t ht y k)
  meet_minus x hx t ht y k := h.exists_collar_of_apply
    (C.meet_minus (μ x) (fun hx' => hx ((h.apply_mem_rPlus x).1 hx')) t ht y k)
  top_eq_bottom := (congrArg (· ∪ _) (h.image_comp_rPlus C.inclM)).trans
    (C.top_eq_bottom.trans (congrArg (· ∪ _) (h.image_comp_rMinus C.inclM).symm))
  contMDiffOn_inclM := C.contMDiffOn_inclM.comp hs.contMDiffOn
    fun x hx hx' => hx ((h.apply_mem_corners x).1 hx')
  positive x hx := by
    obtain ⟨b, b', hb, hb', hbb⟩ := C.positive (μ x) fun h1 => hx ((h.apply_mem_corners x).1 h1)
    obtain ⟨A, hA, hAo⟩ := ho x
    refine ⟨b.map A.symm, b', ?_, hb', fun j => ?_⟩
    · rw [Basis.orientation_map, ← _root_.Orientation.map_symm, Equiv.symm_apply_eq, hb]
      exact hAo.symm.trans (Manifold.Orientation.reindex_finCongr_self _ _)
    · refine (hbb j).trans (Eq.trans ?_ (h.mfderiv_inclM_comp hs C hx _).symm)
      rw [← hA, Basis.map_apply, A.apply_symm_apply]
  dual := C.dual
  contMDiff_dual := C.contMDiff_dual
  norm_dual := C.norm_dual
  dual_eq_one y := (C.dual_eq_one y).trans
    (Set.ext_iff.1 (congrArg (· ∪ _) (h.image_comp_rPlus C.inclM).symm) y)
  dual_regular := C.dual_regular
  dual_outward x hx ν hν := by
    have h1 : x ∉ γ.corners := fun h1 => hx.2 <| by
      obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h1
      refine mem_iUnion.2 ⟨j, p, ?_, rfl⟩
      rcases hp with h | h <;> simp [h]
    have h2 : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) μ x) := by
      obtain ⟨A, hA, -⟩ := ho x
      rw [show ⇑(mfderiv (𝓡∂ 3) (𝓡∂ 3) μ x) = A from funext fun v => (hA v).symm]
      exact A.bijective
    have h3 : μ x ∈ γ'.rPlus \ γ'.annuli := ⟨(h.apply_mem_rPlus x).2 hx.1, fun h3 => hx.2 <|
      μ.injective.mem_set_image.1 (h.image_annuli ▸ h3)⟩
    have h4 := C.dual_outward (μ x) h3 _ (hν.map_mfderiv (hs.mdifferentiable (by simp) x)
      h2 (γ'.boundary_eq.superset (.inl (.inl (.inl h3.1)))))
    rw [← h.mfderiv_inclM_comp hs C h1] at h4
    exact h4

variable (hs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ μ) (ho : o.Preserves o' μ) (C : γ'.Closure oY)

/-- The surface is the same. -/
theorem surface_closure : (h.closure hs ho C).surface = C.surface :=
  congrArg (· ∪ C.inclT '' {p | (p.1 : ℝ) = 1}) (h.image_comp_rPlus C.inclM)

/-- The genus is the same. -/
theorem genus_closure : (h.closure hs ho C).genus = C.genus := by
  rw [SuturedManifold.Closure.genus, SuturedManifold.Closure.genus, h.surface_closure]

/-- The second condition on the auxiliary surface is the same. -/
theorem hasNonseparatingCurve_closure (hC : C.HasNonseparatingCurve) :
    (h.closure hs ho C).HasNonseparatingCurve := by
  rw [SuturedManifold.Closure.HasNonseparatingCurve, h.surface_closure]
  exact hC

end FurtherProofs.InstantonKnot.IsSuturedHomeomorph

end
