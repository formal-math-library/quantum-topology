/-
Lemmas only: the polygons of lattice knots and their homothetic images.
-/
import Canon.Lemmas.FloerLinks.Detection.NearClass.Polygon
import Canon.Lemmas.Grid.CubicalKnot.Presents
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Knot.AffineFamily

/-!
# Polygons of lattice knots

The successive vertices of a lattice knot, scaled and translated, form a closed polygon.  Its two
descriptions agree, a positive homothety keeps the classes of links near it, and the recorded
knot has twice as many vertices as its diagram has columns.

## Main results

* `Knot.polygonLoop_eq_polyPath`: the two descriptions of a closed polygon agree.
* `Knot.NearIso.of_homothety`: a positive homothety keeps classes.
* `Grid.Cubical.Records.card_eq`: the number of vertices.
-/

open Set

open scoped Manifold ContDiff InnerProductSpace

namespace Knot

/-- The path of a closed polygon is the polygon through the periodic sequence of its vertices. -/
theorem polygonLoop_eq_polyPath {m : ℕ} (w : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) :
    Diagram.polygonLoop w = polyPath (m + 1) fun k : ℤ => w (Diagram.polygonEdgeAt m (k : ℝ)) := by
  funext θ
  have e : ((m + 1 : ℕ) : ℝ) * θ / (2 * Real.pi) = θ * ((m : ℝ) + 1) / (2 * Real.pi) := by
    push_cast
    ring
  rw [Diagram.polygonLoop, Diagram.polygonRun_eq, polyPath, e]
  set x := θ * ((m : ℝ) + 1) / (2 * Real.pi)
  have h0 : Diagram.polygonEdgeAt m (⌊x⌋ : ℝ) = Diagram.polygonEdgeAt m x :=
    Diagram.polygonEdgeAt_of_floor_eq (Int.floor_intCast _)
  have h1 : Diagram.polygonEdgeAt m (((⌊x⌋ + 1 : ℤ) : ℝ)) = Diagram.polygonEdgeAt m x + 1 := by
    push_cast
    rw [Diagram.polygonEdgeAt_add_one, h0]
  show _ = w (Diagram.polygonEdgeAt m (⌊x⌋ : ℝ)) + Int.fract x •
    (w (Diagram.polygonEdgeAt m (((⌊x⌋ + 1 : ℤ) : ℝ))) - w (Diagram.polygonEdgeAt m (⌊x⌋ : ℝ)))
  rw [h0, h1, AffineMap.lineMap_apply_module]
  module

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- A positive homothety keeps the class of a base path. -/
theorem NearIso.of_homothety {p : Fin n → ℝ → F} {h : ℝ} (hh : 0 < h) (b : F)
    {L : Link 𝓘(ℝ, F) F n} (hn : NearIso (fun i t => b + h • p i t) L) : NearIso p L := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ := hn
  refine ⟨ρ, hρ, ε / h, div_pos hε hh, fun L' hL' => ?_⟩
  have hinj : Function.Injective (h • ContinuousLinearMap.id ℝ F : F →L[ℝ] F) :=
    fun x y e => smul_right_injective F hh.ne' (by simpa using e)
  let M := L'.mapAffine (h • ContinuousLinearMap.id ℝ F) hinj b
  have hM : ∀ i t, M i t = h • L' i t + b := fun i t => by simp [M]
  have hiso : L'.IsotopicB M := by
    refine Link.isotopic_of_linearFamily L' L' M
      (fun u => (1 - u + u * h) • ContinuousLinearMap.id ℝ F) (fun u => u • b)
      (by simp only [smul_apply, ContinuousLinearMap.id_apply]; fun_prop)
      (contDiff_id.smul contDiff_const) (fun u hu x y e => ?_) (fun i t => by simp)
      (fun i t => by simp [hM])
    have hpos : 0 < 1 - u + u * h := by
      rcases hu.2.lt_or_eq with h' | rfl
      · nlinarith [mul_nonneg hu.1 hh.le]
      · linarith
    exact smul_right_injective F hpos.ne' (by simpa using e)
  refine hiso.trans (H M ⟨fun i t => ?_, fun i x w m hm hmono => ?_⟩)
  · rw [hM, show h • L' i t + b - (b + h • p i t) = h • (L' i t - p i t) by module, norm_smul,
      Real.norm_of_nonneg hh.le]
    exact (le_div_iff₀' hh).1 (hL'.1 i t)
  · have h1 := hL'.2 i x w (m / h) (div_pos hm hh) fun a a' ha haa' ha' => by
      have h2 := hmono a a' ha haa' ha'
      rw [show b + h • p i a' - (b + h • p i a) = h • (p i a' - p i a) by module,
        real_inner_smul_left] at h2
      rw [div_mul_eq_mul_div, div_le_iff₀' hh]
      exact h2
    have hd : HasDerivAt (fun t => h • L' i t + b) (h • deriv (L' i) x) x :=
      ((((L'.contDiff i).differentiable (by simp)) x).hasDerivAt.const_smul h).add_const b
    have e : (M i : ℝ → F) = fun t => h • L' i t + b := funext (hM i)
    rw [e, hd.deriv, real_inner_smul_left]
    exact mul_pos hh h1

end Knot

namespace Grid.Cubical

/-- The polygon of a homothetic copy is the copy of the polygon. -/
theorem polyPath_homothety (N : ℕ) (h : ℝ) (b : EuclideanSpace ℝ (Fin 3))
    (u : ℤ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Knot.polyPath N (fun k => b + h • u k) t = b + h • Knot.polyPath N u t := by
  unfold Knot.polyPath
  module

variable {n : ℕ} {G : Diagram n} {cols rows : Fin n → Vertex} {S : Finset Vertex}
  {next : Equiv.Perm Vertex}

/-- A recorded curve has two vertices for each column. -/
theorem Records.card_eq (h : Records G cols rows S next) : S.card = 2 * n := by
  classical
  have hd : Disjoint (Finset.univ.image cols) (Finset.univ.image rows) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro v ⟨i, rfl⟩ ⟨j, e⟩
    have h1 := h.bipartite.cols_level i
    have h2 := h.bipartite.rows_level j
    rw [e] at h2
    omega
  have hS : S = Finset.univ.image cols ∪ Finset.univ.image rows := by
    ext v
    simp [h.mem_iff]
  rw [hS, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (injective_of_precedes h.straightened.cols_precedes),
    Finset.card_image_of_injective _ (injective_of_precedes h.straightened.rows_precedes),
    Finset.card_univ, Fintype.card_fin]
  omega

end Grid.Cubical
