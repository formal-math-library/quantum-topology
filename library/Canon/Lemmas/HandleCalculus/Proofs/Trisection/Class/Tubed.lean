/-
The pieces which belong to tubes in a level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.TubeDomain
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldChain
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Built
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Faces.Belt

/-!
# The pieces of tubes in a level

For a flow and tubes in a level which hold the orbits ending at zeros of index two, the pieces of
the tubes are those built over a good side of the closed tubes of radius `3 / 4`, read in some copy
of the level.

## Main definitions and results

* `HandleCalculus.Trisect.IsLevelCopy κ h`: a three-manifold embedded onto the level.
* `HandleCalculus.Trisect.IsTubedTriple X φ h tube T`: pieces of tubes in a level.
* `HandleCalculus.Trisect.twoSet_subset_core`: for a node the orbits start on the cores.
-/

noncomputable section

open Set Filter Metric Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- `κ` is an embedding of the three-manifold onto the zero level of `h`. -/
structure IsLevelCopy {N : ClosedOrientedManifold 3} (κ : N.carrier → M) (h : M → ℝ) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 4) ∞ κ
  /-- It is injective. -/
  injective : Function.Injective κ
  /-- It is immersed. -/
  mfderiv_injective : ∀ q, Function.Injective (mfderiv (𝓡 3) (𝓡 4) κ q)
  /-- It is onto the level. -/
  range_eq : range κ = {x | h x = 0}

/-- `T` are built from the level of `h` and a function which cuts out a good side of the closed
tubes of radius `3 / 4`, and these tubes hold the orbits ending at zeros of index two. -/
def IsTubedTriple (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (h : M → ℝ) {m : ℕ}
    (tube : Fin m → ℝ × ℂ → M) (T : Fin 3 → Set M) : Prop :=
  twoSet X φ h ⊆ (⋃ i, tube i '' (univ ×ˢ ball (0 : ℂ) (3 / 4))) ∧
  ∃ (N : ClosedOrientedManifold 3) (κ : N.carrier → M) (S : Fin m → ℝ × ℂ → N.carrier)
    (g : N.carrier → ℝ) (U : Set N.carrier) (ν v : M → ℝ),
    ConnectedSpace N.carrier ∧ IsLevelCopy κ h ∧ IsTubes S ∧ (∀ i p, κ (S i p) = tube i p) ∧
    IsTubeFun S (3 / 4) g ∧ IsGoodSide g (tubeDomain S (3 / 4)) U ∧
    IsBuilt X φ ⟨h, ν, v⟩ T ∧ ∀ q, ν (κ q) < 0 ↔ q ∈ U

/-- The points of the level of a node whose orbits end at zeros of index two are on the cores. -/
theorem twoSet_subset_core {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M}
    (hN : IsFieldNode X φ N) [T2Space M] :
    twoSet X φ N.cut ⊆ ⋃ i, N.tube i '' (univ ×ˢ {0}) := by
  rintro x ⟨hx, q, hq, hlim⟩
  obtain ⟨c, hc, -, hcen, hside⟩ := hN.exists_boxes
  obtain ⟨i, rfl⟩ := (hcen q).1 hq
  have hne : x ≠ c i 0 := fun e =>
    hN.isFlowCut.ne_zero_of_field_eq_zero hq.field_eq_zero (e ▸ hx)
  obtain ⟨t, u, hu, htu⟩ := exists_flow_core hN.contMDiff_field hN.isFlow (hc i) hq.field_eq_zero
    hne hlim
  obtain ⟨t', ht'⟩ := hside i (Complex.arg u) 0
  refine mem_iUnion.2 ⟨i, ⟨(Complex.arg u, 0), ⟨trivial, rfl⟩, ?_⟩⟩
  have hexp : (Circle.exp (Complex.arg u) : ℂ) = u := by
    rw [Circle.coe_exp]
    simpa [hu] using Complex.norm_mul_exp_arg_mul_I u
  rw [hexp, show squash (0 : ℂ) = 0 from by simp [squash], ← htu, ← hN.isFlow.map_add] at ht'
  have h1 := crossPoint_eq_of_flow_eq hN.isFlowCut hN.isFlow ht' (hN.isTubeSystem.mem i _)
  rw [← h1.2, (crossPoint_eq_of_flow_eq hN.isFlowCut hN.isFlow (hN.isFlow.map_zero x) hx).2]

end HandleCalculus.Trisect

end
