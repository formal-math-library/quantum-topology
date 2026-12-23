/-
The maps of the saddles between the resolutions of a diagram over the plane.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Cube
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddleGrowth
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.TubeGroups

/-!
# The cube of the resolutions of a diagram over the plane

The groups of the resolutions have bases labelled by their circles, and the map of each saddle is an
edge map of Khovanov's cube, up to sign.

## Main results

* `FurtherProofs.SingularCube.PlaneTubes.exists_equiv`
* `FurtherProofs.SingularCube.SaddleCube.IsShownBy.exists_equiv`
-/

open Set Filter Function Manifold Metric Diagram SingularInstanton
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] {U L₀ K : Set Y} {T : LinkGroups U L₀}
  {κ : ℂ × ℝ → Y} {o : ℂ → ℝ} {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)} {P : PD}
  {V S : P.mirror.Edge → Set ℂ}

/-- **The cube of the resolutions of a diagram**, from tubes to a link over the plane. -/
theorem PlaneTubes.exists_equiv (𝒯 : PlaneTubes T part K κ V S)
    (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) (hp : T.IsGrading part)
    {f : (Fin P.numCrossings → Fin 2) → ℂ → ℝ} {W : Fin P.numCrossings → Set ℂ}
    (h : IsPlaneResolution o P V S f W) {L : (Fin P.numCrossings → Fin 2) → Set Y}
    (hL : ∀ v, L v = planeLink κ K (f v ⁻¹' {0})) :
    ∃ φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ T.Group (L v),
      (∀ v e, ∃ s : ℤˣ, ∀ a, 𝒯.tube e _ (φ v a) =
        s • φ v (circleMap v (P.mirror.circleOf _ e) a)) ∧
      ∀ (u : Fin P.numCrossings → Fin 2) i, u i = 0 →
        ∀ n : T.Group (L (update u i 1)) →+ T.Group (L u), T.IsGrowth κ _ _ n →
          ∃ ε : ℤˣ, ∀ a, n (φ _ a) = ε • φ u (edgeMap _ u i a) := by
  obtain rfl : L = fun v => planeLink κ K (f v ⁻¹' {0}) := funext hL
  let G := 𝒯.planeGroups ho hp
  have hmap (v u : Fin P.numCrossings → Fin 2) :
      ∃ F : G.Group (f v ⁻¹' {0}) →+ G.Group (f u ⁻¹' {0}), ∀ i, u i = 0 → v = update u i 1 →
        G.IsMap _ _ F := by
    by_cases h' : ∃ i, u i = 0 ∧ v = update u i 1
    · obtain ⟨i, hi, rfl⟩ := h'
      obtain ⟨F, hF⟩ := G.exists_isMap (Z := f (update u i 1) ⁻¹' {0}) (Z' := f u ⁻¹' {0})
        ⟨_, _, _, h.isPicture _, h.isPicture _, h.isPicture u, rfl, rfl, rfl,
          (h.le_or_le u i hi).imp (.intro le_rfl) fun h => ⟨h, le_rfl⟩⟩
      exact ⟨F, fun _ _ _ => hF⟩
    · exact ⟨0, fun i hi hv => (h' ⟨i, hi, hv⟩).elim⟩
  choose F hF using hmap
  obtain ⟨φ, h1, h2⟩ := G.exists_equiv ho h F fun u i hi => hF _ u i hi rfl
  refine ⟨φ, fun v e => ?_, fun u i hi n hn => ?_⟩
  · have h3 : G.point e (f v ⁻¹' {0}) = 𝒯.tube e _ :=
      if_pos ⟨⟨f v, h.isPicture v, rfl⟩, (h.areMarked v).inter_eq e⟩
    exact h3 ▸ h1 v e
  · obtain ⟨ε, hε⟩ := h2 u i hi
    obtain ⟨s, hs⟩ := (hF _ u i hi rfl).2.exists_eq_smul 𝒯.isChartOff hn
    exact ⟨s * ε, fun a => (hs _).trans ((congrArg (s • ·) (hε a)).trans (smul_smul s ε _))⟩

/-- The resolutions of a diagram are links over curves in the plane. -/
theorem SaddleCube.IsShownBy.carrier_eq {N : ℕ} {X : SaddleCube N} {c : P.Crossing → Fin N}
    {w : (P.Crossing → Fin 3) → Fin N → Fin 3} {K} {g b κ} (h : X.IsShownBy c w K g b κ)
    (hκ : Injective κ) (hK : Disjoint K (range κ)) (v : P.Crossing → Fin 2) :
    (X.link (w (raise _ v))).link.carrier =
      planeLink κ K (saddlePicture g b (resolutionTime v) ⁻¹' {0}) := by
  ext y
  by_cases hy : y ∈ range κ
  · obtain ⟨p, rfl⟩ := hy
    exact (h.mem_iff v p).trans (mem_planeLink_iff (Z := _ ⁻¹' {0}) (q := p) hκ hK).symm
  · exact (h.mem_iff_of_notMem v hy).trans (mem_planeLink_iff_of_notMem hy).symm

open InstantonFloer.CubeExample in
/-- **The maps of the saddles** between the resolutions of a diagram over the plane. -/
theorem SaddleCube.IsShownBy.exists_equiv {N : ℕ} {X : SaddleCube N} {c : P.Crossing → Fin N}
    {w : (P.Crossing → Fin 3) → Fin N → Fin 3} {U L₀ K} {g b κ} (h : X.IsShownBy c w K g b κ)
    {T : LinkGroups U L₀} {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)}
    (𝒯 : PlaneTubes T part K κ V S) (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) (hp : T.IsGrading part) {W}
    (hP : IsPlaneResolution o P V S (fun v => saddlePicture g b (resolutionTime v)) W)
    {y : (P.Crossing → Fin 2) → Fin N → Fin 3} (hy : ∀ v, y v = w (raise _ v)) :
    ∃ φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+
        T.Group (X.link (y v)).link.carrier,
      (∀ v e, ∃ s : ℤˣ, ∀ a, 𝒯.tube e _ (φ v a) =
        s • φ v (circleMap v (P.mirror.circleOf _ e) a)) ∧
      ∀ (u : P.Crossing → Fin 2) i, u i = 0 → ∀ {D a a' m}, a < 1 / 8 → 7 / 8 < a' →
        T.IsMap D a a' (X.link (y (update u i 1))).link.carrier (X.link (y u)).link.carrier m →
        (∀ t, ∀ z ∉ X.ball (c i) '' closedBall 0 1,
          (t, z) ∈ D ↔ z ∈ (X.link (y u)).link.carrier) →
        (∀ t q, ‖q‖ ≤ 1 → ((t, X.ball (c i) q) ∈ D ↔ turnEquation 1 (t, q) = 0)) →
          ∃ ε : ℤˣ, ∀ x, m (φ _ x) = ε • φ u (edgeMap _ u i x) := by
  obtain rfl : y = fun v => w (raise _ v) := funext hy
  obtain ⟨φ, h1, h2⟩ := 𝒯.exists_equiv ho hp hP
    (h.carrier_eq 𝒯.isChartOff.injective 𝒯.disjoint)
  refine ⟨φ, h1, fun u i hu D a a' m ha ha' hm hD hD' => ?_⟩
  obtain ⟨n, hn, s, hs⟩ := h.exists_isGrowth hP 𝒯.isChartOff hu ha ha' hm (fun t _ => hD t)
    fun t _ => hD' t
  obtain ⟨ε, hε⟩ := h2 u i hu n hn
  exact ⟨s * ε, fun x => (hs _).trans ((congrArg (s • ·) (hε x)).trans (smul_smul s ε _))⟩

end FurtherProofs.SingularCube
