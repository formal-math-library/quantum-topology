/-
Lemmas only: gluing local extensions over the closure of a sector.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Boundary

/-!
# Extensions over a closed sector

The inner points of the cubes of a sector lie between the sheets and are dense in its closure.  So
local smooth extensions of a map of the region over the closure glue to one global map, which
shares value and differential there with each of them.

## Main results

* `FloerLinks.Lattice.eq_and_fderiv_eq_of_eqOn_cube`: extensions share value and differential.
* `FloerLinks.Lattice.mixedField_congr`: coherent sets with a common cube share the field.
* `FloerLinks.Lattice.exists_sectorExtension`: the gluing.
-/

open Grid.Cubical Finset Set Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {R : Set Vertex} {v : Vertex} {o : Octant}

/-- The inner points of a closed cube. -/
def openCube (c : Vertex) : Set (ℝ × ℝ × ℝ) :=
  {p | ∀ q, (normalCoord q c : ℝ) < pointCoord q p ∧ pointCoord q p < normalCoord q c + 1}

/-- At an inner point of a cube no other cube is present. -/
theorem cubesAt_of_mem_openCube {c : Vertex} {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube c) :
    cubesAt p = {c} := by
  ext c'
  refine ⟨fun h => ext_normalCoord fun q => ?_, fun h q => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hp q
    obtain ⟨h₃, h₄⟩ := h q
    have e₁ : normalCoord q c' < normalCoord q c + 1 := by
      have : (normalCoord q c' : ℝ) < normalCoord q c + 1 := by linarith
      exact_mod_cast this
    have e₂ : normalCoord q c < normalCoord q c' + 1 := by
      have : (normalCoord q c : ℝ) < normalCoord q c' + 1 := by linarith
      exact_mod_cast this
    omega
  · rw [Set.mem_singleton_iff.1 h]
    exact ⟨(hp q).1.le, (hp q).2.le⟩

/-- The points from which an inner point of a cube is approached. -/
theorem mem_closure_openCube {c : Vertex} {p : ℝ × ℝ × ℝ} (hp : c ∈ cubesAt p) :
    p ∈ closure (openCube c) := by
  set m : ℝ × ℝ × ℝ := ((c.x : ℝ) + 1 / 2, (c.y : ℝ) + 1 / 2, (c.z : ℝ) + 1 / 2)
  have hm : ∀ q, pointCoord q m = normalCoord q c + 1 / 2 := fun q => by cases q <;> rfl
  have ht : Tendsto (fun t : ℝ => p + t • (m - p)) (𝓝[>] 0) (𝓝 p) := by
    have h : Continuous fun t : ℝ => p + t • (m - p) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht q
  have e : pointCoord q (p + t • (m - p)) =
      (1 - t) * pointCoord q p + t * pointCoord q m := by
    cases q <;> simp [pointCoord] <;> ring
  obtain ⟨h₁, h₂⟩ := hp q
  rw [e, hm]
  constructor <;> nlinarith [ht.1, ht.2]

/-- **Extensions share value and differential on a closed cube.** -/
theorem eq_and_fderiv_eq_of_eqOn_cube {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G h : ℝ × ℝ × ℝ → F} {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    (hh : ContDiffOn ℝ ∞ h O) {c : Vertex} (he : Set.EqOn G h (O ∩ openCube c))
    {p : ℝ × ℝ × ℝ} (hpO : p ∈ O) (hp : c ∈ cubesAt p) :
    G p = h p ∧ fderiv ℝ G p = fderiv ℝ h p := by
  have hmem : p ∈ closure (O ∩ openCube c) :=
    hO.inter_closure ⟨hpO, mem_closure_openCube hp⟩
  have hop : IsOpen (openCube c) := by
    have e : openCube c = ⋂ q ∈ planes, {p | (normalCoord q c : ℝ) < pointCoord q p ∧
        pointCoord q p < normalCoord q c + 1} := by
      ext p; simp [openCube]
    rw [e]
    exact isOpen_biInter_finset fun q _ =>
      (isOpen_lt continuous_const (contDiff_pointCoord q).continuous).inter
        (isOpen_lt (contDiff_pointCoord q).continuous continuous_const)
  have hne : (𝓝[O ∩ openCube c] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
  have hval : ∀ {X : Type _} [TopologicalSpace X] [T2Space X] (A B : ℝ × ℝ × ℝ → X),
      ContinuousOn A O → ContinuousOn B O → Set.EqOn A B (O ∩ openCube c) → A p = B p :=
    fun {X} _ _ A B hA hB hAB => tendsto_nhds_unique
      (((hA.continuousAt (hO.mem_nhds hpO)).tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall hAB))
      ((hB.continuousAt (hO.mem_nhds hpO)).tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨hval G h hG.continuousOn hh.continuousOn he,
    hval (fderiv ℝ G) (fderiv ℝ h) (hG.continuousOn_fderiv_of_isOpen hO (by simp))
      (hh.continuousOn_fderiv_of_isOpen hO (by simp)) fun z hz => ?_⟩
  exact (he.eventuallyEq_of_mem ((hO.inter hop).mem_nhds hz)).fderiv_eq

/-- **Coherent sets with a common cube at a point share the field there.** -/
theorem mixedField_congr (hac : ∀ u, IsAcuteAt sheets u) {S S' : Set Vertex}
    (hS : S.Pairwise (InSector sheets)) (hS' : S'.Pairwise (InSector sheets)) {c : Vertex}
    {p : ℝ × ℝ × ℝ} (hc : c ∈ S) (hc' : c ∈ S') (hp : c ∈ cubesAt p) :
    mixedField sheets S p = mixedField sheets S' p := by
  rw [mixedField, mixedField, neg_inj]
  refine sum_congr rfl fun a _ => ?_
  by_cases h0 : vertexWeight (octantCube (upperCorner p) a) p = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := exists_octant_of_isNear (isNear_of_vertexWeight_ne_zero h0) hp
  obtain ⟨d, hd⟩ := (hac _).exists_direction b
  rw [directionAt_eq hac hS (hb ▸ hc) hd, directionAt_eq hac hS' (hb ▸ hc') hd]

/-- The closure of a sector at a vertex, in the coordinates of the lattice. -/
def closedSector (sheets : Set Square) (v : Vertex) (o : Octant) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ c ∈ sectorCubes sheets v o, c ∈ cubesAt p}

/-- The inner points of a cube of a set of cubes are between the sheets. -/
theorem openCube_subset_openCells {c : Vertex} (hc : c ∈ R) :
    openCube c ⊆ openCells sheets R := fun p hp => by
  rw [openCells]
  exact ⟨by rw [cubesAt_of_mem_openCube hp]; exact Set.singleton_subset_iff.2 hc,
    by rw [cubesAt_of_mem_openCube hp]; exact Set.pairwise_singleton _ _⟩

/-- **The gluing.**  A map of the region that near each point of a closed sector extends smoothly
has one smooth extension over the closed sector, equal there with its differential to each local
one. -/
theorem exists_sectorExtension {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hsub : sectorCubes sheets v o ⊆ R) {g : ℝ × ℝ × ℝ → F}
    (hloc : ∀ p ∈ closedSector sheets v o, ∃ O ∈ 𝓝 p, ∃ h : ℝ × ℝ × ℝ → F,
      ContDiffOn ℝ ∞ h O ∧ Set.EqOn h g (O ∩ (closedSector sheets v o ∩ openCells sheets R))) :
    ∃ G : ℝ × ℝ × ℝ → F, ContDiff ℝ ∞ G ∧
      Set.EqOn G g (closedSector sheets v o ∩ openCells sheets R) ∧
      ∀ (O : Set (ℝ × ℝ × ℝ)) (h : ℝ × ℝ × ℝ → F), IsOpen O → ContDiffOn ℝ ∞ h O →
        Set.EqOn h g (O ∩ (closedSector sheets v o ∩ openCells sheets R)) →
        ∀ p ∈ O ∩ closedSector sheets v o, G p = h p ∧ fderiv ℝ G p = fderiv ℝ h p := by
  classical
  set B := closedSector sheets v o with hB
  set U := openCells sheets R
  have hBcl : IsClosed B := by
    have e : B = ⋃ c ∈ sectorCubes sheets v o, {p | c ∈ cubesAt p} := by
      ext p; simp [hB, closedSector]
    rw [e]
    refine Set.Finite.isClosed_biUnion ((Set.toFinite _).image _) fun c _ => ?_
    simp only [cubesAt, Set.mem_ofPred_eq, closedCube, Set.ofPred_forall]
    exact isClosed_iInter fun q => (isClosed_le continuous_const
      (contDiff_pointCoord q).continuous).inter
        (isClosed_le (contDiff_pointCoord q).continuous continuous_const)
  let t : ℝ × ℝ × ℝ → Set F := fun p => if p ∈ B ∩ U then {g p} else Set.univ
  have ht : ∀ p, Convex ℝ (t p) := fun p => by
    simp only [t]
    split_ifs
    exacts [convex_singleton _, convex_univ]
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (n := (⊤ : ℕ∞)) ht fun p => by
      by_cases hp : p ∈ B
      · obtain ⟨O, hO, h, hh, heq⟩ := hloc p hp
        refine ⟨O, hO, h, hh.contMDiffOn, fun z hz => ?_⟩
        simp only [t]
        split_ifs with hzB
        exacts [heq ⟨hz, hzB⟩, Set.mem_univ _]
      · refine ⟨Bᶜ, hBcl.isOpen_compl.mem_nhds hp, fun _ => (0 : F), contMDiffOn_const,
          fun z hz => ?_⟩
        simp only [t, if_neg fun hzB : z ∈ B ∩ U => hz hzB.1, Set.mem_univ]
  have hGg : Set.EqOn G g (B ∩ U) := fun p hp => by
    have : t p = {g p} := if_pos hp
    simpa [this] using hG p
  have hGs : ContDiff ℝ ∞ G := G.contMDiff.contDiff
  refine ⟨G, hGs, hGg, fun O h hO hh heq p hp => ?_⟩
  obtain ⟨c, hcS, hcp⟩ := hp.2
  refine eq_and_fderiv_eq_of_eqOn_cube hO hGs.contDiffOn hh (c := c) (fun z hz => ?_) hp.1 hcp
  have hzB : z ∈ B ∩ U :=
    ⟨⟨c, hcS, by rw [cubesAt_of_mem_openCube hz.2]; rfl⟩,
      openCube_subset_openCells (hsub hcS) hz.2⟩
  rw [hGg hzB, heq ⟨hz.1, hzB⟩]

end FloerLinks.Lattice
