/-
Lemmas only: a transversal sheet straightened in tubes round its crossings with lines.
-/
import Canon.Lemmas.FloerLinks.Detection.AxisTube
import Canon.Lemmas.FloerLinks.Detection.Collar.Weighted
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.LineCrossings
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Stretched
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Refinement

/-!
# Straightening in tubes

In thin tubes round its crossings with the lines on the boundary the extensions of a transversal
sheet are composed with a family of maps that move points towards the lines within each closed
cube.  This makes them functions of the coordinate along the line near each crossing, keeps them
one only where they are transversal to the line, and leaves them as they were wherever they were
straight, as they are where both signs meet.

## Main definitions

* `FloerLinks.Lattice.IsLineStraightening`

## Main results

* `FloerLinks.Lattice.IsSectorMaps.exists_lineStraightening`
-/

noncomputable section

open Set Filter Topology Grid.Cubical
open scoped ContDiff

namespace FloerLinks.Lattice

open Detection (axisProj axisProj_apply contDiff_axisProj axisProj_sub_add)

variable (N : ℕ)

/-- A family of extensions that starts at the given ones, changes them in a compact set only and
ends at straight ones, transversal to the lines where it changes them and unchanged on the sectors
where both signs are near; where the last member differs it is within `ε` of a crossing and of
one. -/
structure IsLineStraightening (L : Layout) (c₀ : Vertex) (G : Vertex → Octant → Space → ℂ)
    (F : Vertex → Octant → ℝ → Space → ℂ) (K : Set Space) (ν ε : ℝ) : Prop where
  /-- The threshold of the overlaps is positive. -/
  pos : 0 < ν
  /-- The set of change is compact. -/
  isCompact : IsCompact K
  /-- The family is smooth. -/
  contDiff : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) →
    ContDiff ℝ ∞ fun x : ℝ × Space => F v o x.1 x.2
  /-- It starts at the given extensions. -/
  zero : ∀ v o z, F v o 0 z = G v o z
  /-- Off the set it is constant. -/
  eq_of_notMem : ∀ v o u, ∀ z ∉ K, F v o u z = G v o z
  /-- On common cubes the members agree. -/
  compat : ∀ v o a v' o' a', SameRegion L.sheets c₀ (octantCube v o) →
    SameSector L.sheets v o a → SameSector L.sheets v' o' a' → octantCube v a = octantCube v' a' →
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ octantBox N v a, F v o u z = F v' o' u z
  /-- The members take values on the circle. -/
  norm_eq_one : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) → ∀ u ∈ Icc (0 : ℝ) 1,
    ∀ z ∈ sectorBox N L.sheets v o, ‖F v o u z‖ = 1
  /-- Values that change have positive real part. -/
  re_pos : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) → ∀ u ∈ Icc (0 : ℝ) 1,
    ∀ z ∈ sectorBox N L.sheets v o, F v o u z ≠ G v o z → 0 < (F v o u z).re
  /-- Vertices keep their values. -/
  vertex : ∀ v o u, F v o u (vertexPoint N v) = G v o (vertexPoint N v)
  /-- At a value one the family is constant nearby or it is transversal along a line on whose
  planes it is out of small overlaps; then it is constant on the sector nearby or, seen from the
  nearest vertex, next to one sign only. -/
  near : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) → ∀ u ∈ Icc (0 : ℝ) 1,
    ∀ z ∈ sectorBox N L.sheets v o, F v o u z = 1 →
      (∀ᶠ z' in 𝓝 z, F v o u z' = G v o z') ∨
      ∃ r, fderiv ℝ (fun z' => (F v o u z').im) z (EuclideanSpace.single (axisIndex r) 1) ≠ 0 ∧
        (∀ n : ℤ, ν / 4 ≤ |z (axisIndex r) * N - n|) ∧
        ((∀ᶠ z' in 𝓝 z, z' ∈ sectorBox N L.sheets v o → F v o u z' = G v o z') ∨
          (v = vertexNear N z → o = octantOf N z →
            ∃ b, ∀ κ ∈ Ioc 0 ν, IsPureAt N κ L z b))
  /-- Where the last member differs nearby it is close to one and to a crossing with a line, along
  which it moves at a speed bounded below. -/
  tube : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) → ∃ c : ℝ, 0 < c ∧
    ∀ z ∈ sectorBox N L.sheets v o, (∀ᶠ z' in 𝓝 z, F v o 1 z' = G v o z') ∨
      ∃ r y, G v o y = 1 ∧ y ∈ sectorBox N L.sheets v o ∧
        ‖F v o 1 z - 1‖ ≤ ε ∧ ‖G v o z - 1‖ ≤ ε ∧
        c ≤ |fderiv ℝ (fun z' => (F v o 1 z').im) z (EuclideanSpace.single (axisIndex r) 1)| ∧
        (∀ n : ℤ, z (axisIndex r) * N ≠ n) ∧
        ∀ q, |y (axisIndex q) * N - z (axisIndex q) * N| ≤ ε ∧
          (q ≠ r → ∃ n : ℤ, y (axisIndex q) * N = n)
  /-- The last member is transversal to faces. -/
  face : ∀ v o o' p, SameRegion L.sheets c₀ (octantCube v o) → SameSector L.sheets v o o' →
    IsExposed L.sheets v o' p → ∀ y ∈ faceBox N v o' p, F v o 1 y = 1 →
      ∃ w : Space, w (axisIndex p) = 0 ∧ fderiv ℝ (fun z => (F v o 1 z).im) y w ≠ 0
  /-- The last member is transversal to lines and straight at them. -/
  line : ∀ v o o' p r, SameRegion L.sheets c₀ (octantCube v o) → SameSector L.sheets v o o' →
    IsExposed L.sheets v o' p → r ≠ p →
    ∀ y ∈ faceBox N v o' p, (∀ q, q ≠ r → y (axisIndex q) * N = normalCoord q v) →
      F v o 1 y = 1 →
        fderiv ℝ (fun z => (F v o 1 z).im) y (EuclideanSpace.single (axisIndex r) 1) ≠ 0 ∧
          ∃ U ∈ 𝓝 y, ∀ z ∈ U, F v o 1 z = F v o 1 (y + (z (axisIndex r) - y (axisIndex r)) •
            EuclideanSpace.single (axisIndex r) (1 : ℝ))

variable {N} {L : Layout} {c₀ : Vertex} {g : Space → ℂ} {G : Vertex → Octant → Space → ℂ}
  {v : Vertex} {o a : Octant} {r : Plane} {y z : Space}

/-- A point is in the box of its octant at its nearest vertex. -/
theorem mem_octantBox_octantOf (z : Space) : z ∈ octantBox N (vertexNear N z) (octantOf N z) :=
  mem_octantBox_iff.2 (mem_closedCube_cubeOf N z)

/-- Moving towards a line on which the coordinates off the axis are those of a point of the box
stays in the box. -/
theorem add_smul_axisProj_mem_octantBox (hz : z ∈ octantBox N v a) (hy : y ∈ octantBox N v a)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    z + t • (axisProj y (axisIndex r) z - z) ∈ octantBox N v a := by
  intro q
  have hproj : (axisProj y (axisIndex r) z) (axisIndex q) =
      if axisIndex q = axisIndex r then z (axisIndex r) else y (axisIndex q) := axisProj_apply _
  have e : (z + t • (axisProj y (axisIndex r) z - z)) (axisIndex q) * N - normalCoord q v =
      (z (axisIndex q) * N - normalCoord q v) +
        t • (((axisProj y (axisIndex r) z) (axisIndex q) * N - normalCoord q v) -
          (z (axisIndex q) * N - normalCoord q v)) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hp : let s : ℝ := (axisProj y (axisIndex r) z) (axisIndex q) * N - normalCoord q v
      if a.side q then s ∈ Icc 0 1 else s ∈ Icc (-1) 0 := by
    rw [hproj]
    split_ifs with h h' <;> first | (rw [← h]; simpa [*] using hz q) | simpa [*] using hy q
  have hzq := hz q
  simp only at hp hzq ⊢
  rw [e]
  split_ifs with h
  · rw [if_pos h] at hp hzq
    exact (convex_Icc (0 : ℝ) 1).add_smul_sub_mem hzq hp ht
  · rw [if_neg h] at hp hzq
    exact (convex_Icc (-1 : ℝ) 0).add_smul_sub_mem hzq hp ht

/-- Only finitely many octants have a point in their box. -/
theorem finite_setOf_mem_octantBox (y : Space) :
    {i : Vertex × Octant × Octant | y ∈ octantBox N i.1 i.2.1}.Finite := by
  have hcubes : (cubesAt (latticeCoords N y)).Finite :=
    (finite_univ.image (octantCube (vertexNear N y))).subset fun c hc =>
      let ⟨o, ho⟩ := exists_octant_of_isNear (isNear_nearestVertex _) hc
      ⟨o, mem_univ _, ho⟩
  refine Finite.subset ((finite_univ (α := Octant × Octant)).biUnion (t := fun b =>
    (fun v => (v, b)) '' ((fun v => octantCube v b.1) ⁻¹' cubesAt (latticeCoords N y)))
    fun b _ => (hcubes.preimage fun u _ u' _ hu => ext_normalCoord fun q => ?_).image _)
    fun i hi => mem_biUnion (mem_univ i.2) ⟨i.1, mem_octantBox_iff.1 hi, rfl⟩
  have := congrArg (normalCoord q) hu
  rw [normalCoord_octantCube, normalCoord_octantCube] at this
  omega

/-- **The straightening.** -/
theorem IsSectorMaps.exists_lineStraightening (h : IsSectorMaps N L c₀ g G) (hN : 0 < N)
    (hac : ∀ u, IsAcuteAt L.sheets u) (hstr : IsStraightAtMixed N L c₀ g) {ε : ℝ} (hε : 0 < ε) :
    ∃ F K ν, IsLineStraightening N L c₀ G F K ν ε := by
  classical
  set Y := (h.finite_lineCrossings hN).toFinset
  have hY : ∀ y, y ∈ Y ↔ ∃ r, IsLineCrossing N L c₀ G r y := fun y => Set.Finite.mem_toFinset _
  have : Nonempty Plane := ⟨.xy⟩
  choose! rr hrr using fun y (hy : y ∈ Y) => (hY y).1 hy
  have hnint : ∀ y ∈ Y, ∀ n : ℤ, y (axisIndex (rr y)) * N ≠ n := fun y hy =>
    h.lineCrossing_ne_int hN hac (hrr y hy)
  have hint : ∀ y ∈ Y, ∀ q, q ≠ rr y → ∃ n : ℤ, y (axisIndex q) * N = n := fun y hy q hq => by
    obtain ⟨_, _, _, _, -, -, -, -, -, hl, -⟩ := hrr y hy
    exact ⟨_, hl q hq⟩
  -- the neighbourhoods
  set pr : Space → Space → Space := fun y => axisProj y (axisIndex (rr y))
  set ev : Space → Space := fun y => EuclideanSpace.single (axisIndex (rr y)) 1
  obtain ⟨V, hV, hVd⟩ := Y.finite_toSet.t2_separation
  have hW : ∀ y ∈ Y, ∃ (W : Set Space) (η d : ℝ), W ∈ 𝓝 y ∧ 0 < η ∧ 0 < d ∧ W ⊆ V y ∧
      ∀ z ∈ W, (cubesAt (latticeCoords N z) ⊆ cubesAt (latticeCoords N y)) ∧
        (∀ n : ℤ, d ≤ |z (axisIndex (rr y)) * N - n|) ∧
        (∀ q, |z (axisIndex q) * N - y (axisIndex q) * N| < min (1 / 4) ε) ∧
        ∀ w o a, SameRegion L.sheets c₀ (octantCube w o) → SameSector L.sheets w o a →
          y ∈ octantBox N w a → G w o y = 1 →
            (0 < (G w o z).re ∧ ‖G w o z - 1‖ < ε) ∧
            (∀ x : Space, ‖x‖ < η → fderiv ℝ (fun z => (G w o z).im) z (ev y + x) ≠ 0) ∧
            ((∀ᶠ z in 𝓝 y, z ∈ sectorBox N L.sheets w o → G w o z = G w o (pr y z)) →
              z ∈ sectorBox N L.sheets w o → G w o z = G w o (pr y z)) := by
    intro y hy
    have hcont : ∀ q : Plane, Continuous fun z : Space => z (axisIndex q) * (N : ℝ) :=
      fun q => by fun_prop
    set m := ⌊y (axisIndex (rr y)) * N⌋
    have hm₁ : (m : ℝ) < y (axisIndex (rr y)) * N :=
      (Int.floor_le _).lt_of_ne (hnint y hy m).symm
    have hm₂ := Int.lt_floor_add_one (y (axisIndex (rr y)) * N)
    set d := min (y (axisIndex (rr y)) * N - m) (m + 1 - y (axisIndex (rr y)) * N) / 2 with hd
    have hd₁ := min_le_left (y (axisIndex (rr y)) * N - m) (m + 1 - y (axisIndex (rr y)) * N)
    have hd₂ := min_le_right (y (axisIndex (rr y)) * N - m) (m + 1 - y (axisIndex (rr y)) * N)
    have hd0 : 0 < d := half_pos (lt_min (by linarith) (by linarith))
    have h₁ : ∀ᶠ z in 𝓝 y, cubesAt (latticeCoords N z) ⊆ cubesAt (latticeCoords N y) :=
      ((contDiff_latticeCoords N).continuous.tendsto y).eventually (eventually_cubesAt_subset _)
    have h₂ : ∀ᶠ z : Space in 𝓝 y, ∀ n : ℤ,
        d ≤ |(z (axisIndex (rr y)) : ℝ) * (N : ℝ) - (n : ℝ)| := by
      filter_upwards [((hcont (rr y)).tendsto y).eventually (Ioo_mem_nhds
        (show (m : ℝ) + d < y (axisIndex (rr y)) * N by linarith)
        (show y (axisIndex (rr y)) * N < (m : ℝ) + 1 - d by linarith))] with z ⟨z₁, z₂⟩ n
      rcases le_or_gt n m with hn | hn
      · have : (n : ℝ) ≤ m := by exact_mod_cast hn
        exact le_trans (show d ≤ z (axisIndex (rr y)) * N - n by linarith) (le_abs_self _)
      · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn
        exact le_trans (show d ≤ -(z (axisIndex (rr y)) * N - n) by linarith) (neg_le_abs _)
    have h₃ : ∀ᶠ z in 𝓝 y, ∀ q,
        |z (axisIndex q) * N - y (axisIndex q) * N| < min (1 / 4) ε := by
      have := fun q => (((hcont q).sub continuous_const).abs.tendsto y).eventually
        (eventually_lt_nhds (b := min ((1 : ℝ) / 4) ε)
          (show |y (axisIndex q) * N - y (axisIndex q) * N| < min (1 / 4) ε by simp [hε]))
      filter_upwards [this .yz, this .xz, this .xy] with z a b c q
      cases q <;> assumption
    have h₄ : ∀ᶠ x : Space × Space in 𝓝 (y, 0),
        ∀ i ∈ (finite_setOf_mem_octantBox (N := N) y).toFinset,
          SameRegion L.sheets c₀ (octantCube i.1 i.2.2) → SameSector L.sheets i.1 i.2.2 i.2.1 →
            G i.1 i.2.2 y = 1 →
              (0 < (G i.1 i.2.2 x.1).re ∧ ‖G i.1 i.2.2 x.1 - 1‖ < ε) ∧
              fderiv ℝ (fun z => (G i.1 i.2.2 z).im) x.1 (ev y + x.2) ≠ 0 ∧
              ((∀ᶠ z in 𝓝 y, z ∈ sectorBox N L.sheets i.1 i.2.2 →
                  G i.1 i.2.2 z = G i.1 i.2.2 (pr y z)) →
                x.1 ∈ sectorBox N L.sheets i.1 i.2.2 →
                  G i.1 i.2.2 x.1 = G i.1 i.2.2 (pr y x.1)) := by
      refine (Finset.eventually_all _).2 fun i hi => ?_
      by_cases hcond : SameRegion L.sheets c₀ (octantCube i.1 i.2.2) ∧
          SameSector L.sheets i.1 i.2.2 i.2.1 ∧ G i.1 i.2.2 y = 1
      · obtain ⟨hc, hs, h1⟩ := hcond
        have hbox : y ∈ octantBox N i.1 i.2.1 :=
          (finite_setOf_mem_octantBox (N := N) y).mem_toFinset.1 hi
        have hG := h.contDiff _ _ hc
        have hre : ∀ᶠ x : Space × Space in 𝓝 (y, 0), 0 < (G i.1 i.2.2 x.1).re :=
          ((Complex.continuous_re.comp (hG.continuous.comp continuous_fst)).tendsto
            (y, (0 : Space))).eventually (lt_mem_nhds (by simp [h1]))
        have hone : ∀ᶠ x : Space × Space in 𝓝 (y, 0), ‖G i.1 i.2.2 x.1 - 1‖ < ε :=
          (((hG.continuous.comp continuous_fst).sub continuous_const).norm.tendsto
            (y, (0 : Space))).eventually (gt_mem_nhds (by simp [h1, hε]))
        have hder : ∀ᶠ x : Space × Space in 𝓝 (y, 0),
            fderiv ℝ (fun z => (G i.1 i.2.2 z).im) x.1 (ev y + x.2) ≠ 0 :=
          ((((Complex.imCLM.contDiff.comp hG).continuous_fderiv (by simp)).comp
            continuous_fst).clm_apply (continuous_const.add continuous_snd)).continuousAt
              |>.eventually_ne (by
                simpa [ev, Function.comp_def] using
                  h.fderiv_lineCrossing_ne_zero hN hac (hrr y hy) hc hs hbox h1)
        by_cases hst : ∀ᶠ z in 𝓝 y, z ∈ sectorBox N L.sheets i.1 i.2.2 →
            G i.1 i.2.2 z = G i.1 i.2.2 (pr y z)
        · filter_upwards [hre, hone, hder,
            (continuous_fst.tendsto (y, (0 : Space))).eventually hst] with x a a' b c _ _ _
          exact ⟨⟨a, a'⟩, b, fun _ => c⟩
        · filter_upwards [hre, hone, hder] with x a a' b _ _ _
          exact ⟨⟨a, a'⟩, b, fun h' => absurd h' hst⟩
      · exact Eventually.of_forall fun x hc hs h1 => absurd ⟨hc, hs, h1⟩ hcond
    rw [nhds_prod_eq] at h₄
    obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 h₄
    obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.1 hpb
    refine ⟨V y ∩ {z | (cubesAt (latticeCoords N z) ⊆ cubesAt (latticeCoords N y)) ∧
      (∀ n : ℤ, d ≤ |z (axisIndex (rr y)) * N - n|) ∧
      (∀ q, |z (axisIndex q) * N - y (axisIndex q) * N| < min (1 / 4) ε) ∧ pa z}, η, d,
      inter_mem ((hV y).2.mem_nhds (hV y).1) (h₁.and (h₂.and (h₃.and hpa))), hη, hd0,
      inter_subset_left, fun z ⟨_, a₁, a₂, a₃, a₄⟩ => ⟨a₁, a₂, a₃, fun w o a hc hs hb h1 => ?_⟩⟩
    have hi : (w, a, o) ∈ (finite_setOf_mem_octantBox (N := N) y).toFinset :=
      (Set.Finite.mem_toFinset _).2 hb
    have h0 := hpab a₄ (hηb (y := (0 : Space)) (by simpa using hη)) (w, a, o) hi hc hs h1
    exact ⟨h0.1, fun x hx => (hpab a₄ (hηb (by simpa using hx)) (w, a, o) hi hc hs h1).2.1,
      h0.2.2⟩
  choose! W η d hWn hη hd hWV hWp using hW
  choose! χ T hχ hTc hTW hTn hχI hχ1 hχ0 hχd hTin using fun y (hy : y ∈ Y) =>
    Detection.exists_axisTube y (axisIndex (rr y)) (hWn y hy) (hη y hy)
  have hdisj : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ z, z ∈ T y → z ∈ T y' → y = y' := fun y hy y' hy' z hz hz' => by
    by_contra hne
    exact Set.disjoint_left.1 (hVd hy hy' hne) (hWV y hy (hTW y hy hz))
        (hWV y' hy' (hTW y' hy' hz'))
  set K := ⋃ y ∈ Y, T y with hKdef
  have hK : IsCompact K := Y.finite_toSet.isCompact_biUnion hTc
  -- the displacement
  set σ : Vertex → Octant → Space → Space := fun v o z =>
    ∑ y ∈ Y, if G v o y = 1 then χ y z • (pr y z - z) else 0 with hσdef
  have hσs : ∀ v o, ContDiff ℝ ∞ (σ v o) := fun v o => ContDiff.sum fun y hy => by
    split_ifs
    · exact (hχ y hy).smul (contDiff_axisProj.sub contDiff_id)
    · exact contDiff_const
  have hσoff : ∀ v o, ∀ z ∉ K, σ v o z = 0 := fun v o z hz => Finset.sum_eq_zero fun y hy => by
    rw [hχ0 y hy z fun hz' => hz (mem_biUnion hy hz'), zero_smul, ite_self]
  have hσat : ∀ v o, ∀ y ∈ Y, ∀ z ∈ T y, ∀ᶠ z' in 𝓝 z,
      σ v o z' = if G v o y = 1 then χ y z' • (pr y z' - z') else 0 := by
    intro v o y hy z hz
    have hev : ∀ y' ∈ Y, ∀ᶠ z' in 𝓝 z, y' ≠ y → z' ∉ T y' := fun y' hy' => by
      by_cases hne : y' = y
      · exact Eventually.of_forall fun _ h' => absurd hne h'
      · exact ((hTc y' hy').isClosed.isOpen_compl.eventually_mem
          fun h' => hne (hdisj y' hy' y hy z h' hz)).mono fun z' hz' _ => hz'
    filter_upwards [(Finset.eventually_all Y).2 hev] with z' hz'
    exact (Finset.sum_eq_single y (fun y' hy' hne => by
      rw [hχ0 y' hy' z' (hz' y' hy' hne), zero_smul, ite_self]) fun h' => absurd hy h')
  have hσat' : ∀ v o, ∀ y ∈ Y, ∀ z ∈ T y,
      σ v o z = if G v o y = 1 then χ y z • (pr y z - z) else 0 := fun v o y hy z hz =>
    (hσat v o y hy z hz).self_of_nhds
  have hsub : ∀ y ∈ Y, ∀ z ∈ T y, ∀ w a, z ∈ octantBox N w a → y ∈ octantBox N w a :=
    fun y hy z hz w a hb => mem_octantBox_iff.2 ((hWp y hy z (hTW y hy hz)).1
      (mem_octantBox_iff.1 hb))
  have hmove : ∀ y ∈ Y, ∀ z ∈ T y, ∀ w a, z ∈ octantBox N w a → ∀ u ∈ Icc (0 : ℝ) 1,
      z + u • χ y z • (pr y z - z) ∈ T y ∩ octantBox N w a := fun y hy z hz w a hb u hu => by
    have ht : u * χ y z ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 (hχI y hy z).1,
      mul_le_one₀ hu.2 (hχI y hy z).1 (hχI y hy z).2⟩
    rw [smul_smul]
    exact ⟨hTin y hy z hz _ ht, add_smul_axisProj_mem_octantBox hb (hsub y hy z hz w a hb) ht⟩
  have hbox : ∀ v o a, ∀ z ∈ octantBox N v a, ∀ u ∈ Icc (0 : ℝ) 1,
      z + u • σ v o z ∈ octantBox N v a := fun v o a z hb u hu => by
    by_cases hz : z ∈ K
    · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
      rw [hσat' v o y hy z hzy]
      split_ifs
      · exact (hmove y hy z hzy v a hb u hu).2
      · simpa using hb
    · simpa [hσoff v o z hz] using hb
  have hnotK : ∀ y ∈ Y, ∀ z ∈ T y, ∀ n : ℤ, z (axisIndex (rr y)) * N ≠ n := fun y hy z hz n e => by
    have := (hWp y hy z (hTW y hy hz)).2.1 n
    rw [e, sub_self, abs_zero] at this
    linarith [hd y hy]
  -- the slope in a tube
  have hslope : ∀ v o a, SameRegion L.sheets c₀ (octantCube v o) → SameSector L.sheets v o a →
      ∀ y ∈ Y, ∀ z ∈ T y, z ∈ octantBox N v a → G v o y = 1 → ∀ u ∈ Icc (0 : ℝ) 1,
        fderiv ℝ (fun z' => (G v o (z' + u • σ v o z')).im) z (ev y) ≠ 0 ∧
          0 < (G v o (z + u • σ v o z)).re ∧ ‖G v o (z + u • σ v o z) - 1‖ < ε := by
    intro v o a hc hs y hy z hz hb h1 u hu
    have hmem := (hmove y hy z hz v a hb u hu).1
    obtain ⟨-, -, -, hp⟩ := hWp y hy _ (hTW y hy hmem)
    obtain ⟨hre, hd', -⟩ := hp v o a hc hs (hsub y hy z hz v a hb) h1
    refine ⟨?_, by rw [hσat' v o y hy z hz, if_pos h1]; exact hre⟩
    rw [Filter.EventuallyEq.fderiv_eq ((hσat v o y hy z hz).mono fun z' e => by
      show (G v o (z' + u • σ v o z')).im = (G v o (z' + u • χ y z' • (pr y z' - z'))).im
      rw [e, if_pos h1])]
    have hin : HasFDerivAt (fun z' => z' + u • χ y z' • (pr y z' - z'))
        (fderiv ℝ (fun z' => z' + u • χ y z' • (pr y z' - z')) z) z :=
      ((contDiff_id.add (((hχ y hy).smul (contDiff_axisProj.sub contDiff_id)).const_smul u))
        |>.differentiable (by simp) z).hasFDerivAt
    have hval : fderiv ℝ (fun z' => z' + u • χ y z' • (pr y z' - z')) z (ev y) =
        ev y + u • fderiv ℝ (χ y) z (ev y) • (pr y z - z) := by
      rw [← hin.differentiableAt.lineDeriv_eq_fderiv, lineDeriv]
      simp only [pr, ev, axisProj_sub_add]
      have hline : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single (axisIndex (rr y)) 1)
          (EuclideanSpace.single (axisIndex (rr y)) (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add z
      have hχl := ((hχ y hy).differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0
        hline (by simp)
      exact (hline.add ((hχl.smul_const _).const_smul u)).deriv
    have hG := ((Complex.imCLM.contDiff.comp (h.contDiff v o hc)).differentiable (by simp)
      (z + u • χ y z • (pr y z - z))).hasFDerivAt
    have hcomp := (hG.comp z hin).fderiv
    simp only [Function.comp_def, Complex.imCLM_apply] at hcomp
    rw [hcomp]
    show fderiv ℝ (fun z => (G v o z).im) _ (fderiv ℝ _ z (ev y)) ≠ 0
    rw [hval]
    refine hd' _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt (hχd y hy z hz)
  -- the threshold
  obtain ⟨ν, hν, hν0⟩ : ∃ ν, (∀ y ∈ Y, ν ≤ 4 * d y) ∧ 0 < ν :=
    ((((Finset.eventually_all Y).2 fun y hy => eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by linarith [hd y hy] : (0 : ℝ) < 4 * d y)))).and
        (self_mem_nhdsWithin : ∀ᶠ ν in 𝓝[>] (0 : ℝ), 0 < ν)).exists
  refine ⟨fun v o u z => G v o (z + u • σ v o z), K, ν, hν0, hK, fun v o hc =>
    (h.contDiff v o hc).comp (contDiff_snd.add (contDiff_fst.smul
      ((hσs v o).comp contDiff_snd))), fun v o z => by simp,
    fun v o u z hz => by simp [hσoff v o z hz], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v o a v' o' a' hc hs hs' he u hu z hb
    have hb' : z ∈ octantBox N v' a' := mem_octantBox_iff.2 (he ▸ mem_octantBox_iff.1 hb)
    have hσeq : σ v o z = σ v' o' z := by
      by_cases hz : z ∈ K
      · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
        rw [hσat' v o y hy z hzy, hσat' v' o' y hy z hzy,
          (h.eq_of_cube hN hac hc hs hs' he (hsub y hy z hzy v a hb)).1]
      · rw [hσoff v o z hz, hσoff v' o' z hz]
    show G v o _ = G v' o' _
    rw [← hσeq]
    exact (h.eq_of_cube hN hac hc hs hs' he (hbox v o a z hb u hu)).1
  · intro v o hc u hu z hz
    obtain ⟨a, ha, hb⟩ := mem_iUnion₂.1 hz
    exact h.norm_eq_one v o hc _ (mem_biUnion ha (hbox v o a z hb u hu))
  · intro v o hc u hu z hz hne
    obtain ⟨a, ha, hb⟩ := mem_iUnion₂.1 hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (show z ∈ K from by_contra fun hz' =>
      hne (by simp [hσoff v o z hz']))
    by_cases h1 : G v o y = 1
    · exact (hslope v o a hc ha y hy z hzy hb h1 u hu).2.1
    · exact absurd (by simp [hσat' v o y hy z hzy, h1]) hne
  · intro v o u
    have : vertexPoint N v ∉ K := fun hz => by
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
      refine hnotK y hy _ hzy (normalCoord (rr y) v) ?_
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      cases rr y <;>
        simp [vertexPoint, Grid.Cubical.latticePoint, axisIndex, normalCoord] <;> field_simp
    simp [hσoff v o _ this]
  · intro v o hc u hu z hz h1
    by_cases hzK : z ∈ K
    swap
    · exact .inl ((hK.isClosed.isOpen_compl.eventually_mem hzK).mono fun z' hz' => by
        simp [hσoff v o z' hz'])
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hzK
    by_cases hy1 : G v o y = 1
    swap
    · exact .inl ((hσat v o y hy z hzy).mono fun z' hz' => by simp [hz', hy1])
    obtain ⟨a, ha, hb⟩ := mem_iUnion₂.1 hz
    refine .inr ⟨rr y, (hslope v o a hc ha y hy z hzy hb hy1 u hu).1, fun n => ?_, ?_⟩
    · linarith [(hWp y hy z (hTW y hy hzy)).2.1 n, hν y hy]
    by_cases hst : ∀ᶠ z' in 𝓝 y, z' ∈ sectorBox N L.sheets v o → G v o z' = G v o (pr y z')
    · refine .inl ((hσat v o y hy z hzy).mono fun z' hz' hz's => ?_)
      show G v o _ = _
      rw [hz', if_pos hy1]
      by_cases hT : z' ∈ T y
      · obtain ⟨a', ha', hb'⟩ := mem_iUnion₂.1 hz's
        obtain ⟨hmT, hmB⟩ := hmove y hy z' hT v a' hb' u hu
        have hby := hsub y hy z' hT v a' hb'
        obtain ⟨-, -, -, hp⟩ := hWp y hy _ (hTW y hy hmT)
        obtain ⟨-, -, -, hp'⟩ := hWp y hy _ (hTW y hy hT)
        rw [(hp v o a' hc ha' hby hy1).2.2 hst (mem_biUnion ha' hmB),
          (hp' v o a' hc ha' hby hy1).2.2 hst hz's]
        congr 1
        ext i
        by_cases hi : i = axisIndex (rr y) <;> simp [pr, axisProj_apply, hi]
      · simp [hχ0 y hy z' hT]
    refine .inr fun hv ho => ?_
    -- no two faces of different signs round the line
    have hbo : y ∈ octantBox N v o :=
      hsub y hy z hzy v o (hv ▸ ho ▸ mem_octantBox_octantOf z)
    have hsame : ∀ a₁ p₁ a₂ p₂, SameSector L.sheets v o a₁ → IsExposed L.sheets v a₁ p₁ →
        y ∈ faceBox N v a₁ p₁ → IsNegFace L.sheets L.neg v a₁ p₁ →
          SameSector L.sheets v o a₂ → IsExposed L.sheets v a₂ p₂ → y ∈ faceBox N v a₂ p₂ →
            IsNegFace L.sheets L.neg v a₂ p₂ := by
      intro a₁ p₁ a₂ p₂ hs₁ he₁ hy₁ hn₁ hs₂ he₂ hy₂
      by_contra hn₂
      obtain ⟨r, hr, hev⟩ := hstr v o (G v o) hc (h.contDiff v o hc).continuous (h.eqOn v o hc)
        a₁ p₁ a₂ p₂ hs₁ he₁ hn₁ hs₂ he₂ hn₂ y ⟨hy₁, hy₂⟩ hy1
      obtain rfl : r = rr y := by_contra fun hne => by
        obtain ⟨n, hn⟩ := hint y hy r hne
        exact hr n hn
      exact hst hev
    refine ⟨decide (∃ a₁ p₁, SameSector L.sheets v o a₁ ∧ IsExposed L.sheets v a₁ p₁ ∧
      y ∈ faceBox N v a₁ p₁ ∧ IsNegFace L.sheets L.neg v a₁ p₁), fun κ hκ o' p hs he hw hw' => ?_⟩
    rw [← hv] at hs he hw hw' ⊢
    rw [← ho] at hs
    have hfar : ∀ n : ℤ, κ / 4 ≤ |z (axisIndex (rr y)) * N - n| := fun n => by
      linarith [(hWp y hy z (hTW y hy hzy)).2.1 n, hν y hy, hκ.2]
    have hpr : p ≠ rr y := fun e => by
      have hlt := abs_sub_lt_of_octantWeight_pos hw hw'
      rw [magnified_sub, abs_div, abs_of_pos hκ.1, div_lt_iff₀ hκ.1, e] at hlt
      linarith [hfar (normalCoord (rr y) v)]
    have hyq : ∀ q, q ≠ rr y → y (axisIndex q) * N = normalCoord q v := fun q hq => by
      obtain ⟨n, hn⟩ := hint y hy q hq
      have h₁ : |z (axisIndex q) * N - normalCoord q v| ≤ 1 / 2 := by
        rw [hv]
        exact pointCoord_latticeCoords q z ▸ abs_sub_nearestVertex (latticeCoords N z) q
      have h₂ := abs_lt.1 (((hWp y hy z (hTW y hy hzy)).2.2.1 q).trans_le (min_le_left _ _))
      obtain ⟨h₁, h₁'⟩ := abs_le.1 h₁
      have e₁ : (n : ℝ) < normalCoord q v + 1 := by linarith
      have e₂ : (normalCoord q v : ℝ) < n + 1 := by linarith
      have e₁' : n < normalCoord q v + 1 := by exact_mod_cast e₁
      have e₂' : normalCoord q v < n + 1 := by exact_mod_cast e₂
      rw [hn, show n = normalCoord q v by omega]
    have hside : o'.side (rr y) = o.side (rr y) := by
      have h₁ := sideWeight_pos_iff.1 (octantWeight_pos_iff.1 hw (rr y))
      have h₂ := hfar (normalCoord (rr y) v)
      rw [magnified_sub] at h₁
      rw [ho, side_octantOf, ← hv]
      have hκ' := hκ.1
      rcases hbit : o'.side (rr y) <;>
        simp only [hbit, sideSgn, Bool.false_eq_true, if_false, if_true] at h₁
      · rw [eq_comm, decide_eq_false_iff_not]
        intro hle
        rw [abs_of_nonneg (by linarith)] at h₂
        have h₁' : (z (axisIndex (rr y)) * N - normalCoord (rr y) v) / κ < 1 / 4 := by linarith
        rw [div_lt_iff₀ hκ'] at h₁'
        linarith
      · rw [eq_comm, decide_eq_true_iff]
        by_contra hlt
        rw [not_le] at hlt
        rw [abs_of_neg (by linarith)] at h₂
        rw [one_mul, lt_div_iff₀ hκ'] at h₁
        linarith
    have hface : y ∈ faceBox N v o' p := by
      refine ⟨fun s => ?_, hyq p hpr⟩
      by_cases hs' : s = rr y
      · subst hs'
        rw [hside]
        exact hbo (rr y)
      · simp only [hyq s hs', sub_self]
        split_ifs <;> simp
    rw [decide_eq_true_iff]
    exact ⟨fun hn => ⟨o', p, hs, he, hface, hn⟩,
      fun ⟨a₁, p₁, hs₁, he₁, hy₁, hn₁⟩ => hsame a₁ p₁ o' p hs₁ he₁ hy₁ hn₁ hs he hface⟩
  · intro v o hc
    set f : Space → ℝ := fun z => (G v o (z + (1 : ℝ) • σ v o z)).im
    have hf : ContDiff ℝ ∞ f :=
      Complex.imCLM.contDiff.comp ((h.contDiff v o hc).comp (contDiff_id.add
          ((hσs v o).const_smul 1)))
    obtain ⟨c, hc0, hcle⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Y, G v o y = 1 → ∀ z ∈ T y,
        z ∈ sectorBox N L.sheets v o → c ≤ |fderiv ℝ f z (ev y)| := by
      have key : ∀ y ∈ Y, ∀ᶠ c in 𝓝[>] (0 : ℝ), G v o y = 1 → ∀ z ∈ T y,
          z ∈ sectorBox N L.sheets v o → c ≤ |fderiv ℝ f z (ev y)| := fun y hy => by
        have hcomp : IsCompact (T y ∩ sectorBox N L.sheets v o) :=
          (hTc y hy).inter_right (by
            exact (toFinite _).isClosed_biUnion fun b _ => isClosed_octantBox)
        rcases (T y ∩ sectorBox N L.sheets v o).eq_empty_or_nonempty with h0 | hne
        · exact Eventually.of_forall fun c _ z hz hzs =>
            absurd (show z ∈ T y ∩ sectorBox N L.sheets v o from ⟨hz, hzs⟩) (by simp [h0])
        by_cases h1 : G v o y = 1
        · obtain ⟨m, ⟨hm, hms⟩, hmin⟩ := hcomp.exists_isMinOn hne
            ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).abs.continuousOn
          obtain ⟨a, ha, hb⟩ := mem_iUnion₂.1 hms
          have hpos : 0 < |fderiv ℝ f m (ev y)| := abs_pos.2
            (hslope v o a hc ha y hy m hm hb h1 1 ⟨zero_le_one, le_rfl⟩).1
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hpos)]
            with c hcm _ z hz hzs using hcm.trans (hmin ⟨hz, hzs⟩)
        · exact Eventually.of_forall fun c h' => absurd h' h1
      obtain ⟨c, hc', hc0⟩ := (((Finset.eventually_all Y).2 key).and
        (self_mem_nhdsWithin : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c)).exists
      exact ⟨c, hc0, hc'⟩
    refine ⟨c, hc0, fun z hz => ?_⟩
    by_cases hzK : z ∈ K
    swap
    · exact .inl ((hK.isClosed.isOpen_compl.eventually_mem hzK).mono fun z' hz' => by
        simp [hσoff v o z' hz'])
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hzK
    by_cases hy1 : G v o y = 1
    swap
    · exact .inl ((hσat v o y hy z hzy).mono fun z' hz' => by simp [hz', hy1])
    obtain ⟨a, ha, hb⟩ := mem_iUnion₂.1 hz
    obtain ⟨-, -, hclose, hp⟩ := hWp y hy z (hTW y hy hzy)
    have hby := hsub y hy z hzy v a hb
    refine .inr ⟨rr y, y, hy1, mem_biUnion ha hby,
      (hslope v o a hc ha y hy z hzy hb hy1 1 ⟨zero_le_one, le_rfl⟩).2.2.le,
      (hp v o a hc ha hby hy1).1.2.le, hcle y hy hy1 z hzy hz, hnotK y hy z hzy,
      fun q => ⟨?_, hint y hy q⟩⟩
    rw [abs_sub_comm]
    exact ((hclose q).trans_le (min_le_right _ _)).le
  · intro v o o' p hc hs he z hz h1
    by_cases hzK : z ∈ K
    swap
    · have heq : (fun z' => (G v o (z' + (1 : ℝ) • σ v o z')).im) =ᶠ[𝓝 z]
          fun z' => (G v o z').im := (hK.isClosed.isOpen_compl.eventually_mem hzK).mono
        fun z' hz' => by simp [hσoff v o z' hz']
      simp only [hσoff v o z hzK, smul_zero, add_zero] at h1
      simp only [heq.fderiv_eq]
      exact h.face v o o' p hc hs he z hz h1
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hzK
    by_cases hy1 : G v o y = 1
    · refine ⟨ev y, ?_, (hslope v o o' hc hs y hy z hzy hz.1 hy1 1 ⟨zero_le_one, le_rfl⟩).1⟩
      have hne : p ≠ rr y := fun e => hnotK y hy z hzy (normalCoord p v) (e ▸ hz.2)
      simp [ev, axisIndex_injective.ne hne]
    · have heq : (fun z' => (G v o (z' + (1 : ℝ) • σ v o z')).im) =ᶠ[𝓝 z]
          fun z' => (G v o z').im := (hσat v o y hy z hzy).mono fun z' hz' => by simp [hz', hy1]
      simp only [hσat' v o y hy z hzy, hy1, if_false, smul_zero, add_zero] at h1
      simp only [heq.fderiv_eq]
      exact h.face v o o' p hc hs he z hz h1
  · intro v o o' p r hc hs he hrp z hz hline h1
    have hσ0 : σ v o z = 0 := by
      by_cases hzK : z ∈ K
      · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hzK
        have hr : rr y = r := by_contra fun hne => hnotK y hy z hzy _ (hline _ hne)
        rw [hσat' v o y hy z hzy]
        suffices pr y z - z = 0 by simp [this]
        ext i
        obtain ⟨q, rfl⟩ : ∃ q, axisIndex q = i := by
          fin_cases i
          exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
        by_cases hq : q = r
        · simp [pr, axisProj_apply, hr, hq]
        · obtain ⟨n, hn⟩ := hint y hy q (hr.symm ▸ hq)
          have h₂ := (hWp y hy z (hTW y hy hzy)).2.2.1 q
          rw [hline q hq, hn] at h₂
          obtain ⟨e₁, e₂⟩ := abs_lt.1 (h₂.trans_le (min_le_left _ _))
          have e₁' : (n : ℝ) < normalCoord q v + 1 := by linarith
          have e₂' : (normalCoord q v : ℝ) < n + 1 := by linarith
          have i₁ : n < normalCoord q v + 1 := by exact_mod_cast e₁'
          have i₂ : normalCoord q v < n + 1 := by exact_mod_cast e₂'
          have e : z (axisIndex q) * N = y (axisIndex q) * N := by
            rw [hline q hq, hn, show n = normalCoord q v by omega]
          simp [pr, axisProj_apply, hr, axisIndex_injective.ne hq,
            mul_right_cancel₀ (Nat.cast_ne_zero.2 hN.ne' : (N : ℝ) ≠ 0) e]
      · exact hσoff v o z hzK
    simp only [hσ0, smul_zero, add_zero] at h1
    have hzY : z ∈ Y := (hY z).2 ⟨r, v, o, o', p, hc, hs, he, hrp, hz, hline, h1⟩
    have hr : rr z = r := by_contra fun hne => hnint z hzY _ (hline _ hne)
    have hzT : z ∈ T z := mem_of_mem_nhds (hTn z hzY)
    refine ⟨hr ▸ (hslope v o o' hc hs z hzY z hzT hz.1 h1 1 ⟨zero_le_one, le_rfl⟩).1, ?_⟩
    -- straight where the cut-off is one
    have hev : ∀ᶠ z' in 𝓝 z,
        G v o (z' + (1 : ℝ) • σ v o z') = G v o (pr z z') := by
      filter_upwards [hσat v o z hzY z hzT, hχ1 z hzY] with z' e₁ e₂
      simp [e₁, h1, e₂]
    have hproj : Tendsto (pr z) (𝓝 z) (𝓝 z) := by
      simpa [pr, Detection.axisProj] using
        (contDiff_axisProj (y := z) (i := axisIndex (rr z))).continuous.tendsto z
    refine ⟨_, hev.and (hproj.eventually hev), fun z' hz' => ?_⟩
    show G v o (z' + (1 : ℝ) • σ v o z') = _
    rw [hz'.1, show z + (z' (axisIndex r) - z (axisIndex r)) •
      EuclideanSpace.single (axisIndex r) (1 : ℝ) = pr z z' by simp [pr, Detection.axisProj, hr]]
    exact (hz'.2.trans (congrArg (G v o) (by
      ext i
      by_cases hi : i = axisIndex (rr z) <;> simp [pr, axisProj_apply, hi]))).symm

end FloerLinks.Lattice

end
