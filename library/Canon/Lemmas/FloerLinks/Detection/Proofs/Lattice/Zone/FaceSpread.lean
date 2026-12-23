/-
Lemmas only: entered subsquares spread over a face near each of its points.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.EnteredPoints
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.RimBox

/-!
# Spreading entered subsquares in a face

Near a point of a face where the map is not one, fine samplings put no cube in the slab, so the
subsquares are entered together.  At a zero the values grow along an axis of the face, so the
subsquares are entered from any one on the side from which the sheet is pushed: back along the
axis, across at the far end, where no cube is in the slab, and up again, where the colours only
move in the direction in which tongues pass.

## Main results

* `FloerLinks.Lattice.IsInsertable.exists_spread_off`
* `FloerLinks.Lattice.IsInsertable.exists_spread_rim`
-/

noncomputable section

open Set Filter Topology Metric Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open FloerLinks.Sampling (point tilt)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {ε κ : ℝ} {N : ℕ} {L : Layout}
  {c₀ C : Vertex} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}
  {G : ℝ × ℝ × ℝ → ℂ} {M : ℕ} {R δ : ℝ} {l : ℝ × (Fin 3 → ℝ)} {s f f' : Square} {up : Bool}
  {y z : ℝ × ℝ × ℝ}

/-- At the centre of a cube over a face the map is the extension to the cube of the face. -/
theorem IsCubeExtension.apply_centre (hM : 0 < M) (hG : IsCubeExtension N g (s.cubeOn up) G)
    (hf : IsSubsquare M s f) :
    g (centrePoint N M (f.cubeOn up)) = G (point (M : ℝ)⁻¹ (f.cubeOn up)) := by
  refine (hG.eqOn fun q => ?_).symm
  rw [← hf.coarseCube_cubeOn hM up]
  exact lt_pointCoord_point hM _ q

/-- The value of a subsquare, positive towards the side to which tongues pass. -/
def pushedValue (L : Layout) (s : Square) (up : Bool) (G : ℝ × ℝ × ℝ → ℂ)
    (l : ℝ × (Fin 3 → ℝ)) (x : ℝ × ℝ × ℝ) : ℝ :=
  L.sideFactor s up * ((G x).im + tilt l x)

/-- Where the map is away from one no cube is in the slab. -/
theorem IsGoodSampling.notMem_slab_of_far (h : IsGoodSampling N M L c₀ g R δ l)
    (hG : IsCubeExtension N g (s.cubeOn up) G) (hf : IsSubsquare M s f)
    (hfar : 2 * δ ≤ |(G (point (M : ℝ)⁻¹ (f.cubeOn up))).im| ∨
      (G (point (M : ℝ)⁻¹ (f.cubeOn up))).re ≤ 0) :
    f.cubeOn up ∉ slabCubes N M L c₀ g R δ l := by
  rw [mem_slabCubes h.pos]
  rintro ⟨-, hn, hv, hre⟩
  rw [sheetValue, hG.apply_centre h.pos hf] at hv
  rw [hG.apply_centre h.pos hf] at hre
  rcases hfar with hi | hr
  · have := h.tilt_le _ hn
    have := abs_sub_abs_le_abs_add (G (point (M : ℝ)⁻¹ (f.cubeOn up))).im
      (tilt l (point (M : ℝ)⁻¹ (f.cubeOn up)))
    have := abs_nonneg ((G (point (M : ℝ)⁻¹ (f.cubeOn up))).im +
      tilt l (point (M : ℝ)⁻¹ (f.cubeOn up)))
    linarith
  · exact hr.not_gt hre

/-- A neighbour is entered where tongues pass to it. -/
theorem IsEnteredAlways.next (hi : IsInsertable P φ ε N κ L c₀ e g)
    (hgood : IsGoodSampling N M L c₀ g R δ l) (hs : L.IsFaceOf c₀ s up)
    (hfg : IsNextSubsquare M s f f')
    (hcond :
      (f.cubeOn up ∈ slabCubes N M L c₀ g R δ l ↔ f'.cubeOn up ∈ slabCubes N M L c₀ g R δ l) ∨
      (f.cubeOn up ∉ slabCubes N M L c₀ g R δ l ∧ f'.cubeOn up ∈ slabCubes N M L c₀ g R δ l ∧
        sheetAbove N M g l (f.cubeOn up) = (L.neg s == up)) ∨
      (f.cubeOn up ∈ slabCubes N M L c₀ g R δ l ∧ f'.cubeOn up ∉ slabCubes N M L c₀ g R δ l ∧
        sheetAbove N M g l (f'.cubeOn up) = !(L.neg s == up)))
    (h : IsEnteredAlways N L c₀ g M R δ l f) : IsEnteredAlways N L c₀ g M R δ l f' := by
  intro K S next hS c₁ hK hat hcol hc₁
  have hM := hgood.pos
  refine (Layout.IsEnteredSquare.next_of_cond hM
    (fun c hc => (Layout.sameRegion_refined_iff hM).2
      (hc₁.symm.trans ((mem_slabCubes hM).1 hc).1))
    (show c₁ ∉ coarseCube M ⁻¹' K from fun h => hK (hat.regions _ _ hc₁.symm h))
    (hat.refine hi.regular hM (Layout.mem_refined hM) fun _ _ _ hsub => Layout.refined_keep hM hsub)
    hs.1 hfg ((Layout.sameRegion_refined_iff hM).2 (hc₁.symm.trans ?_)) hcond
    (h K S next hS c₁ hK hat hcol hc₁)).1
  rw [hfg.isSubsquare.1.coarseCube_cubeOn hM up]
  exact hs.2

/-- A neighbour is entered if its value is not smaller and close. -/
theorem IsEnteredAlways.next_of_le (hi : IsInsertable P φ ε N κ L c₀ e g)
    (hgood : IsGoodSampling N M L c₀ g R δ l) (hs : L.IsFaceOf c₀ s up)
    (hG : IsCubeExtension N g (s.cubeOn up) G) (hfg : IsNextSubsquare M s f f')
    (hR : ‖point (M : ℝ)⁻¹ (f.cubeOn up)‖ ≤ R) (hR' : ‖point (M : ℝ)⁻¹ (f'.cubeOn up)‖ ≤ R)
    (hre : 0 < (G (point (M : ℝ)⁻¹ (f.cubeOn up))).re)
    (hre' : 0 < (G (point (M : ℝ)⁻¹ (f'.cubeOn up))).re)
    (hle : pushedValue L s up G l (point (M : ℝ)⁻¹ (f.cubeOn up)) ≤
      pushedValue L s up G l (point (M : ℝ)⁻¹ (f'.cubeOn up)))
    (hlt : pushedValue L s up G l (point (M : ℝ)⁻¹ (f'.cubeOn up)) <
      pushedValue L s up G l (point (M : ℝ)⁻¹ (f.cubeOn up)) + 2 * δ)
    (h : IsEnteredAlways N L c₀ g M R δ l f) : IsEnteredAlways N L c₀ g M R δ l f' := by
  have hM := hgood.pos
  have mem : ∀ {b : Square}, IsSubsquare M s b → ‖point (M : ℝ)⁻¹ (b.cubeOn up)‖ ≤ R →
      0 < (G (point (M : ℝ)⁻¹ (b.cubeOn up))).re →
      (b.cubeOn up ∈ slabCubes N M L c₀ g R δ l ↔
        |pushedValue L s up G l (point (M : ℝ)⁻¹ (b.cubeOn up))| < δ) := fun hb hn hr => by
    rw [mem_slabCubes hM, IsSlabCube, sheetValue, hG.apply_centre hM hb,
      hb.coarseCube_cubeOn hM up, pushedValue, abs_mul, L.abs_sideFactor, one_mul]
    exact ⟨fun h => h.2.2.1, fun h => ⟨hs.2, hn, h, hr⟩⟩
  have m₁ := mem hfg.isSubsquare.1 hR hre
  have m₂ := mem hfg.isSubsquare.2 hR' hre'
  refine h.next hi hgood hs hfg ?_
  rw [sheetAbove, sheetAbove, sheetValue, sheetValue, hG.apply_centre hM hfg.isSubsquare.1,
    hG.apply_centre hM hfg.isSubsquare.2, m₁, m₂, abs_lt, abs_lt]
  unfold pushedValue at hle hlt ⊢
  generalize (G (point (M : ℝ)⁻¹ (f.cubeOn up))).im +
    tilt l (point (M : ℝ)⁻¹ (f.cubeOn up)) = a at hle hlt ⊢
  generalize (G (point (M : ℝ)⁻¹ (f'.cubeOn up))).im +
    tilt l (point (M : ℝ)⁻¹ (f'.cubeOn up)) = b at hle hlt ⊢
  unfold Layout.sideFactor at hle hlt ⊢
  by_cases hn : L.neg s = up
  · simp only [hn, beq_self_eq_true, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not,
      if_true] at hle hlt ⊢
    rcases le_or_gt (-1 * a) (-δ) with ha | ha <;> rcases le_or_gt (-1 * b) (-δ) with hb | hb <;>
      rcases lt_or_ge (-1 * a) δ with ha' | ha' <;> rcases lt_or_ge (-1 * b) δ with hb' | hb' <;>
      first
        | (left; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith)
        | (exact .inr (.inl ⟨fun h => by linarith [h.1, h.2], ⟨by linarith, by linarith⟩,
            by linarith⟩))
        | (exact .inr (.inr ⟨⟨by linarith, by linarith⟩, fun h => by linarith [h.1, h.2],
            by linarith⟩))
  · have hb₀ : (L.neg s == up) = false := beq_false_of_ne hn
    simp only [hn, hb₀, Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not,
      if_false] at hle hlt ⊢
    rcases le_or_gt (1 * a) (-δ) with ha | ha <;> rcases le_or_gt (1 * b) (-δ) with hb | hb <;>
      rcases lt_or_ge (1 * a) δ with ha' | ha' <;> rcases lt_or_ge (1 * b) δ with hb' | hb' <;>
      first
        | (left; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith)
        | (exact .inr (.inl ⟨fun h => by linarith [h.1, h.2], ⟨by linarith, by linarith⟩,
            by linarith⟩))
        | (exact .inr (.inr ⟨⟨by linarith, by linarith⟩, fun h => by linarith [h.1, h.2],
            by linarith⟩))

/-- Subsquares are entered together if no cube between them is in the slab. -/
theorem IsEnteredAlways.of_off (hi : IsInsertable P φ ε N κ L c₀ e g)
    (hgood : IsGoodSampling N M L c₀ g R δ l) (hs : L.IsFaceOf c₀ s up) (hf : IsSubsquare M s f)
    (hf' : IsSubsquare M s f')
    (hoff : ∀ a, IsSubsquare M s a → (∀ q, pointCoord q (point (M : ℝ)⁻¹ (a.cubeOn up)) ∈
      uIcc (pointCoord q (point (M : ℝ)⁻¹ (f.cubeOn up)))
        (pointCoord q (point (M : ℝ)⁻¹ (f'.cubeOn up)))) →
      a.cubeOn up ∉ slabCubes N M L c₀ g R δ l)
    (h : IsEnteredAlways N L c₀ g M R δ l f) : IsEnteredAlways N L c₀ g M R δ l f' :=
  walk_subsquares (s := s) hgood.pos hf hf'
    (fun a b hab ha hb _ hQ => hQ.next hi hgood hs hab (.inl
      (iff_of_false
        (hoff a hab.isSubsquare.1 fun q => centre_mem_uIcc hab.isSubsquare.1 hf hf' up (ha q))
        (hoff b hab.isSubsquare.2 fun q => centre_mem_uIcc hab.isSubsquare.2 hf hf' up (hb q))))) h

/-- In fine samplings an entered subsquare comes as close as wanted to the point. -/
def HasEnteredNear (N : ℕ) (L : Layout) (c₀ : Vertex) (g : Space → ℂ) (s : Square) (up : Bool)
    (z : ℝ × ℝ × ℝ) : Prop :=
  ∀ η > 0, HoldsForFineSamplings N L c₀ g fun M R δ l => ∃ f, IsSubsquare M s f ∧
    ‖point (M : ℝ)⁻¹ (f.cubeOn up) - z‖ ≤ η ∧ IsEnteredAlways N L c₀ g M R δ l f

/-- Fine samplings have large radius, small width, small slopes and fine mesh. -/
theorem holdsForFineSamplings_bounds (N : ℕ) (L : Layout) (c₀ : Vertex) (g : Space → ℂ) (r : ℝ)
    {d e' h : ℝ} (hd : 0 < d) (he : 0 < e') (hh : 0 < h) (Λ : ℝ) :
    HoldsForFineSamplings N L c₀ g fun M R δ l => r ≤ R ∧ 0 < δ ∧ δ < d ∧ (∀ m, |l.2 m| ≤ e') ∧
      (M : ℝ)⁻¹ ≤ h ∧ Λ * (M : ℝ)⁻¹ < δ ∧ IsGoodSampling N M L c₀ g R δ l := by
  refine ⟨r, fun R hR => ⟨d, hd, fun δ hδ => ⟨e', he, fun ε hε => ?_⟩⟩⟩
  have h₀ : ∀ᶠ M : ℕ in atTop, (M : ℝ)⁻¹ ≤ h ∧ Λ * (M : ℝ)⁻¹ < δ := by
    have h₁ := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine (h₁.eventually_le_const hh).and ?_
    exact (by simpa using h₁.const_mul Λ : Tendsto (fun M : ℕ => Λ * (M : ℝ)⁻¹) atTop (𝓝 0))
      |>.eventually_lt_const hδ.1
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 h₀
  exact ⟨M₀, fun M hM l _ h₂ hg => ⟨hR, hδ.1, hδ.2, fun m => (h₂ m).trans hε.2.le, (hM₀ M hM).1,
    (hM₀ M hM).2, hg⟩⟩

/-- An entered point has entered subsquares near it. -/
theorem hasEnteredNear_of_mem (hz : z ∈ s.carrier) (h : z ∈ enteredPoints N L c₀ g s up) :
    HasEnteredNear N L c₀ g s up z := by
  intro η hη
  obtain ⟨η₁, hη₁, hQ⟩ := h
  refine (hQ.and (holdsForFineSamplings_bounds N L c₀ g 0 one_pos one_pos
    (lt_min hη hη₁) 0)).mono fun M R δ l ⟨hQ, _, _, _, _, hh, _, hgood⟩ => ?_
  obtain ⟨f, hf, hd⟩ := exists_subsquare_near hgood.pos hz up
  have hd' : ‖point (M : ℝ)⁻¹ (f.cubeOn up) - z‖ ≤ (M : ℝ)⁻¹ := norm_sub_le_iff_inBox.2 hd
  exact ⟨f, hf, hd'.trans (hh.trans (min_le_left _ _)),
    hQ f hf (hd'.trans (hh.trans (min_le_right _ _)))⟩

/-- **Off the zeros** entered subsquares spread. -/
theorem IsInsertable.exists_spread_off (hi : IsInsertable P φ ε N κ L c₀ e g)
    (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G) (hy : y ∈ s.carrier)
    (h1 : G y ≠ 1) :
    ∃ η > 0, ∀ z, ‖z - y‖ < η → HasEnteredNear N L c₀ g s up z →
      y ∈ enteredPoints N L c₀ g s up := by
  have hn := hG.norm_eq_one hi hs.2 (mem_closedCube_of_mem_carrier hy up)
  obtain ⟨γ, hγ, hγy⟩ : ∃ γ > 0, γ < |(G y).im| ∨ (G y).re < 0 := by
    by_cases him : (G y).im = 0
    · refine ⟨1, one_pos, .inr (not_le.1 fun hre => h1 ?_)⟩
      have : (G y).re = 1 := by
        have h2 := Complex.sq_norm (G y)
        rw [hn, Complex.normSq_apply, him] at h2
        nlinarith
      exact Complex.ext this him
    · exact ⟨|(G y).im| / 2, half_pos (abs_pos.2 him), .inl (half_lt_self (abs_pos.2 him))⟩
  obtain ⟨η, hη, hball⟩ : ∃ η > 0, ∀ x, ‖x - y‖ ≤ η → γ < |(G x).im| ∨ (G x).re < 0 := by
    have hc := hG.contDiff.continuous
    have hop : IsOpen {x | γ < |(G x).im| ∨ (G x).re < 0} :=
      (isOpen_lt continuous_const ((Complex.continuous_im.comp hc).abs)).union
        (isOpen_lt (Complex.continuous_re.comp hc) continuous_const)
    obtain ⟨η, hη, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hop.mem_nhds hγy)
    exact ⟨η, hη, fun x hx => hsub (by rwa [mem_closedBall, dist_eq_norm])⟩
  refine ⟨η, hη, fun z hz hnear => ⟨η, hη, ((hnear (η - ‖z - y‖) (by linarith)).and
    (holdsForFineSamplings_bounds N L c₀ g 0 (half_pos hγ) one_pos one_pos 0)).mono
      fun M R δ l ⟨⟨f₀, hf₀, hd₀, hent⟩, _, _, hδ, _, _, _, hgood⟩ f hf hd =>
        hent.of_off hi hgood hs hf₀ hf fun a ha hbet => hgood.notMem_slab_of_far hG ha ?_⟩⟩
  have hbox : ‖point (M : ℝ)⁻¹ (a.cubeOn up) - y‖ ≤ η :=
    norm_sub_le_iff_inBox.2 (inBox_of_mem_uIcc hbet (norm_sub_le_iff_inBox.1 (by
      linarith [norm_sub_le_norm_sub_add_norm_sub (point (M : ℝ)⁻¹ (f₀.cubeOn up)) z y]))
      (norm_sub_le_iff_inBox.1 hd))
  exact (hball _ hbox).imp (fun h => by linarith) le_of_lt

/-- A step along an axis changes a tilt by its slope. -/
theorem tilt_add_smul_axisUnit (l : ℝ × (Fin 3 → ℝ)) (x : ℝ × ℝ × ℝ) (r : Plane) (t : ℝ) :
    tilt l (x + t • axisUnit r) = tilt l x + t * l.2 (Sampling.axisIndex r) := by
  cases r <;>
    simp [tilt, axisUnit, directionVec, Sampling.coords, Sampling.axisIndex, Fin.sum_univ_three] <;>
    ring

namespace IsRimBox

variable {k ρ c σ Λ η : ℝ} {r : Plane} (h : IsRimBox s k G y r ρ c σ Λ η)
include h

/-- In a column of the box some subsquare has its centre at the far end. -/
theorem exists_farSubsquare (hM : 0 < M) (hh : (M : ℝ)⁻¹ ≤ ρ / 4) {a : Square}
    (ha : IsSubsquare M s a) (hax : InBox y (rimWidths r ρ η) (point (M : ℝ)⁻¹ (a.cubeOn up))) :
    ∃ a', IsSubsquare M s a' ∧ InBox y (rimWidths r ρ η) (point (M : ℝ)⁻¹ (a'.cubeOn up)) ∧
      σ * (pointCoord r (point (M : ℝ)⁻¹ (a'.cubeOn up)) - pointCoord r y) ≤ -(ρ / 2) ∧
      ∀ q, q ≠ r → pointCoord q (point (M : ℝ)⁻¹ (a'.cubeOn up)) =
        pointCoord q (point (M : ℝ)⁻¹ (a.cubeOn up)) := by
  have hρ := h.length_pos
  set z := y + (-σ * (3 * ρ / 4)) • axisUnit r
  have hzr : pointCoord r z = pointCoord r y - σ * (3 * ρ / 4) := by
    rw [pointCoord_add_axisUnit, if_pos rfl]; ring
  have hb : normalCoord r s.base ≤ pointCoord r z ∧ pointCoord r z ≤ normalCoord r s.base + 1 := by
    rw [hzr]
    rcases h.sign with e | e <;> rw [e] <;> constructor <;> linarith [h.lo, h.hi]
  have hz : z ∈ s.carrier := add_axisUnit_mem_carrier h.mem (n := normalCoord r s.base)
    (by linarith [h.lo]) (by linarith [h.hi])
    (by linarith [pointCoord_add_axisUnit r r y (-σ * (3 * ρ / 4)), hb.1, hzr])
    (by linarith [pointCoord_add_axisUnit r r y (-σ * (3 * ρ / 4)), hb.2, hzr])
  obtain ⟨e₀, he₀, hde₀⟩ := exists_subsquare_near hM hz up
  obtain ⟨a', ha', hcoord⟩ := exists_subsquare_of_coords (s := s) hM
    (fun q => if q = r then normalCoord q e₀.base else normalCoord q a.base) fun q hq => by
      split_ifs
      exacts [he₀.coord_mem hM hq, ha.coord_mem hM hq]
  have hr' : pointCoord r (point (M : ℝ)⁻¹ (a'.cubeOn up)) =
      pointCoord r (point (M : ℝ)⁻¹ (e₀.cubeOn up)) := by
    rw [pointCoord_centre_subsquare ha', pointCoord_centre_subsquare he₀, if_neg h.ne_plane,
      if_neg h.ne_plane, hcoord r h.ne_plane, if_pos rfl]
  have hq' : ∀ q, q ≠ r → pointCoord q (point (M : ℝ)⁻¹ (a'.cubeOn up)) =
      pointCoord q (point (M : ℝ)⁻¹ (a.cubeOn up)) := fun q hqr => by
    rw [pointCoord_centre_subsquare ha', pointCoord_centre_subsquare ha]
    by_cases hq : q = s.plane
    · rw [if_pos hq, if_pos hq]
    · rw [if_neg hq, if_neg hq, hcoord q hq, if_neg hqr]
  have hd' := abs_le.1 (hde₀ r)
  rw [← hr', hzr] at hd'
  refine ⟨a', ha', fun q => ?_, ?_, hq'⟩
  · by_cases hqr : q = r
    · rw [hqr, rimWidths, if_pos rfl, abs_le]
      rcases h.sign with e | e <;> rw [e] at hd' <;> constructor <;> linarith
    · rw [hq' q hqr]; exact hax q
  · rcases h.sign with e | e <;> rw [e] at hd' ⊢ <;> linarith

variable (hi : IsInsertable P φ ε N κ L c₀ e g) (hgood : IsGoodSampling N M L c₀ g R δ l)
  (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G)

omit h in
include hgood hG in
/-- Where the pushed value is negative enough, no cube is in the slab. -/
theorem notMem_slab_of_neg (hk : |k| = 1) (hf : IsSubsquare M s f)
    (hv : k * (G (point (M : ℝ)⁻¹ (f.cubeOn up))).im ≤ -(2 * δ)) :
    f.cubeOn up ∉ slabCubes N M L c₀ g R δ l :=
  hgood.notMem_slab_of_far hG hf (.inl (((le_neg.1 hv).trans (neg_le_abs _)).trans_eq (by
    rw [abs_mul, hk, one_mul])))

include hi hgood hs hG in
/-- Back along the axis to the far end the subsquares are entered with the first. -/
theorem enteredAlways_back {a a' : Square} (ha : IsSubsquare M s a) (ha' : IsSubsquare M s a')
    (hax : InBox y (rimWidths r ρ η) (point (M : ℝ)⁻¹ (a.cubeOn up)))
    (ha'x : InBox y (rimWidths r ρ η) (point (M : ℝ)⁻¹ (a'.cubeOn up)))
    (hfar : σ * (pointCoord r (point (M : ℝ)⁻¹ (a'.cubeOn up)) - pointCoord r y) ≤ -(ρ / 2))
    (hcol : ∀ q, q ≠ r → pointCoord q (point (M : ℝ)⁻¹ (a'.cubeOn up)) =
      pointCoord q (point (M : ℝ)⁻¹ (a.cubeOn up)))
    (hneg : k * (G (point (M : ℝ)⁻¹ (a.cubeOn up))).im ≤ -(2 * δ))
    (hδ : 2 * δ ≤ 3 * c * ρ / 8) (hent : IsEnteredAlways N L c₀ g M R δ l a) :
    IsEnteredAlways N L c₀ g M R δ l a' := by
  refine hent.of_off hi hgood hs ha ha' fun b hb hbet =>
    notMem_slab_of_neg hgood hG h.abs_factor hb ?_
  have hbx := inBox_of_mem_uIcc hbet hax ha'x
  by_cases hbl : σ * (pointCoord r (point (M : ℝ)⁻¹ (b.cubeOn up)) - pointCoord r y) ≤ -(ρ / 2)
  · linarith [h.le_of_farEnd hbx hbl]
  have hsame : ∀ q, q ≠ r → pointCoord q (point (M : ℝ)⁻¹ (a.cubeOn up)) =
      pointCoord q (point (M : ℝ)⁻¹ (b.cubeOn up)) := fun q hq => by
    have := hbet q
    rw [hcol q hq, uIcc_self] at this
    exact (mem_singleton_iff.1 this).symm
  have e := eq_add_smul_axisUnit hsame
  have ht : 0 ≤ σ * (pointCoord r (point (M : ℝ)⁻¹ (a.cubeOn up)) -
      pointCoord r (point (M : ℝ)⁻¹ (b.cubeOn up))) := by
    rcases mem_uIcc.1 (hbet r) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases h.sign with e' | e' <;> rw [e'] at hbl hfar ⊢ <;> linarith
  have h₁ := h.grow _ _ (h.norm_sub_le hbx) (e ▸ h.norm_sub_le hax) ht
  rw [← e] at h₁
  linarith [mul_nonneg h.rate_pos.le ht]

include hi hgood hs hG in
/-- Across at the far end the subsquares are entered together. -/
theorem enteredAlways_across {a a' : Square} (ha : IsSubsquare M s a) (ha' : IsSubsquare M s a')
    (hax : InBox y (rimWidths r ρ η) (point (M : ℝ)⁻¹ (a.cubeOn up)))
    (ha'x : InBox y (rimWidths r ρ η) (point (M : ℝ)⁻¹ (a'.cubeOn up)))
    (hfar : σ * (pointCoord r (point (M : ℝ)⁻¹ (a.cubeOn up)) - pointCoord r y) ≤ -(ρ / 2))
    (hfar' : σ * (pointCoord r (point (M : ℝ)⁻¹ (a'.cubeOn up)) - pointCoord r y) ≤ -(ρ / 2))
    (hδ : 2 * δ ≤ 3 * c * ρ / 8) (hent : IsEnteredAlways N L c₀ g M R δ l a) :
    IsEnteredAlways N L c₀ g M R δ l a' := by
  refine hent.of_off hi hgood hs ha ha' fun b hb hbet =>
    notMem_slab_of_neg hgood hG h.abs_factor hb ?_
  refine le_trans (h.le_of_farEnd (inBox_of_mem_uIcc hbet hax ha'x) ?_) (neg_le_neg hδ)
  rcases mem_uIcc.1 (hbet r) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rcases h.sign with e' | e' <;> rw [e'] at hfar hfar' ⊢ <;> linarith

include hgood in
/-- One step along the axis changes the pushed value by less than twice the width of the slab. -/
theorem pushedValue_lt (hR : ∀ x, InBox y (rimWidths r ρ η) x → ‖x‖ ≤ R)
    (hΛ : Λ * (M : ℝ)⁻¹ < δ) {x x' : ℝ × ℝ × ℝ} (hx : InBox y (rimWidths r ρ η) x)
    (hx' : InBox y (rimWidths r ρ η) x') (hd : ‖x' - x‖ ≤ (M : ℝ)⁻¹) :
    k * ((G x').im + tilt l x') < k * ((G x).im + tilt l x) + 2 * δ := by
  have h₁ := h.lip x x' (h.norm_sub_le hx) (h.norm_sub_le hx')
  have h₂ := mul_le_mul_of_nonneg_left hd h.lip_pos.le
  have h₃ := hgood.tilt_le _ (hR _ hx)
  have h₄ := hgood.tilt_le _ (hR _ hx')
  have h₅ := abs_add_le ((G x').im - (G x).im) (tilt l x' - tilt l x)
  have h₆ := abs_sub (tilt l x') (tilt l x)
  have h₇ : k * ((G x').im + tilt l x') - k * ((G x).im + tilt l x) ≤
      |(G x').im - (G x).im + (tilt l x' - tilt l x)| := by
    rw [← mul_sub, add_sub_add_comm]
    exact (le_abs_self _).trans_eq (by rw [abs_mul, h.abs_factor, one_mul])
  linarith [abs_nonneg (tilt l x), abs_nonneg (tilt l x')]

/-- Along the axis the pushed values grow. -/
theorem pushedValue_le (hl : ∀ m, |l.2 m| ≤ c) {x x' : ℝ × ℝ × ℝ}
    (hx : InBox y (rimWidths r ρ η) x) (hx' : InBox y (rimWidths r ρ η) x') {t : ℝ}
    (e : x' = x + t • axisUnit r) (ht : 0 ≤ σ * t) :
    k * ((G x).im + tilt l x) ≤ k * ((G x').im + tilt l x') := by
  subst e
  have h₁ := h.grow x t (h.norm_sub_le hx) (h.norm_sub_le hx') ht
  have h₂ : -(c * (σ * t)) ≤ k * (t * l.2 (Sampling.axisIndex r)) := by
    have hσ1 : |σ| = 1 := by rcases h.sign with e | e <;> simp [e]
    have habs : |t| = σ * t := by rw [← abs_of_nonneg ht, abs_mul, hσ1, one_mul]
    refine le_trans ?_ (neg_abs_le _)
    rw [neg_le_neg_iff, abs_mul, h.abs_factor, one_mul, abs_mul, habs, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hl _) ht
  rw [tilt_add_smul_axisUnit]
  linarith

end IsRimBox

/-- A step moves a coordinate towards the end of the walk. -/
theorem mul_centre_sub_nonneg {σ : ℝ} {r : Plane} (hσ : σ = 1 ∨ σ = -1) (hr : r ≠ s.plane)
    (hM : 0 < M) {a b a₀ b₀ : Square} (ha : IsSubsquare M s a) (hb : IsSubsquare M s b)
    (ha₀ : IsSubsquare M s a₀) (hb₀ : IsSubsquare M s b₀)
    (hgap : 0 < σ * (pointCoord r (point (M : ℝ)⁻¹ (b₀.cubeOn up)) -
      pointCoord r (point (M : ℝ)⁻¹ (a₀.cubeOn up))))
    (hm : 0 ≤ (normalCoord r b₀.base - normalCoord r a₀.base) *
      (normalCoord r b.base - normalCoord r a.base)) :
    0 ≤ σ * (pointCoord r (point (M : ℝ)⁻¹ (b.cubeOn up)) -
      pointCoord r (point (M : ℝ)⁻¹ (a.cubeOn up))) := by
  have hm' : (0 : ℝ) ≤ ((normalCoord r b₀.base : ℝ) - normalCoord r a₀.base) *
      ((normalCoord r b.base : ℝ) - normalCoord r a.base) := by exact_mod_cast hm
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [pointCoord_centre_subsquare hb₀, pointCoord_centre_subsquare ha₀, if_neg hr, if_neg hr,
    ← sub_div, add_sub_add_right_eq_sub, ← mul_div_assoc, lt_div_iff₀ hM', zero_mul] at hgap
  rw [pointCoord_centre_subsquare hb, pointCoord_centre_subsquare ha, if_neg hr, if_neg hr,
    ← sub_div, add_sub_add_right_eq_sub, ← mul_div_assoc]
  refine div_nonneg ?_ hM'.le
  rcases hσ with e | e <;> rw [e] at hgap ⊢
  · rw [one_mul] at hgap ⊢
    exact nonneg_of_mul_nonneg_right hm' hgap
  · rw [neg_one_mul, neg_pos] at hgap
    rw [neg_one_mul, neg_nonneg]
    by_contra hcon
    exact absurd hm' (not_le.2 (mul_neg_of_neg_of_pos hgap (not_le.1 hcon)))

/-- **Up along the axis** the subsquares are entered from the far end, as the colours only move in
the direction in which tongues pass. -/
theorem IsRimBox.enteredAlways_up {ρ c σ Λ η : ℝ} {r : Plane}
    (h : IsRimBox s (L.sideFactor s up) G y r ρ c σ Λ η)
    (hi : IsInsertable P φ ε N κ L c₀ e g) (hgood : IsGoodSampling N M L c₀ g R δ l)
    (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G)
    (hR : ∀ x, InBox y (rimWidths r ρ η) x → ‖x‖ ≤ R) (hl : ∀ m, |l.2 m| ≤ c)
    (hΛ : Λ * (M : ℝ)⁻¹ < δ) {a₀ b₀ : Square} (ha₀ : IsSubsquare M s a₀)
    (hb₀ : IsSubsquare M s b₀)
    (hax : InBox y (rimWidths r ρ η) (point (M : ℝ)⁻¹ (a₀.cubeOn up)))
    (hbx : InBox y (rimWidths r ρ η) (point (M : ℝ)⁻¹ (b₀.cubeOn up)))
    (hgap : 0 < σ * (pointCoord r (point (M : ℝ)⁻¹ (b₀.cubeOn up)) -
      pointCoord r (point (M : ℝ)⁻¹ (a₀.cubeOn up))))
    (hcol : ∀ q, q ≠ r → pointCoord q (point (M : ℝ)⁻¹ (a₀.cubeOn up)) =
      pointCoord q (point (M : ℝ)⁻¹ (b₀.cubeOn up)))
    (hent : IsEnteredAlways N L c₀ g M R δ l a₀) : IsEnteredAlways N L c₀ g M R δ l b₀ := by
  refine walk_subsquares (s := s) hgood.pos ha₀ hb₀ (fun a b hab ha hb hmono hQ => ?_) hent
  have ha' := fun q => centre_mem_uIcc hab.isSubsquare.1 ha₀ hb₀ up (ha q)
  have hb' := fun q => centre_mem_uIcc hab.isSubsquare.2 ha₀ hb₀ up (hb q)
  have hax' := inBox_of_mem_uIcc ha' hax hbx
  have hbx' := inBox_of_mem_uIcc hb' hax hbx
  have hsame : ∀ q, q ≠ r → pointCoord q (point (M : ℝ)⁻¹ (b.cubeOn up)) =
      pointCoord q (point (M : ℝ)⁻¹ (a.cubeOn up)) := fun q hq => by
    have h₁ := ha' q
    have h₂ := hb' q
    rw [hcol q hq, uIcc_self, mem_singleton_iff] at h₁ h₂
    rw [h₁, h₂]
  exact hQ.next_of_le hi hgood hs hG hab (hR _ hax') (hR _ hbx')
    (h.re_pos _ (h.norm_sub_le hax')) (h.re_pos _ (h.norm_sub_le hbx'))
    (h.pushedValue_le hl hax' hbx' (eq_add_smul_axisUnit hsame)
      (mul_centre_sub_nonneg h.sign h.ne_plane hgood.pos hab.isSubsquare.1 hab.isSubsquare.2
        ha₀ hb₀ hgap (hmono r h.ne_plane)))
    (h.pushedValue_lt hgood hR hΛ hax' hbx' (hab.norm_centre_sub_le up))

/-- **At a zero** entered subsquares spread from the side from which the sheet is pushed, and
there are such points as near as wanted along the axis of the growth. -/
theorem IsInsertable.exists_spread_rim (hi : IsInsertable P φ ε N κ L c₀ e g)
    (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G) (hy : y ∈ s.carrier)
    (h1 : G y = 1) :
    ∃ η > 0, (∀ z, ‖z - y‖ < η → L.sideFactor s up * (G z).im < 0 →
        HasEnteredNear N L c₀ g s up z → y ∈ enteredPoints N L c₀ g s up) ∧
      ∃ r, r ≠ s.plane ∧ (normalCoord r s.base : ℝ) + η ≤ pointCoord r y ∧
        pointCoord r y + η ≤ normalCoord r s.base + 1 ∧
        ∀ η' > 0, ∃ t : ℝ, |t| < η' ∧ L.sideFactor s up * (G (y + t • axisUnit r)).im < 0 := by
  obtain ⟨r, ρ, c, σ, Λ, η, h⟩ := hi.exists_rimBox hs hG hy h1
  set k := L.sideFactor s up
  have hρ := h.length_pos
  refine ⟨η, h.width_pos, fun z hz hneg hnear => ⟨η, h.width_pos, ?_⟩, r, h.ne_plane,
    by linarith [h.lo, h.width_le], by linarith [h.hi, h.width_le], fun η' hη' => h.exists_neg hη'⟩
  set γ := -(k * (G z).im) / 2 with hγ
  have hγ0 : 0 < γ := by linarith
  have hc := h.rate_pos
  have hΛ := h.lip_pos
  refine ((hnear (min (η - ‖z - y‖) (γ / Λ)) (lt_min (by linarith) (div_pos hγ0 hΛ))).and
    (holdsForFineSamplings_bounds N L c₀ g (‖y‖ + 1)
      (d := min γ (3 * c * ρ / 8) / 2) (by positivity) hc (h := ρ / 4) (by positivity) Λ)).mono ?_
  rintro M R δ l ⟨⟨f₀, hf₀, hd₀, hent⟩, hR, hδ0, hδ, hl, hh, hΛh, hgood⟩ f hf hd
  have hδγ : 2 * δ ≤ γ ∧ 2 * δ ≤ 3 * c * ρ / 8 :=
    ⟨by linarith [min_le_left γ (3 * c * ρ / 8)], by linarith [min_le_right γ (3 * c * ρ / 8)]⟩
  have hnR : ∀ x, InBox y (rimWidths r ρ η) x → ‖x‖ ≤ R := fun x hx => by
    linarith [h.norm_sub_le hx, norm_le_norm_add_norm_sub' x y, h.le_one]
  have hx₀ : ‖point (M : ℝ)⁻¹ (f₀.cubeOn up) - y‖ ≤ η := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (point (M : ℝ)⁻¹ (f₀.cubeOn up)) z y,
      hd₀.trans (min_le_left _ _)]
  have hlow₀ : k * (G (point (M : ℝ)⁻¹ (f₀.cubeOn up))).im ≤ -(2 * δ) := by
    have h₁ := h.lip z _ (by linarith [h.width_le]) (h.norm_sub_le (h.inBox hx₀))
    have h₂ : Λ * ‖point (M : ℝ)⁻¹ (f₀.cubeOn up) - z‖ ≤ γ := by
      rw [mul_comm, ← le_div_iff₀ hΛ]
      exact hd₀.trans (min_le_right _ _)
    have h₃ := (le_abs_self (k * ((G (point (M : ℝ)⁻¹ (f₀.cubeOn up))).im - (G z).im))).trans_eq
      (by rw [abs_mul, h.abs_factor, one_mul])
    linarith
  obtain ⟨f₁, hf₁, hx₁, hr₁, hq₁⟩ := h.exists_farSubsquare hgood.pos hh hf₀ (h.inBox hx₀)
  obtain ⟨g₁, hg₁, hy₁, hr₁', hq₁'⟩ := h.exists_farSubsquare hgood.pos hh hf (h.inBox hd)
  refine h.enteredAlways_up hi hgood hs hG hnR hl hΛh hg₁ hf hy₁ (h.inBox hd) ?_ hq₁'
    (h.enteredAlways_across hi hgood hs hG hf₁ hg₁ hx₁ hy₁ hr₁ hr₁' hδγ.2
      (h.enteredAlways_back hi hgood hs hG hf₀ hf₁ (h.inBox hx₀) hx₁ hr₁ hq₁ hlow₀ hδγ.2 hent))
  have hdy := abs_le.1 (norm_sub_le_iff_inBox.1 hd r)
  rcases h.sign with e' | e' <;> rw [e'] at hr₁' ⊢ <;> linarith [h.width_le]

end FloerLinks.Lattice

end
