/-
Lemmas only: where two signs are near, the smoothed sign grows along the levels of the side.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.CurveWindowExists
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Fine.SmoothedSign

/-!
# Tangents raising the smoothed sign

At a vertex where the signs come in two layers along an axis the set of cubes is a corner times
that axis, and there are at most two squares in each layer.  With `x`, `z` the shares on the two
axes of the corner and `l` that of the upper layer, the value is `x` or `x z` or one less it, and
the smoothed sign is linear in the signs of the two layers.  So either it grows along the axis, or
the two squares have different signs and it grows along the level in the plane of the corner.  In
both cases its ratio to the total weight does not fall.

## Main results

* `FloerLinks.Lattice.IsTwoSided.exists_tangent_raising_smoothedSign`
* `FloerLinks.Lattice.IsTwoSided.fderiv_axis_of_layers`
-/

noncomputable section

open Set Filter Topology Grid.Cubical
open FloerLinks.Detection (outerFaces mem_outerFaces)
open scoped ContDiff

namespace FloerLinks.Lattice

variable {n : ℕ} {Q : Finset Vertex} {σ : Square → Bool} {v : Vertex} {y : Space}
  {a b r : Plane}

/-- A share that is neither zero nor one is that of a point in the overlap. -/
theorem abs_lt_of_sideWeight_ne {up : Bool} {x : ℝ} (h₀ : sideWeight up x ≠ 0)
    (h₁ : sideWeight up x ≠ 1) : |x| < 1 / 4 := by
  refine abs_lt.2 ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
  · cases up <;> simp [sideWeight, step_of_le (show x ≤ -1 / 4 by linarith)] at h₀ h₁
  · cases up <;> simp [sideWeight, step_of_ge h] at h₀ h₁

/-- A share along a line in space. -/
theorem hasDerivAt_sideWeight_line (n : ℕ) (v : Vertex) (y w : Space) (q : Plane) (up : Bool) :
    HasDerivAt (fun s : ℝ => sideWeight up
        (pointCoord q (latticeCoords n (y + s • w)) - normalCoord q v))
      (sideSgn up * deriv step (pointCoord q (latticeCoords n y) - normalCoord q v) *
        (w (axisIndex q) * n)) 0 := by
  have hl : HasDerivAt (fun s : ℝ => pointCoord q (latticeCoords n (y + s • w)) -
      (normalCoord q v : ℝ)) (w (axisIndex q) * n) 0 := by
    have := ((((hasDerivAt_id' (0 : ℝ)).mul_const (w (axisIndex q))).const_add
      (y (axisIndex q))).mul_const (n : ℝ)).sub_const (normalCoord q v : ℝ)
    rw [one_mul] at this
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    cases q <;> simp [pointCoord, latticeCoords, axisIndex, PiLp.add_apply]
  have h := (hasDerivAt_sideWeight up _).comp (0 : ℝ) hl
  simp only [zero_smul, add_zero] at h
  exact h

/-- In the overlap the shares on the axes move at any rates. -/
theorem exists_vector_of_rates (hn : 0 < n) (v : Vertex) (y : Space) (up : Plane → Bool)
    (d : Plane → ℝ)
    (hd : ∀ q, d q ≠ 0 → |pointCoord q (latticeCoords n y) - normalCoord q v| < 1 / 4) :
    ∃ w : Space, (∀ q, d q = 0 → w (axisIndex q) = 0) ∧ ∀ q, sideSgn (up q) *
      deriv step (pointCoord q (latticeCoords n y) - normalCoord q v) * (w (axisIndex q) * n) =
        d q := by
  let f : Plane → ℝ := fun q => d q / (sideSgn (up q) *
    deriv step (pointCoord q (latticeCoords n y) - normalCoord q v) * n)
  have hw : ∀ q, (!₂[f .xz, f .yz, f .xy] : Space) (axisIndex q) = f q := fun q => by
    cases q <;> simp [axisIndex]
  refine ⟨_, fun q hq => by rw [hw]; simp [f, hq], fun q => ?_⟩
  rw [hw]
  rcases eq_or_ne (d q) 0 with h0 | h0
  · simp [f, h0]
  have hs : sideSgn (up q) ≠ 0 := by cases up q <;> simp [sideSgn]
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hd q h0)
  have hstep := (deriv_step_pos (by linarith) h₂).ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [f]
  field_simp

/-- The differential of a smooth function from a formula along a line. -/
theorem fderiv_apply_of_eventuallyEq {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfg : f =ᶠ[𝓝 y] g) {w : Space} {d : ℝ} (hg : HasDerivAt (fun s : ℝ => g (y + s • w)) d 0) :
    fderiv ℝ f y w = d := by
  have hline : Tendsto (fun s : ℝ => y + s • w) (𝓝 0) (𝓝 y) := by
    simpa using ((continuous_id.smul continuous_const).const_add y).tendsto (0 : ℝ)
  rw [← (hf.differentiable (by simp) y).lineDeriv_eq_fderiv, lineDeriv]
  exact (hg.congr_of_eventuallyEq (hline.eventually hfg)).deriv

/-- Octants by their sides on the axes in the other order. -/
theorem octantWith_comm (hab : a ≠ b) (α β γ : Bool) :
    octantWith b a β α γ = octantWith a b α β γ :=
  Octant.ext_side fun q => by
    rw [side_octantWith, side_octantWith]
    split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₂.symm.trans h₁) hab

/-- The other side on the first axis. -/
theorem octantWith_flip (hab : a ≠ b) (α β γ : Bool) :
    (octantWith a b α β γ).flip a = octantWith a b (!α) β γ :=
  Octant.ext_side fun q => by
    rcases eq_or_ne q a with rfl | hq
    · simp [side_octantWith]
    · rw [Octant.side_flip_of_ne _ hq]
      simp [side_octantWith, hq]

/-- The other side on the third axis. -/
theorem octantWith_flip_third (har : a ≠ r) (hbr : b ≠ r) (hab : a ≠ b) (α β γ : Bool) :
    (octantWith a b α β γ).flip r = octantWith a b α β (!γ) :=
  Octant.ext_side fun q => by
    rcases eq_or_eq_or_eq_of_ne hab har hbr q with rfl | rfl | rfl
    · rw [Octant.side_flip_of_ne _ har]
      simp [side_octantWith]
    · rw [Octant.side_flip_of_ne _ hbr]
      simp [side_octantWith]
    · simp [side_octantWith, har.symm, hbr.symm]

/-- A sum over the squares on one axis by the sides on the other two. -/
theorem sum_upper_eq (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r) (sA sB t : Bool)
    {G : Octant → ℝ} (hG : ∀ o : Octant, G (o.flip a) = G o) :
    ∑ o : Octant, (if o.side a = true then G o else 0) =
      G (octantWith a b sA sB t) + G (octantWith a b sA sB !t) +
        (G (octantWith a b sA (!sB) t) + G (octantWith a b sA (!sB) !t)) := by
  have hα : ∀ β γ, G (octantWith a b false β γ) = G (octantWith a b true β γ) := fun β γ => by
    rw [← hG (octantWith a b true β γ), octantWith_flip hab, Bool.not_true]
  rw [sum_octant hab har hbr]
  simp only [side_octantWith, Fintype.sum_bool, hα]
  cases sA <;> cases sB <;> cases t <;> simp [hα] <;> ring

/-- The sides of a nonconstant product with an axis form a quarter, a half or three quarters. -/
theorem IsTwoSided.exists_corner_axes (hQ : IsTwoSided Q) {o : Octant} {p : Plane}
    (hr : ∀ o p, IsExposed (↑(outerFaces Q) : Set Square) v o p → p ≠ r)
    (he : IsExposed (↑(outerFaces Q) : Set Square) v o p) :
    ∃ (a b : Plane) (sA sB str pol : Bool), a ≠ b ∧ a ≠ r ∧ b ≠ r ∧ ∀ o : Octant,
      (octantCube v o ∈ Q ↔ ((o.side a == sA) && (str || (o.side b == sB))) = pol) := by
  obtain ⟨b, hbp, hbr⟩ := exists_third (hr o p he)
  have hpr := hr o p he
  let M : Bool → Bool → Bool := fun α β => decide (octantCube v (octantWith p b α β true) ∈ Q)
  have hM : ∀ o : Octant, (octantCube v o ∈ Q ↔ M (o.side p) (o.side b) = true) := fun o => by
    have e := octantWith_side hbp.symm hpr hbr o
    simp only [M, decide_eq_true_eq]
    cases hs : o.side r <;> rw [hs] at e
    · have hn : ¬IsExposed (↑(outerFaces Q) : Set Square) v o r := fun h => hr o r h rfl
      rw [isExposed_outerFaces_iff, not_not] at hn
      rw [← hn, ← e, octantWith_flip_third hpr hbr hbp.symm, Bool.not_false]
      rw [e]
    · rw [e]
  have hnon : ¬∀ α β α' β', M α β = M α' β' := fun hc => by
    rw [isExposed_outerFaces_iff, hM, hM, hc _ _ (o.side p) (o.side b)] at he
    exact he Iff.rfl
  have hdiag : ∀ α β, M α β = true → M (!α) (!β) = true → M α (!β) = true ∨ M (!α) β = true := by
    intro α β h₁ h₂
    by_contra hn
    push Not at hn
    simp only [M, decide_eq_true_eq, ne_eq] at h₁ h₂ hn
    have hex₁ : IsExposed (↑(outerFaces Q) : Set Square) v (octantWith p b α β true) p := by
      rw [isExposed_outerFaces_iff, octantWith_flip hbp.symm]
      exact fun e => hn.2 (e.2 h₁)
    have hex₂ : IsExposed (↑(outerFaces Q) : Set Square) v (octantWith p b (!α) (!β) true) p := by
      rw [isExposed_outerFaces_iff, octantWith_flip hbp.symm, Bool.not_not]
      exact fun e => hn.1 (e.2 h₂)
    have := hQ.acute v _ _ p ((hQ.sameSector v _ _).2 (iff_of_true h₁ h₂)) hex₁ hex₂
    simp [side_octantWith] at this
  obtain ⟨shape, sA, sB, hs | hs⟩ := exists_shape M hnon hdiag
  · refine ⟨p, b, bif shape = .concave then !sA else sA, bif shape = .concave then !sB else sB,
      decide (shape = .straight), !decide (shape = .concave), hbp.symm, hpr, hbr, fun o => ?_⟩
    rw [hM, hs]
    cases shape <;> cases o.side p <;> cases o.side b <;> cases sA <;> cases sB <;>
      simp [CornerShape.contains]
  · refine ⟨b, p, bif shape = .concave then !sA else sA, bif shape = .concave then !sB else sB,
      decide (shape = .straight), !decide (shape = .concave), hbp, hbr, hpr, fun o => ?_⟩
    rw [hM, hs]
    cases shape <;> cases o.side p <;> cases o.side b <;> cases sA <;> cases sB <;>
      simp [CornerShape.contains]

section Corner

variable {sA sB str pol : Bool}

/-- **The smoothed sign at a corner.** -/
theorem smoothedSign_eq_corner (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r)
    (hC : ∀ o : Octant,
      (octantCube v o ∈ Q ↔ ((o.side a == sA) && (str || (o.side b == sB))) = pol))
    (σ : Square → Bool) (t : Bool) (hv : IsNear v (latticeCoords n y)) :
    smoothedSign n Q σ y =
      let x := sideWeight sA (pointCoord a (latticeCoords n y) - normalCoord a v)
      let z := sideWeight sB (pointCoord b (latticeCoords n y) - normalCoord b v)
      let l := sideWeight t (pointCoord r (latticeCoords n y) - normalCoord r v)
      let q := if str then a else b
      let β := if str then !sB else sB
      x * (1 - x) * z *
          (l * sideSgn (σ (octantFace v (octantWith a b sA sB t) a)) +
            (1 - l) * sideSgn (σ (octantFace v (octantWith a b sA sB !t) a))) +
        (if str then x * (1 - x) * (1 - z) else x * z * (1 - z)) *
          (l * sideSgn (σ (octantFace v (octantWith a b sA β t) q)) +
            (1 - l) * sideSgn (σ (octantFace v (octantWith a b sA β !t) q))) := by
  classical
  dsimp only
  set p := latticeCoords n y
  set E : Octant → Plane → Prop := fun o q => IsExposed (↑(outerFaces Q) : Set Square) v o q
  set G : Plane → Octant → ℝ := fun q o => if E o q then
    sideSgn (σ (octantFace v o q)) * faceWeight v o q p else 0
  have hG : ∀ q o, G q (o.flip q) = G q o := fun q o => by
    simp only [G, E, isExposed_flip_iff, octantFace_flip, ← squareWeight_octantFace hv,
      octantFace_flip]
  have hplanes : ∀ f : Plane → ℝ, ∑ q ∈ planes, f q = f a + f b + f r := fun f => by
    cases a <;> cases b <;> cases r <;> simp at hab har hbr <;> simp [planes] <;> ring
  have e : smoothedSign n Q σ y = ∑ q ∈ planes, ∑ o : Octant,
      if o.side q = true then G q o else 0 := by
    rw [smoothedSign_eq_sum hv]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun o _ => ?_
    simp only [G, E, p, squareWeight_octantFace hv, ite_and]
  have hr0 : ∀ o, G r o = 0 := fun o => if_neg fun he => by
    rw [show E o r = IsExposed _ v o r from rfl, isExposed_outerFaces_iff, hC, hC,
      Octant.side_flip_of_ne _ har, Octant.side_flip_of_ne _ hbr] at he
    exact he Iff.rfl
  have hEa : ∀ β' γ, E (octantWith a b sA β' γ) a ↔ (str = true ∨ β' = sB) := fun β' γ => by
    rw [show E _ a = IsExposed _ v _ a from rfl, isExposed_outerFaces_iff, octantWith_flip hab,
      hC, hC]
    simp only [side_octantWith, if_true, if_neg hab.symm]
    cases str <;> cases pol <;> cases sA <;> cases sB <;> cases β' <;> simp
  have hEb : ∀ α' γ, E (octantWith a b α' sB γ) b ↔ (str = false ∧ α' = sA) := fun α' γ => by
    rw [show E _ b = IsExposed _ v _ b from rfl, isExposed_outerFaces_iff, ← octantWith_comm hab,
      octantWith_flip hab.symm, octantWith_comm hab, hC, hC]
    simp only [side_octantWith, if_true, if_neg hab.symm]
    cases str <;> cases pol <;> cases sA <;> cases sB <;> cases α' <;> simp [hab]
  have hW : ∀ α' β' γ q', faceWeight v (octantWith a b α' β' γ) q' p =
      sideWeight α' (pointCoord a p - normalCoord a v) *
        sideWeight β' (pointCoord b p - normalCoord b v) *
        sideWeight γ (pointCoord r p - normalCoord r v) *
        sideWeight (!(octantWith a b α' β' γ).side q')
          (pointCoord q' p - normalCoord q' v) := fun α' β' γ q' => by
    rw [faceWeight, octantWeight_eq hab har hbr]
    simp only [side_octantWith, if_true, if_neg hab.symm, if_neg har.symm, if_neg hbr.symm]
  have hnot : ∀ (u : Bool) (X : ℝ), sideWeight (!u) X = 1 - sideWeight u X := fun u X => by
    linarith [sideWeight_add u X]
  rw [e, hplanes, sum_upper_eq hab har hbr sA sB t (hG a),
    sum_upper_eq hab.symm hbr har sB sA t (hG b)]
  simp only [hr0, ite_self, Finset.sum_const_zero, add_zero, octantWith_comm hab, G, hEa, hEb, hW,
    side_octantWith, if_true, if_neg hab.symm, hnot]
  cases str <;> simp <;> ring

/-- **The value at a corner.** -/
theorem sideValue_eq_corner (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r)
    (hC : ∀ o : Octant,
      (octantCube v o ∈ Q ↔ ((o.side a == sA) && (str || (o.side b == sB))) = pol))
    (hv : IsNear v (latticeCoords n y)) :
    sideValue n 1 Q y =
      let x := sideWeight sA (pointCoord a (latticeCoords n y) - normalCoord a v)
      let z := sideWeight sB (pointCoord b (latticeCoords n y) - normalCoord b v)
      let S := if str then x else x * z
      if pol then S else 1 - S := by
  dsimp only
  rw [sideValue_eq_sum one_pos le_rfl hv, magnified_one, Finset.sum_filter,
    sum_octant hab har hbr]
  simp only [hC, octantWeight_eq hab har hbr, side_octantWith, if_true, if_neg hab.symm,
    if_neg har.symm, if_neg hbr.symm, Fintype.sum_bool]
  cases str <;> cases pol <;> cases sA <;> cases sB <;> simp [sideWeight] <;> ring

/-- The total weight at a corner. -/
theorem smoothedSign_true_eq_corner (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r)
    (hC : ∀ o : Octant,
      (octantCube v o ∈ Q ↔ ((o.side a == sA) && (str || (o.side b == sB))) = pol))
    (hv : IsNear v (latticeCoords n y)) :
    smoothedSign n Q (fun _ => true) y =
      let x := sideWeight sA (pointCoord a (latticeCoords n y) - normalCoord a v)
      let z := sideWeight sB (pointCoord b (latticeCoords n y) - normalCoord b v)
      x * (1 - x) * z + if str then x * (1 - x) * (1 - z) else x * z * (1 - z) := by
  rw [smoothedSign_eq_corner hab har hbr hC (fun _ => true) true hv]
  simp [sideSgn]

end Corner

/-- **The slopes at a layered vertex** along any vector, by the shares and their rates. -/
theorem IsTwoSided.exists_layer_formulas (hQ : IsTwoSided Q) (hv : IsNear v (latticeCoords n y))
    {t : Bool} (hlay : ∀ o p, IsExposed (↑(outerFaces Q) : Set Square) v o p →
      p ≠ r ∧ IsExposed (↑(outerFaces Q) : Set Square) v (o.flip r) p ∧
        (o.side r = t → σ (octantFace v (o.flip r) p) = true → σ (octantFace v o p) = true))
    {o : Octant} {p : Plane} (he : IsExposed (↑(outerFaces Q) : Set Square) v o p) :
    ∃ (a b : Plane) (sA sB str : Bool) (c A₁ B₁ A₂ B₂ : ℝ), a ≠ b ∧ a ≠ r ∧ b ≠ r ∧
      (A₁ = 1 ∨ A₁ = -1) ∧ (B₁ = 1 ∨ B₁ = -1) ∧ (A₂ = 1 ∨ A₂ = -1) ∧ (B₂ = 1 ∨ B₂ = -1) ∧
      B₁ ≤ A₁ ∧ B₂ ≤ A₂ ∧
      let x := sideWeight sA (pointCoord a (latticeCoords n y) - normalCoord a v)
      let z := sideWeight sB (pointCoord b (latticeCoords n y) - normalCoord b v)
      let l := sideWeight t (pointCoord r (latticeCoords n y) - normalCoord r v)
      let W₁ := x * (1 - x) * z
      let W₂ := if str then x * (1 - x) * (1 - z) else x * z * (1 - z)
      smoothedSign n Q σ y = W₁ * (l * A₁ + (1 - l) * B₁) + W₂ * (l * A₂ + (1 - l) * B₂) ∧
      smoothedSign n Q (fun _ => true) y = W₁ + W₂ ∧
      ∀ w : Space,
        let d := fun (q : Plane) (up : Bool) => sideSgn up *
          deriv step (pointCoord q (latticeCoords n y) - normalCoord q v) * (w (axisIndex q) * n)
        let dW₁ := d a sA * (1 - 2 * x) * z + x * (1 - x) * d b sB
        let dW₂ := if str then d a sA * (1 - 2 * x) * (1 - z) - x * (1 - x) * d b sB
          else d a sA * z * (1 - z) + x * (1 - 2 * z) * d b sB
        fderiv ℝ (sideValue n 1 Q) y w =
            c * (if str then d a sA else d a sA * z + x * d b sB) ∧
          fderiv ℝ (smoothedSign n Q σ) y w =
            dW₁ * (l * A₁ + (1 - l) * B₁) + dW₂ * (l * A₂ + (1 - l) * B₂) +
              d r t * (W₁ * (A₁ - B₁) + W₂ * (A₂ - B₂)) ∧
          fderiv ℝ (smoothedSign n Q fun _ => true) y w = dW₁ + dW₂ := by
  obtain ⟨a, b, sA, sB, str, pol, hab, har, hbr, hC⟩ :=
    hQ.exists_corner_axes (fun o p h => (hlay o p h).1) he
  have hunit : ∀ u, sideSgn u = 1 ∨ sideSgn u = -1 := fun u => by cases u <;> simp [sideSgn]
  have hmono : ∀ β q, IsExposed (↑(outerFaces Q) : Set Square) v (octantWith a b sA β t) q →
      sideSgn (σ (octantFace v (octantWith a b sA β !t) q)) ≤
        sideSgn (σ (octantFace v (octantWith a b sA β t) q)) := fun β q hq => by
    obtain ⟨-, -, h⟩ := hlay _ q hq
    rw [octantWith_flip_third har hbr hab, side_octantWith, if_neg har.symm, if_neg hbr.symm] at h
    revert h
    cases σ (octantFace v (octantWith a b sA β !t) q) <;>
      cases σ (octantFace v (octantWith a b sA β t) q) <;> simp [sideSgn]
  refine ⟨a, b, sA, sB, str, if pol then 1 else -1, _, _, _, _, hab, har, hbr, hunit _, hunit _,
    hunit _, hunit _, hmono sB a ?_, hmono (if str then !sB else sB) (if str then a else b) ?_,
    smoothedSign_eq_corner hab har hbr hC σ t hv, smoothedSign_true_eq_corner hab har hbr hC hv,
    fun w => ?_⟩
  · rw [isExposed_outerFaces_iff, octantWith_flip hab, hC, hC]
    simp only [side_octantWith, if_true, if_neg hab.symm]
    cases str <;> cases pol <;> cases sA <;> cases sB <;> simp
  · cases str
    · rw [if_neg (by simp), if_neg (by simp), isExposed_outerFaces_iff, ← octantWith_comm hab,
        octantWith_flip hab.symm, octantWith_comm hab, hC, hC]
      simp only [side_octantWith, if_true, if_neg hab.symm]
      cases pol <;> cases sA <;> cases sB <;> simp [hab]
    · rw [if_pos rfl, if_pos rfl, isExposed_outerFaces_iff, octantWith_flip hab, hC, hC]
      simp only [side_octantWith, if_true, if_neg hab.symm]
      cases pol <;> cases sA <;> cases sB <;> simp
  intro d dW₁ dW₂
  have hnear := eventually_isNear_latticeCoords hv
  have hX := hasDerivAt_sideWeight_line n v y w a sA
  have hZ := hasDerivAt_sideWeight_line n v y w b sB
  have hL := hasDerivAt_sideWeight_line n v y w r t
  refine ⟨fderiv_apply_of_eventuallyEq (contDiff_sideValue one_pos le_rfl)
      (hnear.mono fun z hz => sideValue_eq_corner hab har hbr hC hz) ?_,
    fderiv_apply_of_eventuallyEq contDiff_smoothedSign
      (hnear.mono fun z hz => smoothedSign_eq_corner hab har hbr hC σ t hz) ?_,
    fderiv_apply_of_eventuallyEq contDiff_smoothedSign
      (hnear.mono fun z hz => smoothedSign_true_eq_corner hab har hbr hC hz) ?_⟩
  · cases str <;> cases pol <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact ((hX.fun_mul hZ).const_sub 1).congr_deriv (by simp [d])
    · exact (hX.fun_mul hZ).congr_deriv (by simp [d])
    · exact (hX.const_sub 1).congr_deriv (by simp [d])
    · exact hX.congr_deriv (by simp [d])
  all_goals
    have h₁ := (hX.fun_mul (hX.const_sub 1)).fun_mul hZ
    cases str <;> simp only [Bool.false_eq_true, if_false, if_true]
  · refine ((h₁.fun_mul ((hL.mul_const _).fun_add ((hL.const_sub 1).mul_const _))).fun_add
      (((hX.fun_mul hZ).fun_mul (hZ.const_sub 1)).fun_mul
        ((hL.mul_const _).fun_add ((hL.const_sub 1).mul_const _)))).congr_deriv ?_
    simp [d, dW₁, dW₂]; ring
  · refine ((h₁.fun_mul ((hL.mul_const _).fun_add ((hL.const_sub 1).mul_const _))).fun_add
      (((hX.fun_mul (hX.const_sub 1)).fun_mul (hZ.const_sub 1)).fun_mul
        ((hL.mul_const _).fun_add ((hL.const_sub 1).mul_const _)))).congr_deriv ?_
    simp [d, dW₁, dW₂]; ring
  · refine (h₁.fun_add ((hX.fun_mul hZ).fun_mul (hZ.const_sub 1))).congr_deriv ?_
    simp [d, dW₁, dW₂]; ring
  · refine (h₁.fun_add ((hX.fun_mul (hX.const_sub 1)).fun_mul (hZ.const_sub 1))).congr_deriv ?_
    simp [d, dW₁, dW₂]; ring

/-- **Along the axis of the layers** the value is constant and the smoothed sign does not fall
towards the upper layer. -/
theorem IsTwoSided.fderiv_axis_of_layers (hQ : IsTwoSided Q)
    (hv : IsNear v (latticeCoords n y))
    {t : Bool} (hlay : ∀ o p, IsExposed (↑(outerFaces Q) : Set Square) v o p →
      p ≠ r ∧ IsExposed (↑(outerFaces Q) : Set Square) v (o.flip r) p ∧
        (o.side r = t → σ (octantFace v (o.flip r) p) = true → σ (octantFace v o p) = true))
    {o : Octant} {p : Plane} (he : IsExposed (↑(outerFaces Q) : Set Square) v o p) :
    fderiv ℝ (sideValue n 1 Q) y (EuclideanSpace.single (axisIndex r) 1) = 0 ∧
      0 ≤ sideSgn t * fderiv ℝ (smoothedSign n Q σ) y (EuclideanSpace.single (axisIndex r) 1) := by
  obtain ⟨a, b, sA, sB, str, c, A₁, B₁, A₂, B₂, hab, har, hbr, -, -, -, -, h₁, h₂, -, -, hd⟩ :=
    hQ.exists_layer_formulas hv hlay he
  obtain ⟨hU, hT, -⟩ := hd (EuclideanSpace.single (axisIndex r) 1)
  beta_reduce at hU hT
  have hzero : ∀ q, q ≠ r → (EuclideanSpace.single (axisIndex r) (1 : ℝ) : Space) (axisIndex q)
      = 0 := fun q hq => by simp [axisIndex_injective.eq_iff, hq]
  refine ⟨by rw [hU, hzero a har, hzero b hbr]; simp, ?_⟩
  rw [hT, hzero a har, hzero b hbr]
  set x := sideWeight sA (pointCoord a (latticeCoords n y) - normalCoord a v)
  set z := sideWeight sB (pointCoord b (latticeCoords n y) - normalCoord b v)
  have hx : x ≤ 1 := by
    linarith [sideWeight_add sA (pointCoord a (latticeCoords n y) - normalCoord a v),
      sideWeight_nonneg (!sA) (pointCoord a (latticeCoords n y) - normalCoord a v)]
  have hz : z ≤ 1 := by
    linarith [sideWeight_add sB (pointCoord b (latticeCoords n y) - normalCoord b v),
      sideWeight_nonneg (!sB) (pointCoord b (latticeCoords n y) - normalCoord b v)]
  have hx₀ : 0 ≤ x := sideWeight_nonneg _ _
  have hz₀ : 0 ≤ z := sideWeight_nonneg _ _
  have hx₁ := sub_nonneg.2 hx
  have hz₁ := sub_nonneg.2 hz
  have hw : sideSgn t * sideSgn t = 1 := by cases t <;> simp [sideSgn]
  have key : 0 ≤ x * (1 - x) * z * (A₁ - B₁) +
      (if str then x * (1 - x) * (1 - z) else x * z * (1 - z)) * (A₂ - B₂) := by
    have hA₁ := sub_nonneg.2 h₁
    have hA₂ := sub_nonneg.2 h₂
    cases str <;> simp only [Bool.false_eq_true, if_false, if_true] <;> positivity
  have hd' : 0 ≤ deriv step (pointCoord r (latticeCoords n y) - normalCoord r v) * n :=
    mul_nonneg monotone_step.deriv_nonneg (Nat.cast_nonneg n)
  refine (mul_nonneg hd' key).trans_eq ?_
  simp only [PiLp.single_apply, if_true, mul_zero, zero_mul, add_zero, zero_add, sub_self, ite_self,
    one_mul]
  linear_combination -(deriv step (pointCoord r (latticeCoords n y) - normalCoord r v) * n *
    (x * (1 - x) * z * (A₁ - B₁) +
      (if str then x * (1 - x) * (1 - z) else x * z * (1 - z)) * (A₂ - B₂))) * hw

/-- **Where both signs are near** a vector of the overlap keeps the value, raises the smoothed
sign and does not lower its ratio to the total weight. -/
theorem IsTwoSided.exists_tangent_raising_smoothedSign (hQ : IsTwoSided Q) (hn : 0 < n)
    (hσ : IsLayeredSign Q σ)
    (hmix : |smoothedSign n Q σ y| < smoothedSign n Q (fun _ => true) y) :
    ∃ w : Space, (∀ q, ¬IsInOverlap n 1 y q → w (axisIndex q) = 0) ∧
      fderiv ℝ (sideValue n 1 Q) y w = 0 ∧ 0 < fderiv ℝ (smoothedSign n Q σ) y w ∧
      0 ≤ fderiv ℝ (smoothedSign n Q σ) y w * smoothedSign n Q (fun _ => true) y -
        smoothedSign n Q σ y * fderiv ℝ (smoothedSign n Q fun _ => true) y w := by
  classical
  set v := vertexNear n y
  have hv : IsNear v (latticeCoords n y) := isNear_nearestVertex _
  obtain ⟨o, p, he⟩ : ∃ o p, IsExposed (↑(outerFaces Q) : Set Square) v o p := by
    by_contra! hnone
    have h0 : ∀ σ' : Square → Bool, smoothedSign n Q σ' y = 0 := fun σ' => by
      rw [smoothedSign_eq_sum hv]
      simp [hnone]
    rw [h0, h0, abs_zero] at hmix
    exact lt_irrefl _ hmix
  rcases hσ v with hone | ⟨r, t, hlay⟩
  · exfalso
    have e := (smoothedSign_eq_iff (n := n) (Q := Q) (σ := σ) (y := y)
      (σ (octantFace v o p))).2 fun s hs hw => by
        obtain ⟨a, -, e⟩ := exists_octantFace_of_squareWeight_ne_zero hv hw.ne'
        rw [e]
        exact hone a o _ p (show octantFace v a s.plane ∈ (↑(outerFaces Q) : Set Square) from
          e ▸ hs) he
    rw [e, abs_mul, show |sideSgn (σ (octantFace v o p))| = 1 by
      cases σ (octantFace v o p) <;> simp [sideSgn], one_mul] at hmix
    linarith [le_abs_self (smoothedSign n Q (fun _ => true) y)]
  obtain ⟨a, b, sA, sB, str, c, A₁, B₁, A₂, B₂, hab, har, hbr, hA₁, hB₁, hA₂, hB₂, h₁, h₂, hTy,
    hEy, hd⟩ := hQ.exists_layer_formulas hv hlay he
  set x := sideWeight sA (pointCoord a (latticeCoords n y) - normalCoord a v) with hx
  set z := sideWeight sB (pointCoord b (latticeCoords n y) - normalCoord b v) with hz
  set l := sideWeight t (pointCoord r (latticeCoords n y) - normalCoord r v) with hl
  set W₁ := x * (1 - x) * z
  set W₂ := if str then x * (1 - x) * (1 - z) else x * z * (1 - z) with hW₂
  have hle : ∀ u T, sideWeight u T ≤ 1 := fun u T => by
    linarith [sideWeight_add u T, sideWeight_nonneg (!u) T]
  have hx₀ : 0 ≤ x := sideWeight_nonneg _ _
  have hz₀ : 0 ≤ z := sideWeight_nonneg _ _
  have hl₀ : 0 ≤ l := sideWeight_nonneg _ _
  have hx₁ : 0 ≤ 1 - x := sub_nonneg.2 (hle _ _)
  have hz₁ : 0 ≤ 1 - z := sub_nonneg.2 (hle _ _)
  have hl₁ : 0 ≤ 1 - l := sub_nonneg.2 (hle _ _)
  have hW₁' : 0 ≤ W₁ := by positivity
  have hW₂' : 0 ≤ W₂ := by rw [hW₂]; split_ifs <;> positivity
  set D := W₁ * (A₁ - B₁) + W₂ * (A₂ - B₂) with hD
  have hover : ∀ q, ¬IsInOverlap n 1 y q →
      ¬|pointCoord q (latticeCoords n y) - normalCoord q v| < 1 / 4 := fun q hq h => hq (by
    rw [IsInOverlap, magnified_one]; exact h)
  -- rates of the three shares
  let up : Plane → Bool := fun q => if q = a then sA else if q = b then sB else t
  by_cases hstrict : l ≠ 0 ∧ l ≠ 1 ∧ D ≠ 0
  · obtain ⟨hl0, hl1, hD0⟩ := hstrict
    obtain ⟨w, hw0, hw⟩ := exists_vector_of_rates hn v y up (fun q => if q = r then 1 else 0)
      fun q hq => by
        obtain rfl : q = r := by simpa using hq
        exact abs_lt_of_sideWeight_ne hl0 hl1
    obtain ⟨hU, hT, hE⟩ := hd w
    beta_reduce at hU hT hE
    have ea := hw a
    have eb := hw b
    have er := hw r
    simp only [up, if_true, if_neg hab.symm, if_neg har.symm, if_neg hbr.symm, if_neg har,
      if_neg hbr] at ea eb er
    rw [ea, eb] at hU
    rw [ea, eb, er] at hT
    rw [ea, eb] at hE
    have hDpos : 0 < D := lt_of_le_of_ne (by
      have := sub_nonneg.2 h₁
      have := sub_nonneg.2 h₂
      positivity) hD0.symm
    have hT' : fderiv ℝ (smoothedSign n Q σ) y w = D := by rw [hT]; simp [hD]
    refine ⟨w, fun q hq => hw0 q (if_neg fun e : q = r => hover q hq ?_), by rw [hU]; simp,
      by rw [hT']; exact hDpos, ?_⟩
    · subst e
      exact abs_lt_of_sideWeight_ne hl0 hl1
    · rw [hT', hE, hTy, hEy]
      simp only [zero_mul, mul_zero, add_zero, sub_zero, sub_self, ite_self, mul_zero]
      positivity
  -- otherwise each square has one sign
  set μ₁ := l * A₁ + (1 - l) * B₁
  set μ₂ := l * A₂ + (1 - l) * B₂
  have hlD : l = 0 ∨ l = 1 ∨ D = 0 := by tauto
  have hsign : ∀ (A B : ℝ), (A = 1 ∨ A = -1) → (B = 1 ∨ B = -1) →
      (D = 0 → A = B) → l * A + (1 - l) * B = 1 ∨ l * A + (1 - l) * B = -1 := by
    intro A B hA hB hAB
    rcases hlD with h | h | h
    · simpa [h] using hB
    · simpa [h] using hA
    · rw [hAB h]; ring_nf; exact hB
  have hDsum : D = 0 → W₁ * (A₁ - B₁) = 0 ∧ W₂ * (A₂ - B₂) = 0 := fun h =>
    (add_eq_zero_iff_of_nonneg (mul_nonneg hW₁' (sub_nonneg.2 h₁))
      (mul_nonneg hW₂' (sub_nonneg.2 h₂))).1 (hD ▸ h)
  have hTE : |W₁ * μ₁ + W₂ * μ₂| < W₁ + W₂ := by rw [← hTy, ← hEy]; exact hmix
  have hpair : ∀ W W' μ μ' : ℝ, 0 ≤ W' → W = 0 → (W' ≠ 0 → μ' = 1 ∨ μ' = -1) →
      W + W' ≤ |W * μ + W' * μ'| := fun W W' μ μ' h0 hW hμ => by
    subst hW
    rcases eq_or_ne W' 0 with e | e
    · simp [e]
    · rcases hμ e with e' | e' <;> simp [e', abs_of_nonneg h0]
  have hm₁ : W₁ ≠ 0 → μ₁ = 1 ∨ μ₁ = -1 := fun hW => hsign A₁ B₁ hA₁ hB₁ fun h =>
    sub_eq_zero.1 ((mul_eq_zero.1 (hDsum h).1).resolve_left hW)
  have hm₂ : W₂ ≠ 0 → μ₂ = 1 ∨ μ₂ = -1 := fun hW => hsign A₂ B₂ hA₂ hB₂ fun h =>
    sub_eq_zero.1 ((mul_eq_zero.1 (hDsum h).2).resolve_left hW)
  have hW₁0 : W₁ ≠ 0 := fun h => hTE.not_ge (hpair W₁ W₂ μ₁ μ₂ hW₂' h hm₂)
  have hW₂0 : W₂ ≠ 0 := fun h => hTE.not_ge (by
    rw [add_comm W₁, add_comm (W₁ * μ₁)]
    exact hpair W₂ W₁ μ₂ μ₁ hW₁' h hm₁)
  obtain ⟨ε, hε, e₁, e₂⟩ : ∃ ε, ε * ε = (1 : ℝ) ∧ μ₁ = ε ∧ μ₂ = -ε := by
    rcases hm₁ hW₁0 with e | e <;> rcases hm₂ hW₂0 with e' | e'
    · refine absurd hTE ?_
      rw [e, e', mul_one, mul_one, abs_of_nonneg (add_nonneg hW₁' hW₂')]
      exact lt_irrefl _
    · exact ⟨1, one_mul 1, e, e'⟩
    · exact ⟨-1, by norm_num, e, by rw [e']; norm_num⟩
    · refine absurd hTE ?_
      rw [e, e', ← add_mul, abs_mul, abs_of_nonneg (add_nonneg hW₁' hW₂'), abs_neg, abs_one,
        mul_one]
      exact lt_irrefl _
  obtain ⟨hx0, hx1, hz0, hz1⟩ : x ≠ 0 ∧ x ≠ 1 ∧ z ≠ 0 ∧ z ≠ 1 := by
    refine ⟨fun h => hW₁0 (by simp [W₁, h]), fun h => hW₁0 (by simp [W₁, h]),
      fun h => hW₁0 (by simp [W₁, h]), fun h => hW₂0 ?_⟩
    rw [hW₂, h]
    simp
  obtain ⟨w, hw0, hw⟩ := exists_vector_of_rates hn v y up
    (fun q => if q = a then (if str then 0 else -ε * x) else
      if q = b then (if str then ε else ε * z) else 0) fun q hq => by
      rcases eq_or_eq_or_eq_of_ne hab har hbr q with rfl | rfl | rfl
      · exact abs_lt_of_sideWeight_ne hx0 hx1
      · exact abs_lt_of_sideWeight_ne hz0 hz1
      · simp [har.symm, hbr.symm] at hq
  obtain ⟨hU, hT, hE⟩ := hd w
  beta_reduce at hU hT hE
  have ea := hw a
  have eb := hw b
  have er := hw r
  simp only [up, if_true, if_neg hab.symm, if_neg har.symm, if_neg hbr.symm] at ea eb er
  rw [ea, eb] at hU
  rw [ea, eb, er, e₁, e₂] at hT
  rw [ea, eb] at hE
  refine ⟨w, fun q hq => hw0 q ?_, ?_, ?_, ?_⟩
  · rcases eq_or_eq_or_eq_of_ne hab har hbr q with rfl | rfl | rfl
    · exact absurd (abs_lt_of_sideWeight_ne hx0 hx1) (hover _ hq)
    · exact absurd (abs_lt_of_sideWeight_ne hz0 hz1) (hover _ hq)
    · simp [har.symm, hbr.symm]
  · rw [hU]
    cases str
    · simp; ring_nf; simp
    · simp
  · have hxp : 0 < x := hx₀.lt_of_ne' hx0
    have hzp : 0 < z := hz₀.lt_of_ne' hz0
    have hxq : 0 < 1 - x := hx₁.lt_of_ne' (sub_ne_zero.2 hx1.symm)
    rw [hT]
    cases str <;> simp only [Bool.false_eq_true, if_false, if_true]
    · calc (0 : ℝ) < x * z * (x + z) := by positivity
        _ = _ := by linear_combination -(x * z * (x + z)) * hε
    · calc (0 : ℝ) < 2 * (x * (1 - x)) := by positivity
        _ = _ := by linear_combination -(2 * (x * (1 - x))) * hε
  · rw [hT, hE, hTy, hEy, e₁, e₂, hW₂]
    cases str <;> simp only [Bool.false_eq_true, if_false, if_true, W₁]
    · calc (0 : ℝ) ≤ 2 * (x * z) ^ 2 * (x * (1 - z) + z * (1 - x)) := by positivity
        _ = _ := by linear_combination -(2 * (x * z) ^ 2 * (x * (1 - z) + z * (1 - x))) * hε
    · calc (0 : ℝ) ≤ 2 * (x * (1 - x)) ^ 2 := by positivity
        _ = _ := by linear_combination -(2 * (x * (1 - x)) ^ 2) * hε

end FloerLinks.Lattice

end
