/-
Nice representations from nice structures.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.NiceAdmissible
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Shrunk
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.Proofs.Existence
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Data
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.LoopCode

/-!
# Nice representations

With the ends in the diagonal directions, the chart at the puncture of the code of a nice diagram
may be taken to be that of the diagram, turned by an eighth of a turn: the two charts agree on the
half axes and have the same corners.  After shrinking the chart, this code of a nice diagram
representing a manifold is a nice representation.

## Main results

* `FloerTheory.BorderedUniqueness.isBorderedCodeAt_update_chart`: changing the chart at the extra
  point of a code.
* `FloerTheory.BorderedUniqueness.represents_shrinkTo`: representations keep under shrinking.
* `FloerTheory.BorderedUniqueness.exists_niceRepresentation`: the representation.
-/

open Set Filter Topology Metric HeegaardFloer BorderedFloer BorderedFloer.Gluing
open BorderedFloer.AnalyticDiagramTest (torusCircle directions rotation norm_rotation)
open FloerAnalysis FloerAnalysis.Cells
open scoped Real Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- **Changing the chart at the extra point** to one with the same half axes, axes and corners
and the same orientation keeps a code. -/
theorem isBorderedCodeAt_update_chart {S : Type*} [TopologicalSpace S] {g m : ℕ}
    {a : Fin g → Circle → S} {b : Fin (g + 1) → Circle → S} {l : Fin 2 → Circle → S}
    {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
    {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → S}
    {c : Fin m → OpenPartialHomeomorph (univ : Set S) ℂ} {w : S}
    (h : IsBorderedCodeAt univ a b l p₀ edge low up P pt c w)
    {d : OpenPartialHomeomorph (univ : Set S) ℂ} (htgt : d.target = ball 0 1)
    (hzero : ((d.symm 0 : (univ : Set S)) : S) = pt p₀)
    (haxes : ∀ z ∈ ball (0 : ℂ) 1, ∃ z' ∈ ball (0 : ℂ) 1, d.symm z = (c p₀).symm z' ∧
      (z'.im = 0 ↔ z.im = 0) ∧ (z'.re = 0 ↔ z.re = 0))
    (hray : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ j : ZMod 4,
      d.symm ((r : ℂ) * Complex.I ^ j.val) = (c p₀).symm ((r : ℂ) * Complex.I ^ j.val))
    (hcorner : ∀ j, cornerSet d j = cornerSet (c p₀) j)
    (hjoin : LSP.JoinedDiscs (fun z => ((d.symm z : (univ : Set S)) : S))
      fun z => (((c p₀).symm z : (univ : Set S)) : S)) :
    IsBorderedCodeAt univ a b l p₀ edge low up P pt (Function.update c p₀ d) w := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hc : ∀ p j, cornerSet (Function.update c p₀ d p) j = cornerSet (c p) j := fun p j => by
    rcases eq_or_ne p p₀ with rfl | hp
    · rw [Function.update_self, hcorner]
    · rw [Function.update_of_ne hp]
  have hr : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ p (j : ZMod 4),
      (Function.update c p₀ d p).symm ((r : ℂ) * Complex.I ^ j.val) =
        (c p).symm ((r : ℂ) * Complex.I ^ j.val) := fun r hr p j => by
    rcases eq_or_ne p p₀ with rfl | hp
    · rw [Function.update_self, hray r hr]
    · rw [Function.update_of_ne hp]
  have hj : ∀ p q, LSP.JoinedDiscs
      (fun z => (((Function.update c p₀ d p).symm z : (univ : Set S)) : S))
      fun z => (((Function.update c p₀ d q).symm z : (univ : Set S)) : S) := by
    have hold : ∀ p q, LSP.JoinedDiscs (fun z => (((c p).symm z : (univ : Set S)) : S))
        fun z => (((c q).symm z : (univ : Set S)) : S) := fun p q => by
      obtain ⟨H, hH, hi, he⟩ := h5 p q
      exact ⟨H, hH, fun t ht => (hi t ht).1, he⟩
    have hnew : ∀ p, LSP.JoinedDiscs
        (fun z => (((Function.update c p₀ d p).symm z : (univ : Set S)) : S))
        fun z => (((c p).symm z : (univ : Set S)) : S) := fun p => by
      rcases eq_or_ne p p₀ with rfl | hp
      · rw [Function.update_self]
        exact hjoin
      · rw [Function.update_of_ne hp]
        exact hold p p
    exact fun p q => ((hnew p).trans (hold p q)).trans (hnew q).symm
  refine ⟨h1, h2, fun p => ?_, ?_, fun p q => ?_, fun e => ?_, by rw [hc]; exact h7,
    fun e => by rw [hc]; exact h8 e⟩
  · rcases eq_or_ne p p₀ with rfl | hp
    · rw [Function.update_self]
      refine ⟨htgt, hzero, fun z hz => ?_⟩
      obtain ⟨z', hz', he, him, hre⟩ := haxes z hz
      have h := (h3 p).2.2 z' hz'
      rwa [← he, him, hre] at h
    · rw [Function.update_of_ne hp]
      exact h3 p
  · obtain ⟨ε, hε, hεt⟩ := h4
    refine ⟨ε, hε, fun t ht => ?_⟩
    obtain ⟨⟨r, hr₀, e₀⟩, r', hr₁, e₁⟩ := hεt t ht
    refine ⟨⟨r, hr₀, e₀.trans ?_⟩, r', hr₁, e₁.trans ?_⟩
    · simpa using congrArg Subtype.val (hr r hr₀ p₀ 0).symm
    · simpa [show (1 : ZMod 4).val = 1 from rfl] using congrArg Subtype.val (hr r' hr₁ p₀ 1).symm
  · obtain ⟨H, hH, hi, he⟩ := hj p q
    exact ⟨H, hH, fun t ht => ⟨hi t ht, fun _ _ => mem_univ _⟩, he⟩
  · obtain ⟨he, hne, H, hH, h00, h10, hmid, ⟨ε, hε, hεt⟩, ⟨δ, hδ, hδt⟩, hstrip⟩ := h6 e
    refine ⟨he, hne, H, hH, h00, h10, hmid, ⟨ε, hε, fun t ht => ?_⟩, ⟨δ, hδ, fun t ht => ?_⟩,
      fun s hs => ?_⟩
    · obtain ⟨r, hr₀, e₀⟩ := hεt t ht
      exact ⟨r, hr₀, by rw [hr r hr₀]; exact e₀⟩
    · obtain ⟨r, hr₀, e₀⟩ := hδt t ht
      exact ⟨r, hr₀, by rw [hr r hr₀]; exact e₀⟩
    · rw [hc, hc]
      exact hstrip s hs

namespace NiceCode

variable {H : AnalyticBorderedDiagram torusCircle}

/-- A point of the disc is on a half axis or in a quarter. -/
theorem exists_dir_or_mem_sector {z : ℂ} (hz : ‖z‖ < 1) :
    (∃ j, z = (‖z‖ : ℂ) * dir j) ∨ ∃ j, z ∈ sector j := by
  by_cases h : z.im ≠ 0 ∧ z.re ≠ 0
  · exact Or.inr (Manifold3.exists_mem_sector hz h.2 h.1)
  left
  obtain ⟨x, y⟩ := z
  rcases not_and_or.1 h with h | h <;> simp only [not_not] at h <;> subst h
  · rcases le_total 0 x with hx | hx
    · refine ⟨0, ?_⟩
      rw [show (⟨x, 0⟩ : ℂ) = (x : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg hx]
      simp [dir]
    · refine ⟨2, ?_⟩
      rw [show (⟨x, 0⟩ : ℂ) = (x : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonpos hx]
      simp [dir, show (2 : ZMod 4).val = 2 from rfl]
  · have e : (⟨0, y⟩ : ℂ) = (y : ℂ) * Complex.I := Complex.ext (by simp) (by simp)
    rcases le_total 0 y with hy | hy
    · refine ⟨1, ?_⟩
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy, Complex.norm_I, mul_one]
      simp [dir, show (1 : ZMod 4).val = 1 from rfl]
    · refine ⟨3, ?_⟩
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonpos hy, Complex.norm_I, mul_one]
      simp [dir, show (3 : ZMod 4).val = 3 from rfl, pow_succ]

/-- The turn in polar coordinates. -/
theorem rotation_polar (r φ : ℝ) : rotation (polar r φ) = polar r (φ - π / 4) := by
  change Complex.exp ((-(π / 4) : ℝ) * Complex.I) * _ = _
  simp only [polar, sub_eq_add_neg, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

/-- With diagonal directions the quarter turns go to the diagonals. -/
theorem angleMap_int (ha : H.angle = directions) (i : ℤ) :
    angleMap H (i * (π / 2)) = i * (π / 2) - π / 4 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, i = ((i : ZMod 4).val : ℤ) + 4 * k :=
    ⟨i / 4, by rw [ZMod.val_intCast]; omega⟩
  have hv : ∀ n : ℕ, n < 4 → endAngle H n = n * (π / 2) - π / 4 := fun n hn => by
    interval_cases n <;> simp [endAngle, ha, directions] <;> ring
  have e : (i : ℝ) * (π / 2) = ((i : ZMod 4).val : ℝ) * (π / 2) + k * (2 * π) := by
    conv_lhs => rw [hk]
    push_cast
    ring
  rw [e, (angleMap_equivariant H).add_int, angleMap_quarter H (ZMod.val_lt _).le,
    hv _ (ZMod.val_lt _)]
  ring

/-- With diagonal directions the chart of the diagram, turned, has the half axes of the chart at
the puncture. -/
theorem punctureChart_symm_eq_rotation (ha : H.angle = directions) {r : ℝ} (hr : 0 ≤ r)
    (j : ZMod 4) :
    (punctureChart H).symm ((r : ℂ) * dir j) = H.endChart.symm (rotation ((r : ℂ) * dir j)) := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective j
  have h : (r : ℂ) * dir (i : ZMod 4) = polar r (i * (π / 2)) := by simp [dir_eq_polar, polar]
  rw [punctureChart_symm, h, endMap_polar H hr, rotation_polar, angleMap_int ha]

/-- With diagonal directions the chart of the diagram, turned, has the corners at the puncture. -/
theorem image_rotation_sector (ha : H.angle = directions) (j : ZMod 4) :
    (fun z => H.endChart.symm (rotation z)) '' sector j =
      (punctureChart H).symm '' sector j := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective j
  ext x
  rw [mem_punctureCorner_iff, angleMap_int ha,
    show ((i : ℝ) + 1) * (π / 2) = ((i + 1 : ℤ) : ℝ) * (π / 2) by push_cast; ring, angleMap_int ha]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, hr, φ, hφ, rfl⟩ := exists_polar_of_mem_sector hz
    refine ⟨r, hr, φ - π / 4, ⟨by linarith [hφ.1], ?_⟩, congrArg _ (rotation_polar r φ)⟩
    push_cast
    linarith [hφ.2]
  · rintro ⟨r, hr, φ, hφ, rfl⟩
    refine ⟨polar r (φ + π / 4), polar_mem_sector hr ⟨by linarith [hφ.1], ?_⟩,
      by simp [rotation_polar]⟩
    have := hφ.2
    push_cast at this
    linarith

end NiceCode

open NiceCode in
/-- **A nice diagram with diagonal directions has a nice code whose chart at the puncture is that
of the diagram, turned.** -/
theorem exists_turned_code (H : AnalyticBorderedDiagram torusCircle) (ha : H.angle = directions)
    (hnice : Gluing.IsNiceBordered H) {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) :
    ∃ (m : ℕ) (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
      (low : Fin m → Fin H.alphaCount ⊕ Fin 2) (up : Fin m → Fin (H.alphaCount + 1))
      (P : Finset (Fin m × ZMod 4)) (pt : Fin m → H.Surface)
      (c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ) (w : H.Surface),
      IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w ∧
        HasSmallFaces p₀ edge P ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          (((c p₀).symm z : (univ : Set H.Surface)) : H.Surface) =
            H.endChart.symm (rotation z) := by
  classical
  obtain ⟨Q, hQ⟩ := exists_auxPair H
  have := finite_alphaBeta hQ
  let e := (Finite.equivFin (Option ↥(H.alphaSet ∩ H.betaSet))).symm
  let σ := e.prodCongr (Equiv.refl (ZMod 4))
  have hedge : ∀ d, σ ((σ.symm ∘ codeEdge hQ ∘ σ) d) = codeEdge hQ (σ d) := fun d =>
    σ.apply_symm_apply _
  let P₀ := Finset.univ.filter fun d : Fin (Nat.card (Option ↥(H.alphaSet ∩ H.betaSet))) × ZMod 4 =>
    codeCorner hQ (e d.1, d.2) ⊆
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (H.endChart.symm (1 / 2 : ℝ))
  have hP₀ : ∀ d, d ∈ P₀ ↔ codeCorner hQ (e d.1, d.2) ⊆
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (H.endChart.symm (1 / 2 : ℝ)) :=
    fun d => by simp [P₀]
  have hcode := isBorderedCodeAt_codeChart hQ hγ e hedge hP₀
  have hp : ∀ z, (((CornerChart.onUniv (codeChart hQ (e (e.symm none)))).symm z :
      (univ : Set H.Surface)) : H.Surface) = (punctureChart H).symm z := fun z => by
    rw [e.apply_symm_apply]
    exact CornerChart.onUniv_symm_apply _ _
  let d := CornerChart.onUniv (H.endChart.transHomeomorph rotation.symm)
  have hd : ∀ z, ((d.symm z : (univ : Set H.Surface)) : H.Surface) =
      H.endChart.symm (rotation z) := fun z => CornerChart.onUniv_symm_apply _ z
  have htgt : d.target = ball 0 1 := by
    ext z
    simp [d, CornerChart.onUniv, H.endChart_spec.2.2.1, norm_rotation]
  have hray : ∀ r : ℝ, 0 ≤ r → ∀ j : ZMod 4, d.symm ((r : ℂ) * dir j) =
      (CornerChart.onUniv (codeChart hQ (e (e.symm none)))).symm ((r : ℂ) * dir j) := fun r hr j =>
    Subtype.ext (by rw [hd, hp, punctureChart_symm_eq_rotation ha hr])
  have hsec : ∀ j, (fun z => ((d.symm z : (univ : Set H.Surface)) : H.Surface)) '' sector j =
      (punctureChart H).symm '' sector j := fun j => by
    simp only [hd, image_rotation_sector ha]
  refine ⟨_, _, _, _, _, P₀, _, _, _, isBorderedCodeAt_update_chart hcode htgt ?_ (fun z hz => ?_)
    (fun r hr j => hray r hr.1.le j) (fun j => ?_) ?_, hasSmallFaces_codeEdge hQ hnice e hedge hP₀,
    fun z _ => by rw [Function.update_self]; exact hd z⟩
  · rw [hd, e.apply_symm_apply, show rotation 0 = 0 by simp [AnalyticDiagramTest.rotation],
      ← H.endChart_spec.2.1,
      H.endChart.left_inv H.endChart_spec.1]
    rfl
  · rcases exists_dir_or_mem_sector (mem_ball_zero_iff.1 hz) with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨z, hz, ?_, Iff.rfl, Iff.rfl⟩
      rw [hj]
      exact hray _ (norm_nonneg z) j
    · obtain ⟨z', hz', he⟩ := (hsec j).le ⟨z, hj, rfl⟩
      exact ⟨z', Manifold3.sector_subset_ball j hz', Subtype.ext (by rw [hp]; exact he.symm),
        iff_of_false (Manifold3.im_ne_zero_of_mem_sector hz')
          (Manifold3.im_ne_zero_of_mem_sector hj),
        iff_of_false (Manifold3.re_ne_zero_of_mem_sector hz')
          (Manifold3.re_ne_zero_of_mem_sector hj)⟩
  · change (fun z => ((d.symm z : (univ : Set H.Surface)) : H.Surface)) '' sector j = _
    rw [hsec]
    exact image_congr' fun z => (hp z).symm
  · simp only [hd, hp]
    set F : ℝ → ℝ → ℝ := fun t x => (1 - t) * (x - π / 4) + t * angleMap H x
    have hF : ∀ t, IsTurnEquivariant (F t) := fun t x => by
      simp only [F, angleMap_equivariant H x]; ring
    have hFm : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono (F t) := fun t ht x y hxy => by
      have := angleMap_strictMono H hxy
      simp only [F]
      rcases ht.1.eq_or_lt with rfl | h
      · linarith
      · nlinarith [ht.2]
    refine LSP.JoinedDiscs.of_chart (χ := H.endChart) (G := fun t z => coneMap (F t) z)
      (continuous_coneMap (by simp only [F]; fun_prop) hF).continuousOn
      (fun t ht => (coneMap_injective (hFm t ht) (hF t)).injOn) (fun t _ z hz => ?_)
      (fun z _ => ?_) fun z _ => ?_
    · rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, norm_coneMap]
      exact mem_ball_zero_iff.1 hz
    · conv_rhs => rw [← polar_norm_arg z, rotation_polar]
      simp [F, coneMap]
    · simp [F, punctureChart_symm, endMap, coneHomeomorph, coneMap]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A represented manifold is represented with the chart at the puncture shrunk. -/
theorem represents_shrinkTo {H : AnalyticBorderedDiagram torusCircle}
    {o : Manifold.Orientation (𝓡∂ 3) M} {φ : torusCircle.Surface → M} (h : H.Represents o φ)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : (shrinkTo H hs).Represents o φ := by
  obtain ⟨hM, e, Hα, Hβ, turn, hsmooth, hemb, hturn, hcont, hrest⟩ := h
  refine ⟨hM, e, Hα, Hβ, turn, hsmooth, hemb, hturn, ?_, hrest⟩
  have hmul : MapsTo (fun v : ℝ × ℝ => (v.1, s * v.2)) (Icc 0 1 ×ˢ Ico 0 1)
      (Icc 0 1 ×ˢ Ico 0 1) := fun v hv =>
    ⟨hv.1, mul_nonneg hs.1.le hv.2.1, (mul_le_of_le_one_left hv.2.1 hs.2).trans_lt hv.2.2⟩
  refine (hcont.comp (by fun_prop) hmul).congr fun v _ => ?_
  change (if v.2 = 0 then _ else e ((H.shrunkChart hs.1.ne').symm _)) = _
  rw [AnalyticBorderedDiagram.shrunkChart_symm_apply]
  simp [mul_assoc, hs.1.ne']

/-- **A nice structure gives a nice representation.** -/
theorem exists_niceRepresentation {φ : ℝ × ℝ → M} {n : ℕ} {N : TypeD (Fin n)}
    (h : ∃ (o : Manifold.Orientation (𝓡∂ 3) M) (H : AnalyticBorderedDiagram torusCircle),
      H.Represents o (torusParametrisation φ) ∧ H.angle = directions ∧
        H.IsProvinciallyAdmissible ∧ HasNiceStructure H N) :
    ∃ (H : AnalyticBorderedDiagram torusCircle)
      (γ : Fin 2 → Circle → H.Surface) (m : ℕ) (p : Fin m)
      (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (low : Fin m → Fin H.alphaCount ⊕ Fin 2)
      (up : Fin m → Fin (H.alphaCount + 1)) (P : Finset (Fin m × ZMod 4))
      (X : TypeD (CodeGluing.BorderedGenerators p low up)),
      IsNiceRepresentation φ H γ p edge low up P ∧ Gluing.IsNiceBordered H ∧ H.IsAdmissible ∧
        (∀ x, X.idem x = generatorIdem low x.1) ∧ X.δ = typeDMatrix p edge low up P ∧
          N.IsHomotopyEquivalent X := by
  obtain ⟨o, H, hH, ha, -, γ, m, p₀, edge, low, up, P, X, hr, hi, hδ, hNX⟩ := h
  obtain ⟨pt, c, w, hcode⟩ := hr.code
  obtain ⟨m', p₀', edge', low', up', P', pt', c', w', hcode', hsmall, hchart⟩ :=
    exists_turned_code H ha hr.nice hr.loops
  obtain ⟨ι, r, hι⟩ := Stabilised.exists_isCodeEmbedding_of_same hr.loops hcode hcode'
  obtain ⟨X', hi', hδ', hXX'⟩ :=
    hι.exists_typeD hr.loopCode.edge_edge (fun d => (hcode'.2.2.2.2.2.1 d).1) hi hδ
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hsys := Stabilised.isCurveSystem_of_isLoopPair hr.loops
  obtain ⟨-, -, -, -, -, -, -, -, hnice⟩ :=
    exists_isBorderedCode_of_isNiceBordered H hr.nice hr.loops
  have hNX' := CurveExistence.isHomotopyEquivalent_trans hNX hXX'
  have hs : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr' := hr.shrinkTo hs
  refine ⟨shrinkTo H hs, γ, m', p₀', edge', low', up', P', X',
    { represents := ⟨o, represents_shrinkTo hH hs⟩
      loop := fun s => ?_
      angle_eq := ha
      code := ⟨pt', c', w', 1 / 2, hcode', ⟨by norm_num, by norm_num⟩, fun z hz => ?_⟩
      nice := hnice
      smallFaces := hsmall
      loopCode := Stabilised.isLoopCode_of_isCurveSystem hcode' hsys hsmall
      up_edge := Stabilised.up_edge_of_isCurveSystem hcode' hsys },
    hr'.nice, isAdmissible_of_isNiceBordered _ hr'.nice, hi', hδ', hNX'⟩
  · obtain ⟨he, hran, h1, hback⟩ := hr'.loops s
    obtain ⟨ε, hε, hεt⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.1 hback
    exact ⟨he, hran, h1, ε, hε, fun t ht => hεt ht⟩
  · change (H.shrunkChart hs.1.ne').symm z = _
    have hn : ‖rotation.symm z‖ = ‖z‖ := by
      conv_rhs => rw [← rotation.apply_symm_apply z, norm_rotation]
    have hz' : ((1 / 2 : ℝ) : ℂ) * rotation.symm z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hn]
      linarith [norm_nonneg z]
    rw [AnalyticBorderedDiagram.shrunkChart_symm_apply]
    refine Eq.trans (congrArg H.endChart.symm ?_) (hchart _ hz').symm
    change _ = Complex.exp ((-(π / 4) : ℝ) * Complex.I) * ((_ : ℂ) * rotation.symm z)
    conv_lhs => rw [← rotation.apply_symm_apply z]
    change (_ : ℂ) * (Complex.exp ((-(π / 4) : ℝ) * Complex.I) * _) = _
    ring

end FloerTheory.BorderedUniqueness
