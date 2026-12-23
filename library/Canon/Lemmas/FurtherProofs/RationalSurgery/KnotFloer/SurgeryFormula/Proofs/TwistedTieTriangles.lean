/-
The triangles, discs and rectangles of weight zero between generators at one place.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieGenerators
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieJumps

/-!
# Polygons between generators at one place

A polygon of the twisted system is seen through its domain and the ends of the angles on its
edges: the domain jumps across the curves by the passages between them and the increases of the
lifts of the map to the circle between them add up to zero.  Off the meridian these increases
cancel at one place.  So, when the domain does not change along the horizontal segment, a
triangle of the first corners leads from a generator of the first family only to the generator
matched with it, one of the second corners from a matched generator of the cores only to that
generator with its residue and label, and for a positive slope no disc leads from the second
sort to the first.  For a negative slope the triangles and rectangles from the first sort to
the second have a negative domain below the zone of the turns.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.tie_first`, `eq_of_tie_first`, `eq_of_tie_second`: the
  leading triangles.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.false_of_tie_middle`: the discs for `0 < n`.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.neg_of_tie_first`, `neg_of_tie_null`: the triangles
  and rectangles for `n < 0`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The parameters of the ends of an edge on a family are those of the vertex. -/
theorem exp_eq_torusParam {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] {d : ℕ}
    {c : Fin d → Circle → S} (hc : CurveFamily.IsCurveFamily c) {s : Fin d → ℝ}
    {z : SymmetricProductSpace S d}
    (h : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = z) (k : Fin d) :
    Circle.exp (s k) = torusParam c z k := by
  rw [← h, torusParam_mk hc]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

omit [RiemannSurface S] in
/-- Off the meridian the lifts at one angle of a lower circle agree at all heights. -/
theorem IsBandLifts.eq_of_mem_lower {M : Fin (t + 1) → ℝ × ℝ → ℝ} (hM : IsBandLifts F M)
    {j i : Fin (t + 1)} (hj : j ≠ F.μ) {u v h h' : ℝ} (he : Circle.exp u = Circle.exp v)
    (hi : F.core j (Circle.exp u) ∈ range (F.lower i)) (hh : |h| < 1) (hh' : |h'| < 1) :
    M j (u, h) = M j (v, h') := by
  have hu : u ∈ F.level j i := by
    rw [F.core_exp] at hi
    exact ((F.isRadial j).mem_iff i (u, 0) (by simp)).1 hi
  have hv : v ∈ F.level j i := by
    rw [he, F.core_exp] at hi
    exact ((F.isRadial j).mem_iff i (v, 0) (by simp)).1 hi
  rw [hM.level_eq hu hh, hM.level_eq hv hh']
  refine hM.congr hj (by simp) (by simp) ?_
  rw [← F.core_exp, ← F.core_exp, he]

omit [RiemannSurface S] in
/-- Off the meridian the lifts at one point agree. -/
theorem IsBandLifts.eq_of_exp_eq {M : Fin (t + 1) → ℝ × ℝ → ℝ} (hM : IsBandLifts F M)
    {j : Fin (t + 1)} (hj : j ≠ F.μ) {u v : ℝ} (he : Circle.exp u = Circle.exp v) {h : ℝ → ℝ}
    (hh : Periodic h (2 * π)) (h1 : ∀ s, |h s| < 1) : M j (u, h u) = M j (v, h v) := by
  obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 he
  refine hM.congr hj (h1 _) (h1 _) ?_
  rw [hh.int_mul k, (F.isBand j).periodic_int]

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  {P : Type*} {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)

include D hη

omit [RiemannSurface S] in
/-- **The lifts** along the members of the two twisted families and of the cores. -/
theorem exists_family_lifts (hι : Topology.IsEmbedding ι) {M : Fin (t + 1) → ℝ × ℝ → ℝ}
    (hM : IsBandLifts F M) :
    ∃ R Hγ Hδ, IsGapLift T ι F a₀ δ₀ σ η (M F.μ) R ∧
      IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ ∧
      IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ (M F.μ) R
        Hδ ∧
      (∀ k, IsCircleLift F.map (shiftedFamily F φ γ k)
        (update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ k)) ∧
      (∀ k, IsCircleLift F.map (fractionalFamily F δ k)
        (update (fun k s => M k (s, translateHeight s)) F.μ Hδ k)) ∧
      ∀ k, IsCircleLift F.map (F.core k) fun s => M k (s, 0) := by
  obtain ⟨R, hR⟩ :=
    exists_isGapLift D.first.frame hι D.first.gap (hM.continuous F.μ) (hM.lift F.μ)
  have h0 : 0 ≤ ε * q := mul_nonneg D.width_pos.le (Nat.cast_nonneg q)
  have h2 : ∀ s u, M F.μ (s + 2 * π, u) = M F.μ (s, u) + 2 * π := fun s u => by
    rw [hM.period, if_pos rfl]
  obtain ⟨Hγ, hγ⟩ := D.first.exists_isFractionalLift D.width_pos
    (by rw [abs_of_pos (by linarith [D.radius_lt, D.neg])]; linarith)
    (hM.continuous F.μ) (hM.lift F.μ) h2 hR
  obtain ⟨Hδ, hδ⟩ := D.second.exists_isFractionalLift D.width_pos
    (by rw [abs_of_pos (by linarith [D.radius_lt])]; linarith [D.neg])
    (hM.continuous F.μ) (hM.lift F.μ) h2 hR
  refine ⟨R, Hγ, Hδ, hR, hγ, hδ, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rcases eq_or_ne k F.μ with rfl | hk
    · rw [update_self, shiftedFamily_self]
      exact hγ.isLift
    · rw [update_of_ne hk]
      exact ⟨(hM.continuous k).comp (continuous_id.prodMk (shiftHeight_spec φ).1.continuous),
        fun s => by rw [hM.lift, shiftedFamily_exp φ γ hk]⟩
  · rcases eq_or_ne k F.μ with rfl | hk
    · rw [update_self, fractionalFamily_self]
      exact hδ.isLift
    · rw [update_of_ne hk]
      exact ⟨(hM.continuous k).comp (continuous_id.prodMk translateHeight_spec.1.continuous),
        fun s => by rw [hM.lift, fractionalFamily_exp δ hk]⟩
  · exact ⟨(hM.continuous k).comp (continuous_id.prodMk continuous_const), fun s => by
      rw [hM.lift, F.core_exp]⟩

variable [NeZero m] (wt : Gen F.lower F.core × Fin q → ZMod m) {f : S → ℤ}
  (hf : ∀ u ∈ (⋃ i, circleSet (families F φ γ δ i))ᶜ,
    ∀ v ∈ connectedComponentIn (⋃ i, circleSet (families F φ γ δ i))ᶜ u, f v = f u)
  {top : ℝ} (h1 : b + ε * q < top) (h2 : top < F.s₀ + η) (h3 : top < F.s₀ + π)
  (hend : f (F.band F.μ (F.s₀, -(3 / 5))) = f (F.band F.μ (top, -(3 / 5))))
  {sγ eγ sδ eδ : Fin (t + 1) → ℝ}

include hX hf h1 h2 h3 hend

/-- **A triangle of a first corner leads only to the matched generator**, at one place, and only
from the corner of its residue. -/
theorem tie_first (hι : Topology.IsEmbedding ι) (i : ℤ)
    {x x' : Gen F.lower (shiftedFamily F φ γ)}
    (hplace : D.firstPlaces hX hη x' = D.firstPlaces hX hη x)
    (hγs : SymmetricProductSpace.mk (fun k => shiftedFamily F φ γ k (Circle.exp (sγ k))) =
      (D.firstCorner i).1)
    (hγe : SymmetricProductSpace.mk (fun k => shiftedFamily F φ γ k (Circle.exp (eγ k))) = x.1)
    (hδs : SymmetricProductSpace.mk (fun k => fractionalFamily F δ k (Circle.exp (sδ k))) =
      (D.generators hX hη wt (.inl x')).1)
    (hδe : SymmetricProductSpace.mk (fun k => fractionalFamily F δ k (Circle.exp (eδ k))) =
      (D.firstCorner i).1)
    (hjγ : ∀ y, γ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
      circleSet F.core → HasJump f γ y (crossCount y (sγ F.μ) (eγ F.μ)))
    (hjδ : ∀ y, δ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪
      circleSet F.core → HasJump f δ y (crossCount y (sδ F.μ) (eδ F.μ)))
    (hsum : ∀ Hγ Hδ : Fin (t + 1) → ℝ → ℝ,
      (∀ k, IsCircleLift F.map (shiftedFamily F φ γ k) (Hγ k)) →
      (∀ k, IsCircleLift F.map (fractionalFamily F δ k) (Hδ k)) →
      ∑ k, (Hγ k (eγ k) - Hγ k (sγ k)) + ∑ k, (Hδ k (eδ k) - Hδ k (sδ k)) = 0) :
    x' = x ∧ (q : ℤ) ∣ i - smallStrand n (D.meridianCrossing hX hη x) ∧
      |(q : ℝ) * (eγ F.μ - sγ F.μ)| ≤ 4 * π := by
  have hcδ : CurveFamily.IsCurveFamily (fractionalFamily F δ) := D.isCurveFamily 2
  have hcγ := D.isCurveFamily_first
  have esγ := exp_eq_torusParam hcγ hγs
  have eeγ := exp_eq_torusParam hcγ hγe
  have esδ := exp_eq_torusParam hcδ hδs
  have eeδ := exp_eq_torusParam hcδ hδe
  obtain ⟨hc₁, hc₂⟩ := D.torusParam_firstCorner i
  obtain ⟨M, hM⟩ := exists_isBandLifts F
  obtain ⟨R, Hγ, Hδ, hR, hγ, hδ, hlγ, hlδ, -⟩ := D.exists_family_lifts hη hι hM
  have hoff : ∀ j, j ≠ F.μ → torusParam (shiftedFamily F φ γ) x'.1 j =
      torusParam (shiftedFamily F φ γ) x.1 j := fun j hj => by
    simpa [firstPlaces, update_of_ne hj] using congrFun hplace j
  have htun : ∀ j, j ≠ F.μ → M j (eγ j, shiftHeight φ (eγ j)) - M j (sγ j, shiftHeight φ (sγ j)) +
      (M j (eδ j, translateHeight (eδ j)) - M j (sδ j, translateHeight (sδ j))) = 0 := by
    intro j hj
    have hw : ∀ s, |shiftHeight φ s| < 1 := fun s =>
      ((shiftHeight_spec φ).2.2 s).trans_lt (by norm_num)
    have ht : ∀ s, |translateHeight s| < 1 := fun s =>
      (translateHeight_spec.2.2 s).trans_lt (by norm_num)
    -- at the crossing
    obtain ⟨p, hp⟩ := (generatorEquiv hcγ (range ∘ F.lower) x).2
    have hi : F.core j (Circle.exp (eγ j)) ∈ range (F.lower (p j)) := by
      rw [eeγ j]
      exact (family_mem_lower_iff (φ := φ) (γ := γ) (δ := δ) hj _ _).1.1 (hp j)
    have e1 : M j (eγ j, shiftHeight φ (eγ j)) = M j (sδ j, translateHeight (sδ j)) :=
      hM.eq_of_mem_lower hj (by
        rw [eeγ j, esδ j, D.torusParam_inl hX hη wt x', update_of_ne hj, hoff j hj])
        hi (hw _) (ht _)
    -- at the corner
    have hA : Circle.exp (sγ j) = Circle.exp (cornerAngle φ) := by
      rw [esγ j, hc₁, update_of_ne hj]
    have hA' : Circle.exp (eδ j) = Circle.exp (cornerAngle φ) := by
      rw [eeδ j, hc₂, update_of_ne hj]
    rw [hM.eq_of_exp_eq hj hA (shiftHeight_spec φ).2.1 hw,
      hM.eq_of_exp_eq hj hA' translateHeight_spec.2.1 ht, e1]
    obtain ⟨A, -, hAs⟩ := exists_translateHeight_sub_shiftHeight φ
    have := hAs (cornerAngle φ)
    rw [sub_self, Real.sin_zero, mul_zero, sub_eq_zero] at this
    rw [this]
    ring
  have hlift : Hγ (eγ F.μ) - Hγ (sγ F.μ) + (Hδ (eδ F.μ) - Hδ (sδ F.μ)) = 0 := by
    have := hsum _ _ hlγ hlδ
    rw [← Finset.sum_add_distrib, Fintype.sum_eq_single F.μ fun j hj => by
      simpa only [update_of_ne hj] using htun j hj] at this
    simpa only [update_self] using this
  obtain ⟨hcr, hdvd, hlen⟩ : D.meridianCrossing hX hη x' = D.meridianCrossing hX hη x ∧
      (q : ℤ) ∣ i - smallStrand n (D.meridianCrossing hX hη x) ∧
        |(q : ℝ) * (eγ F.μ - sγ F.μ)| ≤ 4 * π := by
    refine D.eq_of_closure_first hX hη hM hR hγ hδ D.cornerHeight_spec.1 (D.corner_level i)
      (by simpa [firstPlaces] using congrFun hplace F.μ) ?_ ?_ ?_ ?_
      (D.passages_eq_zero hf hjγ hjδ h1.le h2 h3 hend) hlift
    · rw [esγ, hc₁, update_self]
    · rw [eeγ, D.crossingParam_meridianCrossing hX hη]
    · rw [esδ, D.torusParam_inl hX hη wt x', update_self]
    · rw [eeδ, hc₂, update_self]
  refine ⟨(generatorEquiv hcγ (range ∘ F.lower)).injective (Subtype.ext (funext fun j => ?_)),
    hdvd, hlen⟩
  rcases eq_or_ne j F.μ with rfl | hj
  · exact (D.crossingParam_meridianCrossing hX hη x').symm.trans
      (by rw [hcr, D.crossingParam_meridianCrossing hX hη x]; rfl)
  · exact hoff j hj

/-- **A triangle of a first corner leads only to the matched generator**, at one place. -/
theorem eq_of_tie_first (hι : Topology.IsEmbedding ι) (i : ℤ)
    {x x' : Gen F.lower (shiftedFamily F φ γ)}
    (hplace : D.firstPlaces hX hη x' = D.firstPlaces hX hη x)
    (hγs : SymmetricProductSpace.mk (fun k => shiftedFamily F φ γ k (Circle.exp (sγ k))) =
      (D.firstCorner i).1)
    (hγe : SymmetricProductSpace.mk (fun k => shiftedFamily F φ γ k (Circle.exp (eγ k))) = x.1)
    (hδs : SymmetricProductSpace.mk (fun k => fractionalFamily F δ k (Circle.exp (sδ k))) =
      (D.generators hX hη wt (.inl x')).1)
    (hδe : SymmetricProductSpace.mk (fun k => fractionalFamily F δ k (Circle.exp (eδ k))) =
      (D.firstCorner i).1)
    (hjγ : ∀ y, γ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
      circleSet F.core → HasJump f γ y (crossCount y (sγ F.μ) (eγ F.μ)))
    (hjδ : ∀ y, δ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪
      circleSet F.core → HasJump f δ y (crossCount y (sδ F.μ) (eδ F.μ)))
    (hsum : ∀ Hγ Hδ : Fin (t + 1) → ℝ → ℝ,
      (∀ k, IsCircleLift F.map (shiftedFamily F φ γ k) (Hγ k)) →
      (∀ k, IsCircleLift F.map (fractionalFamily F δ k) (Hδ k)) →
      ∑ k, (Hγ k (eγ k) - Hγ k (sγ k)) + ∑ k, (Hδ k (eδ k) - Hδ k (sδ k)) = 0) :
    x' = x :=
  (D.tie_first hX hη wt hf h1 h2 h3 hend hι i hplace hγs hγe hδs hδe hjγ hjδ hsum).1

/-- **A triangle of a second corner leads only to the generator itself**: the residue is that of
the corner, and the label differs by the weight. -/
theorem eq_of_tie_second (hι : Topology.IsEmbedding ι) {y y' : Gen F.lower F.core}
    (k k' : Fin q) (l : ZMod m) {Θ : SymmetricProductSpace S (t + 1)}
    (hΘ : Θ = SymmetricProductSpace.mk fun i =>
      fractionalFamily F δ i (spiralCorner F.μ a₀ δ₀ q (n + q * m) k' i))
    (hplace : corePlaces P y' = corePlaces P y) {sβ eβ : Fin (t + 1) → ℝ}
    (hδs : SymmetricProductSpace.mk (fun i => fractionalFamily F δ i (Circle.exp (sδ i))) = Θ)
    (hδe : SymmetricProductSpace.mk (fun i => fractionalFamily F δ i (Circle.exp (eδ i))) =
      (D.generators hX hη wt (.inr ((y, k), l))).1)
    (hβs : SymmetricProductSpace.mk (fun i => F.core i (Circle.exp (sβ i))) = y'.1)
    (hβe : SymmetricProductSpace.mk (fun i => F.core i (Circle.exp (eβ i))) = Θ)
    (hjγ : ∀ u, γ (Circle.exp u) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
      circleSet F.core → HasJump f γ u 0)
    (hjδ : ∀ u, δ (Circle.exp u) ∉ circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪
      circleSet F.core → HasJump f δ u (crossCount u (sδ F.μ) (eδ F.μ)))
    (hjβ : ∀ u, F.core F.μ (Circle.exp u) ∉ circleSet F.lower ∪
      circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) →
      HasJump f (F.core F.μ) u (crossCount u (sβ F.μ) (eβ F.μ)))
    (hsum : ∀ Hδ Hβ : Fin (t + 1) → ℝ → ℝ,
      (∀ i, IsCircleLift F.map (fractionalFamily F δ i) (Hδ i)) →
      (∀ i, IsCircleLift F.map (F.core i) (Hβ i)) →
      ∑ i, (Hδ i (eδ i) - Hδ i (sδ i)) + ∑ i, (Hβ i (eβ i) - Hβ i (sβ i)) = 0) :
    y' = y ∧ k' = k ∧
      ((f (F.band F.μ (F.s₀, 1 / 4)) - f (F.band F.μ (F.s₀, -(1 / 4))) : ℤ) : ZMod m) =
        l - wt (y, k) := by
  have hcδ : CurveFamily.IsCurveFamily (fractionalFamily F δ) := D.isCurveFamily 2
  have hcβ := F.isCurveFamily_core
  have esδ := exp_eq_torusParam hcδ hδs
  have eeδ := exp_eq_torusParam hcδ hδe
  have esβ := exp_eq_torusParam hcβ hβs
  have eeβ := exp_eq_torusParam hcβ hβe
  obtain ⟨hc₁, hc₂⟩ := D.torusParam_spiralCorner k' hΘ
  obtain ⟨M, hM⟩ := exists_isBandLifts F
  obtain ⟨R, -, Hδ, hR, -, hδ, -, hlδ, hlβ⟩ := D.exists_family_lifts hη hι hM
  have hpar : torusParam F.core y'.1 = torusParam F.core y.1 := funext fun j => by
    simpa [corePlaces] using congrFun hplace j
  have hy : y' = y :=
    (generatorEquiv hcβ (range ∘ F.lower)).injective (Subtype.ext hpar)
  subst hy
  have htun : ∀ j, j ≠ F.μ → M j (eδ j, translateHeight (eδ j)) -
      M j (sδ j, translateHeight (sδ j)) + (M j (eβ j, 0) - M j (sβ j, 0)) = 0 := by
    intro j hj
    have ht : ∀ s, |translateHeight s| < 1 := fun s =>
      (translateHeight_spec.2.2 s).trans_lt (by norm_num)
    have h0 : ∀ s : ℝ, |(fun _ : ℝ => (0 : ℝ)) s| < 1 := fun _ => by simp
    obtain ⟨p, hp⟩ := (generatorEquiv hcβ (range ∘ F.lower) y').2
    have hi : F.core j (Circle.exp (sβ j)) ∈ range (F.lower (p j)) := by
      rw [esβ j]
      exact hp j
    have e1 : M j (sβ j, 0) = M j (eδ j, translateHeight (eδ j)) :=
      hM.eq_of_mem_lower hj (by
        rw [esβ j, eeδ j, D.torusParam_inr hX hη wt, update_of_ne hj]) hi (by simp) (ht _)
    have hA : Circle.exp (sδ j) = Circle.exp π := by
      rw [esδ j, hc₁, spiralCorner, update_of_ne hj]
    have hA' : Circle.exp (eβ j) = Circle.exp π := by
      rw [eeβ j, hc₂, update_of_ne hj]
    rw [hM.eq_of_exp_eq hj hA translateHeight_spec.2.1 ht,
      show M j (eβ j, 0) = M j (π, 0) from
        hM.eq_of_exp_eq hj hA' (h := fun _ => 0) (fun _ => rfl) h0,
      show translateHeight π = 0 by simp [translateHeight], e1]
    ring
  have hlift : Hδ (eδ F.μ) - Hδ (sδ F.μ) + (M F.μ (eβ F.μ, 0) - M F.μ (sβ F.μ, 0)) = 0 := by
    have := hsum _ _ hlδ hlβ
    rw [← Finset.sum_add_distrib, Fintype.sum_eq_single F.μ fun j hj => by
      simpa only [update_of_ne hj] using htun j hj] at this
    simpa only [update_self] using this
  have hpass : crossCount (a₀ + δ₀ * (3 / 5)) (q * sδ F.μ) (q * eδ F.μ) = 0 := by
    have := D.passages_eq_zero hf (sγ := 0) (eγ := 0)
      (fun u hu => by simpa [crossCount] using hjγ u hu) hjδ h1.le h2 h3 hend
    simpa [crossCount] using this
  obtain ⟨hk, hl⟩ := D.eq_of_closure_second hM hδ (X := X) (coreCrossing y') k k' (l - wt (y', k))
    (sδ := sδ F.μ) (eδ := eδ F.μ) (A := sβ F.μ) (B := eβ F.μ)
    (by rw [esδ, hc₁, spiralCorner, update_self])
    (by rw [eeδ, D.torusParam_inr hX hη wt, update_self])
    (esβ F.μ) (by rw [eeβ, hc₂, update_self]) hpass hlift
  refine ⟨rfl, hk, ?_⟩
  rw [D.segment_sub_eq hf hjβ]
  exact hl

/-- **For a positive slope no disc leads from the second sort to the first** at one place. -/
theorem false_of_tie_middle (hι : Topology.IsEmbedding ι) (hn : 0 < n)
    {x : Gen F.lower (shiftedFamily F φ γ)} {y : Gen F.lower F.core} (k : Fin q) (l : ZMod m)
    (hplace : D.firstPlaces hX hη x = corePlaces P y)
    (hδs : SymmetricProductSpace.mk (fun i => fractionalFamily F δ i (Circle.exp (sδ i))) =
      (D.generators hX hη wt (.inl x)).1)
    (hδe : SymmetricProductSpace.mk (fun i => fractionalFamily F δ i (Circle.exp (eδ i))) =
      (D.generators hX hη wt (.inr ((y, k), l))).1)
    (hjγ : ∀ u, γ (Circle.exp u) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
      circleSet F.core → HasJump f γ u 0)
    (hjδ : ∀ u, δ (Circle.exp u) ∉ circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪
      circleSet F.core → HasJump f δ u (crossCount u (sδ F.μ) (eδ F.μ)))
    (hsum : ∀ Hδ : Fin (t + 1) → ℝ → ℝ,
      (∀ i, IsCircleLift F.map (fractionalFamily F δ i) (Hδ i)) →
      ∑ i, (Hδ i (eδ i) - Hδ i (sδ i)) = 0) : False := by
  have hcδ : CurveFamily.IsCurveFamily (fractionalFamily F δ) := D.isCurveFamily 2
  have esδ := exp_eq_torusParam hcδ hδs
  have eeδ := exp_eq_torusParam hcδ hδe
  obtain ⟨M, hM⟩ := exists_isBandLifts F
  obtain ⟨R, -, Hδ, hR, -, hδ, -, hlδ, -⟩ := D.exists_family_lifts hη hι hM
  have htun : ∀ j, j ≠ F.μ →
      M j (eδ j, translateHeight (eδ j)) - M j (sδ j, translateHeight (sδ j)) = 0 := by
    intro j hj
    refine sub_eq_zero.2 (hM.eq_of_exp_eq hj ?_ translateHeight_spec.2.1 fun s =>
      (translateHeight_spec.2.2 s).trans_lt (by norm_num))
    rw [eeδ, esδ, D.torusParam_inr hX hη wt, D.torusParam_inl hX hη wt, update_of_ne hj,
      update_of_ne hj]
    simpa [firstPlaces, corePlaces, update_of_ne hj] using (congrFun hplace j).symm
  have hlift : Hδ (eδ F.μ) - Hδ (sδ F.μ) = 0 := by
    have := hsum _ hlδ
    rw [Fintype.sum_eq_single F.μ fun j hj => by
      simpa only [update_of_ne hj] using htun j hj] at this
    simpa only [update_self] using this
  have hpass : crossCount (a₀ + δ₀ * (3 / 5)) (q * sδ F.μ) (q * eδ F.μ) = 0 := by
    have := D.passages_eq_zero hf (sγ := 0) (eγ := 0)
      (fun u hu => by simpa [crossCount] using hjγ u hu) hjδ h1.le h2 h3 hend
    simpa [crossCount] using this
  have hpl : crossingPlace (D.meridianCrossing hX hη x) = .inl (coreCrossing y).1 := by
    simpa [firstPlaces, corePlaces, coreCrossing] using congrFun hplace F.μ
  refine D.false_of_closure_middle hM hδ hn (coreCrossing y) k (l - wt (y, k))
    (D.meridianCrossing hX hη x) hpl (s := eδ F.μ) (e := sδ F.μ)
    (by rw [eeδ, D.torusParam_inr hX hη wt, update_self])
    (by rw [esδ, D.torusParam_inl hX hη wt, update_self]) ?_ (by linarith)
  simp only [crossCount] at hpass ⊢
  omega

variable (htop : f (F.band F.μ (top, 3 / 4)) = 0)

include htop

/-- **For a negative slope** a triangle of a first corner from a generator of the first family to
the second sort at its place has a negative domain. -/
theorem neg_of_tie_first (hn : n < 0) (i : ℤ) {x : Gen F.lower (shiftedFamily F φ γ)}
    {y : Gen F.lower F.core} (k : Fin q) (l : ZMod m)
    (hplace : D.firstPlaces hX hη x = corePlaces P y)
    (hγs : SymmetricProductSpace.mk (fun j => shiftedFamily F φ γ j (Circle.exp (sγ j))) =
      (D.firstCorner i).1)
    (hγe : SymmetricProductSpace.mk (fun j => shiftedFamily F φ γ j (Circle.exp (eγ j))) = x.1)
    (hδs : SymmetricProductSpace.mk (fun j => fractionalFamily F δ j (Circle.exp (sδ j))) =
      (D.generators hX hη wt (.inr ((y, k), l))).1)
    (hδe : SymmetricProductSpace.mk (fun j => fractionalFamily F δ j (Circle.exp (eδ j))) =
      (D.firstCorner i).1)
    (hjγ : ∀ u, γ (Circle.exp u) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
      circleSet F.core → HasJump f γ u (crossCount u (sγ F.μ) (eγ F.μ)))
    (hjδ : ∀ u, δ (Circle.exp u) ∉ circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪
      circleSet F.core → HasJump f δ u (crossCount u (sδ F.μ) (eδ F.μ))) :
    f (F.band F.μ (top, 5 / 8)) < 0 := by
  have hcδ : CurveFamily.IsCurveFamily (fractionalFamily F δ) := D.isCurveFamily 2
  obtain ⟨hc₁, hc₂⟩ := D.torusParam_firstCorner i
  have hx := D.crossingParam_meridianCrossing hX hη x
  have hpl := congrFun hplace F.μ
  simp only [firstPlaces, update_self, corePlaces] at hpl
  rcases hz : D.meridianCrossing hX hη x with z | z <;> rw [hz] at hx hpl <;>
    simp only [crossingPlace, Sum.map_inl, Sum.map_inr, reduceCtorEq] at hpl
  obtain ⟨i', hi'⟩ := (coreCrossing y).2
  obtain ⟨h5, -⟩ := D.descentHeight_spec hi' (descentStrand_mem (a := a) k (l - wt (y, k)))
  refine D.neg_of_turn_zone hf hjγ hjδ hn h1 h2 h3 (i := i)
    (j' := descentStrand q a k (l - wt (y, k))) (θv := descentHeight m a (b + c +
      slotLevel q ε (descentStrand q a k (l - wt (y, k))) - coreLevel F.s₀ (coreCrossing y).1))
    D.cornerHeight_spec.1
    ⟨by linarith [h5.1], by linarith [h5.2]⟩ z.2.2.1 z.2.2.2 ?_ ?_ ?_ ?_
    (D.passages_eq_zero hf hjγ hjδ h1.le h2 h3 hend) htop
  · rw [exp_eq_torusParam D.isCurveFamily_first hγs, hc₁, update_self]
  · rw [exp_eq_torusParam D.isCurveFamily_first hγe, ← hx]
    rfl
  · rw [exp_eq_torusParam hcδ hδs, D.torusParam_inr hX hη wt, update_self]
    rfl
  · rw [exp_eq_torusParam hcδ hδe, hc₂, update_self]

omit [NeZero m] in
/-- **For a negative slope** a rectangle from a generator of the first family through two corners
to the cores at its place has a negative domain. -/
theorem neg_of_tie_null (hn : n < 0) (i : ℤ) (k' : Fin q) {x : Gen F.lower (shiftedFamily F φ γ)}
    {y : Gen F.lower F.core} (hplace : D.firstPlaces hX hη x = corePlaces P y)
    {Θ : SymmetricProductSpace S (t + 1)}
    (hΘ : Θ = SymmetricProductSpace.mk fun j =>
      fractionalFamily F δ j (spiralCorner F.μ a₀ δ₀ q (n + q * m) k' j))
    (hγs : SymmetricProductSpace.mk (fun j => shiftedFamily F φ γ j (Circle.exp (sγ j))) =
      (D.firstCorner i).1)
    (hγe : SymmetricProductSpace.mk (fun j => shiftedFamily F φ γ j (Circle.exp (eγ j))) = x.1)
    (hδs : SymmetricProductSpace.mk (fun j => fractionalFamily F δ j (Circle.exp (sδ j))) = Θ)
    (hδe : SymmetricProductSpace.mk (fun j => fractionalFamily F δ j (Circle.exp (eδ j))) =
      (D.firstCorner i).1)
    (hjγ : ∀ u, γ (Circle.exp u) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
      circleSet F.core → HasJump f γ u (crossCount u (sγ F.μ) (eγ F.μ)))
    (hjδ : ∀ u, δ (Circle.exp u) ∉ circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪
      circleSet F.core → HasJump f δ u (crossCount u (sδ F.μ) (eδ F.μ))) :
    f (F.band F.μ (top, 5 / 8)) < 0 := by
  have hcδ : CurveFamily.IsCurveFamily (fractionalFamily F δ) := D.isCurveFamily 2
  obtain ⟨hc₁, hc₂⟩ := D.torusParam_firstCorner i
  have hx := D.crossingParam_meridianCrossing hX hη x
  have hpl := congrFun hplace F.μ
  simp only [firstPlaces, update_self, corePlaces] at hpl
  rcases hz : D.meridianCrossing hX hη x with z | z <;> rw [hz] at hx hpl <;>
    simp only [crossingPlace, Sum.map_inl, Sum.map_inr, reduceCtorEq] at hpl
  refine D.neg_of_turn_zone hf hjγ hjδ hn h1 h2 h3 (i := i) (j' := (k' : ℕ)) (θv := 0)
    D.cornerHeight_spec.1 ⟨by norm_num, by norm_num⟩ z.2.2.1 z.2.2.2 ?_ ?_ ?_ ?_
    (D.passages_eq_zero hf hjγ hjδ h1.le h2 h3 hend) htop
  · rw [exp_eq_torusParam D.isCurveFamily_first hγs, hc₁, update_self]
  · rw [exp_eq_torusParam D.isCurveFamily_first hγe, ← hx]
    rfl
  · rw [exp_eq_torusParam hcδ hδs, (D.torusParam_spiralCorner k' hΘ).1, spiralCorner, update_self]
  · rw [exp_eq_torusParam hcδ hδe, hc₂, update_self]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
