/-
Two tuples joined by a triangle of three systems of circles have one class.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.JoinedClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.ThinBands
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TriangleBands
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Tuples joined by a triangle, in coordinates

Let two diagrams on one surface share the first circles, and let the second circles of each be
graphs in band coordinates, the two meeting off the first, with one common point chosen for each
number.  Suppose lifts with the turns along the sides of the first coordinates have them along the
sides of the second, past the common points.  Let an integer function, constant near every point
off the three systems, jump across them as the domain of a triangle through a tuple of each
diagram and these points does.  Then the fields of the two tuples, each for its own diagram, have
one class of nowhere vanishing fields (Ozsváth and Szabó, Holomorphic disks, §8.3).

## Main definitions

* `FloerAnalysis.SpinClass.GraphCoordinates`: circles as graphs in band coordinates.
* `FloerAnalysis.SpinClass.CarriesTurns`: turns pass from one system of coordinates to another.

## Main results

* `FloerAnalysis.SpinClass.mk_eq_mk_of_triangle_coordinates`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect FloerAnalysis.Isotopy HeegaardFloer
  HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

/-- The circles `b` are the graphs of `f` in the band coordinates `Γ`. -/
structure GraphCoordinates {g : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    (Γ : Fin g → ℝ × ℝ → S) (f : Fin g → ℝ → ℝ) (b : Fin g → Circle → S) : Prop where
  isBand : ∀ i, IsBand (Γ i)
  isCurveFamily : CurveFamily.IsCurveFamily b
  differentiable : ∀ i, Differentiable ℝ (f i)
  periodic : ∀ i, Periodic (f i) (2 * π)
  bound : ∀ i t, |f i t| ≤ 1 / 4
  apply_exp : ∀ i t, b i (Circle.exp t) = Γ i (t, f i t)

/-- At every small height some open set about the points `q` misses the lines beside the circles,
and off it lifts over `P` with the turns along the sides of `Γ` have them along those of `Γ'`,
for every field with one side at the surface. -/
def CarriesTurns {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
    {g : ℕ} {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] (ι : S → M) (Γ Γ' : Fin g → ℝ × ℝ → S)
    (f' : Fin g → ℝ → ℝ) (P : Set S) (q : Fin g → S) : Prop :=
  ∀ (L : ∀ x : M, TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ × ℂ) (V : ∀ x : M, TangentSpace (𝓡 3) x) (τ : ℤ),
    (Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) → τ = 1 ∨ τ = -1 →
    (∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L V (chartAt ℂ p₀) u) →
    ∀ ξ ξ' : Fin g → ℤ, (∀ i, ξ i = 1 ∨ ξ i = -1) → (∀ i, ξ' i = 1 ∨ ξ' i = -1) →
    (∀ i, ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ i : ℝ) * triple (L (ι (Γ i p)) (V (ι (Γ i p))))
      (bandVel ι L (Γ i) p (1, 0)) (bandVel ι L (Γ i) p (0, 1))) →
    (∀ i, ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ' i : ℝ) * triple (L (ι (Γ' i p)) (V (ι (Γ' i p))))
      (bandVel ι L (Γ' i) p (1, 0)) (bandVel ι L (Γ' i) p (0, 1))) →
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ U : Set S, IsOpen U ∧ range q ⊆ U ∧
      (∀ i (t e : ℝ) (s : ℤ), e ∈ Icc d (1 / 4) → s = 1 ∨ s = -1 → Γ i (t, s * e) ∉ U) ∧
      (∀ i (t l e : ℝ) (s : ℤ), l ∈ Icc (0 : ℝ) 1 → e ∈ Icc d (1 / 4) → s = 1 ∨ s = -1 →
        Γ' i (t, l * f' i t + s * e) ∉ U) ∧
      ∀ r : M → ℂ × ℂ, ContinuousOn r (ι '' (P \ U)) →
        (∀ x ∈ ι '' (P \ U), IsSpinor (L x (V x)) (r x) ∧ r x ≠ 0) →
        (∀ j, HasSideTurns ι L (Γ j) (ξ j) d r) → ∀ j, HasSideTurns ι L (Γ' j) (ξ' j) d r

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [PreconnectedSpace S] {ι : S → M} {a c c' : Fin g → Circle → S} {z : S}
  {w w' : ∀ q : M, TangentSpace (𝓡 3) q}

namespace LowerFlow.Bands

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : Bands F L)

omit [T2Space M] in
/-- The middle of a rectangle is in it. -/
theorem param_mem_openRect (i : Fin g) (θ : ℝ) {η : ℝ} (hη : 0 < η) :
    B.param i (0, θ) ∈ B.openRect i θ η :=
  ⟨(0, θ), ⟨⟨by linarith [B.ε_pos i], B.ε_pos i⟩, by linarith, by linarith⟩, rfl⟩

omit [T2Space M] in
/-- A closed rectangle of lower bands is where the small rectangle of the parameters is. -/
theorem rect_subset {B₀ : Bands F L} (hR : B.R = B₀.R) {η : ℝ} (hε : ∀ i, B.ε i ≤ η) {i : Fin g}
    {θ : ℝ} {U : Set M} (h : ∀ δ t, |δ| ≤ η → |t - θ| ≤ η → B₀.param i (δ, t) ∈ U) :
    F.rect i (B.R i) (B.ε i) θ η ⊆ U := by
  rintro _ ⟨⟨δ, r⟩, ⟨hδ, hr⟩, rfl⟩
  rw [show F.annulus i (B.R i) = B₀.param i by rw [param, hR]]
  exact h δ r ((abs_le.2 hδ).trans (hε i)) (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)

omit [T2Space M] in
/-- An open rectangle of lower bands is in the trace on the level of such a set. -/
theorem openRect_subset_inter {B₀ : Bands F L} (hR : B.R = B₀.R) {η : ℝ} (hε : ∀ i, B.ε i ≤ η)
    {i : Fin g} {θ : ℝ} {U : Set M}
    (h : ∀ δ t, |δ| ≤ η → |t - θ| ≤ η → B₀.param i (δ, t) ∈ U) :
    B.openRect i θ η ⊆ U ∩ F.level := by
  rintro q hq
  refine ⟨B.rect_subset hR hε h ?_, ?_⟩
  · exact image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hq
  · obtain ⟨⟨δ, r⟩, ⟨hδ, -⟩, rfl⟩ := hq
    exact F.exit_mem_level (B.crossing i δ r (abs_lt.2 hδ).le)

variable [CompactSpace M] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {ι : S → M}

omit B in
/-- **Thin bands off a compact set.** -/
theorem exists_thinBands (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = F.level)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (hwc : Continuous fun p => L (ι p) (w (ι p))) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {a : Fin g → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hcirc : ∀ i, range (fun s => ι (a i s)) = F.circle i) {Γ : Fin g → ℝ × ℝ → S}
    (hΓ : ∀ i, IsBand (Γ i)) {f : Fin g → ℝ → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    (hfp : ∀ i, Periodic (f i) (2 * π)) (hfb : ∀ i t, |f i t| ≤ 1 / 4)
    (haΓ : ∀ i t, a i (Circle.exp t) = Γ i (t, f i t)) {ξ : Fin g → ℤ}
    (hξ1 : ∀ i, ξ i = 1 ∨ ξ i = -1)
    (hξ : ∀ i, ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ i : ℝ) * triple (L (ι (Γ i p)) (w (ι (Γ i p))))
      (bandVel ι L (Γ i) p (1, 0)) (bandVel ι L (Γ i) p (0, 1)))
    {D : Set M} (hD : IsCompact D) (hCD : ∀ i, Disjoint (F.circle i) D) :
    ∃ B₀ : Bands F L, (∀ i, Disjoint D (B₀.band i)) ∧ ∃ ε₁, 0 < ε₁ ∧ ∀ B₁ : Bands F L,
      B₁.R = B₀.R → B₁.o = B₀.o → (∀ i, B₁.ε i ≤ ε₁) →
      ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, B₁.TurnsAsSides i ι (Γ i) (f i) (ξ i) d := by
  have hC : ∀ i, IsCompact (F.circle i) := fun i =>
    hcirc i ▸ isCompact_range (hemb.continuous.comp (ha.continuous i))
  obtain ⟨V, hV, hCV, hVD, hVd⟩ := exists_pairwise_separated hC hD
    (fun i j hij => disjoint_left.2 fun q hqi hqj => hij
      (F.injective (tendsto_nhds_unique hqi.2 hqj.2))) hCD
  obtain ⟨B₀, hB₀⟩ := F.exists_bands (L := L) hLc hLi hC
    (fun i => hcirc i ▸ range_nonempty _) hV hCV hVd
  exact ⟨B₀, fun i => ((hVD i).mono_left (hB₀ i)).symm,
    B₀.exists_turnsAsSides hι hemb hdι hrange hLc hLi hwc hτ hsign ha hcirc hΓ hf hfp hfb haΓ
      hξ1 hξ⟩

end LowerFlow.Bands

omit [CompactSpace M] [IsManifold (𝓡 3) ∞ M] [ChartedSpace R3 M] [Nonempty S]
  [PreconnectedSpace S] [T2Space M] [RiemannSurface S] in
/-- The image of an open part of a band family is open in the image of the surface. -/
theorem exists_isOpen_image_band (hemb : Topology.IsEmbedding ι) {n : Type*} {K : Set S}
    {Γ : n → ℝ × ℝ → S} (hΓ : IsBandFamily K Γ) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hOs : ∀ p ∈ O, |p.2| < 1) :
    ∃ U, IsOpen U ∧ ι '' (⋃ i, Γ i '' O) = U ∩ range ι := by
  have ho : IsOpen (⋃ i, Γ i '' O) := isOpen_iUnion fun i =>
    hΓ.isBandSystem.isOpen_image i O hO fun p hp => ⟨mem_univ _, abs_lt.1 (hOs p hp)⟩
  obtain ⟨U, hU, hUe⟩ := hemb.isInducing.isOpen_iff.1 ho
  refine ⟨U, hU, ?_⟩
  rw [← hUe, image_preimage_eq_inter_range]

omit [CompactSpace M] [IsManifold (𝓡 3) ∞ M] [ChartedSpace R3 M] [TopologicalSpace M]
  [T2Space M] [RiemannSurface S] [Nonempty S] [PreconnectedSpace S] in
/-- A point of the strip is in the image of a part of a band family only from that part. -/
theorem notMem_image_band {X : Type*} {j : S → X} (hinj : Injective j) {n : Type*} {K : Set S}
    {Γ : n → ℝ × ℝ → S}
    (hΓ : IsBandFamily K Γ) {O : Set (ℝ × ℝ)} (hOs : ∀ p ∈ O, |p.2| < 1) {i : n} {p : ℝ × ℝ}
    (hp : |p.2| < 1) (h : ∀ k : ℤ, (p.1 + k * (2 * π), p.2) ∉ O) :
    j (Γ i p) ∉ j '' (⋃ m, Γ m '' O) := by
  rintro ⟨x, hx, e⟩
  obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx
  have e' := hinj e
  obtain rfl := hΓ.eq_of_apply_eq j i q p (hOs q hq) hp e'
  obtain ⟨h2, k, hk⟩ := (hΓ.isBand j).injective q p (hOs q hq) hp e'
  exact h k
    (by rwa [show ((p.1 + k * (2 * π), p.2) : ℝ × ℝ) = q from Prod.ext (by linarith) h2.symm])

variable {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {F : LowerFlow w g}
  {F' : LowerFlow w' g} {G : LowerFlow (fun q => -w q) g} {G' : LowerFlow (fun q => -w' q) g}

omit [T2Space M] [CompactSpace M] in
/-- A point of a tuple as a middle of a rectangle. -/
theorem exists_param_of_perm {w₀ : ∀ q : M, TangentSpace (𝓡 3) q} {H : LowerFlow w₀ g}
    {Lh : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {B : LowerFlow.Bands H Lh} {θ : Fin g → ℝ}
    {px : Fin g → M} {π' : Equiv.Perm (Fin g)} (h : ∀ j, B.param j (0, θ j) = px (π' j))
      (k : Fin g) :
    ∃ j, px k = B.param j (0, θ j) :=
  ⟨π'.symm k, by rw [h, Equiv.apply_symm_apply]⟩

/-- **The sets of lifts** are compact and miss the trajectories of the base point and the
tuples. -/
theorem liftX_spec (T : TriangleBands F F' G G' L) (hlev : G.level = F.level)
    (hC : ∀ i, IsCompact (F.circle i))
    (hne : ∀ i, (F.circle i).Nonempty) (hC' : ∀ j, IsCompact (G.circle j))
    (hne' : ∀ j, (G.circle j).Nonempty) (hb : ∀ j, T.B'₀.band j ⊆ T.B'.band j) {pz : M}
    (hz : pz ∈ T.O₁) (hzl : pz ∈ F.level) {px : Fin g → M} {π' : Equiv.Perm (Fin g)}
    (hx : ∀ i, T.B.param i (0, T.θx i) = px i)
    (hx' : ∀ j, T.B'.param j (0, T.θx' j) = px (π' j)) :
    IsCompact T.liftX ∧ ∀ γ : ℝ → M, IsMIntegralCurve γ w → (γ 0 = pz ∨ ∃ k, γ 0 = px k) →
      Disjoint T.liftX (closure (range γ)) := by
  obtain ⟨hη0, hη⟩ := T.η_mem
  obtain ⟨hη'0, hη'⟩ := T.η'_mem
  obtain ⟨hη₀0, hη₀⟩ := T.η₀_mem
  refine ⟨(T.B.isCompact_liftSet hC hne T.isOpen_O₁ hη0 hη T.θx).union
    ((T.B'.isCompact_liftSet hC' hne' T.isOpen_O₂ hη'0 hη' T.θx').union
      (T.B'₀.isCompact_liftSet hC' hne' T.isOpen_O₂ hη₀0 hη₀ T.θx')), fun γ hγ h₀ => ?_⟩
  have hz₂ := T.O₁_subset hz
  have hzD := T.O₃_subset (T.O₂_subset hz₂)
  have hzb' : ∀ j, pz ∉ T.B'.band j := fun j => disjoint_left.1 (T.disjoint_B' j) hzD
  have hneg : (fun t => γ (-t)) 0 = pz ∨ ∃ j, (fun t => γ (-t)) 0 = T.B'.param j (0, T.θx' j) := by
    simpa using h₀.imp id fun ⟨k, hk⟩ => hk ▸ exists_param_of_perm hx' k
  refine (T.B.disjoint_trajectory_liftSet hC hne hz hzl
    (fun i => disjoint_left.1 (T.disjoint_B i) hzD) hη0 hγ
    (h₀.imp id fun ⟨k, hk⟩ => ⟨k, hk.trans (hx k).symm⟩)).union_left ?_
  rw [← (neg_surjective (G := ℝ)).range_comp γ]
  refine (T.B'.disjoint_trajectory_liftSet hC' hne' hz₂ (hlev.ge hzl) hzb' hη'0
    (isMIntegralCurve_comp_neg hγ) hneg).union_left
    (T.B'₀.disjoint_trajectory_liftSet hC' hne' hz₂ (hlev.ge hzl) (fun j h => hzb' j (hb j h))
      hη₀0 (isMIntegralCurve_comp_neg hγ) ?_)
  simpa [LowerFlow.Bands.param, T.B'₀_R] using hneg

/-- **The sets of lifts of the second field** likewise. -/
theorem liftY_spec (T : TriangleBands F F' G G' L) (hlF : F'.level = F.level)
    (hlev' : G'.level = F.level)
    (hC₁ : ∀ i, IsCompact (F'.circle i)) (hne₁ : ∀ i, (F'.circle i).Nonempty)
    (hC'' : ∀ k, IsCompact (G'.circle k)) (hne'' : ∀ k, (G'.circle k).Nonempty)
    (hb : ∀ i, T.B₁₀.band i ⊆ T.B₁.band i) {pz : M} (hz : pz ∈ T.O₁) (hzl : pz ∈ F.level)
    {py : Fin g → M} {π' : Equiv.Perm (Fin g)} (hy : ∀ i, T.B₁.param i (0, T.θy₁ i) = py i)
    (hy' : ∀ k, T.B''.param k (0, T.θy'' k) = py (π' k)) :
    IsCompact T.liftY ∧ ∀ γ : ℝ → M, IsMIntegralCurve γ w' → (γ 0 = pz ∨ ∃ k, γ 0 = py k) →
      Disjoint T.liftY (closure (range γ)) := by
  obtain ⟨hη''0, hη''⟩ := T.η''_mem
  obtain ⟨hη₀0, hη₀⟩ := T.η₀_mem
  have hO : ∃ U, IsOpen U ∧ T.O₁ = U ∩ F'.level := by rw [hlF]; exact T.isOpen_O₁
  refine ⟨((T.B₁.isCompact_liftSet hC₁ hne₁ hO hη₀0 hη₀ T.θy₁).union
    (T.B₁₀.isCompact_liftSet hC₁ hne₁ hO hη₀0 hη₀ T.θy₁)).union
    (T.B''.isCompact_liftSet hC'' hne'' T.isOpen_O₃ hη''0 hη'' T.θy''), fun γ hγ h₀ => ?_⟩
  have hz₃ := T.O₂_subset (T.O₁_subset hz)
  have hzD := T.O₃_subset hz₃
  have hzb₁ : ∀ i, pz ∉ T.B₁.band i := fun i => disjoint_left.1 (T.disjoint_B₁ i) hzD
  have h₁ : γ 0 = pz ∨ ∃ k, γ 0 = T.B₁.param k (0, T.θy₁ k) :=
    h₀.imp id fun ⟨k, hk⟩ => ⟨k, hk.trans (hy k).symm⟩
  refine ((T.B₁.disjoint_trajectory_liftSet hC₁ hne₁ hz (hlF.ge hzl) hzb₁ hη₀0 hγ h₁).union_left
    (T.B₁₀.disjoint_trajectory_liftSet hC₁ hne₁ hz (hlF.ge hzl)
      (fun i h => hzb₁ i (hb i h)) hη₀0 hγ
      (by simpa [LowerFlow.Bands.param, T.B₁₀_R] using h₁))).union_left ?_
  rw [← (neg_surjective (G := ℝ)).range_comp γ]
  exact T.B''.disjoint_trajectory_liftSet hC'' hne'' hz₃ (hlev'.ge hzl)
    (fun k => disjoint_left.1 (T.disjoint_B'' k) hzD) hη''0 (isMIntegralCurve_comp_neg hγ) (by
      simpa using h₀.imp id fun ⟨k, hk⟩ => hk ▸ exists_param_of_perm hy' k)

/-- **Nested discs** about the base point off a closed set. -/
theorem exists_nested_discs (hlev : G.level = F.level) (hlev' : G'.level = F.level) {X : Set M}
    (hX : IsClosed X) {pz : M} (hz : pz ∈ F.level) (hzX : pz ∉ X) (hF : ∀ i, F.circle i ⊆ X)
    (hG : ∀ i, G.circle i ⊆ X) (hG' : ∀ i, G'.circle i ⊆ X) :
    ∃ O₁ O₂ O₃ D₃ : Set M, pz ∈ O₁ ∧ O₁ ⊆ O₂ ∧ O₂ ⊆ O₃ ∧ O₃ ⊆ D₃ ∧ Disjoint D₃ X ∧
      IsCompact D₃ ∧ D₃ ⊆ G'.level ∧ IsPreconnected (D₃ \ O₃) ∧ (D₃ \ O₃).Nonempty ∧
      (∀ f : M → ℂ, ContinuousOn f D₃ → (∀ p ∈ D₃, f p ≠ 0) →
        ∃ l : M → ℂ, ContinuousOn l D₃ ∧ ∀ p ∈ D₃, Complex.exp (l p) = f p) ∧
      (∃ U, IsOpen U ∧ O₁ = U ∩ F.level) ∧ (∃ U, IsOpen U ∧ O₂ = U ∩ G.level) ∧
      (∃ U, IsOpen U ∧ O₃ = U ∩ G'.level) ∧
      (∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ i, F.circle i ⊆ W) →
        ContinuousOn q (F.level \ O₁) → (∀ p ∈ F.level \ O₁, q p ≠ 0) →
        (∀ p ∈ (F.level \ O₁) ∩ W, q p = 1) →
        ∃ A : M → ℂ, ContinuousOn A F.below ∧ (∀ p ∈ F.below, A p ≠ 0) ∧
          ∀ p ∈ F.level \ O₁, A p = q p) ∧
      (∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ i, G.circle i ⊆ W) →
        ContinuousOn q (G.level \ O₂) → (∀ p ∈ G.level \ O₂, q p ≠ 0) →
        (∀ p ∈ (G.level \ O₂) ∩ W, q p = 1) →
        ∃ A : M → ℂ, ContinuousOn A G.below ∧ (∀ p ∈ G.below, A p ≠ 0) ∧
          ∀ p ∈ G.level \ O₂, A p = q p) ∧
      ∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ i, G'.circle i ⊆ W) →
        ContinuousOn q (G'.level \ O₃) → (∀ p ∈ G'.level \ O₃, q p ≠ 0) →
        (∀ p ∈ (G'.level \ O₃) ∩ W, q p = 1) →
        ∃ A : M → ℂ, ContinuousOn A G'.below ∧ (∀ p ∈ G'.below, A p ≠ 0) ∧
          ∀ p ∈ G'.level \ O₃, A p = q p := by
  obtain ⟨O₃, D₃, hzO₃, hOD₃, hD₃, hD₃c, hO₃, hD₃p, hD₃n, hD₃log, hext₃⟩ :=
    G'.exists_sourceDisc (hlev'.ge hz) ((G'.tendsto_atBot_of_level (hlev'.ge hz)).resolve_right
      fun ⟨j, hj⟩ => hzX (hG' j hj)) hX.isOpen_compl hzX
  obtain ⟨U₃, hU₃, hUe₃⟩ := id hO₃
  obtain ⟨O₂, D₂, hzO₂, hOD₂, hD₂, -, hO₂, -, -, -, hext₂⟩ :=
    G.exists_sourceDisc (hlev.ge hz) ((G.tendsto_atBot_of_level (hlev.ge hz)).resolve_right
      fun ⟨j, hj⟩ => hzX (hG j hj)) hU₃ (hUe₃.le hzO₃).1
  obtain ⟨U₂, hU₂, hUe₂⟩ := id hO₂
  obtain ⟨O₁, D₁, hzO₁, hOD₁, hD₁, -, hO₁, -, -, -, hext₁⟩ :=
    F.exists_sourceDisc hz ((F.tendsto_atBot_of_level hz).resolve_right
      fun ⟨i, hi⟩ => hzX (hF i hi)) hU₂ (hUe₂.le hzO₂).1
  exact ⟨O₁, O₂, O₃, D₃, hzO₁,
    fun q hq => hUe₂.ge ⟨(hD₁ (hOD₁ hq)).2, hlev.ge (hD₁ (hOD₁ hq)).1⟩,
    fun q hq => hUe₃.ge ⟨(hD₂ (hOD₂ hq)).2, hlev'.ge (hlev.le (hD₂ (hOD₂ hq)).1)⟩, hOD₃,
    disjoint_left.2 fun q hq => (hD₃ hq).2, hD₃c, hD₃.trans inter_subset_left, hD₃p, hD₃n,
    hD₃log, hO₁, hO₂, hO₃, hext₁, hext₂, hext₃⟩

/-- **The bands of a triangle.** -/
theorem exists_triangleBands (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = F.level)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (hwc : Continuous fun q => L q (w q)) (hwc' : Continuous fun q => L q (w' q))
    (hlev : G.level = F.level) (hlF : F'.level = F.level) (hlev' : G'.level = F.level)
    (hbF : F'.below = F.below)
    (ha : CurveFamily.IsCurveFamily a) (hc : CurveFamily.IsCurveFamily c)
    (hc' : CurveFamily.IsCurveFamily c')
    (hasm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hFc : ∀ i, range (fun p => ι (a i p)) = F.circle i)
    (hFc' : ∀ i, range (fun p => ι (a i p)) = F'.circle i)
    (hGc : ∀ i, range (fun p => ι (c i p)) = G.circle i)
    (hGc' : ∀ i, range (fun p => ι (c' i p)) = G'.circle i)
    {Γ Γ' : Fin g → ℝ × ℝ → S} {b b' : Fin g → Circle → S} {f' : Fin g → ℝ → ℝ}
    (hb : GraphCoordinates Γ (fun _ _ => 0) b) (hbr : ∀ i, range (b i) = range (c i))
    (hb' : GraphCoordinates Γ' f' b') (hbr' : ∀ i, range (b' i) = range (c' i))
    {P : Set S} (hP : IsCompact P) (hzP : z ∉ P)
    (hPΓ : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → Γ i p ∈ P)
    (hPΓ' : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → Γ' i p ∈ P)
    {q₀ : Fin g → S} (hcarry : CarriesTurns ι Γ Γ' f' P q₀)
    (hno : ∀ i j k p, p ∈ range (a i) → p ∈ range (c j) → p ∉ range (c' k))
    (hza : ∀ i, z ∉ range (a i)) {f : S → ℤ}
    (hf : ∀ p ∉ (⋃ i, range (a i)) ∪ ((⋃ j, range (c j)) ∪ ⋃ j, range (c' j)),
      ∀ᶠ q in 𝓝 p, f q = f p)
    {x y : Fin g → S} (πx πy : Equiv.Perm (Fin g)) {s t u t' s' u' : Fin g → ℝ}
    (hs : ∀ k, a k (Circle.exp (s k)) = x k) (ht : ∀ k, a k (Circle.exp (t k)) = y k)
    (hu : ∀ k, c k (Circle.exp (u k)) = q₀ k)
    (ht' : ∀ k, c k (Circle.exp (t' k)) = x (πx k))
    (hs' : ∀ k, c' k (Circle.exp (s' k)) = y (πy k))
    (hu' : ∀ k, c' k (Circle.exp (u' k)) = q₀ k)
    (hja : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (c j)) →
      (∀ j, a k (Circle.exp θ) ∉ range (c' j)) → HasJump f (a k) θ (crossCount θ (s k) (t k)))
    (hjc : ∀ k θ, (∀ j, c k (Circle.exp θ) ∉ range (a j)) →
      (∀ j, c k (Circle.exp θ) ∉ range (c' j)) → HasJump f (c k) θ (crossCount θ (u k) (t' k)))
    (hjc' : ∀ k θ, (∀ j, c' k (Circle.exp θ) ∉ range (a j)) →
      (∀ j, c' k (Circle.exp θ) ∉ range (c j)) → HasJump f (c' k) θ (crossCount θ (s' k) (u' k))) :
    ∃ T : TriangleBands F F' G G' L, IsCompact T.liftX ∧ IsCompact T.liftY ∧
      (∀ γ : ℝ → M, IsMIntegralCurve γ w → (γ 0 = ι z ∨ ∃ k, γ 0 = ι (x k)) →
        Disjoint T.liftX (closure (range γ))) ∧
      ∀ γ : ℝ → M, IsMIntegralCurve γ w' → (γ 0 = ι z ∨ ∃ k, γ 0 = ι (y k)) →
        Disjoint T.liftY (closure (range γ)) := by
  classical
  have : T2Space S := hemb.t2Space
  have : CompactSpace S := Topology.IsClosedEmbedding.compactSpace
    ⟨hemb, hrange ▸ F.isClosed_level⟩
  have hinj := hemb.injective
  have hlvl : ∀ p, ι p ∈ F.level := fun p => hrange.le (mem_range_self p)
  set L₂ : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ := fun q => -L q
  have hLi₂ : ∀ q, Injective (L₂ q) := fun q => neg_injective.comp (hLi q)
  have hL₂ : ∀ q (v : TangentSpace (𝓡 3) q), L₂ q (-v) = L q v := fun q v => by simp [L₂]
  have hrange₁ : range ι = F'.level := hrange.trans hlF.symm
  have hrange₂ : range ι = G.level := hrange.trans hlev.symm
  have hrange₃ : range ι = G'.level := hrange.trans hlev'.symm
  have hwι : Continuous fun p => L (ι p) (w (ι p)) := hwc.comp hι.continuous
  have hwι' : Continuous fun p => L (ι p) (w' (ι p)) := hwc'.comp hι.continuous
  have hwι₂ : Continuous fun p => L₂ (ι p) (-w (ι p)) := hwι.congr fun p => (hL₂ _ _).symm
  have hwι₂' : Continuous fun p => L₂ (ι p) (-w' (ι p)) := hwι'.congr fun p => (hL₂ _ _).symm
  -- the signs
  obtain ⟨τ, hτ, hsign⟩ := exists_surfaceSign hι hdι hLc hLi F.f_smooth
    (fun p => show ι p ∈ F.level from hlvl p) (V := w) hwc
    fun p => (F.increasing _ (F.ne_zero_of_level (hlvl p))).ne'
  have hsign' : ∀ p₀ : S, ∀ v ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w' (chartAt ℂ p₀) v := fun p₀ v hv => by
    have h1 := hsign p₀ v hv
    have h2 := surfaceTriple_mul_pos (V := w) (V' := w') hι hdι hLi F.f_smooth
      (fun p => show ι p ∈ F.level from hlvl p)
      (fun p => F.increasing _ (F.ne_zero_of_level (hlvl p)))
      (fun p => F'.increasing_level F hbF hlF (hlF.ge (hlvl p))) p₀ hv
    rcases hτ with rfl | rfl <;> push_cast at h1 ⊢ <;> nlinarith
  have htn : ∀ N A B : ℝ × ℂ, triple N (-A) (-B) = triple N A B := fun N A B => by
    simp [triple]
    ring
  have hsign₂ : ∀ {V : ∀ q : M, TangentSpace (𝓡 3) q}, (∀ p₀ : S, ∀ v ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L V (chartAt ℂ p₀) v) → ∀ p₀ : S,
      ∀ v ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L₂ (fun q => -V q) (chartAt ℂ p₀) v := fun {V} h p₀ v hv => by
    refine (h p₀ v hv).trans_eq ?_
    have hneg : ∀ z : ℂ, chartVel ι L₂ (chartAt ℂ p₀) v z = -chartVel ι L (chartAt ℂ p₀) v z :=
      fun z => rfl
    simp only [surfaceTriple, hneg, hL₂]
    exact congrArg _ (htn _ _ _).symm
  -- band coordinates about the first circles
  have hra : ∀ i, (range fun θ : ℝ => a i (Circle.exp θ)) = range (a i) := fun i =>
    Circle.exp_surjective.range_comp (a i)
  obtain ⟨Γa, hΓa, hΓa0, hΓaz, hΓad⟩ := exists_isBand (γ := fun i θ => a i (Circle.exp θ)) hasm
    (fun i θ => by simp only [Circle.periodic_exp θ])
    (fun i θ => by
      rw [RegionIndex.curveVelocity_comp_exp (ha.contMDiff i)]
      exact ha.velocity_ne_zero i _)
    (fun i θ θ' h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ha.injective i h)
      exact ⟨m, by linarith⟩)
    (fun i j hij => by
      show Disjoint (range fun θ : ℝ => a i (Circle.exp θ)) (range fun θ : ℝ => a j (Circle.exp θ))
      rw [hra, hra]
      exact ha.disjoint hij)
    (isClosed_singleton (x := z))
    fun i => by
      rw [hra]
      exact disjoint_singleton_right.2 (hza i)
  have hΓaF : IsBandFamily {z} Γa := ⟨hΓa, hΓad, hΓaz⟩
  choose ξa hξa1 hξa using fun i => exists_bandSign hι hLc (hΓa i) hwι hsign
  choose ξ hξ1 hξ using fun i => exists_bandSign hι hLc (hb.isBand i) hwι hsign
  choose ξ' hξ'1 hξ' using fun i => exists_bandSign hι hLc (hb'.isBand i) hwι' hsign'
  have hneg : ∀ {Γ₀ : Fin g → ℝ × ℝ → S} {V : ∀ q : M, TangentSpace (𝓡 3) q} {ζ : ℤ} {i : Fin g}
      {p : ℝ × ℝ},
      0 < (ζ : ℝ) * triple (L (ι (Γ₀ i p)) (V (ι (Γ₀ i p)))) (bandVel ι L (Γ₀ i) p (1, 0))
        (bandVel ι L (Γ₀ i) p (0, 1)) →
      0 < (ζ : ℝ) * triple (L₂ (ι (Γ₀ i p)) (-V (ι (Γ₀ i p)))) (bandVel ι L₂ (Γ₀ i) p (1, 0))
        (bandVel ι L₂ (Γ₀ i) p (0, 1)) := fun {Γ₀ V ζ i p} h => by
    have e : ∀ v, bandVel ι L₂ (Γ₀ i) p v = -bandVel ι L (Γ₀ i) p v := fun v => rfl
    rwa [e, e, hL₂, htn]
  have hξw' := fun i p hp => bandSign_of_sign hι hsign hsign' (hξ i p hp)
  have hbc₀ : ∀ i, range (fun p => ι (b i p)) = G.circle i := fun i => by
    rw [← hGc i]
    exact (range_comp ι _).trans ((congrArg (ι '' ·) (hbr i)).trans (range_comp ι _).symm)
  have hbc₁ : ∀ i, range (fun p => ι (b' i p)) = G'.circle i := fun i => by
    rw [← hGc' i]
    exact (range_comp ι _).trans ((congrArg (ι '' ·) (hbr' i)).trans (range_comp ι _).symm)
  -- circle facts
  have hC : ∀ i, IsCompact (F.circle i) := fun i =>
    hFc i ▸ isCompact_range (hemb.continuous.comp (ha.continuous i))
  have hne : ∀ i, (F.circle i).Nonempty := fun i => hFc i ▸ range_nonempty _
  have hC₁ : ∀ i, IsCompact (F'.circle i) := fun i =>
    hFc' i ▸ isCompact_range (hemb.continuous.comp (ha.continuous i))
  have hne₁ : ∀ i, (F'.circle i).Nonempty := fun i => hFc' i ▸ range_nonempty _
  have hC₂ : ∀ i, IsCompact (G.circle i) := fun i =>
    hGc i ▸ isCompact_range (hemb.continuous.comp (hc.continuous i))
  have hne₂ : ∀ i, (G.circle i).Nonempty := fun i => hGc i ▸ range_nonempty _
  have hC₃ : ∀ i, IsCompact (G'.circle i) := fun i =>
    hGc' i ▸ isCompact_range (hemb.continuous.comp (hc'.continuous i))
  have hne₃ : ∀ i, (G'.circle i).Nonempty := fun i => hGc' i ▸ range_nonempty _
  have hmem : ∀ {b : Fin g → Circle → S} {C : Fin g → Set M},
      (∀ i, range (fun p => ι (b i p)) = C i) → ∀ {p : S} {i}, ι p ∈ C i ↔ p ∈ range (b i) :=
    fun {b C} h {p i} => by
      rw [← h i]
      exact ⟨fun ⟨q, hq⟩ => ⟨q, hinj hq⟩, fun ⟨q, hq⟩ => ⟨q, congrArg ι hq⟩⟩
  have hcd : Pairwise fun i j => Disjoint (F.circle i) (F.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (F.injective (tendsto_nhds_unique hqi.2 hqj.2))
  have hcd₁ : Pairwise fun i j => Disjoint (F'.circle i) (F'.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (F'.injective (tendsto_nhds_unique hqi.2 hqj.2))
  have hcd₂ : Pairwise fun i j => Disjoint (G.circle i) (G.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (G.injective (tendsto_nhds_unique hqi.2 hqj.2))
  have hcd₃ : Pairwise fun i j => Disjoint (G'.circle i) (G'.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (G'.injective (tendsto_nhds_unique hqi.2 hqj.2))
  -- the discs
  set T₀ : Set S := P ∪ ⋃ i, Γa i '' (univ ×ˢ Icc (-(3 / 4)) (3 / 4))
  have hT₀c : IsCompact T₀ := hP.union (isCompact_iUnion fun i => isCompact_image_band (hΓa i) _)
  have hT : IsClosed (ι '' T₀) := (hT₀c.image hemb.continuous).isClosed
  have hzT : ι z ∉ ι '' T₀ := by
    rintro ⟨p, hp, e⟩
    obtain rfl := hinj e
    rcases hp with hp | hp
    · exact hzP hp
    · obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 hp
      exact hΓaz i q ((abs_le.2 hq.2).trans_lt (by norm_num)) (e ▸ mem_singleton p)
  have hTP : ι '' P ⊆ ι '' T₀ := image_mono subset_union_left
  have hTΓa : ∀ i (p : ℝ × ℝ), |p.2| ≤ 3 / 4 → ι (Γa i p) ∈ ι '' T₀ := fun i p hp =>
    mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, abs_le.1 hp⟩, rfl⟩))
  have hTF : ∀ i, F.circle i ⊆ ι '' T₀ := fun i => by
    rw [← hFc i]
    rintro _ ⟨p, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective p
    show ι (a i (Circle.exp θ)) ∈ _
    rw [← hΓa0]
    exact hTΓa i (θ, 0) (by norm_num)
  have hTG : ∀ i, G.circle i ⊆ ι '' T₀ := fun i => by
    rw [← hbc₀ i]
    rintro _ ⟨p, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective p
    refine hTP (mem_image_of_mem _ ?_)
    rw [hb.apply_exp]
    exact hPΓ i (θ, 0) (by norm_num)
  have hTG' : ∀ i, G'.circle i ⊆ ι '' T₀ := fun i => by
    rw [← hbc₁ i]
    rintro _ ⟨p, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective p
    refine hTP (mem_image_of_mem _ ?_)
    rw [hb'.apply_exp]
    exact hPΓ' i (θ, f' i θ) ((hb'.bound i θ).trans (by norm_num))
  obtain ⟨O₁, O₂, O₃, D₃, hzO₁, hO₁₂, hO₂₃, hOD₃, hD₃T, hD₃c, hD₃l, hD₃p, hD₃n, hD₃log, hO₁, hO₂,
    hO₃, hext₁, hext₂, hext₃⟩ := exists_nested_discs hlev hlev' hT (hlvl z) hzT hTF hTG hTG'
  have hO₂D : O₂ ⊆ D₃ := hO₂₃.trans hOD₃
  -- the bands about the third system
  set X₀ : Set M := ι '' range x
  have hX₀ : IsCompact X₀ := ((finite_range x).image ι).isCompact
  obtain ⟨C₀, hC₀D, ε₃, hε₃, hthin₃⟩ := LowerFlow.Bands.exists_thinBands hι hemb hdι hrange₃
    hLc.neg hLi₂ hwι₂' hτ (hsign₂ hsign') hb'.isCurveFamily hbc₁ hb'.isBand
    hb'.differentiable hb'.periodic hb'.bound hb'.apply_exp hξ'1
    (fun i p hp => hneg (hξ' i p hp)) (hD₃c.union hX₀) fun k =>
    disjoint_left.2 fun q hq hqD => by
      rcases hqD with hqD | ⟨_, ⟨l, rfl⟩, rfl⟩
      · exact disjoint_left.1 hD₃T hqD (hTG' k hq)
      · exact hno _ _ _ _ ⟨_, hs l⟩ ⟨_, (ht' (πx.symm l)).trans (by rw [Equiv.apply_symm_apply])⟩
          ((hmem hGc').1 hq)
  obtain ⟨B'', hR₃, ho₃, hb₃, hε₃'⟩ := C₀.exists_shrink hε₃
  have hXc : IsClosed ((⋃ i, range (a i)) ∪ ⋃ j, range (c j)) :=
    ((isCompact_iUnion fun i => isCompact_range (ha.continuous i)).union
      (isCompact_iUnion fun i => isCompact_range (hc.continuous i))).isClosed
  obtain ⟨θy'', θq'', hθy'', hθq'', hjump''⟩ := B''.exists_angles_jumps hι hemb hdι hrange₃
    hLc.neg hLi₂ hτ (hsign₂ hsign') hc' hGc' hXc
    (fun p hp => hf p fun h => hp (h.elim (fun h => Or.inr (Or.inl h))
      fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl)) s' u'
    fun k θ hk => hjc' k θ (fun j hj => hk (Or.inl (mem_iUnion.2 ⟨j, hj⟩)))
      fun j hj => hk (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
  have hqy : ∀ k, ¬IsAngle (θq'' k) (θy'' k) := fun k ⟨n, hn⟩ => by
    have e : B''.param k (0, θy'' k) = B''.param k (0, θq'' k) := by
      rw [hn]
      exact B''.param_add_int k 0 _ n
    rw [hθy'', hθq'', hs', hu'] at e
    exact hno _ _ _ _ ⟨_, (ht (πy k)).trans (hinj e)⟩ ⟨_, hu k⟩ ⟨_, hu' k⟩
  obtain ⟨η'', ⟨hη''0, hη''⟩, hη''d⟩ := ((eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos)
    fun _ h => h).and (eventually_all.2 fun k => B''.eventually_disjoint_rect k (hqy k))).exists
  choose Uq hUq hUqe using fun k => (B''.band_spec k (θ := θq'' k) hη''0 hη'').2.2.1
  choose Uy hUy hUye using fun k => (B''.band_spec k (θ := θy'' k) hη''0 hη'').2.2.1
  -- the bands about the second system
  obtain ⟨C₂, hC₂D, ε₂, hε₂, hthin₂⟩ := LowerFlow.Bands.exists_thinBands hι hemb hdι hrange₂
    hLc.neg hLi₂ hwι₂ hτ (hsign₂ hsign) hb.isCurveFamily hbc₀ hb.isBand
    hb.differentiable hb.periodic hb.bound hb.apply_exp hξ1
    (fun i p hp => hneg (hξ i p hp)) hD₃c fun k => (hD₃T.mono_right (hTG k)).symm
  have hXc₂ : IsClosed ((⋃ i, range (a i)) ∪ ⋃ j, range (c' j)) :=
    ((isCompact_iUnion fun i => isCompact_range (ha.continuous i)).union
      (isCompact_iUnion fun i => isCompact_range (hc'.continuous i))).isClosed
  obtain ⟨θq', θx', hθq', hθx', hjump'⟩ := C₂.exists_angles_jumps hι hemb hdι hrange₂ hLc.neg hLi₂
    hτ (hsign₂ hsign) hc hGc hXc₂
    (fun p hp => hf p fun h => hp (h.elim (fun h => Or.inr (Or.inl h))
      fun h => h.elim Or.inl fun h => Or.inr (Or.inr h))) u t'
    fun k θ hk => hjc k θ (fun j hj => hk (Or.inl (mem_iUnion.2 ⟨j, hj⟩)))
      fun j hj => hk (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
  have hoband : IsOpen (⋃ k, B''.band k)ᶜ :=
    (isClosed_iUnion_of_finite fun k =>
      (B''.band_spec k (θ := 0) hη''0 hη'').1.isClosed).isOpen_compl
  have hxband : ∀ j, C₂.param j (0, θx' j) ∈ (⋃ k, B''.band k)ᶜ := fun j h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    refine disjoint_left.1 (hC₀D k) (Or.inr ?_) (hb₃ k hk)
    rw [hθx', ht']
    exact mem_image_of_mem _ (mem_range_self _)
  have hqU : ∀ j, C₂.param j (0, θq' j) ∈ Uq j := fun j => by
    rw [hθq', hu]
    refine ((hUqe j).le ?_).1
    have e := hθq'' j
    rw [hu'] at e
    exact e ▸ B''.param_mem_openRect j _ hη''0
  obtain ⟨η', ⟨hη'0, hη'⟩, hη'ε, hη'W⟩ := ((eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos)
    fun _ h => h).and ((eventually_of_mem (Ioc_mem_nhdsGT hε₂) fun _ h => h.2).and
      (eventually_all.2 fun j : Fin g => (C₂.eventually_rect_subset j hoband (hxband j)).and
        (C₂.eventually_rect_subset j (hUq j) (hqU j))))).exists
  obtain ⟨B', hR₂, ho₂, hb₂, hε₂'⟩ := C₂.exists_shrink hη'0
  have hp₂ : ∀ j, B'.param j = C₂.param j := fun j => by simp [LowerFlow.Bands.param, hR₂]
  have hrectq : ∀ j, B'.openRect j (θq' j) η' ⊆ B''.openRect j (θq'' j) η'' := fun j q hq =>
    have h := B'.openRect_subset_inter hR₂ hε₂' (hη'W j).2 hq
    (hUqe j).ge ⟨h.1, hlev'.ge (hlev.le h.2)⟩
  have hrectx : ∀ j k, Disjoint (G.rect j (B'.R j) (B'.ε j) (θx' j) η') (B''.band k) := fun j k =>
    disjoint_left.2 fun q hq hk =>
      B'.rect_subset hR₂ hε₂' (hη'W j).1 hq (mem_iUnion.2 ⟨k, hk⟩)
  choose Ux hUx hUxe using fun j => (B'.band_spec j (θ := θx' j) hη'0 hη').2.2.1
  choose Uq₂ hUq₂ hUq₂e using fun j => (B'.band_spec j (θ := θq' j) hη'0 hη').2.2.1
  -- the bands about the first system
  obtain ⟨C₁, hC₁D, ε₁, hε₁, hthin₁⟩ := LowerFlow.Bands.exists_thinBands hι hemb hdι hrange hLc
    hLi hwι hτ hsign ha hFc hΓa (f := fun _ _ => 0) (fun _ => differentiable_const _)
      (fun _ _ => rfl)
    (fun _ _ => by norm_num) (fun i t => (hΓa0 i t).symm) hξa1 hξa hD₃c fun k =>
      (hD₃T.mono_right (hTF k)).symm
  have hXc₁ : IsClosed ((⋃ i, range (c i)) ∪ ⋃ j, range (c' j)) :=
    ((isCompact_iUnion fun i => isCompact_range (hc.continuous i)).union
      (isCompact_iUnion fun i => isCompact_range (hc'.continuous i))).isClosed
  obtain ⟨θx, θy, hθx, hθy, hjump⟩ := C₁.exists_angles_jumps hι hemb hdι hrange hLc hLi hτ hsign ha
    hFc hXc₁ hf s t fun k θ hk => hja k θ (fun j hj => hk (Or.inl (mem_iUnion.2 ⟨j, hj⟩)))
      fun j hj => hk (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
  have hxU : ∀ i, C₁.param i (0, θx i) ∈ Ux (πx.symm i) := fun i => by
    refine ((hUxe _).le ?_).1
    have e := B'.param_mem_openRect (πx.symm i) (θx' (πx.symm i)) hη'0
    rw [hp₂, hθx', ht', Equiv.apply_symm_apply] at e
    rw [hθx, hs]
    exact e
  have hyU : ∀ i, C₁.param i (0, θy i) ∈ Uy (πy.symm i) := fun i => by
    refine ((hUye _).le ?_).1
    have e := B''.param_mem_openRect (πy.symm i) (θy'' (πy.symm i)) hη''0
    rw [hθy'', hs', Equiv.apply_symm_apply] at e
    rw [hθy, ht]
    exact e
  obtain ⟨η, ⟨hη0, hη⟩, hηε, hηW⟩ := ((eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos)
    fun _ h => h).and ((eventually_of_mem (Ioc_mem_nhdsGT hε₁) fun _ h => h.2).and
      (eventually_all.2 fun i : Fin g => (C₁.eventually_rect_subset i (hUx _) (hxU i)).and
        (C₁.eventually_rect_subset i (hUy _) (hyU i))))).exists
  obtain ⟨B, hR₁, ho₁, hb₁', hε₁'⟩ := C₁.exists_shrink hη0
  have hp₁ : ∀ i, B.param i = C₁.param i := fun i => by simp [LowerFlow.Bands.param, hR₁]
  choose Uy₁ hUy₁ hUy₁e using fun i => (B.band_spec i (θ := θy i) hη0 hη).2.2.1
  -- the bands of the second field about the first system
  obtain ⟨C₄, hC₄D, ε₄, hε₄, hthin₄⟩ := LowerFlow.Bands.exists_thinBands hι hemb hdι hrange₁ hLc
    hLi hwι' hτ hsign' ha hFc' hΓa (f := fun _ _ => 0) (fun _ => differentiable_const _)
      (fun _ _ => rfl)
    (fun _ _ => by norm_num) (fun i t => (hΓa0 i t).symm) hξa1
    (fun i p hp => bandSign_of_sign hι hsign hsign' (hξa i p hp)) hD₃c fun k =>
      (hD₃T.mono_right (hFc' k ▸ hFc k ▸ hTF k)).symm
  obtain ⟨B₁, hR₄, ho₄, hb₄, hε₄'⟩ := C₄.exists_shrink hε₄
  choose θy₁ hθy₁ using fun i : Fin g =>
    (B₁.mem_circle_iff_param hC₁ hne₁).1 ((hmem hFc').2 (⟨_, ht i⟩ : y i ∈ range (a i)))
  -- the height of the sides
  obtain ⟨d, ⟨hd0, hd⟩, ⟨U, hU, hqU₀, hUΓ, hUΓ', hturn⟩, htB, htB₁, htB', htB''⟩ :=
    ((eventually_of_mem
    (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)) fun _ h => h).and
      ((hcarry L₂ (fun q => -w' q) τ hLc.neg hτ (hsign₂ hsign') ξ ξ' hξ1 hξ'1
        (fun i p hp => hneg (hξw' i p hp)) fun i p hp => hneg (hξ' i p hp)).and
          ((hthin₁ B hR₁ ho₁ fun i => (hε₁' i).trans hηε).and ((hthin₄ B₁ hR₄ ho₄ hε₄').and
        ((hthin₂ B' hR₂ ho₂ fun i => (hε₂' i).trans hη'ε).and
          (hthin₃ B'' hR₃ ho₃ hε₃')))))).exists
  -- small rectangles inside small parts of the coordinates
  set Oa : Set (ℝ × ℝ) := {p | |p.2| < d}
  have hOao : IsOpen Oa := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hOas : ∀ p ∈ Oa, |p.2| < 1 := fun p hp => (show |p.2| < d from hp).trans (by linarith)
  obtain ⟨Wq, hWq, hWqe⟩ : ∃ W, IsOpen W ∧ ι '' U = W ∩ range ι := by
    obtain ⟨W, hW, hWe⟩ := hemb.isInducing.isOpen_iff.1 hU
    exact ⟨W, hW, by rw [← hWe, image_preimage_eq_inter_range]⟩
  obtain ⟨Wa, hWa, hWae⟩ := exists_isOpen_image_band hemb hΓaF hOao hOas
  have hqW : ∀ j, B'.param j (0, θq' j) ∈ Uq₂ j ∩ Wq := fun j => by
    refine ⟨((hUq₂e j).le (B'.param_mem_openRect j _ hη'0)).1, (hWqe.le ?_).1⟩
    rw [hp₂, hθq', hu]
    exact mem_image_of_mem _ (hqU₀ (mem_range_self j))
  have hyW : ∀ i, B₁.param i (0, θy₁ i) ∈ Uy₁ i ∩ Wa := fun i => by
    have e := hθy₁ i
    refine ⟨?_, (hWae.le ?_).1⟩
    · refine ((hUy₁e i).le ?_).1
      have e' := B.param_mem_openRect i (θy i) hη0
      rw [hp₁, hθy, ht] at e'
      rwa [e]
    · rw [e, ← ht i, ← hΓa0]
      exact mem_image_of_mem _ (mem_iUnion.2 ⟨i, (t i, 0), by simpa [Oa] using hd0, rfl⟩)
  obtain ⟨η₀, ⟨hη₀0, hη₀⟩, hη₀lt, hη₀W⟩ := ((eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos)
    fun _ h => h).and ((eventually_all.2 fun i : Fin g =>
      (eventually_of_mem (Ioo_mem_nhdsGT (B₁.ε_pos i)) fun _ h => h.2).and
        (eventually_of_mem (Ioo_mem_nhdsGT (B'.ε_pos i)) fun _ h => h.2)).and
      (eventually_all.2 fun i : Fin g =>
        (B₁.eventually_rect_subset i ((hUy₁ i).inter hWa) (hyW i)).and
          (B'.eventually_rect_subset i ((hUq₂ i).inter hWq) (hqW i))))).exists
  obtain ⟨B₁₀, hR₅, -, hb₅, hε₅'⟩ := B₁.exists_shrink hη₀0
  obtain ⟨B'₀, hR₆, -, hb₆, hε₆'⟩ := B'.exists_shrink hη₀0
  have htiny₁ : ∀ i, B₁₀.openRect i (θy₁ i) η₀ ⊆
      B.openRect i (θy i) η ∩ ι '' (⋃ k, Γa k '' Oa) := fun i q hq =>
    have h := B₁₀.openRect_subset_inter hR₅ hε₅' (hη₀W i).1 hq
    ⟨(hUy₁e i).ge ⟨h.1.1, hlF.le h.2⟩, hWae.ge ⟨h.1.2, hrange.ge (hlF.le h.2)⟩⟩
  have htiny₂ : ∀ j, B'₀.openRect j (θq' j) η₀ ⊆
      B'.openRect j (θq' j) η' ∩ ι '' U := fun j q hq =>
    have h := B'₀.openRect_subset_inter hR₆ hε₆' (hη₀W j).2 hq
    ⟨(hUq₂e j).ge ⟨h.1.1, h.2⟩, hWqe.ge ⟨h.1.2, hrange₂.ge h.2⟩⟩
  -- the lines miss the small rectangles
  have hoffq : ∀ p ∈ P \ U, ι p ∈ G.level \ (O₂ ∪ ⋃ j, B'₀.openRect j (θq' j) η₀) := fun p hp =>
    ⟨hrange₂.le (mem_range_self _), fun h => h.elim
      (fun h => disjoint_left.1 hD₃T (hO₂D h) (hTP (mem_image_of_mem _ hp.1))) fun h => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        obtain ⟨p', hp', e⟩ := (htiny₂ j hj).2
        exact hp.2 (hinj e ▸ hp')⟩
  have hlinea : ∀ i (t l e : ℝ) (σ : ℤ), l ∈ Icc (0 : ℝ) 1 → e ∈ Icc d (1 / 4) → σ = 1 ∨ σ = -1 →
      ι (Γa i (t, l * 0 + σ * e)) ∈ F'.level \ (O₁ ∪ ⋃ j, B₁₀.openRect j (θy₁ j) η₀) := by
    intro i t l e σ hl he hσ
    have h1 : |l * 0 + (σ : ℝ) * e| = e := by
      rcases hσ with rfl | rfl <;> simp [abs_of_pos (hd0.trans_le he.1)]
    refine ⟨hrange₁.le (mem_range_self _), fun h => h.elim (fun h =>
      disjoint_left.1 hD₃T (hO₂D (hO₁₂ h)) (hTΓa i _ (by dsimp only; linarith [he.2]))) fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    refine notMem_image_band hinj hΓaF hOas (by dsimp only; linarith [he.2]) (fun k hk => ?_)
      (htiny₁ j hj).2
    have hk' : |l * 0 + (σ : ℝ) * e| < d := hk
    linarith [he.1]
  -- the discs miss the bands
  have hdB : ∀ i, Disjoint D₃ (B.band i) := fun i => (hC₁D i).mono_right (hb₁' i)
  have hdB₁ : ∀ i, Disjoint D₃ (B₁.band i) := fun i => (hC₄D i).mono_right (hb₄ i)
  have hdB' : ∀ j, Disjoint D₃ (B'.band j) := fun j => (hC₂D j).mono_right (hb₂ j)
  have hdB'' : ∀ k, Disjoint D₃ (B''.band k) := fun k =>
    (hC₀D k).mono subset_union_left (hb₃ k)
  set N : M → ℤ := fun q => f (invFun ι q)
  have hloc : ∀ q ∈ F.level \ ((⋃ i, F.circle i) ∪ ((⋃ j, G.circle j) ∪ ⋃ k, G'.circle k)),
      ∀ᶠ r in 𝓝[F.level] q, N r = N q := by
    intro q hq
    obtain ⟨p, rfl⟩ := hrange.ge hq.1
    have hp : p ∉ (⋃ i, range (a i)) ∪ ((⋃ j, range (c j)) ∪ ⋃ j, range (c' j)) := fun h =>
      hq.2 (h.imp (fun h => mem_iUnion.2 ((mem_iUnion.1 h).imp fun _ => (hmem hFc).2)) fun h =>
        h.imp (fun h => mem_iUnion.2 ((mem_iUnion.1 h).imp fun _ => (hmem hGc).2))
          fun h => mem_iUnion.2 ((mem_iUnion.1 h).imp fun _ => (hmem hGc').2))
    rw [← hrange, ← hemb.map_nhds_eq, eventually_map]
    filter_upwards [hf p hp] with r hr
    simpa [N, leftInverse_invFun hinj _] using hr
  have hj : ∀ i θ, ¬IsAngle (θx i) θ → ¬IsAngle (θy i) θ →
      (∀ j, B.param i (0, θ) ∉ G.circle j) → (∀ k, B.param i (0, θ) ∉ G'.circle k) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), τ * (N (B.param i (δ, θ)) - N (B.param i (-δ, θ))) =
        B.o i * crossCount θ (θx i) (θy i) := by
    intro i θ hx hy hG hG'
    rw [hp₁, congrFun ho₁ i]
    refine hjump i θ hx hy fun p hp e => ?_
    rcases hp with hp | hp <;> obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    · exact hG j (by rw [hp₁, ← e]; exact (hmem hGc).2 hj)
    · exact hG' j (by rw [hp₁, ← e]; exact (hmem hGc').2 hj)
  have hj' : ∀ j θ, ¬IsAngle (θx' j) θ → ¬IsAngle (θq' j) θ →
      (∀ i, B'.param j (0, θ) ∉ F.circle i) → (∀ k, B'.param j (0, θ) ∉ G'.circle k) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), τ * (N (B'.param j (δ, θ)) - N (B'.param j (-δ, θ))) =
        -(B'.o j * crossCount θ (θx' j) (θq' j)) := by
    intro j θ hx hq hF hG'
    rw [hp₂, congrFun ho₂ j]
    filter_upwards [hjump' j θ hq hx fun p hp e => by
      rcases hp with hp | hp <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      · exact hF i (by rw [hp₂, ← e]; exact (hmem hFc).2 hi)
      · exact hG' i (by rw [hp₂, ← e]; exact (hmem hGc').2 hi)] with δ hδ
    rw [hδ]
    simp only [crossCount]
    ring
  have hj'' : ∀ k θ, ¬IsAngle (θq'' k) θ → ¬IsAngle (θy'' k) θ →
      (∀ i, B''.param k (0, θ) ∉ F.circle i) → (∀ j, B''.param k (0, θ) ∉ G.circle j) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), τ * (N (B''.param k (δ, θ)) - N (B''.param k (-δ, θ))) =
        -(B''.o k * crossCount θ (θq'' k) (θy'' k)) := by
    intro k θ hq hy hF hG
    filter_upwards [hjump'' k θ hy hq fun p hp e => by
      rcases hp with hp | hp <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      · exact hF i (e ▸ (hmem hFc).2 hi)
      · exact hG i (e ▸ (hmem hGc).2 hi)] with δ hδ
    rw [hδ]
    simp only [crossCount]
    ring
  have hseg : ∀ (τ' : ℝ) (q : M), segmentAt τ' ((-L q) (-w q)) ((-L q) (-w' q)) =
      segmentAt τ' (L q (w q)) (L q (w' q)) := fun τ' q => by simp
  let T : TriangleBands F F' G G' L :=
    { O₁ := O₁, O₂ := O₂, O₃ := O₃, D₃ := D₃, B := B, B₁ := B₁, B₁₀ := B₁₀, B' := B', B'₀ := B'₀
      B'' := B'', θx := θx, θy := θy, θy₁ := θy₁, θx' := θx', θq' := θq', θq'' := θq''
      θy'' := θy'', η := η, η' := η', η'' := η'', η₀ := η₀, N := N, c := τ
      η_mem := ⟨hη0, hη⟩, η'_mem := ⟨hη'0, hη'⟩, η''_mem := ⟨hη''0, hη''⟩
      η₀_mem := ⟨hη₀0, hη₀⟩
      isOpen_O₁ := hO₁, isOpen_O₂ := hO₂, isOpen_O₃ := hO₃, O₁_subset := hO₁₂
      O₂_subset := hO₂₃, O₃_subset := hOD₃, isCompact_D₃ := hD₃c
      D₃_subset := hD₃l, isPreconnected_rim := hD₃p
      nonempty_rim := hD₃n, exists_log := hD₃log, ext₁ := hext₁, ext₂ := hext₂, ext₃ := hext₃
      disjoint_B := hdB, disjoint_B₁ := hdB₁, disjoint_B' := hdB', disjoint_B'' := hdB''
      B₁₀_R := hR₅, B₁₀_lt := fun i => (hε₅' i).trans_lt (hη₀lt i).1
      B'₀_R := hR₆, B'₀_lt := fun i => (hε₆' i).trans_lt (hη₀lt i).2
      rect_x := fun i q hq =>
        have h := B.openRect_subset_inter hR₁ hε₁' (hηW i).1 hq
        mem_iUnion.2 ⟨πx.symm i, (hUxe _).ge ⟨h.1, hlev.ge h.2⟩⟩
      rect_y := fun i q hq =>
        have h := B.openRect_subset_inter hR₁ hε₁' (hηW i).2 hq
        mem_iUnion.2 ⟨πy.symm i, (hUye _).ge ⟨h.1, hlev'.ge h.2⟩⟩
      rect_y₁ := fun i q hq => (htiny₁ i hq).1, rect_q₀ := fun i q hq => (htiny₂ i hq).1
      rect_q := hrectq, disjoint_x := hrectx, disjoint_q_y := hη''d
      locallyConstant_N := hloc, jump := hj, jump' := hj', jump'' := hj''
      turns_lower := fun R hR hRp he i => (LowerFlow.Bands.hasEdgeTurns_iff_of_path hι hLc
        (hΓa i) hd0 hd
        (htB i) (htB₁ i) (hξa i) (fun p hp => bandSign_of_sign hι hsign hsign' (hξa i p hp))
        (fun t l e σ hl he hσ => ⟨hlinea i t l e σ hl he hσ, hlinea i t l e σ hl he hσ⟩) hR hRp).2
        (he i)
      turns_upper := fun R hR hRp he => by
        have hRp' : ∀ τ' ∈ Icc (0 : ℝ) 1,
            ∀ q ∈ G.level \ (O₂ ∪ ⋃ j, B'₀.openRect j (θq' j) η₀),
            IsSpinor (segmentAt τ' (L₂ q (-w q)) (L₂ q (-w' q))) (R (τ', q)) ∧ R (τ', q) ≠ 0 :=
          fun τ' hτ' q hq => by rw [hseg]; exact hRp τ' hτ' q hq
        have hat : ∀ l ∈ Icc (0 : ℝ) 1, ContinuousOn (fun q => R (l, q))
            (G.level \ (O₂ ∪ ⋃ j, B'₀.openRect j (θq' j) η₀)) := fun l hl =>
          hR.comp (f := fun q => (l, q)) (by fun_prop) fun q hq => ⟨hl, hq⟩
        have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
        have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
        have habs : ∀ {e : ℝ} {σ : ℤ}, e ∈ Icc d (1 / 4) → σ = 1 ∨ σ = -1 →
            |(σ : ℝ) * e| ≤ 1 / 4 := fun {e σ} he hσ => by
          rcases hσ with rfl | rfl <;> simpa [abs_of_pos (hd0.trans_le he.1)] using he.2
        have hside : ∀ j, HasSideTurns ι L₂ (Γ j) (ξ j) d fun q => R (1, q) := fun j =>
          (hasSideTurns_iff_of_path hι hLc.neg (hb.isBand j) (by rw [abs_of_pos hd0]; linarith)
            (fun t σ hσ => hoffq _ ⟨hPΓ j (t, σ * d)
              ((habs (left_mem_Icc.2 hd) hσ).trans (by norm_num)),
              hUΓ j t d σ (left_mem_Icc.2 hd) hσ⟩)
            (fun p hp => hneg (hξ j p hp)) (fun p hp => hneg (hξw' j p hp)) hR hRp').1
          ((htB' j (fun q => R (0, q)) _ (hat 0 h0)
            (fun q hq => by simpa [segmentAt] using hRp' 0 h0 q hq)
            fun t l e σ _ he hσ => hoffq _ (by
              rw [mul_zero, zero_add]
              exact ⟨hPΓ j (t, σ * e) ((habs he hσ).trans (by norm_num)),
                hUΓ j t e σ he hσ⟩)).1 (he j))
        have himg : ι '' (P \ U) ⊆ G.level \ (O₂ ∪ ⋃ j, B'₀.openRect j (θq' j) η₀) :=
          image_subset_iff.2 hoffq
        intro k
        refine (htB'' k (fun q => R (1, q)) _ (hat 1 h1)
          (fun q hq => by simpa [segmentAt] using hRp' 1 h1 q hq)
          fun t l e σ hl he hσ => hoffq _ ⟨hPΓ' k (t, l * f' k t + σ * e) ?_,
            hUΓ' k t l e σ hl he hσ⟩).2
          (hturn _ ((hat 1 h1).mono himg)
            (fun q hq => by simpa [segmentAt] using hRp' 1 h1 q (himg hq)) hside k)
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul l, abs_of_nonneg hl.1]
        linarith [(mul_le_of_le_one_left (abs_nonneg _) hl.2).trans (hb'.bound k t), habs he hσ] }
  refine ⟨T, ?_⟩
  obtain ⟨hX, hXo⟩ := liftX_spec T hlev hC hne hC₂ hne₂ hb₆ hzO₁ (hlvl z) (px := ι ∘ x) (π' := πx)
    (fun i => by rw [hp₁, hθx, hs]; rfl) fun j => by rw [hp₂, hθx', ht']; rfl
  obtain ⟨hY, hYo⟩ := liftY_spec T hlF hlev' hC₁ hne₁ hC₃ hne₃ hb₅ hzO₁ (hlvl z) (py := ι ∘ y)
    (π' := πy) hθy₁ fun k => by rw [hθy'', hs']; rfl
  exact ⟨hX, hY, hXo, hYo⟩

variable {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {H₁ H₂ : Set M} {x y : Fin g → S}
  {v v' : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **Tuples joined by a triangle have one class.** -/
theorem mk_eq_mk_of_triangle_coordinates
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hH : H₁ ∪ H₂ = univ)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = H₁ ∩ H₂)
    (ha : CurveFamily.IsCurveFamily a) (hc : CurveFamily.IsCurveFamily c)
    (hc' : CurveFamily.IsCurveFamily c')
    (hasm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hfin : ∀ i j, (range (a i) ∩ range (c j)).Finite)
    (hfin' : ∀ i j, (range (a i) ∩ range (c' j)).Finite)
    (hcc : ∀ i j, (range (c i) ∩ range (c' j)).Finite)
    (hw : IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ c j) w)
    (hw' : IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ c' j) w')
    {Γ Γ' : Fin g → ℝ × ℝ → S} {b b' : Fin g → Circle → S} {f' : Fin g → ℝ → ℝ}
    (hb : GraphCoordinates Γ (fun _ _ => 0) b) (hbr : ∀ i, range (b i) = range (c i))
    (hb' : GraphCoordinates Γ' f' b') (hbr' : ∀ i, range (b' i) = range (c' i))
    {P : Set S} (hP : IsCompact P) (hzP : z ∉ P)
    (hPΓ : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → Γ i p ∈ P)
    (hPΓ' : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → Γ' i p ∈ P)
    {q₀ : Fin g → S} (hcarry : CarriesTurns ι Γ Γ' f' P q₀)
    (hno : ∀ i j k p, p ∈ range (a i) → p ∈ range (c j) → p ∉ range (c' k))
    (hza : ∀ i, z ∉ range (a i)) {f : S → ℤ}
    (hf : ∀ p ∉ (⋃ i, range (a i)) ∪ ((⋃ j, range (c j)) ∪ ⋃ j, range (c' j)),
      ∀ᶠ q in 𝓝 p, f q = f p)
    (πx πy : Equiv.Perm (Fin g)) {s t u t' s' u' : Fin g → ℝ}
    (hs : ∀ k, a k (Circle.exp (s k)) = x k) (ht : ∀ k, a k (Circle.exp (t k)) = y k)
    (hu : ∀ k, c k (Circle.exp (u k)) = q₀ k)
    (ht' : ∀ k, c k (Circle.exp (t' k)) = x (πx k))
    (hs' : ∀ k, c' k (Circle.exp (s' k)) = y (πy k))
    (hu' : ∀ k, c' k (Circle.exp (u' k)) = q₀ k)
    (hja : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (c j)) →
      (∀ j, a k (Circle.exp θ) ∉ range (c' j)) → HasJump f (a k) θ (crossCount θ (s k) (t k)))
    (hjc : ∀ k θ, (∀ j, c k (Circle.exp θ) ∉ range (a j)) →
      (∀ j, c k (Circle.exp θ) ∉ range (c' j)) → HasJump f (c k) θ (crossCount θ (u k) (t' k)))
    (hjc' : ∀ k θ, (∀ j, c' k (Circle.exp θ) ∉ range (a j)) →
      (∀ j, c' k (Circle.exp θ) ∉ range (c j)) → HasJump f (c' k) θ (crossCount θ (s' k) (u' k)))
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v')
    (h : SpinBalls.IsBallChange w (ι z) (ι ∘ x) v)
    (h' : SpinBalls.IsBallChange w' (ι z) (ι ∘ y) v') :
    Manifold.VectorFieldClass.mk v hv = Manifold.VectorFieldClass.mk v' hv' := by
  obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨F', hFb', hFl', hFc'⟩ := exists_lowerFlow hw' hH
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  obtain ⟨G', hGb', hGl', hGc'⟩ := exists_lowerFlow (isCompatibleField_neg hw')
    ((union_comm _ _).trans hH)
  have hlev : G.level = F.level := by rw [hGl, hFl, inter_comm]
  have hlF : F'.level = F.level := hFl'.trans hFl.symm
  have hlev' : G'.level = F.level := by rw [hGl', hFl, inter_comm]
  have hrange' : range ι = F.level := hrange.trans hFl.symm
  have hbF : F'.below = F.below := hFb'.trans hFb.symm
  have hbG : G'.below = G.below := hGb'.trans hGb.symm
  have hcirc : ∀ {w₀ : ∀ q : M, TangentSpace (𝓡 3) q} {F₀ : LowerFlow w₀ g}
      {b : Fin g → Circle → S}, (∀ i, F₀.circle i = range (ι ∘ b i)) →
      ∀ i, range (fun p => ι (b i p)) = F₀.circle i := fun h i => (h i).symm
  have hFc := hcirc hFc
  have hFc' := hcirc hFc'
  have hGc := hcirc hGc
  have hGc' := hcirc hGc'
  obtain ⟨T, hX, hY, hXoff, hYoff⟩ := exists_triangleBands hι hemb hdι hrange'
    (continuous_frameMap he) (injective_frameMap he)
    (continuous_frame (continuous_frameMap he) hw.1.continuous)
    (continuous_frame (continuous_frameMap he) hw'.1.continuous) hlev hlF hlev' hbF ha hc hc' hasm
    hFc hFc' hGc hGc' hb hbr hb' hbr' hP hzP hPΓ hPΓ' hcarry hno hza hf πx πy hs ht hu ht' hs' hu'
      hja hjc hjc'
  have hzH : ι z ∈ H₁ ∩ H₂ := hrange.le (mem_range_self z)
  obtain ⟨v₁, hv₁, hv₁e, hv₁w⟩ := SpinBalls.exists_eqOn_compact hw 1 πx.symm (x := ι ∘ x)
    (fun k => ⟨Circle.exp (s k), congrArg ι (hs k)⟩)
    (fun k => ⟨Circle.exp (t' (πx.symm k)), by simp [ht']⟩) hzH hv h hX hXoff
  obtain ⟨v₂, hv₂, hv₂e, hv₂w⟩ := SpinBalls.exists_eqOn_compact hw' 1 πy.symm (x := ι ∘ y)
    (fun k => ⟨Circle.exp (t k), congrArg ι (ht k)⟩)
    (fun k => ⟨Circle.exp (s' (πy.symm k)), by simp [hs']⟩) hzH hv' h' hY hYoff
  rw [← hv₁e, ← hv₂e]
  have hC : ∀ {w₀ : ∀ q : M, TangentSpace (𝓡 3) q} {F₀ : LowerFlow w₀ g}
      {b : Fin g → Circle → S}, CurveFamily.IsCurveFamily b →
      (∀ i, range (fun p => ι (b i p)) = F₀.circle i) →
      (∀ i, IsCompact (F₀.circle i)) ∧ ∀ i, (F₀.circle i).Nonempty := fun hb h =>
    ⟨fun i => h i ▸ isCompact_range (hemb.continuous.comp (hb.continuous i)),
      fun i => h i ▸ range_nonempty _⟩
  have hinter : ∀ {w₀ w₁ : ∀ q : M, TangentSpace (𝓡 3) q} {F₀ : LowerFlow w₀ g}
      {G₀ : LowerFlow w₁ g} {b b' : Fin g → Circle → S},
      (∀ i, range (fun p => ι (b i p)) = F₀.circle i) →
      (∀ i, range (fun p => ι (b' i p)) = G₀.circle i) → ∀ i j,
      F₀.circle i ∩ G₀.circle j = ι '' (range (b i) ∩ range (b' j)) := fun h h' i j => by
    rw [image_inter hemb.injective, ← range_comp, ← range_comp, ← h i, ← h' j]
    rfl
  refine T.mk_eq_mk hlev hlF hlev' hbF hbG (hC ha hFc).1 (hC ha hFc).2 (hC ha hFc').1
    (hC ha hFc').2 (hC hc hGc).1 (hC hc hGc).2 (hC hc' hGc').1 (hC hc' hGc').2
    (fun i j => hinter hFc hGc i j ▸ (hfin i j).image ι)
    (fun i j => hinter hFc hGc' i j ▸ (hfin' i j).image ι)
    (fun i j => hinter hGc hGc' i j ▸ (hcc i j).image ι) ?_ he rfl hw.1.continuous
    hw'.1.continuous (by rw [hFb, hGb, hH]) (by rw [hFb, hGb, hFl]) hv₁ hv₂ hv₁w hv₂w
  intro i j k q hi hj hk
  obtain ⟨p, rfl⟩ := hrange'.ge hi.1
  rw [← hFc i] at hi
  rw [← hGc j] at hj
  rw [← hGc' k] at hk
  obtain ⟨p₁, e₁⟩ := hi
  obtain ⟨p₂, e₂⟩ := hj
  obtain ⟨p₃, e₃⟩ := hk
  exact hno i j k p ⟨p₁, hemb.injective e₁⟩ ⟨p₂, hemb.injective e₂⟩ ⟨p₃, hemb.injective e₃⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
