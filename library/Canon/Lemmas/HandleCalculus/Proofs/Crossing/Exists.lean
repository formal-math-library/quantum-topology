/-
A single zero of index one gives a saddle between a lower and an upper cut.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Strip
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Box
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.OrbitMap
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Saddle
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Limits
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# A single zero of index one

If a pseudo-gradient of a tame Morse function has one zero, of index one, and two standard cuts
pass below and above it, then the orbits which miss the lower cut come from the zero and those
which miss the upper one go to it.  So a narrow box at the zero and the orbit maps of the two
levels are a saddle between them.

## Main results

* `HandleCalculus.linFlow_split`: the linear flow of index one in split coordinates;
* `HandleCalculus.exists_isSaddleBetween`: the saddle between two cuts.
-/

open Set Filter Function Manifold Canon Canon.FlowHandle BordismPresentation.Signature
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

/-- The three-dimensional model space. -/
private abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- In split coordinates the linear flow of index one is the flow of boxes. -/
theorem linFlow_split (t : ℝ) (q : ℝ × V3) :
    linFlow 1 t (Strip.split q) = Strip.split (boxFlow t q) := by
  ext l
  refine Fin.cases ?_ (fun j => ?_) l <;>
    simp [Strip.split, Strip.splitLinear, morseSign, smul_eq_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace V3 N₀] [IsManifold (𝓡 3) ∞ N₀]
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace V3 N₁] [IsManifold (𝓡 3) ∞ N₁]
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {p : M}

/-- At a linear zero of index one of a pseudo-gradient a narrow box can be taken positive. -/
theorem exists_positive_narrowBox {f : M → ℝ} (hP : IsPseudoGradient f X)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hφ : IsFlowOf φ X) (hp : IsLinearZero X p 1)
    (oM : Manifold.Orientation (𝓡 4) M) :
    ∃ c : ℝ × V3 → M, IsNarrowBox φ c p ∧
      (lineOrientation.prod (Manifold.Orientation.euclidean 3)).PreservesAt oM c 0 := by
  obtain ⟨e, he⟩ := hp.exists_chart
  obtain ⟨c₀, hc₀, hc₀p⟩ :=
    exists_isFlowBox_chart hP.contMDiff_field hφ he Strip.split linFlow_split
  obtain ⟨s, -, hc⟩ := exists_narrowBox hP hf hφ hc₀ hc₀p
  set c := fun q => c₀ (s • q)
  set o := lineOrientation.prod (Manifold.Orientation.euclidean 3)
  have hloc : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ c (0 : ℝ × V3) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hc.isFlowBox.isLocalDiffeomorphAt 0 zero_mem_boxDomain
  rcases Manifold.Orientation.preservesAt_or_neg o oM
    (hloc.mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
  · exact ⟨c, hc, h⟩
  -- otherwise compose with a reflection of the expanding space
  set v : V3 := EuclideanSpace.single 0 1
  have hv : v ≠ 0 := fun h0 => one_ne_zero (α := ℝ) (by simpa [v] using congrArg (fun w => w 0) h0)
  set R : V3 ≃ₗᵢ[ℝ] V3 := (Submodule.span ℝ {v})ᗮ.reflection
  set L : (ℝ × V3) ≃L[ℝ] (ℝ × V3) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr R.toContinuousLinearEquiv
  have hm : ∀ q, L q ∈ (boxDomain : Set (ℝ × V3)) ↔ q ∈ boxDomain := fun q => by
    show ‖q.1‖ < 2 ∧ ‖R q.2‖ < 2 ↔ _
    rw [R.norm_map]
    rfl
  have hL : ∀ t q, boxFlow t (L q) = L (boxFlow t q) := fun t q => by
    refine Prod.ext rfl ?_
    show Real.exp t • R q.2 = R (Real.exp t • q.2)
    rw [map_smul]
  refine ⟨fun q => c (L q), ⟨⟨fun q hq => ?_, fun q hq q' hq' h' => ?_, fun q hq t ht => ?_⟩,
    ?_, fun q hq q' hq' t h' => ?_⟩, ?_⟩
  · exact (L.toDiffeomorph.isLocalDiffeomorph q).comp (K := 𝓡 4) (P := M) (g := c)
      (hg := hc.isFlowBox.isLocalDiffeomorphAt _ ((hm q).2 hq))
  · exact L.injective (hc.isFlowBox.injOn ((hm q).2 hq) ((hm q').2 hq') h')
  · show φ t (c (L q)) = c (L (boxFlow t q))
    rw [hc.isFlowBox.flow_eq _ ((hm q).2 hq) t (by rw [hL]; exact (hm _).2 ht), hL]
  · show c (L 0) = p
    rw [map_zero]
    exact hc.center
  · have := hc.eq_boxFlow _ ((hm q).2 hq) _ ((hm q').2 hq') t h'
    rw [hL] at this
    exact L.injective this
  · have hR : (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.Orientation.euclidean 3)
        R 0 := Manifold.Orientation.euclidean_reverses_reflection v hv 0
    have hRd : MDifferentiableAt (𝓡 3) (𝓡 3) R 0 :=
      (R.toContinuousLinearEquiv.differentiableAt).mdifferentiableAt
    have hσ : o.PreservesAt (-o) (Prod.map id R) ((0 : ℝ), (0 : V3)) := by
      show (lineOrientation.prod _).PreservesAt (-(lineOrientation.prod _)) _ _
      rw [← Manifold.Orientation.prod_neg]
      exact Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _) hR
        mdifferentiableAt_id hRd
    have h0 : Prod.map (id : ℝ → ℝ) R ((0 : ℝ), (0 : V3)) = 0 := by simp
    have h' : (-o).PreservesAt oM c (Prod.map (id : ℝ → ℝ) R ((0 : ℝ), (0 : V3))) := by
      rw [h0]
      have h2 := Manifold.Orientation.preservesAt_neg_neg_iff.2 h
      rwa [Manifold.Orientation.neg_neg] at h2
    have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) c
        (Prod.map (id : ℝ → ℝ) R ((0 : ℝ), (0 : V3))) := by
      rw [h0]
      exact hloc.mdifferentiableAt (by simp)
    exact Manifold.Orientation.PreservesAt.comp (g := c) (f := Prod.map id R) h' hσ hd
      (mdifferentiableAt_id.prodMap hRd)

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- A narrow box is left by the orbit of one of its points only along the linear flow, so the
point is on a plane if a point of its orbit in the box is. -/
theorem IsNarrowBox.fst_eq_zero_of_flow {c : ℝ × V3 → M} (h : IsNarrowBox φ c p) {q q' : ℝ × V3}
    (hq : q ∈ boxDomain) (hq' : q' ∈ boxDomain) {t : ℝ} (e : φ t (c q) = c q') :
    (q'.1 = 0 → q.1 = 0) ∧ (q'.2 = 0 → q.2 = 0) := by
  rw [h.eq_boxFlow q hq q' hq' t e]
  simp [smul_eq_mul]

/-- **The saddle between two cuts.**  A pseudo-gradient of a tame Morse function with one zero,
of index one, has a saddle between the orbit maps of standard cuts below and above the zero. -/
theorem exists_isSaddleBetween {E : Ends 4 M} {f : M → ℝ} (hX : E.IsGradient f X)
    (hf : E.IsMorse f) (hφ : IsFlowOf φ X) (hp : IsLinearZero X p 1)
    (huniq : ∀ q, X q = 0 → q = p) {h₀ h₁ : M → ℝ} {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : IsLevelSection (m := 3) X h₀ j₀) (hj₁ : IsLevelSection (m := 3) X h₁ j₁)
    (hs₀ : E.IsStdCut h₀) (hs₁ : E.IsStdCut h₁) (h0p : 0 < h₀ p) (h1p : h₁ p < 0)
    {oM : Manifold.Orientation (𝓡 4) M} {o₀ : Manifold.Orientation (𝓡 3) N₀}
    {o₁ : Manifold.Orientation (𝓡 3) N₁}
    (ho₀ : ∀ z, (lineOrientation.prod o₀).PreservesAt oM (orbitMap φ j₀) (0, z))
    (ho₁ : ∀ z, (lineOrientation.prod o₁).PreservesAt oM (orbitMap φ j₁) (0, z)) :
    ∃ (c : ℝ × V3 → M) (δ : ℝ),
      IsSaddleBetween X φ c (orbitMap φ j₀) (orbitMap φ j₁) δ oM o₀ o₁ := by
  obtain ⟨c, hc, hco⟩ := exists_positive_narrowBox hX.pseudo hf.isMorse.1 hφ hp oM
  have hp0 : X p = 0 := hp.field_eq_zero
  have hlow : ∀ x, x ∈ range (orbitMap φ j₀) ↔ ¬Tendsto (fun t => φ t x) atBot (𝓝 p) := fun x => by
    rw [hj₀.range_orbitMap hφ, hX.mem_crossed_iff hf hφ hj₀.isFlowCut hs₀]
    refine ⟨fun h hx => h0p.not_gt (h.1 p hp0 hx), fun hn => ⟨fun a ha hta => ?_, fun b hb _ => ?_⟩⟩
    · exact absurd (huniq a ha ▸ hta) hn
    · exact huniq b hb ▸ h0p
  have hhigh : ∀ x, x ∈ range (orbitMap φ j₁) ↔ ¬Tendsto (fun t => φ t x) atTop (𝓝 p) := fun x => by
    rw [hj₁.range_orbitMap hφ, hX.mem_crossed_iff hf hφ hj₁.isFlowCut hs₁]
    refine ⟨fun h hx => h1p.not_gt (h.2 p hp0 hx), fun hn => ⟨fun a ha _ => ?_, fun b hb htb => ?_⟩⟩
    · exact huniq a ha ▸ h1p
    · exact absurd (huniq b hb ▸ htb) hn
  refine ⟨c, 1, hφ, hc.isFlowBox, hco, hj₀.isLocalDiffeomorph_orbitMap hφ rfl,
    hj₀.injective_orbitMap hφ, flow_orbitMap hφ, hj₀.preserves_orbitMap hφ rfl ho₀,
    hj₁.isLocalDiffeomorph_orbitMap hφ rfl, hj₁.injective_orbitMap hφ, flow_orbitMap hφ,
    hj₁.preserves_orbitMap hφ rfl ho₁, fun q hq => ?_, fun q hq => ?_, fun x hx => ?_,
    fun x hx => ?_, one_pos, le_rfl, fun q q' t h1 h2 h3 h4 => ?_⟩
  · rw [hlow, not_iff_not, hc.tendsto_atBot_iff hφ]
    exact ⟨fun ⟨t, q', hq', h0, e⟩ => (hc.fst_eq_zero_of_flow hq hq' e).1 h0,
      fun h0 => ⟨0, q, hq, h0, hφ.map_zero _⟩⟩
  · rw [hhigh, not_iff_not, hc.tendsto_atTop_iff hφ]
    exact ⟨fun ⟨t, q', hq', h0, e⟩ => (hc.fst_eq_zero_of_flow hq hq' e).2 h0,
      fun h0 => ⟨0, q, hq, h0, hφ.map_zero _⟩⟩
  · exact (hc.tendsto_atBot_iff hφ).1 (not_not.1 (mt (hlow x).2 hx))
  · exact (hc.tendsto_atTop_iff hφ).1 (not_not.1 (mt (hhigh x).2 hx))
  · exact hc.eq_boxFlow q ⟨by linarith, by linarith⟩ q' ⟨by linarith, by linarith⟩ t

end HandleCalculus

end
