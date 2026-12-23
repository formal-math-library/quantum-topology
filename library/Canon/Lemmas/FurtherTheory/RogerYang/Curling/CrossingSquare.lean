/-
The double points of a lifted curve are crossings.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.AxisChart
import Canon.Lemmas.FurtherTheory.RogerYang.Shadow
import Canon.Lemmas.Teichmuller.SecantCut

/-!
# Double points of lifted curves

Let a smooth curve of a surface pass through a point twice, in two directions, and let a lift of the
curve through a local homeomorphism from the upper half-plane have a double point there.  Then the
two branches of the lift are the two axes of a square of the half-plane.

## Main results

* `FurtherTheory.RogerYang.exists_isCrossingSquare`: the double points of a lift are crossings.
* `FurtherTheory.RogerYang.IsGeneric.exists_isCrossingSquare`: the same for the curves of a
  generalized multicurve in general position.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein.KRel Skein.RogerYang Skein.RogerYang.Straighten UpperHalfPlane Topology

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {p : ℍ → S}
  {l : ℝ → ℍ} {s t : ℝ}

/-- **The double points of a lift are crossings.**  If the curve below passes the double point in
two directions, the two branches of the lift are the axes of a square. -/
theorem exists_isCrossingSquare (hι : IsOpenEmbedding ι) (hp : IsLocalHomeomorph p) {γ : ℝ → Sbar}
    (hs : ∀ᶠ u in 𝓝 s, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ u)
    (ht : ∀ᶠ u in 𝓝 t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ u)
    (ls : ContinuousAt l s) (lt : ContinuousAt l t) (es : ∀ᶠ u in 𝓝 s, ι (p (l u)) = γ u)
    (et : ∀ᶠ u in 𝓝 t, ι (p (l u)) = γ u) (h : l s = l t)
    (hli : LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ) : EuclideanSpace ℝ (Fin 2))]) :
    ∃ r g, Teichmuller.IsCrossingSquare l s t r g := by
  have : Nonempty S := ⟨p (l s)⟩
  obtain ⟨e, he, rfl⟩ := hp (l s)
  have hst : γ t = γ s := by rw [← et.self_of_nhds, ← es.self_of_nhds, h]
  obtain ⟨χ, hχ⟩ := exists_isEndChart (V := ∅) (γ s) (by simp)
  obtain ⟨κ, hκ, ρ, hρ, haxis⟩ := exists_axisChart hχ rfl hst hs ht hli
  -- the chart of the half-plane
  let E : OpenPartialHomeomorph ℍ Sbar := e ≫ₕ hι.toOpenPartialHomeomorph ι
  have hsE : l s ∈ E.source := by simpa [E] using he
  let F : OpenPartialHomeomorph ℂ ℍ := κ.symm ≫ₕ E.symm
  have hκ0 : κ.symm 0 = γ s := by simpa using (haxis 0 (by simpa using hρ)).1.2
  have h0 : (0 : ℂ) ∈ F.source := by
    refine ⟨by simpa using (haxis 0 (by simpa using hρ)).1.1, ?_⟩
    show κ.symm 0 ∈ E.target
    rw [hκ0, ← es.self_of_nhds]
    exact E.map_source hsE
  -- the lifts of the axes
  have key : ∀ {a : ℝ}, ContinuousAt l a → l a = l s → (∀ᶠ u in 𝓝 a, ι (e (l u)) = γ u) →
      ∀ᶠ x in 𝓝 (0 : ℝ), E.symm (γ (a + x)) = l (a + x) := by
    intro a ha has ea
    have hc : Tendsto (fun x : ℝ => a + x) (𝓝 0) (𝓝 a) := by
      simpa using (by fun_prop : Continuous fun x : ℝ => a + x).tendsto 0
    filter_upwards [hc.eventually (ea.and (ha (E.open_source.mem_nhds (has ▸ hsE))))] with x hx
    rw [← hx.1]
    exact E.left_inv hx.2
  have hF : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), (q.1 + q.2 * Complex.I : ℂ) ∈ F.source :=
    (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 + q.2 * Complex.I : ℂ)).continuousAt
      (F.open_source.mem_nhds (by simpa using h0))
  obtain ⟨r₁, hr₁, k₁⟩ := Metric.eventually_nhds_iff.1
    ((key ls rfl es).and (key lt h.symm et))
  obtain ⟨r₂, hr₂, k₂⟩ := Metric.eventually_nhds_iff.1 hF
  have hr : 0 < min ρ (min r₁ r₂) / 2 := half_pos (lt_min hρ (lt_min hr₁ hr₂))
  have hlt : ∀ x ∈ Icc (-(min ρ (min r₁ r₂) / 2)) (min ρ (min r₁ r₂) / 2),
      |x| < ρ ∧ |x| < r₁ ∧ |x| < r₂ := fun x hx => by
    have h1 := (abs_le.2 hx).trans_lt (half_lt_self (lt_min hρ (lt_min hr₁ hr₂)))
    rwa [lt_min_iff, lt_min_iff] at h1
  have hmem : ∀ q ∈ Icc (-(min ρ (min r₁ r₂) / 2)) (min ρ (min r₁ r₂) / 2) ×ˢ
      Icc (-(min ρ (min r₁ r₂) / 2)) (min ρ (min r₁ r₂) / 2),
      (q.1 + q.2 * Complex.I : ℂ) ∈ F.source := fun q hq => k₂ <| by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨(hlt _ hq.1).2.2, (hlt _ hq.2).2.2⟩
  refine ⟨_, fun q => F (q.1 + q.2 * Complex.I), hr, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact F.continuousOn.comp (by fun_prop) hmem
  · intro q hq q' hq' e'
    have h1 := F.injOn (hmem q hq) (hmem q' hq') e'
    exact Prod.ext (by simpa using congrArg Complex.re h1) (by simpa using congrArg Complex.im h1)
  · obtain ⟨h1, h2, -⟩ := hlt x hx
    show E.symm (κ.symm _) = _
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [(haxis x h1).1.2]
    exact (k₁ (by simpa using h2)).1
  · obtain ⟨h1, h2, -⟩ := hlt x hx
    show E.symm (κ.symm _) = _
    simp only [Complex.ofReal_zero, zero_add]
    rw [(haxis x h1).2.2]
    exact (k₁ (by simpa using h2)).2

/-- **The double points of a lifted curve of a multicurve are crossings**, for curves in general
position and points off the punctures. -/
theorem IsGeneric.exists_isCrossingSquare {V : Set Sbar} {n m : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar}
    (hgen : IsGeneric V K) (hK : IsShadow V K) (hι : IsOpenEmbedding ι) (hp : IsLocalHomeomorph p)
    {κ : Fin n ⊕ Fin m} (hl : ContinuousOn l (interior (coreDom (n := n) (m := m) κ)))
    (he : ∀ u ∈ interior (coreDom (n := n) (m := m) κ), ι (p (l u)) = K κ u)
    (hs : s ∈ interior (coreDom (n := n) (m := m) κ))
    (ht : t ∈ interior (coreDom (n := n) (m := m) κ)) (h : l s = l t)
    (hst : ¬SameParam κ κ s t) : ∃ r g, Teichmuller.IsCrossingSquare l s t r g := by
  have hsm : ∀ u ∈ interior (coreDom (n := n) (m := m) κ), ∀ᶠ w in 𝓝 u,
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (K κ) w := fun u hu => by
    filter_upwards [isOpen_interior.eventually_mem hu] with w hw
    cases κ with
    | inl i => exact (hK.contMDiff i).contMDiffAt
    | inr j => exact (hK.arcs.contMDiffOn j).contMDiffAt (mem_interior_iff_mem_nhds.1 hw)
  have hV : ∀ u ∈ interior (coreDom (n := n) (m := m) κ), K κ u ∉ V := by
    intro u hu
    cases κ with
    | inl i => exact hK.notMem i u
    | inr j =>
      rw [coreDom_inr, interior_Icc] at hu
      rw [hK.arcs.mem_iff j u (Ioo_subset_Icc_self hu)]
      exact not_or.2 ⟨hu.1.ne', hu.2.ne⟩
  have hev : ∀ u ∈ interior (coreDom (n := n) (m := m) κ), ∀ᶠ w in 𝓝 u, ι (p (l w)) = K κ w :=
    fun u hu => (isOpen_interior.eventually_mem hu).mono he
  exact RogerYang.exists_isCrossingSquare hι hp (hsm s hs) (hsm t ht)
    (hl.continuousAt (isOpen_interior.mem_nhds hs)) (hl.continuousAt (isOpen_interior.mem_nhds ht))
    (hev s hs) (hev t ht) h (hgen.transversal κ κ s (interior_subset hs) t (interior_subset ht)
      (by rw [← he s hs, ← he t ht, h]) hst (hV s hs))

end FurtherTheory.RogerYang
