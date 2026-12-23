/-
A host of the changes of a crossing whose homology has a basis made by two tubes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.LinkGrading
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.SmallGround
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Proofs.AnyChart
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.ShortSurfaces
import Canon.Lemmas.FurtherProofs.SingularCube.Tubes.HasTubes
import Canon.Lemmas.FurtherProofs.SkeinTriangle.HopfTorus
import Canon.Lemmas.FurtherProofs.SkeinTriangle.LetterHost
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Letters
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckBasis

/-!
# A basis made by the maps of a neck

The two strands of a picture of a crossing belong to two circles, which are added to a Hopf link.
Tubes lead from these circles to a component of the Hopf link, and they take one class to a basis of
the homology.  If a neck goes round the tubes, then they act by combinations of the maps which count
solutions outside of the neck.

## Main result

* `FurtherProofs.SkeinTriangle.exists_isHost_basis`: **a model of the maps of a neck**.
-/

open scoped ContDiff Quaternion Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold SingularCube

/-- There is a slice for each link, with a given slice for one link. -/
private theorem exists_slices {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    {G : Ground Y} (N : G.LinkSlice FloerSlice) {p : Set Y → Prop}
    (h : ∀ L, p L → ∃ K : G.LinkSlice FloerSlice, K.link.zeros = L) :
    ∃ σ : Set Y → G.LinkSlice FloerSlice, (∀ L, p L → (σ L).link.zeros = L) ∧
      σ N.link.zeros = N := by
  classical
  have : Nonempty (G.LinkSlice FloerSlice) := ⟨N⟩
  choose! σ hσ using h
  refine ⟨update σ N.link.zeros N, fun L hL => ?_, update_self _ _ _⟩
  obtain rfl | h := eq_or_ne L N.link.zeros
  · rw [update_self]
  · rw [update_of_ne h, hσ L hL]

/-- A tube inside a neck acts by a combination of the maps of the neck. -/
private theorem exists_eq_homologyMap {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] {G : Ground Y} {O U L₀ L : Set Y} {σ : Set Y → G.LinkSlice FloerSlice}
    {hO : IsOpen O} {hGO : closure G.region ⊆ O} {hOU : O ⊆ U}
    {hL₀ : ∀ y ∈ O, y ∈ L₀ ↔ y ∈ G.link.zeros}
    {hσ : ∀ L, SingularCube.IsLink U L₀ L → (σ L).link.zeros = L} (hL : IsLink U L₀ L)
    {β : ℂ × ℝ → Y} {m θ : (Ground.linkGroups hO hGO hOU hL₀ σ hσ).Group L →+
      (Ground.linkGroups hO hGO hOU hL₀ σ hσ).Group L}
    (hm : (Ground.linkGroups hO hGO hOU hL₀ σ hσ).IsMap (tubeSurface β L) (-3) 3 L L m)
    (hθ : ∃ s : ℤˣ, ∀ y, θ y = s • m y) {J : FloerSlice}
    {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × (σ L).slice.Space)}
    {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {g : ℝ × (σ L).slice.Space → ℝ} {β' δ : ℝ}
    (h : IsInnerNeck (σ L).slice J c n g β' δ) (hJ : J.IsEven)
    (hg : ∀ y ∈ range β, ∀ t, |t| ≤ 1 → g (t, (σ L).point.symm y) ≤ -(1 / 2))
    {R : Bordism (Sum.elim (fun _ : Unit => (σ L).slice) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => (σ L).slice) noSlice)} {r r' b} (hR : R.IsOuter c n g β')
    (hb : R.IsCount r r' b) :
    ∃ x : J.Generator → ℤ, θ = FloerSlice.homologyMap (∑ η, x η • outsideMatrix b η) := by
  have hβ := h.pos_left
  obtain ⟨D, m', hm', ⟨s', hs'⟩, hD⟩ :=
    hm.exists_short (c := -(β' + 2)) (d := β' + 2) (by linarith) (by linarith)
  obtain ⟨s, hs⟩ := hθ
  have h0 : ∃ s : ℤˣ, ∀ y, θ y = s • m' y :=
    ⟨s * s', fun y => by rw [hs, hs', smul_smul, mul_assoc, Int.units_mul_self, mul_one]⟩
  refine h.exists_eq_homologyMap hJ (hm'.2.of_smul h0) (by linarith) (by linarith)
    (fun t _ y hy => ?_) hR hb
  rw [hσ L hL]
  rcases le_or_gt t (-1) with h1 | h1
  · exact (hD t).2.1 h1 _
  rcases le_or_gt 1 t with h2 | h2
  · exact (hD t).2.2 h2 _
  obtain ⟨u, -, hu⟩ := (hD t).1
  have h3 : (σ L).point y ∉ range β := fun h3 => by
    have h4 := hg _ h3 t (abs_le.2 ⟨h1.le, h2.le⟩)
    rw [Homeomorph.symm_apply_apply] at h4
    linarith
  refine (hu _).trans ⟨?_, fun h4 => .inl ⟨h4, fun ⟨p, _, h5⟩ => h3 ⟨p, h5⟩⟩⟩
  rintro (h4 | ⟨z, -, h4, -⟩)
  exacts [h4.1, (h3 ⟨_, h4⟩).elim]

/-- The part of the solid torus under a plane, which a disk can avoid. -/
private theorem exists_isCompact {j : ZMod 3} {ε m M δ : ℝ} {κ : ℂ × ℝ → Circle × ℂ} {f : ℂ → ℝ}
    {C : Bool → Set ℂ} {a : Bool → ℂ} {O : Set ℂ} {w : ℂ} {g η : ℂ → ℝ}
    (h : IsLetterChart j ε m M δ κ f C a O w g η) (hε : 0 < ε) :
    ∃ X : Set (Circle × ℂ), IsCompact X ∧
      (∀ x ∈ X, 0 < (x.1 : ℂ).im ∨ 0 ≤ (x.1 : ℂ).re ∧ ∀ r : ℝ, 0 ≤ r → x.2 ≠ r) ∧
      (∀ z, ∀ u ≤ δ, κ (z, u) ∈ X) ∧ ∀ᶠ z in 𝓝 w, ∀ u, κ (z, u) ∈ X := by
  obtain ⟨b, hb, hN⟩ := h.exists_lt_im
  have hc {S : Set (ℂ × ℝ)} : IsCompact (closure (κ '' S)) :=
    (isCompact_place hε M).closure_of_subset (image_subset_iff.2 fun p _ => h.mem_place p)
  refine ⟨closure (κ '' {p | p.2 ≤ δ}) ∪ closure (κ '' {p | ∀ u, b < ((κ (p.1, u)).1 : ℂ).im}),
    hc.union hc, ?_, fun z u hu => .inl (subset_closure ⟨(z, u), hu, rfl⟩),
    hN.mono fun z hz u => .inr (subset_closure ⟨(z, u), hz, rfl⟩)⟩
  rintro x (hx | hx)
  · refine .inr ⟨?_, fun r hr h1 => h.disjoint_closure.le_bot ⟨hx, r, hr, h1⟩⟩
    refine closure_minimal ?_ (isClosed_le continuous_const (Complex.continuous_re.comp
      (continuous_subtype_val.comp continuous_fst))) hx
    rintro _ ⟨p, -, rfl⟩
    exact (h.re_pos p).le
  · refine .inl (hb.trans_le (closure_minimal ?_ (isClosed_le continuous_const
      (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst))) hx))
    rintro _ ⟨p, hp, rfl⟩
    exact (hp p.2).le

private theorem injOn_vertProj_unknot : InjOn Diagram.vertProj Knot.unknot.carrier := by
  have hz {p} (hp : p ∈ Knot.unknot.carrier) : p 2 = 0 := by
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    rfl
  intro p hp q hq h
  ext i
  fin_cases i
  exacts [congrArg (· 0) h, congrArg (· 1) h, (hz hp).trans (hz hq).symm]

private theorem vertProj_deriv_unknot_ne_zero (s : ℝ) :
    Diagram.vertProj (deriv (Knot.unknot 0) s) ≠ 0 := fun h => by
  rw [show Knot.unknot 0 = Knot.unknotCurve from rfl, (Knot.hasDerivAt_unknotCurve s).deriv] at h
  have h0 : -Real.sin s = 0 := congrArg (· 0) h
  have h1 : Real.cos s = 0 := congrArg (· 1) h
  nlinarith [Real.sin_sq_add_cos_sq s]

/-- **A model of the maps of a neck.**  A link in the 3-sphere shows the picture `d - 1` in a ball.
Let a neck go round this ball and the core.  Two combinations of the maps which count solutions
outside of the neck take one cycle to a basis of the homology, and their squares vanish on it. -/
theorem exists_isHost_basis (Q : SaddleEquations) (d : ZMod 3) {m : ℝ} (hm : 5 ≤ m) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ (G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (N : G.LinkSlice FloerSlice) (Ψ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsHost N.slice.bundle G.base N.link N.point ε m Ψ ∧ ShowsPicture Q d N.link ε m Ψ ∧
      ∀ {J : FloerSlice} {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.slice.Space)}
        {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {g : ℝ × N.slice.Space → ℝ} {β δ : ℝ},
        IsInnerNeck N.slice J c n g β δ → J.IsEven →
        (∀ x ∈ innerPlace ε, ∀ t, |t| ≤ 1 → g (t, N.point.symm (Ψ x)) ≤ -(1 / 2)) →
        ∀ {R : Bordism (Sum.elim (fun _ : Unit => N.slice) fun _ : Unit => J)
          (Sum.elim (fun _ : Unit => N.slice) noSlice)} {r r' b}, R.IsOuter c n g β →
          R.IsCount r r' b → ∃ (x : Bool → J.Generator → ℤ) (a : N.slice.Chain),
            N.slice.boundary a = 0 ∧
            let T (i : Bool) : AddMonoid.End N.slice.Chain := ∑ θ, x i θ • neckMap b θ
            (∀ y, N.slice.boundary y = 0 → ∃ (s₀ s₁ s₂ s₃ : ℤ) (z : N.slice.Chain), y =
              s₀ • a + s₁ • T false a + s₂ • T true a + s₃ • T false (T true a) +
                N.slice.boundary z) ∧
            (∀ (s₀ s₁ s₂ s₃ : ℤ) (z : N.slice.Chain), s₀ • a + s₁ • T false a + s₂ • T true a +
              s₃ • T false (T true a) = N.slice.boundary z → s₀ = 0 ∧ s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0) ∧
            (∀ i, ∃ z, T i (T i a) = N.slice.boundary z) ∧
            ∃ (s : ℤˣ) (z : N.slice.Chain), T true (T false a) =
              s • T false (T true a) + N.slice.boundary z := by
  have := connectedSpace_sphere 3
  obtain ⟨M, -, ε₀, hε₀, H⟩ := exists_isLetterChart (d - 1) hm
  refine ⟨min ε₀ (1 / (4 * (m + 1))), lt_min hε₀ (by positivity), fun ε hε hε' => ?_⟩
  obtain ⟨δ, κ, f, C, a, O, w, g, η, h⟩ := H ε hε (hε'.trans (min_le_left _ _))
  have hεm : 2 * ε * (m + 1) < 1 := by
    have h1 := hε'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  -- the Hopf link, whose disk is turned
  obtain ⟨v, D, Ψ, τ, hτ, hD, hτK, hX⟩ := exists_isRingTube_unknot
  obtain ⟨X, hXc, hX', hXκ, hXw⟩ := exists_isCompact h hε
  obtain ⟨v', D', hD', hD'', hDX⟩ := hX hXc hX'
  have hU : IsOpen (τ '' X)ᶜ :=
    (hXc.image hτ.isLocalDiffeomorph.contMDiff.continuous).isClosed.isOpen_compl
  have hDU : D' '' closedBall 0 1 ⊆ (τ '' X)ᶜ := disjoint_left.1 hDX
  have hUκ (z : ℂ) (u : ℝ) (hu : u ≤ δ) : τ (κ (z, u)) ∉ (τ '' X)ᶜ :=
    not_not.2 (mem_image_of_mem τ (hXκ z u hu))
  have hΓU : D.arcLink.arc '' Icc 0 1 ⊆ (τ '' X)ᶜ := by
    rw [← hD'']
    rintro _ ⟨s, hs, rfl⟩
    refine hDU ⟨s, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact hs.2
  obtain ⟨G, N, hb, hG₀, hGU, hG, hN, hN₁, hN₂⟩ :=
    exists_isHost_of_isLetterChart Q h hε hεm hτ D' hD' hD'' hU hDU hΓU hUκ
  -- the groups of the links which are the Hopf link near this disk
  set K := D.arcLink.link.carrier
  have hK : IsLink (τ '' X)ᶜ K K := ⟨hG₀ ▸ G.link.isSubmanifoldAt, fun _ => .rfl⟩
  have hL := h.isLink hτ.isLocalDiffeomorph hτ.injective hK hτ.mem_carrier_iff hUκ
  obtain ⟨V, hV, hGV, hVU⟩ := normal_exists_closure_subset G.isClosed_core hU hGU
  have hGO : closure (G.restrict hV hGV).region ⊆ (τ '' X)ᶜ :=
    (closure_mono inter_subset_right).trans hVU
  have hK₀ (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (_ : y ∈ (τ '' X)ᶜ) :
      y ∈ K ↔ y ∈ (G.restrict hV hGV).link.zeros := iff_of_eq (congrArg (y ∈ ·) hG₀.symm)
  obtain ⟨σ, hσ, hσN⟩ := exists_slices (N.restrict hV hGV) (p := IsLink (τ '' X)ᶜ K) fun L hL =>
    Ground.exists_linkSlice D' (fun {_ _ _} hF {_ _ _} hA hC hΓ =>
      (hG hV hGV hF hA hC (hΓ.trans hD'')).isModelled hA) hU hDU hU hGO hL.isSubmanifoldAt
        (fun x hx => hD' ▸ hL.mem_iff hx) fun x hx => (hL.mem_iff hx).trans (hK₀ x hx)
  replace hσN : σ N.link.zeros = N.restrict hV hGV := hσN
  choose θ hθ using fun L => (σ L).slice.datum.exists_isIndexDegree (σ L).slice.isRegular
    (σ L).slice.isLocallyDouble.hasIndexStep dvd_rfl
  have hT := Ground.hasTubes_linkGroups hU hGO le_rfl hK₀ hσ hθ D' hU hDU (fun y _ => hD' ▸ .rfl)
    hb fun {_ _ _} hF {_ _ _} hA hC hΓ => hG hV hGV hF hA hC (hΓ.trans hD'')
  have hc : range (Knot.unknot.toSphere 0) = τ '' {x | x.2 = 0} := by
    refine (ciSup_unique (s := fun i => range (Knot.unknot.toSphere i))).symm.trans
      (hτK.symm.trans (subset_antisymm (range_subset_iff.2 fun a => ⟨(a, 0), rfl, rfl⟩) ?_))
    exact image_subset_iff.2 fun x hx => ⟨x.1, congrArg τ (Prod.ext rfl (Eq.symm hx))⟩
  -- the tubes
  obtain ⟨β, ψ, x, hβ, h1, h2, h3, h4⟩ := h.exists_tubes hε hτ.isLocalDiffeomorph hτ.injective hK
    hτ.mem_carrier_iff
    (fun y _ => (em (y ∈ range τ)).imp_right fun h1 h2 => h1 (image_subset_range τ X h2)) hUκ
    (hXw.mono fun z hz u => not_not.2 (mem_image_of_mem τ (hz u)))
    (Ground.isGrading_linkGroups hU hGO le_rfl hK₀ hσ hθ) (hc ▸ hT)
    (fun {κ' o f} hκ' hKκ' ho hf =>
      Ground.LinkSlice.nonempty_equiv_planeLink_of_isChartOff injOn_vertProj_unknot
        vertProj_deriv_unknot_ne_zero D hD
        (fun {_ _ _} hF {_ _ _} hA hC hΓ => (hG hV hGV hF hA hC hΓ).isModelled hA)
        ⟨hκ'.isLocalDiffeomorph, hκ'.injective,
          disjoint_union_right.2 ⟨hKκ'.symm, hκ'.disjoint.mono_right hΓU⟩⟩ ho hf
        (hσ _ (hκ'.isLink_planeLink hK hKκ' ho hf))) hN
  refine ⟨G.restrict hV hGV, σ N.link.zeros, τ, hσN ▸ hN₁, hσN ▸ hN₂,
    fun {J c n g β' δ'} hJn hJ hg {R r r' b} hR hb => ?_⟩
  choose m' hm' s hs using fun i => (hβ i).2
  choose y hy using fun i => exists_eq_homologyMap (hN ▸ hL) (hm' i) ⟨s i, hs i⟩ hJn hJ
    (fun z hz t ht => by
      obtain ⟨x, hx, rfl⟩ := (hβ i).1 hz
      exact hg x hx t ht) hR hb
  obtain ⟨a, ha⟩ := exists_cycle (differential_mul_outsideMatrix hJ hb) hy h1 h2 h3 h4
  exact ⟨y, a, ha⟩

end FurtherProofs.SkeinTriangle
