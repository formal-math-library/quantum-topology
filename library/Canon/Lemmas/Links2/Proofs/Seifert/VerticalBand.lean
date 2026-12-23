/-
Bands of the proofs along which a Seifert fibred region is cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Band
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.BandStraightening
import Canon.Lemmas.NormalSurfaces.TorusFamily.BoundaryFibres
import Canon.Lemmas.SkeinStructure.Guts.BoundaryDomain
import Canon.Lemmas.Topology.CircleFibre
import Canon.Lemmas.Topology.SuperlevelComponent
import Canon.Published2.Seifert.VerticalAnnulus

/-!
# Bands in Seifert fibred regions

The proofs cut a compact region of space bounded by tori along thickened annuli whose core runs
along the fibre of a Seifert fibration.  If all the circles of such an annulus are fibres, it is a
thickened vertical annulus in the official sense, and every thickened vertical annulus is of this
kind.

## Main results

* `Published2.Links.Seifert.isVerticalBand_iff`.
-/

open Set Real Topology Manifold3 LowDimensionalTopology.Tower
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)
open Published2.Seifert (IsVerticalBand)

noncomputable section

namespace Published2.Links.Seifert

/-- An arc in the circle is continued beyond one of its ends. -/
private theorem exists_longer_arc {A : ℝ → Circle} (hc : ContinuousOn A (Icc (-2) 2))
    (hi : InjOn A (Icc (-2) 2)) : ∃ A' : ℝ → Circle, ContinuousOn A' (Icc (-2) 3) ∧
      InjOn A' (Icc (-2) 3) ∧ EqOn A' A (Icc (-2) 2) := by
  have h2 : (2 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
  -- a point off the arc
  obtain ⟨a, ha⟩ : ∃ a, ∀ s ∈ Icc (-2 : ℝ) 2, A s ≠ a := by
    by_contra! hA
    let f : Icc (-2 : ℝ) 2 → Circle := fun s => A s
    have hf : Continuous f := continuousOn_iff_continuous_domRestrict.1 hc
    have hfb : Function.Bijective f := ⟨fun s t h => Subtype.ext (hi s.2 t.2 h), fun a =>
      let ⟨s, hs, h⟩ := hA a
      ⟨⟨s, hs⟩, h⟩⟩
    let g := (hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)).symm
    have harg : ∀ a, Complex.arg (Circle.exp (g a)) = g a := fun a => by
      have h := (g a).2
      exact Circle.arg_exp (by linarith [h.1, pi_gt_three]) (by linarith [h.2, pi_gt_three])
    obtain ⟨a, ha⟩ := Circle.surjective_of_continuous_of_injective
      (g := fun a => Circle.exp (g a)) (by fun_prop)
      (fun a b h => g.injective (Subtype.ext (by
        rw [← harg, ← harg b]
        exact congrArg (fun z : Circle => Complex.arg (z : ℂ)) h)))
      (Circle.exp π)
    have h2 : Complex.arg (Circle.exp (g a)) = Complex.arg (Circle.exp π) := by rw [← ha]
    rw [harg, Circle.arg_exp (by linarith [pi_gt_three]) le_rfl] at h2
    linarith [(g a).2.2, pi_gt_three]
  have hw : ∀ s ∈ Icc (-2 : ℝ) 2, ((-(A s / a) : Circle) : ℂ) ∈ Complex.slitPlane :=
    fun s hs => Circle.coe_mem_slitPlane fun h => ha s hs (div_eq_one.1 (neg_injective h))
  let θ : ℝ → ℝ := fun s => Complex.arg ((-(A s / a) : Circle) : ℂ)
  have hθc : ContinuousOn θ (Icc (-2) 2) := fun s hs =>
    (Complex.continuousAt_arg (hw s hs)).comp_continuousWithinAt (f := fun s =>
      ((-(A s / a) : Circle) : ℂ)) (continuous_subtype_val.continuousAt.comp_continuousWithinAt
        ((hc s hs).div_const a).neg)
  have hθA : ∀ s, A s = -a * Circle.exp (θ s) := fun s => by
    simp only [θ, Circle.exp_arg]
    rw [neg_mul_neg, mul_div_cancel]
  have hθl : ∀ s ∈ Icc (-2 : ℝ) 2, -π < θ s ∧ θ s < π := fun s hs =>
    ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
      (Complex.mem_slitPlane_iff_arg.1 (hw s hs)).1⟩
  have hθi : InjOn θ (Icc (-2) 2) := fun s hs t ht h => hi hs ht (by rw [hθA, hθA t, h])
  -- the function goes on to the end of the interval
  obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c ∈ Icc (-π) π, c ≠ θ 2 ∧ ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t, 0 < t →
      θ 2 + t / 2 * (c - θ 2) ≠ θ s := by
    have h2l := hθl 2 h2
    rcases hθc.strictMonoOn_of_injOn_Icc' (by norm_num) hθi with h | h
    · refine ⟨π, by simp [pi_pos.le], h2l.2.ne', fun s hs t ht => ne_of_gt ?_⟩
      have := h.monotoneOn hs h2 hs.2
      have := mul_pos (half_pos ht) (sub_pos.2 h2l.2)
      linarith
    · refine ⟨-π, by simp [pi_pos.le], h2l.1.ne, fun s hs t ht => ne_of_lt ?_⟩
      have := h.antitoneOn hs h2 hs.2
      have := mul_pos (half_pos ht) (sub_pos.2 h2l.1)
      linarith
  let θ' : ℝ → ℝ := fun s => θ (min s 2) + (max s 2 - 2) / 2 * (c - θ 2)
  have h1 : EqOn θ' θ (Icc (-2) 2) := fun s hs => by simp [θ', hs.2]
  have h3 : ∀ s, 2 ≤ s → θ' s = θ 2 + (s - 2) / 2 * (c - θ 2) := fun s hs => by simp [θ', hs]
  have hl : ∀ s ∈ Icc (-2 : ℝ) 3, -π < θ' s ∧ θ' s < π := fun s hs => by
    rcases le_total s 2 with h | h
    · rw [h1 ⟨hs.1, h⟩]
      exact hθl s ⟨hs.1, h⟩
    · rw [h3 s h]
      have h2l := hθl 2 h2
      constructor <;> nlinarith [hc1.1, hc1.2, hs.2]
  refine ⟨fun s => -a * Circle.exp (θ' s), ?_, fun s hs t ht h => ?_, fun s hs => ?_⟩
  · refine continuousOn_const.mul (Circle.exp.continuous.comp_continuousOn ?_)
    refine (hθc.comp (by fun_prop) fun s hs => ⟨le_min hs.1 (by norm_num), min_le_right _ _⟩).add ?_
    fun_prop
  · have h4 : Complex.arg (Circle.exp (θ' s)) = Complex.arg (Circle.exp (θ' t)) := by
      rw [mul_left_cancel h]
    rw [Circle.arg_exp (hl s hs).1 (hl s hs).2.le, Circle.arg_exp (hl t ht).1 (hl t ht).2.le] at h4
    rcases le_or_gt s 2 with hs2 | hs2 <;> rcases le_or_gt t 2 with ht2 | ht2
    · rw [h1 ⟨hs.1, hs2⟩, h1 ⟨ht.1, ht2⟩] at h4
      exact hθi ⟨hs.1, hs2⟩ ⟨ht.1, ht2⟩ h4
    · rw [h1 ⟨hs.1, hs2⟩, h3 t ht2.le] at h4
      exact absurd h4.symm (hc3 s ⟨hs.1, hs2⟩ _ (sub_pos.2 ht2))
    · rw [h1 ⟨ht.1, ht2⟩, h3 s hs2.le] at h4
      exact absurd h4 (hc3 t ⟨ht.1, ht2⟩ _ (sub_pos.2 hs2))
    · rw [h3 s hs2.le, h3 t ht2.le] at h4
      have := mul_right_cancel₀ (sub_ne_zero.2 hc2) (add_left_cancel h4)
      linarith
  · show -a * Circle.exp (θ' s) = A s
    rw [h1 hs, ← hθA]

variable {X : Set (EuclideanSpace ℝ (Fin 3))} {S : SeifertFibration X}
  {e : Circle × unitInterval × unitInterval → X}

/-- The inner part of a vertical band is open. -/
private theorem isOpen_image_band (hX : TopManifold.IsTopologicalManifold 3 X)
    (he : IsVerticalBand S e) : IsOpen (e '' {p | p.2.2 ∈ Ioo (0 : unitInterval) 1}) := by
  let f : (Circle × unitInterval) × ℝ → X := fun q => e (q.1.1, q.1.2, unitInterval.sigmoid q.2)
  have hf : IsOpenEmbedding f := by
    refine SkeinStructure.Guts.isOpenEmbedding_of_mem_boundary_iff
      ((TopManifold.isTopologicalManifold_circle.prod_one
        TopManifold.isTopologicalManifold_unitInterval).prod_one
        TopManifold.isTopologicalManifold_real)
      hX (he.isEmbedding.continuous.comp (by fun_prop)) (fun q r h => ?_)
      fun q => (he.mem_boundary_iff _).trans ?_
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (he.isEmbedding.injective h)
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
      exact Prod.ext (Prod.ext h1 h3) (unitInterval.sigmoid_injective h4)
    · rw [TopManifold.mem_boundary_prod_iff (k := 2) (m := 1)
        ((TopManifold.isTopologicalManifold_circle.prod_one
          TopManifold.isTopologicalManifold_unitInterval).exists_halfSpace_chart q.1)
        ⟨(((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
          (Homeomorph.funUnique (Fin 1) ℝ)).symm).toOpenPartialHomeomorph, trivial⟩,
        show q.1 = (q.1.1, q.1.2) from rfl, TopManifold.mem_boundary_prod_iff' (k := 1) (m := 1)
        (TopManifold.exists_chart_circle _)
        (TopManifold.isTopologicalManifold_unitInterval.exists_halfSpace_chart _),
        TopManifold.boundary_unitInterval]
      rfl
  have hr : range f = e '' {p | p.2.2 ∈ Ioo (0 : unitInterval) 1} := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, ⟨unitInterval.sigmoid_pos _, unitInterval.sigmoid_lt_one _⟩, rfl⟩
    · rintro ⟨⟨z, s, t⟩, ht, rfl⟩
      obtain ⟨r, rfl⟩ := unitInterval.range_sigmoid.superset ht
      exact ⟨((z, s), r), rfl⟩
  exact hr ▸ hf.isOpen_range

/-- The ends of a vertical band are straight in coordinates of the boundary tori. -/
private theorem exists_chart_end (hX : IsCompact X) (hman : TopManifold.IsTopologicalManifold 3 X)
    (htor : ∀ x ∈ frontier X, Nonempty (connectedComponentIn (frontier X) x ≃ₜ Circle × Circle))
    (he : IsVerticalBand S e) {u : unitInterval} (hu : u = 0 ∨ u = 1) :
    ∃ τ : Circle × Circle → EuclideanSpace ℝ (Fin 3), Continuous τ ∧ Function.Injective τ ∧
      range τ = connectedComponentIn (frontier X) (e (1, u, ⟨1 / 2, by norm_num⟩)) ∧
      ∀ z, ∀ s ∈ Icc (-2 : ℝ) 2, τ (z, Circle.exp (s * (π / 3))) =
        e (z, u, projIcc 0 1 zero_le_one ((s + 2) / 4)) := by
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  have hec := he.isEmbedding.continuous
  have hbd := boundary_eq_preimage_frontier hman
  set x₀ := e (1, u, ⟨1 / 2, by norm_num⟩) with hx₀
  have hB : ∀ z t, e (z, u, t) ∈ TopManifold.boundary 3 X := fun z t =>
    (he.mem_boundary_iff _).2 hu
  set T := connectedComponentIn (TopManifold.boundary 3 X) x₀ with hTdef
  have himg : Subtype.val '' T =
      connectedComponentIn (frontier X) (x₀ : EuclideanSpace ℝ (Fin 3)) := by
    rw [hTdef, IsEmbedding.subtypeVal.image_connectedComponentIn_eq, hbd,
      image_preimage_eq_of_subset]
    exact Subtype.range_coe ▸ hX.isClosed.frontier_subset
  have hx₀f : (x₀ : EuclideanSpace ℝ (Fin 3)) ∈ frontier X := by
    have := hB 1 ⟨1 / 2, by norm_num⟩
    rwa [hbd] at this
  have hcon : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hmem : ∀ z t, e (z, u, t) ∈ T := fun z t => by
    have h := (isPreconnected_range (f := fun p : Circle × unitInterval => e (p.1, u, p.2))
      (hec.comp (by fun_prop))).subset_connectedComponentIn ⟨(1, ⟨1 / 2, by norm_num⟩), rfl⟩
        (range_subset_iff.2 fun p => hB p.1 p.2)
    exact h ⟨(z, t), rfl⟩
  obtain ⟨ψ, hψ⟩ := NormalSurfaces.TorusFamily.exists_homeomorph_fibres S
    (hB 1 ⟨1 / 2, by norm_num⟩)
    ((htor _ hx₀f).map fun f => (((IsEmbedding.subtypeVal.homeomorphImage T).trans
      (Homeomorph.setCongr himg)).trans f))
  -- the band in these coordinates
  let η₀ : Circle × unitInterval → Circle × Circle := fun p => ψ.symm ⟨e (p.1, u, p.2), hmem _ _⟩
  have hη₀ : Continuous η₀ := ψ.symm.continuous.comp ((hec.comp (by fun_prop)).subtype_mk _)
  have hη₀i : Function.Injective η₀ := fun p q h => by
    have h1 := he.isEmbedding.injective (congrArg Subtype.val (ψ.symm.injective h))
    simp only [Prod.mk.injEq, true_and] at h1
    exact Prod.ext h1.1 h1.2
  have hfst : ∀ p q : Circle × unitInterval, (η₀ p).1 = (η₀ q).1 ↔ p.2 = q.2 := fun p q => by
    rw [← hψ, ψ.apply_symm_apply, ψ.apply_symm_apply]
    obtain ⟨y, hy⟩ := he.range_mem_classes (u, p.2)
    have h1 : S.fibres (e (p.1, u, p.2)) y := hy.subset ⟨p.1, rfl⟩
    refine ⟨fun h => ?_, fun h => S.fibres.trans' h1 (S.fibres.symm' ?_)⟩
    · obtain ⟨z, hz⟩ := hy.superset (S.fibres.trans' (S.fibres.symm' h) h1)
      have h2 := he.isEmbedding.injective hz
      simp only [Prod.mk.injEq, true_and] at h2
      exact h2.2
    · rw [← h]
      exact hy.subset ⟨q.1, rfl⟩
  let ρ : ℝ → unitInterval := fun s => projIcc 0 1 zero_le_one ((s + 2) / 4)
  have hρ : Continuous ρ := continuous_projIcc.comp (by fun_prop)
  have hρi : InjOn ρ (Icc (-2) 2) := fun s hs t ht h => by
    simp only [ρ] at h
    rw [projIcc_of_mem zero_le_one (by constructor <;> linarith [hs.1, hs.2]),
      projIcc_of_mem zero_le_one (by constructor <;> linarith [ht.1, ht.2])] at h
    have := congrArg Subtype.val h
    simp only at this
    linarith
  obtain ⟨A, hAc, hAi, hA⟩ := exists_longer_arc (A := fun s => (η₀ (1, ρ s)).1)
    (by fun_prop) fun s hs t ht h => hρi hs ht ((hfst _ _).1 h)
  have hinj : ∀ s, Function.Injective fun z => (η₀ (z, ρ s)).2 := fun s z w h =>
    (Prod.ext_iff.1 (hη₀i (Prod.ext ((hfst (z, ρ s) (w, ρ s)).2 rfl) h))).1
  obtain ⟨τ, hτ⟩ := exists_band_straightening (η := fun p => (A p.2, (η₀ (p.1, ρ p.2)).2))
    ((hAc.comp continuousOn_snd fun p hp => hp.2).prodMk (by fun_prop))
    (fun p hp q hq h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have h3 := hAi hp.2 hq.2 h1
      simp only [h3] at h2
      exact Prod.ext (hinj _ h2) h3)
    fun γ hγ hnull => by
      have h0 := Circle.degree_eq_zero_iff_nullhomotopic.2 (hnull.comp_right ContinuousMap.snd)
      rcases Circle.degree_eq_one_or_neg_one_of_injective (ContinuousMap.snd.comp γ)
        (fun z w h => hinj (-2) (by simpa [hγ] using h)) with h | h <;> omega
  refine ⟨fun p => ((ψ (τ p) : X) : EuclideanSpace ℝ (Fin 3)), by fun_prop,
    Subtype.val_injective.comp (Subtype.val_injective.comp (ψ.injective.comp τ.injective)), ?_,
    fun z s hs => ?_⟩
  · rw [← himg, show (fun p => ((ψ (τ p) : X) : EuclideanSpace ℝ (Fin 3))) =
      Subtype.val ∘ Subtype.val ∘ (τ.trans ψ) from rfl, range_comp, range_comp,
      (τ.trans ψ).surjective.range_eq, image_univ, Subtype.range_coe]
  · have h1 : τ (z, Circle.exp (s * (π / 3))) = η₀ (z, ρ s) := by
      rw [hτ z s hs]
      exact Prod.ext ((hA hs).trans ((hfst _ _).2 rfl)) rfl
    show ((ψ (τ _) : X) : EuclideanSpace ℝ (Fin 3)) = _
    rw [h1, ψ.apply_symm_apply]

/-- **Bands.**  Let `X` be a compact region of space bounded by tori, with a Seifert fibration `S`
and a class `h` in its fundamental groups, and let `e` be a map of `S¹ × [0, 1] × [0, 1]` whose
core has the class `h`.  Then `e` is a thickened vertical annulus in the official sense exactly
when it is a band in the sense of the proofs, which stretch the last interval to `[-2, 2]`, and all
its circles are fibres of `S`. -/
theorem isVerticalBand_iff (hX : IsCompact X)
    (htor : ∀ x ∈ frontier X, Nonempty (connectedComponentIn (frontier X) x ≃ₜ Circle × Circle))
    {h : ∀ x : X, FundamentalGroup X x} {β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hβ : ∀ z (s t : unitInterval), β (z, s, 4 * t - 2) = e (z, s, t))
    (hcore : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = β (1, 0, 0) → ∃ l : Path x x,
      (∀ s : unitInterval,
        (l s : EuclideanSpace ℝ (Fin 3)) = β (Circle.exp (2 * π * (s : ℝ)), 0, 0)) ∧
      fromPath (qmk l) = h x) :
    IsVerticalBand S e ↔
      IsSeifertBand X h β ∧ ∀ p, range (fun z => e (z, p)) ∈ S.fibres.classes := by
  have hman : TopManifold.IsTopologicalManifold 3 X := by
    obtain ⟨h1, h2, h3, -, -⟩ := S.isOrientableManifold
    exact TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.2 ⟨h2, h1, ⟨h3⟩⟩
  have hbd := boundary_eq_preimage_frontier hman
  have hmid : ∀ z (s : unitInterval), β (z, s, 0) = e (z, s, ⟨1 / 2, by norm_num⟩) := fun z s => by
    rw [← hβ]
    norm_num
  have hbox : ∀ p ∈ seifertBandBox 2, ∃ s t : unitInterval, (s : ℝ) = p.2.1 ∧
      (4 * t - 2 : ℝ) = p.2.2 ∧ β p = e (p.1, s, t) := by
    rintro ⟨z, s, t⟩ ⟨-, hs, ht⟩
    refine ⟨⟨s, hs⟩, ⟨(t + 2) / 4, by linarith [ht.1], by linarith [ht.2]⟩, rfl, by simp; ring, ?_⟩
    rw [← hβ]
    congr 3
    simp
    ring
  have hfr : ∀ q, (e q : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ↔ e q ∈ TopManifold.boundary 3 X :=
    fun q => by rw [hbd]; rfl
  have hcomp : ∀ x : X, Subtype.val '' connectedComponentIn (TopManifold.boundary 3 X) x =
      connectedComponentIn (frontier X) (x : EuclideanSpace ℝ (Fin 3)) := fun x => by
    rw [IsEmbedding.subtypeVal.image_connectedComponentIn_eq, hbd, image_preimage_eq_of_subset]
    exact Subtype.range_coe ▸ hX.isClosed.frontier_subset
  constructor
  · intro he
    have hec := he.isEmbedding.continuous
    refine ⟨{
      continuousOn := ?_
      injOn := fun p hp q hq h => ?_
      mapsTo := fun p hp => ?_
      mem_frontier_iff := fun p hp => ?_
      exists_isOpen := ?_
      core := hcore
      components_ne := fun h => ?_
      exists_chart := fun u hu => ?_ }, he.range_mem_classes⟩
    · refine ContinuousOn.congr (f := fun p => ((e (p.1, projIcc 0 1 zero_le_one p.2.1,
        projIcc 0 1 zero_le_one ((p.2.2 + 2) / 4)) : X) : EuclideanSpace ℝ (Fin 3)))
        (Continuous.continuousOn ?_) fun p hp => ?_
      · have := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
        fun_prop
      · obtain ⟨s, t, hs, ht, h⟩ := hbox p hp
        dsimp only
        rw [h, ← hs, ← ht]
        simp
    · obtain ⟨s, t, hs, ht, h1⟩ := hbox p hp
      obtain ⟨s', t', hs', ht', h2⟩ := hbox q hq
      rw [h1, h2] at h
      have h3 := he.isEmbedding.injective (Subtype.val_injective h)
      simp only [Prod.mk.injEq] at h3
      refine Prod.ext h3.1 (Prod.ext ?_ ?_)
      · rw [← hs, ← hs', h3.2.1]
      · rw [← ht, ← ht', h3.2.2]
    · obtain ⟨s, t, -, -, h⟩ := hbox p hp
      exact h ▸ (e _).2
    · obtain ⟨s, t, hs, -, h⟩ := hbox p hp
      rw [h, hfr, he.mem_boundary_iff, ← hs, Set.Icc.coe_eq_zero, Set.Icc.coe_eq_one]
    · obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (isOpen_image_band hman he)
      refine ⟨O, hO, Subset.antisymm ?_ ?_⟩
      · rintro x ⟨hxO, hxX⟩
        obtain ⟨⟨z, s, t⟩, ht, hx⟩ := hOe.subset (show (⟨x, hxX⟩ : X) ∈ Subtype.val ⁻¹' O from hxO)
        refine ⟨(z, s, 4 * t - 2), ⟨trivial, s.2, ?_, ?_⟩, (hβ z s t).trans (congrArg _ hx)⟩
        · have : (0 : ℝ) < t := ht.1
          simp only
          linarith
        · have : (t : ℝ) < 1 := ht.2
          simp only
          linarith
      · rintro _ ⟨p, ⟨-, hp1, hp2⟩, rfl⟩
        obtain ⟨s, t, hs, ht, h⟩ := hbox p ⟨trivial, hp1, Ioo_subset_Icc_self hp2⟩
        rw [h]
        refine ⟨hOe.superset ⟨(p.1, s, t), ⟨?_, ?_⟩, rfl⟩, (e _).2⟩
        · show (0 : ℝ) < t
          linarith [hp2.1]
        · show (t : ℝ) < 1
          linarith [hp2.2]
    · have h0 := hmid 1 0
      have h1 := hmid 1 1
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at h0 h1
      rw [h0, h1] at h
      refine he.notMem_component (1, 0, ⟨1 / 2, by norm_num⟩) (1, 1, ⟨1 / 2, by norm_num⟩) rfl
        rfl ?_
      have h2 := h.superset (mem_connectedComponentIn ((hfr _).2 ((he.mem_boundary_iff _).2
        (Or.inr rfl))))
      rw [← hcomp] at h2
      obtain ⟨y, hy, hye⟩ := h2
      exact Subtype.ext hye ▸ hy
    · obtain ⟨v, hv, hvu⟩ : ∃ v : unitInterval, (v = 0 ∨ v = 1) ∧ (v : ℝ) = u := by
        rcases hu with rfl | rfl
        exacts [⟨0, Or.inl rfl, rfl⟩, ⟨1, Or.inr rfl, rfl⟩]
      obtain ⟨τ, hτc, hτi, hτr, hτ⟩ := exists_chart_end hX hman htor he hv
      refine ⟨τ, hτc, hτi, ?_, fun z s hs => ?_⟩
      · rw [hτr, ← hvu, hmid]
      · obtain ⟨v', t, hv', ht, h⟩ := hbox (z, u, s) ⟨trivial, hvu ▸ v.2, hs⟩
        obtain rfl : v' = v := Subtype.ext (hv'.trans hvu.symm)
        rw [hτ z s hs, h]
        simp only at ht
        rw [← ht]
        simp
  · rintro ⟨hb, hcl⟩
    have hmem : ∀ q : Circle × unitInterval × unitInterval,
        (q.1, (q.2.1 : ℝ), 4 * (q.2.2 : ℝ) - 2) ∈ seifertBandBox 2 := fun q =>
      ⟨trivial, q.2.1.2, by linarith [q.2.2.2.1], by linarith [q.2.2.2.2]⟩
    have hec : Continuous e := by
      refine IsEmbedding.subtypeVal.continuous_iff.2 ?_
      exact (hb.continuousOn.comp_continuous (by fun_prop) hmem).congr fun q => hβ _ _ _
    have hei : Function.Injective e := fun p q h => by
      have h1 := hb.injOn (hmem p) (hmem q) (by rw [hβ, hβ]; exact congrArg _ h)
      simp only [Prod.mk.injEq] at h1
      exact Prod.ext h1.1 (Prod.ext (Subtype.ext h1.2.1) (Subtype.ext (by linarith [h1.2.2])))
    have hbdy : ∀ q, e q ∈ TopManifold.boundary 3 X ↔ q.2.1 = 0 ∨ q.2.1 = 1 := fun q => by
      rw [← hfr, ← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_one, ← hb.mem_frontier_iff _ (hmem q), hβ]
    refine ⟨(hec.isClosedEmbedding hei).isEmbedding, hcl, hbdy, fun x y hx hy h => ?_⟩
    have hcon : ConnectedSpace Circle :=
      Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have hend : ∀ q : Circle × unitInterval × unitInterval, (q.2.1 = 0 ∨ q.2.1 = 1) →
        connectedComponentIn (TopManifold.boundary 3 X) (e (1, q.2.1, ⟨1 / 2, by norm_num⟩)) =
          connectedComponentIn (TopManifold.boundary 3 X) (e q) := fun q hq =>
      connectedComponentIn_eq ((isPreconnected_range (f := fun p : Circle × unitInterval =>
        e (p.1, q.2.1, p.2)) (hec.comp (by fun_prop))).subset_connectedComponentIn
          ⟨(1, ⟨1 / 2, by norm_num⟩), rfl⟩ (range_subset_iff.2 fun p => (hbdy _).2 hq)
          ⟨(q.1, q.2.2), rfl⟩)
    refine hb.components_ne ?_
    have h0 := hmid 1 0
    have h1 := hmid 1 1
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at h0 h1
    have h2 := (hend x (Or.inl hx)).trans
      ((connectedComponentIn_eq h).trans (hend y (Or.inr hy)).symm)
    rw [hx, hy] at h2
    rw [h0, h1, ← hcomp, ← hcomp, h2]

end Published2.Links.Seifert
