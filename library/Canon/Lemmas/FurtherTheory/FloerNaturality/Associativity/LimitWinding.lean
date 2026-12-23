/-
The winding of a limit of rectangles about a marked point.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Pieces
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBubbling
import Canon.Lemmas.FloerAnalysis.TRI.RectangleWindowCount

/-!
# The winding of a limit

Rectangles whose heights tend to a positive number and which converge off finitely many points wind
about each marked point at least as often as their limit, since the divisor of a marked point is met
with positive signs only.

## Main results

* `Associativity.eventually_forall_hasDiscWinding`: near a marked point the winding
  is that at the point.
* `Associativity.winding_le_of_bubbledRectangle`: the inequality.
* `Associativity.eventually_winding_le`: it holds along the sequence, at all marked
  points at once.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis
open SymmetricProductSpace (points)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality.Associativity

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- Near a marked point a map whose circle lies in the curves winds as at the point, uniformly in
the map. -/
theorem eventually_forall_hasDiscWinding {q : D.Surface} (hq : q ∈ Δ.marked) :
    ∀ᶠ p in 𝓝 q, ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (M : ℤ),
      (∀ z ∈ sphere (0 : ℂ) 1, ∃ a, diskExtension u z ∈ torus (range ∘ D.curve a)) →
      HasDiscWinding SymmetricProductSpace.mk q (diskExtension u) M →
      HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) M := by
  obtain ⟨G₀, hGo, hwG, hGoff, -⟩ := Δ.exists_nhds_marked hq
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  filter_upwards [(hGo.connectedComponentIn).mem_nhds (mem_connectedComponentIn hwG)]
    with p hp u M hu hM
  refine hM.of_isPreconnected SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (MultiplicityUnique.continuousOn_diskExtension u)
    isPreconnected_connectedComponentIn (fun w hw z hz P hP r hr => ?_)
    (mem_connectedComponentIn hwG) hp
  obtain ⟨a, ha⟩ := hu z hz
  exact notMem_points_of_mem_torus
    (D.notMem_circle (hGoff w (connectedComponentIn_subset _ _ hw)) a) ha
    (hP ▸ SymmetricProductSpace.mem_points_mk.2 ⟨r, hr⟩)

variable {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x} {δ : ℝ → ℝ}
  {J : ℝ × ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P δ J) {i j k l : Fin N}

include hJ in
/-- **The limit winds at most as often.**  Rectangles that converge off finitely many points wind
about a marked point at least as often as the limit. -/
theorem winding_le_of_bubbledRectangle {q : D.Surface} (hq : q ∈ Δ.marked) {h : ℕ → ℝ} {h₀ : ℝ}
    (hh₀ : 0 < h₀) (hpos : ∀ n, 0 < h n)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) (h n) (fun z => J (h n, z))
      (diskExtension (u n)))
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) h₀ (fun z => J (h₀, z))
      (diskExtension U))
    {W : Type*} [NormedAddCommGroup W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : Topology.IsInducing e) {F : Set (closedBall (0 : ℂ) 1)}
    (hF : Δ.IsBubbledRectangle e u h₀ U F) {M Mc : ℤ}
    (hM : ∀ n, HasDiscWinding SymmetricProductSpace.mk q (diskExtension (u n)) M)
    (hMc : HasDiscWinding SymmetricProductSpace.mk q (diskExtension U) Mc) : Mc ≤ M := by
  classical
  obtain ⟨hV, -, -, -⟩ := Δ.data_conditions
  obtain ⟨G₀, hGo, hwG, hGoff, hGcomp, hGV, -, -⟩ := Δ.exists_nhds_marked hq
  obtain ⟨G₁, hG₁, hG₁o, hwG₁⟩ := _root_.eventually_nhds_iff.1
    (eventually_forall_hasDiscWinding Δ hq)
  have hbdry : ∀ {h' : ℝ} {f : ℂ → SymmetricProductSpace D.Surface D.d},
      IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) h' (fun z => J (h', z)) f →
      ∀ z : ℂ, ‖z‖ = 1 → ∃ a, f z ∈ torus (range ∘ D.curve a) := fun hf z hz => by
    rcases hf.mem_edge hz with ((h' | h') | h') | h'
    exacts [⟨i, h'⟩, ⟨j, h'⟩, ⟨k, h'⟩, ⟨l, h'⟩]
  have hoff : ∀ p ∈ G₀ ∩ G₁, ∀ a x, x ∈ torus (range ∘ D.curve a) → p ∉ points x :=
    fun p hp a x hx => notMem_points_of_mem_torus (D.notMem_circle (hGoff p hp.1) a) hx
  have hMp : ∀ n, ∀ p ∈ G₀ ∩ G₁,
      HasDiscWinding SymmetricProductSpace.mk p (diskExtension (u n)) M := fun n p hp =>
    hG₁ p hp.2 (u n) M (fun z hz => hbdry (hu n) z (mem_sphere_zero_iff_norm.1 hz)) (hM n)
  -- the count on each divisor
  have hcount : ∀ n, ∀ p ∈ G₀ ∩ G₁,
      {z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension (u n) z)}.Finite ∧
        ({z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension (u n) z)}.ncard : ℤ) ≤ M := by
    intro n p hp
    obtain ⟨hhol, hI⟩ := Δ.isHolomorphicIn_of_rectangle hJ (hpos n) (hu n)
    obtain ⟨S, hS, hSl, hSw⟩ := hMp n p hp
    refine Polygon.finite_and_ncard_le_of_hasWinding hV ?_ hI hhol.contMDiffOn
      (fun z hz _ => (hu n).holomorphic z hz) (fun z hz => ?_) hS hSl hSw
    · rintro _ ⟨t, ht, rfl⟩
      exact hGV p hp.1 t ht
    · rintro ⟨t, ⟨r, hr⟩, ht⟩
      obtain ⟨a, ha⟩ := hbdry (hu n) z hz
      rw [diskExtension, dif_pos z.2] at ha
      exact hoff p hp a _ ha (ht ▸ SymmetricProductSpace.mem_points_mk.2 ⟨r, hr⟩)
  -- the points of concentration in the strip
  set coord : closedBall (0 : ℂ) 1 → ℝ × ℝ := fun z => ((stripInv z).re, (stripInv z).im)
  have hFmem : ∀ z ∈ F, (z : ℂ) ≠ -I ∧ (z : ℂ) ≠ I := fun z hz =>
    ⟨fun e => hF.notMem_vertex z hz ⟨0, Subtype.ext (by simp [rectangleVertex, endVertex, e])⟩,
      fun e => hF.notMem_vertex z hz ⟨3, Subtype.ext (by simp [rectangleVertex, endVertex, e])⟩⟩
  have hback : ∀ z ∈ F, stripMap ((coord z).1 + (coord z).2 * I) = z := fun z hz => by
    simp only [coord, re_add_im]
    exact stripMap_stripInv_of_ne (mem_closedBall_zero_iff.1 z.2) (hFmem z hz).1 (hFmem z hz).2
  have hcoordS : ∀ z ∈ F, coord z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) \ {(0, 0), (0, h₀)} :=
    fun z hz => by
      refine ⟨⟨re_stripInv_mem (mem_closedBall_zero_iff.1 z.2) (hFmem z hz).1 (hFmem z hz).2,
        mem_univ _⟩, fun hX' => hF.notMem_vertex z hz ?_⟩
      have hb := hback z hz
      rcases hX' with e | e <;> rw [e] at hb
      · exact ⟨1, Subtype.ext (by simpa [rectangleVertex, heightPoint] using hb)⟩
      · exact ⟨2, Subtype.ext (by simpa [rectangleVertex, heightPoint] using hb)⟩
  set π' : ℝ × ℝ → closedBall (0 : ℂ) 1 := fun z =>
    ⟨stripMap ((projIcc (0 : ℝ) 1 zero_le_one z.1 : ℝ) + z.2 * I),
      StripDisc.stripMap_mem_closedBall (by simp)⟩
  have hπ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (π' z : ℂ) = stripMap (z.1 + z.2 * I) :=
    fun z hz => by simp [π', projIcc_of_mem zero_le_one hz.1]
  have hscont : ContinuousOn stripMap (Complex.re ⁻¹' Icc (0 : ℝ) 1) := fun w hw =>
    (differentiableAt_rectangleWindowChart 0 0 0 hw).continuousAt.continuousWithinAt
  have hπc : Continuous π' := by
    refine Continuous.subtype_mk (hscont.comp_continuous (by fun_prop) fun z => ?_) _
    simp
  have hinj : InjOn stripMap (Complex.re ⁻¹' Ioo 0 1) :=
    (injOn_rectangleWindowChart 0 0 0).mono (preimage_mono Ioo_subset_Icc_self)
  have hball : MapsTo stripMap (Complex.re ⁻¹' Ioo 0 1) (ball 0 1) := fun w hw =>
    mem_ball_zero_iff.2 (norm_stripMap_lt hw.1 hw.2)
  have hsum := Δ.sum_winding_add_le_of_charts (κ := Unit) (b := M.toNat) (hGo.inter hG₁o)
    ⟨hwG, hwG₁⟩ (inter_subset_left.trans hGcomp) (fun p hp => hGV p hp.1) he
    (fun n => (Δ.isHolomorphicIn_of_rectangle hJ (hpos n) (hu n)).1)
    (fun n z hz p hp => (hbdry (hu n) z hz).elim fun a ha => hoff p hp a _ ha)
    (fun n p hp => ⟨(hcount n p hp).1, Int.ofNat_le.1
      ((hcount n p hp).2.trans (Int.self_le_toNat M))⟩)
    (Φ := fun _ _ => stripMap) (fun _ _ => hscont)
    (fun _ _ w hw => StripDisc.stripMap_mem_closedBall hw)
    (fun _ _ w hw => norm_rectangleWindowChart_eq_one 0 0 0 hw)
    (fun _ _ w hw => (differentiableAt_rectangleWindowChart 0 0 0
      (Ioo_subset_Icc_self hw)).differentiableWithinAt)
    (fun _ _ => hball) (fun _ _ => hinj) (X := fun _ => {(0, 0), (0, h₀)})
    (B := fun _ => coord '' F) (fun _ => by simp) (fun _ => by simp [disjoint_left])
    (fun _ => hF.finite.image _) (fun _ => image_subset_iff.2 hcoordS)
    (g := fun _ z => diskExtension U (stripMap (z.1 + z.2 * I)))
    (fun _ => (StripDisc.continuousOn_diskExtension.comp (hscont.comp
      (Continuous.continuousOn (by fun_prop)) fun z hz => by simpa using hz.1)
      fun z hz => StripDisc.stripMap_mem_closedBall (by simpa using hz.1)).mono sdiff_subset)
    (fun _ => ?_) (fun K _ _ => Eventually.of_forall fun _ s hs s' hs' e => ?_)
    (v := fun _ => U) (fun _ => (Δ.isHolomorphicIn_of_rectangle hJ hh₀ hU).1)
    (fun _ z hz => ?_) (fun _ z hz p hp => ?_) (m := fun _ => Mc)
    (fun _ p hp => hG₁ p hp.2 U Mc (fun z hz => hbdry hU z (mem_sphere_zero_iff_norm.1 hz)) hMc)
    (Ψ := fun _ => stripMap) (fun _ => ⟨hball, hinj, fun w hw => ?_⟩) fun _ z _ => rfl
  · have hM0 : 0 ≤ M := (Nat.cast_nonneg _).trans (hcount 0 q ⟨hwG, hwG₁⟩).2
    simp only [Finset.univ_unique, Finset.sum_singleton, Int.toNat_of_nonneg hM0] at hsum
    linarith [Nat.cast_nonneg (α := ℤ) {z ∈ coord '' F | Δ.MeetsNear q
      (fun n y => diskExtension (u n) (stripMap (y.1 + y.2 * I))) z}.ncard]
  · refine ((hF.tendsto.comp π' (fun z hz => ?_) hπc.continuousOn).congr ?_).congr_right ?_
    · simp only [Set.mem_sdiff, Set.mem_union] at hz ⊢
      have hzS := hz.1
      have hre : ((z.1 : ℂ) + z.2 * I).re ∈ Icc (0 : ℝ) 1 := re_coord_mem hzS
      refine ⟨?_, fun hzF => hz.2 (Or.inl ⟨_, hzF, ?_⟩)⟩
      · rintro ⟨a, ha⟩
        have e := congrArg Subtype.val ha
        rw [hπ z hzS] at e
        fin_cases a
        · exact stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2)
            (by simpa [rectangleVertex, endVertex] using e.symm)
        · have e' := congrArg stripInv (show (heightPoint 0 : ℂ) = stripMap _ from e)
          rw [stripInv_stripMap hre, heightPoint, stripInv_stripMap (by simp)] at e'
          exact hz.2 (Or.inr (Or.inl (Prod.ext (by simpa using (congrArg Complex.re e').symm)
            (by simpa using (congrArg Complex.im e').symm))))
        · have e' := congrArg stripInv (show (heightPoint h₀ : ℂ) = stripMap _ from e)
          rw [stripInv_stripMap hre, heightPoint, stripInv_stripMap (by simp)] at e'
          exact hz.2 (Or.inr (Or.inr (Prod.ext (by simpa using (congrArg Complex.re e').symm)
            (by simpa using (congrArg Complex.im e').symm))))
        · exact stripMap_ne_I hre (by simpa [rectangleVertex, endVertex] using e.symm)
      · simp [coord, hπ z hzS, stripInv_stripMap hre]
    · intro n z hz
      simp only [Function.comp_apply]
      rw [← hπ z hz.1, StripDisc.diskExtension_apply (π' z).2]
    · intro z hz
      simp only [Function.comp_apply]
      rw [← hπ z hz.1, StripDisc.diskExtension_apply (π' z).2]
  · have e' := hinj (by simpa using hs.2.1) (by simpa using hs'.2.1) e
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (by simpa using congrArg Complex.re e')
      (by simpa using congrArg Complex.im e')))
  · obtain ⟨a, ha⟩ := hbdry hU z hz
    exact Δ.nodup_points_of_mem_torus ha
  · obtain ⟨a, ha⟩ := hbdry hU z hz
    exact hoff p hp a _ ha
  · have hw' := mem_ball_zero_iff.1 hw
    exact ⟨stripInv w, ⟨re_stripInv_pos hw', re_stripInv_lt_one hw'⟩, stripMap_stripInv hw'⟩

include hJ in
/-- **The class of the limit is eventually below those of the sequence** at every marked point. -/
theorem eventually_winding_le {x : D.Generator i j} {y : D.Generator j k} {z : D.Generator k l}
    {v : D.Generator i l} {x' : D.Generator i j} {y' : D.Generator j k} {z' : D.Generator k l}
    {v' : D.Generator i l} {h : ℕ → ℝ} {h₀ : ℝ} (hh₀ : 0 < h₀) {R : ℕ → D.RectClass x y z v}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, (h n, u n) ∈ rectangleModuli J (R n))
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {R₀ : D.RectClass x' y' z' v'} (hU : (h₀, U) ∈ rectangleModuli J R₀)
    {W : Type*} [NormedAddCommGroup W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : Topology.IsInducing e) {F : Set (closedBall (0 : ℂ) 1)}
    (hF : Δ.IsBubbledRectangle e u h₀ U F) :
    ∀ᶠ n in atTop, ∀ q ∈ Δ.marked, ∀ r r', HasRectangleWinding q R₀ r →
      HasRectangleWinding q (R n) r' → r ≤ r' := by
  refine (eventually_all_finite Δ.marked_finite_and_off.1).2 fun q hq => ?_
  have hoff := D.notMem_circle (Δ.marked_finite_and_off.2 q hq)
  have hdisc : ∀ {p : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
      {x : D.Generator i j} {y : D.Generator j k} {z : D.Generator k l} {v : D.Generator i l}
      {R : D.RectClass x y z v}, p ∈ rectangleModuli J R → ∀ r, HasRectangleWinding q R r ↔
        HasDiscWinding SymmetricProductSpace.mk q (diskExtension p.2) r := by
    rintro p x y z v R ⟨hh, hb, -, rfl⟩ r
    exact hasRectangleWinding_rectangleClassAt_iff (hoff i) (hoff j) (hoff k) (hoff l)
      (tanh_heights hh) hb
  obtain ⟨r₀, hr₀, hr₀u⟩ := existsUnique_winding Δ hq R₀
  choose b hb hbu using fun n => existsUnique_winding Δ hq (R n)
  by_contra hnot
  have hfr : ∃ᶠ n in atTop, b n < r₀ := by
    refine (not_eventually.1 hnot).mono fun n hn => ?_
    by_contra! hle
    exact hn fun r r' hr hr' => by rwa [hr₀u r hr, hbu n r' hr']
  obtain ⟨M, hMr, hM⟩ : ∃ M < r₀, ∃ᶠ n in atTop, b n = M := by
    by_contra! hno
    have hfin : ∀ᶠ n in atTop, ∀ M ∈ Ico (0 : ℤ) r₀, b n ≠ M :=
      (eventually_all_finite (finite_Ico 0 r₀)).2 fun M hM => hno M hM.2
    obtain ⟨n, hlt, hne⟩ := (hfr.and_eventually hfin).exists
    exact hne (b n) ⟨Δ.winding_nonneg_of_rectangleModuli hJ (R n) ⟨⟨_, hu n⟩⟩ q hq _ (hb n), hlt⟩
      rfl
  obtain ⟨χ, hχ, hχM⟩ := extraction_of_frequently_atTop hM
  exact hMr.not_ge (winding_le_of_bubbledRectangle Δ hJ hq hh₀ (fun n => (hu (χ n)).1)
    (fun n => (hu (χ n)).2.2.1) hU.2.2.1 he (hF.comp_subseq hχ)
    (fun n => (hdisc (hu (χ n)) M).1 (hχM n ▸ hb (χ n))) ((hdisc hU r₀).1 hr₀))

end FurtherTheory.FloerNaturality.Associativity
