/-
The complement of a system of circles as a capped sphere.
-/
import Canon.Lemmas.FloerAnalysis.BP.CappedSphere
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FloerAnalysis.MOV.DiscTransfer
import Canon.Lemmas.FloerAnalysis.MOV.SpherePlane
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.PlaneModel

/-!
# Paths off a system of circles

A surface of genus `n` cut along a system of `n` circles is a sphere with punctures, and a small
loop about a puncture lies in a band about a circle, so it is homotopic in the band to a loop on
that circle.  When the circles are mapped to loops which bound discs off a bad set, two paths off
the circles between two marks are therefore mapped to paths which are homotopic rel ends off
that set.

## Main results

* `FloerAnalysis.BP.exists_bandRetraction`: a band retracts onto its middle circle.
* `FloerAnalysis.BP.exists_markedCoordinate`: the coordinate of the cut surface.
* `FloerAnalysis.BP.hasCaps_of_discs`: the caps.
* `FloerAnalysis.BP.isAvoidingHomotopic_of_system`: paths off the circles.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open Isotopy MOV

/-- A band is deformed in itself onto its middle circle. -/
theorem exists_bandRetraction {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {G : ℝ × ℝ → S} (hG : IsBand G) :
    ∃ H : S × ℝ → S, ContinuousOn H ((G '' {p | |p.2| < 1}) ×ˢ univ) ∧
      ∀ y ∈ G '' {p | |p.2| < 1}, H (y, 0) = y ∧ H (y, 1) ∈ range (fun s => G (s, 0)) ∧
        ∀ τ, H (y, τ) ∈ G '' {p | |p.2| < 1} := by
  classical
  set W := G '' {p | |p.2| < 1}
  set c : ℝ → ℝ := fun τ => 1 - (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ)
  have hc : Continuous c :=
    continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)
  have hc1 : ∀ τ, |c τ| ≤ 1 := fun τ => by
    obtain ⟨h0, h1⟩ := (projIcc (0 : ℝ) 1 zero_le_one τ).2
    exact abs_le.2 ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  let q : S → ℝ × ℝ := fun y => invFunOn G {p | |p.2| < 1} y
  have hq : ∀ y ∈ W, |(q y).2| < 1 ∧ G (q y) = y := fun y hy =>
    ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hind : ∀ y ∈ W, ∀ p, |p.2| < 1 → G p = y → ∀ t,
      G ((q y).1, t * (q y).2) = G (p.1, t * p.2) := fun y hy p hp hpy t => by
    obtain ⟨h2, k, hk⟩ := hG.injective _ p (hq y hy).1 hp ((hq y hy).2.trans hpy.symm)
    rw [h2, show (q y).1 = p.1 + k * (2 * π) by linarith]
    exact hG.periodic_int k _ _
  refine ⟨fun x => G ((q x.1).1, c x.2 * (q x.1).2), ?_, fun y hy => ⟨?_, ?_, fun τ => ?_⟩⟩
  · rintro ⟨y, τ⟩ ⟨hy, -⟩
    obtain ⟨p, hp, rfl⟩ := hy
    have hl := hG.isLocalDiffeomorphAt p hp
    set l := hl.localInverse
    have hlc : ContinuousAt l (G p) := hl.localInverse_contMDiffAt.continuousAt
    have hlp : l (G p) = p := hl.localInverse_left_inv hl.localInverse_mem_target
    refine ContinuousWithinAt.congr_of_eventuallyEq_of_mem
      (f := fun x : S × ℝ => G ((l x.1).1, c x.2 * (l x.1).2)) ?_ ?_
      ⟨mem_image_of_mem G hp, trivial⟩
    · refine (hG.contMDiff.continuous.continuousAt.comp ?_).continuousWithinAt
      have : ContinuousAt (fun x : S × ℝ => l x.1) (G p, τ) :=
        ContinuousAt.comp (g := l) hlc continuousAt_fst
      exact this.fst.prodMk ((hc.comp continuous_snd).continuousAt.mul this.snd)
    · have h1 : ∀ᶠ y in 𝓝 (G p), |(l y).2| < 1 :=
        (ContinuousAt.eventually_lt (hlc.snd.abs) continuousAt_const (by rw [hlp]; exact hp))
      filter_upwards [nhdsWithin_le_nhds (continuousAt_fst.eventually
        (h1.and hl.localInverse_eventuallyEq_right)),
        self_mem_nhdsWithin] with x hx hxW
      exact hind _ hxW.1 _ hx.1 hx.2 _
  · show G ((q y).1, c 0 * (q y).2) = y
    simp [c, (hq y hy).2]
  · exact ⟨(q y).1, by simp [c]⟩
  · refine mem_image_of_mem G (show |c τ * (q y).2| < 1 from ?_)
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hc1 τ)) (hq y hy).1

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace ℂ S]
  {n : ℕ} {γ : Fin n → Circle → S} {a b : S}

/-- A surface of genus `n` cut along a system of `n` circles, with two marks off them, is a
punctured plane with the marks at zero and infinity. -/
theorem exists_markedCoordinate [RiemannSurface S] {avoid : Set S}
    (hX : Surface.IsOfType S n 0 0) (hn : 0 < n) (hγ : IsSystem avoid γ)
    (ha : a ∉ ⋃ i, range (γ i)) (hb : b ∉ ⋃ i, range (γ i)) (hab : a ≠ b) :
    ∃ (f : S → ℂ) (P : Set ℂ), IsMarkedCoordinate (⋃ i, range (γ i))ᶜ a b f P := by
  obtain ⟨e, -, -, hmodel⟩ := exists_planeModel hX hγ
  obtain ⟨E⟩ : Nonempty (Fin n × Bool ≃ Option (Fin (2 * n - 1))) :=
    ⟨Fintype.equivOfCardEq (by simp; omega)⟩
  obtain ⟨φ, χ, δ, hφ, hχ, hinv, hφA, hχA, -⟩ := hmodel E
  set O : Set ℂ := (range fun l : Fin (2 * n - 1) => ((l : ℕ) : ℂ))ᶜ
  set A : Set S := (⋃ i, range (γ i))ᶜ
  -- the homeomorphism with the punctured plane
  let Θ : A ≃ₜ O :=
    { toFun := fun x => ⟨χ x, hχA x.2⟩
      invFun := fun z => ⟨φ z, hφA z.2⟩
      left_inv := fun x => Subtype.ext (hinv.2 x.2)
      right_inv := fun z => Subtype.ext (hinv.1 z.2)
      continuous_toFun :=
        (continuousOn_iff_continuous_domRestrict.1 hχ.continuousOn).subtype_mk _
      continuous_invFun :=
        (continuousOn_iff_continuous_domRestrict.1 hφ.continuousOn).subtype_mk _ }
  -- the plane in the sphere
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let c : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.symm
  set st := (stereographic' 2 v).trans c.toHomeomorph.toOpenPartialHomeomorph
  have hsrc : st.source = {v}ᶜ := by simp [st]
  have htgt : st.target = univ := by simp [st]
  have hst : IsEmbedding st.symm :=
    (OpenPartialHomeomorph.isOpenEmbedding _
      (by rw [OpenPartialHomeomorph.symm_source]; exact htgt)).isEmbedding
  set g : A → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x => st.symm (Θ x)
  have hg : IsEmbedding g := hst.comp (IsEmbedding.subtypeVal.comp Θ.isEmbedding)
  have hfin : (range g)ᶜ.Finite := by
    refine (((finite_range fun l : Fin (2 * n - 1) => ((l : ℕ) : ℂ)).image st.symm).insert v).subset
      fun y hy => ?_
    by_contra hm
    simp only [mem_insert_iff, not_or] at hm
    have hys : y ∈ st.source := by rw [hsrc]; exact hm.1
    have hO : st y ∈ O := fun hl => hm.2 ⟨st y, hl, st.left_inv hys⟩
    exact hy ⟨Θ.symm ⟨st y, hO⟩, by simp [g, st.left_inv hys]⟩
  obtain ⟨f, P, η, -, hP, hf, himg, hPη, -, hball, hclo⟩ :=
    exists_planeCoordinate hg hfin ha hb hab
  exact ⟨f, P, hP, fun h0 => hPη 0 h0 (by simp), hf, himg, hball, hclo⟩

variable {X : Type*} [TopologicalSpace X] {e : S → X}

/-- Small circles about the punctures bound discs in a set when the circles do and the surface off
a closed set away from the circles lies in it. -/
theorem hasCaps_of_discs [RiemannSurface S]
    (hγs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) {A : Set S}
    (hcl : closure A ⊆ A ∪ ⋃ i, range (γ i)) {f : S → ℂ} {P : Set ℂ}
    (hf : IsMarkedCoordinate A a b f P) (he : Continuous e) {K : Set S} (hK : IsClosed K)
    (hKγ : ∀ i, Disjoint (range (γ i)) K) {B : Set X} (heB : ∀ y ∉ K, e y ∈ B)
    (hd : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, X), range F ⊆ B ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ i u)) :
    HasCaps A a b f P e B := by
  classical
  -- bands about the circles off the marks
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding hγs hγd
  set δ : Fin n → ℝ → S := fun k θ => γ k (Circle.exp θ) with hδ
  have hr : ∀ k, range (δ k) = range (γ k) := fun k => Circle.exp_surjective.range_comp (γ k)
  obtain ⟨G, hG, hG0, hGab, hGd⟩ := Isotopy.exists_isBand (γ := δ)
    (fun k => (hγs k).contMDiff.comp contMDiff_circleExp)
    (fun k θ => by simp only [hδ, Circle.periodic_exp θ])
    (fun k s => by
      rw [RegionIndex.curveVelocity_comp_exp (hfam.contMDiff k)]
      exact hfam.velocity_ne_zero k _)
    (fun k s t h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hfam.injective k h)
      exact ⟨m, by linarith⟩)
    (fun i j hij => by
      show Disjoint (range (δ i)) (range (δ j))
      rw [hr, hr]; exact hγd hij)
    (K := K) hK fun i => by rw [hr]; exact hKγ i
  set W : Fin n → Set S := fun i => G i '' {p | |p.2| < 1} with hWdef
  have hWo : ∀ i, IsOpen (W i) := fun i => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Φ, hpΦ, hΦ⟩ := (hG i).isLocalDiffeomorphAt p hp
    rw [hΦ hpΦ]
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter (isOpen_lt continuous_snd.abs continuous_const))
      inter_subset_left).mem_nhds ⟨p, ⟨hpΦ, hp⟩, rfl⟩) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq.2, hΦ hq.1⟩
  have hWK : ∀ i, ∀ y ∈ W i, y ∉ K := fun i y hy => by
    obtain ⟨p, hp, rfl⟩ := hy
    exact hGab i p hp
  have hcore : ∀ i, range (γ i) ⊆ W i := fun i => by
    rw [← hr]
    rintro _ ⟨s, rfl⟩
    exact ⟨(s, 0), by simp, hG0 i s⟩
  intro p hp R hR
  obtain ⟨r₀, hr₀, hdis⟩ := hf.ball_disjoint ((⋃ i, W i)ᶜ ∩ closure A)
    ((isOpen_iUnion hWo).isClosed_compl.inter isClosed_closure).isCompact
    (fun y hy => (hcl hy.2).resolve_right fun h => hy.1 (iUnion_mono hcore h)) p hp
  obtain ⟨ε, hε, hεP⟩ := Metric.mem_nhds_iff.1
    (((hf.finite.insert 0).sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds (x := p)
      fun h => h.2 rfl)
  set r := min R (min r₀ ε) / 2 with hrdef
  have hr0 : 0 < r := by positivity
  have hrR : r ≤ R ∧ r < r₀ ∧ r < ε := by
    have h1 := min_le_left R (min r₀ ε)
    have h2 := (min_le_right R (min r₀ ε)).trans (min_le_left _ _)
    have h3 := (min_le_right R (min r₀ ε)).trans (min_le_right _ _)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨g, hgc, -, -, hg, hgf⟩ := hf.exists_inverse
  -- the small loop
  have hz : ∀ u : Circle, p + r • (u : ℂ) ∈ (insert 0 P)ᶜ ∧ dist (p + r • (u : ℂ)) p = r :=
      fun u => by
    have hdd : dist (p + r • (u : ℂ)) p = r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg hr0.le]
    refine ⟨fun h => ?_, hdd⟩
    refine hεP (mem_ball.2 (hdd.trans_lt hrR.2.2)) ⟨h, fun he' => ?_⟩
    rw [mem_singleton_iff.1 he', dist_self] at hdd
    linarith
  set c : Circle → S := fun u => g (p + r • (u : ℂ)) with hcdef
  have hc : Continuous c := hgc.comp_continuous (by fun_prop) fun u h => (hz u).1 (Or.inr h)
  have hcmem : ∀ u, c u ∈ ⋃ i, W i := fun u => by
    by_contra h
    obtain ⟨h1, h2⟩ := hg _ (hz u).1
    exact disjoint_left.1 hdis (mem_ball.2 ((hz u).2.trans_lt hrR.2.1))
      ⟨c u, ⟨⟨h, subset_closure h1.1⟩, h1.2⟩, h2⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcmem 1)
  have hci : ∀ u, c u ∈ W i := by
    have hsub := (isPreconnected_range hc).subset_left_of_subset_union (hWo i)
      (isOpen_biUnion (s := {j | j ≠ i}) fun j _ => hWo j)
      (disjoint_left.2 fun y hy hy' => by
        obtain ⟨j, hj, q, hq, hqy⟩ := mem_iUnion₂.1 hy'
        obtain ⟨q', hq', hqy'⟩ := hy
        exact hj (hGd j i q q' hq hq' (hqy.trans hqy'.symm)))
      (by
        rintro _ ⟨u, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcmem u)
        rcases eq_or_ne j i with rfl | h
        exacts [Or.inl hj, Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩)])
      ⟨_, mem_range_self 1, hi⟩
    exact fun u => hsub (mem_range_self u)
  obtain ⟨H, hH, hHW⟩ := exists_bandRetraction (hG i)
  set c₁ : Circle → S := fun u => H (c u, 1)
  have hHc : Continuous fun x : ℝ × Circle => H (c x.2, 1 - x.1) :=
    hH.comp_continuous (by fun_prop) fun x => ⟨hci x.2, trivial⟩
  have hc₁ : range c₁ ⊆ range (γ i) := by
    rintro _ ⟨u, rfl⟩
    rw [← hr]
    obtain ⟨s, hs⟩ := (hHW _ (hci u)).2.1
    exact ⟨s, (hG0 i s).symm.trans hs⟩
  -- the disc on the circle
  obtain ⟨F, hF, hFc⟩ := hd i
  have hemb := (hγs i).isEmbedding
  choose q hq using fun u => hc₁ (mem_range_self u)
  have hqc : Continuous q := hemb.continuous_iff.2 (by
    rw [show γ i ∘ q = c₁ from funext hq]
    exact hH.comp_continuous (by fun_prop) fun u => ⟨hci u, trivial⟩)
  obtain ⟨F₁, hF₁, hF₁c⟩ : ∃ F₁ : C(closedBall (0 : ℂ) 1, X), range F₁ ⊆ B ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F₁ ζ = e (H (c u, 1)) := by
    let φ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun x => ⟨(q ⟨x, x.2⟩ : ℂ), (q ⟨x, x.2⟩).2⟩
    have hφ : Continuous φ := (continuous_subtype_val.comp
      (hqc.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
    have hmem : ∀ ζ : closedBall (0 : ℂ) 1,
        Homeomorph.radialFun φ ζ ∈ closedBall (0 : ℂ) 1 := fun ζ => by
      rw [mem_closedBall_zero_iff, Homeomorph.norm_radialFun]
      exact mem_closedBall_zero_iff.1 ζ.2
    refine ⟨F.comp ⟨fun ζ => ⟨Homeomorph.radialFun φ ζ, hmem ζ⟩,
      ((Homeomorph.continuous_radialFun hφ).comp continuous_subtype_val).subtype_mk _⟩,
      fun y hy => hF (range_comp_subset_range _ _ hy), fun ζ u hu => ?_⟩
    show F _ = e (c₁ u)
    rw [hFc _ (q u) ?_, hq]
    show Homeomorph.radialFun φ (ζ : ℂ) = _
    rw [hu]
    exact Homeomorph.radialFun_of_mem_sphere φ ⟨(u : ℂ), u.2⟩
  obtain ⟨F₂, hF₂, hF₂c⟩ := exists_disc_of_homotopy (G := fun x => e (H (c x.2, 1 - x.1)))
    (he.comp hHc) (A := B) (fun t _ u => by
      exact heB _ (hWK i _ ((hHW _ (hci u)).2.2 (1 - t))))
    ⟨F₁, hF₁, fun ζ u hu => by simpa using hF₁c ζ u hu⟩
  refine ⟨r, ⟨hr0, hrR.1⟩, F₂, hF₂, fun ζ y hy hζ hy' => ?_⟩
  rw [hF₂c ζ ⟨(ζ : ℂ), mem_sphere_zero_iff_norm.2 hζ⟩ rfl, ← hgf y hy, hy']
  simp only [sub_self]
  exact congrArg e (hHW _ (hci ⟨(ζ : ℂ), mem_sphere_zero_iff_norm.2 hζ⟩)).1

/-- **Paths off a system.**  On a surface of genus `n` cut along `n` circles which are mapped to
loops bounding discs off a bad set, two paths between two marks are mapped to paths homotopic
off it. -/
theorem isAvoidingHomotopic_of_system [RiemannSurface S] {avoid : Set S}
    (hX : Surface.IsOfType S n 0 0) (hn : 0 < n) (hγ : IsSystem avoid γ)
    (ha : a ∉ ⋃ i, range (γ i)) (hb : b ∉ ⋃ i, range (γ i)) (hab : a ≠ b) (he : Continuous e)
    {A' bad : Set X} (heA : ∀ y, e y ∈ A') (hebad : ∀ y, e y ∈ bad → y = a ∨ y = b)
    (hd : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, X), range F ⊆ A' \ bad ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ i u))
    {σ σ' : ℝ → S} (hσ : ContinuousOn σ (Icc 0 1)) (hσ' : ContinuousOn σ' (Icc 0 1))
    (hσA : ∀ s ∈ Ioo (0 : ℝ) 1, σ s ∉ ⋃ i, range (γ i) ∧ σ s ≠ a ∧ σ s ≠ b)
    (hσA' : ∀ s ∈ Ioo (0 : ℝ) 1, σ' s ∉ ⋃ i, range (γ i) ∧ σ' s ≠ a ∧ σ' s ≠ b)
    (h0 : σ 0 = b) (h1 : σ 1 = a) (h0' : σ' 0 = b) (h1' : σ' 1 = a) :
    IsAvoidingHomotopic A' bad (e ∘ σ) (e ∘ σ') := by
  obtain ⟨f, P, hf⟩ := exists_markedCoordinate hX hn hγ ha hb hab
  have heB : ∀ y, y ≠ a → y ≠ b → e y ∈ A' \ bad := fun y h1 h2 =>
    ⟨heA y, fun h => (hebad y h).elim h1 h2⟩
  refine isAvoidingHomotopic_of_cappedSphere hf he (fun y hy => ?_)
    (hasCaps_of_discs hγ.isSmoothEmbedding hγ.disjoint
      (fun y _ => (em (y ∈ ⋃ i, range (γ i))).elim .inr .inl) hf he (K := {a, b})
      (toFinite _).isClosed
      (fun i => disjoint_right.2 fun y hy hy' => hy.elim
        (fun h => ha (mem_iUnion.2 ⟨i, h ▸ hy'⟩)) fun h => hb (mem_iUnion.2 ⟨i, h ▸ hy'⟩))
      (fun y hy => heB y (fun h => hy (Or.inl h)) fun h => hy (Or.inr h)) hd)
    sdiff_subset disjoint_sdiff_left (heA a) (heA b)
    hσ hσ' (fun s hs => ⟨(hσA s hs).1, ?_⟩) (fun s hs => ⟨(hσA' s hs).1, ?_⟩) h0 h1 h0' h1' ha hb
  · obtain ⟨-, h2⟩ := hy
    exact heB y (fun h => h2 (Or.inl h)) fun h => h2 (Or.inr h)
  · simpa [not_or] using (hσA s hs).2
  · simpa [not_or] using (hσA' s hs).2

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
