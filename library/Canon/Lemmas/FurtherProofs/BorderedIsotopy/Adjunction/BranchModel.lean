/-
The sheets of a twisted curve near a point of the open strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.BranchModel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.DomainWinding
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.TwistedOrder

/-!
# The cycles of a twisted curve

About each preimage of a point of the open strip the projection of a twisted curve is a power, and
in the coordinates the moving map is a curve.  So the cycles over the point are those of the moving
map; the tautological map lists the values of the surface projection itself on their sheets.

## Main results

* `BorderedFloer.Isotopy.IsInsideCurve.isSurfaceCurveOn_disc`: coordinates at a preimage.
* `BorderedFloer.Isotopy.Adjunction.exists_cycles`: the cycles.
* `BorderedFloer.Isotopy.Adjunction.eventually_points`: the values on the sheets.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer SymmetricProductSpace FloerAnalysis CauchyTransform
  BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Strips.Adjunction

/-- Inverse coordinates inside are holomorphic, so the surface projection read in them solves the
equation along the power. -/
theorem IsInsideCurve.isSurfaceCurveOn_disc {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X]
    {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a} {Pm Pp : Set X}
    {C : Set S} {u : X → S} {v : X → ℂ} [BorderedRiemannSurface X]
    (h : IsInsideCurve J Pm Pp C u v) {c : ℂ} {m : ℕ}
    {Φ : OpenPartialHomeomorph X ℂ} {r : ℝ} (hr0 : 0 < r) (hr : ball (0 : ℂ) r ⊆ Φ.target)
    (hval : ∀ p ∈ Φ.source, p ∉ (𝓡∂ 2).boundary X ∧ v p = c + Φ p ^ m)
    (hhol : ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ z : ℂ, 0 < z.im →
      EuclideanHalfSpace.ofComplex z ∈ e.target → DiscBranchedCover.param e z ∈ Φ.source →
      DifferentiableAt ℂ (fun w => Φ (DiscBranchedCover.param e w)) z ∧
        deriv (fun w => Φ (DiscBranchedCover.param e w)) z ≠ 0) :
    IsSurfaceCurveOn J (u ∘ Φ.symm) (fun z => c + z ^ m) (ball 0 r) := by
  open DiscBranchedCover in
  have key : ∀ z ∈ ball (0 : ℂ) r, ∃ t : Set ℂ, z ∈ t ∧
      IsSurfaceCurveOn J (u ∘ Φ.symm) (fun z => c + z ^ m) t := by
    intro z hz
    have hp := Φ.map_target (hr hz)
    set p := Φ.symm z
    set e := chartAt (EuclideanHalfSpace 2) p
    have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
    have hpe : p ∈ e.source := mem_chart_source _ _
    set g : ℂ → ℂ := fun y => coord e (Φ.symm y)
    set O := ball (0 : ℂ) r ∩ Φ.symm ⁻¹' e.source
    have hO : IsOpen O :=
      (Φ.continuousOn_symm.mono hr).isOpen_inter_preimage isOpen_ball e.open_source
    have hgm : ∀ y ∈ O, 0 < (g y).im ∧ EuclideanHalfSpace.ofComplex (g y) ∈ e.target := fun y hy =>
      ⟨(coord_im_nonneg e _).lt_of_ne' fun h0 =>
        (hval _ (Φ.map_target (hr hy.1))).1 ((coord_im_eq_zero_iff he hy.2).1 h0),
        (coord_mem_half e hy.2).2⟩
    have hpar : ∀ y ∈ O, param e (g y) = Φ.symm y := fun y hy => param_coord e hy.2
    have hgd : DifferentiableOn ℂ g O := fun y hy => by
      obtain ⟨hd, hd'⟩ := hhol e he (g y) (hgm y hy).1 (hgm y hy).2
        (by rw [hpar y hy]; exact Φ.map_target (hr hy.1))
      have hgc : ContinuousAt g y := ((continuousOn_coord e).continuousAt
        (e.open_source.mem_nhds hy.2)).comp
          (Φ.continuousAt_symm (hr hy.1))
      refine (HasDerivAt.of_local_left_inverse hgc hd.hasDerivAt hd'
        ?_).differentiableAt.differentiableWithinAt
      filter_upwards [hO.mem_nhds hy] with y' hy'
      rw [hpar y' hy', Φ.right_inv (hr hy'.1)]
    have hc := (h.curve e he).comp_holomorphic hO hgd fun y hy => hgm y hy
    have eU : EqOn ((u ∘ param e) ∘ g) (u ∘ Φ.symm) O := fun y hy => by
      simp only [Function.comp_apply, hpar y hy]
    have eW : EqOn ((v ∘ param e) ∘ g) (fun z => c + z ^ m) O := fun y hy => by
      simp only [Function.comp_apply, hpar y hy,
        (hval _ (Φ.map_target (hr hy.1))).2, Φ.right_inv (hr hy.1)]
    refine ⟨O, ⟨hz, hpe⟩, hc.path, hc.positive, hc.isOpen, hc.smooth.congr fun y hy => (eU hy).symm,
      by fun_prop, fun y hy => (congrArg Complex.re (eW hy)) ▸ hc.strip y hy, fun y hy => ?_⟩
    have hev : (u ∘ Φ.symm) =ᶠ[𝓝 y] ((u ∘ param e) ∘ g) :=
      eventually_of_mem (hO.mem_nhds hy) fun y' hy' => (eU hy').symm
    have e1 := eW hy
    simp only at e1 ⊢
    rw [hev.mfderiv_eq, ← e1, hev.eq_of_nhds]
    exact hc.equation y hy
  choose! t ht hcv using key
  have h0 := hcv 0 (mem_ball_self hr0)
  exact ⟨h0.path, h0.positive, isOpen_ball,
    fun z hz => (((hcv z hz).smooth z (ht z hz)).contMDiffAt
      ((hcv z hz).isOpen.mem_nhds (ht z hz))).contMDiffWithinAt, by fun_prop,
    fun z hz => (hcv z hz).strip z (ht z hz), fun z hz => (hcv z hz).equation z (ht z hz)⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u U : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {N : Set H.Surface} {c : ℂ} {r : ℝ} {K : ℕ} {q : Fin K → X} {n : Fin K → ℕ}
  {Φ : Fin K → OpenPartialHomeomorph X ℂ}

namespace Adjunction

/-- **Cycles exist** over every point of the open strip. -/
theorem exists_cycles (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N) {c : ℂ}
    (hc : c.re ∈ Ioo (0 : ℝ) 1) :
    ∃ (r : ℝ) (K : ℕ) (q : Fin K → X) (n : Fin K → ℕ)
      (Φ : Fin K → OpenPartialHomeomorph X ℂ), IsCycleSystem H.1 J Pm Pp E
        (H.moving Pm Pp u v) v c r q n Φ := by
  classical
  have := h.source.1
  have := h.source.2
  have hv := h.isStripMap
  have hQ := (h.fibre_bounds.1 c (Ioo_subset_Icc_self hc)).1
  set Q := {p | p ∉ Pm ∪ Pp ∧ v p = c}
  have hint : ∀ p ∈ Q, p ∉ (𝓡∂ 2).boundary X := fun p hp hb => by
    rcases hv.boundary p hb hp.1 with h0 | h0 <;> rw [hp.2] at h0
    · exact hc.1.ne' h0
    · exact hc.2.ne h0
  obtain ⟨W, hW, hWd⟩ := hQ.t2_separation
  set K := hQ.toFinset.card
  set q : Fin K → X := fun j => (hQ.toFinset.equivFin.symm j : X)
  have hqQ : ∀ j, q j ∈ Q := fun j => hQ.mem_toFinset.1 (hQ.toFinset.equivFin.symm j).2
  have hqinj : Function.Injective q := fun i j e =>
    hQ.toFinset.equivFin.symm.injective (Subtype.ext e)
  have hqsurj : ∀ p ∈ Q, ∃ j, q j = p := fun p hp =>
    ⟨hQ.toFinset.equivFin ⟨p, hQ.mem_toFinset.2 hp⟩, by simp [q]⟩
  choose n Φ hn hmem h0 hsub hval hhol hone using fun j =>
    hv.exists_disc (hint _ (hqQ j)) ((hW (q j)).2.mem_nhds (hW (q j)).1)
  choose ρ hρ hρsub using fun j => Metric.mem_nhds_iff.1
    ((Φ j).open_target.mem_nhds (h0 j ▸ (Φ j).map_source (hmem j)))
  obtain ⟨r, hr, hrρ⟩ : ∃ r > 0, ∀ j, r ≤ ρ j := by
    rcases isEmpty_or_nonempty (Fin K) with hK | hK
    · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min ρ
      exact ⟨ρ j₀, hρ j₀, hj₀⟩
  have hvalue : ∀ j, ∀ p ∈ (Φ j).source, p ∉ (𝓡∂ 2).boundary X ∧ v p = c + Φ j p ^ n j :=
    fun j p hp => (hqQ j).2 ▸ hval j p hp
  have hdisj : Pairwise fun i j => Disjoint (Φ i).source (Φ j).source := fun i j hne =>
    (hWd (hqQ i) (hqQ j) fun e => hne (hqinj e)).mono (hsub i) (hsub j)
  have hfib : ∀ᶠ a in 𝓝 c, ∀ p, p ∉ Pm ∪ Pp → v p = a → ∃ j, p ∈ (Φ j).source := by
    set f := StripCover.completion v Pm Pp
    have hclosed : IsClosed (f '' (⋃ j, (Φ j).source)ᶜ) :=
      ((isOpen_iUnion fun j => (Φ j).open_source).isClosed_compl.isCompact.image
        hv.continuous_completion).isClosed
    have hnot : StripCover.toDisc c ∉ f '' (⋃ j, (Φ j).source)ᶜ := by
      rintro ⟨p, hp, hpc⟩
      obtain ⟨j, hj⟩ := hqsurj p ((hv.completion_fibre (Ioo_subset_Icc_self hc)).subset hpc)
      exact hp (mem_iUnion.2 ⟨j, hj ▸ hmem j⟩)
    have hcont : ContinuousAt StripCover.toDisc c := by
      refine ContinuousAt.div ?_ ?_ (StripCover.exp_add_I_ne_zero (Ioo_subset_Icc_self hc)) <;>
        fun_prop
    filter_upwards [hcont.eventually_mem (hclosed.isOpen_compl.mem_nhds hnot)] with a ha p hp hpa
    by_contra hcon
    refine ha ⟨p, fun hh => hcon (mem_iUnion.1 hh), ?_⟩
    rw [← hpa]
    exact StripCover.IsStripMap.completion_of_notMem hp
  have hnotP : ∀ j, ∀ p ∈ (Φ j).source, p ∉ Pm ∪ Pp ∪ E := fun j p hp hP =>
    (hvalue j p hp).1 (h.punctures.2.1 hP)
  -- the count from a nearby regular value
  have hsum : ∑ j, n j = H.genus := by
    obtain ⟨a, ⟨⟨⟨hafib, hare⟩, har⟩, haB⟩, hac⟩ := ((((hfib.and
      ((Complex.continuous_re.continuousAt (x := c)).eventually_mem (isOpen_Ioo.mem_nhds hc))).and
      (eventually_all.2 fun j => (ball_mem_nhds c (pow_pos hr (n j))))).and
      ((h.fibre_bounds.2.2.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        (fun hh => hh.2 (mem_singleton c)))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := {c}ᶜ))).exists
    have hcount : {p | p ∉ Pm ∪ Pp ∧ v p = a}.ncard = H.genus := by
      by_contra hne
      exact haB ⟨⟨Ioo_subset_Icc_self hare, hne⟩, hac⟩
    set d := a - c with hd
    have hd0 : d ≠ 0 := sub_ne_zero.2 hac
    set root : (Σ j, Fin (n j)) → ℂ := fun b =>
      Complex.exp (2 * Real.pi * Complex.I / n b.1) ^ (b.2 : ℕ) * d ^ ((n b.1 : ℂ)⁻¹)
    have hrootn : ∀ b, root b ^ n b.1 = d := fun b => by
      simp only [root]
      rw [mul_pow, ← pow_mul, mul_comm (b.2 : ℕ), pow_mul,
        (Complex.isPrimitiveRoot_exp (n b.1) (hn b.1).ne').pow_eq_one, one_pow, one_mul,
        Complex.cpow_nat_inv_pow _ (hn b.1).ne']
    have hrootball : ∀ b, root b ∈ (Φ b.1).target := fun b => by
      refine hρsub b.1 (ball_subset_ball (hrρ b.1) ?_)
      rw [mem_ball_zero_iff]
      refine lt_of_pow_lt_pow_left₀ (n b.1) hr.le ?_
      rw [← norm_pow, hrootn]
      simpa [hd, dist_eq_norm] using har b.1
    have hset : {p | p ∉ Pm ∪ Pp ∧ v p = a} = range fun b => (Φ b.1).symm (root b) := by
      ext p
      refine ⟨fun ⟨hp, hpa⟩ => ?_, ?_⟩
      · obtain ⟨j, hj⟩ := hafib p hp hpa
        have hpow : Φ j p ^ n j = d := by
          have := (hvalue j p hj).2
          rw [hpa] at this
          simp [hd, this]
        have hne : d ^ ((n j : ℂ)⁻¹) ≠ 0 := fun e0 => hd0 (by
          rw [← Complex.cpow_nat_inv_pow d (hn j).ne', e0, zero_pow (hn j).ne'])
        have : NeZero (n j) := ⟨(hn j).ne'⟩
        obtain ⟨i, hi, e⟩ := (Complex.isPrimitiveRoot_exp (n j) (hn j).ne').eq_pow_of_pow_eq_one
          (ξ := Φ j p / d ^ ((n j : ℂ)⁻¹)) (by
            rw [div_pow, hpow, Complex.cpow_nat_inv_pow _ (hn j).ne', div_self hd0])
        exact ⟨⟨j, ⟨i, hi⟩⟩, by
          simp only [root, e, div_mul_cancel₀ _ hne, (Φ j).left_inv hj]⟩
      · rintro ⟨b, rfl⟩
        have hm := (Φ b.1).map_target (hrootball b)
        refine ⟨fun hh => hnotP _ _ hm (Or.inl hh), ?_⟩
        rw [(hvalue _ _ hm).2, (Φ b.1).right_inv (hrootball b), hrootn]
        simp [hd]
    have hinj : Function.Injective fun b : Σ j, Fin (n j) => (Φ b.1).symm (root b) := by
      rintro ⟨j, i⟩ ⟨j', i'⟩ hb
      have hj : j = j' := by
        by_contra hne
        refine disjoint_left.1 (hdisj hne) ((Φ j).map_target (hrootball ⟨j, i⟩)) ?_
        simp only at hb
        rw [hb]
        exact (Φ j').map_target (hrootball ⟨j', i'⟩)
      subst hj
      have h1 := (Φ j).symm.injOn (hrootball ⟨j, i⟩) (hrootball ⟨j, i'⟩) hb
      have h2 := mul_right_cancel₀ (fun e0 : d ^ ((n j : ℂ)⁻¹) = 0 => hd0 (by
        rw [← Complex.cpow_nat_inv_pow d (hn j).ne', e0, zero_pow (hn j).ne'])) h1
      rw [Fin.ext ((Complex.isPrimitiveRoot_exp (n j) (hn j).ne').pow_inj i.2 i'.2 h2)]
    rw [hset, ncard_range_of_injective hinj] at hcount
    simpa [Nat.card_eq_fintype_card] using hcount
  exact ⟨r, K, q, n, Φ, hr, hn, hsum, fun j => ⟨hmem j, h0 j⟩, hdisj,
    fun j => (ball_subset_ball (hrρ j)).trans (hρsub j),
    fun j p hp => ⟨hnotP j p hp, (hvalue j p hp).2⟩, hhol,
    fun j => (h.isInsideCurve hJ).isSurfaceCurveOn_disc hr ((ball_subset_ball (hrρ j)).trans
      (hρsub j)) (hvalue j) (hhol j), hfib⟩

/-- The sheets are continuous. -/
theorem continuousAt_sheet (hs : IsCycleSystem H.1 J Pm Pp E U v c r q n Φ) (a : Σ j, Fin (n j))
    {η : ℂ} (hη : ‖η‖ < min r 1) : ContinuousAt (sheet n Φ a) η :=
  ((Φ a.1).continuousAt_symm (hs.ball_subset a.1 (hs.mem_ball a hη))).comp
    (f := fun η : ℂ => Complex.exp (2 * Real.pi * Complex.I / n a.1) ^ (a.2 : ℕ) *
      η ^ (commonPower n / n a.1)) (by fun_prop)

/-- The tuple of the sheets at the parameter of the common power. -/
theorem eventually_points (hs : IsCycleSystem H.1 J Pm Pp E U v c r q n Φ) (hu : Continuous u)
    (hw : IsTautological H.1 Pm Pp u v w)
    (hc : c.re ∈ Ioo (0 : ℝ) 1) (e : Fin H.genus ≃ Σ j, Fin (n j)) :
    ∀ᶠ η in 𝓝 (0 : ℂ), diskExtension w (stripMap (c + η ^ commonPower n)) =
      SymmetricProductSpace.mk (fun i => u (sheet n Φ (e i) η)) := by
  obtain ⟨B, hB, hBw⟩ := id hw
  have hpos : 0 < commonPower n := Finset.prod_pos fun i _ => hs.pos i
  set a : ℂ → ℂ := fun η => c + η ^ commonPower n
  have ha : Continuous a := by fun_prop
  have ha0 : a 0 = c := by simp [a, zero_pow hpos.ne']
  have hre : ∀ᶠ η in 𝓝 (0 : ℂ), (a η).re ∈ Ioo (0 : ℝ) 1 :=
    (Complex.continuous_re.comp ha).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds (by rwa [Function.comp_apply, ha0]))
  have hgood : ∀ᶠ η in 𝓝[≠] (0 : ℂ),
      diskExtension w (stripMap (a η)) = SymmetricProductSpace.mk (fun i =>
        u (sheet n Φ (e i) η)) := by
    have hfin : ((fun p : ℝ × ℝ => (p.1 + p.2 * Complex.I : ℂ)) '' B \ {c}).Finite :=
      (hB.image _).subset sdiff_subset
    filter_upwards [nhdsWithin_le_nhds hs.eventually_exists_sheet, nhdsWithin_le_nhds hre,
      nhdsWithin_le_nhds (ha.continuousAt.eventually_mem (hfin.isClosed.isOpen_compl.mem_nhds
        (fun hh => hh.2 ha0))), self_mem_nhdsWithin] with η ⟨hη, hex⟩ hηre hηB hη0
    have hne : a η ≠ c := fun hh => pow_ne_zero (commonPower n) hη0 (by simpa [a] using hh)
    obtain ⟨s, hs', hsw⟩ := hBw ((a η).re, (a η).im)
      (fun hp => hηB ⟨⟨_, hp, by simp⟩, hne⟩) hηre
    simp only [Complex.re_add_im] at hs'
    simp only [stripForm, Complex.re_add_im] at hsw
    classical
    have himg : s = Finset.univ.image fun i => sheet n Φ (e i) η := Finset.ext fun p => by
      simp only [hs', Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨i, hi⟩ => hi ▸ ?_⟩
      · obtain ⟨b, hb⟩ := hex p h1 h2
        exact ⟨e.symm b, by rw [e.apply_symm_apply, hb]⟩
      · obtain ⟨-, h1, h2⟩ := hs.sheet_spec (e i) hη
        exact ⟨fun hh => h1 (Or.inl hh), h2⟩
    refine SymmetricProductSpace.ext ?_
    have hinj : Function.Injective fun i => sheet n Φ (e i) η :=
      (hs.sheet_injective hη hη0).comp e.injective
    rw [hsw, himg, Finset.image_val_of_injOn hinj.injOn, Multiset.map_map,
      SymmetricProductSpace.points_mk, Fin.univ_val_map]
    rfl
  refine eventually_nhdsWithin_iff.1 hgood |>.mono fun η hη => ?_
  rcases eq_or_ne η 0 with rfl | hη0
  · have hin : ‖stripMap c‖ < 1 := norm_stripMap_lt hc.1 hc.2
    have hcur : ∀ i, ContinuousAt (fun η => u (sheet n Φ (e i) η)) 0 := fun i =>
      hu.continuousAt.comp (continuousAt_sheet hs (e i) (by simpa using lt_min hs.r_pos one_pos))
    have h1 : Tendsto (fun η => diskExtension w (stripMap (a η))) (𝓝[≠] 0)
        (𝓝 (diskExtension w (stripMap (a 0)))) := by
      refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
      refine ((MultiplicityUnique.continuousOn_diskExtension w).continuousAt
        (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 ?_))).comp ?_
      · rwa [ha0]
      · exact ((hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero (w := a 0)
          (by rw [ha0]; exact hc.1.le) (by rw [ha0]; exact hc.2.le))).continuousAt).comp
            ha.continuousAt
    have h2 : Tendsto (fun η => SymmetricProductSpace.mk fun i => u (sheet n Φ (e i) η)) (𝓝[≠] 0)
        (𝓝 (SymmetricProductSpace.mk fun i => u (sheet n Φ (e i) 0))) :=
      ((SymmetricProductSpace.mk.continuous.continuousAt.comp
        (continuousAt_pi.2 hcur)).tendsto).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h1 (h2.congr' (hgood.mono fun η hη => hη.symm))
  · exact hη hη0

end Adjunction

end BorderedFloer.Isotopy
