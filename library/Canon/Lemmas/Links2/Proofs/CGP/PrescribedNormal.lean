/-
Pictures of a graph whose ribbons have a given normal in a closed set.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.ChartChange
import Canon.Bridge.Proofs.Skein.Ribbon.PictureNormals
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pictures with a given normal in a closed set

An official ribbon graph pictures a closed graph of the proofs when it has the same strands, with
normals that complete the velocity and the band vector to a positive frame. Here the normals are
prescribed over a closed set inside a chart of space: there they are the first vector of the chart.

## Main results

* `Published2.Links.ColouredTriple.exists_isPictureOf_of_chart`
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology
open RibbonSkein.OtherBridge
open RibbonGraphB (det3)
open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)

noncomputable section

namespace Published2.Links.ColouredTriple

variable {V : Type*} [Category V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {χ : SpaceChart o}
  {S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} (ψ : SpaceChart o)

/-- The determinant of the velocity, the band vector and the first vector of a chart, at a point of
a strand. -/
def frameDet (S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) (e : S.1.Strand) (t : ℝ) :
    ℝ :=
  det3 (ψ.pull (S.1.curve e t) (S.1.velocity e t)) (ψ.pull (S.1.curve e t) (S.1.band e t).2)
    (1, 0, 0)

/-- The determinant is continuous along a strand in the chart. -/
theorem continuousWithinAt_frameDet (hχ : S.1.image ⊆ χ.image) (e : S.1.Strand) {t : ℝ}
    (ht : t ∈ S.1.domain e) (hx : S.1.curve e t ∈ ψ.image) :
    ContinuousWithinAt (frameDet ψ S e) (S.1.domain e) t := by
  have hc : Continuous fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => det3 p.1 p.2 (1, 0, 0) := by
    unfold det3
    fun_prop
  exact hc.continuousAt.comp_continuousWithinAt
    ((contDiffWithinAt_pull_velocity hχ e ht hx).continuousWithinAt.prodMk
      (contDiffWithinAt_pull_band ψ e ht hx).continuousWithinAt)

/-- Every point of a strand is one with a parameter between `0` and `1`. -/
theorem exists_mem_Icc_frameDet_eq (hχ : S.1.image ⊆ χ.image) (e : S.1.Strand) {t : ℝ}
    (ht : t ∈ S.1.domain e) :
    ∃ s ∈ Icc (0 : ℝ) 1, S.1.curve e s = S.1.curve e t ∧ frameDet ψ S e s = frameDet ψ S e t := by
  rcases e with i | i
  swap
  · exact ⟨t, ht, rfl, rfl⟩
  have hper : Function.Periodic
      (fun t => (S.1.curve (Sum.inl i) t, frameDet ψ S (Sum.inl i) t)) 1 := fun t => by
    have hb : S.1.band (Sum.inl i) (t + 1) = S.1.band (Sum.inl i) t :=
      S.1.isFramedLinkBand.periodic i t
    have hc : S.1.curve (Sum.inl i) (t + 1) = S.1.curve (Sum.inl i) t :=
      congrArg Bundle.TotalSpace.proj hb
    have hv := velocity_periodic hχ i t
    have hb' : ((S.1.band (Sum.inl i) (t + 1)).2 : EuclideanSpace ℝ (Fin 3)) =
        (S.1.band (Sum.inl i) t).2 := congrArg (fun b : TangentBundle (𝓡 3) M =>
      (b.2 : EuclideanSpace ℝ (Fin 3))) hb
    refine Prod.ext hc ?_
    exact congrArg₂ (fun u v => det3 u v (1, 0, 0))
      (congrArg₂ (fun x (v : EuclideanSpace ℝ (Fin 3)) => ψ.pull x v) hc hv)
      (congrArg₂ (fun x (v : EuclideanSpace ℝ (Fin 3)) => ψ.pull x v) hc hb')
  obtain ⟨s, hs, h⟩ := hper.exists_mem_Ico₀ one_pos t
  exact ⟨s, Ico_subset_Icc_self hs, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩

/-- Where the first vector of a chart makes positive frames over a set inside the chart, it does so
near this set. -/
theorem exists_isOpen_frameDet_pos [T2Space M] (hχ : S.1.image ⊆ χ.image) {B : Set M}
    (hB : B ⊆ ψ.image)
    (hpos : ∀ e, ∀ t ∈ S.1.domain e, S.1.curve e t ∈ B → 0 < frameDet ψ S e t) :
    ∃ O : Set M, IsOpen O ∧ B ⊆ O ∧ O ⊆ ψ.image ∧
      ∀ e, ∀ t ∈ S.1.domain e, S.1.curve e t ∈ O → 0 < frameDet ψ S e t := by
  let K : S.1.Strand → Set ℝ := fun e =>
    {t | t ∈ Icc (0 : ℝ) 1 ∧ ¬ (S.1.curve e t ∈ ψ.image ∧ 0 < frameDet ψ S e t)}
  have hK (e) : IsCompact (K e) := by
    refine isCompact_Icc.of_isClosed_subset ?_ fun t ht => ht.1
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t ht
    by_cases h : t ∈ Icc (0 : ℝ) 1
    swap
    · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with s hs hs' using hs hs'.1
    obtain ⟨hx, hd⟩ : S.1.curve e t ∈ ψ.image ∧ 0 < frameDet ψ S e t := by
      by_contra h'
      exact ht ⟨h, h'⟩
    have ht' := Icc_subset_domain e h
    filter_upwards [eventually_nhdsWithin_iff.1 (eventually_curve_mem_image ψ e ht' hx),
      eventually_nhdsWithin_iff.1 ((continuousWithinAt_frameDet ψ hχ e ht' hx).eventually
        (lt_mem_nhds hd))] with s h1 h2 hs
    exact hs.2 ⟨h1 (Icc_subset_domain e hs.1), h2 (Icc_subset_domain e hs.1)⟩
  have hC (e) : IsClosed (S.1.curve e '' K e) :=
    ((hK e).image_of_continuousOn ((contMDiffOn_curve e).continuousOn.mono
      fun t ht => Icc_subset_domain e ht.1)).isClosed
  have : Finite S.1.Strand := inferInstanceAs (Finite (_ ⊕ _))
  refine ⟨ψ.image ∩ ⋂ e, (S.1.curve e '' K e)ᶜ,
    ψ.isOpen_image.inter (isOpen_iInter_of_finite fun e => (hC e).isOpen_compl),
    fun x hx => ⟨hB hx, mem_iInter.2 fun e => ?_⟩, inter_subset_left, fun e t ht hx => ?_⟩
  · rintro ⟨t, ht, rfl⟩
    exact ht.2 ⟨hB hx, hpos e t (Icc_subset_domain e ht.1) hx⟩
  · obtain ⟨s, hs, hc, hd⟩ := exists_mem_Icc_frameDet_eq ψ hχ e ht
    by_contra h
    exact mem_iInter.1 hx.2 e ⟨s, ⟨hs, fun h' => h (hd ▸ h'.2)⟩, hc⟩

/-- The determinant is linear in the last vector. -/
theorem det3_add_smul (u v a b : ℝ × ℝ × ℝ) (x y : ℝ) :
    det3 u v (x • a + y • b) = x * det3 u v a + y * det3 u v b := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- **A picture with a given normal in a closed set.** Let `B` be a closed set inside a chart `ψ` of
space. If the first vector of the chart completes the velocity and the band vector of the graph to
positive frames over `B`, then the graph has a picture whose ribbons have this normal over `B`. -/
theorem exists_isPictureOf_of_chart [T2Space M] [CompactSpace M] (hχ : IsUprightIn χ S) {B : Set M}
    (hBc : IsClosed B) (hB : B ⊆ ψ.image)
    (hpos : ∀ e, ∀ t ∈ S.1.domain e, S.1.curve e t ∈ B → 0 < frameDet ψ S e t) :
    ∃ T : RibbonGraphB.InManifold V o, IsPictureOf S T ∧ ∀ z, z.1 ∈ B →
      (z ∈ T.strands ↔ ∃ e, ∃ t ∈ S.1.domain e, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = ⟨S.1.curve e t, a • S.1.velocity e t,
          b • ψ.push (ψ.inv (S.1.curve e t)) (1, 0, 0) + c • S.1.velocity e t,
          S.1.strandColour e⟩) := by
  have hi := hχ.subset_image
  obtain ⟨O, hO, hBO, hOψ, hOpos⟩ := exists_isOpen_frameDet_pos ψ hi hB hpos
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    hO.isClosed_compl hBc (disjoint_left.2 fun x hx hx' => hx (hBO hx'))
  obtain ⟨L⟩ := exists_lift (φ := χ) hi
  let N : S.1.Strand → ℝ → EuclideanSpace ℝ (Fin 3) := fun e t =>
    f (S.1.curve e t) • ψ.push (ψ.inv (S.1.curve e t)) (1, 0, 0) +
      (1 - f (S.1.curve e t)) • χ.push (χ.inv (S.1.curve e t)) (L.framing e t)
  have hpull : ∀ e, ∀ t ∈ S.1.domain e, χ.pull (S.1.curve e t) (N e t) =
      f (S.1.curve e t) • χ.pull (S.1.curve e t) (ψ.push (ψ.inv (S.1.curve e t)) (1, 0, 0)) +
        (1 - f (S.1.curve e t)) • L.framing e t := fun e t ht => by
    have hx := hi (curve_mem_image e ht)
    have h := χ.pull_push (χ.inv_mem hx) (L.framing e t)
    rw [χ.chart_inv hx] at h
    rw [map_add, map_smul, map_smul, h]
  have hzero : ∀ x, x ∉ O → ∀ᶠ y in 𝓝 x, f y = 0 := fun x hx =>
    hf0.filter_mono (nhds_le_nhdsSet hx)
  have hNpos : ∀ e, ∀ t ∈ S.1.domain e, IsPositiveFrame (o.toFun (S.1.curve e t))
      (frame3 (x := S.1.curve e t) (S.1.velocity e t) (S.1.band e t).2 (N e t)) := by
    intro e t ht
    have hx := hi (curve_mem_image e ht)
    refine (χ.isPositiveFrame_iff hx _ _ _).2 ?_
    rw [hpull e t ht, det3_add_smul]
    have h1 := L.positive e t ht
    rw [L.deriv_strand hi e ht] at h1
    obtain ⟨hf₀, hf₁⟩ := hf (S.1.curve e t)
    by_cases hxO : S.1.curve e t ∈ O
    · have h2 : 0 < det3 (χ.pull (S.1.curve e t) (S.1.velocity e t))
          (χ.pull (S.1.curve e t) (S.1.band e t).2)
          (χ.pull (S.1.curve e t) (ψ.push (ψ.inv (S.1.curve e t)) (1, 0, 0))) := by
        refine (χ.isPositiveFrame_iff hx _ _ _).1 ((ψ.isPositiveFrame_iff (hOψ hxO) _ _ _).2 ?_)
        have h := ψ.pull_push (ψ.inv_mem (hOψ hxO)) (1, 0, 0)
        rw [ψ.chart_inv (hOψ hxO)] at h
        rw [h]
        exact hOpos e t ht hxO
      rcases hf₀.eq_or_lt with h | h
      · rw [← h]
        simpa using h1
      · exact add_pos_of_pos_of_nonneg (mul_pos h h2) (mul_nonneg (by linarith) h1.le)
    · rw [(hzero _ hxO).self_of_nhds]
      simpa using h1
  have hper : ∀ i, Function.Periodic (N (Sum.inl i)) 1 := fun i t => by
    have hc : S.1.curve (Sum.inl i) (t + 1) = S.1.curve (Sum.inl i) t :=
      congrArg Bundle.TotalSpace.proj (S.1.isFramedLinkBand.periodic i t)
    simp only [N, hc, (L.periodic i).2 t]
  have hsm : ∀ e, ContDiffOn ℝ ∞ (readNormal χ S N e) (S.1.domain e) := by
    intro e t ht
    refine contDiffWithinAt_readNormal_of_combination hi N hNpos e ht
      (fun s => f (S.1.curve e s) •
          χ.pull (S.1.curve e s) (ψ.push (ψ.inv (S.1.curve e s)) (1, 0, 0)) +
        (1 - f (S.1.curve e s)) • L.framing e s) ?_ ?_
    · have hcurve := contMDiffOn_curve e t ht
      have hfc : ContDiffWithinAt ℝ ∞ (fun s => f (S.1.curve e s)) (S.1.domain e) t :=
        contMDiffWithinAt_iff_contDiffWithinAt.1
          (f.contMDiff.contMDiffAt.comp_contMDiffWithinAt t hcurve)
      have hL : ContDiffWithinAt ℝ ∞ (L.framing e) (S.1.domain e) t :=
        (L.framing_contDiff e).contDiffWithinAt
      refine ContDiffWithinAt.add ?_ ((contDiffWithinAt_const.sub hfc).smul hL)
      by_cases hxO : S.1.curve e t ∈ O
      · exact hfc.smul (contDiffWithinAt_push hi e ht (hOψ hxO) contDiffWithinAt_const)
      · refine (contDiffWithinAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hcurve.continuousWithinAt.eventually (hzero _ hxO)] with s hs
          rw [hs, zero_smul]
        · rw [(hzero _ hxO).self_of_nhds, zero_smul]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨1, one_pos, 0, by rw [hpull e s hs, one_smul, zero_smul, add_zero]⟩
  obtain ⟨T, hT, hstr⟩ := exists_isPictureOf_of_normals hχ N hNpos hper hsm
  refine ⟨T, hT, fun z hz => (hstr z).trans ?_⟩
  have hN : ∀ e t, S.1.curve e t ∈ B → N e t = ψ.push (ψ.inv (S.1.curve e t)) (1, 0, 0) :=
    fun e t hx => by
    have h1 : f (S.1.curve e t) = 1 := (hf1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
    simp only [N, h1, one_smul, sub_self, zero_smul, add_zero]
  refine exists_congr fun e => exists_congr fun t => and_congr_right fun ht => ?_
  refine exists_congr fun a => and_congr_right fun _ => exists_congr fun b =>
    and_congr_right fun _ => exists_congr fun c => ?_
  constructor <;> rintro rfl
  · rw [hN e t hz]
  · rw [hN e t hz]

end Published2.Links.ColouredTriple

end
