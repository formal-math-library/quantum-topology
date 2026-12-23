/-
Cylinders over the output link of a straight diagram fix its values, whatever their framing.
-/
import Canon.Lemmas.Lasagna.Twist.Collar
import Canon.Lemmas.Lasagna.Twist.Multiples
import Canon.Lemmas.Lasagna.Twist.Outer
import Canon.Lemmas.Lasagna.UnitBall.StraightenLocal

/-!
# Twists pushed along a diagram

A diagram is a product near the unit sphere and has collars about its balls.  If no component of
its surface meets two components of the output link, a twist of the framing in the product can be
pushed along the surface into the collars, where an algebra which ignores the framings of the
input links does not see it.  So cylinders over the output link fix the values of the diagram.

## Main results

* `Lasagna.Theory.of_evaluate_congr`: equal labels have equal values.
* `Lasagna.Theory.IgnoresFraming.evaluate_cylinder_of_straight`: the cylinders of one radius.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The boundary of a surface lies in it. -/
private theorem Surface.boundary_subset (S : Surface (𝓡 4) E4) : S.boundary ⊆ S.carrier := by
  obtain ⟨P, _, _, _, _, _, oP, e, ν, -, -, -, -, -, -, hPc, hPb, -⟩ := S.exists_parametrization'
  exact hPb.trans_subset ((image_subset_range _ _).trans hPc.symm.subset)

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N} {ι : Type} [Fintype ι]
  [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}

/-- A diagram with one ball gives equal values to equal labels. -/
theorem of_evaluate_congr {K : SphereLink} (C : Diagram (fun _ : Unit => K) T)
    {p q : ℤ × ℤ} {x : A.space K p} {y : A.space K q}
    (h : DirectSum.of (fun q => A.space K q) p x = DirectSum.of (fun q => A.space K q) q y) :
    DirectSum.of (fun q => A.space T q) (C.surface.degree N fun _ => p)
        (A.evaluate C (fun _ => p) fun _ => x) =
      DirectSum.of (fun q => A.space T q) (C.surface.degree N fun _ => q)
        (A.evaluate C (fun _ => q) fun _ => y) := by
  rcases (DFinsupp.single_eq_single_iff (β := fun q => A.space K q) p q x y).1 h with
    ⟨rfl, h⟩ | ⟨rfl, rfl⟩
  · rw [eq_of_heq h]
  · rw [(A.evaluate C fun _ => p).map_coord_zero () rfl,
      (A.evaluate C fun _ => q).map_coord_zero () rfl, map_zero, map_zero]

/-- **A twist pushed along a straight diagram.**  If the algebra ignores the framings of the input
links of a straight diagram with collars of its balls, then the cylinders over the output link of
the radius at which it is straight fix its values, provided that no component of the surface meets
two components of the output link. -/
theorem IgnoresFraming.evaluate_cylinder_of_straight (E : Diagram L T) {r : ℝ}
    (hE : E.IsStraight r) (hball : ∀ i, (E.ball i).image ⊆ Metric.ball 0 r)
    {B : ι → Ball (Manifold.Orientation.euclidean 4)} {ρ : ι → ℝ}
    (hB : ∀ i, E.IsCollar i (B i) (ρ i))
    (hdisj : Pairwise fun i j => Disjoint (B i).image (B j).image)
    (hin : ∀ i, A.IgnoresFraming (L i))
    (hcomp : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier,
      (q : E4) ∈ connectedComponentIn E.surface.carrier (p : E4) →
        q ∈ connectedComponentIn T.carrier p)
    (C : Diagram (fun _ : Unit => T) T)
    (hCball : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = r • p)
    (hCcar : C.surface.carrier = T.cone r) (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) :
    DirectSum.of (fun q => A.space T q) (C.surface.degree N fun _ => E.surface.degree N d)
        (A.evaluate C (fun _ => E.surface.degree N d) fun _ => A.evaluate E d v) =
      DirectSum.of (fun q => A.space T q) (E.surface.degree N d) (A.evaluate E d v) := by
  classical
  have hr0 := hE.pos
  have hr1 := hE.lt_one
  -- the fields
  obtain ⟨n, hn, hnn, hnt⟩ := E.surface.exists_framingField
  obtain ⟨m, hms, hm⟩ := E.surface.exists_partner hn hnt
  obtain ⟨nC, hnC, hnnC, hntC⟩ := C.surface.exists_framingField
  have hconeE : T.cone r ⊆ E.surface.carrier := fun x hx => (hE.carrier_inter.symm.subset hx).1
  have hcone_norm : ∀ {x}, x ∈ T.cone r → r ≤ ‖x‖ := fun hx =>
    (hE.carrier_inter.symm.subset hx).2
  have hnormE : ∀ w ∈ T.framing,
      (⟨r • (w.proj : E4), r • sphereVec w⟩ : TangentBundle (𝓡 4) E4) ∈ E.surface.normal :=
    fun w hw => (hE.normal_inter.symm.subset ⟨w, hw, r, ⟨le_rfl, hr1.le⟩, rfl⟩).1
  have hCcone : C.surface.carrier ∩ {x | r ≤ ‖x‖} = T.cone r := by
    rw [hCcar]
    exact inter_eq_left.2 fun x hx => hcone_norm hx
  have hCf : C.surface.frames = T.coneFrames r := by
    rw [← C.frames_inter_of_carrier_inter hr0 hr1 hCcone]
    exact (inter_eq_left.2 fun q hq => hcone_norm
      (hCcar ▸ (C.surface.proj_mem_carrier_of_mem_frames hq).1)).symm
  have hEfr := hE.frames_inter
  have hCsub : C.surface.frames ⊆ E.surface.frames := fun q hq =>
    (hEfr.symm.subset (hCf ▸ hq)).1
  have hCmem : C.surface.carrier ⊆ E.surface.carrier := hCcar ▸ hconeE
  -- the two framings agree at both ends of the cone
  have hends : ∀ q ∈ T.carrier, n q = nC q ∧ n (r • (q : E4)) = nC (r • (q : E4)) := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := T.exists_mem_framing hq
    have get : ∀ (S : Surface (𝓡 4) E4) (u : E4 → E4),
        S.normal = (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 4) E4)) '' S.carrier →
        ∀ (y z : E4), (⟨y, z⟩ : TangentBundle (𝓡 4) E4) ∈ S.normal → u y = z := by
      intro S u hu y z hyz
      rw [hu] at hyz
      obtain ⟨x', -, e⟩ := hyz
      obtain ⟨rfl, h⟩ := Bundle.TotalSpace.ext_iff.1 e
      exact eq_of_heq h
    have h1 : ∀ {ι' : Type} [Finite ι'] {L' : ι' → SphereLink} (D : Diagram L' T),
        (⟨(w.proj : E4), sphereVec w⟩ : TangentBundle (𝓡 4) E4) ∈ D.surface.normal :=
      fun D => D.crosses_standard'.2.2 ⟨w, hw, rfl⟩
    refine ⟨(get _ _ hnn _ _ (h1 E)).trans (get _ _ hnnC _ _ (h1 C)).symm,
      (get _ _ hnn _ _ (hnormE w hw)).trans (get _ _ hnnC _ _ ?_).symm⟩
    have hs : (C.ball ()).sphereMap = (fun x : E4 => r • x) ∘
        fun q : sphere (0 : E4) 1 => (q : E4) :=
      funext fun q => hCball q (sphere_subset_closedBall q.2)
    have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have ht : tangentMap (𝓡 3) (𝓡 4) (C.ball ()).sphereMap w =
        ⟨r • (w.proj : E4), r • sphereVec w⟩ := by
      rw [hs, tangentMap_comp_at (g := fun x : E4 => r • x) w
        ((contDiff_const_smul r).contMDiff.mdifferentiableAt (n := ∞) (by simp))
        ((contMDiff_coe_sphere (m := ∞) w.proj).mdifferentiableAt (by simp)),
        tangentMap_smul_apply]
      rfl
    exact ht ▸ (C.crosses' ()).2.2 ⟨w, hw, rfl⟩
  -- the code of the framing of `C` and its angle
  have hmC : C.surface.IsPartner n m := hm.mono hCsub
  have hnC' : ContinuousOn n C.surface.carrier := hn.mono hCmem
  obtain ⟨g, hgc, hg⟩ := C.surface.exists_code hmC hnC' hms.continuous.continuousOn hnC
  have hframe : ∀ x ∈ C.surface.carrier, ∃ q ∈ C.surface.frames, q.1.proj = x := fun x hx => by
    obtain ⟨O, T₁, T₂, hO, -, -, hT⟩ := C.surface.exists_local_frames hx
    exact ⟨_, hT x ⟨hx, mem_of_mem_nhds hO⟩, rfl⟩
  have hg1 : ∀ x ∈ C.surface.carrier, nC x = n x → g x = 1 := fun x hx e => by
    obtain ⟨q, hq, rfl⟩ := hframe x hx
    exact hg.eq_one hmC hq e
  have hg0 : ∀ x ∈ T.cone r, g x ≠ 0 := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := hframe x (hCcar.symm ▸ hx)
    exact hg.ne_zero hq (hntC q hq)
  have htop : ∀ q ∈ T.carrier, (q : E4) ∈ T.cone r := fun q hq =>
    ⟨q, hq, 1, ⟨hr1.le, le_rfl⟩, (one_smul ℝ _).symm⟩
  have hbot : ∀ q ∈ T.carrier, r • (q : E4) ∈ T.cone r := fun q hq =>
    ⟨q, hq, r, ⟨le_rfl, hr1.le⟩, rfl⟩
  obtain ⟨θ, hθc, hθ0, hθ⟩ := T.exists_angle_cone hr0 hr1 (hCcar ▸ hgc) hg0 fun q hq =>
    hg1 _ (hCcar.symm ▸ htop q hq) (hends q hq).1.symm
  have hθr : ∀ q ∈ T.carrier, ∃ j : ℤ, (j : ℝ) * (2 * Real.pi) = θ (r • (q : E4)) :=
    fun q hq => by
    refine (Real.cos_eq_one_iff _).1 ?_
    have h := (hθ _ (hbot q hq)).1
    rw [hg1 _ (hCcar.symm ▸ hbot q hq) (hends q hq).2.symm] at h
    simpa using h.symm
  have hθrc : ContinuousOn (fun q : sphere (0 : E4) 1 => θ (r • (q : E4))) T.carrier :=
    hθc.comp (continuous_subtype_val.const_smul r).continuousOn fun q hq => hbot q hq
  obtain ⟨k, hk, hkc⟩ := exists_int_of_continuousOn hθrc hθr
  obtain ⟨f, hf, hfS, hfk⟩ := E.surface.exists_turns T hconeE hcomp k fun q hq q' hq' =>
    hkc _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn q' hq' q
      (mem_connectedComponentIn hq)
  have hfcos : ∀ x ∈ E.surface.carrier, Real.cos (f x) = 1 := fun x hx => by
    obtain ⟨j, e⟩ := hfS x hx
    exact (Real.cos_eq_one_iff _).2 ⟨j, e.symm⟩
  -- the step in the product
  let φ : E4 → ℝ := fun x => Real.smoothTransition ((1 - ‖x‖ ^ 2) / (1 - r ^ 2))
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hφ : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have hφ1 : ∀ x : E4, ‖x‖ ≤ r → φ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((one_le_div hr2).2 (by nlinarith [norm_nonneg x]))
  have hφ0 : ∀ q : sphere (0 : E4) 1, φ q = 0 := fun q =>
    Real.smoothTransition.zero_of_nonpos (by simp [norm_eq_of_mem_sphere q])
  -- the steps in the collars
  have hχ : ∀ i, ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x ∉ (B i).toFun '' Metric.ball 0 1, χ x = 0) ∧ ∀ x ∈ (E.ball i).image, χ x = 1 := by
    intro i
    obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, E4)
      (B i).isOpen_image_ball.isClosed_compl (Ball.isCompact_image _).isClosed
      (disjoint_compl_left.mono_right (hB i).image_ball_subset)
    exact ⟨χ, χ.contMDiff.contDiff, fun x hx => h0 hx, fun x hx => h1 hx⟩
  choose χ hχs hχ0 hχ1 using hχ
  have hbd : ∀ x ∈ E.surface.boundary,
      (∃ q ∈ T.carrier, x = (q : E4)) ∨ ∃ i, x ∈ (E.ball i).image := fun x hx => by
    rw [E.boundary_eq'] at hx
    rcases hx with ⟨q, hq, rfl⟩ | hx
    · exact Or.inl ⟨q, hq, rfl⟩
    · obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr ⟨i, mem_image_of_mem _ (sphere_subset_closedBall q.2)⟩
  have hout : ∀ (q : sphere (0 : E4) 1) i, (q : E4) ∉ (B i).toFun '' Metric.ball 0 1 :=
    fun q i h => by
      have := mem_ball_zero_iff.1
        ((hB i).image_subset (image_mono ball_subset_closedBall h))
      rw [norm_eq_of_mem_sphere] at this
      exact lt_irrefl _ this
  have hturn : ∀ (α : E4 → ℝ) x, Real.cos (α x) = 1 → Surface.turnField n m α x = n x :=
    fun α x h => by simp [Surface.turnField, h, Real.sin_eq_zero_iff_cos_eq.2 (Or.inl h)]
  obtain ⟨D₂, hD₂b, hD₂c, hD₂f, hD₂n, hD₂v⟩ := A.exists_turned_of_collars E hm hms hnn hB hdisj
    hin (θ := fun i x => f x * χ i x) (fun i => hf.mul (hχs i)) fun i x hx h => by
    rcases h with h | h
    · rcases hbd x h with ⟨q, -, rfl⟩ | ⟨j, hj⟩
      · simp [hχ0 i _ (hout q i)]
      · rcases eq_or_ne j i with rfl | hji
        · simp [hχ1 j x hj, hfcos x hx]
        · simp [hχ0 i x fun h' => disjoint_left.1 (hdisj hji)
            (image_mono ball_subset_closedBall ((hB j).image_ball_subset hj))
            (image_mono ball_subset_closedBall h')]
    · simp [hχ0 i x h]
  -- the diagram twisted in the product
  obtain ⟨D₁, hD₁b, hD₁c, -, hD₁f, hD₁n⟩ := E.exists_turned (θ := fun x => f x * φ x) hm hms hnn
    (hf.mul hφ) fun x hx => hturn _ x <| by
    rcases hbd x hx with ⟨q, -, rfl⟩ | ⟨i, hi⟩
    · simp [hφ0]
    · simp [hφ1 x (mem_ball_zero_iff.1 (hball i hi)).le, hfcos x (E.surface.boundary_subset hx)]
  have heq : ∀ x ∈ E.surface.boundary, f x * φ x = ∑ i, f x * χ i x := fun x hx => by
    rcases hbd x hx with ⟨q, -, rfl⟩ | ⟨i, hi⟩
    · simp [hφ0, fun i => hχ0 i _ (hout q i)]
    · rw [hφ1 x (mem_ball_zero_iff.1 (hball i hi)).le,
        Finset.sum_eq_single i (fun j _ hji => by
          simp [hχ0 j x fun h' => disjoint_left.1 (hdisj hji)
            (image_mono ball_subset_closedBall h')
            (image_mono ball_subset_closedBall ((hB i).image_ball_subset hi))])
          (fun h => absurd (Finset.mem_univ i) h), hχ1 i x hi]
  have hbD : D₁.surface.boundary = E.surface.boundary := by
    rw [D₁.boundary_eq', E.boundary_eq', hD₁b]
  have hsum : ContinuousOn (fun x => ∑ i, f x * χ i x) E.surface.carrier :=
    (continuous_finsetSum _ fun i _ =>
      hf.continuous.mul (hχs i).continuous).continuousOn
  have hval : ∀ d v,
      DirectSum.of (fun q => A.space T q) (D₁.surface.degree N d) (A.evaluate D₁ d v) =
        DirectSum.of (fun q => A.space T q) (E.surface.degree N d) (A.evaluate E d v) :=
    fun d v => (A.evaluate_isotopic' D₁ D₂ (D₁.isIsotopicRel_of_turned D₂
      (fun i q _ => by rw [hD₁b, hD₂b]) (hD₁c.trans hD₂c.symm) (hD₁f.trans hD₂f.symm)
      (θ := fun x => f x * φ x) (θ' := fun x => ∑ i, f x * χ i x)
      (hD₁c.symm ▸ hD₁n) (hD₁c.symm ▸ hD₂n) (hm.mono hD₁f.subset) (hD₁c.symm ▸ hn)
      hms.continuous.continuousOn (hf.continuous.mul hφ.continuous).continuousOn
      (hD₁c.symm ▸ hsum) (fun x hx => heq x (hbD ▸ hx))) d v).symm.trans (hD₂v d v)
  -- both diagrams are cut at the inner end of the product
  obtain ⟨E₁, F, hFb, hFc, hFf, hFn, hEb, hEc, hEf, hEn, hEv⟩ :=
    E.exists_cut_outer A hr0 hr1 hball hE.carrier_inter hnormE
  have hlow : ∀ x ∈ E.surface.carrier, ‖x‖ ≤ r →
      Surface.turnField n m (fun x => f x * φ x) x = n x := fun x hx h =>
    hturn _ x (by simp [hφ1 x h, hfcos x hx])
  have hkeep : ∀ v, ‖v.proj‖ ≤ r → (v ∈ D₁.surface.normal ↔ v ∈ E.surface.normal) :=
    fun v hv => by
    rw [hD₁n, hnn]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;>
      exact ⟨x, hx, congrArg (fun w : E4 => (⟨x, w⟩ : TangentBundle (𝓡 4) E4))
        (by first | exact (hlow x hx hv).symm | exact hlow x hx hv)⟩
  obtain ⟨E₁', F', hFb', hFc', hFf', hFn', hEb', hEc', hEf', hEn', hEv'⟩ :=
    D₁.exists_cut_outer A hr0 hr1 (fun i => hD₁b ▸ hball i) (hD₁c.symm ▸ hE.carrier_inter)
      fun w hw => (hkeep _ (le_of_eq (by
        simp [norm_smul, abs_of_pos hr0]))).2 (hnormE w hw)
  -- the part inside is the same
  have hinjT : Injective (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => r • x) := fun u u' e => by
    rw [tangentMap_smul_apply, tangentMap_smul_apply] at e
    obtain ⟨e1, e2⟩ := Bundle.TotalSpace.ext_iff.1 e
    exact Bundle.TotalSpace.ext (smul_right_injective E4 hr0.ne' e1)
      (heq_of_eq (smul_right_injective E4 hr0.ne' (eq_of_heq e2)))
  have hinner : ∀ d v,
      DirectSum.of (fun q => A.space T q) (E₁'.surface.degree N d) (A.evaluate E₁' d v) =
        DirectSum.of (fun q => A.space T q) (E₁.surface.degree N d) (A.evaluate E₁ d v) :=
    A.of_evaluate_eq_of_eqOn E₁ E₁'
      (fun i q hq => smul_right_injective E4 hr0.ne' (by
        show r • (E₁'.ball i).toFun q = r • (E₁.ball i).toFun q
        rw [← hEb i q hq, ← hEb' i q hq, hD₁b]))
      ((smul_right_injective E4 hr0.ne').image_injective (hEc.trans (by rw [hEc', hD₁c])))
      ((hinjT.prodMap hinjT).image_injective (hEf.trans (by rw [hEf', hD₁f])))
      (hinjT.image_injective (hEn.trans (by
        rw [hEn']
        exact Set.ext fun u => and_congr_left fun hu => (hkeep u hu).symm)))
  -- the outer part of the straight diagram is radial
  have hrad : F.IsRadial := by
    refine ⟨r, hr0, hr1, fun q _ => hFb q, hFc, hFn.trans ?_⟩
    refine hE.normal_inter.trans (Set.ext fun u => ?_)
    constructor <;> rintro ⟨w, hw, t, ht, rfl⟩ <;>
      refine ⟨w, hw, t, ht, ?_⟩
    · rw [tangentMap_smul_apply]
      rfl
    · rw [tangentMap_smul_apply]
      rfl
  -- the outer part of the twisted diagram is the cylinder
  have hFn'' : F'.surface.normal =
      (fun x => (⟨x, Surface.turnField n m (fun x => f x * φ x) x⟩ : TangentBundle (𝓡 4) E4)) ''
        C.surface.carrier := by
    rw [hFn', hD₁n, hCcar]
    ext u
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hu⟩
      exact ⟨x, hE.carrier_inter.subset ⟨hx, hu⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hconeE hx, rfl⟩, hcone_norm hx⟩
  have hCbd : ∀ x ∈ C.surface.boundary,
      ∃ q ∈ T.carrier, x = (q : E4) ∨ x = r • (q : E4) := fun x hx => by
    rw [C.boundary_eq'] at hx
    rcases hx with ⟨q, hq, rfl⟩ | hx
    · exact ⟨q, hq, Or.inl rfl⟩
    · obtain ⟨⟨⟩, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact ⟨q, hq, Or.inr (hCball q (sphere_subset_closedBall q.2))⟩
  have hiso : C.IsIsotopicRel F' := C.isIsotopicRel_of_angle F'
    (fun _ q hq => (hCball q hq).trans (hFb' q).symm) (hCcar.trans hFc'.symm)
    (hCf.trans hFf'.symm) hnnC hnC hntC hFn'' hmC hnC' hms.continuous.continuousOn hgc hg
    (hCcar.symm ▸ hθc) (hf.continuous.mul hφ.continuous).continuousOn
    (fun x hx => hθ x (hCcar ▸ hx)) fun x hx => by
    have hxC := C.surface.boundary_subset hx
    obtain ⟨q, hq, rfl | rfl⟩ := hCbd x hx
    · refine ⟨?_, ?_, ?_⟩
      · show θ (q : E4) = f (q : E4) * φ (q : E4)
        rw [hθ0 q hq, hφ0, mul_zero]
      · rw [hg1 _ hxC (hends q hq).1.symm, norm_one]
      · rw [hturn θ _ (by rw [hθ0 q hq, Real.cos_zero])]
        exact (hends q hq).1.symm
    · refine ⟨?_, ?_, ?_⟩
      · show θ (r • (q : E4)) = f (r • (q : E4)) * φ (r • (q : E4))
        rw [hφ1 _ (le_of_eq (by simp [norm_smul, abs_of_pos hr0])), mul_one,
          hfk q hq r ⟨le_rfl, hr1.le⟩]
        exact hk q hq
      · rw [hg1 _ hxC (hends q hq).2.symm, norm_one]
      · rw [hturn θ _ ((Real.cos_eq_one_iff _).2 (hθr q hq))]
        exact (hends q hq).2.symm
  -- the value is unchanged
  have h1 := (hEv d v).trans (A.evaluate_radial' F hrad _ _)
  have h2 := (hEv' d v).trans (A.evaluate_isotopic' C F' hiso _ _)
  rw [hval] at h2
  exact (of_evaluate_congr C (h1.trans (hinner d v).symm)).trans h2.symm

end Theory

end Lasagna

end
