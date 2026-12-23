/-
The classes that the dots on all components of a link kill.
-/
import Canon.Lemmas.FurtherNotions.Models.Discs.DiscDots
import Canon.Lemmas.FurtherNotions.Models.Discs.HalfTurn
import Canon.Lemmas.FurtherNotions.Models.Discs.SqueezedChart

/-!
# The common kernel of the dots

The neck of the cylinder over a component that bounds a disc is cut: a class is the dot of the
component on the class in which the component dies and is born again, and this class of its dot.
So a class which all dots kill comes, by a birth and a dot, from a class of the other components
which all their dots kill.

## Main definitions and results

* `Lasagna.Theory.dotKernel A x K`: the classes which all dots kill.
* `StatementNotions.exists_neckCut_of_ball`: the neck of a component is cut.
* `StatementNotions.exists_dotKernel_le_span_of_disc`: the kernels with and without the component.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Metric Filter Function
open Lasagna
open Lasagna.LevelSheet (Slice)
open Lasagna.Saddle (coneChart traceCarrier smul_mem_timed)
open Lasagna.SphereLink (IsPlanarLevel IsLevelMove)

noncomputable section

attribute [local instance] optionOrder

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

namespace Lasagna.Theory

variable {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N) {p : ℤ × ℤ}
  (x : A.space roundUnknot p) (K : SphereLink)

/-- **The classes which all dots kill**: the common kernel of the maps of the dotted cylinders over
the link, for the label `x` of the dots. -/
def dotKernel : Submodule R (⨁ d, A.space K d) :=
  ⨅ F : {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K //
    ∃ C : Diagram (fun _ : Unit => K) K, C.IsCylinder ∧ C.IsDottedOn F},
    LinearMap.ker (A.dotMap F.1 x)

variable {A x K}

theorem mem_dotKernel_iff {v : ⨁ d, A.space K d} : v ∈ A.dotKernel x K ↔
    ∀ (C : Diagram (fun _ : Unit => K) K)
      (F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K),
      C.IsCylinder → C.IsDottedOn F → A.dotMap F x v = 0 := by
  simp only [dotKernel, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall, forall_exists_index,
    and_imp]
  exact ⟨fun h C F hC hF => h F C hC hF, fun h F C hC hF => h C F hC hF⟩

end Lasagna.Theory

namespace StatementNotions

variable {q : Slice → S3} {σ : ℝ} {K rest : SphereLink} {k : Type} [Field k]
  {A : Theory.{0} k 2} {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **The neck of a component that bounds a disc is cut**, if the ball of the neck keeps the
orientation: the identity is the dot after and the dot before the maps in which the component dies
and is born again.  The first of these maps carries classes killed by all dots to such classes. -/
theorem exists_neckCut_of_ball (hA : A.HasUnlinkValues) (hx : A.IsDot x) (hI : A.IgnoresFraming K)
    (hI' : A.IgnoresFraming rest)
    (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q) (hinj : Injective q)
    (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) (hσ : σ * σ = 1)
    {b : Ball (Manifold.Orientation.euclidean 4)} (hb : b.toFun = coneChart q ∘ discCoord σ)
    (hK : K.IsPlanarLevel q univ fun w => σ * (w.re ^ 2 + w.im ^ 2 - 9 / 25))
    (hrest : ∀ p ∈ rest.carrier, p ∉ range q)
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ range q →
      (v ∈ K.tangents ↔ v ∈ rest.tangents) ∧ (v ∈ K.framing ↔ v ∈ rest.framing))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {C : Diagram (fun _ : Unit => K) K}
    (hbC : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = s • p)
    (hcC : C.surface.carrier = K.cone s)
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K} (hF : C.IsDottedOn F)
    {w₀ : ℂ} (hw₀ : w₀.re ^ 2 + w₀.im ^ 2 = 9 / 25)
    (h0 : ∃ t : ℝ, 0 < t ∧ (F.ball none).toFun 0 = t • (q (w₀, 0) : E4)) :
    ∃ (f : (⨁ p, A.space rest p) →ₗ[k] ⨁ p, A.space K p)
      (g : (⨁ p, A.space K p) →ₗ[k] ⨁ p, A.space rest p),
      (∀ v, A.dotMap F x (f (g v)) + f (g (A.dotMap F x v)) = v) ∧
      ∀ v ∈ A.dotKernel x K, g v ∈ A.dotKernel x rest := by
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have hmove := isLevelMove_circle hq hinj himm hσ0 hK hrest hoff
  have hid : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ range q →
      (v ∈ K.tangents ↔ v ∈ K.tangents) ∧ (v ∈ K.framing ↔ v ∈ K.framing) :=
    fun _ _ => ⟨Iff.rfl, Iff.rfl⟩
  -- the two traces
  obtain ⟨D, hDb, hDc, hDf, hDn⟩ := Saddle.exists_timedDiagram hmove hr (by norm_num)
    (π := fun _ => 0) (e := 0) ⟨contDiff_const, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => .inl rfl,
      1 / 4, 1 / 2, by norm_num, by norm_num, fun _ _ => rfl, fun _ _ => rfl⟩ hmove.source
      (by simpa only [image_univ] using hid)
  obtain ⟨E, hEb, hEc, hEf, hEn⟩ := Saddle.exists_timedDiagram hmove hr (by norm_num)
    isTimeProfile_pinchTime hmove.source (by simpa only [image_univ] using hid)
  have hD : IsTrace q (stillLevel σ) D := ⟨hDb, hDc, hDf, hDn⟩
  have hE : IsTrace q (pinchLevel σ) E := ⟨hEb, hEc, hEf, hEn⟩
  obtain ⟨W, M, O, hW, hM, hiW, hiM, hO⟩ := exists_discInsertions hq hinj hb hσ hD hE
  have hcyl : A.totalMap D = LinearMap.id := by
    refine hI.totalMap_eq_id ⟨1 / 8, hr, by norm_num, fun p _ => hDb p, ?_⟩
    rw [hDc]
    ext y
    constructor
    · intro hy
      obtain ⟨p, t, ht, rfl⟩ := Saddle.exists_smul_of_mem_traceCarrier hy
      exact ⟨p, (smul_mem_timed (π := fun _ => 0) hr hmove.source
        (by simpa only [image_univ] using hid) ht rfl).1 hy, t, ht, rfl⟩
    · rintro ⟨p, hp, t, ht, rfl⟩
      exact (smul_mem_timed (π := fun _ => 0) hr hmove.source
        (by simpa only [image_univ] using hid) ht rfl).2 hp
  -- the dots on the two discs
  have hq₀ : q (w₀, 0) ∈ K.carrier :=
    (hK.mem_carrier (w₀, 0) (mem_univ _)).2 ⟨rfl, by simp only [hw₀, sub_self, mul_zero]⟩
  obtain ⟨G₂, hG₂, hG₂0, hG₂e⟩ := exists_outerTip (x := x) hI hmove hE hs hbC hcC hF hw₀ hq₀ h0
  obtain ⟨G₃, hG₃, hG₃0, hG₃e⟩ := exists_innerTip (x := x) hI hmove hE hs hbC hcC hF hw₀ hq₀ h0
  have key := TubeNeck.totalMap_eq_add hA hx hW hM hiW hiM (G := fun e => bif e then G₂ else G₃)
    (fun e => by cases e <;> assumption) fun e => by
      rw [hO, discBall_tip hb]
      cases e
      · refine hG₃0.trans ?_
        norm_num [TubeNeck.sideSign]
      · refine hG₂0.trans ?_
        norm_num [TubeNeck.sideSign]
  obtain ⟨D₁, D₂, hmap, hb₁, hc₁⟩ := exists_cut_trace A hmove hE
  refine ⟨A.totalMap D₂, A.totalMap D₁, fun v => ?_, fun v hv => ?_⟩
  · have h := LinearMap.congr_fun (hcyl.symm.trans key) v
    simp only [cond_true, cond_false, LinearMap.add_apply, hG₂e, hG₃e, hmap, LinearMap.comp_apply,
      LinearMap.id_apply] at h
    exact h.symm
  · refine Theory.mem_dotKernel_iff.2 fun C' F' hC' hF' => ?_
    obtain ⟨s', hs0, hs1, hbC', hcC'⟩ := hC'
    obtain ⟨p, hp, t, ht, e⟩ := hcC'.subset (DotSlide.centre_mem hF').1
    -- the other components are those of the link off the chart
    have hpq := hrest p hp
    have hpK : p ∈ K.carrier := by
      obtain ⟨v, hv, rfl⟩ := hp
      exact mem_image_of_mem _ ((hoff v hpq).1.2 hv)
    obtain ⟨C₁, F₁, hb', hc', hF₁, h₁⟩ := exists_dottedCylinder K hpK
    have hoff' : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' univ →
        (v ∈ rest.tangents ↔ v ∈ K.tangents) ∧ (v ∈ rest.framing ↔ v ∈ K.framing) := fun v hv =>
      ⟨(hmove.mem_iff v hv).1.symm, (hmove.mem_iff v hv).2.symm⟩
    have hn : ∀ (p : S3) (t : ℝ), 0 ≤ t → ‖t • (p : E4)‖ = t := fun p t ht => by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht]
    have hmem : ∀ (p : S3) (t : ℝ), 0 ≤ t → t ≤ 1 → (t • (p : E4) ∈ D₁.surface.carrier ↔
        (t / 2) • (p : E4) ∈ traceCarrier K q univ (1 / 8) (pinchLevel σ)) := fun p t h0 h1 => by
      rw [hc₁, hn p t h0, hEc, smul_smul, one_div_mul_eq_div]
      exact and_iff_right h1
    have key' := totalMap_comp_dotMap_of_collars hI hI' (E := D₁) (r := 1 / 4)
      ⟨by norm_num, by norm_num⟩ hb₁ ⟨1 / 4, by norm_num, fun p t ht => ?_⟩
      ⟨1 / 20, by norm_num, fun p t ht => ?_⟩ (Z := (fun t : ℝ => t • (p : E4)) '' Ioo (1 / 4) 1)
      (isPreconnected_Ioo.image _ (by fun_prop)) ?_ hpK hp ?_ ?_ (s := 1 / 2)
      ⟨by norm_num, by norm_num⟩ ⟨hs0, hs1⟩ hb' hbC' hc' hcC' hF₁ hF' ⟨3 / 4, by norm_num, h₁⟩
      ⟨t, hs0.trans_le ht.1, e⟩ Even.zero x
    · have h := LinearMap.congr_fun key' v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Theory.mem_dotKernel_iff.1 hv C₁ F₁
        ⟨1 / 2, by norm_num, by norm_num, hb', hc'⟩ hF₁, map_zero] at h
      exact h.symm
    · rw [hmem p t (by linarith [ht.1]) (by linarith [ht.2])]
      exact smul_mem_timed (π := fun t => pinchTime (4 * t - 2)) hr hmove.source
        (by simpa only [image_univ] using hid) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        (pinchTime_eq_zero (le_abs.2 (.inr (by linarith [ht.2]))))
    · rw [hmem p t (by linarith [ht.1]) ht.2]
      exact smul_mem_timed (π := fun t => pinchTime (4 * t - 2)) hr hmove.target hoff'
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
        (pinchTime_eq_one (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨(hmem p t (by linarith [ht.1]) ht.2.le).2 (.inl ⟨p, hpK, by rwa [image_univ], t / 2,
        ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩), notMem_boundary_of_norm
        (by norm_num) hb₁ ?_⟩
      rwa [hn p t (by linarith [ht.1])]
    · filter_upwards [Ioo_mem_nhdsGT (show (1 / 4 : ℝ) < 1 by norm_num)] with t ht
      exact mem_image_of_mem _ ht
    · filter_upwards [Ioo_mem_nhdsLT (show (1 / 4 : ℝ) < 1 by norm_num)] with t ht
      exact mem_image_of_mem _ ht

/-- A component that bounds a disc adds at most a line to the classes which all dots kill, if the
ball of its neck keeps the orientation. -/
theorem exists_dotKernel_le_span_of_ball (hA : A.HasUnlinkValues) (hx : A.IsDot x)
    (hI : A.IgnoresFraming K) (hI' : A.IgnoresFraming rest)
    (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q) (hinj : Injective q)
    (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) (hσ : σ * σ = 1)
    {b : Ball (Manifold.Orientation.euclidean 4)} (hb : b.toFun = coneChart q ∘ discCoord σ)
    (hK : K.IsPlanarLevel q univ fun w => σ * (w.re ^ 2 + w.im ^ 2 - 9 / 25))
    (hrest : ∀ p ∈ rest.carrier, p ∉ range q)
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ range q →
      (v ∈ K.tangents ↔ v ∈ rest.tangents) ∧ (v ∈ K.framing ↔ v ∈ rest.framing))
    (h : ∃ w, A.dotKernel x rest ≤ Submodule.span k {w}) :
    ∃ w, A.dotKernel x K ≤ Submodule.span k {w} := by
  have hw₀ : (((3 / 5 : ℝ) : ℂ)).re ^ 2 + (((3 / 5 : ℝ) : ℂ)).im ^ 2 = 9 / 25 := by
    rw [Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  obtain ⟨C, F, hbC, hcC, hF, h0⟩ := exists_dottedCylinder K
    ((hK.mem_carrier (((3 / 5 : ℝ) : ℂ), 0) (mem_univ _)).2
      ⟨rfl, by simp only [hw₀, sub_self, mul_zero]⟩)
  obtain ⟨f, g, hfg, hg⟩ := exists_neckCut_of_ball hA hx hI hI' hq hinj himm hσ hb hK hrest hoff
    (s := 1 / 2) ⟨by norm_num, by norm_num⟩ hbC hcC hF hw₀ ⟨3 / 4, by norm_num, h0⟩
  obtain ⟨w, hw⟩ := h
  refine ⟨A.dotMap F x (f w), fun v hv => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hw (hg v hv))
  refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
  have h := hfg v
  rw [Theory.mem_dotKernel_iff.1 hv C F ⟨1 / 2, by norm_num, by norm_num, hbC, hcC⟩ hF, map_zero,
    map_zero, add_zero, ← hc, map_smul, map_smul] at h
  exact h

/-- Links with opposite framings have as many classes which all dots kill. -/
theorem exists_dotKernel_le_span_of_negated {K' : SphereLink} (hI : A.IgnoresFraming K)
    (hI' : A.IgnoresFraming K') (ht : K'.tangents = K.tangents)
    (hf : ∀ v : TangentBundle (𝓡 3) S3,
      v ∈ K'.framing ↔ (⟨v.proj, -v.2⟩ : TangentBundle (𝓡 3) S3) ∈ K.framing)
    (h : ∃ w, A.dotKernel x K' ≤ Submodule.span k {w}) :
    ∃ w, A.dotKernel x K ≤ Submodule.span k {w} := by
  obtain ⟨w, hw⟩ := h
  have hcar : K'.carrier = K.carrier := by rw [OrientedFramedLink.carrier, ht]; rfl
  obtain ⟨D, hD, hb, hc⟩ := exists_halfTurn A hI ht hf
  have hker : ∀ v ∈ A.dotKernel x K, A.totalMap D v ∈ A.dotKernel x K' := fun v hv => by
    refine Theory.mem_dotKernel_iff.2 fun C' F' hC' hF' => ?_
    obtain ⟨s', hs0, hs1, hbC', hcC'⟩ := hC'
    obtain ⟨p, hp, t, ht, e⟩ := hcC'.subset (DotSlide.centre_mem hF').1
    rw [hcar] at hp
    obtain ⟨C, F, hbC, hcC, hF, h0⟩ := exists_dottedCylinder K hp
    have key := LinearMap.congr_fun (totalMap_comp_dotMap_cone hI hI' hcar (by norm_num) hb hc hp
      (s := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨hs0, hs1⟩ hbC hbC' hcC hcC' hF hF'
      ⟨3 / 4, by norm_num, h0⟩ ⟨t, hs0.trans_le ht.1, e⟩ Even.zero x) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Theory.mem_dotKernel_iff.1 hv C F
      ⟨1 / 2, by norm_num, by norm_num, hbC, hcC⟩ hF, map_zero] at key
    exact key.symm
  by_cases h0 : A.dotKernel x K = ⊥
  · exact ⟨0, h0 ▸ bot_le⟩
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  refine ⟨u, fun v hv => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hw (hker u hu))
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (hw (hker v hv))
  have hc0 : c ≠ 0 := fun e => hu0 (hD (by rw [← hc, e, zero_smul, map_zero]))
  refine Submodule.mem_span_singleton.2 ⟨d * c⁻¹, hD ?_⟩
  rw [map_smul, ← hc, ← hd, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]

variable {K' : SphereLink}

/-- A link with the negative framing is the same level in the chart with the height turned. -/
theorem isPlanarLevel_comp_turnHeight (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q)
    (ht : K'.tangents = K.tangents)
    (hf : ∀ v : TangentBundle (𝓡 3) S3,
      v ∈ K'.framing ↔ (⟨v.proj, -v.2⟩ : TangentBundle (𝓡 3) S3) ∈ K.framing)
    {f : ℂ → ℝ} (hK : K.IsPlanarLevel q univ f) :
    K'.IsPlanarLevel (q ∘ turnHeight) univ f := by
  have hcar : K'.carrier = K.carrier := by rw [OrientedFramedLink.carrier, ht]; rfl
  have hd : ∀ w v : ℂ, ∀ z : ℝ, tangentMap 𝓘(ℝ, Slice) (𝓡 3) (q ∘ turnHeight)
      (⟨(w, (0 : ℝ)), (v, z)⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) = tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
        (⟨(w, (0 : ℝ)), (v, -z)⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) := fun w v z => by
    have e : turnHeight (w, (0 : ℝ)) = (w, 0) := Prod.ext rfl neg_zero
    rw [tangentMap_comp_slice (hq.mdifferentiable (by simp) _) turnHeight.differentiableAt,
      turnHeight.fderiv, e]
    rfl
  have huniv : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∈ (q ∘ turnHeight) '' univ →
      v.proj ∈ q '' univ := by
    rintro v ⟨s, -, e⟩
    exact ⟨_, mem_univ _, e⟩
  let N : TangentBundle (𝓡 3) S3 → TangentBundle (𝓡 3) S3 := fun v => ⟨v.proj, -v.2⟩
  have hN : ∀ v, N (N v) = v := fun v => Bundle.TotalSpace.ext rfl (heq_of_eq (neg_neg v.2))
  have hNq : ∀ w : ℂ, N (tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
      (⟨(w, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)) =
      tangentMap 𝓘(ℝ, Slice) (𝓡 3) (q ∘ turnHeight)
        (⟨(w, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) := fun w => by
    rw [hd]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    refine (map_neg (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q (w, (0 : ℝ))) ((0 : ℂ), (1 : ℝ))).symm.trans ?_
    exact congrArg (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q (w, (0 : ℝ))) (Prod.ext neg_zero rfl)
  refine ⟨fun s _ => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hcar, comp_apply, hK.mem_carrier _ (mem_univ _), turnHeight_apply]
    simp only [neg_eq_zero]
  · rw [ht, hK.mem_tangents v (huniv v hv)]
    simp only [hd, neg_zero]
  · refine (hf v).trans ((hK.mem_framing (N v) (huniv v hv)).trans (exists_congr fun w =>
      and_congr_right fun _ => and_congr_right fun _ => ?_))
    rw [← hNq]
    exact ⟨fun h => (hN v).symm.trans (congrArg N h), fun h => (congrArg N h).trans (hN _)⟩

/-- **A component that bounds a disc** adds at most a line to the classes which all dots kill: let a
framed link be the unit circle in a chart about the closed unit disc, framed by the vertical, and
let the other components be off the chart. -/
theorem exists_dotKernel_le_span_of_disc (hA : A.HasUnlinkValues) (hx : A.IsDot x)
    (hI : ∀ K' : SphereLink, K'.carrier = K.carrier → A.IgnoresFraming K')
    (hI' : ∀ K' : SphereLink, K'.carrier = rest.carrier → A.IgnoresFraming K')
    {V : Set Slice} (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V) (hinj : InjOn q V)
    (himm : ∀ p ∈ V, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p))
    (hVd : ∀ w : ℂ, ‖w‖ ≤ 1 → ((w, 0) : Slice) ∈ V) (hσ : σ * σ = 1)
    (hK : K.IsPlanarLevel q V fun w => σ * (‖w‖ ^ 2 - 1))
    (hrest : ∀ p ∈ rest.carrier, p ∉ q '' V)
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' V →
      (v ∈ K.tangents ↔ v ∈ rest.tangents) ∧ (v ∈ K.framing ↔ v ∈ rest.framing))
    (h : ∃ w, A.dotKernel x rest ≤ Submodule.span k {w}) :
    ∃ w, A.dotKernel x K ≤ Submodule.span k {w} := by
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
  obtain ⟨Q, hQ, hQi, hQd, hQV, hQc, hQK⟩ := exists_squeezedChart hV hq hinj himm hVd
  -- the circle of radius `3 / 5`
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hK' := hQK K σ hσ0 hK
  simp only [hsq] at hK'
  -- the other components
  have hrest' : ∀ p ∈ rest.carrier, p ∉ range Q := fun p hp h => hrest p hp (hQV h)
  have hoff' : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ range Q →
      (v ∈ K.tangents ↔ v ∈ rest.tangents) ∧ (v ∈ K.framing ↔ v ∈ rest.framing) := fun v hv => by
    by_cases hvV : v.proj ∈ q '' V
    · have hnK : v.proj ∉ K.carrier := fun h => by
        obtain ⟨⟨u, z⟩, hp, e⟩ := hvV
        obtain ⟨hz, hu⟩ := (hK.mem_carrier _ hp).1 (e ▸ h)
        obtain rfl : z = 0 := hz
        exact hv ⟨_, (hQc u ((pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).1
          (sub_eq_zero.1 ((mul_eq_zero.1 hu).resolve_left hσ0)))).trans e⟩
      have hnr : v.proj ∉ rest.carrier := fun h => hrest _ h hvV
      exact ⟨iff_of_false (fun h => hnK (mem_image_of_mem _ h)) fun h => hnr (mem_image_of_mem _ h),
        iff_of_false (fun h => hnK (K.proj_mem_carrier_of_mem_framing h)) fun h =>
          hnr (rest.proj_mem_carrier_of_mem_framing h)⟩
    · exact hoff v hvV
  obtain ⟨Q', hQ', b, hb⟩ := exists_discBall hQ hQi hQd hσ0
  rcases hQ' with rfl | rfl
  · exact exists_dotKernel_le_span_of_ball hA hx (hI K rfl) (hI' rest rfl) hQ hQi hQd hσ hb hK'
      hrest' hoff' h
  -- the framings are negated
  obtain ⟨K₁, ht, hf⟩ := exists_negatedLink K
  obtain ⟨rest₁, ht', hf'⟩ := exists_negatedLink rest
  have hcar : ∀ {L L' : SphereLink}, L'.tangents = L.tangents → L'.carrier = L.carrier :=
    fun {L L'} h => by rw [OrientedFramedLink.carrier, h]; rfl
  have hneg : ∀ {L L' : SphereLink}, (∀ v : TangentBundle (𝓡 3) S3,
      v ∈ L'.framing ↔ (⟨v.proj, -v.2⟩ : TangentBundle (𝓡 3) S3) ∈ L.framing) →
      ∀ v : TangentBundle (𝓡 3) S3,
        v ∈ L.framing ↔ (⟨v.proj, -v.2⟩ : TangentBundle (𝓡 3) S3) ∈ L'.framing := fun h v => by
    rw [h]
    exact iff_of_eq (congrArg (· ∈ _) (Bundle.TotalSpace.ext rfl (heq_of_eq (neg_neg v.2).symm)))
  have hrange : range (Q ∘ turnHeight) = range Q := turnHeight.surjective.range_comp Q
  refine exists_dotKernel_le_span_of_negated (hI K rfl) (hI K₁ (hcar ht)) ht hf
    (exists_dotKernel_le_span_of_ball hA hx (hI K₁ (hcar ht)) (hI' rest₁ (hcar ht'))
      (contMDiff_comp_turnHeight hQ) (hQi.comp turnHeight.injective)
      (injective_mfderiv_comp_turnHeight hQ hQd) hσ hb (isPlanarLevel_comp_turnHeight hQ ht hf hK')
      (fun p hp => hrange ▸ hrest' p (hcar ht' ▸ hp)) (fun v hv => ?_)
      (exists_dotKernel_le_span_of_negated (hI' rest₁ (hcar ht')) (hI' rest rfl) ht'.symm (hneg hf')
        h))
  rw [hrange] at hv
  rw [ht, ht', hf, hf']
  exact ⟨(hoff' v hv).1, (hoff' ⟨v.proj, -v.2⟩ hv).2⟩

end StatementNotions

end
