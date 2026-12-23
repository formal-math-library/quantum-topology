/-
A chain of Seifert surfaces between two given ones.
-/
import Canon.Lemmas.Knot.SeifertSEquivalence
import Canon.Lemmas.Knot.SeifertSurfaceTurn
import Canon.Lemmas.Knot.Signature.AvoidCircle

/-!
# Any two Seifert surfaces of a knot

Turn the second of two Seifert surfaces about the knot, so that near the knot it misses the pages
of the first.  Loops on it do not link the knot, so the map of the pages has a bounded real lift
on it, and a change of the map by a function with compact support off the knot makes it miss a
level.  So a chain of surfaces, neighbours of which meet in the knot only, leads from the first
surface to one that meets the turned one in the knot only, and every relation closed under
congruences and enlargements relates the Seifert matrices of the two surfaces.

## Main results

* `Knot.exists_lift_off_surface`: the lift on the complement of a surface;
* `Knot.exists_shift_off_surface`: the change of the map;
* `Knot.rel_of_isOrientedSurface`: the relation of the matrices.
-/

open scoped Manifold ContDiff Topology
open Set Filter AddCircle

namespace Knot

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F F' : Set (EuclideanSpace ℝ (Fin 3))}
  {ν ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A map to a circle that is continuous off a knot has a continuous real lift on the complement
of a Seifert surface of the knot. -/
theorem exists_lift_off_surface {p : ℝ} (hp : 0 < p) (h : IsSeifertMatrix.IsOrientedSurface K F ν)
    {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle p}
    (hψ : ∀ x, x ∉ K.carrier → ContinuousAt ψ x) :
    ∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ, ContinuousOn θ Fᶜ ∧ ∀ x ∉ F, (θ x : AddCircle p) = ψ x := by
  have : Fact (0 < p) := ⟨hp⟩
  obtain ⟨⟨g, hType⟩, hint, hedge, -⟩ := id h
  have hFc : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have hCF : K.carrier ⊆ F := fun x hx => (hedge x hx).mem hx
  have hCne : K.carrier.Nonempty := ⟨K 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  have hpre : IsPreconnected Fᶜ := isPreconnected_compl_of_isSurfaceWithEdgeAt hFc.isClosed hint
    hedge hCne (isPreconnected_diff_of_isSurfaceWithEdgeAt
      (isConnected_iff_connectedSpace.2 hType.connectedSpace).isPreconnected hedge)
  have hpath : IsPathConnected Fᶜ :=
    (hFc.isClosed.isOpen_compl.isConnected_iff_isPathConnected).1
      ⟨nonempty_compl.2 hFc.ne_univ, hpre⟩
  have : PathConnectedSpace ↥(Fᶜ) := isPathConnected_iff_pathConnectedSpace.1 hpath
  have : LocallyPathConnectedSpace ↥(Fᶜ) :=
    hFc.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  obtain ⟨⟨x₀, hx₀⟩⟩ := hpath.nonempty.to_subtype
  let f : C(↥(Fᶜ), AddCircle p) := ⟨fun x => ψ x, continuous_iff_continuousAt.2 fun x =>
    (hψ x fun hx => x.2 (hCF hx)).comp continuous_subtype_val.continuousAt⟩
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (f ⟨x₀, hx₀⟩)
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe p).existsUnique_continuousMap_lifts_of_range_le
      (f := f) (a₀ := ⟨x₀, hx₀⟩) (e₀ := e₀) he₀ (by
    rintro _ ⟨γ, rfl⟩
    induction γ using Quotient.inductionOn with
    | _ q =>
      -- the loop as a map of the circle
      have hc : Continuous fun t : ℝ => q.extend (Int.fract (t / (2 * Real.pi))) := by
        refine (ContinuousOn.comp_fract'' q.continuous_extend.continuousOn ?_).comp
          (continuous_id.div_const _)
        rw [Path.extend_zero, Path.extend_one]
      obtain ⟨ℓ, hℓ⟩ := exists_circleMap_of_periodic hc fun t => by
        rw [add_div, div_self (by positivity), Int.fract_add_one]
      have hℓq : ∀ t : unitInterval, ℓ (Circle.exp (2 * Real.pi * t)) = q t := fun t => by
        rw [hℓ, mul_div_cancel_left₀ _ (by positivity)]
        rcases eq_or_lt_of_le t.2.2 with h1 | h1
        · rw [h1, Int.fract_one, Path.extend_zero, show t = 1 from Subtype.ext h1, Path.target]
        · rw [Int.fract_eq_self.2 ⟨t.2.1, h1⟩, Path.extend_apply q t.2]
      let γ₀ : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
        ⟨fun z => ℓ z, continuous_subtype_val.comp ℓ.continuous⟩
      have hγF : ∀ z, γ₀ z ∉ F := fun z => (ℓ z).2
      have hγK : ∀ z, γ₀ z ∉ range (K 0) := fun z ⟨s, hs⟩ =>
        hγF z (hCF (mem_iUnion.2 ⟨0, s, hs⟩))
      let i : C(Circle, K.complement) :=
        ⟨fun z => ⟨γ₀ z, fun hz => hγF z (hCF hz)⟩, γ₀.continuous.subtype_mk _⟩
      have h0 := componentLinkingHom_map_eq_one_of_notMem (F := F) ⟨h.1, h.2.1, h.2.2.1⟩ i hγF 1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (FundamentalGroup.circleLoop (ContinuousMap.id Circle))))
      have hlk : linkingWith ((K.contDiff 0).of_le ENat.LEInfty.out) (K.periodic 0) γ₀ hγK = 0 := by
        refine Multiplicative.ofAdd.injective ?_
        rw [ofAdd_zero, ← h0]
        exact (linkingHom_eq_linkingWith _ _ (K.complementInclusion 0) (γ := i)
          (FundamentalGroup.representsLoop_fromPath _ _ fun t => rfl) γ₀ hγK fun z => rfl).symm
      obtain ⟨θ, hθ⟩ := exists_lift_along_loop (K := K) hp (ψ := ψ) (fun x hx => hψ x fun hxC => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hxC
        rw [Subsingleton.elim j 0] at hj
        exact hx hj) γ₀ hγK hlk
      have h1 : (ℓ 1 : EuclideanSpace ℝ (Fin 3)) = x₀ := by
        have h2 := congrArg Subtype.val (hℓq 0)
        simpa using h2
      have hshift : ((e₀ - θ 1 : ℝ) : AddCircle p) = 0 := by
        rw [AddCircle.coe_sub, hθ 1, show γ₀ 1 = x₀ from h1, show (e₀ : AddCircle p) = ψ x₀ from he₀,
          sub_self]
      let Γ : Path e₀ e₀ :=
        { toFun := fun t => θ (Circle.exp (2 * Real.pi * t)) + (e₀ - θ 1)
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Γ), ?_⟩
      rw [FundamentalGroup.mapOfEq_apply]
      refine congrArg (fun P => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P))
        (Path.ext (funext fun t => ?_))
      show ((θ (Circle.exp (2 * Real.pi * t)) + (e₀ - θ 1) : ℝ) : AddCircle p) = ψ (q t)
      rw [AddCircle.coe_add, hshift, add_zero, hθ]
      exact congrArg (fun x : ↥(Fᶜ) => ψ x) (hℓq t))
  refine ⟨Function.extend Subtype.val G 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact G.continuous.congr fun x => (Subtype.val_injective.extend_apply G 0 x).symm
  · rw [show x = ((⟨x, hx⟩ : ↥(Fᶜ)) : EuclideanSpace ℝ (Fin 3)) from rfl,
      Subtype.val_injective.extend_apply]
    exact congrFun hG ⟨x, hx⟩

/-- A continuous real function on a Seifert surface off the knot that keeps a distance `η` from
all multiples of `4π` near the knot lies near each point of the knot between two neighbouring
ones. -/
theorem exists_local_period (h : IsSeifertMatrix.IsOrientedSurface K F ν)
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ} (hθF : ContinuousOn θ (F \ K.carrier))
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) (hKV : K.carrier ⊆ V) {η : ℝ}
    (hη : 0 < η)
    (hgap : ∀ x ∈ (F \ K.carrier) ∩ V, ∀ m : ℤ, η ≤ |θ x - m * (4 * Real.pi)|)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ K.carrier) :
    ∃ W : Set (EuclideanSpace ℝ (Fin 3)), IsOpen W ∧ q ∈ W ∧ ∃ k : ℤ,
      ∀ x ∈ (F \ K.carrier) ∩ W, θ x - k * (4 * Real.pi) ∈ Icc η (4 * Real.pi - η) := by
  obtain ⟨-, -, hedge, -⟩ := id h
  obtain ⟨e, he, hqe, heF, heC⟩ := hedge q hq
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (e.open_target.inter
    (e.symm.continuousOn.isOpen_inter_preimage e.open_target hV)) (e q)
    ⟨e.map_source hqe, e.map_source hqe, by rw [mem_preimage, e.left_inv hqe]; exact hKV hq⟩
  set B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball (e q) r ∩ {y | y 0 = 0 ∧ 0 < y 1}
  have hB : IsPreconnected B := ((convex_ball _ _).inter
    ((convex_hyperplane (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear 0).inter
      (convex_halfSpace_gt (EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear 0))).isPreconnected
  have heq : (F \ K.carrier) ∩ (e.source ∩ e ⁻¹' Metric.ball (e q) r) = e.symm '' B := by
    ext x
    constructor
    · rintro ⟨⟨hxF, hxK⟩, hxe, hxb⟩
      obtain ⟨h0, h1⟩ := chart_mem_of_mem heF hxe hxF
      refine ⟨e x, ⟨hxb, h0, lt_of_le_of_ne h1 fun h1' => hxK ?_⟩, e.left_inv hxe⟩
      have hm : e x ∈ e '' (e.source ∩ K.carrier) := by
        rw [heC]
        exact ⟨e.map_source hxe, h0, h1'.symm⟩
      obtain ⟨z, ⟨hze, hzK⟩, hzx⟩ := hm
      rwa [← e.injOn hze hxe hzx]
    · rintro ⟨y, ⟨hyb, h0, h1⟩, rfl⟩
      have hyt := (hball hyb).1
      refine ⟨⟨?_, fun hK => ?_⟩, e.map_target hyt, by rwa [mem_preimage, e.right_inv hyt]⟩
      · obtain ⟨z, ⟨hze, hzF⟩, hzy⟩ : y ∈ e '' (e.source ∩ F) := by
          rw [heF]
          exact ⟨hyt, h0, h1.le⟩
        rwa [← hzy, e.left_inv hze]
      · have h2 := (chart_mem_of_mem heC (e.map_target hyt) hK).2
        rw [e.right_inv hyt] at h2
        exact h1.ne' h2
  set W := e.source ∩ e ⁻¹' Metric.ball (e q) r
  have hWo : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hqW : q ∈ W := mem_inter hqe (mem_preimage.2 (Metric.mem_ball_self hr))
  refine ⟨W, hWo, hqW, ?_⟩
  have himg : IsPreconnected (θ '' ((F \ K.carrier) ∩ W)) := by
    refine IsPreconnected.image ?_ _ (hθF.mono inter_subset_left)
    rw [heq]
    exact hB.image _ (e.symm.continuousOn.mono fun y hy => (hball hy.1).1)
  have hgapW : ∀ x ∈ (F \ K.carrier) ∩ W, ∀ m : ℤ, η ≤ |θ x - m * (4 * Real.pi)| := by
    rintro x ⟨hx, hxe, hxb⟩
    refine hgap x ⟨hx, ?_⟩
    have := (hball hxb).2.2
    rwa [mem_preimage, e.left_inv hxe] at this
  rcases ((F \ K.carrier) ∩ W).eq_empty_or_nonempty with he0 | ⟨x₁, hx₁⟩
  · exact ⟨0, fun x hx => absurd hx (by rw [he0]; exact notMem_empty x)⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊θ x₁ / (4 * Real.pi)⌋ := ⟨_, rfl⟩
  have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
  have hk1 : (k : ℝ) * (4 * Real.pi) ≤ θ x₁ ∧ θ x₁ < (k + 1 : ℤ) * (4 * Real.pi) := by
    rw [hk, ← le_div_iff₀ h4, ← div_lt_iff₀ h4]
    exact ⟨Int.floor_le _, by push_cast; exact Int.lt_floor_add_one _⟩
  refine ⟨k, fun x hx => ?_⟩
  have hord := himg.ordConnected
  have hno : ∀ m : ℤ, (m : ℝ) * (4 * Real.pi) ∉ θ '' ((F \ K.carrier) ∩ W) := by
    rintro m ⟨z, hz, hzm⟩
    have := hgapW z hz m
    rw [hzm, sub_self, abs_zero] at this
    linarith
  have hlow : (k : ℝ) * (4 * Real.pi) ≤ θ x := by
    by_contra hlt
    exact hno k (hord.out ⟨x, hx, rfl⟩ ⟨x₁, hx₁, rfl⟩ ⟨(not_le.1 hlt).le, hk1.1⟩)
  have hhigh : θ x ≤ (k + 1 : ℤ) * (4 * Real.pi) := by
    by_contra hlt
    exact hno (k + 1) (hord.out ⟨x₁, hx₁, rfl⟩ ⟨x, hx, rfl⟩ ⟨hk1.2.le, (not_le.1 hlt).le⟩)
  have g1 := hgapW x hx k
  have g2 := hgapW x hx (k + 1)
  push_cast at g2 hhigh
  rw [abs_of_nonneg (by linarith)] at g1
  rw [abs_of_nonpos (by linarith)] at g2
  constructor <;> linarith

/-- **A change of the map that makes a surface miss a level.**  If a map to the circle, smooth
off a knot, takes near the knot no value near `0` on a Seifert surface, then some smooth function
with compact support off the knot changes it to one that takes none anywhere on the surface. -/
theorem exists_shift_off_surface (h : IsSeifertMatrix.IsOrientedSurface K F ν)
    {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)}
    (hψ : HasSmoothLiftsOn ψ K.carrierᶜ) {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V)
    (hKV : K.carrier ⊆ V) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hnear : ∀ x ∈ F ∩ V, x ∉ K.carrier → ∀ a : ℝ, |a| < η →
      ψ x ≠ (a : AddCircle (4 * Real.pi))) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      Disjoint (tsupport g) K.carrier ∧ ∀ x ∈ F, x ∉ K.carrier → ∀ a : ℝ, |a| < η / 2 →
        ψ x + (g x : AddCircle (4 * Real.pi)) ≠ (a : AddCircle (4 * Real.pi)) := by
  classical
  have hpi := Real.pi_gt_three
  obtain ⟨⟨g₀, hType⟩, -, -, -⟩ := id h
  have hFc : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have hcont : ∀ x, x ∉ K.carrier → ContinuousAt ψ x := fun x hx => hψ.continuousAt hx
  -- a lift on the complement of a page of the surface
  obtain ⟨φ, η₁, hη₁, hη₁1, -, -, hlev, -, hpages⟩ := exists_pages h
  obtain ⟨-, P, N, hP, hPlev, -⟩ := hpages (η₁ / 2) (by rw [abs_of_pos (half_pos hη₁)]; linarith)
  have hFP : ∀ x ∈ F, x ∉ K.carrier → x ∉ P := fun x hx hxK hxP => by
    have h0 := ((Set.ext_iff.1 hlev x).1 ⟨hx, hxK⟩).2
    have h1 := ((Set.ext_iff.1 hPlev x).1 ⟨hxP, hxK⟩).2
    rw [h0, ← AddCircle.coe_zero] at h1
    have h2 := eq_of_coe_eq_of_abs_sub_lt h1 (by
      rw [zero_sub, abs_neg, abs_of_pos (half_pos hη₁),
        abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
      linarith)
    linarith
  have hKP : K.carrier ⊆ P := fun x hx => (hP.2.2.1 x hx).mem hx
  obtain ⟨θ, hθc, hθ⟩ := exists_lift_off_surface (by positivity) hP hcont
  have hθF : ContinuousOn θ (F \ K.carrier) := hθc.mono fun x hx => hFP x hx.1 hx.2
  -- near the knot the lift stays between two consecutive periods
  have hloc : ∀ q ∈ K.carrier, ∃ W : Set (EuclideanSpace ℝ (Fin 3)), IsOpen W ∧ q ∈ W ∧ ∃ k : ℤ,
      ∀ x ∈ (F \ K.carrier) ∩ W, θ x - k * (4 * Real.pi) ∈ Icc η (4 * Real.pi - η) := fun q hq =>
    exists_local_period h hθF hV hKV hη (fun x hx m => le_of_not_gt fun hlt => by
      refine hnear x ⟨hx.1.1, hx.2⟩ hx.1.2 _ hlt ?_
      rw [AddCircle.coe_sub, hθ x (hFP x hx.1.1 hx.1.2), ← zsmul_eq_mul, AddCircle.coe_zsmul,
        AddCircle.coe_period, zsmul_zero, sub_zero]) hq
  choose W hWo hWmem k hk using fun q : K.carrier => hloc q q.2
  -- the number of periods is the same all along the knot
  have hkconst : ∀ q q' : K.carrier, k q = k q' := by
    have hpre : IsPreconnected K.carrier := by
      rw [show K.carrier = range (K 0) by
        ext x
        simp only [Link.carrier, mem_iUnion]
        exact ⟨fun ⟨i, hi⟩ => by rwa [Subsingleton.elim i 0] at hi, fun h => ⟨0, h⟩⟩]
      exact isPreconnected_range (K.contDiff 0).continuous
    have : PreconnectedSpace K.carrier := isPreconnected_iff_preconnectedSpace.1 hpre
    refine IsLocallyConstant.apply_eq_of_preconnectedSpace
      ((IsLocallyConstant.iff_eventually_eq _).2 fun q => ?_)
    filter_upwards [((hWo q).preimage continuous_subtype_val).mem_nhds (hWmem q)] with q' hq'
    obtain ⟨i, t, hit⟩ := mem_iUnion.1 q'.2
    obtain rfl := Subsingleton.elim i 0
    obtain ⟨c, -, x₁, hx₁, hcc, hc0, -, hcF, hcC, -⟩ := h.exists_curve_into 0 t
    have hnb : ∀ᶠ x in 𝓝[Icc 0 x₁] 0, c x ∈ W q ∩ W q' :=
      (hcc 0 (left_mem_Icc.2 hx₁.le)).eventually
        ((hWo q).inter (hWo q') |>.mem_nhds (by rw [hc0, hit]; exact ⟨hq', hWmem q'⟩))
    rw [nhdsWithin_Icc_eq_nhdsGE hx₁] at hnb
    obtain ⟨x, ⟨hxW, hxW'⟩, hx⟩ := ((hnb.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).and
      (Ioc_mem_nhdsGT hx₁)).exists
    have hxS : c x ∈ F \ K.carrier := ⟨hcF x (Ioc_subset_Icc_self hx), hcC x hx⟩
    have e1 := hk q (c x) ⟨hxS, hxW⟩
    have e2 := hk q' (c x) ⟨hxS, hxW'⟩
    have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
    have h5 : |((k q' : ℝ) - k q) * (4 * Real.pi)| < 1 * (4 * Real.pi) := by
      rw [abs_lt]
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
    rw [abs_mul, abs_of_pos h4, mul_lt_mul_iff_left₀ h4] at h5
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h5))
  set q₀ : K.carrier := ⟨K 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  set θ' : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => θ x - k q₀ * (4 * Real.pi)
  set W₀ := ⋃ q, W q
  have hθ'W : ∀ x ∈ F, x ∉ K.carrier → x ∈ W₀ → θ' x ∈ Icc η (4 * Real.pi - η) := by
    intro x hx hxK hxW
    obtain ⟨q, hq⟩ := mem_iUnion.1 hxW
    simpa only [θ', hkconst q₀ q] using hk q x ⟨⟨hx, hxK⟩, hq⟩
  -- the change
  have hC' : IsCompact (F \ W₀) := hFc.diff (isOpen_iUnion hWo)
  obtain ⟨M, hM, hCM, hMP⟩ := exists_compact_between hC'
    (isCompact_iff_compactSpace.2 hP.1.choose_spec.compactSpace).isClosed.isOpen_compl
    fun x hx => hFP x hx.1 fun hxK => hx.2 (mem_iUnion.2 ⟨⟨x, hxK⟩, hWmem _⟩)
  obtain ⟨χ, hχ1, hχ0, -, hχ01⟩ := exists_continuous_one_zero_of_isCompact hC'
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hCM)
  set g₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => χ x * (2 * Real.pi - θ' x)
  have hg₁M : ∀ x, x ∉ interior M → g₁ x = 0 := fun x hx => by simp [g₁, hχ0 hx]
  have hg₁ : Continuous g₁ := continuous_iff_continuousAt.2 fun x => by
    by_cases hxP : x ∈ P
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hM.isClosed.isOpen_compl.mem_nhds fun hxM => hMP hxM hxP] with y hy
      exact (hg₁M y fun hyM => hy (interior_subset hyM)).symm
    · have hPo : IsOpen Pᶜ :=
        (isCompact_iff_compactSpace.2 hP.1.choose_spec.compactSpace).isClosed.isOpen_compl
      exact χ.continuous.continuousAt.mul (continuousAt_const.sub
        ((hθc.continuousAt (hPo.mem_nhds hxP)).sub continuousAt_const))
  obtain ⟨g, hg, hgd, hgs⟩ := hg₁.exists_contDiff_approx (⊤ : ℕ∞)
    (continuous_const (y := η / 2)) fun _ => half_pos hη
  have htsupp : tsupport g ⊆ M := closure_minimal (hgs.trans fun x hx =>
    interior_subset (not_not.1 fun hxM => hx (hg₁M x hxM))) hM.isClosed
  refine ⟨g, hg, hM.of_isClosed_subset (isClosed_tsupport g) htsupp,
    disjoint_left.2 fun x hx hxK => hMP (htsupp hx) (hKP hxK), fun x hx hxK a ha heq => ?_⟩
  have hd : |g x - g₁ x| < η / 2 := by simpa [Real.dist_eq] using hgd x
  have hmid : θ' x + g₁ x ∈ Icc η (4 * Real.pi - η) := by
    by_cases hxW : x ∈ W₀
    · obtain ⟨l, u⟩ := hθ'W x hx hxK hxW
      obtain ⟨c0, c1⟩ := hχ01 x
      constructor <;> simp only [g₁] <;> nlinarith
    · rw [show θ' x + g₁ x = 2 * Real.pi by
        simp only [g₁, hχ1 ⟨hx, hxW⟩, Pi.one_apply]; ring]
      constructor <;> linarith
  have hval : ((θ' x + g x : ℝ) : AddCircle (4 * Real.pi)) = (a : AddCircle (4 * Real.pi)) := by
    rw [← heq, AddCircle.coe_add]
    simp only [θ']
    rw [AddCircle.coe_sub, hθ x (hFP x hx hxK), ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.coe_period, zsmul_zero, sub_zero]
  rw [abs_lt] at hd ha
  have h1 := eq_of_coe_eq_of_abs_sub_lt hval (by
    rw [abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi), abs_lt]
    constructor <;> linarith [hmid.1, hmid.2])
  linarith [hmid.1]

/-- **The matrices of any two Seifert surfaces of a knot are related** by every relation closed
under congruences and enlargements. -/
theorem rel_of_isOrientedSurface
    {R : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι ι ℤ → Matrix κ κ ℤ → Prop}
    (hR : Matrix.IsSEquivClosed R) (h : IsSeifertMatrix.IsOrientedSurface K F ν)
    (h' : IsSeifertMatrix.IsOrientedSurface K F' ν') {r r' : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    {S' : Matrix (Fin r') (Fin r') ℤ} (hS : IsSeifertMatrix.OnSurface F ν S)
    (hS' : IsSeifertMatrix.OnSurface F' ν' S') : R S S' := by
  obtain ⟨F'', ν'', h'', hmat, V, c, hV, hKV, hc, hcone⟩ := exists_turned_surface h h'
  obtain ⟨ψ, η, hη, hη1, hψ, -, hlev, ⟨L, hL⟩, hpages⟩ := exists_pages h
  set η' := min η (c / (|L| + 1)) with hη'
  have hη'0 : 0 < η' := lt_min hη (div_pos hc (by positivity))
  obtain ⟨g, hg, hgc, hgK, hmiss⟩ := exists_shift_off_surface h'' hψ hV hKV hη'0
    ((min_le_left _ _).trans hη1) fun x hx hxK a ha hxa => by
      obtain ⟨y, hy, hoff⟩ := hcone x hx hxK
      obtain ⟨p, hp, hxp⟩ := hL a x (ha.trans_le (min_le_left _ _)) hxK hxa y hy
      refine hoff p (hxp.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) hp.1
      have h1 := ha.le.trans (min_le_right η (c / (|L| + 1)))
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [abs_nonneg a, le_abs_self L]
  obtain ⟨a, ha, G, ν₁, hG, hGlev, hchain⟩ := exists_surface_chain hψ (c₀ := 0) hη (fun a ha => by
      obtain ⟨-, P, N, hP, hPlev, hpos⟩ := hpages a ha
      refine ⟨P, N, hP, fun x hxK => ?_, fun x hx hxK => hpos x ⟨hx, hxK⟩⟩
      rw [zero_add]
      exact ⟨fun hx => ((Set.ext_iff.1 hPlev x).1 ⟨hx, hxK⟩).2,
        fun hx => ((Set.ext_iff.1 hPlev x).2 ⟨hxK, hx⟩).1⟩) h (fun x hx => by
      by_cases hxK : x ∈ K.carrier
      · exact Or.inl hxK
      · rw [AddCircle.coe_zero]
        exact Or.inr ((Set.ext_iff.1 hlev x).1 ⟨hx, hxK⟩).2) hg hgc hgK (half_pos hη'0)
  have hcap : G ∩ F'' = K.carrier := by
    refine Subset.antisymm (fun x hx => ?_) fun x hx =>
      ⟨(hG.2.2.1 x hx).mem hx, (h''.2.2.1 x hx).mem hx⟩
    by_contra hxK
    have h1 := (hGlev x hx.1).resolve_left hxK
    rw [zero_add] at h1
    exact hmiss x hx.2 hxK a ha h1
  obtain ⟨μ, r'', T, hμ, hT, hrel⟩ := rel_of_reflTransGen hR hchain h hS
  exact hR.trans hrel (rel_of_inter_eq_carrier hR hμ h'' hcap hT (hmat hS'))

end Knot
