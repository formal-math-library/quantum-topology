/-
Loops of a based surface and of the surface after surgery on a circle.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CutEnds
import Canon.Lemmas.FundamentalGroup.CocycleTransport
import Canon.Lemmas.FundamentalGroup.PunctureLoops
import Canon.Lemmas.FundamentalGroup.TransportOfKills
import Canon.Lemmas.FundamentalGroup.UnionKernel
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualArcs
import Canon.Lemmas.Surface.ArcPlane

/-!
# Loops before and after surgery on a circle

Let a based surface be cut along a circle and capped, and let a second circle be dual to the first
one. On the capped surface the dual circle is an arc, so every loop moves off it and is the image of
a loop off both circles. Loops off the circle of the cut that are homotopic on the capped surface
are congruent modulo every body in which this circle bounds. When the dual circle bounds too, every
loop is congruent to one off both circles: a passage through the first circle is replaced by a path
along the dual one.

## Main results

* `FurtherProofs.FloerNaturality.Body.exists_transport`: the homomorphism to the quotient by a
  body, as a transport along paths that is trivial near the circles that bound;
* `FurtherProofs.FloerNaturality.Cut.mem_of_homotopic`: homotopic loops of the capped surface;
* `FurtherProofs.FloerNaturality.Cut.Dual.exists_param`: the arc of a dual circle;
* `FurtherProofs.FloerNaturality.Cut.exists_loop_off`: loops of the capped surface lift off a dual
  circle;
* `FurtherProofs.FloerNaturality.Cut.exists_mul_inv_mem`: loops off a circle and a dual circle.
-/

noncomputable section

open Set Filter Function Canon FundamentalGroup
open scoped Manifold ContDiff Topology unitInterval

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {M : Body F}

/-- A circle that bounds in a body is killed by the homomorphism to the quotient. -/
theorem Body.Bounds.killsLoop [M.Normal] {γ : SimpleClosedCurve (𝓡 2) F} (h : M.Bounds γ)
    {ℓ : C(Circle, F)} (hℓ : ∀ t : ℝ, ℓ (Circle.exp (2 * Real.pi * t)) = γ t) :
    KillsLoop (QuotientGroup.mk' M) ℓ := by
  obtain ⟨u, p, hp, hM⟩ := h
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_circleMap ((u.trans p).trans u.symm)
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_circleMap (u.trans (p.trans u.symm))
  refine (KillsLoop.of_representsLoop (representsLoop_fromPath _ ℓ₁ hℓ₁)
    ((QuotientGroup.eq_one_iff _).2 hM)).of_homotopic ?_
  exact (homotopic_of_path_homotopic ⟨Path.Homotopy.transAssoc _ _ _⟩ hℓ₁ hℓ₂).trans
    (homotopic_of_conj u p hℓ₂ fun t => (hℓ t).trans (hp t).symm)

/-- Paths have values in the quotient by a normal body so that the loops in a band about a circle
that bounds are trivial, and the loops at the basepoint with value `1` die. -/
theorem Body.exists_transport (M : Body F) [M.Normal] :
    ∃ τ : PathTransport F (FundamentalGroup F F.point ⧸ M),
      (∀ (γ : SimpleClosedCurve (𝓡 2) F) (c : γ.CutAndCap), M.Bounds γ →
        ∀ {x : F} (p : Path x x), (∀ t, p t ∈ Set.range c.band) → τ.toFun p = 1) ∧
      ∀ l : Path F.point F.point, τ.toFun l = 1 → fromPath (.mk l) ∈ M := by
  obtain ⟨τ, h1, h2⟩ := exists_pathTransport_killsLoop (QuotientGroup.mk' M)
  refine ⟨τ, fun γ c hγ x p hp => ?_, fun l hl => (QuotientGroup.eq_one_iff _).1 (h2 l hl)⟩
  obtain ⟨B, hB, hBe⟩ := c.isAnnularBand_band.exists_isOpenEmbedding_circle
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap p
  have hmem : ∀ z, ℓ z ∈ Set.range B := fun z => by
    obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    obtain ⟨q, hq⟩ := hp t
    exact ⟨_, (hBe q.1 q.2).trans (hq.trans (hℓ t).symm)⟩
  let w : C(Circle, Circle × ℝ) := ⟨fun z => hB.isEmbedding.toHomeomorph.symm ⟨ℓ z, hmem z⟩,
    hB.isEmbedding.toHomeomorph.symm.continuous.comp (ℓ.continuous.subtype_mk hmem)⟩
  have hBw : ∀ z, B (w z) = ℓ z := fun z =>
    congrArg Subtype.val (hB.isEmbedding.toHomeomorph.apply_symm_apply ⟨ℓ z, hmem z⟩)
  let κ : C(Circle, F) := ⟨fun z => B (z, 0), hB.continuous.comp (by fun_prop)⟩
  have hκ : KillsLoop (QuotientGroup.mk' M) κ :=
    hγ.killsLoop fun t => (hBe t 0).trans (c.band_core t)
  have hhom : (κ.comp (ContinuousMap.fst.comp w)).Homotopic ℓ := ⟨{
    toFun := fun z => B ((w z.2).1, (z.1 : ℝ) * (w z.2).2)
    continuous_toFun := hB.continuous.comp (by fun_prop)
    map_zero_left := fun z => by simp [κ]
    map_one_left := fun z => by simp [hBw] }⟩
  rw [← h1 ℓ ((hκ.comp_circleMap _).of_homotopic hhom)]
  exact τ.toFun_congr p _ fun t => (hℓ t).symm

namespace Cut

variable (K : Cut F)

/-- A path off the circle of a cut, on the capped surface. -/
theorem exists_image {x y : F} (p : Path x y) (hp : ∀ t, p t ∉ K.curve.range) :
    ∃ q : Path (K.cap.toFun x : K.base) (K.cap.toFun y), ∀ t, q t = K.cap.toFun (p t) :=
  ⟨⟨⟨fun t => K.cap.toFun (p t),
    K.cap.contMDiffOn_toFun.continuousOn.comp_continuous p.continuous hp⟩,
    congrArg _ p.source, congrArg _ p.target⟩, fun _ => rfl⟩

/-- A path off the centres of the caps, on the surface before surgery. -/
theorem exists_preimage {x y : K.base} (q : Path x y) (hq : ∀ t, q t ∉ K.cap.centres) :
    ∃ p : Path (K.cap.invFun x) (K.cap.invFun y), ∀ t, p t = K.cap.invFun (q t) :=
  ⟨⟨⟨fun t => K.cap.invFun (q t),
    K.cap.contMDiffOn_invFun.continuousOn.comp_continuous q.continuous hq⟩,
    congrArg _ q.source, congrArg _ q.target⟩, fun _ => rfl⟩

variable {K}

/-- Near a centre of a cap the surface before surgery is the band. -/
theorem invFun_mem_band {y : K.base} (hy : y ∉ K.cap.centres)
    (h : y ∈ Set.range K.cap.disc₁ ∪ Set.range K.cap.disc₂) :
    K.cap.invFun y ∈ Set.range K.cap.band := by
  have hpol : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ∃ q : ℝ × ℝ, 0 < q.2 ∧ turnPolar q = v :=
    fun v hv => ⟨_, norm_pos_iff.2 hv, turnPolar_arg v⟩
  have hoff : ∀ q : ℝ × ℝ, q.2 ≠ 0 → K.cap.band q ∉ K.curve.range := fun q hq =>
    K.cap.isAnnularBand_band.image_prod_subset_compl K.cap.band_core (S := {0}ᶜ) (fun h => h rfl)
      ⟨q, ⟨mem_univ _, hq⟩, rfl⟩
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := hpol v fun h => hy (by rw [h]; exact .inl rfl)
    exact ⟨q, by rw [← K.cap.toFun_band_pos q hq, K.cap.leftInvOn (hoff q hq.ne')]⟩
  · obtain ⟨q, hq, rfl⟩ := hpol v fun h => hy (by rw [h]; exact .inr rfl)
    have hn := K.cap.toFun_band_neg (q.1, -q.2) (neg_neg_iff_pos.2 hq)
    rw [neg_neg] at hn
    exact ⟨(q.1, -q.2), by rw [← hn, K.cap.leftInvOn (hoff _ (neg_ne_zero.2 hq.ne'))]⟩

/-- **Loops that die after surgery.** A loop off the circle of a cut that is null-homotopic on the
capped surface dies in every body in which the circle bounds. -/
theorem mem_of_homotopic_refl (hM : M.Normal) (hK : M.Bounds K.curve) {p : Path F.point F.point}
    (hp : ∀ t, p t ∉ K.curve.range) {q : Path K.base.point K.base.point}
    (hq : ∀ t, q t = K.cap.toFun (p t)) (h : q.Homotopic (Path.refl _)) :
    fromPath (.mk p) ∈ M := by
  obtain ⟨τ, hτ, hτM⟩ := M.exists_transport
  refine hτM p ?_
  let U : Set K.base := K.cap.centresᶜ
  let O : Set K.base := Set.range K.cap.disc₁ ∪ Set.range K.cap.disc₂
  have hU : IsOpen U := K.cap.isOpen_compl_centres
  have hO : IsOpen O := K.cap.isLocalDiffeomorph_disc₁.isOpen_range.union
    K.cap.isLocalDiffeomorph_disc₂.isOpen_range
  let i : C(U, F) := ⟨fun y => K.cap.invFun (y : K.base),
    continuousOn_iff_continuous_domRestrict.1 K.cap.contMDiffOn_invFun.continuousOn⟩
  have hUO : ∀ y, y ∈ U ∪ O := fun y => by
    by_cases hy : y ∈ K.cap.centres
    · rcases hy with rfl | rfl
      exacts [.inr (.inl ⟨0, rfl⟩), .inr (.inr ⟨0, rfl⟩)]
    · exact .inl hy
  have hqU : ∀ t, q t ∈ U := fun t => by
    rw [hq]
    exact K.cap.mapsTo_toFun (hp t)
  have hval : ∀ {a b : K.base} (l : Path a b) (hl : ∀ t, l t ∈ U),
      (τ.comap i).toCocycle a b l = τ.toFun ((l.subtypeMk hl).map i.continuous) := fun l hl =>
    (τ.comap i).toCocycle_of_forall_mem l hl
  have key := VanKampen.IsCocycleOn.eq_one_of_homotopic_refl_union hU hO
    (τ.comap i).isCocycleOn_toCocycle (fun {a} l hl => ?_) q hqU ?_
  · rw [hval q hqU] at key
    rw [← key]
    exact τ.toFun_congr _ _ fun t => by
      show p t = K.cap.invFun (q t)
      rw [hq, K.cap.leftInvOn (hp t)]
  · rw [hval l fun t => (hl t).1]
    exact hτ K.curve K.cap hK _ fun t => invFun_mem_band (hl t).1 (hl t).2
  · exact h.map (⟨fun y => ⟨y, hUO y⟩, continuous_id.subtype_mk hUO⟩ : C(K.base, ↥(U ∪ O)))

/-- Loops off the circle of a cut that are homotopic on the capped surface are congruent modulo
every body in which the circle bounds. -/
theorem mem_of_homotopic (hM : M.Normal) (hK : M.Bounds K.curve) {p p' : Path F.point F.point}
    (hp : ∀ t, p t ∉ K.curve.range) (hp' : ∀ t, p' t ∉ K.curve.range)
    {q q' : Path K.base.point K.base.point} (hq : ∀ t, q t = K.cap.toFun (p t))
    (hq' : ∀ t, q' t = K.cap.toFun (p' t)) (h : q.Homotopic q') :
    (fromPath (.mk p'))⁻¹ * fromPath (.mk p) ∈ M := by
  refine mem_of_homotopic_refl hM hK (p := p.trans p'.symm) (q := q.trans q'.symm)
    (Path.trans_mem (s := K.curve.rangeᶜ) hp (Path.symm_mem hp')) (fun t => ?_) ?_
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [hq _, hq' _]
  · exact (h.hcomp (Path.Homotopic.refl _)).trans ⟨Path.Homotopy.reflTransSymm q' |>.symm⟩

variable (e : K.Dual)

/-- The arc of a dual circle has a parameter that is the dual circle between its ends. -/
theorem Dual.exists_param : ∃ (s : ℝ) (γ : ℝ → K.base), e.curve s ∈ K.curve.range ∧
    (∀ t, e.curve t ∈ K.curve.range → ∃ m : ℤ, t = s + m) ∧ ContinuousOn γ (Icc 0 1) ∧
      InjOn γ (Icc 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, γ t = K.cap.toFun (e.curve (s + t))) ∧
        γ '' Icc 0 1 = e.arc := by
  obtain ⟨x, hx⟩ := e.crossing
  obtain ⟨s, hs, hs'⟩ := SimpleClosedCurve.exists_param_of_ncard_eq_one (γ := e.curve)
    (δ := K.curve) (by rw [inter_comm, hx, ncard_singleton])
  obtain ⟨a, b, hab, hne, ha, hb⟩ := K.cap.exists_ends e.isTransverse hs
  let f : ℝ → K.base := fun t => K.cap.toFun (e.curve (s + t))
  have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, e.curve (s + t) ∉ K.curve.range := fun t ht h => by
    obtain ⟨m, hm⟩ := hs' _ h
    have hm' : t = m := add_left_cancel hm
    rw [hm'] at ht
    have h1 : (0 : ℤ) < m := by exact_mod_cast ht.1
    have h2 : m < (1 : ℤ) := by exact_mod_cast ht.2
    omega
  have hf : ContinuousOn f (Ioo 0 1) := K.cap.contMDiffOn_toFun.continuousOn.comp
    (e.curve.contMDiff_toFun.continuous.comp (continuous_const_add s)).continuousOn hoff
  have ha' : Tendsto f (𝓝[>] 0) (𝓝 a) := ha.comp (tendsto_nhdsWithin_iff.2
    ⟨((continuous_const_add s).tendsto' 0 s (add_zero s)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => lt_add_of_pos_right s ht⟩)
  have hb' : Tendsto f (𝓝[<] 1) (𝓝 b) := by
    have h := hb.comp (f := fun t : ℝ => s + t - 1) (x := 𝓝[<] 1) (tendsto_nhdsWithin_iff.2
      ⟨((by fun_prop : Continuous fun t : ℝ => s + t - 1).tendsto' 1 s
          (add_sub_cancel_right _ _)).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t (ht : t < 1) => by
          show s + t - 1 < s
          exact sub_lt_iff_lt_add.2 (add_lt_add_of_le_of_lt le_rfl ht)⟩)
    exact h.congr fun t => congrArg K.cap.toFun (e.curve.periodic.sub_eq _)
  have h0 := eq_lim_at_left_extendFrom_Ioo zero_lt_one ha'
  have h1 := eq_lim_at_right_extendFrom_Ioo zero_lt_one hb'
  have h2 : ∀ t ∈ Ioo (0 : ℝ) 1, extendFrom (Ioo 0 1) f t = f t := fun t ht =>
    extendFrom_eq (subset_closure ht) (hf t ht)
  have hc := continuousOn_Icc_extendFrom_Ioo hf ha' hb'
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, extendFrom (Ioo 0 1) f t ∉ K.cap.centres := fun t ht => by
    rw [h2 t ht]
    exact K.cap.mapsTo_toFun (hoff t ht)
  have ha0 : extendFrom (Ioo 0 1) f 0 ∈ K.cap.centres := by rw [h0, hab]; exact .inl rfl
  have hb0 : extendFrom (Ioo 0 1) f 1 ∈ K.cap.centres := by rw [h1, hab]; exact .inr rfl
  have hinj : InjOn (extendFrom (Ioo 0 1) f) (Icc 0 1) := by
    intro t ht t' ht' h
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht' with rfl | rfl | ht'
    · rfl
    · exact absurd (h0.symm.trans (h.trans h1)) hne
    · exact absurd (h ▸ ha0) (hmem t' ht')
    · exact absurd (h0.symm.trans (h.symm.trans h1)) hne
    · rfl
    · exact absurd (h ▸ hb0) (hmem t' ht')
    · exact absurd (h ▸ ha0) (hmem t ht)
    · exact absurd (h ▸ hb0) (hmem t ht)
    · rw [h2 t ht, h2 t' ht'] at h
      obtain ⟨m, hm⟩ := e.curve.injective_mod _ _
        (K.cap.leftInvOn.injOn (hoff t ht) (hoff t' ht') h)
      have h3 : (m : ℝ) < 1 := by linarith [ht.1, ht'.2]
      have h4 : (-1 : ℝ) < m := by linarith [ht.2, ht'.1]
      obtain rfl : m = 0 := by
        have h3' : m < 1 := by exact_mod_cast h3
        have h4' : -1 < m := by exact_mod_cast h4
        omega
      simpa using hm.symm
  have himg : extendFrom (Ioo 0 1) f '' Icc 0 1 = e.arc := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
      · exact .inl ha0
      · exact .inl hb0
      · exact .inr ⟨e.curve (s + t), ⟨⟨_, rfl⟩, hoff t ht⟩, (h2 t ht).symm⟩
    · rintro y (hy | ⟨_, ⟨⟨t, rfl⟩, ht⟩, rfl⟩)
      · rw [hab] at hy
        rcases hy with rfl | rfl
        exacts [⟨0, left_mem_Icc.2 zero_le_one, h0⟩, ⟨1, right_mem_Icc.2 zero_le_one, h1⟩]
      · have hu : e.curve (s + Int.fract (t - s)) = e.curve t := by
          rw [Int.fract, ← add_sub_assoc, add_sub_cancel]
          simpa using e.curve.periodic.sub_int_mul_eq (x := t) ⌊t - s⌋
        have hu0 : Int.fract (t - s) ∈ Ioo (0 : ℝ) 1 :=
          ⟨(Int.fract_nonneg _).lt_of_ne fun h => ht (by
            show e.curve t ∈ _
            rwa [← hu, ← h, add_zero]), Int.fract_lt_one _⟩
        exact ⟨_, Ioo_subset_Icc_self hu0, (h2 _ hu0).trans (congrArg K.cap.toFun hu)⟩
  exact ⟨s, extendFrom (Ioo 0 1) f, hs, hs', hc, hinj, h2, himg⟩

/-- **Loops of the capped surface lift off a dual circle.** Every class of loops of the capped
surface is that of the image of a loop off the circle of the cut and off the dual circle, whose
image misses a given finite set. -/
theorem exists_loop_off (K : Cut F) (e : K.Dual) {S : Set K.base} (hS : S.Finite)
    (hw : K.base.point ∉ S) (x : FundamentalGroup K.base K.base.point) :
    ∃ (p : Path F.point F.point) (q : Path K.base.point K.base.point),
      (∀ t, p t ∉ K.curve.range ∪ e.curve.range) ∧ (∀ t, q t = K.cap.toFun (p t)) ∧
        (∀ t, q t ∉ S) ∧ fromPath (.mk q) = x := by
  induction x using Path.Homotopic.Quotient.ind with | mk q => ?_
  obtain ⟨s, γ, -, -, hc, hi, -, himg⟩ := e.exists_param
  have hX : ∀ x : K.base, ∃ φ : OpenPartialHomeomorph K.base ℂ, x ∈ φ.source := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph, by simp⟩
  obtain ⟨f, hf, -, -, -, hfγ⟩ := Surface.exists_segmentChart hX hc hi isOpen_univ
    (mapsTo_univ _ _)
  set A : Set ℂ := Complex.ofReal '' Icc 0 1
  have hA : f '' A = e.arc := hfγ.trans himg
  have hAcl : IsCompact A := isCompact_Icc.image Complex.continuous_ofReal
  have hAc : IsPathConnected Aᶜ := hAcl.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1
    ⟨⟨Complex.I, fun ⟨r, _, hr⟩ => by simpa using congrArg Complex.im hr⟩,
      Jordan.IsArc.isPreconnected_compl (p := 0) (q := 1) ⟨Complex.ofReal,
        Complex.continuous_ofReal.continuousOn, Complex.ofReal_injective.injOn, rfl, by simp,
        by simp⟩⟩
  have harc : IsClosed e.arc := hA ▸ (hAcl.image hf.continuous).isClosed
  have hoff : ∀ y ∉ e.arc, y ∉ K.cap.centres ∧ K.cap.invFun y ∉ K.curve.range ∪ e.curve.range := by
    intro y hy
    have hyc : y ∉ K.cap.centres := fun h => hy (.inl h)
    have hi := K.cap.mapsTo_invFun hyc
    exact ⟨hyc, fun h => h.elim hi fun h => hy (.inr ⟨_, ⟨h, hi⟩, K.cap.rightInvOn hyc⟩)⟩
  have hwe : K.base.point ∉ e.arc := by
    rintro (h | ⟨x, ⟨hx, hxK⟩, h⟩)
    · exact K.cap.mapsTo_toFun K.notMem h
    · exact e.notMem (K.cap.leftInvOn.injOn hxK K.notMem h ▸ hx)
  have hcov : ∀ y, y ∈ e.arcᶜ ∨ ∃ _ : Unit, y ∈ Set.range f := fun y => by
    by_cases hy : y ∈ e.arc
    · exact .inr ⟨(), image_subset_range f A (hA ▸ hy)⟩
    · exact .inl hy
  have hfs : IsSimplyConnected (Set.range f) := by
    rw [← image_univ, hf.isEmbedding.isSimplyConnected_image]
    have := (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace ⟨0, trivial⟩
    exact inferInstanceAs (SimplyConnectedSpace (univ : Set ℂ))
  have hfc : IsPathConnected (e.arcᶜ ∩ Set.range f) := by
    rw [← hA, inter_comm, ← sdiff_eq, ← image_compl_eq_range_sdiff_image hf.injective]
    exact hAc.image hf.continuous
  obtain ⟨q', hq', hqq'⟩ := exists_homotopic_forall_mem (J := Unit) (A := e.arcᶜ)
    (B := fun _ => Set.range f) harc.isOpen_compl (fun _ => hf.isOpen_range)
    (fun i j h => absurd rfl h) hcov (fun _ => hfs) (fun _ => hfc) hwe hwe q
  -- off the finite set
  obtain ⟨g, hg⟩ := surjective_map_inclusion_compl_finite (U := e.arcᶜ \ S) (U₁ := e.arcᶜ)
    sdiff_subset harc.isOpen_compl (hS.subset fun y hy => by_contra fun h => hy.2 ⟨hy.1, h⟩)
    ⟨K.base.point, hwe, hw⟩ (fromPath (.mk (q'.subtypeMk hq')))
  induction g using Path.Homotopic.Quotient.ind with | mk r => ?_
  have hrq := (Path.Homotopic.Quotient.eq.1 hg).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(e.arcᶜ), K.base))
  obtain ⟨p, hp⟩ := K.exists_preimage (r.map continuous_subtype_val) fun t => (hoff _ (r t).2.1).1
  have hwp : F.point = K.cap.invFun K.base.point := (K.cap.leftInvOn K.notMem).symm
  refine ⟨p.cast hwp hwp, r.map continuous_subtype_val, fun t => ?_, fun t => ?_,
    fun t => (r t).2.2, Path.Homotopic.Quotient.eq.2 (hrq.trans hqq'.symm)⟩
  · rw [Path.cast_coe, hp]
    exact (hoff _ (r t).2.1).2
  · rw [Path.cast_coe, hp]
    exact (K.cap.rightInvOn (hoff _ (r t).2.1).1).symm

end Cut

/-- A path with ends in an open set has the value of a path in the set, if this is so for the paths
in a second open set that covers the space with the first one. -/
theorem _root_.PathTransport.exists_forall_mem {X G : Type*} [TopologicalSpace X] [Group G]
    (τ : PathTransport X G) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (h : ∀ {a b : X} (r : Path a b), a ∈ U → b ∈ U → (∀ t, r t ∈ V) →
      ∃ r' : Path a b, (∀ t, r' t ∈ U) ∧ τ.toFun r' = τ.toFun r)
    {a b : X} (p : Path a b) (ha : a ∈ U) (hb : b ∈ U) :
    ∃ p' : Path a b, (∀ t, p' t ∈ U) ∧ τ.toFun p' = τ.toFun p := by
  -- paths in one of the two sets
  have h' : ∀ {a b : X} (r : Path a b), a ∈ U → b ∈ U → (∀ t, r t ∈ U) ∨ (∀ t, r t ∈ V) →
      ∃ r' : Path a b, (∀ t, r' t ∈ U) ∧ τ.toFun r' = τ.toFun r := fun r ha hb hr =>
    hr.elim (fun hr => ⟨r, hr, rfl⟩) (h r ha hb)
  obtain ⟨t, ht0, htmono, ⟨n, hn⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i : Bool => p ⁻¹' cond i U V)
      (fun i => by cases i; exacts [hV.preimage p.continuous, hU.preimage p.continuous])
      fun s _ => by
        rcases hUV.symm ▸ mem_univ (p s) with hs | hs
        exacts [mem_iUnion.2 ⟨true, hs⟩, mem_iUnion.2 ⟨false, hs⟩]
  have key : ∀ m (y : X) (r : Path (p (t m)) y), y ∈ U → (∀ s, r s ∈ U) ∨ (∀ s, r s ∈ V) →
      ∃ p' : Path (p (t 0)) y, (∀ t, p' t ∈ U) ∧
        τ.toFun p' = τ.toFun (p.subpath (t 0) (t m)) * τ.toFun r := by
    intro m
    induction m with
    | zero =>
      intro y r hy hr
      obtain ⟨r', h1, h2⟩ := h' r (by rw [ht0, p.source]; exact ha) hy hr
      exact ⟨r', h1, by rw [h2, Path.subpath_self, τ.map_refl, one_mul]⟩
    | succ m ih =>
      intro y r hy hr
      obtain ⟨i, hi⟩ := ht m
      have hs : ∀ s, p.subpath (t m) (t (m + 1)) s ∈ cond i U V := fun s => by
        have hmem := mem_range_self (f := p.subpath (t m) (t (m + 1))) s
        rw [Path.range_subpath_of_le p _ _ (htmono (Nat.le_succ m))] at hmem
        obtain ⟨u, hu, hus⟩ := hmem
        exact hus ▸ hi hu
      have h0 : p (t m) ∈ cond i U V := by simpa using hs 0
      have h1 : p (t (m + 1)) ∈ cond i U V := by simpa using hs 1
      rw [← τ.map_subpath_mul p (t 0) (t m) (t (m + 1))]
      cases i with
      | true =>
        obtain ⟨q, hq, hqτ⟩ := ih _ (Path.refl _) h0 (.inl fun _ => h0)
        obtain ⟨r', hr', hr'τ⟩ := h' r h1 hy hr
        exact ⟨(q.trans (p.subpath (t m) (t (m + 1)))).trans r',
          Path.trans_mem (Path.trans_mem hq hs) hr', by
            rw [τ.map_trans, τ.map_trans, hqτ, hr'τ, τ.map_refl, mul_one]⟩
      | false =>
        rcases hr with hr | hr
        · obtain ⟨q, hq, hqτ⟩ := ih _ (p.subpath (t m) (t (m + 1))) (by simpa using hr 0) (.inr hs)
          exact ⟨q.trans r, Path.trans_mem hq hr, by rw [τ.map_trans, hqτ]⟩
        · obtain ⟨q, hq, hqτ⟩ := ih _ ((p.subpath (t m) (t (m + 1))).trans r) hy
            (.inr (Path.trans_mem hs hr))
          exact ⟨q, hq, by rw [hqτ, τ.map_trans, mul_assoc]⟩
  have hn' : p (t n) ∈ U := by rw [hn n le_rfl, p.target]; exact hb
  obtain ⟨q, hq, hqτ⟩ := key n _ (Path.refl _) hn' (.inl fun _ => hn')
  refine ⟨q.cast (by rw [ht0, p.source]) (by rw [hn n le_rfl, p.target]), hq, ?_⟩
  rw [τ.map_cast, hqτ, τ.map_refl, mul_one, ht0, hn n le_rfl, Path.subpath_zero_one, τ.map_cast]

namespace Cut

variable {K : Cut F} (e : K.Dual)

/-- When the circle of a cut and a dual circle bound, every loop is congruent to one off the
circle. -/
theorem Dual.exists_loop_off_curve (hM : M.Normal) (hK : M.Bounds K.curve) (he : M.Bounds e.curve)
    (l : Path F.point F.point) : ∃ p : Path F.point F.point, (∀ t, p t ∉ K.curve.range) ∧
      (fromPath (.mk p))⁻¹ * fromPath (.mk l) ∈ M := by
  obtain ⟨τ, hτ, hτM⟩ := M.exists_transport
  have hband := K.cap.isAnnularBand_band
  obtain ⟨c⟩ := e.curve.nonempty_cutAndCap
  -- the two sides of the circle
  let H : Bool → Set F := fun i => K.cap.band '' {q | 0 < coreSide i * q.2}
  have hHc : ∀ i, IsPathConnected (H i) := fun i =>
    ((convex_halfSpace_gt (f := fun q : ℝ × ℝ => coreSide i * q.2)
      ⟨fun x y => mul_add _ _ _, fun r x => mul_left_comm _ _ _⟩ 0).isPathConnected
        ⟨(0, coreSide i), by cases i <;> simp [coreSide]⟩).image hband.contMDiff.continuous
  have hHb : ∀ i, H i ⊆ Set.range K.cap.band := fun i => image_subset_range _ _
  have hHK : ∀ i, H i ⊆ K.curve.rangeᶜ := by
    rintro i _ ⟨q, hq : 0 < coreSide i * q.2, rfl⟩
    exact hband.image_prod_subset_compl K.cap.band_core (S := {0}ᶜ) (fun h => h rfl)
      ⟨q, ⟨mem_univ _, fun h0 : q.2 = 0 => by simp [h0] at hq⟩, rfl⟩
  have hside : ∀ y ∈ Set.range K.cap.band, y ∉ K.curve.range → ∃ i, y ∈ H i := by
    rintro _ ⟨q, rfl⟩ hq
    rcases lt_trichotomy q.2 0 with h | h | h
    · exact ⟨false, q, by simpa [coreSide] using h, rfl⟩
    · exact absurd ⟨q.1, (K.cap.band_core q.1).symm.trans (by rw [← h])⟩ hq
    · exact ⟨true, q, by simpa [coreSide] using h, rfl⟩
  have hsymm : ∀ {a b : F} (r : Path a b), τ.toFun r.symm = (τ.toFun r)⁻¹ := fun r => by
    rw [← one_mul (τ.toFun r.symm), ← inv_mul_cancel (τ.toFun r), mul_assoc, ← τ.map_trans,
      τ.map_homotopic ⟨(Path.Homotopy.reflTransSymm r).symm⟩, τ.map_refl, mul_one]
  have hcomp : ∀ {a b : F} (r r' : Path a b), (∀ t, r t ∈ Set.range K.cap.band) →
      (∀ t, r' t ∈ Set.range K.cap.band) → τ.toFun r = τ.toFun r' := fun r r' hr hr' => by
    have h := hτ K.curve K.cap hK (r.trans r'.symm) (Path.trans_mem hr (Path.symm_mem hr'))
    rwa [τ.map_trans, hsymm, mul_inv_eq_one] at h
  have hthree : ∀ {S : Set F} {a b c d : F} {p : Path a b} {q : Path b c} {r : Path c d},
      (∀ t, p t ∈ S) → (∀ t, q t ∈ S) → (∀ t, r t ∈ S) → ∀ t, ((p.trans q).trans r) t ∈ S :=
    fun hp hq hr => Path.trans_mem (Path.trans_mem hp hq) hr
  -- the dual circle joins them
  have hdual : ∃ (i : Bool) (x y : F) (α : Path x y) (β : Path y x), x ∈ H i ∧ y ∈ H !i ∧
      (∀ t, α t ∈ K.curve.rangeᶜ) ∧ (∀ t, β t ∈ Set.range K.cap.band) ∧
        τ.toFun α = (τ.toFun β)⁻¹ := by
    obtain ⟨s, -, hs, hs', -⟩ := e.exists_param
    have hr : (hband.parallel 0).range = K.curve.range :=
      congrArg Set.range (funext K.cap.band_core)
    have ht : (hband.parallel 0).IsTransverse e.curve := by
      have h := e.isTransverse
      unfold SimpleClosedCurve.IsTransverse SimpleClosedCurve.velocity at h ⊢
      rwa [show (hband.parallel 0).toFun = K.curve.toFun from funext K.cap.band_core]
    obtain ⟨i, hi, hi'⟩ := hband.exists_side_of_transverse ht (hr ▸ hs)
    have hH : ∀ {j y}, y ∈ Set.range K.cap.band ∧ 0 < coreSide j * bandHeight K.cap.band y →
        y ∈ H j := by
      rintro j _ ⟨⟨q, rfl⟩, hq⟩
      rw [hband.bandHeight_apply] at hq
      exact ⟨q, hq, rfl⟩
    obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset
      (show s < s + 1 / 2 from lt_add_of_pos_right _ (by norm_num))).1 hi
    obtain ⟨v, hv, hv'⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset
      (show s - 1 / 2 < s from sub_lt_self _ (by norm_num))).1 hi'
    have hx : (s + u) / 2 ∈ Ioo s u := ⟨left_lt_add_div_two.2 hu.1, add_div_two_lt_right.2 hu.1⟩
    have hy : (v + s) / 2 ∈ Ioo v s := ⟨left_lt_add_div_two.2 hv.2, add_div_two_lt_right.2 hv.2⟩
    have hec : Continuous e.curve := e.curve.contMDiff_toFun.continuous
    have hpath : ∀ {a b : ℝ}, a ≤ b → ∃ r : Path (e.curve a) (e.curve b),
        ∀ t, ∃ x ∈ Icc a b, e.curve x = r t := fun {a b} hab =>
      ⟨_, ((((convex_Icc a b).isPathConnected (nonempty_Icc.2 hab)).image hec).joinedIn _
        ⟨a, left_mem_Icc.2 hab, rfl⟩ _ ⟨b, right_mem_Icc.2 hab, rfl⟩).somePath_mem⟩
    obtain ⟨α, hα⟩ := hpath (show (s + u) / 2 ≤ (v + s) / 2 + 1 by linarith [hu.2, hv.1])
    obtain ⟨β, hβ⟩ := hpath (show (v + s) / 2 ≤ (s + u) / 2 from div_le_div_of_nonneg_right
        (add_le_add hv.2.le hu.1.le) zero_le_two)
    have hper : e.curve ((v + s) / 2) = e.curve ((v + s) / 2 + 1) := (e.curve.periodic _).symm
    refine ⟨i, _, _, α.cast rfl hper, β, hH (hu' hx), hH (hv' hy), fun t ht => ?_, fun t => ?_, ?_⟩
    · obtain ⟨x, hx', hxt⟩ := hα t
      obtain ⟨m, rfl⟩ := hs' x (by rw [hxt]; exact ht)
      have h1 : (0 : ℤ) < m := by exact_mod_cast (by linarith [hx'.1, hx.1] : (0 : ℝ) < m)
      have h2 : m < (1 : ℤ) := by exact_mod_cast (by linarith [hx'.2, hy.2] : (m : ℝ) < 1)
      omega
    · obtain ⟨x, hx', hxt⟩ := hβ t
      rw [← hxt]
      rcases lt_trichotomy x s with h | rfl | h
      · exact (hv' ⟨hy.1.trans_le hx'.1, h⟩).1
      · obtain ⟨r, hr⟩ := hs
        exact ⟨(r, 0), (K.cap.band_core r).trans hr⟩
      · exact (hu' ⟨h, hx'.2.trans_lt hx.2⟩).1
    · refine eq_inv_of_mul_eq_one_left ((τ.map_trans _ _).symm.trans
        (hτ e.curve c he _ (Path.trans_mem (fun t => ?_) fun t => ?_)))
      · obtain ⟨x, -, hx⟩ := hα t
        exact ⟨(x, 0), (c.band_core x).trans hx⟩
      · obtain ⟨x, -, hx⟩ := hβ t
        exact ⟨(x, 0), (c.band_core x).trans hx⟩
  obtain ⟨i, x, y, α, β, hx, hy, hα, hβ, hαβ⟩ := hdual
  have hlocal : ∀ {a b : F} (r : Path a b), a ∉ K.curve.range → b ∉ K.curve.range →
      (∀ t, r t ∈ Set.range K.cap.band) →
        ∃ r' : Path a b, (∀ t, r' t ∉ K.curve.range) ∧ τ.toFun r' = τ.toFun r := by
    intro a b r ha hb hr
    obtain ⟨j, hj⟩ := hside a (by simpa using hr 0) ha
    obtain ⟨k, hk⟩ := hside b (by simpa using hr 1) hb
    have hjoin : ∀ {j} {a b : F}, a ∈ H j → b ∈ H j → ∃ r : Path a b, ∀ t, r t ∈ H j :=
      fun {j a b} ha hb => ⟨_, ((hHc j).joinedIn a ha b hb).somePath_mem⟩
    obtain rfl | hne := eq_or_ne j k
    · obtain ⟨r', hr'⟩ := hjoin hj hk
      exact ⟨r', fun t => hHK _ (hr' t), hcomp _ _ (fun t => hHb _ (hr' t)) hr⟩
    obtain rfl | hne' := eq_or_ne j i
    · obtain rfl : k = !j := Bool.eq_not.2 hne.symm
      obtain ⟨d, hd⟩ := hjoin hj hx
      obtain ⟨d', hd'⟩ := hjoin hy hk
      refine ⟨(d.trans α).trans d', hthree (fun t => hHK _ (hd t)) hα fun t => hHK _ (hd' t), ?_⟩
      rw [← hcomp ((d.trans β.symm).trans d') r (hthree (fun t => hHb _ (hd t))
        (Path.symm_mem hβ) fun t => hHb _ (hd' t)) hr, τ.map_trans, τ.map_trans, hαβ, τ.map_trans,
        τ.map_trans, hsymm]
    · obtain rfl : j = !i := Bool.eq_not.2 hne'
      obtain rfl : k = i := (Bool.eq_not.2 hne.symm).trans (Bool.not_not i)
      obtain ⟨d, hd⟩ := hjoin hj hy
      obtain ⟨d', hd'⟩ := hjoin hx hk
      refine ⟨(d.trans α.symm).trans d', hthree (fun t => hHK _ (hd t)) (Path.symm_mem hα)
        fun t => hHK _ (hd' t), ?_⟩
      rw [← hcomp ((d.trans β).trans d') r (hthree (fun t => hHb _ (hd t)) hβ
        fun t => hHb _ (hd' t)) hr, τ.map_trans, τ.map_trans, hsymm, hαβ,
        inv_inv, τ.map_trans, τ.map_trans]
  obtain ⟨p, hp, hpτ⟩ := τ.exists_forall_mem (U := K.curve.rangeᶜ) (V := Set.range K.cap.band)
    K.curve.isCompact_range.isClosed.isOpen_compl hband.isOpen_range
    (eq_univ_of_forall fun y => or_iff_not_imp_left.2 fun hy => by
      obtain ⟨t, rfl⟩ := not_not.1 hy
      exact ⟨(t, 0), K.cap.band_core t⟩)
    (fun r ha hb hr => hlocal r ha hb hr) l K.notMem K.notMem
  exact ⟨p, hp, hτM _ (by rw [τ.map_trans, hsymm, hpτ, mul_inv_cancel])⟩

/-- **Loops off a circle and a dual circle.** When the circle of a cut and a dual circle bound,
every class of loops is congruent to that of a loop off both circles. -/
theorem exists_mul_inv_mem (K : Cut F) (e : K.Dual) (hM : M.Normal) (hc : M.Bounds K.curve)
    (he : M.Bounds e.curve) (x : FundamentalGroup F F.point) : ∃ p : Path F.point F.point,
      (∀ t, p t ∉ K.curve.range ∪ e.curve.range) ∧ x * (fromPath (.mk p))⁻¹ ∈ M := by
  induction x using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨p, hp, hpl⟩ := e.exists_loop_off_curve hM hc he l
  obtain ⟨q, hq⟩ := K.exists_image p hp
  obtain ⟨p', q', hp', hq', -, h⟩ := K.exists_loop_off e finite_empty (notMem_empty _)
    (fromPath (.mk q))
  refine ⟨p', hp', hM.mem_comm ?_⟩
  have := M.mul_mem (mem_of_homotopic hM hc hp (fun t h => hp' t (.inl h)) hq hq'
    (Path.Homotopic.Quotient.eq.1 h.symm)) hpl
  rwa [mul_assoc, mul_inv_cancel_left] at this

end Cut

end FurtherProofs.FloerNaturality

end
