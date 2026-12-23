/-
Tubes that differ by a push across one handle have a common 2-handlebody.
-/
import Canon.Kirby.TwoHandlebody
import Canon.Lemmas.Kirby.SlideHandlebody.PushedTrace
import Canon.Lemmas.Kirby.TwoHandlebodyTransfer

/-!
# The handlebody of a pushed tube

If the tube `T'` is the tube `T` pushed across the `j`-th handle, the rounded trace of `T'` is a
2-handlebody of both: the maps of the pieces of `T` are those of `T'` after the push, which is a
diffeomorphism of the handle with its collar.

## Main definitions

* `Kirby.SlideHandlebody.pushedBall`, `Kirby.SlideHandlebody.pushedHandle`: the maps of the pieces.

## Main results

* `Kirby.SlideHandlebody.exists_common_twoHandlebodyData`: the common 2-handlebody.
-/

open Set Metric Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

/-- Composition with a map that is smooth at the point, has bijective differential there and maps
the set into the domain near it keeps being a local diffeomorphism up to the boundary. -/
theorem IsLocalDiffeomorphWithinAt.comp_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {W : Type*}
    [TopologicalSpace W] [ChartedSpace H W] {V V' : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {g : V → W} {t : Set V}
    {s : Set V'} {F : V' → V} {f : V' → W} {q : V'}
    (hg : IsLocalDiffeomorphWithinAt J g t (F q)) (hF : ContDiffAt ℝ ∞ F q)
    (hb : Bijective (fderiv ℝ F q)) (hs : F ⁻¹' t ∈ 𝓝[s] q) (hf : f =ᶠ[𝓝[s] q] g ∘ F)
    (hfq : f q = g (F q)) : IsLocalDiffeomorphWithinAt J f s q := by
  obtain ⟨hsm, A, hA, hAb⟩ := hg
  have hm : MapsTo F (s ∩ F ⁻¹' t) t := fun x hx => hx.2
  have hu : s ∩ F ⁻¹' t ∈ 𝓝[s] q := inter_mem self_mem_nhdsWithin hs
  refine ⟨((hsm.comp q hF.contMDiffAt.contMDiffWithinAt hm).mono_of_mem_nhdsWithin
      hu).congr_of_eventuallyEq hf hfq, A ∘L fderiv ℝ F q, ?_, hAb.comp hb⟩
  have h2 := (hA.comp q
    ((hF.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt) hm)
  exact (h2.mono_of_mem_nhdsWithin hu).congr_of_eventuallyEq hf hfq

/-- The inverse of the collar map on the shell has injective differential. -/
theorem injective_fderiv_invFunOn_collarMap {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube K) (i : Fin n)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ collarMap T i '' shell) :
    Injective (fderiv ℝ (invFunOn (collarMap T i) shell) p) := by
  obtain ⟨q, hq, rfl⟩ := hp
  set τ := invFunOn (collarMap T i) shell with hτ
  have hτq : τ (collarMap T i q) = q := invFunOn_collarMap T i hq
  have hid : collarMap T i ∘ τ =ᶠ[𝓝 (collarMap T i q)] id := by
    filter_upwards [(isOpen_image_collarMap T i).mem_nhds (mem_image_of_mem _ hq)] with y hy
      using invFunOn_eq hy
  have hf := ((contDiffAt_collarMap T i (ne_zero_of_mem_shell hq)).differentiableAt
    (by simp)).hasFDerivAt
  rw [← hτq] at hf
  have he := ((hf.comp _ (((contDiffAt_invFunOn_collarMap T i (mem_image_of_mem _ hq))
    ).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
    hid.symm).unique (hasFDerivAt_id _)
  intro v w hvw
  rw [← ContinuousLinearMap.id_apply (R₁ := ℝ) v, ← ContinuousLinearMap.id_apply (R₁ := ℝ) w, ← he]
  exact congrArg (fderiv ℝ (collarMap T i) (τ (collarMap T i q))) hvw

namespace SlideHandlebody

open HandleRounding

variable {n : ℕ} [NeZero n] {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {C : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {I : DiscIsotopy} {S : Knot.Tube C} {j : Fin n} {T : Knot.Tube K} {T' : Knot.Tube K'}

open Classical in
/-- The map of the ball: the push in the collar of `S`, the map of the ball of `T'` elsewhere. -/
def pushedBall (I : DiscIsotopy) (S : Knot.Tube C) (j : Fin n) (T' : Knot.Tube K')
    (p : EuclideanSpace ℝ (Fin 4)) : (roundedGluing T').Space :=
  if p ∈ collarMap S 0 '' shell then
    cornerMap S j T' (I.push (roundCorner (invFunOn (collarMap S 0) shell p)))
  else roundedBall T' p

/-- The maps of the handles: the push on the `j`-th one, those of `T'` on the others. -/
def pushedHandle (I : DiscIsotopy) (S : Knot.Tube C) (j : Fin n) (T' : Knot.Tube K') (k : Fin n)
    (q : ℂ × ℂ) : (roundedGluing T').Space :=
  if k = j then cornerMap S j T' (I.push (roundCorner q)) else roundedHandle T' k q

/-- On the collar the map of the ball is the push. -/
theorem pushedBall_collarMap (I : DiscIsotopy) (S : Knot.Tube C) (j : Fin n) (T' : Knot.Tube K')
    {q : ℂ × ℂ} (hq : q ∈ shell) :
    pushedBall I S j T' (collarMap S 0 q) = cornerMap S j T' (I.push (roundCorner q)) := by
  rw [pushedBall, if_pos (mem_image_of_mem _ hq), invFunOn_collarMap S 0 hq]

/-- The part of the ball that the push moves. -/
def movedSet (I : DiscIsotopy) (S : Knot.Tube C) : Set (EuclideanSpace ℝ (Fin 4)) :=
  collarMap S 0 '' {q | 1 ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 6 / 5 ∧ roundCorner q ∈ I.pushSupport}

omit [NeZero n] in
/-- The moved part of the ball is compact. -/
theorem isCompact_movedSet : IsCompact (movedSet I S) := by
  obtain ⟨R, hR⟩ := I.isCompact_pushSupport.1.isBounded.exists_norm_le
  have hsub : {q : ℂ × ℂ | 1 ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 6 / 5 ∧ roundCorner q ∈ I.pushSupport} ⊆
      closedBall (0 : ℂ) (6 / 5) ×ˢ closedBall (0 : ℂ) (R + 1) := by
    rintro q ⟨-, h2, h3⟩
    refine ⟨mem_closedBall_zero_iff.2 h2, mem_closedBall_zero_iff.2 ?_⟩
    linarith [(norm_snd_le (roundCorner q)).trans (hR _ h3), norm_roundCorner_snd q, push_le q]
  refine (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset ?_
    hsub).image_of_continuousOn fun q hq => (contDiffAt_collarMap S 0
      (norm_ne_zero_iff.1 (by linarith [hq.1]))).continuousAt.continuousWithinAt
  exact (isClosed_le continuous_const continuous_fst.norm).inter
    ((isClosed_le continuous_fst.norm continuous_const).inter
      (I.isCompact_pushSupport.1.isClosed.preimage continuous_roundCorner))

/-- Off the moved part the map of the ball is that of `T'`. -/
theorem pushedBall_eq_roundedBall (h : IsPushed I S j T T') {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (hm : p ∉ movedSet I S) :
    pushedBall I S j T' p = roundedBall T' p := by
  by_cases hi : p ∈ collarMap S 0 '' shell
  · obtain ⟨q, hq, rfl⟩ := hi
    have hx := one_le_of_collarMap_mem S 0 hq hp
    have hs : roundCorner q ∉ I.pushSupport := fun hs => hm (mem_image_of_mem _
      ⟨hx, by linarith [(I.bounds_of_mem_pushSupport hs).2, norm_roundCorner_fst q,
        push_nonneg q], hs⟩)
    rw [pushedBall_collarMap I S j T' hq, I.push_eq_self hs,
      ← roundedTraceMap_cornerPoint h ⟨q, hq.2, Or.inl hx⟩,
      cornerPoint_of_one_le S j T' (p := ⟨_, hp⟩) hx rfl]
    rfl
  · rw [pushedBall, if_neg hi]

/-- In the trace the maps of the ball are read through the map of the traces. -/
theorem roundedTraceMap_ballMove (h : IsPushed I S j T T')
    (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    roundedTraceMap T' (ballMove I S j T' p) = pushedBall I S j T' p := by
  by_cases hp : ∃ q : cornerSet, 1 ≤ ‖(q : ℂ × ℂ).1‖ ∧
      collarMap S 0 q = (p : EuclideanSpace ℝ (Fin 4))
  · obtain ⟨q, hq, e⟩ := hp
    rw [ballMove_of_eq I S j T' hq e, roundedTraceMap_cornerPoint h, roundCorner_conjPush, ← e,
      pushedBall_collarMap I S j T' (mem_shell_of_mem_cornerSet q.2 hq)]
  · rw [ballMove, dif_neg hp, pushedBall, if_neg]
    · rfl
    · rintro ⟨q, hq, e⟩
      have hx := one_le_of_collarMap_mem S 0 hq (e ▸ p.2)
      exact hp ⟨⟨q, hq.2, Or.inl hx⟩, hx, e⟩

/-- In the trace the maps of the handles are read through the map of the traces. -/
theorem roundedTraceMap_handleMove (h : IsPushed I S j T T') (k : Fin n)
    (r : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    roundedTraceMap T' (handleMove I S j T' (k, r)) =
      pushedHandle I S j T' k ((r.1 : ℂ), (r.2 : ℂ)) := by
  rw [handleMove, pushedHandle]
  split_ifs with hk
  · rw [roundedTraceMap_cornerPoint h, roundCorner_conjPush]
    rfl
  · rfl

/-- Shell points of the closed ball round and push into the region. -/
theorem push_roundCorner_mem_region {q : ℂ × ℂ} (hq : q ∈ shell)
    (hp : collarMap S 0 q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    I.push (roundCorner q) ∈ region :=
  I.push_mem_region (roundCorner_mem_region_of_mem_shell hq (one_le_of_collarMap_mem S 0 hq hp))

/-- The map of the ball is continuous on the closed ball. -/
theorem continuousOn_pushedBall (h : IsPushed I S j T T') :
    ContinuousOn (pushedBall I S j T') (closedBall 0 1) := by
  intro p hp
  by_cases hi : p ∈ collarMap S 0 '' shell
  · set τ := invFunOn (collarMap S 0) shell with hτ
    have hev : ∀ᶠ x in 𝓝[closedBall 0 1] p, x ∈ collarMap S 0 '' shell ∧ x ∈ closedBall 0 1 :=
      inter_mem (nhdsWithin_le_nhds ((isOpen_image_collarMap S 0).mem_nhds hi)) self_mem_nhdsWithin
    have hmem : ∀ x, x ∈ collarMap S 0 '' shell ∧ x ∈ closedBall 0 1 →
        I.push (roundCorner (τ x)) ∈ region := by
      rintro _ ⟨⟨q, hq, rfl⟩, hx⟩
      rw [hτ, invFunOn_collarMap S 0 hq]
      exact push_roundCorner_mem_region hq hx
    refine ContinuousWithinAt.congr_of_eventuallyEq
      (f := fun x => cornerMap S j T' (I.push (roundCorner (τ x)))) ?_
      (hev.mono fun x hx => if_pos hx.1) (if_pos hi)
    refine ((continuousOn_cornerMap h) _ (hmem p ⟨hi, hp⟩)).comp_of_preimage_mem_nhdsWithin
      (f := fun x => I.push (roundCorner (τ x))) (I.contDiff_push.continuous.continuousAt.comp (continuous_roundCorner.continuousAt.comp
        (contDiffAt_invFunOn_collarMap S 0 hi).continuousAt)).continuousWithinAt ?_
    exact hev.mono hmem
  · have hm : p ∉ movedSet I S := fun hm => hi (by
      obtain ⟨q, ⟨h1, h2, -⟩, rfl⟩ := hm
      exact mem_image_of_mem _ ⟨by linarith, by linarith⟩)
    have hev : ∀ᶠ x in 𝓝[closedBall 0 1] p, x ∈ closedBall 0 1 ∧ x ∉ movedSet I S :=
      inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isCompact_movedSet.isClosed.isOpen_compl.mem_nhds hm))
    exact ((continuousOn_roundedBall T') p hp).congr_of_eventuallyEq
      (hev.mono fun x hx => pushedBall_eq_roundedBall h hx.1 hx.2)
      (pushedBall_eq_roundedBall h hp hm)

/-- The maps of the handles are continuous on the bidisc. -/
theorem continuousOn_pushedHandle (h : IsPushed I S j T T') (k : Fin n) :
    ContinuousOn (pushedHandle I S j T' k) (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  rcases eq_or_ne k j with rfl | hk
  · have e : pushedHandle I S k T' k = fun q => cornerMap S k T' (I.push (roundCorner q)) :=
      funext fun q => if_pos rfl
    rw [e]
    exact (continuousOn_cornerMap h).comp
      (I.contDiff_push.continuous.comp continuous_roundCorner).continuousOn fun q hq =>
        I.push_mem_region (roundCorner_mem_region_of_mem_bidisc (mem_closedBall_zero_iff.1 hq.1)
          (mem_closedBall_zero_iff.1 hq.2))
  · have e : pushedHandle I S j T' k = roundedHandle T' k := funext fun q => if_neg hk
    rw [e]
    exact continuousOn_roundedHandle T' k

/-- The identification of the trace of `T` with the rounded trace of `T'`. -/
def pushedEquiv (h : IsPushed I S j T T') :
    Trace (attachingMap T) ≃ (roundedGluing T').Space :=
  (traceEquiv h).trans (roundedTraceHomeomorph T').toEquiv

/-- The identification is continuous. -/
theorem continuous_pushedEquiv (h : IsPushed I S j T T') : Continuous (pushedEquiv h) := by
  refine (Trace.isQuotientMap_mk (attachingMap T)).continuous_iff.2 ?_
  have e : (pushedEquiv h ∘ Trace.mk (attachingMap T)) =
      Sum.elim (fun p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 => pushedBall I S j T' p)
        (fun x : Fin n × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
          pushedHandle I S j T' x.1 ((x.2.1 : ℂ), (x.2.2 : ℂ))) := by
    funext x
    rcases x with p | ⟨k, r⟩
    · exact roundedTraceMap_ballMove h p
    · exact roundedTraceMap_handleMove h k r
  rw [e]
  refine Continuous.sumElim ?_ ?_
  · exact (continuousOn_pushedBall h).comp_continuous continuous_subtype_val fun p => p.2
  · exact continuous_prod_of_discrete_left.2 fun k => (continuousOn_pushedHandle h k).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun q => ⟨q.1.2, q.2.2⟩

/-! ### Smoothness -/

/-- Smooth maps into the region, read by the corner map, are local diffeomorphisms if far out they
avoid the corners of `T'`. -/
theorem isLocalDiffeomorphWithinAt_cornerMap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V = 4) (h : IsPushed I S j T T')
    {f : V → (roundedGluing T').Space} {F : V → ℂ × ℂ} {s : Set V} {q : V}
    (hs : UniqueDiffWithinAt ℝ s q) (hq : q ∈ s)
    (hf : f =ᶠ[𝓝[s] q] fun x => cornerMap S j T' (F x)) (hF : ContDiffAt ℝ ∞ F q)
    (hFb : Injective (fderiv ℝ F q)) (hmem : ∀ᶠ x in 𝓝[s] q, F x ∈ region)
    (htor : 23 / 20 ≤ ‖(F q).2‖ →
      collarMap S 0 (F q) ∉ ⋃ i, Subtype.val '' T'.boundaryTorus i) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) f s q := by
  have hfq := hf.eq_of_nhdsWithin hq
  have hFq : F q ∈ region := hmem.self_of_nhdsWithin hq
  have hcy : ContinuousAt (fun x => ‖(F x).2‖) q := hF.continuousAt.snd.norm
  rcases lt_or_ge ‖(F q).2‖ (23 / 20) with hy | hy
  · refine isLocalDiffeomorphWithinAt_of_factor exists_domainChart hV
      (isLocalDiffeomorphAt_inl_roundedGluing T' j) (G := fun x => toRegion (F x)) (F := F) hs ?_
      (hfq.trans (if_pos hy)) (hmem.mono fun x hx => val_toRegion hx) (val_toRegion hFq) hF hFb
    filter_upwards [hf, nhdsWithin_le_nhds (hcy.eventually_lt continuousAt_const hy)] with x hx hx'
    exact hx.trans (if_pos hx')
  · have hy' : 11 / 10 < ‖(F q).2‖ := by linarith
    obtain ⟨hsh, hb⟩ := collarMap_mem_closedBall S hFq hy'
    have hev : ∀ᶠ x in 𝓝[s] q, F x ∈ region ∧ 11 / 10 < ‖(F x).2‖ :=
      hmem.and (nhdsWithin_le_nhds (continuousAt_const.eventually_lt hcy hy'))
    have hc := contDiffAt_collarMap S 0 (ne_zero_of_mem_shell hsh)
    refine (isLocalDiffeomorphWithinAt_roundedBall T' hb (htor hy)).comp_contDiffAt
      (F := fun x => collarMap S 0 (F x)) (hc.comp q hF) ?_
      (hev.mono fun x hx => (collarMap_mem_closedBall S hx.1 hx.2).2) ?_
      (hfq.trans (cornerMap_of_lt h hFq hy'))
    · show Bijective (fderiv ℝ (collarMap S 0 ∘ F) q)
      rw [fderiv_comp q (hc.differentiableAt (by simp)) (hF.differentiableAt (by simp))]
      exact (bijective_fderiv_collarMap S 0 (ne_zero_of_mem_shell hsh) (by linarith [hsh.2])).comp
        ⟨hFb, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (fderiv ℝ F q).toLinearMap)
          (by rw [hV, finrank_prod, Complex.finrank_real_complex])).1 hFb⟩
    · filter_upwards [hf, hev] with x hx hx'
      exact hx.trans (cornerMap_of_lt h hx'.1 hx'.2)

omit [NeZero n] in
/-- A point of a corner of `T'` far out in the collar is the push of such a point of `T`. -/
theorem of_mem_torus (h : IsPushed I S j T T') {q : ℂ × ℂ} (hq : roundCorner q ∈ region)
    (hy : 23 / 20 ≤ ‖(I.push (roundCorner q)).2‖)
    (hm : collarMap S 0 (I.push (roundCorner q)) ∈ ⋃ i, Subtype.val '' T'.boundaryTorus i) :
    6 / 5 < ‖q.2‖ ∧ collarMap S 0 q ∈ ⋃ i, Subtype.val '' T.boundaryTorus i := by
  obtain ⟨k, _, ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩, he⟩ := mem_iUnion.1 hm
  rw [mem_sphere_zero_iff_norm] at hw
  set r := I.push (roundCorner q)
  obtain ⟨hsh, -⟩ := collarMap_mem_closedBall S (I.push_mem_region hq) (r := r) (by linarith)
  have hx : ‖r.1‖ = 1 := by
    have h1 := congrArg norm he
    rw [mem_sphere_zero_iff_norm.1 (T' k (t, w)).2, norm_collarMap S 0 (by linarith [hsh.2])] at h1
    linarith
  rcases eq_or_ne k j with rfl | hk
  · have e : collarMap S 0 ((Circle.exp t : ℂ), w) = collarMap S 0 r := by
      refine Eq.trans ?_ he
      rw [collarMap, (Circle.exp t).norm_coe, show (2 : ℝ) - 1 = 1 by norm_num, one_smul,
        h.eq_right t w (by linarith), tube_apply_arg_exp]
    have e2 := congrArg (fun z : ℂ × ℂ => ‖z.2‖)
      (eq_of_collarMap_eq S (mem_shell_of_norm_eq_one (Circle.exp t).norm_coe) hsh e).2
    simp only at e2
    linarith
  · rcases h.symm.moved k hk t w hw.le with ⟨hne, -⟩ | ⟨q', hx', -, e, hy', e'⟩
    · exact absurd he.symm (hne r hx)
    · have hqr : q' = r :=
        (eq_of_collarMap_eq S (mem_shell_of_norm_eq_one hx') hsh (e.trans he)).2
      rw [hqr, show I.symm.push r = roundCorner q from I.symm_push _] at hy' e'
      have hq2 : 6 / 5 < ‖q.2‖ := by linarith [norm_roundCorner_snd q, push_nonneg q]
      rw [roundCorner_of_le (by linarith)] at e'
      exact ⟨hq2, mem_iUnion.2
        ⟨k, _, ⟨(t, w), ⟨mem_univ _, mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩, e'⟩⟩

/-- The map of the ball is a local diffeomorphism off the corners of `T`. -/
theorem isLocalDiffeomorphWithinAt_pushedBall (h : IsPushed I S j T T')
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hpt : p ∉ ⋃ i, Subtype.val '' T.boundaryTorus i) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) (pushedBall I S j T') (closedBall 0 1) p := by
  by_cases hi : p ∈ collarMap S 0 '' shell
  · obtain ⟨q, hq, rfl⟩ := hi
    set τ := invFunOn (collarMap S 0) shell with hτ
    have hτq : τ (collarMap S 0 q) = q := invFunOn_collarMap S 0 hq
    have himg : collarMap S 0 q ∈ collarMap S 0 '' shell := mem_image_of_mem _ hq
    have hqt : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1) := fun hh => not_torus_of_collarMap T j
      (fun h' => hpt (mem_iUnion.2 ⟨j, h'⟩)) (h.collarMap_left (by linarith [hh.2])) hh
    have hτd := contDiffAt_invFunOn_collarMap S 0 himg
    have hev : ∀ᶠ x in 𝓝[closedBall 0 1] collarMap S 0 q,
        x ∈ collarMap S 0 '' shell ∧ x ∈ closedBall 0 1 :=
      inter_mem (nhdsWithin_le_nhds ((isOpen_image_collarMap S 0).mem_nhds himg))
        self_mem_nhdsWithin
    have hd : HasFDerivAt (I.push ∘ roundCorner ∘ τ) ((fderiv ℝ I.push (roundCorner q)).comp
        ((fderiv ℝ roundCorner q).comp (fderiv ℝ τ (collarMap S 0 q)))) (collarMap S 0 q) := by
      have h1 := ((contDiffAt_roundCorner hqt).differentiableAt (by simp)).hasFDerivAt
      have h2 := (I.contDiff_push.differentiable (by simp) (roundCorner q)).hasFDerivAt
      rw [← hτq] at h1 h2
      have h3 := h2.comp (collarMap S 0 q)
        (h1.comp (collarMap S 0 q) (hτd.differentiableAt (by simp)).hasFDerivAt)
      rw [hτq] at h3
      exact h3
    refine isLocalDiffeomorphWithinAt_cornerMap finrank_euclideanSpace_fin h
      (F := I.push ∘ roundCorner ∘ τ)
      (uniqueDiffOn_convex (convex_closedBall _ _)
        (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) _ hp) hp
      (hev.mono fun x hx => if_pos hx.1) ?_ ?_ (hev.mono ?_) ?_
    · exact I.contDiff_push.contDiffAt.comp _
        (ContDiffAt.comp _ (hτq.symm ▸ contDiffAt_roundCorner hqt) hτd)
    · rw [hd.fderiv]
      exact (I.bijective_fderiv_push _).1.comp
        ((bijective_fderiv_roundCorner hqt).1.comp (injective_fderiv_invFunOn_collarMap S 0 himg))
    · rintro _ ⟨⟨q', hq', rfl⟩, hx⟩
      rw [comp_apply, comp_apply, hτ, invFunOn_collarMap S 0 hq']
      exact push_roundCorner_mem_region hq' hx
    · intro hy hm
      rw [comp_apply, comp_apply, hτq] at hy hm
      exact hpt (of_mem_torus h (roundCorner_mem_region_of_mem_shell hq
        (one_le_of_collarMap_mem S 0 hq hp)) hy hm).2
  · have hm : p ∉ movedSet I S := fun hm => hi (by
      obtain ⟨q, ⟨h1, h2, -⟩, rfl⟩ := hm
      exact mem_image_of_mem _ ⟨by linarith, by linarith⟩)
    have hev : ∀ᶠ x in 𝓝[closedBall 0 1] p, x ∈ closedBall 0 1 ∧ x ∉ movedSet I S :=
      inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isCompact_movedSet.isClosed.isOpen_compl.mem_nhds hm))
    have hpt' : p ∉ ⋃ i, Subtype.val '' T'.boundaryTorus i := by
      intro hT
      obtain ⟨k, _, ⟨⟨t, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩ := mem_iUnion.1 hT
      rcases eq_or_ne k j with rfl | hk
      · refine hi ⟨((Circle.exp t : ℂ), w), mem_shell_of_norm_eq_one (Circle.exp t).norm_coe, ?_⟩
        rw [collarMap, (Circle.exp t).norm_coe, show (2 : ℝ) - 1 = 1 by norm_num, one_smul,
          h.eq_right t w (by linarith [mem_sphere_zero_iff_norm.1 hw]), tube_apply_arg_exp]
      · rcases h.moved k hk t w (mem_sphere_zero_iff_norm.1 hw).le with
          ⟨-, e⟩ | ⟨q, hx, hy, -, hy', e⟩
        · exact hpt (mem_iUnion.2 ⟨k, _, ⟨(t, w), ⟨hu, hw⟩, rfl⟩, congrArg Subtype.val e.symm⟩)
        · exact hi ⟨_, mem_shell_of_norm_eq_one (norm_fst_push_eq_one I hx (by linarith)
            (by linarith)), e.symm⟩
    obtain ⟨hsm, A, hA, hAb⟩ := isLocalDiffeomorphWithinAt_roundedBall T' hp hpt'
    have he : pushedBall I S j T' =ᶠ[𝓝[closedBall 0 1] p] roundedBall T' :=
      hev.mono fun x hx => pushedBall_eq_roundedBall h hx.1 hx.2
    exact ⟨hsm.congr_of_eventuallyEq he (pushedBall_eq_roundedBall h hp hm), A,
      hA.congr_of_eventuallyEq he (pushedBall_eq_roundedBall h hp hm), hAb⟩

/-- The maps of the handles are local diffeomorphisms off the corners. -/
theorem isLocalDiffeomorphWithinAt_pushedHandle (h : IsPushed I S j T T') (k : Fin n) {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
    (hqt : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) (pushedHandle I S j T' k)
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) q := by
  rcases eq_or_ne k j with rfl | hk
  · have hmem : ∀ x ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, roundCorner x ∈ region :=
      fun x hx => roundCorner_mem_region_of_mem_bidisc (mem_closedBall_zero_iff.1 hx.1)
        (mem_closedBall_zero_iff.1 hx.2)
    refine isLocalDiffeomorphWithinAt_cornerMap
      (by rw [finrank_prod, Complex.finrank_real_complex]) h (F := I.push ∘ roundCorner)
      ((uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_closedBall _ _)) ?_) q hq) hq
      (Eventually.of_forall fun x => if_pos rfl)
      (I.contDiff_push.contDiffAt.comp q (contDiffAt_roundCorner hqt)) ?_ ?_ ?_
    · rw [interior_prod_eq, interior_closedBall _ one_ne_zero]
      exact (nonempty_ball.2 one_pos).prod (nonempty_ball.2 one_pos)
    · rw [fderiv_comp q (I.contDiff_push.differentiable (by simp) _)
        ((contDiffAt_roundCorner hqt).differentiableAt (by simp))]
      exact (I.bijective_fderiv_push _).1.comp (bijective_fderiv_roundCorner hqt).1
    · filter_upwards [self_mem_nhdsWithin] with x hx using I.push_mem_region (hmem x hx)
    · intro hy hm
      linarith [(of_mem_torus h (hmem q hq) hy hm).1, mem_closedBall_zero_iff.1 hq.2]
  · have e : pushedHandle I S j T' k = roundedHandle T' k := funext fun x => if_neg hk
    rw [e]
    exact isLocalDiffeomorphWithinAt_roundedHandle T' k hq hqt

/-- An orientation preserved by the map of the ball of `T'` is preserved by that of `T`. -/
theorem preservesAt_pushedBall (h : IsPushed I S j T T')
    {o : Manifold.Orientation (𝓡∂ 4) (roundedGluing T').Space}
    (ho : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt o (roundedBall T') p)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (Manifold.Orientation.euclidean 4).PreservesAt o (pushedBall I S j T') p := by
  have hnh : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1, closedBall 0 1 ∈ 𝓝 p := fun p hp =>
    Filter.mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
  have hld : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsLocalDiffeomorphWithinAt (𝓡∂ 4) (pushedBall I S j T') (closedBall 0 1) p := fun p hp => by
    refine isLocalDiffeomorphWithinAt_pushedBall h (ball_subset_closedBall hp) ?_
    intro hu
    obtain ⟨i, x, -, hx⟩ := mem_iUnion.1 hu
    have := mem_ball_zero_iff.1 hp
    rw [← hx, mem_sphere_zero_iff_norm.1 x.2] at this
    exact lt_irrefl _ this
  have hsm : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiffAt (𝓡 4) (𝓡∂ 4) 1 (pushedBall I S j T') p := fun p hp =>
    ((hld p hp).1.contMDiffAt (hnh p hp)).of_le (by simp)
  have hbij : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Bijective (mfderiv (𝓡 4) (𝓡∂ 4) (pushedBall I S j T') p) := fun p hp => by
    obtain ⟨-, A, hA, hb⟩ := hld p hp
    rw [(hA.hasMFDerivAt (hnh p hp)).mfderiv]
    exact hb
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_ball_self one_pos
  have hm : (0 : EuclideanSpace ℝ (Fin 4)) ∉ movedSet I S := by
    rintro ⟨q, ⟨h1, h2, -⟩, e⟩
    have := norm_collarMap S 0 (q := q) (by linarith)
    rw [e, norm_zero] at this
    linarith
  refine ((ho 0 h0).congr_of_eventuallyEq ?_).of_isPreconnected
    (convex_ball _ _).isPreconnected hsm hbij h0 hp
  filter_upwards [hnh 0 h0, isCompact_movedSet.isClosed.isOpen_compl.mem_nhds hm] with x hx hx'
    using (pushedBall_eq_roundedBall h hx hx').symm

/-- **Tubes differing by a push across a handle have a common compact 2-handlebody.** -/
theorem exists_common_twoHandlebodyData (h : IsPushed I S j T T') :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W),
      haveI : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
      (∃ φ g η, IsTwoHandlebodyData o T φ g η) ∧ ∃ φ g η, IsTwoHandlebodyData o T' φ g η := by
  obtain ⟨o, ho⟩ := exists_orientation_roundedBall T'
  have := t2Space_roundedGluing T'
  have : CompactSpace (roundedGluing T').Space := (roundedTraceHomeomorph T').compactSpace
  refine ⟨(roundedGluing T').Space, inferInstance, inferInstance, inferInstance, inferInstance,
    isManifold_roundedGluing T', o, ⟨(continuous_pushedEquiv h).homeoOfEquivCompactToT2,
      pushedBall I S j T', pushedHandle I S j T', fun p => (roundedTraceMap_ballMove h p).symm,
      fun k r => (roundedTraceMap_handleMove h k r).symm,
      fun p hp => isLocalDiffeomorphWithinAt_pushedBall h hp.1 hp.2, fun k q hq => ?_,
      fun p hp => preservesAt_pushedBall h ho hp⟩,
    roundedTraceHomeomorph T', roundedBall T', roundedHandle T', fun p => rfl, fun k q => rfl,
    fun p hp => isLocalDiffeomorphWithinAt_roundedBall T' hp.1 hp.2, fun k q hq => ?_, ho⟩
  · exact isLocalDiffeomorphWithinAt_pushedHandle h k hq.1 fun h' => hq.2
      ⟨mem_sphere_zero_iff_norm.2 h'.1, mem_sphere_zero_iff_norm.2 h'.2⟩
  · exact isLocalDiffeomorphWithinAt_roundedHandle T' k hq.1 fun h' => hq.2
      ⟨mem_sphere_zero_iff_norm.2 h'.1, mem_sphere_zero_iff_norm.2 h'.2⟩

end SlideHandlebody

end Kirby

end
