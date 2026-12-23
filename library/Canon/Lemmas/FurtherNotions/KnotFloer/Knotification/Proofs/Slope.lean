/-
Placed diagrams across which the link runs with nonzero speed, and turning the components of a link.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedMoves
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SqueezeSide
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension

/-!
# Transverse crossings

A placed diagram is moved so that the link crosses its surface with nonzero speed, and the crossing
points move along the components to any given points.

## Main definitions

* `FurtherNotions.KnotFloer.HasSlope L U x`: the link crosses the frontier of `U` transversely at `x`.

## Main results

* `FurtherNotions.KnotFloer.isPlacedFor_of_apply_add`: placed diagrams do not see the parameters.
* `FurtherNotions.KnotFloer.exists_isPlacedFor_hasSlope`: transverse crossings.
* `FurtherNotions.KnotFloer.exists_diffeomorph_turn`: a component turned along itself.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

open Canon FloerAnalysis FloerAnalysis.Link FloerAnalysis.MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L L' : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- A diagram placed for a link is placed for it with its components run from other points. -/
theorem isPlacedFor_of_apply_add (h : P.IsPlacedFor L' comp U e) (τ : Fin r → ℝ)
    (hL : ∀ c t, L' c t = L c (t + τ c)) : P.IsPlacedFor L comp U e := by
  have hK : ∀ c (t : ℝ), L'.toCircle c (Circle.exp t) = L.toCircle c (Circle.exp (t + τ c)) :=
    fun c t => by rw [Knot.Link.toCircle_exp, Knot.Link.toCircle_exp, hL]
  have hrange : ∀ c, range (L'.toCircle c) = range (L.toCircle c) := fun c => by
    simp only [Knot.Link.range_toCircle]
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨t + τ c, (hL c t).symm⟩)
      (range_subset_iff.2 fun t => ⟨t - τ c, ?_⟩)
    rw [hL, sub_add_cancel]
  have hcar : L'.carrier = L.carrier := by
    simp only [Knot.Link.carrier_eq_iUnion_range_toCircle, hrange]
  have hoff : ∀ c, offOthers L' c = offOthers L c := fun c => by simp only [offOthers, hrange]
  have hsh : ∀ {A : Set M.carrier} {avoid : Set P.D.Surface} {c : Fin r} {θ θ' : ℝ},
      BP.HasShadow (L'.toCircle c) A e avoid θ θ' →
        BP.HasShadow (L.toCircle c) A e avoid (θ + τ c) (θ' + τ c) := by
    rintro A avoid c θ θ' ⟨σ, G, hσ, hG, hav, hedge, hends, hA, hoffK⟩
    refine ⟨σ, G, hσ, hG, hav, fun s hs => ⟨(hedge s hs).1, ?_⟩, fun t ht => ?_, hA,
      fun s hs t ht => hrange c ▸ hoffK s hs t ht⟩
    · rw [(hedge s hs).2, hK]
      congr 2
      ring
    · rw [← hK, ← hK]
      exact hends t ht
  have hcross : ∀ {c : Fin r} {θ : ℝ} {A B : Set M.carrier},
      (∀ᶠ u in 𝓝[>] (0 : ℝ), L'.toCircle c (Circle.exp (θ + u)) ∈ A ∧
        L'.toCircle c (Circle.exp (θ - u)) ∈ B) →
      ∀ᶠ u in 𝓝[>] (0 : ℝ), L.toCircle c (Circle.exp (θ + τ c + u)) ∈ A ∧
        L.toCircle c (Circle.exp (θ + τ c - u)) ∈ B := fun {c θ A B} hev => hev.mono fun u hu => by
    rw [hK, hK] at hu
    rwa [show θ + τ c + u = θ + u + τ c by ring, show θ + τ c - u = θ - u + τ c by ring]
  refine
    { toIsPlaced := hcar ▸ h.toIsPlaced
      isSide := h.isSide
      crossesOut := fun i => ?_
      crossesIn := fun i => ?_
      inter_eq := hcar ▸ h.inter_eq
      z_injective := h.z_injective
      lower_arc := fun i => ?_
      upper_arc := fun i => ?_ }
  · obtain ⟨θ, hθ, hev⟩ := h.crossesOut i
    exact ⟨_, (hK _ θ).symm.trans hθ, hcross (A := (closure U)ᶜ) hev⟩
  · obtain ⟨θ, hθ, hev⟩ := h.crossesIn i
    exact ⟨_, (hK _ θ).symm.trans hθ, hcross (B := (closure U)ᶜ) hev⟩
  · obtain ⟨θ, θ', hlt, hz, hw, hin, hs⟩ := h.lower_arc i
    refine ⟨_, _, by linarith, (hK _ θ).symm.trans hz, (hK _ θ').symm.trans hw, fun s hs' => ?_,
      hoff _ ▸ hsh hs⟩
    have := hin (s - τ (comp i)) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    rwa [hK, sub_add_cancel] at this
  · obtain ⟨θ, θ', hlt, hz, hw, hin, hs⟩ := h.upper_arc i
    refine ⟨_, _, by linarith, hK _ θ' ▸ hz, (hK _ θ).symm.trans hw, fun s hs' => ?_,
      hoff _ ▸ hsh hs⟩
    have := hin (s - τ (comp i)) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    rwa [hK, sub_add_cancel] at this

/-- The link `L` crosses the frontier of `U` transversely at `x`: near `x` the set is the negative
part of a smooth function which grows or falls along the link with nonzero speed. -/
def HasSlope (L : Knot.Link (𝓡 3) M.carrier r) (U : Set M.carrier) (x : M.carrier) : Prop :=
  ∃ h : M.carrier → ℝ, (∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ h y) ∧
    (∀ᶠ y in 𝓝 x, y ∈ U ↔ h y < 0) ∧ h x = 0 ∧ ∀ c s, L c s = x → deriv (h ∘ L c) s ≠ 0

/-- Transverse crossings follow diffeomorphisms. -/
theorem HasSlope.map {x : M.carrier} (h : HasSlope L U x)
    (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) : HasSlope (L.mapDiffeo φ) (φ '' U) (φ x) := by
  obtain ⟨f, hf, hU, h0, hd⟩ := h
  have hsymm : φ.symm (φ x) = x := φ.symm_apply_apply x
  have hev : ∀ {p : M.carrier → Prop}, (∀ᶠ y in 𝓝 x, p y) → ∀ᶠ y in 𝓝 (φ x), p (φ.symm y) :=
    fun hp => (φ.symm.continuous.tendsto' _ _ hsymm).eventually hp
  refine ⟨f ∘ φ.symm, (hev hf).mono fun y hy => hy.comp y φ.symm.contMDiff.contMDiffAt,
    (hev hU).mono fun y hy => ?_, by rw [comp_apply, hsymm, h0], fun c s hs => ?_⟩
  · rw [comp_apply, ← hy]
    exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ (φ.symm_apply_apply z).symm ▸ hz,
      fun hz => ⟨_, hz, φ.apply_symm_apply y⟩⟩
  · have : (f ∘ φ.symm) ∘ L.mapDiffeo φ c = f ∘ L c := funext fun t => by
      simp [Knot.Link.mapDiffeo_apply]
    rw [this]
    exact hd c s (φ.injective hs)

/-- Transverse crossings do not see from where the components are run. -/
theorem HasSlope.of_apply_add {x : M.carrier} (h : HasSlope L' U x) (τ : Fin r → ℝ)
    (hL : ∀ c t, L' c t = L c (t + τ c)) : HasSlope L U x := by
  obtain ⟨f, hf, hU, h0, hd⟩ := h
  refine ⟨f, hf, hU, h0, fun c s hs => ?_⟩
  have := hd c (s - τ c) (by rw [hL, sub_add_cancel, hs])
  rwa [show f ∘ L' c = fun t => (f ∘ L c) (t + τ c) from funext fun t => congrArg f (hL c t),
    deriv_comp_add_const, sub_add_cancel] at this

/-- **A component turned along itself**, with the others at rest. -/
theorem exists_diffeomorph_turn (L : Knot.Link (𝓡 3) M.carrier r) (c : Fin r) (τ : ℝ) :
    ∃ Ψ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      IsOrientationPreserving M.orientation M.orientation Ψ ∧
        ∀ c' t, Ψ (L c' t) = L c' (t + if c' = c then τ else 0) := by
  let F : ℝ × Circle → M.carrier := fun p => L.toCircle c (Circle.exp (p.1 * τ) * p.2)
  have hrot : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) ∞ fun p : ℝ × Circle =>
      Circle.exp (p.1 * τ) * p.2 :=
    (contMDiff_circleExp.comp (contMDiff_fst.mul contMDiff_const)).mul contMDiff_snd
  have hF : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 3) ∞ F := (L.contMDiff_toCircle c).comp hrot
  let W : Set M.carrier := (⋃ j ∈ ({c}ᶜ : Set (Fin r)), range (L.toCircle j))ᶜ
  have hW : IsOpen W := (((toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (L.contMDiff_toCircle j).continuous).isClosed)).isOpen_compl
  have himm : ∀ t u, Injective (mfderiv (𝓡 1) (𝓡 3) (fun v => F (t, v)) u) := fun t u => by
    have h1 : MDifferentiableAt (𝓡 1) (𝓡 1) (fun v => Circle.exp (t * τ) * v) u :=
      (contMDiff_mul_left (I := 𝓡 1) (n := ∞)).mdifferentiableAt (by simp)
    rw [show (fun v => F (t, v)) = L.toCircle c ∘ fun v => Circle.exp (t * τ) * v from rfl,
      mfderiv_comp u ((L.contMDiff_toCircle c).mdifferentiableAt (by simp)) h1]
    refine ((L.isSmoothEmbedding_toCircle c).isImmersion.injective_mfderiv (by simp) _).comp ?_
    have h2 : MDifferentiableAt (𝓡 1) (𝓡 1) (fun v => (Circle.exp (t * τ))⁻¹ * v)
        (Circle.exp (t * τ) * u) :=
      (contMDiff_mul_left (I := 𝓡 1) (n := ∞)).mdifferentiableAt (by simp)
    have h3 := mfderiv_comp u h2 h1
    rw [show (fun v => (Circle.exp (t * τ))⁻¹ * v) ∘ (fun v => Circle.exp (t * τ) * v) = id from
      funext fun v => inv_mul_cancel_left _ v, mfderiv_id] at h3
    exact LeftInverse.injective fun v => (DFunLike.congr_fun h3 v).symm
  obtain ⟨Φ, σ, hΦ, -, hΦ0, ⟨C, -, hCW, hfix⟩, -, -, hσ1, -, hΦF⟩ :=
    HandleCalculus.Isotopy.exists_isotopy_of_family (F := F) isOpen_univ hF.contMDiffOn
      isCompact_univ (subset_univ _)
      (fun t _ u _ v _ huv => mul_left_cancel (L.injective_toCircle c huv))
      (fun t _ u _ => himm t u) hW fun t _ u _ hm =>
        let ⟨_, hj, hm⟩ := mem_iUnion₂.1 hm
        disjoint_left.1 (L.pairwise_disjoint_range_toCircle hj) hm (mem_range_self _)
  refine ⟨Φ 1, isOrientationPreserving_of_family hΦ hΦ0, fun c' t => ?_⟩
  split_ifs with hc
  · subst hc
    have := hΦF 1 (Circle.exp t) (mem_univ _)
    simp only [F, hσ1, zero_mul, Circle.exp_zero, one_mul, ← Circle.exp_add,
      Knot.Link.toCircle_exp] at this
    rw [this, add_comm]
  · rw [add_zero]
    exact hfix 1 _ fun hm => hCW hm (mem_iUnion₂.2 ⟨c', hc, Circle.exp t, L.toCircle_exp c' t⟩)

/-- A link which runs along a collar at a point of its middle crosses it transversely. -/
theorem hasSlope_of_isStraightAt {T : Canon.ClosedOrientedManifold 2}
    {u : T.carrier × ℝ → M.carrier} (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (hui : Injective u)
    (hU : ∀ q t, u (q, t) ∈ U ↔ t < 0) {p : T.carrier}
    (h : ∀ c, u (p, 0) ∈ range (L c) → IsStraightAt u (range (L c)) p) :
    HasSlope L U (u (p, 0)) := by
  have : Nonempty (T.carrier × ℝ) := ⟨(p, 0)⟩
  have hinv : ∀ q, invFun u (u q) = q := leftInverse_invFun hui
  have hsm : ∀ q, ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ (invFun u) (u q) := fun q => by
    refine (hu q).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(hu q).localInverse_eventuallyEq_right] with y hy
    exact (congrArg (invFun u) hy).symm.trans (hinv _)
  have hopen : range u ∈ 𝓝 (u (p, 0)) := hu.isOpenMap.isOpen_range.mem_nhds (mem_range_self _)
  refine ⟨fun y => (invFun u y).2, ?_, ?_, by simp only [hinv], fun c s hs hd => ?_⟩
  · filter_upwards [hopen] with y ⟨q, hq⟩
    exact hq ▸ contMDiffAt_snd.comp _ (hsm q)
  · filter_upwards [hopen] with y ⟨⟨q, t⟩, hq⟩
    rw [← hq, hU, hinv]
  · obtain ⟨W, hW, η, hη, heq⟩ := h c ⟨s, hs⟩
    -- near the crossing the link is the line over `p`
    have hbox : u '' (W ×ˢ Ioo (-η) η) ∈ 𝓝 (L c s) := by
      rw [hs]
      exact hu.isOpenMap.image_mem_nhds (prod_mem_nhds hW (Ioo_mem_nhds (by simpa) hη))
    have hline : ∀ᶠ t in 𝓝 s, L c t = u (p, (invFun u (L c t)).2) := by
      filter_upwards [(L.contMDiff c).continuous.continuousAt hbox] with t ht
      obtain ⟨⟨q, v⟩, ⟨hq, -⟩, hv⟩ := heq.le ⟨mem_range_self t, ht⟩
      obtain rfl : q = p := hq
      rw [← hv, hinv]
    set f : ℝ → ℝ := (fun y => (invFun u y).2) ∘ L c
    have hf0 : f s = 0 := by simp [f, hs, hinv]
    have hfd : DifferentiableAt ℝ f s := by
      have h1 : ContMDiffAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) ∞ (fun t => invFun u (L c t)) s :=
        ContMDiffAt.comp s (hs ▸ hsm (p, 0)) (L.contMDiff c).contMDiffAt
      exact ((contMDiffAt_snd.comp s h1).mdifferentiableAt (by simp)).differentiableAt
    refine L.mfderiv_ne_zero c s ?_
    have hg : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (fun v => u (p, v)) (f s) :=
      ((hu (p, f s)).contMDiffAt.comp (f s)
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have heq' : L c =ᶠ[𝓝 s] (fun v => u (p, v)) ∘ f := hline
    have hf' : mfderiv 𝓘(ℝ) 𝓘(ℝ) f s = 0 := by
      rw [mfderiv_eq_fderiv]
      exact ContinuousLinearMap.ext_ring (fderiv_apply_one_eq_deriv.trans hd)
    rw [heq'.mfderiv_eq, mfderiv_comp s hg hfd.mdifferentiableAt, hf']
    exact ContinuousLinearMap.comp_zero _

/-- **Transverse crossings.**  A placed diagram is moved so that the link crosses its surface
transversely. -/
theorem exists_isPlacedFor_hasSlope (h : P.IsPlacedFor L comp U e) :
    ∃ (U' : Set M.carrier) (e' : P.D.Surface → M.carrier), P.IsPlacedFor L comp U' e' ∧
      ∀ x ∈ range P.w ∪ range P.z, HasSlope L U' (e' x) := by
  obtain ⟨T, d, u, hu, hu', hlev⟩ := h.exists_bicollars
  have h₁ : ∀ q t, u (q, t) ∈ closure U ↔ t ≤ 0 := hu.mem_iff
  have h₂ : ∀ q t, u (q, t) ∈ Uᶜ ↔ 0 ≤ t := fun q t => by simpa using hu'.mem_iff q (-t)
  have hpass : ∀ q ∈ d '' (range P.w ∪ range P.z),
      ∃ c θ σ, L c θ = u (q, 0) ∧ PassesAt (closure U) Uᶜ (L c) θ σ := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨θ, hθ, hev⟩ := h.crossesOut i
      refine ⟨comp i, θ, 1, by rw [← L.toCircle_exp, hθ, hlev], Or.inl rfl, hev.mono fun v hv => ?_⟩
      simpa only [Knot.Link.toCircle_exp, one_mul, mem_compl_iff, not_not] using hv
    · obtain ⟨θ, hθ, hev⟩ := h.crossesIn i
      refine ⟨comp i, θ, -1, by rw [← L.toCircle_exp, hθ, hlev], Or.inr rfl,
        hev.mono fun v hv => ?_⟩
      simpa only [Knot.Link.toCircle_exp, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add,
        mem_compl_iff, not_not] using And.intro hv.2 hv.1
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨c₀⟩⟩
  · refine ⟨U, e, h, fun x hx => ?_⟩
    obtain ⟨c, -⟩ := hpass _ (mem_image_of_mem d hx)
    exact hr.elim c
  obtain ⟨Φ, T', hm, hst⟩ := Link.exists_straightEnds hu.isLocalDiffeomorph hu.injective h₁ h₂ L
    (((finite_range P.w).union (finite_range P.z)).image d) hpass isOpen_univ fun _ _ => mem_univ _
  have hmid : ∀ x, e x ∈ closure U ∩ Uᶜ := h.mem_sides
  have hL : ∀ j v, (L.mapDiffeo Φ).toCircle j v = T' (L.toCircle j v) := fun j v => by
    obtain ⟨w, rfl⟩ := Circle.exp_surjective v
    rw [Knot.Link.toCircle_exp, Knot.Link.toCircle_exp]
    exact ((hm j).eq_on w).symm
  have hpl : P.IsPlacedFor (L.mapDiffeo Φ) comp U e := h.map_homeomorph T'
    (fun x => (hm c₀).fix _ (hmid x)) (fun y => not_iff_not.1 ((hm c₀).mem_snd y))
    (hm c₀).mem_fst hL
  have hor : IsOrientationPreserving M.orientation M.orientation Φ.symm := by
    have := (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 (hm c₀).preserves
    exact (Manifold.Orientation.preserves_ofOther_iff _ _ _).1 this.diffeomorph_symm
  have hback : (L.mapDiffeo Φ).mapDiffeo Φ.symm = L := Knot.Link.ext fun c t =>
    Φ.symm_apply_apply (L c t)
  refine ⟨_, _, hback ▸ hpl.mapDiffeo Φ.symm hor, fun x hx => ?_⟩
  have hs : HasSlope (L.mapDiffeo Φ) U (e x) := by
    rw [← hlev]
    refine hasSlope_of_isStraightAt hu.isLocalDiffeomorph hu.injective (fun q t => ?_)
      fun c hc => ?_
    · rw [← not_iff_not, ← mem_compl_iff, h₂, not_lt]
    · obtain ⟨v, hv⟩ := hc
      refine hst c (d x) (mem_image_of_mem d hx) ⟨v, T'.injective ?_⟩
      rw [hlev, (hm c₀).fix _ (hmid x), ← hlev]
      exact ((hm c).eq_on v).trans hv
  exact hback ▸ hs.map Φ.symm

end FurtherNotions.KnotFloer

end
