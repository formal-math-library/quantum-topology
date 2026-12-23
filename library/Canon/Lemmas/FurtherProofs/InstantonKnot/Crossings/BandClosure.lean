/-
Circle closures and sums at two balls.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.BandRemoval
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.BandRotation

/-!
# Circle closures and sums at two balls

When a manifold with a link is the sum of another one with itself at two balls about points of its
link, the exterior of the old link is what is left of that of the new link when a band is removed.
So every circle closure of the new link is one of the old link.

## Main results

* `FurtherProofs.InstantonKnot.exists_isBandRemoval`: the removal of the band.
* `FurtherProofs.InstantonKnot.exists_isCircleClosure_of_ballSum`: the closure.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function Knot SingularHomology SeibergWitten.TorsionSide
open SeibergWitten.TorsionSide.BallCut

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The class of a map to the circle on a meridian does not depend on the radius. -/
theorem sameClassOn_half {F : ℂ → ℂ} (hF : ContinuousOn F {0}ᶜ) (hF1 : ∀ w, ‖F w‖ = 1) :
    SameClassOn univ (fun c : Circle => F c) fun c : Circle => F (c / 2) := by
  have hpos : ∀ s : I, (0 : ℝ) < 1 - s / 2 := fun s => by linarith [s.2.2]
  have hcont : Continuous fun p : I × Circle => F (((1 - p.1 / 2 : ℝ) : ℂ) * p.2) :=
    continuousOn_univ.1 <| hF.comp (f := fun p : I × Circle => ((1 - p.1 / 2 : ℝ) : ℂ) * p.2)
      (by fun_prop) fun p _ =>
        mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos p.1).ne') (Circle.coe_ne_zero p.2)
  let H : C(I × Circle, Circle) :=
    ⟨fun p => ⟨F (((1 - p.1 / 2 : ℝ) : ℂ) * p.2), mem_sphere_zero_iff_norm.2 (hF1 _)⟩,
      hcont.subtype_mk _⟩
  have hhom : (H.comp ⟨fun c => (0, c), by fun_prop⟩).Homotopic
      (H.comp ⟨fun c => (1, c), by fun_prop⟩) :=
    ⟨{ toFun := H, continuous_toFun := H.continuous, map_zero_left := fun _ => rfl,
       map_one_left := fun _ => rfl }⟩
  have hs : SameClassOn univ (fun c : Circle => F (((1 - (0 : I) / 2 : ℝ) : ℂ) * c))
      fun c : Circle => F (((1 - (1 : I) / 2 : ℝ) : ℂ) * c) :=
    sameClassOn_circle_iff.2 (Circle.degree_eq_of_homotopic hhom)
  convert hs using 3 with c c
  · simp
  · rw [div_eq_inv_mul]
    norm_num

/-- Loops with one class in homology modulo torsion have one degree under every map to the
circle. -/
theorem degree_comp_eq_of_classMap_eq {E : TorusManifold} {a b : C(Circle, E.carrier)}
    (h : E.classMap (integralH1.map a integralH1.circleGenerator) =
      E.classMap (integralH1.map b integralH1.circleGenerator)) (φ : C(E.carrier, Circle)) :
    Circle.degree (φ.comp a) = Circle.degree (φ.comp b) := by
  have h1 := QuotientAddGroup.eq.1 h
  have hd (γ : C(Circle, Circle)) : Circle.degree γ =
      Hurewicz.circleHomologyOneEquiv (AlgebraicTopology.coeffEquiv.{0} ℤ)
        (integralH1.map γ integralH1.circleGenerator) := by
    rw [integralH1.map_circleGenerator, Hurewicz.circleHomologyOneEquiv_loopClass,
      Circle.fundamentalGroupEquiv_circleClass]
    rfl
  rw [hd, hd, integralH1.map_comp_apply, integralH1.map_comp_apply]
  let F := (Hurewicz.circleHomologyOneEquiv (AlgebraicTopology.coeffEquiv.{0} ℤ)).toLinearMap.comp
    (integralH1.map φ)
  obtain ⟨k, hk, h2⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (F.toAddMonoidHom.isOfFinAddOrder h1)
  have h3 : F (-integralH1.map a integralH1.circleGenerator +
      integralH1.map b integralH1.circleGenerator) = 0 := (smul_eq_zero.1 h2).resolve_left hk.ne'
  rw [map_add, map_neg, neg_add_eq_zero] at h3
  exact h3

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L₀ : Link (𝓡 3) M n} {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m : ℕ}
  {T : Tube L₀} {o : Manifold.Orientation (𝓡 3) M} {L' : Link (𝓡 3) Y m}
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- **The removal of the band of a sum at two balls.** -/
theorem exists_isBandRemoval (S : BallSum T o L' oY) (hT : T.PreservesOrientation o)
    {T₁ : Tube L'} (hT₁ : T₁.PreservesOrientation oY) {kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m}
    (hkept : ∀ i t, S.toFun (L₀ i.1 t) = L' (kept i) t)
    (hkeptT : ∀ i, range (T₁ (kept i)) ⊆ S.toFun '' (S.outside ∩ range (T i.1)))
    (hfreeT : ∀ j ∉ range kept, range (T₁ j) ⊆
      (S.toFun '' (⋃ k, T (S.comp k) '' {p | ‖p.2‖ < 1})ᶜ)ᶜ)
    (hdir : ∀ k, ∃ t₀ j θ r, 0 < r ∧ HasDerivAt θ r t₀ ∧ L₀ (S.comp k) t₀ ∈ S.outside ∧
      ∀ᶠ t in 𝓝 t₀, S.toFun (L₀ (S.comp k) t) = L' j (θ t)) {rot : Circle → Y → Y}
    {flip : Fin m → Bool} (hrot : IsBandRotation S kept T₁ rot flip) :
    ∃ (T₀ : Tube L₀) (g : M → Y), T₀.PreservesOrientation o ∧
      IsBandRemoval o T₀ oY T₁ g (S.toFun '' S.band) rot ∧
      ∀ θ : Y → ℂ, ContinuousOn θ L'.carrierᶜ → (∀ y, ‖θ y‖ = 1) →
        (∀ j, SameClassOn univ (fun c : Circle => (c : ℂ)) fun c => θ (T₁ j (0, c / 2))) →
        ∀ i, SameClassOn univ (fun c : Circle => (c : ℂ)) fun c => θ (g (T₀ i (0, c / 2))) := by
  classical
  obtain ⟨T₀, B, G, hT₀, hcomp, hkept₀, -, -, -, hoff, ⟨f, -, -, hf, hend⟩, hrange, -, hmer⟩ :=
    S.exists_gluing hT T₁ hT₁ kept hkept hkeptT hfreeT hdir
  let g : M → Y := fun x => if h : x ∈ L₀.complement then (G.incl₁ ⟨x, h⟩).1 else S.toFun x
  have hg : ∀ x (h : x ∈ L₀.complement), g x = (G.incl₁ ⟨x, h⟩).1 := fun x h => dif_pos h
  have hcompl : ∀ i t (w : ℂ), w ≠ 0 → T₀ i (t, w) ∈ L₀.complement := fun i t w hw =>
    (Link.mem_complement L₀ _).2 fun j s h => by
      rw [← T₀.core] at h
      exact hw (T₀.injective h).2.1.symm
  -- the solid tori of the two points are pushed off their unit discs
  have hpush : ∃ R : ℝ → ℝ, ∀ k t (w : ℂ), w ≠ 0 → 1 ≤ ‖R ‖w‖ • w‖ ∧
      g (T₀ (S.comp k) (t, w)) = S.toFun (T (S.comp k) (t, R ‖w‖ • w)) := by
    refine ⟨fun x => Real.exp (-f (-Real.log x)) / x, fun k t w hw => ?_⟩
    have hw0 := norm_pos_iff.2 hw
    have e1 : ∀ s : ℝ, Complex.exp (-(s : ℂ) + Complex.I * Complex.arg w) =
        (Real.exp (-s) / ‖w‖) • w := fun s => by
      rw [Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp, mul_comm Complex.I,
        Complex.real_smul, Complex.ofReal_div, div_mul_eq_mul_div, mul_div_assoc]
      congr 1
      rw [eq_div_iff (Complex.ofReal_ne_zero.2 hw0.ne'), mul_comm,
        Complex.norm_mul_exp_arg_mul_I]
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw0.ne']
      exact Real.one_le_exp (neg_nonneg.2 (hf _).le)
    · have h := hend k ((Circle.exp t, Circle.exp (Complex.arg w)), -Real.log ‖w‖)
      rw [punctMap_exp, e1] at h
      rw [← h, hg _ (hcompl _ t w hw)]
      congr 2
      refine Subtype.ext ?_
      rw [coe_punctEnd, punctMap_exp, e1, neg_neg, Real.exp_log hw0, div_self hw0.ne', one_smul]
  obtain ⟨R, hR⟩ := hpush
  have hband : ∀ k t (w : ℂ), 1 ≤ ‖w‖ → T (S.comp k) (t, w) ∈ S.band := fun k t w hw =>
    ⟨mem_iUnion.2 ⟨k, (t, w), norm_pos_iff.1 (one_pos.trans_le hw), rfl⟩, fun h =>
      S.mem_outside_of_one_le (S.comp k) t hw (iUnion_mono (fun _ => image_mono fun X
        (hX : sizeSq X < 1) => (show sizeSq X ≤ 1 from hX.le)) h)⟩
  have hinj : InjOn g L₀.carrierᶜ := fun x hx y hy e => by
    rw [hg x hx, hg y hy] at e
    exact congrArg Subtype.val (G.isOpenEmbedding_incl₁.injective (Subtype.ext e))
  have hmaps : MapsTo g L₀.carrierᶜ L'.carrierᶜ := fun x hx => by
    rw [hg x hx]
    exact (G.incl₁ ⟨x, hx⟩).2
  have hextc : T₀.exterior ⊆ L₀.carrierᶜ := exterior_subset_compl_carrier T₀
  -- off the solid tori of the two points
  have hoff' : ∀ x ∉ L₀.carrier, x ∉ ⋃ k, range (T (S.comp k)) →
      g x = S.toFun x ∧ g x ∉ S.toFun '' S.band := fun x hx hxT => by
    have e : g x = S.toFun x := (hg x hx).trans (hoff ⟨x, hx⟩ hxT)
    refine ⟨e, fun ⟨b, ⟨hb, hbB⟩, hbe⟩ => ?_⟩
    exact S.apply_ne_of_notMem_tori (iUnion_mono (fun _ => image_subset_range _ _) hb) hbB hxT
      (e.symm.trans hbe.symm)
  have hktori : ∀ i, (∀ k, S.comp k ≠ i) → ∀ p, T₀ i p ∉ ⋃ k, range (T (S.comp k)) :=
    fun i hi p h => by
      obtain ⟨k, q, hq⟩ := mem_iUnion.1 h
      rw [← hcomp] at hq
      exact hi k (T₀.injective hq).1
  have hkeptg : ∀ (i : {i // ∀ k, S.comp k ≠ i}) t (w : ℂ), w ≠ 0 →
      g (T₀ i.1 (t, w)) = T₁ (kept i) (t, w) ∧ T₁ (kept i) (t, w) ∉ S.toFun '' S.band :=
    fun i t w hw => by
      obtain ⟨h1, h2⟩ := hoff' _ (hcompl i.1 t w hw) (hktori i.1 i.2 (t, w))
      rw [(hkept₀ i (t, w)).2] at h1
      exact ⟨h1, h1 ▸ h2⟩
  have hfreeD : ∀ j ∉ range kept, ∀ t (w : ℂ), w ≠ 0 → T₁ j (t, w) ∈ S.toFun '' S.band :=
    fun j hj t w hw => by
      refine (S.mem_image_band_iff ⟨T₁ j (t, w), (Link.mem_complement L' _).2 fun i s h => ?_⟩).2
        fun h => hfreeT j hj ⟨_, rfl⟩ (image_mono (compl_subset_compl.2
          (iUnion_mono fun _ => image_subset_range _ _)) h)
      rw [← T₁.core] at h
      exact hw (T₁.injective h).2.1.symm
  have hrotg : ∀ k t (w : ℂ), w ≠ 0 → ∀ c : Circle,
      rot c (g (T₀ (S.comp k) (t, w))) = g (T₀ (S.comp k) (t, c * w)) := fun k t w hw c => by
    have hn : ‖(c : ℂ) * w‖ = ‖w‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
    rw [(hR k t w hw).2, (hR k t _ (mul_ne_zero (Circle.coe_ne_zero c) hw)).2, hn,
      hrot.seam k c t _ (hR k t w hw).1, mul_smul_comm]
  have htori : ∀ x ∉ L₀.carrier, g x ∈ S.toFun '' S.band → ∃ k t w, T₀ (S.comp k) (t, w) = x :=
    fun x hx h => by
      obtain ⟨k, ⟨t, w⟩, e⟩ := mem_iUnion.1 (not_not.1 fun hxT => (hoff' x hx hxT).2 h)
      exact ⟨k, t, w, by rw [hcomp, e]⟩
  have hw0 : ∀ {i t w}, T₀ i (t, w) ∉ L₀.carrier → w ≠ 0 := fun {i t w} h hw =>
    h (mem_iUnion.2 ⟨i, t, by rw [hw, T₀.core]⟩)
  have hpushD : ∀ k t (w : ℂ), w ≠ 0 → g (T₀ (S.comp k) (t, w)) ∈ S.toFun '' S.band :=
    fun k t w hw => (hR k t w hw).2 ▸ ⟨_, hband k t _ (hR k t w hw).1, rfl⟩
  have hgval : g ∘ (Subtype.val : L₀.complement → M) = Subtype.val ∘ G.incl₁ :=
    funext fun x => hg x x.2
  have hgd : ∀ x ∉ L₀.carrier, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x := fun x hx => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := (Subtype.val : L₀.complement → M))
      (w := ⟨x, hx⟩) (Manifold.isLocalDiffeomorph_subtype_val _ _) ?_
    rw [hgval]
    exact IsLocalDiffeomorphAt.comp (𝓡 3) Y (G.isLocalDiffeomorph_incl₁ ⟨x, hx⟩)
      (Manifold.isLocalDiffeomorph_subtype_val _ _)
  refine ⟨T₀, g, hT₀, ⟨hinj, hmaps, hgd, fun x hx => ?_, fun x hx => ?_, ?_,
    S.isConnected_image_band, ?_, hrot.free, fun y hy => ?_, ?_, fun x hx h => ?_, fun i => ?_,
    ?_, ?_, fun j => ?_⟩, fun θ hθ hθ1 hθm i => ?_⟩
  · have hl : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : L'.complement → Y) (G.incl₁ ⟨x, hx⟩) :=
      (Manifold.isLocalDiffeomorph_subtype_val (n := ∞) _ _).mdifferentiableAt (by simp)
    have h1 : (o.restrictOpens L₀.complement).PreservesAt oY (g ∘ Subtype.val) ⟨x, hx⟩ := by
      rw [hgval]
      exact Manifold.Orientation.PreservesAt.comp
        (oY.restrictOpens_preserves L'.complement (G.incl₁ ⟨x, hx⟩)) (G.preserves_incl₁ ⟨x, hx⟩) hl
        ((G.isLocalDiffeomorph_incl₁ ⟨x, hx⟩).mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : L₀.complement → M))
      (w := ⟨x, hx⟩) (o.restrictOpens_preserves L₀.complement ⟨x, hx⟩) h1
      ((hgd x hx).mdifferentiableAt (by simp))
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) _ _).mdifferentiableAt (by simp))
  · by_contra h
    obtain ⟨j, ⟨t, w⟩, ⟨-, hw1⟩, e⟩ := mem_iUnion.1 (not_not.1 h)
    rw [mem_ball_zero_iff] at hw1
    have hxc := hextc hx
    have hw : w ≠ 0 := fun h0 => hmaps hxc (mem_iUnion.2 ⟨j, t, by rw [← T₁.core, ← h0, e]⟩)
    by_cases hj : j ∈ range kept
    · obtain ⟨i, rfl⟩ := hj
      have e' := hinj hxc (hcompl i.1 t w hw) (e.symm.trans (hkeptg i t w hw).1.symm)
      rw [e', T₀.apply_mem_exterior_iff] at hx
      exact absurd hx (not_le.2 hw1)
    · obtain ⟨k, t', w', rfl⟩ := htori x hxc (e ▸ hfreeD j hj t w hw)
      refine hfreeT j hj ⟨(t, w), e⟩ ⟨_, fun hm => ?_, (hR k t' w' (hw0 hxc)).2.symm⟩
      obtain ⟨k', ⟨a, v⟩, hv, e'⟩ := mem_iUnion.1 hm
      exact absurd (hR k t' w' (hw0 hxc)).1 (not_le.2 ((T.injective e').2.1 ▸ hv))
  · rw [show S.toFun '' S.band = Subtype.val '' range G.incl₂ from ?_]
    · exact L'.complement.isOpen.isOpenMap_subtype_val _ G.isOpenEmbedding_incl₂.isOpen_range
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨_, S.apply_mem_complement_of_mem_band hx⟩, (hrange _).2 ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact (hrange y).1 hy
  · rintro _ ⟨x, hx, rfl⟩
    exact S.apply_mem_complement_of_mem_band hx
  · by_cases hyD : y ∈ S.toFun '' S.band
    · exact Or.inl hyD
    have hyL : y ∈ L'.complement := exterior_subset_compl_carrier T₁ hy
    obtain ⟨x, hxT, rfl⟩ := not_not.1 fun h => hyD ((S.mem_image_band_iff ⟨y, hyL⟩).2 h)
    have hxL : x ∉ L₀.carrier := fun h => hyL ((S.mem_carrier_iff x
      (S.notMem_halfBalls_of_mem_outside (S.compl_tori_subset_outside hxT))).2 h)
    refine Or.inr ⟨x, fun hx => ?_, (hoff' x hxL hxT).1⟩
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    have hi : ∀ k, S.comp k ≠ i := fun k hk =>
      hxT (mem_iUnion.2 ⟨k, (t, w), by rw [← hcomp, hk]⟩)
    rw [(hkept₀ ⟨i, hi⟩ (t, w)).2, T₁.apply_mem_exterior_iff] at hy
    exact absurd hy (not_le.2 (mem_ball_zero_iff.1 hw))
  · rintro c _ hyD ⟨x, hx, rfl⟩
    obtain ⟨k, t, w, rfl⟩ := htori x (hextc hx) hyD
    refine ⟨_, ?_, (hrotg k t w (hw0 (hextc hx)) c).symm⟩
    rw [T₀.apply_mem_exterior_iff] at hx ⊢
    rwa [norm_mul, Circle.norm_coe, one_mul]
  · obtain ⟨k, t, w, e⟩ := htori x hx h
    exact ⟨_, t, w, e⟩
  · by_cases hi : ∀ k, S.comp k ≠ i
    · exact Or.inr ⟨kept ⟨i, hi⟩, fun t w hw => hkeptg ⟨i, hi⟩ t w hw⟩
    · push Not at hi
      obtain ⟨k, rfl⟩ := hi
      exact Or.inl fun t w hw => ⟨hpushD k t w hw, hrotg k t w hw⟩
  · exact ⟨S.comp 0, hpushD 0 0 1 one_ne_zero⟩
  · obtain ⟨t₀, j, θ, -, -, -, ht₀, hax⟩ := hdir 0
    refine ⟨j, hfreeD j ?_ 0 _ (by norm_num)⟩
    rintro ⟨i, rfl⟩
    have e := S.injOn_outside ht₀ (S.apply_mem_outside i.2 (θ t₀))
      (hax.self_of_nhds.trans (hkept i _).symm)
    exact i.2 0 (L₀.injective e).1
  · by_cases hj : j ∈ range kept
    · obtain ⟨i, rfl⟩ := hj
      exact Or.inr fun t w hw => (hkeptg i t w hw).2
    · exact Or.inl ⟨flip j, fun t w hw => ⟨hfreeD j hj t w hw, fun c => hrot.core j hj c t w hw⟩⟩
  · obtain ⟨j, hj⟩ := hmer i
    let φ : C(L'.complement, Circle) := ⟨fun y => ⟨θ y, mem_sphere_zero_iff_norm.2 (hθ1 y)⟩,
      (continuousOn_iff_continuous_domRestrict.1 hθ).subtype_mk _⟩
    have h1 := degree_comp_eq_of_classMap_eq (E := linkPiece T₁ oY)
      (a := G.incl₁.comp (((linkPiece T₀ o).torus i).comp meridianCurve))
      (b := ((linkPiece T₁ oY).torus j).comp meridianCurve) (by
        rw [integralH1.map_comp_apply, integralH1.map_comp_apply, integralH1.map_comp_apply]
        exact hj) φ
    have hpm : ∀ c : Circle, punctMap T₁ j ((1, c), 0) = T₁ j (0, c) ∧
        punctMap T₀ i ((1, c), 0) = T₀ i (0, c) := fun c => by simp [punctMap]
    have h2 : SameClassOn univ (fun c : Circle => θ (T₁ j (0, c)))
        fun c : Circle => θ (g (T₀ i (0, c))) := by
      convert sameClassOn_circle_iff.2 h1.symm using 3 with c c
      · exact congrArg θ (hpm c).1.symm
      · rw [← (hpm c).2, hg _ ((hpm c).2 ▸ hcompl i 0 _ (Circle.coe_ne_zero c))]
        rfl
    have hL : ∀ w : ℂ, w ≠ 0 → T₁ j (0, w) ∉ L'.carrier := fun w hw h => by
      obtain ⟨j', s, h⟩ := mem_iUnion.1 h
      rw [← T₁.core] at h
      exact hw (T₁.injective h).2.1.symm
    refine (hθm j).trans (SameClassOn.trans (SameClassOn.symm ?_) (h2.trans ?_))
    · exact sameClassOn_half (F := fun w => θ (T₁ j (0, w))) (hθ.comp ((T₁.continuous j).comp
        (continuous_const.prodMk continuous_id)).continuousOn hL) fun _ => hθ1 _
    · refine sameClassOn_half (F := fun w => θ (g (T₀ i (0, w)))) (hθ.comp
        (fun w hw => ContinuousAt.continuousWithinAt ?_) fun w hw => hmaps (hcompl i 0 w hw))
          fun _ => hθ1 _
      exact ContinuousAt.comp (g := g) (f := fun w : ℂ => T₀ i (0, w))
        (hgd _ (hcompl i 0 w hw)).contMDiffAt.continuousAt
        ((T₀.continuous i).comp (continuous_const.prodMk continuous_id)).continuousAt

/-- **A circle closure of the new link of a sum at two balls closes up the old link.** -/
theorem exists_isCircleClosure_of_ballSum (S : BallSum T o L' oY) (hT : T.PreservesOrientation o)
    (Tn : Tube L') (hTn : Tn.PreservesOrientation oY) (kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m)
    (hkept : ∀ i t, S.toFun (L₀ i.1 t) = L' (kept i) t)
    (hdir : ∀ k, ∃ t₀ j θ r, 0 < r ∧ HasDerivAt θ r t₀ ∧ L₀ (S.comp k) t₀ ∈ S.outside ∧
      ∀ᶠ t in 𝓝 t₀, S.toFun (L₀ (S.comp k) t) = L' j (θ t)) :
    ∃ T₁ : Tube L', T₁.PreservesOrientation oY ∧ (∀ i, range (T₁ i) ⊆ range (Tn i)) ∧
      ∀ (A : Marked) (incl : Y → A.Y) (act : Circle → A.Y → A.Y),
        IsCircleClosure oY T₁ A incl act →
          ∃ (T₀ : Tube L₀) (incl₀ : M → A.Y) (act₀ : Circle → A.Y → A.Y),
            T₀.PreservesOrientation o ∧ IsCircleClosure o T₀ A incl₀ act₀ := by
  obtain ⟨T₁, rot, flip, hT₁, hsub, hkeptT, hfreeT, hrot⟩ :=
    exists_isBandRotation S Tn hTn kept hkept
  refine ⟨T₁, hT₁, hsub, fun A incl act hc => ?_⟩
  obtain ⟨T₀, g, hT₀, hb, hθ⟩ := exists_isBandRemoval S hT hT₁ hkept hkeptT hfreeT hdir hrot
  obtain ⟨act₀, h⟩ := hc.exists_of_isBandRemoval hb (hθ (fun y => A.grading (incl y))
    (fun y hy => (A.contMDiff_grading.continuous.continuousAt.comp
      (hc.isLocalDiffeomorphAt y hy).contMDiffAt.continuousAt).continuousWithinAt)
    (fun _ => A.norm_grading _) hc.grading_incl)
  exact ⟨T₀, _, act₀, hT₀, h⟩

end FurtherProofs.InstantonKnot
