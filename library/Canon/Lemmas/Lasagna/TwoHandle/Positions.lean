/-
Values along an isotopy, given their independence of the positions of the cocores.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Value
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Shift
import Canon.Lemmas.Lasagna.TwoHandle.Positions.Openness
import Canon.Lemmas.Lasagna.TwoHandle.Positions.Regular
import Canon.Lemmas.Lasagna.TwoHandle.StandardPush
import Canon.Lemmas.Lasagna.TwoHandle.Unique.SheetPath
import Mathlib.Topology.Connected.Clopen

/-!
# Values along isotopies

Along an isotopy with small balls every stage is transverse to some moved cocores, and these
serve for the nearby times too.  If values do not depend on the positions of the cocores, having
a given value at all transverse positions is then locally constant in time, so values pass from
one end of every isotopy to the other.  With uniqueness of values for fixed cocores, isotopic
standard fillings have equal values.

## Main results

* `Lasagna.HandleChart.IsStandard.isTransverse`: standard fillings are transverse.
* `Lasagna.HandleChart.HasValue.of_isIsotopyTo_small`: along an isotopy with small balls.
* `Lasagna.HandleChart.cabledValue_eq_of_isIsotopyTo`: isotopic standard fillings.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna.HandleChart

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink}
  {G G' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {A : Theory.{v} R N}
  {d : ι → ℤ × ℤ} {v : ∀ j, A.space (Ls j) (d j)} {x : ⨁ α : Fin m → ℤ, CabledHomology A T α}

omit [T2Space W] in
/-- The identity positions give back the chart. -/
theorem shift_refl (hP : ∀ i w, 1 ≤ ‖w‖ →
      (fun _ : Fin m => Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞) i w = w) :
    H.shift (fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞) hP = H :=
  eq_of_toFun_eq (funext fun _ => funext fun _ => rfl)

/-- **Values along an isotopy with small balls**: they pass from one end to the other, both
transverse to the cocores of the chart. -/
theorem HasValue.of_isIsotopyTo_small (hm : IsHandleMaps o T g η)
    (hswitch : ∀ (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
      (P P' : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hP : ∀ j w, 1 ≤ ‖w‖ → P j w = w)
      (hP' : ∀ j w, 1 ≤ ‖w‖ → P' j w = w),
      (H.shift P hP).IsTransverse (fun j => (F.ball j).image) F.surface.frames →
      (H.shift P' hP').IsTransverse (fun j => (F.ball j).image) F.surface.frames →
      ∀ x, (H.shift P hP).HasValue A F d v x ↔ (H.shift P' hP').HasValue A F d v x)
    {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (hψ : G.IsIsotopyTo ψ G') {δ : ℝ}
    (hδ : (Nat.card ι : ℝ) * δ ^ 2 < 1)
    (hsmall : ∀ u ∈ Icc (0 : ℝ) 1, H.HasSmallBalls δ fun j => ψ u '' (G.ball j).image)
    (hT' : H.IsTransverse (fun j => (G'.ball j).image) G'.surface.frames)
    (h : H.HasValue A G d v x) : H.HasValue A G' d v x := by
  classical
  obtain ⟨hsm, h0, hb, hψ1, hψc, hψf, hψn⟩ := hψ
  choose Fu hFb hFc hFf hFn using fun u => G.exists_stage hsm h0 hb u
  have himg : ∀ u j, ψ u '' (G.ball j).image = ((Fu u).ball j).image := fun u j => by
    rw [Ball.image, Ball.image, image_image]
    exact image_congr fun p hp => hFb u j p hp
  let Tr : ℝ → (P : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) → (∀ j w, 1 ≤ ‖w‖ → P j w = w) → Prop :=
    fun u P hP => (H.shift P hP).IsTransverse (fun j => ((Fu u).ball j).image) (Fu u).surface.frames
  have hTr : ∀ u P hP, Tr u P hP ↔ (H.shift P hP).IsTransverse
      (fun j => ψ u '' (G.ball j).image)
      (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) ''
        G.surface.frames) := fun u P hP => by
    simp only [Tr, himg, hFf]
  -- a value at all transverse positions of a stage
  let S : ℝ → Prop := fun u => ∀ P hP, Tr u P hP → (H.shift P hP).HasValue A (Fu u) d v x
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ P hP, Tr u P hP := fun u hu =>
    exists_shift_isTransverse hm (Fu u) hδ (by simpa only [← himg] using hsmall u hu)
  have hstretch : ∀ P hP, ∀ a b : ℝ, a ≤ b → (∀ u ∈ Icc a b, Tr u P hP) →
      (H.shift P hP).TransverseIsotopic (Fu a) (Fu b) := fun P hP a b hab ht =>
    transverseIsotopic_of_stages hsm hb hab (hFb a) (hFc a) (hFf a) (hFn a) (hFb b) (hFc b)
      (hFf b) (hFn b) fun u hu => (hTr u P hP).1 (ht u hu)
  have hloc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ u' in 𝓝[Icc (0 : ℝ) 1] u, S u ↔ S u' := by
    intro u hu
    obtain ⟨P, hP, hPu⟩ := hex u hu
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (eventually_isTransverse hm G hsm h0 hb P hP ((hTr u P hP).1 hPu))
    have hrel : ∀ u' ∈ ball u ε, (H.shift P hP).TransverseIsotopic (Fu u) (Fu u') := by
      intro u' hu'
      have hsub : ∀ a ∈ ball u ε, ∀ b ∈ ball u ε, ∀ c ∈ Icc a b, Tr c P hP :=
        fun a ha b hb' c hc => (hTr c P hP).2 (hball c
          ((Real.ball_eq_Ioo u ε ▸ ordConnected_Ioo).out ha hb' hc))
      rcases le_total u u' with h | h
      · exact hstretch P hP u u' h (hsub u (mem_ball_self hε) u' hu')
      · exact (hstretch P hP u' u h (hsub u' hu' u (mem_ball_self hε))).symm
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds u hε)] with u' hu'
    have hPu' : Tr u' P hP := (hTr u' P hP).2 (hball u' hu')
    refine ⟨fun hS Q hQ hQu => ?_, fun hS Q hQ hQu => ?_⟩
    · exact (hswitch (Fu u') P Q hP hQ hPu' hQu x).1
        ((hS P hP hPu).of_transverseIsotopic (hrel u' hu').symm)
    · exact (hswitch (Fu u) P Q hP hQ hPu hQu x).1
        ((hS P hP hPu').of_transverseIsotopic (hrel u' hu'))
  have hone : S 0 ↔ S 1 := isPreconnected_Icc.induction₂ (fun a b => S a ↔ S b) hloc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  -- the two ends
  let I₀ : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞
  have hI₀ : ∀ j w, 1 ≤ ‖w‖ → I₀ j w = w := fun _ _ _ => rfl
  have hs : H.shift I₀ hI₀ = H := shift_refl hI₀
  have hend : ∀ (u : ℝ) (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls),
      (∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ψ u ((G.ball j).toFun p) = (F.ball j).toFun p) →
      ψ u '' G.surface.carrier = F.surface.carrier →
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) ''
        G.surface.frames = F.surface.frames →
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u) '' G.surface.normal = F.surface.normal →
      H.IsTransverse (fun j => (F.ball j).image) F.surface.frames →
      Tr u I₀ hI₀ ∧ (H.shift I₀ hI₀).TransverseIsotopic (Fu u) F := fun u F e1 e2 e3 e4 hT => by
    have hi : ∀ j, (F.ball j).image = ((Fu u).ball j).image := fun j =>
      image_congr fun p hp => (e1 j p hp).symm.trans (hFb u j p hp)
    have hTu : Tr u I₀ hI₀ := by
      show (H.shift I₀ hI₀).IsTransverse (fun j => ((Fu u).ball j).image) (Fu u).surface.frames
      rw [hs, ← funext hi, ← hFf u, e3]
      exact hT
    refine ⟨hTu, transverseIsotopic_of_stages hsm hb le_rfl (hFb u) (hFc u) (hFf u) (hFn u)
      e1 e2 e3 e4 fun c hc => ?_⟩
    obtain rfl : c = u := le_antisymm hc.2 hc.1
    exact (hTr c I₀ hI₀).1 hTu
  have hT : H.IsTransverse (fun j => (G.ball j).image) G.surface.frames := by
    obtain ⟨k, r, D, F, hGF, -⟩ := h
    exact hGF.isTransverse.1
  have hid : ψ 0 = Diffeomorph.refl (𝓡∂ 4) W ∞ := Diffeomorph.ext h0
  obtain ⟨hT₀, hG₀⟩ := hend 0 G (fun j p _ => h0 _) (by simp [hid, Diffeomorph.coe_refl])
    (by simp [hid, Diffeomorph.coe_refl, tangentMap_id])
    (by simp [hid, Diffeomorph.coe_refl, tangentMap_id]) hT
  obtain ⟨hT₁, hG₁⟩ := hend 1 G' hψ1 hψc hψf hψn hT'
  have hS0 : S 0 := fun P hP hPu => (hswitch (Fu 0) I₀ P hI₀ hP hT₀ hPu x).1
    (HasValue.of_transverseIsotopic (hs.symm ▸ h) hG₀)
  exact hs ▸ (hone.1 hS0 I₀ hI₀ hT₁).of_transverseIsotopic hG₁.symm

omit [LinearOrder ι] in
/-- Standard fillings are transverse to the cocores. -/
theorem IsStandard.isTransverse {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ}
    {D : Diagram Ls (cable T k)} (hG : H.IsStandard r D G) :
    H.IsTransverse (fun j => (G.ball j).image) G.surface.frames :=
  let ⟨hs, hB⟩ := hG.isFlatNear one_pos le_rfl
  IsSheets.isTransverse hs hB

omit [LinearOrder ι] in
/-- An isotopy of the balls of a standard filling inside their 0-handle keeps it transverse. -/
theorem IsStandard.transverseIsotopic_of_eq_self
    {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ} {D : Diagram Ls (cable T k)} (hG : H.IsStandard r D G)
    {θ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (hθ : G.IsIsotopyTo θ G') {b : Ball o}
    (hb : b.toFun = fun p => g (r • p)) (hout : ∀ u, ∀ y ∉ b.image, θ u y = y) :
    H.TransverseIsotopic G G' := by
  let I₀ : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞
  have hI₀ : ∀ j w, 1 ≤ ‖w‖ → I₀ j w = w := fun _ _ _ => rfl
  have hs : H.shift I₀ hI₀ = H := shift_refl hI₀
  rw [← hs]
  refine HandleChart.transverseIsotopic_of_eq_self (hs.symm ▸ hG.isTransverse) hθ
    b.isCompact_image.isClosed hout
    (fun j => (hG.image_ball_subset hb j).trans (image_mono ball_subset_closedBall))
    fun i z hz hmem => ?_
  obtain ⟨p, hp, e⟩ := hmem
  rw [hb] at e
  refine H.notMem_ball' i _ z (norm_apply_lt_one (I₀ i) (hI₀ i) (by simp)).le hz
    ⟨r • p, mem_ball_zero_iff.2 ?_, e⟩
  rw [norm_smul, Real.norm_of_nonneg hG.1.1.le]
  exact (mul_le_of_le_one_right hG.1.1.le (mem_closedBall_zero_iff.1 hp)).trans_lt hG.1.2

/-- **Isotopic standard fillings have equal values**, if values do not depend on the positions
of the cocores and transversely isotopic standard fillings have equal values. -/
theorem cabledValue_eq_of_isIsotopyTo (hm : IsHandleMaps o T g η)
    (hswitch : ∀ (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
      (P P' : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hP : ∀ j w, 1 ≤ ‖w‖ → P j w = w)
      (hP' : ∀ j w, 1 ≤ ‖w‖ → P' j w = w),
      (H.shift P hP).IsTransverse (fun j => (F.ball j).image) F.surface.frames →
      (H.shift P' hP').IsTransverse (fun j => (F.ball j).image) F.surface.frames →
      ∀ x, (H.shift P hP).HasValue A F d v x ↔ (H.shift P' hP').HasValue A F d v x)
    (hU : ∀ (F F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
      (k k' : (Fin m → ℕ) × (Fin m → ℕ)) (r r' : ℝ) (D : Diagram Ls (cable T k))
      (D' : Diagram Ls (cable T k')), H.TransverseIsotopic F F' → H.IsStandard r D F →
      H.IsStandard r' D' F' → cabledValue A D d v = cabledValue A D' d v)
    {k k' : (Fin m → ℕ) × (Fin m → ℕ)} {r r' : ℝ} {D : Diagram Ls (cable T k)}
    {D' : Diagram Ls (cable T k')} {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (hψ : G.IsIsotopyTo ψ G')
    (hG : H.IsStandard r D G) (hG' : H.IsStandard r' D' G') :
    cabledValue A D d v = cabledValue A D' d v := by
  classical
  obtain ⟨hsm, h0, hbd, hψ1, hψc, hψf, hψn⟩ := id hψ
  obtain ⟨b, hb⟩ := hm.exists_innerBall hG.1
  obtain ⟨b', hb'⟩ := hm.exists_innerBall hG'.1
  have hopen : ∀ c : Ball o, IsOpen (c.toFun '' ball 0 1) := fun c => by
    obtain ⟨U, -, hU, -, hloc, -⟩ := c.exists_isLocalDiffeomorphAt
    exact Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun z hz =>
      hloc z (hU (ball_subset_closedBall hz))
  -- the balls shrunk where they are standard at both ends
  set O : Set W := b.toFun '' ball 0 1 ∩ ψ 1 ⁻¹' (b'.toFun '' ball 0 1)
  have hδ : (Nat.card ι : ℝ) * (1 / (Nat.card ι + 1)) ^ 2 < 1 := by
    rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
    nlinarith [(Nat.cast_nonneg (Nat.card ι) : (0 : ℝ) ≤ Nat.card ι)]
  obtain ⟨θ, G₁, hθ, hθO, hsmall⟩ := exists_isIsotopyTo_small (H := H) hm G hsm
    (δ := 1 / (Nat.card ι + 1)) (by positivity)
    (O := O) ((hopen b).inter ((hopen b').preimage (ψ 1).continuous)) fun j y hy =>
      ⟨hG.image_ball_subset hb j hy, hG'.image_ball_subset hb' j
        (image_image_ball hψ j ▸ mem_image_of_mem _ hy)⟩
  have hGG₁ : H.TransverseIsotopic G G₁ := hG.transverseIsotopic_of_eq_self hθ hb
    fun u y hy => hθO u y fun h => hy (image_mono ball_subset_closedBall h.1)
  obtain ⟨G₁', hψ₁, -⟩ := G₁.exists_isIsotopyTo hsm h0 hbd
  -- the shrinking seen at the other end
  let κ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W := fun u => (ψ 1).symm.trans ((θ u).trans (ψ 1))
  obtain ⟨hθs, hθ0, hθb, hθ1, hθc, hθf, hθn⟩ := id hθ
  obtain ⟨-, -, -, e1, e2, e3, e4⟩ := id hψ₁
  have hκ : G'.IsIsotopyTo κ G₁' := by
    refine ⟨(ψ 1).contMDiff.comp (hθs.comp (contMDiff_fst.prodMk
      ((ψ 1).symm.contMDiff.comp contMDiff_snd))), fun x => by simp [κ, hθ0], fun u x hx => ?_,
      fun j p hp => ?_, ?_, ?_, ?_⟩
    · have e : (ψ 1).symm x = x := by
        conv_lhs => rw [← hbd 1 x hx]
        exact (ψ 1).symm_apply_apply x
      simp [κ, e, hθb u x hx, hbd 1 x hx]
    · rw [← hψ1 j p hp, ← e1 j p hp, ← hθ1 j p hp]
      simp [κ]
    · rw [← hψc, ← e2, ← hθc, image_image, image_image]
      simp [κ]
    · rw [← hψf, ← e3, ← hθf, image_image, image_image]
      simp only [κ, Prod.map_def, tangentMap_symm_trans_apply (ψ 1)]
      simp only [tangentMap_trans_apply]
    · rw [← hψn, ← e4, ← hθn, image_image, image_image]
      simp only [κ, tangentMap_symm_trans_apply (ψ 1)]
      simp only [tangentMap_trans_apply]
  have hG'G₁' : H.TransverseIsotopic G' G₁' := hG'.transverseIsotopic_of_eq_self hκ hb'
    fun u y hy => by
      have h : (ψ 1).symm y ∉ O := fun h => hy (image_mono ball_subset_closedBall
        (by simpa using h.2))
      simp [κ, hθO u _ h]
  have hval : H.HasValue A G₁ d v (cabledValue A D d v) :=
    ⟨k, r, D, G, hGG₁.symm, hG, rfl⟩
  obtain ⟨k₂, r₂, D₂, G₂, hiso, hD₂, e⟩ := hval.of_isIsotopyTo_small hm hswitch hψ₁ hδ hsmall
    hG'G₁'.isTransverse.2
  exact e.trans (hU G₂ G' k₂ k' r₂ r' D₂ D' (hG'G₁'.trans hiso).symm hD₂ hG')

end Lasagna.HandleChart

end
