/-
Classes of a piece that vanish on a part of its edge.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ConnectedRim
import Canon.Sutured.Floer.Proofs.Product.GermParts

/-!
# Classes that vanish on a part of the edge

A map to the circle with a lift to the reals on a set that is onto in the piece on fundamental
groupoids has one on the piece.  If a piece has one filled suture and the filling has onto germs,
then a part of the edge of the piece is enough: the class extends to the filling and vanishes on its
part of the edge, which is that of the piece with a disc in place of an annulus.

## Main results

* `FurtherTheorems.ZeroSurgery.hasLiftOn_side_of_isGroupoidOnto`
* `FurtherTheorems.ZeroSurgery.hasLiftOn_side_of_part`
* `FurtherTheorems.ZeroSurgery.hasLiftOn_part_of_band`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured FarFloer.FibredDetection
open scoped Manifold ContDiff unitInterval Real

namespace FurtherTheorems.ZeroSurgery

/-- **Gluing.**  Lifts on two closed sets that differ by a constant on the intersection give one on
the union. -/
private theorem hasLiftOn_union_of_eq_add {X : Type*} [TopologicalSpace X] {g : X → Circle}
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) {θ η : X → ℝ} {d : ℝ} (hθ : ContinuousOn θ A)
    (hθg : ∀ x ∈ A, Circle.exp (θ x) = g x) (hη : ContinuousOn η B)
    (hηg : ∀ x ∈ B, Circle.exp (η x) = g x) (h1 : Circle.exp d = 1)
    (hd : ∀ x ∈ A, x ∈ B → θ x = η x + d) : HasLiftOn g (A ∪ B) := by
  classical
  have hB' : EqOn (fun x => if x ∈ A then θ x else η x + d) (fun x => η x + d) B := fun x hx => by
    by_cases hxA : x ∈ A
    · simp only [if_pos hxA, hd x hxA hx]
    · simp only [if_neg hxA]
  refine ⟨_, (hθ.congr fun x hx => if_pos hx).union_of_isClosed
    ((hη.add continuousOn_const).congr hB') hA hB, fun x hx => ?_⟩
  rcases hx with hx | hx
  · simp only [if_pos hx, hθg x hx]
  · exact (congrArg Circle.exp (hB' hx)).trans (by rw [Circle.exp_add, h1, mul_one, hηg x hx])

/-- Lifts on two closed sets with connected intersection give one on the union. -/
theorem hasLiftOn_union {X : Type*} [TopologicalSpace X] {g : X → Circle} {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : IsConnected (A ∩ B)) (h₁ : HasLiftOn g A)
    (h₂ : HasLiftOn g B) : HasLiftOn g (A ∪ B) := by
  obtain ⟨θ, hθ, hθg⟩ := h₁
  obtain ⟨η, hη, hηg⟩ := h₂
  obtain ⟨x₀, hx₀⟩ := hAB.nonempty
  have : PreconnectedSpace ↥(A ∩ B) := Subtype.preconnectedSpace hAB.isPreconnected
  refine hasLiftOn_union_of_eq_add hA hB hθ hθg hη hηg (d := θ x₀ - η x₀)
    (by rw [Circle.exp_sub, hθg _ hx₀.1, hηg _ hx₀.2, div_self']) fun x hxA hxB => ?_
  have := sub_eq_sub_of_exp_eq (a := fun y : ↥(A ∩ B) => θ y) (b := fun y : ↥(A ∩ B) => η y)
    (hθ.comp_continuous continuous_subtype_val fun y => y.2.1)
    (hη.comp_continuous continuous_subtype_val fun y => y.2.2)
    (fun y => (hθg y y.2.1).trans (hηg y y.2.2).symm) ⟨x, hxA, hxB⟩ ⟨x₀, hx₀⟩
  linarith

/-- The angle of a point of the circle, cut at one. -/
private theorem exp_arg_neg_add_pi (c : Circle) : Circle.exp (Complex.arg (-(c : ℂ)) + π) = c := by
  have h1 := Complex.norm_mul_exp_arg_mul_I (-(c : ℂ))
  rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
  rw [Circle.ext_iff, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, h1,
    Complex.exp_pi_mul_I]
  ring

/-- A map with a lift on a compact set that is embedded has one on the image. -/
theorem hasLiftOn_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Nonempty X] {K : Set X} {f : X → Y} {g : X → Circle} {G : Y → Circle} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hi : InjOn f K) (hG : ∀ x ∈ K, G (f x) = g x) (hl : HasLiftOn g K) :
    HasLiftOn G (f '' K) := by
  obtain ⟨θ, hθ, hθg⟩ := hl
  refine ⟨θ ∘ invFunOn f K, hθ.comp (continuousOn_invFunOn hK hf hi) fun y hy =>
    invFunOn_mem hy, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [comp_apply, hi.leftInvOn_invFunOn hx, hθg x hx, hG x hx]

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N}

/-- **Classes on an onto set.**  A map to the circle with a lift on a set that is onto in the piece
has a lift on the piece. -/
theorem hasLiftOn_side_of_isGroupoidOnto {A : Set N} (hA : IsGroupoidOnto A P.side)
    {g : N → Circle} (hg : ContinuousOn g P.side) (hl : HasLiftOn g A) : HasLiftOn g P.side := by
  obtain ⟨θ, hθ, hθg⟩ := hl
  have : LocallyPathConnectedSpace P.side := P.isCompactSide.locallyPathConnectedSpace
  have : PathConnectedSpace P.side :=
    pathConnectedSpace_iff_connectedSpace.2 (isConnected_iff_connectedSpace.1 P.isConnected)
  let f : C(P.side, Circle) :=
    ⟨fun x => g x, hg.comp_continuous continuous_subtype_val fun x => x.2⟩
  obtain ⟨b, hb⟩ := P.isConnected.nonempty
  obtain ⟨a, ha, -⟩ := hA.joined b hb
  obtain ⟨L, hL⟩ := Circle.exists_lift_of_forall_map_eq_one f ⟨a, hA.subset ha⟩ fun α => by
    induction α using Quotient.inductionOn with | _ γ
    obtain ⟨q, hq, hp, hq', h⟩ := hA.onto ha ha (γ.map continuous_subtype_val) fun t => (γ t).2
    refine (congrArg (FundamentalGroup.map f _) (Quotient.sound (s := Path.Homotopic.setoid _ _)
      h)).trans ((Circle.fundamentalGroupEquiv _).injective ?_)
    rw [map_one]
    exact (Circle.fundamentalGroupEquiv_apply_eq_iff ((q.subtypeMk hq').map f.continuous)
      ⟨fun t => θ (q t), hθ.comp_continuous q.continuous hq⟩ (fun t => hθg _ (hq t)) 0).2 (by simp)
  classical
  refine ⟨fun x => if hx : x ∈ P.side then L ⟨x, hx⟩ else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr fun x => by simp [domRestrict_apply]
  · simp only [dif_pos hx]
    exact hL _

variable [T2Space N] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ι : N → M} {γ : ℝ → M} {Q : Piece M}

omit [IsManifold (𝓡 3) ∞ N] [T2Space M] in
/-- The edge without the inside of the band about a filled suture is closed. -/
private theorem isClosed_edge_diff_band {x : N} {c : Circle × ℝ → N} {fp fm : ℂ → M}
    (h : IsCaps ι P Q x c fp fm) : IsClosed (P.edge \ c '' (univ ×ˢ Ioo (-1) 1)) := by
  have hT : IsCompact ((univ : Set Circle) ×ˢ Icc (-2 : ℝ) 2 \ univ ×ˢ Ioo (-1) 1) :=
    (isCompact_univ.prod isCompact_Icc).diff (isOpen_univ.prod isOpen_Ioo)
  have h1 := (hT.image_of_continuousOn (h.continuousOn.mono sdiff_subset)).isClosed
  have h2 : IsClosed (P.edge \ c '' (univ ×ˢ Ioo (-2) 2)) := by
    convert P.isCompact_edge.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
      h.isOpen.isClosed_compl using 1
    ext y
    simp
  convert h1.union h2 using 1
  ext y
  have hI : Ioo (-1 : ℝ) 1 ⊆ Icc (-2) 2 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun hy => or_iff_not_imp_right.2 fun hy2 => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ : y ∈ c '' (univ ×ˢ Ioo (-2) 2) := by_contra fun h => hy2 ⟨hy.1, h⟩
    exact ⟨q, ⟨⟨trivial, Ioo_subset_Icc_self hq.2⟩, fun h => hy.2 (mem_image_of_mem c h)⟩, rfl⟩
  · rintro (⟨q, hq, rfl⟩ | hy)
    · refine ⟨h.mapsTo hq.1, ?_⟩
      rintro ⟨q', hq', he⟩
      exact hq.2 (h.injOn ⟨trivial, hI hq'.2⟩ hq.1 he ▸ hq')
    · refine ⟨hy.1, fun h => hy.2 (image_mono (prod_mono_right fun t ht => ?_) h)⟩
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- **Classes on a part of the edge.**  If a piece has one filled suture and its filling has onto
germs, then a map to the circle with a lift on a part of the edge of the piece has one on the
piece. -/
theorem hasLiftOn_side_of_part [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M] (hQ : IsFilling ι γ P Q)
    (hf : IsConnected P.filled) (hG : IsGermOnto Q.height Q.sign) {g : N → Circle}
    (hg : ContinuousOn g P.side) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hl : HasLiftOn g {y | y ∈ P.edge ∧ 0 ≤ s * P.sign y}) : HasLiftOn g P.side := by
  -- the class extends to the filling
  obtain ⟨G, hGc, hGg⟩ := hQ.exists_extension hg (hl.mono fun y hy =>
    ⟨(P.filled_subset hy).1, by rw [(P.filled_subset hy).2, mul_zero]⟩)
  obtain ⟨e, η, c, fp, fm, k, hloc, hconst, -, -, hkeep, hQe, -⟩ := hQ.exists_handles
  obtain ⟨U, -, hPU, hιe, hιs, -⟩ := hQ.exists_nhds
  have hιi : InjOn ι P.side := (injOn_iff_injective.2 hιe.injective).mono hPU
  have hιc : ContinuousOn ι P.side := hιs.continuousOn.mono hPU
  obtain ⟨x₀, hx₀⟩ := hf.nonempty
  have : Nonempty N := ⟨x₀⟩
  have hcaps := (hloc x₀ hx₀).2.1
  have hsame (x) (hx : x ∈ P.filled) : c x = c x₀ ∧ fp x = fp x₀ ∧ fm x = fm x₀ :=
    (hconst x₀ hx₀ x (hf.isPreconnected.subset_connectedComponentIn hx₀ subset_rfl hx)).2.2
  -- the cap on the side of the part
  obtain ⟨f, hfc, hfi, hfe, hfs, hfQ⟩ : ∃ f : ℂ → M, ContinuousOn f (closedBall 0 1) ∧
      InjOn f (closedBall 0 1) ∧ f '' ball 0 1 ⊆ Q.edge ∩ (fp x₀ '' ball 0 1 ∪ fm x₀ '' ball 0 1) ∧
      f '' sphere 0 1 = ι '' (c x₀ '' (univ ×ˢ {s})) ∧ ∀ y, 0 ≤ s * Q.sign y →
        y ∈ fp x₀ '' ball 0 1 ∪ fm x₀ '' ball 0 1 → y ∈ f '' ball 0 1 := by
    obtain ⟨h1, h2, h3, h4⟩ := hcaps.cap_pos
    obtain ⟨h5, h6, h7, h8⟩ := hcaps.cap_neg
    rcases hs with rfl | rfl
    · refine ⟨fp x₀, h1, h2, subset_inter (image_subset_iff.2 fun w hw => (h3 hw).1)
        subset_union_left, h4, fun y hy h => h.resolve_right ?_⟩
      rintro ⟨w, hw, rfl⟩
      linarith [(h7 hw).2]
    · refine ⟨fm x₀, h5, h6, subset_inter (image_subset_iff.2 fun w hw => (h7 hw).1)
        subset_union_right, h8, fun y hy h => h.resolve_left ?_⟩
      rintro ⟨w, hw, rfl⟩
      linarith [(h3 hw).2]
  -- the part of the edge of the piece off the band
  set R : Set N := {y | y ∈ P.edge ∧ 0 ≤ s * P.sign y} with hR
  have hRK : IsCompact (R ∩ (P.edge \ c x₀ '' (univ ×ˢ Ioo (-1) 1))) :=
    P.isCompact_edge.of_isClosed_subset ((P.isCompact_edge.isClosed.inter
      (isClosed_le continuous_const (continuous_const.mul P.continuous_sign))).inter
        (isClosed_edge_diff_band hcaps)) fun y hy => hy.1.1
  set K : Set N := R ∩ (P.edge \ c x₀ '' (univ ×ˢ Ioo (-1) 1))
  have hKs : K ⊆ P.side := fun y hy => Piece.edge_subset_side hy.1.1
  have hdis (z) (hz : z ∈ K) : ι z ∉ f '' ball 0 1 := fun h =>
    (hkeep z hz.1.1 fun x hx => by rw [(hsame x hx).1]; exact hz.2.2).2 x₀ hx₀ (hfe h).2
  have hs2 : s ∈ Icc (-2 : ℝ) 2 := by rcases hs with rfl | rfl <;> norm_num
  have hs1 : s ∉ Ioo (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsK (z : Circle) : c x₀ (z, s) ∈ K := by
    have hE := hcaps.mapsTo (show (z, s) ∈ univ ×ˢ Icc (-2 : ℝ) 2 from ⟨trivial, hs2⟩)
    obtain ⟨h1, h2⟩ := hcaps.sign z s hs2
    refine ⟨⟨hE, ?_⟩, hE, ?_⟩
    · rcases hs with rfl | rfl
      · rw [one_mul]
        exact (h1.2 one_pos).le
      · have := h1.not.2 (by norm_num)
        linarith
    · rintro ⟨q, hq, he⟩
      exact hs1 ((show q.2 = s from congrArg Prod.snd (hcaps.injOn ⟨trivial,
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) one_le_two)) hq.2⟩
          ⟨trivial, hs2⟩ he)) ▸ hq.2)
  have hmeet : ι '' K ∩ f '' closedBall 0 1 = f '' sphere 0 1 := by
    refine Subset.antisymm ?_ (subset_inter ?_ (image_mono sphere_subset_closedBall))
    · rintro _ ⟨⟨z, hz, rfl⟩, w, hw, he⟩
      refine ⟨w, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hw)
        (not_lt.1 fun h => hdis z hz ⟨w, mem_ball_zero_iff.2 h, he⟩)), he⟩
    · rw [hfs]
      refine image_mono ?_
      rintro _ ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
      exact hsK z
  have hfcl : f '' closedBall 0 1 ⊆ Q.edge := by
    rintro _ ⟨w, hw, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
    · exact (hfe ⟨w, mem_ball_zero_iff.2 h, rfl⟩).1
    · obtain ⟨z, hz, hzw⟩ := (hmeet.ge ⟨w, mem_sphere_zero_iff_norm.2 h, rfl⟩).1
      rw [← hzw]
      exact (hkeep z hz.1.1 fun x hx => by rw [(hsame x hx).1]; exact hz.2.2).1
  have hl₁ : HasLiftOn G (ι '' K) := hasLiftOn_image hRK (hιc.mono hKs) (hιi.mono hKs)
    (fun x hx => hGg x (hKs hx)) (hl.mono inter_subset_left)
  have hl₂ : HasLiftOn G (f '' closedBall 0 1) := hasLiftOn_image (isCompact_closedBall 0 1) hfc hfi
    (fun _ _ => rfl) (hasLiftOn_of_homeomorph_closedBall ⟨Homeomorph.refl _⟩
      ((hGc.mono fun y hy => (hfcl hy).ge).comp hfc (mapsTo_image _ _)))
  have hlU := hasLiftOn_union (hRK.image_of_continuousOn (hιc.mono hKs)).isClosed
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hfc).isClosed
    (hmeet ▸ (isConnected_sphere (by simp [Complex.rank_real_complex]) 0 zero_le_one).image f
      (hfc.mono sphere_subset_closedBall)) hl₁ hl₂
  -- the part of the edge of the filling
  have hlQ : HasLiftOn G {y | y ∈ Q.edge ∧ 0 ≤ s * Q.sign y} := hlU.mono fun y hy => by
    rcases hQe y hy.1 with ⟨z, hz, rfl, hzc⟩ | ⟨x, hx, h⟩
    · refine .inl ⟨z, ⟨⟨hz, ?_⟩, hz, hzc x₀ hx₀⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hQ.sign z hz hy.1
      rcases hs with rfl | rfl
      · have := hy.2
        rw [one_mul] at this ⊢
        rcases this.eq_or_lt with h | h
        exacts [(h2.2 h.symm).ge, (h1.2 h).le]
      · have := h1.not.2 (by linarith [hy.2])
        linarith
    · rw [(hsame x hx).2.1, (hsame x hx).2.2] at h
      exact .inr (image_mono ball_subset_closedBall (hfQ y hy.2 h))
  obtain ⟨hm, hp⟩ := isGroupoidOnto_parts_of_isGermOnto Q hG
  have hGQ : HasLiftOn G Q.side := by
    rcases hs with rfl | rfl
    · exact hasLiftOn_side_of_isGroupoidOnto hp hGc (hlQ.mono fun y hy => ⟨hy.1, by
        linarith [hy.2]⟩)
    · exact hasLiftOn_side_of_isGroupoidOnto hm hGc (hlQ.mono fun y hy => ⟨hy.1, by
        linarith [hy.2]⟩)
  exact (hGQ.comp_mapsTo hιc fun x hx => hQ.subset (mem_image_of_mem ι hx)).congr hGg

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- **Classes in a band.**  If the rim of a sheet in a part of the edge runs in a band about the one
filled suture, in which the sheet climbs, then its class has a lift on that part. -/
theorem hasLiftOn_part_of_band {φ : N → ℂ} (hφ : P.IsSheet φ) (hf : IsConnected P.filled) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hb : P.HasBandRimOfWidth φ δ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : ∀ y ∈ P.rim φ, 0 ≤ s * P.sign y → y ∈ P.filledBand δ) :
    HasLiftOn (sheetClass φ) {y | y ∈ P.edge ∧ 0 ≤ s * P.sign y} := by
  obtain ⟨e, hes, he0⟩ := P.exists_band
  have := isCompact_iff_compactSpace.1 P.isCompact_sutures
  have hec : Continuous fun p => (e p : N) := continuous_subtype_val.comp e.continuous
  have hei : Injective fun p => (e p : N) := Subtype.val_injective.comp e.injective
  have hfo := P.isOpen_filled_sutures
  -- the band about the filled suture and the bands about the others
  set T : Set ↥(Icc (-1 : ℝ) 1) := {t | |(t : ℝ)| ≤ δ}
  have hT : IsClosed T := isClosed_le continuous_subtype_val.abs continuous_const
  set F : Set P.sutures := {p | (p : N) ∈ P.filled}
  set B : Set N := (fun p => (e p : N)) '' F ×ˢ T
  set B' : Set N := (fun p => (e p : N)) '' Fᶜ ×ˢ T
  have hBc : IsClosed B := ((hfo.2.prod hT).isCompact.image hec).isClosed
  have hBc' : IsClosed B' := ((hfo.1.isClosed_compl.prod hT).isCompact.image hec).isClosed
  have hdisj : Disjoint B B' := disjoint_left.2 fun _ ⟨p, hp, hpy⟩ ⟨q, hq, hqy⟩ =>
    hq.1 (hei (hpy.trans hqy.symm) ▸ hp.1)
  set Z : Set N := {z ∈ P.edge | |P.sign z| ≤ δ}
  have hZB : Z ⊆ B ∪ B' := fun z hz => by
    obtain ⟨p, hp⟩ := e.surjective ⟨z, hz.1, hz.2.trans hδ1⟩
    have hpz : (e p : N) = z := congrArg Subtype.val hp
    have hpT : p.2 ∈ T := by
      show |(p.2 : ℝ)| ≤ δ
      rw [← hes, hpz]
      exact hz.2
    by_cases hpF : p.1 ∈ F
    exacts [.inl ⟨p, ⟨hpF, hpT⟩, hpz⟩, .inr ⟨p, ⟨hpF, hpT⟩, hpz⟩]
  have hBZ : B ⊆ Z := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(e p).2.1, (hes p).symm ▸ hp.2⟩
  have hfB (x) (hx : x ∈ P.filled) : x ∈ B :=
    ⟨(⟨x, P.filled_subset hx⟩, ⟨0, by norm_num⟩), ⟨hx, by simp [T, hδ.le]⟩, he0 _⟩
  have hband : P.filledBand δ ⊆ B := by
    rintro y ⟨x, hx, hy⟩
    by_contra hyB
    have hsub := connectedComponentIn_subset Z x
    obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 (isPreconnected_connectedComponentIn (F := Z)
      (x := x)) B B' hBc hBc' (hsub.trans hZB) ⟨x, mem_connectedComponentIn (hBZ (hfB x hx)),
        hfB x hx⟩ ⟨y, hy, (hZB (hsub hy)).resolve_left hyB⟩
    exact disjoint_left.1 hdisj hz.1 hz.2
  -- the angle in the band
  obtain ⟨x₀, hx₀⟩ := hf.nonempty
  obtain ⟨θ, -, hθ, hθl, hθr, hθφ⟩ := hb.1 x₀ hx₀
  have hBx : B ⊆ connectedComponentIn Z x₀ := by
    refine (IsPreconnected.image (IsPreconnected.prod ?_ ?_) _ hec.continuousOn)
      |>.subset_connectedComponentIn (hfB x₀ hx₀) hBZ
    · rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert hf.isPreconnected
      exact Subset.antisymm (image_subset_iff.2 fun x hx => hx) fun x hx =>
        ⟨⟨x, P.filled_subset hx⟩, hx, rfl⟩
    · rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert isPreconnected_Icc (a := -δ) (b := δ)
      ext t
      exact ⟨fun ⟨u, hu, hut⟩ => hut ▸ abs_le.1 hu, fun ht =>
        ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, abs_le.2 ht, rfl⟩⟩
  have hsB (y) (hy : y ∈ B) : P.sign y ∈ Icc (-δ) δ := abs_le.1 (hBZ hy).2
  have hend (y) (hy : 0 ≤ s * P.sign y) (hyδ : |P.sign y| = δ) : P.sign y = s * δ := by
    rcases hs with rfl | rfl
    · rw [one_mul] at hy ⊢
      rwa [abs_of_nonneg hy] at hyδ
    · rw [abs_of_nonpos (by linarith)] at hyδ
      linarith
  have hcne : Circle.exp (θ (s * δ)) ≠ 1 := by
    rcases hs with rfl | rfl
    · rwa [one_mul]
    · rwa [neg_one_mul]
  -- off the band the sheet map is not one
  set R : Set N := {y | y ∈ P.edge ∧ 0 ≤ s * P.sign y}
  have hR : IsClosed R := P.isCompact_edge.isClosed.inter
    (isClosed_le continuous_const (continuous_const.mul P.continuous_sign))
  have hRs : R ⊆ P.side := fun y hy => Piece.edge_subset_side hy.1
  have hval (y) (hy : y ∈ P.side) : (sheetClass φ y : ℂ) = φ y := coe_sheetClass
    (hφ.norm_eq_one y hy)
  have hAB (y) (hy : y ∈ R ∩ ({z | δ ≤ |P.sign z|} ∪ B')) (hyB : y ∈ B) : P.sign y = s * δ :=
    hend y hy.1.2 (le_antisymm (hBZ hyB).2 (hy.2.resolve_right (disjoint_left.1 hdisj hyB)))
  have hA1 (y) (hy : y ∈ R ∩ ({z | δ ≤ |P.sign z|} ∪ B')) : φ y ≠ 1 := fun h1 => by
    have hyB := hband (h y ⟨hy.1.1, h1⟩ hy.1.2)
    have h2 := hθφ y (hBx hyB)
    rw [hAB y hy hyB, h1] at h2
    exact hcne (Subtype.ext h2.symm)
  refine (hasLiftOn_union_of_eq_add (hR.inter ((isClosed_le continuous_const
    P.continuous_sign.abs).union hBc')) hBc (hφ.continuousOn_arg_neg.mono fun y hy =>
      ⟨hRs hy.1, fun h' => hA1 y hy h'.2⟩) (fun y hy => ?_) (hθ.comp P.continuous_sign.continuousOn
        hsB) (fun y hy => Subtype.ext ?_)
    (d := Complex.arg (-(Circle.exp (θ (s * δ)) : ℂ)) + π - θ (s * δ)) ?_ fun y hyA hyB => ?_).mono
      fun y hy => ?_
  · rw [← hval y (hRs hy.1), exp_arg_neg_add_pi]
  · rw [hval y (Piece.edge_subset_side (hBZ hy).1), hθφ y (hBx hy)]
    rfl
  · rw [Circle.exp_sub, exp_arg_neg_add_pi, div_self']
  · rw [hθφ y (hBx hyB), comp_apply, hAB y hyA hyB]
    ring
  · by_cases hyB : y ∈ B
    · exact .inr hyB
    · refine .inl ⟨hy, or_iff_not_imp_left.2 fun h' => ?_⟩
      exact (hZB ⟨hy.1, (not_le.1 h').le⟩).resolve_left hyB

end FurtherTheorems.ZeroSurgery
