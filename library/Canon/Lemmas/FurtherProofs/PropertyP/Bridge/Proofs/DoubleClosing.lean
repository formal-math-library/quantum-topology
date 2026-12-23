/-
Doubles with surfaces as cylinders with two holes which are closed up by a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ClosedRing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.DoubleRing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.RingLetters
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StackNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SubDisc
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Invariance

/-!
# Closed cylinders from doubles

A double of the plane without two points and a surface is a ring.  So it is a cylinder with two
equal holes, whose ends are joined by a neck around the surface.  If the number of the double with
some copies of the surface is not zero, then neither is that with copies in the neck.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsPlaneCopy.isPoint`: surfaces over points of a copy.
* `FurtherProofs.PropertyP.SurfaceNeck.IsDouble.exists_isClosing`: the cylinder and the neck.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

section Copy

variable {K : SurfaceNeck} {F F' : Fin 2 → ℂ → ℂ} {O O' : Opens ℂ} {h : IsPlaneLabelling F O}
  {h' : IsPlaneLabelling F' O'} {X : Piece (Fin 2 → ℤˣ) pairTwist}

/-- Surfaces over points of a copy. -/
theorem SurfaceNeck.IsPlaneCopy.isPoint {σ : K.planePiece h → X} {χ : K.planePiece h' → X}
    {φ : ℂ → ℂ} {P : Set ℂ} (H : IsPlaneCopy σ χ φ P) (hσ : Piece.IsPart σ) (hχ : Piece.IsPart χ)
    (hP : IsOpen P) {c c' : X → ℂ} (hc : ∀ y, c (χ y) = (K.planeBase h' y).1)
    (hc' : ∀ x, c' (σ x) = (K.planeBase h x).1) {p : Place X} {w : ℂ} (hw : w ∈ O) (hwP : w ∈ P)
    (hp : p.IsPoint c (range χ) (φ w)) {κ : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ}
    (hκ : HasStrictFDerivAt κ L (φ w)) (hL : 0 < (conj (L 1) * L Complex.I).im)
    (hκφ : ∀ w ∈ O, w ∈ P → κ (φ w) = w) : p.IsPoint c' (range σ) w := by
  rw [← hκφ w hw hwP]
  refine hp.change hκ hL ?_ ?_
  · rintro _ ⟨y, rfl⟩ hy
    rw [hc] at hy
    obtain ⟨x, hx, hxb⟩ := H.exists_eq_copy hσ hχ hP hw hwP hy.symm
    refine ⟨?_, ⟨x, hx⟩, ?_⟩
    · rw [← hχ.isOpenEmbedding.continuousAt_iff, show c ∘ χ = fun y => (K.planeBase h' y).1 from
        funext hc]
      exact (continuous_fst.comp K.contMDiff_planeBase.continuous).continuousAt
    · have h1 : x ∈ planePart h ⟨P, hP⟩ := by
        show (K.planeBase h x).1 ∈ P
        rwa [hxb]
      filter_upwards [(hσ.isOpenEmbedding.isOpenMap _ (planePart h ⟨P, hP⟩).2).mem_nhds
        ⟨x, h1, hx⟩]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨z', hz', hzb⟩ := H.exists_eq hP (x := z) hz
      rw [← hz', hc, hzb, hz', hc', hκφ _ (planeBase_mem z) hz]
  · rintro _ ⟨x, rfl⟩ hx
    rw [hc', hκφ w hw hwP] at hx
    obtain ⟨y, hy, hyb⟩ := H.exists_eq hP (x := x) (hx.symm ▸ hwP)
    exact ⟨⟨y, hy⟩, by rw [← hy, hc, hyb, hx]⟩

end Copy

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {K : SurfaceNeck} {J : K × ℝ → N}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]} {a b : N → ℂ}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}

/-- **A double with letters is a cylinder with two equal holes**, which is closed up by a neck. -/
theorem SurfaceNeck.IsDouble.exists_isClosing {X : TwistedSpace} {O : Opens ℂ} {q ρ : ℝ}
    {h₀ : IsPlaneLabelling ![fun w => 1 - w, fun w => w] O} {χ : ℤˣ → K.planePiece h₀ → X.toPiece}
    (H : K.IsDouble X χ q ρ) (hX : X.IsConnected) {l : List (Place X.toPiece)}
    (hl : IsSeparated l) (hl0 : l ≠ []) (hln : number X l ≠ 0)
    (hlχ : ∀ p ∈ l, ∃ s, ∃ w ∈ O, ρ < ‖w‖ ∧ ‖w‖ < ρ⁻¹ ∧ p.IsPoint
      (Function.extend (χ s) (fun x => (K.planeBase h₀ x).1) 0) (range (χ s)) w)
    (hJ : IsCircleProduct J) (hF : K.IsTurnedFrame J f v) {p : N → K} (hp : ∀ q, p (J q) = q.1)
    {z : N → ℂ} (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) (hzc : IsCircleMap z)
    (hac : IsCircleMap a) (hbc : IsCircleMap b) (ha : IsSquareTimes univ (fun y => K.right (p y)) a)
    (hb : IsSquareTimes univ (fun y => K.left (p y) * z y) b) :
    ∃ (t t' : ℝ) (H₀ : IsStack a b [(t, z), (t', z)]) (Y : TwistedSpace)
      (j : (H₀.cylinder hf).piece → Y.toPiece) (k : K.piece → (Y.relabel swapSigns).toPiece)
      (c : ℝ), t < t' ∧ K.IsClosing J hf v H₀ j k c := by
  have hq := H.pos
  have hρ := H.radius_pos
  have hn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  let O₁ : Opens ℂ := ⟨{w | q * ρ < ‖w‖ ∧ ‖w‖ < ρ⁻¹ ∧ w ≠ 1 ∧ w ≠ q}, (isOpen_lt continuous_const
    continuous_norm).inter ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_ne.inter isOpen_ne))⟩
  let O₂ : Opens ℂ := ⟨{w | √q < ‖w‖ ∧ ‖w‖ < (q * √q)⁻¹ ∧ w ≠ 1 ∧ w ≠ (q : ℂ)⁻¹}, (isOpen_lt
    continuous_const continuous_norm).inter ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_ne.inter isOpen_ne))⟩
  have h₁ : IsPlaneLabelling ![fun w => (1 - w) * (1 - q / w), fun w => w] O₁ := by
    have h1 : ∀ w ∈ O₁, w ≠ 0 := fun w hw => norm_pos_iff.1 ((mul_pos hq hρ).trans hw.1)
    refine ⟨Fin.forall_fin_two.2 ⟨?_, contDiffOn_id⟩, Fin.forall_fin_two.2 ⟨fun w hw => ?_, h1⟩⟩
    · exact (contDiffOn_const.sub contDiffOn_id).mul (contDiffOn_const.sub
        (contDiffOn_const.mul (contDiffOn_id.inv h1)))
    · exact mul_ne_zero (sub_ne_zero.2 hw.2.2.1.symm) (sub_ne_zero.2 fun h => hw.2.2.2
        ((eq_div_iff (h1 w hw)).1 h ▸ (one_mul w).symm))
  have h₂ : IsPlaneLabelling ![fun w => (1 - w) * (1 - q * w), fun w => w] O₂ := by
    have h1 : ∀ w ∈ O₂, w ≠ 0 := fun w hw => norm_pos_iff.1 ((Real.sqrt_nonneg q).trans_lt hw.1)
    refine ⟨Fin.forall_fin_two.2 ⟨?_, contDiffOn_id⟩, Fin.forall_fin_two.2 ⟨fun w hw => ?_, h1⟩⟩
    · exact (contDiffOn_const.sub contDiffOn_id).mul (contDiffOn_const.sub
        (contDiffOn_const.mul contDiffOn_id))
    · exact mul_ne_zero (sub_ne_zero.2 hw.2.2.1.symm) (sub_ne_zero.2 fun h => hw.2.2.2
        (eq_inv_of_mul_eq_one_right h.symm))
  obtain ⟨Y, g, σ, τ, hg, hgs, hgC, H₁, H₂, hσ₁, hσ₂⟩ :=
    H.exists_isRing hX h₁ (fun w => Iff.rfl) h₂ fun w => Iff.rfl
  have hY := (hg.isConnected_iff hgs).1 hX
  obtain ⟨t, t', c, H₀, j, k, e₁, e₀, htt', ht'c, hc, hj, hjτ, hk, hk₁, hk₂, he₁, rfl, hkσ⟩ :=
    H₂.exists_isStack (hf := hf) hJ hF hp hz hzc hac hbc ha hb
  have hP₁ : IsOpen {w : ℂ | q / ρ < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hP₂ : IsOpen {w : ℂ | ‖w‖ < ρ} := isOpen_lt continuous_norm continuous_const
  have he : 0 < √q := Real.sqrt_pos.2 hq
  have hlog : ∀ x, ‖rayPlane e₁ (Real.log √q) (K.plane x)‖ = √q ↔ ‖K.plane x‖ = 1 := fun x => by
    have h1 : 0 < ‖rayPlane e₁ (Real.log √q) (K.plane x)‖ := norm_pos_iff.2
      (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (plane_ne_zero x))
    rw [← Real.log_injOn_pos.eq_iff h1 he, log_norm_rayPlane (plane_ne_zero x), add_eq_right,
      mul_eq_zero_iff_left he₁.ne', ← Real.log_one,
      Real.log_injOn_pos.eq_iff (norm_pos_iff.2 (plane_ne_zero x)) (mem_Ioi.2 one_pos)]
  refine ⟨t, t', H₀, Y, j, k, c, htt', {
    isConnected := hY
    isIn := hj
    isIn_neck := hk
    isConnected_cut := ?_
    isPolar_inner := hk₁
    isPolar_outer := hk₂
    notMem := fun {x} hx => ?_
    mem_Ioc := hc
    hole_le := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨htt'.le.trans ht'c, ht'c⟩
    exists_number_ne_zero := ?_ }⟩
  · let V : Opens Y.toPiece := ⟨(k '' {x | ‖K.plane x‖ = 1})ᶜ, (K.outside hk.isPart).2⟩
    have hV : ∀ y, y ∈ V ↔ ∀ x, σ x = y → ‖(K.planeBase h₁ x).1‖ ≠ √q := fun y => by
      constructor
      · intro hy x hx hxq
        have h1 : ‖(K.planeBase h₁ x).1 / √q‖ = 1 := by
          rw [norm_div, hxq, Complex.norm_real, Real.norm_of_nonneg he.le, div_self he.ne']
        obtain ⟨x', hx'⟩ : ((K.planeBase h₁ x).1 / √q, (K.planeBase h₁ x).2) ∈ range K.base := by
          rw [range_base]
          exact ⟨((Real.exp_lt_exp.2 neg_one_lt_zero).trans_eq Real.exp_zero).trans_eq h1.symm,
            h1.trans_lt (Real.one_lt_exp_iff.2 one_pos)⟩
        have h2 : K.plane x' = (K.planeBase h₁ x).1 / √q := congrArg Prod.fst hx'
        obtain ⟨y', hy', hyb⟩ := hkσ x'
        have h3 : K.planeBase h₁ y' = K.planeBase h₁ x := by
          have h3 := Complex.sq_norm ((K.planeBase h₁ x).1 / √q)
          rw [h1, one_pow, Complex.normSq_apply, ← sq, ← sq] at h3
          rw [hyb, hx', h2, rayPlane, ← h3, Real.log_one, mul_zero, zero_add, Real.exp_log he,
            mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 he.ne')]
        obtain ⟨e, he⟩ := planeBase_eq_iff.1 h3
        refine hy ⟨swapSigns.symm e • x', ?_, ?_⟩
        · show ‖K.plane _‖ = 1
          rw [plane, base_smul, ← plane, h2, h1]
        · rw [hk.isPart.map_smul, ← hy', ← hx, ← he, H₂.isPart.map_smul]
          show swapSigns (swapSigns.symm e) • σ y' = e • σ y'
          rw [swapSigns.apply_symm_apply]
      · rintro h1 ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyb⟩ := hkσ x
        exact h1 y hy (by rw [hyb]; exact (hlog x).2 hx)
    have hVg : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V := fun g y hy => (hV _).2 fun x hx => by
      have h1 := (hV y).1 hy (g⁻¹ • x) (by rw [H₂.isPart.map_smul, hx, inv_smul_smul])
      rwa [planeBase_smul] at h1
    have h1 := H₁.isConnected_compl_circle (fun w => Iff.rfl) H₂.isPart hσ₁ hσ₂ hVg hV
    exact fun U hU hUg => h1 U hU fun g x hx => by
      have h2 : swapSigns (swapSigns.symm g) • x ∈ U := hUg (swapSigns.symm g) x hx
      rwa [swapSigns.apply_symm_apply] at h2
  · obtain ⟨y, hy, hyb⟩ := hkσ x
    rw [hjτ, ← hy]
    exact H₂.notMem y (by rw [hyb]; exact (hlog x).2 hx)
  · have hll : List.Forall₂ (Place.IsImage g) l (l.map (Place.map hg)) :=
      List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => p.isImage_map hg)
    obtain ⟨ε, hε⟩ := isInvariant_number.part hX hg hgs hgC
    have h1 := H₂.number_places_ne_zero hY hk.isPart he₁ hkσ ((IsSeparated.of_isImage hg hll).1 hl)
      (fun p hp => ?_) (by
        rw [hε l _ hl hll]
        exact mul_ne_zero (by simp) hln)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_eq_zero_iff.not.2 hl0)
      rw [List.length_map, hm] at h1
      exact ⟨m, h1⟩
    obtain ⟨p, hpl, rfl⟩ := List.mem_map.1 hp
    obtain ⟨s, w, hw, hw₁, hw₂, hpw⟩ := hlχ p hpl
    have h2 := hpw.map hg
    rw [← range_comp] at h2
    have h3 : ∀ y, Function.extend g (Function.extend (χ s) (fun x => (K.planeBase h₀ x).1) 0) 0
        ((g ∘ χ s) y) = (K.planeBase h₀ y).1 := fun y =>
      (hg.injective.extend_apply _ _ _).trans ((H.isPart s).injective.extend_apply _ _ _)
    obtain ⟨h4, h5, h6, h7⟩ := H.mem_innerEdge (O₁ := O₁) (fun w => Iff.rfl) hw hw₂
    have h8 := H₂.isPart.injective.extend_apply (fun x => (K.planeBase h₁ x).1) 0
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨w, h4, hσ₁.isPoint H₂.isPart (H₁.isPart 1) hP₁ h3 h8 h4 ((H.mem_iff w).1 hw).1 h2
        (hasStrictFDerivAt_id w) (by simp) fun _ _ _ => rfl⟩
    · have hw0 : w ≠ 0 := norm_pos_iff.1 (hρ.trans hw₁)
      have h9 : HasStrictDerivAt (fun w : ℂ => q / w) (q * -(w ^ 2)⁻¹) w :=
        (hasStrictDerivAt_inv hw0).const_mul (q : ℂ)
      refine ⟨q / w, h5, hσ₂.isPoint H₂.isPart (H₁.isPart (-1)) hP₂ h3 h8 h5 h6 (by rwa [h7])
        (κ := fun w => q / w) (by rw [h7]; exact h9.hasStrictFDerivAt.restrictScalars ℝ) ?_ ?_⟩
      · set c := (q : ℂ) * -(w ^ 2)⁻¹ with hc
        have h10 : 0 < Complex.normSq c := Complex.normSq_pos.2
          (mul_ne_zero hq0 (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hw0))))
        show 0 < (conj (1 * c) * (Complex.I * c)).im
        rw [one_mul, mul_left_comm, ← Complex.normSq_eq_conj_mul_self]
        simpa using h10
      · exact fun w _ _ => div_div_cancel₀ hq0

end FurtherProofs.PropertyP
