/-
Diffeomorphisms that turn a map to the circle by a real function.
-/
import Canon.Bridge.Proofs.Heegaard.Waldhausen.SphereIsotopy
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.EdgeDiscMotion

/-!
# Turned moves

A diffeomorphism which comes from an isotopy changes a map to the circle by the exponential of a
real function, the turn of the map along the tracks of the isotopy.  On a connected part of the edge
on which the map has no lift a point is moved with every prescribed turn.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsTurnedMove`

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isTurnedMove_linkMotion`
* `FurtherTheorems.ZeroSurgery.exists_isTurnedMove_apply_eq`
-/

noncomputable section

open Set Filter Function Metric Topology Canon Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {α : N → ℂ} {G : Set N} {T T' : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {w w' : N → ℝ}

/-- The diffeomorphism `T` keeps the height, moves only points of a compact part of `G` and turns
the map `α` on the piece by the function `w`, which is zero off that compact part. -/
structure IsTurnedMove (P : Piece N) (α : N → ℂ) (G : Set N) (T : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (w : N → ℝ) :
    Prop where
  height : ∀ x, P.height (T x) = P.height x
  exists_isCompact : ∃ L, IsCompact L ∧ L ⊆ G ∧ ∀ x ∉ L, T x = x ∧ w x = 0
  continuousOn : ContinuousOn w P.side
  turn : ∀ x ∈ P.side, α (T x) = α x * Circle.exp (w x)

namespace IsTurnedMove

/-- The identity does not turn. -/
theorem refl (P : Piece N) (α : N → ℂ) (G : Set N) :
    IsTurnedMove P α G (Diffeomorph.refl (𝓡 3) N ∞) fun _ => 0 :=
  ⟨fun _ => rfl, ⟨∅, isCompact_empty, empty_subset _, fun _ _ => ⟨rfl, rfl⟩⟩, continuousOn_const,
    fun x _ => by simp⟩

/-- Points of the piece stay in it. -/
theorem mem_side (h : IsTurnedMove P α G T w) {x : N} (hx : x ∈ P.side) : T x ∈ P.side :=
  (show 0 ≤ P.height x from hx).trans_eq (h.height x).symm

/-- Points off `G` are at rest. -/
theorem eq_of_notMem (h : IsTurnedMove P α G T w) {x : N} (hx : x ∉ G) : T x = x ∧ w x = 0 :=
  let ⟨_, _, hLG, hL⟩ := h.exists_isCompact
  hL x fun h => hx (hLG h)

/-- Points of `G` stay in it. -/
theorem mem_of_mem (h : IsTurnedMove P α G T w) {x : N} (hx : x ∈ G) : T x ∈ G :=
  by_contra fun hn => hn ((T.injective (h.eq_of_notMem hn).1).symm ▸ hx)

/-- The set in which points are moved may be larger. -/
theorem mono (h : IsTurnedMove P α G T w) {G' : Set N} (hG : G ⊆ G') : IsTurnedMove P α G' T w :=
  { h with exists_isCompact :=
      let ⟨L, hL, hLG, hLx⟩ := h.exists_isCompact
      ⟨L, hL, hLG.trans hG, hLx⟩ }

/-- The turns of two moves add up. -/
theorem trans (h : IsTurnedMove P α G T w) (h' : IsTurnedMove P α G T' w') :
    IsTurnedMove P α G (T.trans T') fun x => w x + w' (T x) := by
  obtain ⟨L, hL, hLG, hLx⟩ := h.exists_isCompact
  obtain ⟨L', hL', hLG', hLx'⟩ := h'.exists_isCompact
  refine ⟨fun x => (h'.height _).trans (h.height x), ⟨L ∪ L', hL.union hL', union_subset hLG hLG',
    fun x hx => ?_⟩, h.continuousOn.add (h'.continuousOn.comp T.continuous.continuousOn
      fun x => h.mem_side), fun x hx => ?_⟩
  · rw [mem_union, not_or] at hx
    show T' (T x) = x ∧ w x + w' (T x) = 0
    rw [(hLx x hx.1).1, (hLx x hx.1).2, (hLx' x hx.2).1, (hLx' x hx.2).2]
    exact ⟨rfl, zero_add 0⟩
  · show α (T' (T x)) = _
    rw [h'.turn _ (h.mem_side hx), h.turn x hx, Circle.exp_add, Circle.coe_mul, mul_assoc]

/-- A move turns the conjugate map the other way. -/
theorem conjugate (h : IsTurnedMove P α G T w) :
    IsTurnedMove P (fun x => conj (α x)) G T fun x => -w x := by
  obtain ⟨L, hL, hLG, hLx⟩ := h.exists_isCompact
  refine ⟨h.height, ⟨L, hL, hLG, fun x hx => ⟨(hLx x hx).1, by rw [(hLx x hx).2, neg_zero]⟩⟩,
    h.continuousOn.neg, fun x hx => ?_⟩
  rw [h.turn x hx, map_mul, Circle.exp_neg, Circle.coe_inv_eq_conj]

end IsTurnedMove

/-- Two numbers on the same side of a line through zero have their quotient off the half line
`(-∞, 0]`. -/
theorem div_mem_slitPlane {a b c : ℂ} (ha : 0 < (a * conj c).re) (hb : 0 < (b * conj c).re) :
    a / b ∈ Complex.slitPlane := by
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  have hb0 : b ≠ 0 := fun h0 => by simp [h0] at hb
  have h1 : a = ((a / b).re : ℂ) * b := by
    rw [show ((a / b).re : ℂ) = a / b from Complex.ext rfl h.2.symm, div_mul_cancel₀ _ hb0]
  rw [h1, mul_assoc, Complex.re_ofReal_mul] at ha
  exact ha.not_ge (mul_nonpos_of_nonpos_of_nonneg h.1 hb.le)

/-- The end of a homotopy from the constant one has a lift that is zero where the homotopy rests. -/
private theorem exists_lift_homotopy {A : Type*} [TopologicalSpace A] (H : C(I × A, Circle))
    (h : ∀ a, H (0, a) = 1) :
    ∃ w : C(A, ℝ), (∀ a, Circle.exp (w a) = H (1, a)) ∧ ∀ a, (∀ s, H (s, a) = 1) → w a = 0 := by
  have h0 : ∀ a, H (0, a) = Circle.exp (ContinuousMap.const A (0 : ℝ) a) := fun a => by simp [h]
  let L := Circle.isCoveringMap_exp.liftHomotopy H _ h0
  have hL : ∀ p, Circle.exp (L p) = H p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ h0)
  refine ⟨⟨fun a => L (1, a), L.continuous.comp (Continuous.prodMk_right _)⟩, fun a => hL _,
    fun a ha => ?_⟩
  exact (Circle.isCoveringMap_exp.const_of_comp (g := fun s => L (s, a))
    (L.continuous.comp (Continuous.prodMk_left _)) (fun s t => by rw [hL, hL, ha, ha]) 1 0).trans
      (Circle.isCoveringMap_exp.liftHomotopy_zero H _ h0 a)

/-- The end of a motion which keeps the height and moves only points of a compact part of `G` is a
turned move, without turn at the points at rest. -/
theorem exists_isTurnedMove_linkMotion (hα : Continuous α) (hα1 : ∀ x ∈ P.side, ‖α x‖ = 1)
    (S : LinkMotion (𝓡 3) N) (hh : ∀ s x, P.height (S.toFun s x) = P.height x) {L : Set N}
    (hL : IsCompact L) (hLG : L ⊆ G) (hSL : ∀ s, ∀ x ∉ L, S.toFun s x = x) :
    ∃ T w, IsTurnedMove P α G T w ∧ (∀ x, T x = S.toFun 1 x) ∧
      ∀ x, (∀ s, S.toFun s x = x) → w x = 0 := by
  have hs : ∀ s, ∀ x ∈ P.side, S.toFun s x ∈ P.side := fun s x hx =>
    (show 0 ≤ P.height x from hx).trans_eq (hh s x).symm
  let A : P.side → Circle := fun x => ⟨α x, mem_sphere_zero_iff_norm.2 (hα1 x x.2)⟩
  have hA : Continuous A := (hα.comp continuous_subtype_val).subtype_mk _
  let B : I × P.side → P.side := fun p => ⟨S.toFun p.1 p.2, hs _ _ p.2.2⟩
  have hB : Continuous B := (S.contMDiff_toFun.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  obtain ⟨w, hw, hw0⟩ := exists_lift_homotopy
    ⟨fun p : I × P.side => A (B p) / A p.2, (hA.comp hB).div' (hA.comp continuous_snd)⟩
    fun x => by
      show A (B (0, x)) / A x = 1
      rw [show B (0, x) = x from Subtype.ext (S.zero x), div_self']
  have hrest : ∀ x, (∀ s, S.toFun s x = x) → extend Subtype.val w 0 x = 0 := fun x hx => by
    by_cases hxs : x ∈ P.side
    · rw [show x = ((⟨x, hxs⟩ : P.side) : N) from rfl, Subtype.val_injective.extend_apply]
      refine hw0 _ fun s => ?_
      show A (B (s, _)) / A _ = 1
      rw [show B (s, ⟨x, hxs⟩) = ⟨x, hxs⟩ from Subtype.ext (hx s), div_self']
    · exact extend_apply' _ _ _ fun ⟨y, hy⟩ => hxs (hy ▸ y.2)
  refine ⟨⟨⟨S.toFun 1, S.invFun 1, S.left_inv 1, S.right_inv 1⟩, S.contMDiff_toFun_apply 1,
    S.contMDiff_invFun_apply 1⟩, extend Subtype.val w 0, ⟨hh 1, ⟨L, hL, hLG, fun x hx =>
      ⟨hSL 1 x hx, hrest x fun s => hSL s x hx⟩⟩, continuousOn_iff_continuous_domRestrict.2
        (w.continuous.congr fun x => (Subtype.val_injective.extend_apply _ _ x).symm),
    fun x hx => ?_⟩, fun _ => rfl, hrest⟩
  rw [show x = ((⟨x, hx⟩ : P.side) : N) from rfl, Subtype.val_injective.extend_apply, hw]
  exact (mul_div_cancel₀ (α (S.toFun 1 x)) fun h => by simpa [h] using hα1 x hx).symm

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- A point of the edge is moved to every point near it, with the turn given by the argument. -/
theorem exists_nhd_isTurnedMove (hα : Continuous α) (hα1 : ∀ x ∈ P.side, ‖α x‖ = 1) (hG : IsOpen G)
    {y₀ : N} (hy₀ : y₀ ∈ P.edge ∩ G) :
    ∃ V : Set N, IsOpen V ∧ y₀ ∈ V ∧ V ⊆ G ∧ IsPreconnected (P.edge ∩ V) ∧
      ∀ y ∈ P.edge ∩ V, ∀ y' ∈ P.edge ∩ V, α y' / α y ∈ Complex.slitPlane ∧
        ∃ T w, IsTurnedMove P α G T w ∧ T y = y' ∧ w y = Complex.arg (α y' / α y) := by
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have := hι.isManifold
  have h0 : ∀ x ∈ P.side, α x ≠ 0 := fun x hx h => by simpa [h] using hα1 x hx
  set W : Set N := G ∩ {x | 0 < (α x * conj (α y₀)).re}
  have hW : IsOpen W := hG.inter (isOpen_lt continuous_const
    (Complex.continuous_re.comp (hα.mul continuous_const)))
  have hy₀W : y₀ ∈ W := ⟨hy₀.2, by
    rw [mem_ofPred_eq, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (h0 y₀ (le_of_eq (Eq.symm hy₀.1)))⟩
  obtain ⟨χ, hχ, hχe, hχb, hχ0, hχW, -⟩ := exists_window (J := 𝓡 2)
    (x := (⟨y₀, hy₀.1⟩ : {y : N // P.height y = 0})) BoundarylessManifold.isInteriorPoint
    ((hW.preimage continuous_subtype_val).mem_nhds hy₀W)
  obtain ⟨V, hV, hVχ⟩ := isOpen_induced_iff.1 hχe.isOpen_range
  have hmem : ∀ y ∈ P.edge ∩ (V ∩ W), ∃ a, (χ a : N) = y := fun y hy => by
    obtain ⟨a, ha⟩ := hVχ.le (show (⟨y, hy.1⟩ : {y : N // P.height y = 0}) ∈ _ from hy.2.1)
    exact ⟨a, congrArg Subtype.val ha⟩
  have hmem' : ∀ a, (χ a : N) ∈ P.edge ∩ (V ∩ W) := fun a =>
    ⟨(χ a).2, hVχ.ge (mem_range_self a), hχW (mem_range_self a)⟩
  refine ⟨V ∩ W, hV.inter hW, ⟨hVχ.ge ⟨0, hχ0⟩, hy₀W⟩, fun x hx => hx.2.1, ?_,
    fun y hy y' hy' => ⟨div_mem_slitPlane hy'.2.2.2 hy.2.2.2, ?_⟩⟩
  · rw [show P.edge ∩ (V ∩ W) = range fun a => (χ a : N) from
      Subset.antisymm hmem (range_subset_iff.2 hmem')]
    exact isPreconnected_range (continuous_subtype_val.comp hχ.continuous)
  · obtain ⟨a, rfl⟩ := hmem y hy
    obtain ⟨b, rfl⟩ := hmem y' hy'
    obtain ⟨Θ, hΘ, hab⟩ := Manifold.exists_isSupportedFamily_apply_eq isOpen_univ
      isPreconnected_univ (mem_univ a) (mem_univ b)
    obtain ⟨T, L, hL, hLW, hTh, hTL, hTe⟩ := exists_linkMotion_edge hι hχe hχ hχb hΘ hW
      fun z => hχW (mem_range_self z)
    let F : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N := ⟨⟨T.toFun 1, T.invFun 1, T.left_inv 1, T.right_inv 1⟩,
      T.contMDiff_toFun_apply 1, T.contMDiff_invFun_apply 1⟩
    have hFs : ∀ x ∈ P.side, F x ∈ P.side := fun x hx =>
      (show 0 ≤ P.height x from hx).trans_eq (hTh 1 x).symm
    have hFL : ∀ x ∈ L, F x ∈ L := fun x hx => by_contra fun hn =>
      hn ((F.injective (hTL 1 _ hn)).symm ▸ hx)
    have hslit : ∀ x ∈ P.side, α (F x) / α x ∈ Complex.slitPlane := fun x hx => by
      by_cases hxL : x ∈ L
      · exact div_mem_slitPlane (hLW (hFL x hxL)).2 (hLW hxL).2
      · rw [show F x = x from hTL 1 x hxL, div_self (h0 x hx)]
        exact Complex.one_mem_slitPlane
    refine ⟨F, fun x => Complex.arg (α (F x) / α x), ⟨hTh 1, ⟨L, hL, hLW.trans inter_subset_left,
      fun x hx => ⟨hTL 1 x hx, ?_⟩⟩, fun x hx => ?_, fun x hx => ?_⟩, ?_, ?_⟩
    · rw [show F x = x from hTL 1 x hx]
      rcases eq_or_ne (α x) 0 with h | h <;> simp [h]
    · exact ((Complex.continuousAt_arg (hslit x hx)).comp (f := fun x => α (F x) / α x)
        ((hα.comp F.continuous).continuousAt.div hα.continuousAt (h0 x hx))).continuousWithinAt
    · have h1 := Complex.norm_mul_exp_arg_mul_I (α (F x) / α x)
      rw [norm_div, hα1 x hx, hα1 _ (hFs x hx), div_one, Complex.ofReal_one, one_mul] at h1
      rw [Circle.coe_exp, h1, mul_div_cancel₀ _ (h0 x hx)]
    · exact (hTe 1 a).trans (by rw [hab])
    · show Complex.arg (α (T.toFun 1 (χ a)) / α (χ a)) = _
      rw [hTe, hab]

/-- A positive turn is reached: the largest turns below one that is not would be a lift. -/
private theorem exists_isTurnedMove_of_pos (hα : Continuous α) (hα1 : ∀ x ∈ P.side, ‖α x‖ = 1)
    (hG : IsOpen G) (hc : IsPreconnected (P.edge ∩ G))
    (hn : ¬ ∃ θ : N → ℝ, ContinuousOn θ (P.edge ∩ G) ∧
      ∀ x ∈ P.edge ∩ G, (Circle.exp (θ x) : ℂ) = α x) {x₀ : N} (hx₀ : x₀ ∈ P.edge ∩ G) {r : ℝ}
    (hr : 0 < r) : ∃ T w, IsTurnedMove P α G T w ∧ w x₀ = r := by
  by_contra hno
  have hside : P.edge ⊆ P.side := fun x hx => le_of_eq (Eq.symm hx)
  have h0 : ∀ x ∈ P.side, α x ≠ 0 := fun x hx h => by simpa [h] using hα1 x hx
  let R : N → ℝ → Prop := fun y s => ∃ T w, IsTurnedMove P α G T w ∧ T x₀ = y ∧ w x₀ = s
  have hRr : ∀ y, ¬ R y r := fun y ⟨T, w, h, _, hw⟩ => hno ⟨T, w, h, hw⟩
  let A : N → Set ℝ := fun y => {s | R y s ∧ s < r}
  have hA0 : (0 : ℝ) ∈ A x₀ := ⟨⟨_, _, .refl P α G, rfl, rfl⟩, hr⟩
  -- turns are passed on to the points near by
  have hstep : ∀ y₀ ∈ P.edge ∩ G, ∃ V : Set N, IsOpen V ∧ y₀ ∈ V ∧ ∀ y ∈ P.edge ∩ V,
      ∀ y' ∈ P.edge ∩ V, α y' / α y ∈ Complex.slitPlane ∧
        ∀ s ∈ A y, s + Complex.arg (α y' / α y) ∈ A y' := fun y₀ hy₀ => by
    obtain ⟨V, hV, hyV, -, hVc, h⟩ := exists_nhd_isTurnedMove hα hα1 hG hy₀
    refine ⟨V, hV, hyV, fun y hy y' hy' => ⟨(h y hy y' hy').1, fun s hs => ?_⟩⟩
    have hR : ∀ z ∈ P.edge ∩ V, R z (s + Complex.arg (α z / α y)) := fun z hz => by
      obtain ⟨T, w, hT, hTx, hw⟩ := hs.1
      obtain ⟨-, T', w', hT', hTy, hw'⟩ := h y hy z hz
      exact ⟨_, _, hT.trans hT', (congrArg T' hTx).trans hTy, by rw [hw, hTx, hw']⟩
    refine ⟨hR y' hy', lt_of_not_ge fun hge => ?_⟩
    have hcont : ContinuousOn (fun z => s + Complex.arg (α z / α y)) (P.edge ∩ V) := fun z hz =>
      (continuousAt_const.add ((Complex.continuousAt_arg (h y hy z hz).1).comp
        (f := fun z => α z / α y) (hα.continuousAt.div continuousAt_const
          (h0 y (hside hy.1))))).continuousWithinAt
    obtain ⟨z, hz, hzr⟩ := hVc.intermediate_value hy hy' hcont
      (show r ∈ Icc (s + Complex.arg (α y / α y)) (s + Complex.arg (α y' / α y)) from
        ⟨by rw [div_self (h0 y (hside hy.1)), Complex.arg_one, add_zero]; exact hs.2.le, hge⟩)
    exact hRr z (hzr ▸ hR z hz)
  have hne : ∀ y ∈ P.edge ∩ G, (A y).Nonempty := fun y hy =>
    hc.induction₂' (fun x y => (A x).Nonempty → (A y).Nonempty) (fun x hx => by
      obtain ⟨V, hV, hxV, h⟩ := hstep x hx
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV)]
        with z hz hzV
      exact ⟨fun ⟨s, hs⟩ => ⟨_, (h x ⟨hx.1, hxV⟩ z ⟨hz.1, hzV⟩).2 s hs⟩,
        fun ⟨s, hs⟩ => ⟨_, (h z ⟨hz.1, hzV⟩ x ⟨hx.1, hxV⟩).2 s hs⟩⟩)
      (fun _ _ _ _ _ _ h h' hx => h' (h hx)) hx₀ hy ⟨0, hA0⟩
  have hbdd : ∀ y, BddAbove (A y) := fun y => ⟨r, fun s hs => hs.2.le⟩
  let M : N → ℝ := fun y => sSup (A y)
  have hM : ∀ y ∈ P.edge ∩ G, α y = α x₀ * Circle.exp (M y) := fun y hy => by
    have hcl : IsClosed {s : ℝ | α y = α x₀ * Circle.exp s} := isClosed_eq continuous_const
      (continuous_const.mul (continuous_subtype_val.comp Circle.exp.continuous))
    refine hcl.closure_subset_iff.2 ?_ (csSup_mem_closure (hne y hy) (hbdd y))
    rintro s ⟨⟨T, w, hT, rfl, rfl⟩, -⟩
    exact hT.turn x₀ (hside hx₀.1)
  have hloc : ∀ y₀ ∈ P.edge ∩ G, ∃ V : Set N, IsOpen V ∧ y₀ ∈ V ∧ ∀ y ∈ P.edge ∩ G ∩ V,
      α y / α y₀ ∈ Complex.slitPlane ∧ M y = M y₀ + Complex.arg (α y / α y₀) := fun y₀ hy₀ => by
    obtain ⟨V, hV, hyV, h⟩ := hstep y₀ hy₀
    refine ⟨V, hV, hyV, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := h y₀ ⟨hy₀.1, hyV⟩ y ⟨hy.1.1, hy.2⟩
    refine ⟨h1, le_antisymm (csSup_le (hne y hy.1) fun s hs => ?_) ?_⟩
    · have h3 := le_csSup (hbdd y₀) ((h y ⟨hy.1.1, hy.2⟩ y₀ ⟨hy₀.1, hyV⟩).2 s hs)
      rw [← inv_div, Complex.arg_inv, if_neg (Complex.mem_slitPlane_iff_arg.1 h1).1] at h3
      linarith
    · rw [← le_sub_iff_add_le]
      refine csSup_le (hne y₀ hy₀) fun s hs => ?_
      linarith [le_csSup (hbdd y) (h2 s hs)]
  refine hn ⟨fun y => Complex.arg (α x₀) + M y, fun y₀ hy₀ => ?_, fun y hy => ?_⟩
  · obtain ⟨V, hV, hyV, h⟩ := hloc y₀ hy₀
    have h1 : ContinuousAt (fun y => Complex.arg (α x₀) + (M y₀ + Complex.arg (α y / α y₀))) y₀ :=
      continuousAt_const.add (continuousAt_const.add
        ((Complex.continuousAt_arg (h y₀ ⟨hy₀, hyV⟩).1).comp (f := fun y => α y / α y₀)
          (hα.continuousAt.div continuousAt_const (h0 y₀ (hside hy₀.1)))))
    refine h1.continuousWithinAt.congr_of_eventuallyEq ?_ (by rw [← (h y₀ ⟨hy₀, hyV⟩).2])
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hyV)] with y hy hy'
    rw [(h y ⟨hy, hy'⟩).2]
  · have h1 := Complex.norm_mul_exp_arg_mul_I (α x₀)
    rw [hα1 x₀ (hside hx₀.1), Complex.ofReal_one, one_mul, ← Circle.coe_exp] at h1
    rw [Circle.exp_add, Circle.coe_mul, h1, hM y hy]

/-- **Every turn is reached.**  A point of a connected open part of the edge on which a map to the
circle has no lift is moved there with any given turn. -/
theorem exists_isTurnedMove_apply_eq (hα : Continuous α) (hα1 : ∀ x ∈ P.side, ‖α x‖ = 1)
    (hG : IsOpen G) (hc : IsPreconnected (P.edge ∩ G))
    (hn : ¬ ∃ θ : N → ℝ, ContinuousOn θ (P.edge ∩ G) ∧
      ∀ x ∈ P.edge ∩ G, (Circle.exp (θ x) : ℂ) = α x) {x₀ : N} (hx₀ : x₀ ∈ P.edge ∩ G) (r : ℝ) :
    ∃ T w, IsTurnedMove P α G T w ∧ w x₀ = r := by
  rcases lt_trichotomy 0 r with hr | rfl | hr
  · exact exists_isTurnedMove_of_pos hα hα1 hG hc hn hx₀ hr
  · exact ⟨_, _, .refl P α G, rfl⟩
  · obtain ⟨T, w, h, hw⟩ := exists_isTurnedMove_of_pos (α := fun x => conj (α x))
      (Complex.continuous_conj.comp hα) (fun x hx => by rw [RCLike.norm_conj, hα1 x hx]) hG hc
      (fun ⟨θ, hθ, h⟩ => hn ⟨fun x => -θ x, hθ.neg, fun x hx => by
        rw [Circle.exp_neg, Circle.coe_inv_eq_conj, h x hx, Complex.conj_conj]⟩) hx₀
      (neg_pos.2 hr)
    have h' := h.conjugate
    simp only [Complex.conj_conj] at h'
    exact ⟨T, _, h', by rw [hw, neg_neg]⟩

end FurtherTheorems.ZeroSurgery
