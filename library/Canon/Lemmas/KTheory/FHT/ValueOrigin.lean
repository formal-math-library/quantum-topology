/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.OriginSplitting
import Canon.Lemmas.KTheory.FHT.PointCharacters
import Canon.Lemmas.KTheory.FHT.ValueTorus

/-!
# Classes of the coordinate space with the weights of a class of the origin

A combination of multiples by characters of a class of constant character, carried along the
line of an eigenvector of a splitting at the origin and extended by zero along an open embedding
that keeps the signs, is a multiple of the shift of every class of the origin whose weights for
that splitting are proportional to the combination times the weight of the eigenvector.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMap.signPush_lineK_eq_zsmul_shiftsDown`: the comparison.
-/

open InnerProductSpace LieStrata Topology Function Set
open scoped ZeroAtInfty Matrix.Norms.Operator

noncomputable section

namespace KTheory.CompactOperatorBundle.IsBundleMap

variable {K ι κ G X Q H P P' PG : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Q] [MulAction K Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction K P] [TopologicalSpace P']
  [MulAction K P'] [TopologicalSpace PG] [MulAction G PG]
  {τ : CompactOperatorBundle K (WithTrivialAction K (ι → ℝ)) H P}
  {τ' : CompactOperatorBundle K (WithTrivialAction K (ι → ℝ)) H P'}
  {τG : CompactOperatorBundle G X H PG}
  {h : WithTrivialAction K (ι → ℝ) → WithTrivialAction K (ι → ℝ)} {F : P' → P}
  (hb : IsBundleMap τ' τ h F) (ho : IsOpenEmbedding h)
  (hsign : ∀ y i, SignType.sign ((h y).out i) = SignType.sign (y.out i))
  (σ : CompactOperatorBundle K (WithTrivialAction K (ι → ℝ)) ℂ Q) {E : P' → H →L[ℂ] H}
  (hE : τ'.IsInvariantProjection E) {a₀ : (κ → ℝ) → K} (hsurj : Surjective a₀)
  {a : (κ → ℝ) → G} {inc : K →* G} (ha₀ : ∀ y, inc (a₀ y) = a y)
  {l : List ι} (hl : l.Nodup) (hmem : ∀ i, i ∈ l) {j m : ℕ} (hj : j + l.length = 2 * m)

include hb ho hsign hE hsurj ha₀

-- the twistings of the restrictions to boxes are unfolded when classes are compared
set_option maxHeartbeats 800000 in
/-- **Classes with proportional weights are proportional.** -/
theorem signPush_lineK_eq_zsmul_shiftsDown {FG : P → PG} {c₀ : X}
    (hF : IsPointMap (τ.restrict (coordBox (axisBox l.toFinset univ))) τG inc
      (fun p => FG p.1) c₀)
    {S : τG.TorusSplitting a} (hS : S.point = c₀) {v : H} (hv : ‖v‖ = 1) {μ : κ → ℤ}
    (heig : ∀ y, (S.rep y : H →L[ℂ] H) v = (weightExp μ y : ℂ) • v)
    (hEv : ∀ p : τ'.frames (coordBox (G := K) (axisBox l.toFinset univ)),
      FG (F p.1) = S.frame → E p.1 = rankOne ℂ v v)
    {ε : ℤ} {z : (AlgAction.scalarMatrixAction K).k0}
    (hz : ∀ k, equivariantK0.character k (AlgAction.scalarClass K
      (z : equivariantK0 (AlgAction.scalarMatrixAction K).unitAction)) = (ε : ℂ))
    {A : Type*} [Fintype A] (b : A → ℤ) (χ : A → (K →* ℂ)) (hχ : ∀ t, Continuous (χ t))
    {g : (κ → ℤ) →₀ ℤ} {δ : ℤ}
    (hsum : ∀ y, ∑ t, (b t : ℂ) * ((weightExp μ y : ℂ) * χ t (a₀ y)) =
      δ * g.sum fun μ k => (k : ℂ) * weightExp μ y)
    (u : τ.PartK (coordBox (axisBox l.toFinset univ)) (j + l.length))
    (hu : haveI := subsingleton_coordBox_axisBox (G := K) (Z := l.toFinset) fun i =>
        List.mem_toFinset.2 (hmem i)
      ∀ p₀, HasPointWeights a S.toClass inc (fun p => FG p.1) p₀
        ((τ.restrict (coordBox (axisBox l.toFinset univ))).pointEquiv p₀ hj u).1 g) :
    hb.signPush ho hsign (isSignSet_axisBox ∅) j
        (hE.lineK σ _ j (∑ t, b t • twistPart (hχ t) σ _ j (σ.coordClass hl hmem hj z))) =
      (ε * δ) • τ.shiftsDown l hl j u := by
  have := subsingleton_coordBox_axisBox (G := K) (Z := l.toFinset) fun i =>
    List.mem_toFinset.2 (hmem i)
  let O : SubMulAction K (WithTrivialAction K (ι → ℝ)) := coordBox (axisBox l.toFinset univ)
  let o : WithTrivialAction K (ι → ℝ) := WithTrivialAction.mk 0
  have hoO : o ∈ O := fun i => by simp [axisBox, List.mem_toFinset.2 (hmem i)]; rfl
  refine (hF.exists_torusSplitting ⟨o, hoO⟩ ha₀ S hS).elim fun T hT => ?_
  refine (τ'.surjective_proj o).elim fun q hq => ?_
  have hho : h o ∈ O :=
    (mem_coordBox_iff_of_sign hsign (isSignSet_axisBox l.toFinset) o).2 hoO
  have hfib : τ.proj (F q) = τ.proj T.frame.1 :=
    (hb.proj_map q).trans ((congrArg h hq).trans
      (congrArg Subtype.val (Subsingleton.elim (⟨h o, hho⟩ : O) ⟨_, T.frame.2⟩)))
  refine (τ.exists_act_eq (F q) T.frame.1 hfib).elim fun w hw => ?_
  have hqO : τ'.proj (τ'.act q w) ∈ O := by rw [τ'.proj_act, hq]; exact hoO
  let p : τ'.frames O := ⟨τ'.act q w, hqO⟩
  have hp : F p.1 = T.frame.1 := (hb.map_act q w).trans hw
  refine (hb.exists_origin_weights_signPush ho hsign σ hl hmem hj hE hsurj hz b χ hχ).elim
    fun u' hu' => ?_
  refine hu'.1.trans (Eq.trans (congrArg (τ.shiftsDown l hl j) ?_) (map_zsmul _ _ _))
  refine eq_of_character_lift_eq hsurj T hj fun y => ?_
  have h₁ := hu'.2 T p hp hv (fun y => (congrFun hT.2 y).symm ▸ heig y)
    (hEv p ((congrArg FG hp).trans hT.1)) y
  have h₂ := (hu T.frame).character_lift ha₀ rfl hT.1 hT.2 y
  refine h₁.trans (Eq.trans ?_ (congrArg (equivariantK0.character (T.lift y))
      (congrArg Subtype.val (map_zsmul ((τ.restrict O).pointEquiv T.frame hj) (ε * δ) u))).symm)
  refine Eq.trans ?_ (map_zsmul (equivariantK0.character (T.lift y)) (ε * δ) _).symm
  rw [hsum, zsmul_eq_mul]
  refine Eq.trans ?_ (congrArg (((ε * δ : ℤ) : ℂ) * ·) h₂).symm
  push_cast
  ring

end KTheory.CompactOperatorBundle.IsBundleMap
