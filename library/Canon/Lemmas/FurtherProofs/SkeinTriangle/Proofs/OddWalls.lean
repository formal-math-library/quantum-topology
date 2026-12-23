/-
The insides of walls round two changes of the example.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.OddWall
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Proofs.OddInside
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusBallAngles
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusHost

/-!
# Walls round two changes of the example

In the example of the three changes a wall goes round the last two changes or round the first two.
Complete data inside of the wall then have solutions of positive dimension only.  For the last two
changes this is the parity of the inside.  The first two changes are the last two changes of another
example, where the ball is turned.

## Main results

* `FurtherProofs.SkeinTriangle.IsAngular.exists_hasDimensionsAlong_one`: the last two changes.
* `FurtherProofs.SkeinTriangle.IsAngular.exists_hasDimensionsAlong_one_of_first`: the first two
  changes.
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open InstantonKnot.Join (lateEnd)
open SingularCube Orbifold OrbifoldSpace Bordism SliceType

-- shortcuts
local instance : IsManifold (𝓡 3) ∞ CircleSphere := inferInstance
local instance : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (ℝ × CircleSphere) := inferInstance

/-- The inner part of the place lies in the place. -/
private theorem innerPlace_subset_place {ε m : ℝ} (hm : 3 ≤ m) : innerPlace ε ⊆ place ε m := by
  rintro x (hx | ⟨p, ⟨h1, h2⟩, rfl⟩)
  · exact .inl ((show ‖x.2‖ < 9 / 10 from hx).le.trans (by norm_num))
  · have h3 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    obtain h4 | h4 := lt_or_ge 0 (p 1)
    · exact .inr ⟨p, .inl (abs_le_of_sq_le_sq' (by nlinarith) (by linarith)).2, rfl⟩
    obtain h5 | h5 := le_or_gt (-1) (2 * ε * p 1)
    · exact .inr ⟨p, .inr ⟨h4, h5, by linarith [abs_nonneg (p 1)]⟩, rfl⟩
    · refine .inl ?_
      rw [mem_ofPred_eq, ← tonguePoint_smul, norm_tonguePoint, Real.exp_le_one_iff,
        PiLp.smul_apply, smul_eq_mul]
      linarith

/-- The four fibres with their equation. -/
private theorem exists_torusLink : ∃ C : ConeStructure (𝓡 3) CircleSphere,
    ∀ k, ∀ y ∈ C.source k, IsConformalAt (𝓡 3) (C.equation k) torusEquation y :=
  ⟨{  zeros := {y | ∃ i, corner i = y.2}
      Index := Unit
      source := fun _ => univ
      equation := fun _ => torusEquation
      isEquationSystem := isEquation_torusEquation.isEquationSystem fun _ => isOpen_univ
      exists_mem_source := fun _ => ⟨(), trivial⟩ }, fun _ y _ => .refl _ y⟩

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {ι : Type}
  {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {Q : SaddleEquations}

/-- The ball of the example with the angles of the matrices. -/
private theorem IsAngular.exists_isTorusBall (hQ : IsAngular h U f Q) : ∃ B, IsTorusBall B ∧
    ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q := by
  obtain ⟨B, hB, h1⟩ := exists_isTorusBall_isConformalAt hQ.isSaddleRadius hQ.isEquationSystem
    hQ.subset_iUnion hQ.exists_isRootAt
  refine ⟨B, hB, fun q => ?_⟩
  by_cases hq : q ∈ longArcs
  · obtain ⟨i, hi⟩ := mem_iUnion.1
      (hQ.subset_iUnion ((saddleMap_mem_cone_iff hQ.isSaddleRadius q).2 hq))
    exact (h1 i q hi).trans (hQ.isConformalAt_still hi).symm
  · exact .of_ne_zero (.of_forall hB.isEquation.contMDiff)
      (.of_forall (Q.isEquation_still 2).contMDiff) (mt (hB.isEquation.eq_zero_iff q).1 hq)
        (mt ((Q.isEquation_still 2).eq_zero_iff q).1 hq)

/-- **A wall in another four-orbifold.**  The wall and its inside lie in the inner part of a place
which is contained in another four-orbifold as well. -/
private theorem exists_isLevelNeck {ε : ℝ} (hε : 0 < ε)
    {D D' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
    {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
    {R' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D') 4}
    {G' : QuaternionBundle R'} {i : OpenPartialHomeomorph (ConeManifold D) (ConeManifold D')}
    {W : ConeManifold D → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hi : R.IsPositive R' i)
    (hW : ∀ x p q, W x (p * q) = W x p * W x q) (hG : G.IsCovered G'.toMetricBundle i W)
    {Ψ Ψ' : Circle × ℂ → CircleSphere} (hΨ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ)
    (hΨi : Injective Ψ) (hΨ' : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ')
    (hΨi' : Injective Ψ') {a b : ℝ}
    (hiΨ : ∀ t ∈ Ioo a b, ∀ w ∈ innerPlace ε, (t, Ψ w) ∈ i.source ∧ i (t, Ψ w) = (t, Ψ' w))
    -- an isomorphic bundle
    {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
    [MeasurableSpace (Remodel c₀ (ConeManifold D))] [BorelSpace (Remodel c₀ (ConeManifold D))]
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) 4}
    {F : QuaternionBundle T} {V₀ : Remodel c₀ (ConeManifold D) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hT : (R.remodel c₀).IsPositive T (.refl _)) (hV₀ : ∀ x p q, V₀ x (p * q) = V₀ x p * V₀ x q)
    (hF : (G.remodel c₀).IsCovered F.toMetricBundle (.refl _) V₀)
    -- the wall
    {r : ℝ} (hr : 0 ≤ r) {H : FloerSlice} (hH : H.IsEven) {J : Wall F H.datum r}
    (hJ : ∀ x : ℝ × CircleSphere, x ∈ J.core ∨ J.place x ≤ 0 →
      x.1 ∈ Ioo a b ∧ x.2 ∈ Ψ '' innerPlace ε) :
    ∃ (e : OpenPartialHomeomorph (ℝ × H.Space) (ConeManifold D')) (n : _)
      (φ : ℝ × CircleSphere → ℝ), IsLevelNeck G' H e n φ ∧
        (∀ x, φ x ≤ 1 → x.1 ∈ Ioo a b ∧ x.2 ∈ Ψ' '' innerPlace ε) ∧
        (∀ t w, (t, Ψ w) ∉ J.core ∧ J.place (t, Ψ w) < 0 → φ (t, Ψ' w) < -1) ∧
        ∀ {A : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => H)} {a S},
          A.IsPart G' {x | φ x < 0} (Sum.rec (fun k => k.elim) fun k => k.elim)
            (Sum.rec (fun k => k.elim) fun _ => lateEnd e)
            (Sum.rec (fun k => k.elim) fun k => k.elim)
            (Sum.rec (fun k => k.elim) fun _ p => n (-(1 + p.1)⁻¹, p.2)) a S → A.HasParity 1 →
          ∀ {X : WallPart (fun _ : Unit => J) fun _ => 1} {V : Family X.bundle Unit} {b : ℝ},
            X.IsComplete V b → V.HasDimensionsAlong X.ends ⊤ 1 := by
  have hr4 : 0 < r + 4 := by linarith
  have hJc {x : ℝ × CircleSphere} (hx : x ∉ J.core) : r + 4 ≤ |J.place x| :=
    not_lt.1 fun h3 => hx (J.target_subset (J.mem_target_iff.2 h3))
  have hJp {x : ℝ × CircleSphere} (hx : J.place x < r + 4) :
      x.1 ∈ Ioo a b ∧ ∃ w ∈ innerPlace ε, Ψ w = x.2 :=
    hJ x (or_iff_not_imp_left.2 fun h3 => by
      rcases le_abs.1 (hJc h3) with h3 | h3 <;> linarith)
  obtain ⟨κ, hκ⟩ := (isCompact_place hε 3).exists_bound_of_continuousOn (f := Prod.snd)
    continuousOn_snd
  obtain ⟨g, hg, hgv, hgr⟩ := exists_level (g := fun x => J.place x / (r + 4)) (r := κ)
    hΨ.contMDiff.continuous hΨ'.contMDiff.continuous hΨi' hΨ'.isOpenMap
    (J.continuous_place.div_const _) fun t x hx => not_lt.1 fun h3 => by
      obtain ⟨-, w, hw, hwx⟩ := hJp ((div_lt_one hr4).1 h3)
      obtain rfl := hΨi hwx
      exact hx.not_ge (hκ _ (innerPlace_subset_place le_rfl hw))
  have hgx {x : ℝ × CircleSphere} (hx : g x < 1) : ∃ w ∈ innerPlace ε, Ψ' w = x.2 ∧
      x.1 ∈ Ioo a b ∧ J.place (x.1, Ψ w) = (r + 4) * g x := by
    obtain ⟨w, hw⟩ := hgr x hx
    have h3 : g x = min (J.place (x.1, Ψ w) / (r + 4)) 1 :=
      (congrArg (fun y => g (x.1, y)) hw.symm).trans (hgv x.1 w)
    have h4 : J.place (x.1, Ψ w) / (r + 4) < 1 :=
      (min_lt_iff.1 (h3 ▸ hx)).resolve_right (lt_irrefl 1)
    obtain ⟨h5, w', hw', h6⟩ := hJp ((div_lt_one hr4).1 h4)
    obtain rfl := hΨi h6
    exact ⟨w', hw', hw, h5, by rw [h3, min_eq_left h4.le, mul_div_cancel₀ _ hr4.ne']⟩
  have h3 := G.isIdentification_remodel c₀
  have h4 := J.exists_isLevelNeck_of_isCovered (δ := (r + 4) / 2) (φ := fun x => 2 * g x) hr hH
    (ConeManifold.isLocallyDouble (D := D))
    (hi.symm.trans (h3.toIsIdentification.isPositive.trans hT)) (fun x p q => ?_)
    (hG.symm.trans (h3.isCovered.trans hF)) (by linarith) (by linarith) (hg.const_mul 2)
    (fun x hx => ?_) fun y hy => ?_
  · obtain ⟨e, n, he, hA⟩ := h4
    refine ⟨e, n, _, he, fun x hx => ?_, fun t w hw => ?_, hA⟩
    · have hx : 2 * g x ≤ 1 := hx
      obtain ⟨w, hw, hwx, ht, -⟩ := hgx (by linarith : g x < 1)
      exact ⟨ht, w, hw, hwx⟩
    · have h4 : J.place (t, Ψ w) ≤ -(r + 4) := by
        rcases le_abs.1 (hJc hw.1) with h4 | h4 <;> linarith [hw.2]
      have h5 : g (t, Ψ' w) ≤ -1 := (hgv t w).trans_le ((min_le_left _ _).trans
        ((div_le_iff₀ hr4).2 (by linarith)))
      show 2 * g (t, Ψ' w) < -1
      linarith
  · have h4 : (W (i.symm x)).symm (p * q) = (W (i.symm x)).symm p * (W (i.symm x)).symm q :=
      (W (i.symm x)).injective (by simp [hW])
    exact (congrArg _ h4).trans (hV₀ _ _ _)
  · have hx : 2 * g x < 1 := hx
    obtain ⟨w, hw, hwx, ht, hp⟩ := hgx (by linarith : g x < 1)
    obtain ⟨h4, h5⟩ := hiΨ x.1 ht w hw
    have h6 : i (x.1, Ψ w) = x := h5.trans (Prod.ext rfl hwx)
    have h7 : i.symm x = (x.1, Ψ w) := (congrArg i.symm h6).symm.trans (i.left_inv h4)
    refine ⟨⟨h6 ▸ i.map_source h4, ⟨trivial, trivial⟩⟩, ?_⟩
    show J.place (i.symm x) = _
    rw [h7, hp]
    ring
  · obtain ⟨ht, w, hw, hwy⟩ := hJp (by linarith : J.place y < r + 4)
    obtain ⟨h4, h5⟩ := hiΨ _ ht w hw
    have h6 : (y.1, Ψ w) = y := Prod.ext rfl hwy
    rw [h6] at h4 h5
    refine ⟨⟨⟨trivial, trivial⟩, h4⟩, ?_⟩
    show J.place y = (r + 4) / 2 * (2 * g (i y))
    rw [h5, hgv, h6, min_eq_left ((div_le_one hr4).2 (by linarith))]
    field_simp

/-- **The same changes in two places.**  The first two changes of one example are the last two
changes of another one, where the ball is turned. -/
private theorem IsAngular.exists_isCovered (hQ : IsAngular h U f Q) {c : ZMod 3} {ε m : ℝ}
    (hε : 0 < ε) (hm : 5 ≤ m) (hεm : 2 * ε * m < 1)
    {B B' : EuclideanSpace ℝ (Fin 3) → CircleSphere}
    {S S' : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ τ' : Fin 3 → ℝ}
    {D D' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
    {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
    {R' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D') 4}
    {G' : QuaternionBundle R'} {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}
    {j' : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D')}
    (hG : IsTripleStep Q B S τ G j) (hG' : IsTripleStep Q B' S' τ' G' j') (hB : IsTorusBall B)
    (hB' : IsTorusBall B') (hBQ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
    (hBQ' : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B') (Q.still 2) q)
    {C C' : ConeStructure (𝓡 3) CircleSphere}
    (hC : ∀ k, ∀ y ∈ C.source k, IsConformalAt (𝓡 3) (C.equation k) torusEquation y)
    (hC' : ∀ k, ∀ y ∈ C'.source k, IsConformalAt (𝓡 3) (C'.equation k) torusEquation y)
    {Ψ Ψ' : Circle × ℂ → CircleSphere} {ρ ρ' : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΨ : IsHost (X := torusSlice.Slice) torusSlice.bundle S C (.refl CircleSphere) ε m Ψ)
    (hΨ' : IsHost (X := torusSlice.Slice) torusSlice.bundle S' C' (.refl CircleSphere) ε m Ψ')
    (hρ : IsTongueEnd (B ∘ Knot.saddleTurn c) ε m Ψ ρ)
    (hρ' : IsTongueEnd (B' ∘ Knot.saddleTurn (c - 1)) ε m Ψ' ρ') (h₁ : τ 2 + 1 < τ 1)
    (h₀ : τ 1 + 5 ≤ τ 0) (h₂' : τ' 2 = τ 2 - 10) (h₁' : τ' 1 = τ 2) (h₀' : τ' 0 = τ 1) :
    ∃ (i : OpenPartialHomeomorph (ConeManifold D) (ConeManifold D'))
      (W : ConeManifold D → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), R.IsPositive R' i ∧
        (∀ x p q, W x (p * q) = W x p * W x q) ∧ G.IsCovered G'.toMetricBundle i W ∧
        ∀ t ∈ Ioo (τ 2 - 4) (τ 1 + 5), ∀ w ∈ innerPlace ε,
          (t, Ψ w) ∈ i.source ∧ i (t, Ψ w) = (t, Ψ' w) := by
  obtain ⟨hP, hD, hGh⟩ := hG.isHostChange hQ hB hBQ hC (by linarith) hΨ hρ (a := τ 2 - 10)
    (b := τ 0 + 1) (by linarith) le_rfl
  obtain ⟨hP', hD', hGh'⟩ := hG'.isHostChange hQ hB' hBQ' hC' (by linarith) hΨ' hρ'
    (a := τ 2 - 10) (b := τ 0 + 1) h₂'.ge (by linarith)
  obtain ⟨e, V, he, hV, hVc, heq, hes, hf⟩ := hΨ.exists_isCovered hε (by linarith) hεm hΨ' (r := 1)
    (by linarith) fun p hp hp' k l hk hl =>
      ((hP p k hp' hk).trans (Q.isConformalAt_still _ _ hp)).trans (hP' p l hp' hl).symm
  obtain ⟨i, W, _, hi, hW, hic, -, his, -, hit⟩ := hGh.exists_isCovered hε (by linarith) hΨ hΨ' hGh'
    he hV hVc heq
    (fun x hx hx' => hes x hx (mt (fun h => image_mono ball_subset_closedBall h) hx')) hf
    (Z := {x | x.1 ∉ Ioo (τ 2 - 4) (τ 1 + 5)}) (isOpen_Ioo.preimage continuous_fst).isClosed_compl
    fun t _ p hp ht k l hk hl => by
      replace ht : t ∈ Ioo (τ 2 - 4) (τ 1 + 5) := not_not.1 ht
      obtain h3 | h3 := lt_or_ge t (τ 1)
      · have h4 := hD 2 t p k ⟨by linarith [ht.1], by linarith⟩
          (fun l => by fin_cases l <;> simp <;> linarith) hp hk
        have h5 := hD' 1 t p l ⟨by linarith [ht.1], by linarith⟩
          (fun l => by fin_cases l <;> simp <;> linarith [ht.1]) hp hl
        rw [h₁', (by decide : ∀ c : ZMod 3, -(c - 1) - 1 + ((1 : Fin 3) : ℕ) =
          -c - 1 + ((2 : Fin 3) : ℕ)) c] at h5
        exact h4.trans h5.symm
      · have h4 := hD 1 t p k ⟨by linarith [ht.1], by linarith [ht.2]⟩
          (fun l => by fin_cases l <;> simp <;> linarith [ht.2]) hp hk
        have h5 := hD' 0 t p l ⟨by linarith [ht.1], by linarith [ht.2]⟩
          (fun l => by fin_cases l <;> simp <;> linarith [ht.1]) hp hl
        rw [h₀', (by decide : ∀ c : ZMod 3, -(c - 1) - 1 + ((0 : Fin 3) : ℕ) =
          -c - 1 + ((1 : Fin 3) : ℕ)) c] at h5
        exact h4.trans h5.symm
  refine ⟨i, W, hi, hW, hic, fun t ht w hw => ?_⟩
  have h3 := (hit t ⟨by linarith [ht.1], by linarith [ht.2]⟩ w
    (innerPlace_subset_place (by linarith) hw) fun h => h ht).1
  obtain ⟨w', hw', h4⟩ := his _ h3
  exact ⟨h3, h4.trans (by rw [hΨ.injective hw'])⟩

/-- In the unit ball the place is that of the changes. -/
private theorem apply_tonguePoint {B : EuclideanSpace ℝ (Fin 3) → CircleSphere} {ε m : ℝ}
    {Ψ : Circle × ℂ → CircleSphere} {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsTongueEnd B ε m Ψ ρ)
    (hm : 1 ≤ m) {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1) : Ψ (tonguePoint ε p) = B p := by
  have h1 := h.eventually_eq.self_of_nhdsSet p (mem_closedBall_zero_iff.2 (hp.trans hm))
  rwa [h.eq_one hp, one_smul] at h1

/-- **Inside of a wall round the last two changes** of the example, complete data have solutions of
positive dimension only.  The wall lies in the inner part of the place of the changes. -/
theorem IsAngular.exists_hasDimensionsAlong_one (hQ : IsAngular h U f Q) (c : ZMod 3) :
    ∃ m₀ ≥ 5, ∀ m ≥ m₀, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
        {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
        {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
        {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
        {G : QuaternionBundle R}
        {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}
        (_ : IsTripleStep Q B S τ G j) (_ : IsTorusBall B)
        (_ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
        (_ : S.IsOriented torusOrientation) (_ : τ 2 + 1 < τ 1) (_ : τ 1 + 1 < τ 0)
        -- the host
        {C : ConeStructure (𝓡 3) CircleSphere}
        (_ : ∀ k, ∀ y ∈ C.source k, IsConformalAt (𝓡 3) (C.equation k) torusEquation y)
        {Ψ : Circle × ℂ → CircleSphere} {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
        (_ : IsHost (X := torusSlice.Slice) torusSlice.bundle S C (.refl CircleSphere) ε m Ψ)
        (_ : IsTongueEnd (B ∘ Knot.saddleTurn c) ε m Ψ ρ)
        -- an isomorphic bundle
        {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
        [MeasurableSpace (Remodel c₀ (ConeManifold D))] [BorelSpace (Remodel c₀ (ConeManifold D))]
        {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) 4}
        {F : QuaternionBundle T} {V₀ : Remodel c₀ (ConeManifold D) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
        (_ : (R.remodel c₀).IsPositive T (.refl _)) (_ : ∀ x p q, V₀ x (p * q) = V₀ x p * V₀ x q)
        (_ : (G.remodel c₀).IsCovered F.toMetricBundle (.refl _) V₀)
        -- the wall
        {r : ℝ} (_ : 0 ≤ r) {H : FloerSlice} (_ : H.IsEven) {J : Wall F H.datum r}
        (_ : ∀ x : ℝ × CircleSphere, x ∈ J.core ∨ J.place x ≤ 0 →
          x.1 ∈ Ioo (τ 1 - 4) (τ 0 + 5) ∧ x.2 ∈ Ψ '' innerPlace ε)
        (_ : ∀ x : ℝ × CircleSphere, x.2 ∈ B '' closedBall 0 1 → x.1 ∈ Icc (τ 1) (τ 0 + 1) →
          x ∉ J.core ∧ J.place x < 0)
        {X : WallPart (fun _ : Unit => J) fun _ => 1} {V : Family X.bundle Unit} {b : ℝ},
        X.IsComplete V b → V.HasDimensionsAlong X.ends ⊤ 1 := by
  obtain ⟨m₀, hm₀, h1⟩ := hQ.exists_isPart_inside c
  refine ⟨m₀, hm₀, fun m hm => ?_⟩
  obtain ⟨ε₀, hε₀, h1⟩ := h1 m hm
  refine ⟨ε₀, hε₀, fun ε hε hε' => ?_⟩
  intro B S τ D R G j hG hB hBQ hS h₁ h₀ C hC Ψ ρ hΨ hρ c₀ _ _ T F V₀ hT hV₀ hF r hr H hH J hJ hJ'
    X V b hV
  have hi := MetricBundle.AgreesAlong.refl G.toMetricBundle
  obtain ⟨e, n, φ, he, hφ, hφJ, hA⟩ := exists_isLevelNeck hε hi.isPositive (fun _ _ _ => rfl)
    hi.isCovered hΨ.isLocalDiffeomorph hΨ.injective hΨ.isLocalDiffeomorph hΨ.injective
    (fun _ _ _ _ => ⟨trivial, rfl⟩) hT hV₀ hF hr hH hJ
  obtain ⟨A, a, W, h7, h8⟩ := h1 ε hε hε' hG hB hBQ hS h₁ h₀ hC hΨ hρ c₀ hH he hφ fun x hx hx' => by
    obtain ⟨w, -, hw⟩ := (hJ x (.inr (hJ' x hx' hx).2.le)).2
    obtain ⟨t, _⟩ := x
    obtain rfl := hw
    exact hφJ t w (hJ' _ hx' hx)
  exact hA h7 h8 hV

/-- **An example with given times**, and the insides of the necks round its last two changes. -/
private theorem IsAngular.exists_example (hQ : IsAngular h U f Q) (c : ZMod 3) :
    ∃ m₀ ≥ 5, ∀ m ≥ m₀, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ {τ : Fin 3 → ℝ}, τ 2 + 1 < τ 1 →
      τ 1 + 1 < τ 0 → ∃ (B : EuclideanSpace ℝ (Fin 3) → CircleSphere)
        (S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3)
        (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere))
        (R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
        (G : QuaternionBundle R) (j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D))
        (C : ConeStructure (𝓡 3) CircleSphere) (Ψ : Circle × ℂ → CircleSphere)
        (ρ : EuclideanSpace ℝ (Fin 3) → ℝ), IsTripleStep Q B S τ G j ∧ IsTorusBall B ∧
        (∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q) ∧
        (∀ k, ∀ y ∈ C.source k, IsConformalAt (𝓡 3) (C.equation k) torusEquation y) ∧
        IsHost (X := torusSlice.Slice) torusSlice.bundle S C (.refl CircleSphere) ε m Ψ ∧
        IsTongueEnd (B ∘ Knot.saddleTurn c) ε m Ψ ρ ∧
        ∀ (_ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)))
          {J : FloerSlice} (_ : J.IsEven)
          {e : OpenPartialHomeomorph (ℝ × J.Space) (ConeManifold D)} {n φ}
          (_ : IsLevelNeck G J e n φ)
          (_ : ∀ x, φ x ≤ 1 → x.1 ∈ Ioo (τ 1 - 4) (τ 0 + 5) ∧ x.2 ∈ Ψ '' innerPlace ε)
          (_ : ∀ t ∈ Icc (τ 1) (τ 0 + 1), ∀ p, ‖p‖ ≤ 1 → φ (t, Ψ (tonguePoint ε p)) < -1),
          ∃ (A : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J)) (a : _)
            (V : _), A.IsPart G {x | φ x < 0} (Sum.rec (fun k => k.elim) fun k => k.elim)
              (Sum.rec (fun k => k.elim) fun _ => lateEnd e)
              (Sum.rec (fun k => k.elim) fun k => k.elim)
              (Sum.rec (fun k => k.elim) fun _ p => n (-(1 + p.1)⁻¹, p.2)) a V ∧
              A.HasParity 1 := by
  obtain ⟨m₀, hm₀, h1⟩ := hQ.exists_isPart_inside c
  refine ⟨m₀, hm₀, fun m hm => ?_⟩
  have hm5 : 5 ≤ m := hm₀.le.trans hm
  obtain ⟨ε₁, hε₁, h1⟩ := h1 m hm
  obtain ⟨B, hB, hBQ⟩ := hQ.exists_isTorusBall
  obtain ⟨S, hS⟩ := InstantonKnot.MetricFrame.exists_isOriented (n := 3) (o := torusOrientation)
    (by simp) three_pos
  obtain ⟨C, hC⟩ := exists_torusLink
  obtain ⟨ε₂, hε₂, h2⟩ := exists_isHost_torusSlice hB hS hC c hm5
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε' {τ} h₁ h₀ => ?_⟩
  obtain ⟨hε₁', hε₂'⟩ := le_min_iff.1 hε'
  obtain ⟨Ψ, ρ, hΨ, hρ⟩ := h2 ε hε hε₂'
  obtain ⟨D, R, G, j, hG⟩ := exists_tripleStep hB hBQ hS h₁ h₀
  refine ⟨B, S, D, R, G, j, C, Ψ, ρ, hG, hB, hBQ, hC, hΨ, hρ, fun c₀ {J} hJ {e n φ} he hφ hφ' =>
    h1 ε hε hε₁' hG hB hBQ hS h₁ h₀ hC hΨ hρ c₀ hJ he hφ fun x hx hx' => ?_⟩
  obtain ⟨t, _⟩ := x
  obtain ⟨q, hq, rfl⟩ := hx'
  have h3 : ‖(Knot.saddleTurn c).symm q‖ ≤ 1 :=
    ((Knot.saddleTurn c).symm.norm_map q).trans_le (mem_closedBall_zero_iff.1 hq)
  have h4 := hφ' t hx _ h3
  rwa [apply_tonguePoint hρ (by linarith) h3, comp_apply,
    LinearIsometryEquiv.apply_symm_apply] at h4

/-- **Inside of a wall round the first two changes** of the example, complete data have solutions of
positive dimension only.  The wall lies in the inner part of the place of the changes. -/
theorem IsAngular.exists_hasDimensionsAlong_one_of_first (hQ : IsAngular h U f Q) (c : ZMod 3) :
    ∃ m₀ ≥ 5, ∀ m ≥ m₀, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
        {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
        {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
        {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
        {G : QuaternionBundle R}
        {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}
        (_ : IsTripleStep Q B S τ G j) (_ : IsTorusBall B)
        (_ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
        (_ : τ 2 + 1 < τ 1) (_ : τ 1 + 5 ≤ τ 0)
        -- the host
        {C : ConeStructure (𝓡 3) CircleSphere}
        (_ : ∀ k, ∀ y ∈ C.source k, IsConformalAt (𝓡 3) (C.equation k) torusEquation y)
        {Ψ : Circle × ℂ → CircleSphere} {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
        (_ : IsHost (X := torusSlice.Slice) torusSlice.bundle S C (.refl CircleSphere) ε m Ψ)
        (_ : IsTongueEnd (B ∘ Knot.saddleTurn c) ε m Ψ ρ)
        -- an isomorphic bundle
        {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
        [MeasurableSpace (Remodel c₀ (ConeManifold D))] [BorelSpace (Remodel c₀ (ConeManifold D))]
        {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) 4}
        {F : QuaternionBundle T} {V₀ : Remodel c₀ (ConeManifold D) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
        (_ : (R.remodel c₀).IsPositive T (.refl _)) (_ : ∀ x p q, V₀ x (p * q) = V₀ x p * V₀ x q)
        (_ : (G.remodel c₀).IsCovered F.toMetricBundle (.refl _) V₀)
        -- the wall
        {r : ℝ} (_ : 0 ≤ r) {H : FloerSlice} (_ : H.IsEven) {J : Wall F H.datum r}
        (_ : ∀ x : ℝ × CircleSphere, x ∈ J.core ∨ J.place x ≤ 0 →
          x.1 ∈ Ioo (τ 2 - 4) (τ 1 + 5) ∧ x.2 ∈ Ψ '' innerPlace ε)
        (_ : ∀ x : ℝ × CircleSphere, x.2 ∈ B '' closedBall 0 1 → x.1 ∈ Icc (τ 2) (τ 1 + 1) →
          x ∉ J.core ∧ J.place x < 0)
        {X : WallPart (fun _ : Unit => J) fun _ => 1} {V : Family X.bundle Unit} {b : ℝ},
        X.IsComplete V b → V.HasDimensionsAlong X.ends ⊤ 1 := by
  obtain ⟨m₀, hm₀, h1⟩ := hQ.exists_example (c - 1)
  refine ⟨m₀, hm₀, fun m hm => ?_⟩
  have hm5 : 5 ≤ m := hm₀.le.trans hm
  obtain ⟨ε₁, hε₁, h1⟩ := h1 m hm
  refine ⟨min ε₁ (1 / (4 * m)), by positivity, fun ε hε hε' => ?_⟩
  obtain ⟨hε₁', hεm⟩ := le_min_iff.1 hε'
  rw [le_div_iff₀ (by positivity)] at hεm
  intro B S τ D R G j hG hB hBQ h₁ h₀ C hC Ψ ρ hΨ hρ c₀ _ _ T F V₀ hT hV₀ hF r hr H hH J hJ hJ'
    X V b hV
  obtain ⟨B', S', D', R', G', j', C', Ψ', ρ', hG', hB', hBQ', hC', hΨ', hρ', h2⟩ :=
    h1 ε hε hε₁' (τ := ![τ 1, τ 2, τ 2 - 10]) (by simp; linarith) (by simp; linarith)
  obtain ⟨i, W, hi, hW, hic, hiΨ⟩ := hQ.exists_isCovered hε hm5 (by linarith) hG hG' hB hB' hBQ hBQ'
    hC hC' hΨ hΨ' hρ hρ' h₁ h₀ rfl rfl rfl
  obtain ⟨e, n, φ, he, hφ, hφJ, hA⟩ := exists_isLevelNeck hε hi hW hic hΨ.isLocalDiffeomorph
    hΨ.injective hΨ'.isLocalDiffeomorph hΨ'.injective hiΨ hT hV₀ hF hr hH hJ
  obtain ⟨A, a, W', h7, h8⟩ := h2 c₀ hH he hφ fun t ht p hp => hφJ t _ (hJ' _ (by
    rw [apply_tonguePoint hρ (by linarith) hp]
    exact mem_image_of_mem _ (mem_closedBall_zero_iff.2
      (((Knot.saddleTurn c).norm_map p).trans_le hp))) ht)
  exact hA h7 h8 hV

end FurtherProofs.SkeinTriangle
