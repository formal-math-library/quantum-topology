/-
Directions of velocities of discs from the signs of their linearised equations.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SymmetryVelocities
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.VelocitySigns

/-!
# Directions from signs

Discs with one parameter modulo symmetries are oriented by the signs of their linearised equations:
a velocity has the sign of the equation that is oriented by the symmetries followed by it.  This
direction is constant along arcs and under symmetries, because the signs are continuous.

## Main definitions

* `KnotContact.FramedTarget.direction`: the direction of a velocity.
* `KnotContact.FramedTarget.HasArcSolutions`: velocities of arcs and symmetries are solutions.

## Main results

* `KnotContact.FramedTarget.HasArcSolutions.isDirectionRule`,
  `KnotContact.FramedTarget.HasArcSolutions.isDirection`
-/

open Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact

/-- The velocities of the symmetries as a linear map of their parameters. -/
def HalfMap.symmetryMap (u : HalfMap) : ℝ × ℝ × ℝ →ₗ[ℝ] ℍ → Phase where
  toFun q := u.symmetryField q.1 q.2.1 q.2.2
  map_add' q q' := by simpa using u.symmetryField_add_smul q.1 q.2.1 q.2.2 q'.1 q'.2.1 q'.2.2 1
  map_smul' a q := by
    have h0 : u.symmetryField 0 0 0 = 0 := by
      simpa using u.symmetryField_add_smul 0 0 0 0 0 0 1
    simpa [h0] using u.symmetryField_add_smul 0 0 0 q.1 q.2.1 q.2.2 a

variable {n : ℕ}

/-- The velocities of the symmetries with the parameters `p i`, followed by `V`. -/
def HalfMap.velocities (u : HalfMap) (p : Fin n → ℝ × ℝ × ℝ) (V : ℍ → Phase) :
    Fin (n + 1) → ℍ → Phase :=
  Fin.snoc (α := fun _ => ℍ → Phase) (fun i => u.symmetryMap (p i)) V

variable {S : Subgroup ℝˣ} {p : Fin n → ℝ × ℝ × ℝ} {u : HalfMap} {V : ℍ → Phase}

/-- The parameters `p i` are a basis of those of the symmetries with scalings in `S`. -/
structure IsSymmetryBasis (S : Subgroup ℝˣ) (p : Fin n → ℝ × ℝ × ℝ) : Prop where
  linearIndependent : LinearIndependent ℝ p
  mem_span : ∀ q : ℝ × ℝ × ℝ, (S = ⊥ → q.2.2 = 0) ↔ ∃ w : Fin n → ℝ, ∑ i, w i • p i = q

/-- The velocities of the symmetries are carried to such velocities by the symmetries. -/
theorem HalfMap.exists_symmetryMap_move (u : HalfMap) {g : SL(2, ℝ)} (hg : g 1 0 = 0) (c : ℝ)
    (hu : ∀ z : ℍ, DifferentiableAt ℝ u.toComplex z) (q : ℝ × ℝ × ℝ) :
    ∃ q' : ℝ × ℝ × ℝ, q'.2.2 = q.2.2 ∧ (HalfMap.move g c u).symmetryMap q' =
      fun z => ((u.symmetryMap q (g • z)).1, c • (u.symmetryMap q (g • z)).2) := by
  refine ⟨(q.1, (q.2.1 + q.1 * (g • I : ℍ).re) / (g • I : ℍ).im, q.2.2), rfl, funext fun z => ?_⟩
  have h := HalfMap.symmetryField_move hg c (hu (g • z)) q.1
    ((q.2.1 + q.1 * (g • I : ℍ).re) / (g • I : ℍ).im) q.2.2
  rw [mul_div_cancel₀ _ (g • I : ℍ).im_pos.ne', add_sub_cancel_right] at h
  exact h

/-- Combinations of velocities of the symmetries and another one. -/
theorem HalfMap.sum_velocities (u : HalfMap) (p : Fin n → ℝ × ℝ × ℝ) (V : ℍ → Phase)
    (w : Fin (n + 1) → ℝ) : ∑ j, w j • u.velocities p V j =
      u.symmetryMap (∑ i : Fin n, w i.castSucc • p i) + w (Fin.last n) • V := by
  simp [Fin.sum_univ_castSucc, HalfMap.velocities]

/-- Velocities that cross the symmetries are independent of theirs. -/
theorem IsCrossing.linearIndependent (hV : IsCrossing S u V) (hp : IsSymmetryBasis S p) :
    LinearIndependent ℝ (u.velocities p V) := by
  refine Fintype.linearIndependent_iff.2 fun w hw => ?_
  rw [u.sum_velocities] at hw
  obtain ⟨h1, h2, h3, h4⟩ := hV _ _ _ _ ((hp.mem_span _).2 ⟨_, rfl⟩) hw
  have h5 := Fintype.linearIndependent_iff.1 hp.linearIndependent (fun i => w i.castSucc)
    (Prod.ext h1 (Prod.ext h2 h3))
  exact fun i => Fin.lastCases h4 h5 i

namespace FramedTarget

variable {T : FramedTarget} {L : Set Phase} {c : ℂ → Phase} {k : ℕ} {e : Fin k → ℂ → Phase}
  {r : Vec} {top : EndOperator} {E : Fin k → EndOperator}

open Classical in
/-- The direction of a velocity: the sign of the disc, oriented by the symmetries with the
parameters `p i` followed by this velocity, and zero if there is none. -/
def direction (T : FramedTarget) (L : Set Phase) (c : ℂ → Phase) (e : Fin k → ℂ → Phase) (r : Vec)
    (top : EndOperator) (E : Fin k → EndOperator) (p : Fin n → ℝ × ℝ × ℝ) (u : HalfMap)
    (V : ℍ → Phase) : ℤ :=
  if h : ∃ σ : ℤˣ, T.HasVelocitySign L c e r top E u (u.velocities p V) σ then (h.choose : ℤ) else 0

namespace HasDiscSigns

variable (H : T.HasDiscSigns L c e r top E (n + 1)) (hT : T.IsComplex)

include H

/-- The direction is the sign. -/
theorem direction_eq {σ : ℤˣ} (h : T.HasVelocitySign L c e r top E u (u.velocities p V) σ) :
    T.direction L c e r top E p u V = σ := by
  have h1 : ∃ σ : ℤˣ, T.HasVelocitySign L c e r top E u (u.velocities p V) σ := ⟨σ, h⟩
  rw [direction, dif_pos h1, H.sign_eq h1.choose_spec h]

include hT

/-- The sign when the velocity is multiplied and velocities of symmetries are added. -/
theorem hasVelocitySign_smul_add {σ τ : ℤˣ}
    (h : T.HasVelocitySign L c e r top E u (u.velocities p V) σ) {a : ℝ}
    (ha : 0 < ((τ : ℤ) : ℝ) * a) {q : ℝ × ℝ × ℝ} (hq : ∃ w : Fin n → ℝ, ∑ i, w i • p i = q) :
    T.HasVelocitySign L c e r top E u (u.velocities p (a • V + u.symmetryMap q)) (τ * σ) := by
  obtain ⟨w, rfl⟩ := hq
  let b : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) w a
  have hdet : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).updateRow (Fin.last n) b).det = a := by
    rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
    simp [b]
  have h1 := H.hasVelocitySign_of_det hT h (τ := τ) (hdet.symm ▸ ha)
  convert h1 using 1
  refine funext fun i => Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Matrix.updateRow_self]
    rw [u.sum_velocities]
    simp [b, HalfMap.velocities, add_comm]
  · simp [Matrix.one_apply, HalfMap.velocities]

/-- The direction when the velocity is multiplied and velocities of symmetries are added. -/
theorem direction_smul_add {τ : ℤˣ} {a : ℝ} (ha : 0 < ((τ : ℤ) : ℝ) * a) {q : ℝ × ℝ × ℝ}
    (hq : ∃ w : Fin n → ℝ, ∑ i, w i • p i = q) :
    T.direction L c e r top E p u (a • V + u.symmetryMap q) =
      τ * T.direction L c e r top E p u V := by
  by_cases h : ∃ σ : ℤˣ, T.HasVelocitySign L c e r top E u (u.velocities p V) σ
  · obtain ⟨σ, hσ⟩ := h
    rw [H.direction_eq hσ, H.direction_eq (H.hasVelocitySign_smul_add hT hσ ha hq), Units.val_mul]
  · have h' : ¬∃ σ : ℤˣ, T.HasVelocitySign L c e r top E u
        (u.velocities p (a • V + u.symmetryMap q)) σ := by
      rintro ⟨σ, hσ⟩
      have ha0 : a ≠ 0 := by
        rintro rfl
        simp at ha
      obtain ⟨w, rfl⟩ := hq
      have h1 := H.hasVelocitySign_smul_add hT hσ (τ := τ) (a := a⁻¹)
        (q := -(a⁻¹ • ∑ i, w i • p i)) ?_ ⟨-(a⁻¹ • w), ?_⟩
      · refine h ⟨τ * σ, ?_⟩
        convert h1 using 2
        rw [smul_add, smul_smul, inv_mul_cancel₀ ha0, one_smul, map_neg, map_smul]
        abel
      · have h2 : ((τ : ℤ) : ℝ) * a⁻¹ = τ * a * a⁻¹ ^ 2 := by field_simp
        rw [h2]
        positivity
      · simp [Finset.smul_sum, mul_smul]
    rw [direction, dif_neg h', direction, dif_neg h, mul_zero]

end HasDiscSigns

/-- The velocities of arcs of discs with given ends, and those of the symmetries with the parameters
`p i`, solve the linearised equation. -/
structure HasArcSolutions (T : FramedTarget) (L : Set Phase) (c : ℂ → Phase) (e : Fin k → ℂ → Phase)
    (r : Vec) (F : (Fin k → ℝ) → (ℂ → Phase) → Fin n → ℂ → Vec) (p : Fin n → ℝ × ℝ × ℝ) : Prop where
  symmetry : ∀ {x u} (hu : IsDisc L T.acs x u c e) i, T.IsSolution x u r (F x u i) ∧
    ∃ V : ℂ → Phase, (∀ z : ℍ, V z = hu.halfMap.symmetryMap (p i) z) ∧ F x u i = T.field x u V
  arc : ∀ {x u} (hu : IsDisc L T.acs x u c e) {γ : ℝ → HalfMap} {t : ℝ}, IsSmoothArcAt γ t →
    γ t = hu.halfMap → (∀ᶠ t' in 𝓝 t, γ t' ∈ endMaps L T.acs c e) →
      ∃ V : ℂ → Phase, (∀ z : ℍ, V z = arcVelocity γ t z) ∧ T.IsSolution x u r (T.field x u V)

namespace HasArcSolutions

variable {F : (Fin k → ℝ) → (ℂ → Phase) → Fin n → ℂ → Vec} (hF : T.HasArcSolutions L c e r F p)
  {γ : ℝ → HalfMap} {t : ℝ}

include hF

/-- The velocities of the symmetries followed by a solution are solutions. -/
theorem isSolved {x : Fin k → ℝ} {v V' : ℂ → Phase} (hv : IsDisc L T.acs x v c e)
    (hu : hv.halfMap = u) (hV : ∀ z : ℍ, V' z = V z) (hs : T.IsSolution x v r (T.field x v V')) :
    ∃ W : Fin (n + 1) → ℂ → Phase, T.IsSolved L c e r u (u.velocities p V) x v W ∧
      (fun i => T.field x v (W i)) =
        Fin.snoc (α := fun _ => ℂ → Vec) (F x v) (T.field x v V') := by
  choose h W hW hWF using fun i => hF.symmetry hv i
  have h1 : (fun i => T.field x v (Fin.snoc (α := fun _ => ℂ → Phase) W V' i)) =
      Fin.snoc (α := fun _ => ℂ → Vec) (F x v) (T.field x v V') :=
    funext fun i => Fin.lastCases (by simp) (fun i => by simp [hWF]) i
  refine ⟨_, ⟨hv, hu, fun i => ?_, fun i => ?_⟩, h1⟩
  · refine Fin.lastCases (by simpa [HalfMap.velocities] using hV) (fun i => ?_) i
    simpa [HalfMap.velocities, ← hu] using hW i
  · rw [congrFun h1 i]
    exact Fin.lastCases (by simpa using hs) (fun i => by simpa using h i) i

/-- The velocities of the symmetries followed by that of an arc are solutions. -/
theorem exists_isSolved (hγ : IsSmoothArcAt γ t)
    (hA : ∀ᶠ t' in 𝓝 t, γ t' ∈ endMaps L T.acs c e) :
    ∃ x v W, T.IsSolved L c e r (γ t) ((γ t).velocities p (arcVelocity γ t)) x v W := by
  obtain ⟨x, v, hv, hvt⟩ := hA.self_of_nhds
  have h1 : hv.halfMap = γ t := ContinuousMap.ext fun z => (hvt z).symm
  obtain ⟨V, hV, hs⟩ := hF.arc hv hγ h1.symm hA
  obtain ⟨W, hW, -⟩ := hF.isSolved hv h1 hV hs
  exact ⟨x, v, W, hW⟩

/-- The direction is the one that the signs give. -/
theorem isDirectionRule (H : T.HasDiscSigns L c e r top E (n + 1)) :
    T.IsDirectionRule L c e r F top E (T.direction L c e r top E p) := by
  intro x v V hv σ hs hσ
  obtain ⟨W, hW, h1⟩ := hF.isSolved hv rfl (V := fun z => V z) (fun _ => rfl) hs
  exact H.direction_eq ⟨x, v, W, hW, by rwa [h1]⟩

/-- The directions of the velocities of an arc that crosses the symmetries. -/
theorem direction_arc (H : T.HasDiscSigns L c e r top E (n + 1)) (hT : T.IsComplex)
    (hp : IsSymmetryBasis S p) (hγ : IsSmoothArcAt γ t)
    (hA : ∀ᶠ t' in 𝓝 t, γ t' ∈ endMaps L T.acs c e) (hcr : IsCrossing S (γ t) (arcVelocity γ t)) :
    ∃ σ : ℤˣ, T.direction L c e r top E p (γ t) (arcVelocity γ t) = σ ∧
      ∀ᶠ t' in 𝓝 t, T.direction L c e r top E p (γ t') (arcVelocity γ t') = σ := by
  obtain ⟨x, v, W, hW⟩ := hF.exists_isSolved hγ hA
  obtain ⟨σ, hσ⟩ := H.exists_hasVelocitySign hT hW (hcr.linearIndependent hp)
  refine ⟨σ, H.direction_eq hσ, ?_⟩
  have h1 := H.eventually_hasVelocitySign hσ
    (ι := {t : ℝ // IsSmoothArcAt γ t ∧ ∀ᶠ t' in 𝓝 t, γ t' ∈ endMaps L T.acs c e})
    (l := comap (↑) (𝓝 t)) (fun j => hF.exists_isSolved j.2.1 j.2.2)
    (hγ.continuousAt.tendsto.comp tendsto_comap) fun i z => ?_
  · filter_upwards [eventually_comap.1 h1, hγ.eventually, hA.eventually_nhds] with t' h2 h3 h4
    exact H.direction_eq (h2 ⟨t', h3, h4⟩ rfl)
  · refine Tendsto.comp (g := fun t => (γ t).velocities p (arcVelocity γ t) i z) ?_ tendsto_comap
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have h2 := (hγ.continuousAt_arcVelocity z).tendsto.comp
        ((continuous_id.prodMk continuous_const).tendsto t)
      simp only [HalfMap.velocities, Fin.snoc_last]
      exact h2
    · have h2 := (hγ.continuousAt_symmetryField (p i).1 (p i).2.1 (p i).2.2 z).tendsto.comp
        ((continuous_id.prodMk continuous_const).tendsto t)
      simp only [HalfMap.velocities, Fin.snoc_castSucc]
      exact h2

/-- The sign does not change when an arc that crosses the symmetries is moved by one. -/
theorem hasVelocitySign_move_arc (H : T.HasDiscSigns L c e r top E (n + 1))
    (hT : T.IsComplex) (hp : IsSymmetryBasis S p) (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ)
    (hA : HasSlices S (endMaps L T.acs c e)) (hγ : IsSmoothArcAt γ t)
    (hγA : ∀ᶠ t' in 𝓝 t, γ t' ∈ endMaps L T.acs c e)
    (hcr : IsCrossing S (γ t) (arcVelocity γ t)) {σ : ℤˣ}
    (hσ : T.HasVelocitySign L c e r top E (γ t) ((γ t).velocities p (arcVelocity γ t)) σ)
    {g : SL(2, ℝ)} (hg : g 1 0 = 0) {a : ℝˣ} (ha : a ∈ S) :
    T.HasVelocitySign L c e r top E (HalfMap.move g a (γ t))
      ((HalfMap.move g a (γ t)).velocities p fun z =>
        ((arcVelocity γ t (g • z)).1, (a : ℝ) • (arcVelocity γ t (g • z)).2)) σ := by
  have ha0 : 0 < (a : ℝ) ∧ ∀ b : ℝ, ∃ a' : ℝˣ, a' ∈ S ∧ (a' : ℝ) = (a : ℝ) ^ b := by
    rcases hS with rfl | rfl
    · rw [Subgroup.mem_bot.1 ha]
      exact ⟨one_pos, fun b => ⟨1, one_mem _, by simp⟩⟩
    · have h : 0 < (a : ℝ) := ha
      exact ⟨h, fun b =>
        ⟨Units.mk0 _ (Real.rpow_pos_of_pos h b).ne', Real.rpow_pos_of_pos h b, rfl⟩⟩
  have hG (w : ℍ) : w.toSL2R 1 0 = 0 := by simp
  let w (q : ℍ × ℝ) : HalfMap := HalfMap.move q.1.toSL2R ((a : ℝ) ^ q.2) (γ t)
  let V (q : ℍ × ℝ) (z : ℍ) : Phase :=
    ((arcVelocity γ t (q.1.toSL2R • z)).1, (a : ℝ) ^ q.2 • (arcVelocity γ t (q.1.toSL2R • z)).2)
  have h1 := H.hasVelocitySign_of_path (σ := σ) hT (w := w) (W := fun q => (w q).velocities p (V q))
    (fun q => ?_) ((γ t).continuous_move_rpow ha0.1) (fun i z => ?_) (fun q => ?_)
    (q := (I, 0)) (q' := (g • I, 1)) ?_
  · have h2 (z : ℍ) : (g • I).toSL2R • z = g • z := UpperHalfPlane.ext (by
      rw [coe_toSL2R_smul, coe_smul_of_apply_eq_zero hg z]
      rfl)
    have h3 : w (g • I, 1) = HalfMap.move g a (γ t) := ContinuousMap.ext fun z => by
      simp [w, HalfMap.move, h2]
    simpa only [h3, V, h2, Real.rpow_one] using h1
  · obtain ⟨a', ha', h2⟩ := ha0.2 q.2
    have h3 := hF.exists_isSolved (hγ.move (hG q.1) ((a : ℝ) ^ q.2)) (hγA.mono fun t' h => by
      rw [← h2]
      exact hA.move_mem _ _ ha' (hG q.1) _ h)
    rwa [arcVelocity_move hγ] at h3
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [HalfMap.velocities, Fin.snoc_last]
      exact hγ.continuous_arcVelocity_move ha0.1 z
    · simp only [HalfMap.velocities, Fin.snoc_castSucc]
      exact hγ.continuous_symmetryField_move ha0.1 _ _ _ z
  · exact (hcr.move (hG q.1) (Real.rpow_pos_of_pos ha0.1 _).ne'
      hγ.differentiableAt).linearIndependent hp
  · have h2 (z : ℍ) : I.toSL2R • z = z := UpperHalfPlane.ext (by
      rw [coe_toSL2R_smul]
      simp)
    have h3 : w (I, 0) = γ t := ContinuousMap.ext fun z => by
      simp [w, HalfMap.move, h2]
    simpa only [h3, V, h2, Real.rpow_zero, one_smul] using hσ

/-- The sign does not change when a symmetry moves the disc and the velocity. -/
theorem hasVelocitySign_move (H : T.HasDiscSigns L c e r top E (n + 1))
    (hT : T.IsComplex) (hp : IsSymmetryBasis S p) (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ)
    (hA : HasSlices S (endMaps L T.acs c e)) {σ : ℤˣ}
    (hσ : T.HasVelocitySign L c e r top E u (u.velocities p V) σ)
    {g : SL(2, ℝ)} (hg : g 1 0 = 0) {a : ℝˣ} (ha : a ∈ S) :
    T.HasVelocitySign L c e r top E (HalfMap.move g a u)
      ((HalfMap.move g a u).velocities p fun z => ((V (g • z)).1, (a : ℝ) • (V (g • z)).2)) σ := by
  have hσ' := hσ
  obtain ⟨x, v, V', h₁, hσ'⟩ := hσ'
  have hu : u ∈ endMaps L T.acs c e :=
    ⟨x, v, h₁.isDisc, fun z => (DFunLike.congr_fun h₁.halfMap_eq z).symm⟩
  obtain ⟨γ, rfl, hγA, hγ, hcr, -⟩ := hA.exists_arc u hu
  obtain ⟨V₀, hV₀, hs₀⟩ := hF.arc h₁.isDisc hγ h₁.halfMap_eq.symm hγA
  obtain ⟨Q, hQ⟩ := hσ'.1
  obtain ⟨b, hb⟩ := hQ.exists_eq_sum (h₁.isDisc.contDiffOn_endVariation hT) h₁.isSolution hs₀
  have h2 : arcVelocity γ 0 = b (Fin.last n) • V + (γ 0).symmetryMap (∑ i, b i.castSucc • p i) := by
    rw [add_comm, ← (γ 0).sum_velocities]
    refine funext fun z => ?_
    rw [← hV₀, ← hT.frame_field h₁.isDisc V₀, hb]
    simp [hT.frame_field h₁.isDisc, h₁.eq]
  have hb0 : b (Fin.last n) ≠ 0 := fun h0 => by
    rw [h0, zero_smul, zero_add] at h2
    have h3 := hcr _ _ _ (-1) ((hp.mem_span _).2 ⟨_, rfl⟩)
      ((congrArg (· + (-1 : ℝ) • arcVelocity γ 0) h2.symm).trans (by simp))
    exact absurd h3.2.2.2 (by norm_num)
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤˣ, 0 < ((τ : ℤ) : ℝ) * b (Fin.last n) := by
    rcases hb0.lt_or_gt with h | h
    · exact ⟨-1, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  have h3 := H.hasVelocitySign_smul_add hT hσ hτ (q := ∑ i, b i.castSucc • p i) ⟨_, rfl⟩
  rw [← h2] at h3
  have h4 := hF.hasVelocitySign_move_arc H hT hp hS hA hγ hγA hcr h3 hg ha
  obtain ⟨q, hq, hq'⟩ := (γ 0).exists_symmetryMap_move hg a hγ.differentiableAt
    (∑ i, b i.castSucc • p i)
  have h5 := H.hasVelocitySign_smul_add hT h4 (τ := τ) (a := (b (Fin.last n))⁻¹) ?_
    (q := -((b (Fin.last n))⁻¹ • q)) ((hp.mem_span _).1 fun h => ?_)
  · convert h5 using 2
    · rw [map_neg, map_smul, hq', h2]
      refine funext fun z => Prod.ext ?_ ?_
      · simp [hb0]
      · simp [hb0, smul_comm (a : ℝ)]
    · rw [← mul_assoc, Int.units_mul_self, one_mul]
  · have h5 : ((τ : ℤ) : ℝ) * (b (Fin.last n))⁻¹ =
        τ * b (Fin.last n) * (b (Fin.last n))⁻¹ ^ 2 := by field_simp
    rw [h5]
    positivity
  · have h5 := (hp.mem_span _).2 ⟨fun i => b i.castSucc, rfl⟩ h
    simp [hq, h5]

/-- **The signs give directions.** -/
theorem isDirection (H : T.HasDiscSigns L c e r top E (n + 1)) (hT : T.IsComplex)
    (hp : IsSymmetryBasis S p) (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ)
    (hA : HasSlices S (endMaps L T.acs c e)) :
    IsDirection S (endMaps L T.acs c e) (T.direction L c e r top E p) where
  neg u _ V := by
    have h := H.direction_smul_add hT (u := u) (V := V) (p := p) (τ := -1) (a := -1) (by simp)
      (q := 0) ⟨0, by simp⟩
    simpa using h
  smul_add u _ V a ha b₁ b₂ b₃ hb := by
    have h := H.direction_smul_add hT (u := u) (V := V) (p := p) (τ := 1) (a := a)
      (by simpa using ha) ((hp.mem_span (b₁, b₂, b₃)).1 hb)
    rw [Units.val_one, one_mul] at h
    exact h
  move u hu V g a ha hgu := by
    have hg := hA.apply_eq_zero g a ha u hu hgu
    by_cases h : ∃ σ : ℤˣ, T.HasVelocitySign L c e r top E u (u.velocities p V) σ
    · obtain ⟨σ, hσ⟩ := h
      rw [H.direction_eq hσ, H.direction_eq (hF.hasVelocitySign_move H hT hp hS hA hσ hg ha)]
    · have h' : ¬∃ σ : ℤˣ, T.HasVelocitySign L c e r top E (HalfMap.move g a u)
          ((HalfMap.move g a u).velocities p fun z =>
            ((V (g • z)).1, (a : ℝ) • (V (g • z)).2)) σ := by
        rintro ⟨σ, hσ⟩
        have h1 := hF.hasVelocitySign_move H hT hp hS hA hσ (g := g⁻¹)
          (by simp [Matrix.adjugate_fin_two, hg]) (inv_mem ha)
        refine h ⟨σ, ?_⟩
        have h2 : HalfMap.move g⁻¹ (a : ℝ)⁻¹ (HalfMap.move g a u) = u :=
          ContinuousMap.ext fun z => by simp [HalfMap.move]
        simpa [h2] using h1
      rw [direction, dif_neg h', direction, dif_neg h]
  eq_one_or γ t hγ hγA hcr := by
    obtain ⟨σ, h1, h2⟩ := hF.direction_arc H hT hp hγ hγA hcr
    rw [h1]
    refine ⟨?_, h2⟩
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

end HasArcSolutions

end FramedTarget

end KnotContact

end
