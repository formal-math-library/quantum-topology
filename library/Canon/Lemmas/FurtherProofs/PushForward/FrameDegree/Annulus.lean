/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lie.CompactForm
import Canon.Lemmas.KTheory.FHT.PointSplitting
import Canon.Lemmas.KTheory.MonodromySplitting
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.ProductSpinors
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Monodromy
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.TorusConnection
import Canon.Lemmas.FurtherProofs.PushForward.PairingFrames

/-!
# The degrees of an outgoing circle

The power of a twisting has along a loop of one of the circles the monodromy of the twisting.  So
frames over the connections of a surface in a torus have this monodromy as the degree of the
holonomy of an outgoing circle and the transport to it.

## Main results

* `KTheory.ConjugationTwisting.hasLoopMonodromy_power`: the monodromy of a power.
* `KTheory.ConjugationTwisting.hasFrameDegree_annulus`: the degree.
-/

noncomputable section

open Set Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory

section Degree

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}

/-- **Periodic operators do not change the degree**, if they depend only on the first coordinate. -/
theorem CompactOperatorBundle.HasFrameDegree.act {F : ℝ → ℝ → P} {m : ℤ} (h : τ.HasFrameDegree F m)
    {ω : ℝ → unitary (H →L[ℂ] H)} (hω : ∀ v, Continuous fun s => (ω s : H →L[ℂ] H) v)
    (hper : ∀ s, ω (s + 1) = ω s) : τ.HasFrameDegree (fun s t => τ.act (F s t) (ω s)) m := by
  obtain ⟨θ, hθ, hF, hθm⟩ := h
  refine ⟨fun s t => star (ω 0) * θ s t * ω s, fun v => ?_, fun s t => ?_, fun s t a b => ?_⟩
  · have h₁ : IsStrongOn (fun q : ℝ × ℝ => θ q.1 q.2) univ := fun v => (hθ v).continuousOn
    have h₂ : IsStrongOn (fun q : ℝ × ℝ => ω q.1) univ := fun v =>
      ((hω v).comp continuous_fst).continuousOn
    exact continuousOn_univ.1 (((isStrongOn_const (star (ω 0)) univ).mul h₁).mul h₂ v)
  · beta_reduce
    rw [hF s t, τ.act_mul, τ.act_mul, ← mul_assoc, ← mul_assoc, Unitary.mul_star_self, one_mul]
  · have h1 : ω (s + a) = ω s := by simpa using (Function.Periodic.int_mul hper a) s
    beta_reduce
    rw [h1, Submonoid.coe_mul, Submonoid.coe_mul, hθm, mul_smul_comm, smul_mul_assoc,
      Submonoid.coe_mul, Submonoid.coe_mul]

end Degree

namespace ConjugationTwisting

open CompactOperatorBundle LieAlgebra.IsKilling

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section Power

variable {G K P Q₀ Q' ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}
  {d k : ℕ} [TopologicalSpace Q₀] [MulAction (Fin k → G) Q₀] [TopologicalSpace Q']
  [MulAction (Fin k → G) Q'] [Fintype ι]
  {σ₀ : CompactOperatorBundle (Fin k → G) (WithTrivialAction (Fin k → G) PUnit.{1}) K Q₀}
  {τ' : CompactOperatorBundle (Fin k → G) (CirclePower G d k) K Q'}

/-- **The monodromy of a power along loops of its circles**, for a torus that acts on one circle
only. -/
theorem hasLoopMonodromy_power (T : PowerSystem τ d)
    (ν : Pairing (T.twisting k) σ₀ τ' EquivariantMap.fst) {a : (ι → ℝ) → G} (ha : Continuous a)
    (hadd : ∀ y y', a (y + y') = a y * a y') (hint : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
    {c : ℝ → Fin k → Conjugation G} (hc : c 1 = c 0) {r : ℝ → Fin k → P}
    (hr : ∀ j, ContinuousOn (fun t => r t j) (Icc 0 1))
    (hrp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, τ.proj (r t j) = c t j) (i : Fin k) {ℓ : ι → ℝ}
    (hℓ : τ.HasLoopMonodromy a (fun t => c t i) ℓ) :
    τ'.HasLoopMonodromy (fun y => Pi.mulSingle i (a y))
      (fun t j => (c t j, WithTrivialAction.mk 0)) ℓ := by
  obtain ⟨-, ⟨S⟩, hS⟩ := hℓ
  obtain ⟨D, -, hDf, hDl⟩ := ν.exists_unitaryProduct
  obtain ⟨θ, R, hR, hRp, hRg, hRa, hθp, hθs⟩ := T.exists_baseFrame k
  have := QuantisationTheory.SurfaceCorrespondence.simplyConnectedSpace_pi (X := fun _ : Fin k => G)
  obtain ⟨s₀, -⟩ := σ₀.surjective_proj (WithTrivialAction.mk PUnit.unit)
  obtain ⟨π, hπ, hπs⟩ := σ₀.exists_splitting s₀ fun _ => rfl
  have hact : ∀ p u v, ν.frame (R fun j => τ.act (p j) (u j)) (σ₀.act s₀ v) =
      τ'.act (ν.frame (R p) s₀) (D.hom (θ u, v)) := fun p u v => by rw [← hDf, ← hRa]
  let q : ℝ → Fin k → P := fun t => Function.update (r t) i (S.frame t)
  have hqi : ∀ t, q t i = S.frame t := fun t => Function.update_self i _ _
  have hqj : ∀ t j, j ≠ i → q t j = r t j := fun t j h => Function.update_of_ne h _ _
  have hqp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, τ.proj (q t j) = c t j := fun t ht j => by
    rcases eq_or_ne j i with rfl | h
    · rw [hqi, S.proj_frame t ht]
    · rw [hqj t j h, hrp t ht]
  have hqc : ContinuousOn q (Icc 0 1) := continuousOn_pi.2 fun j => by
    rcases eq_or_ne j i with rfl | h
    · simpa only [hqi] using S.continuous_frame
    · simpa only [hqj _ j h] using hr j
  have hsingle : ∀ j, IsStrongOn (fun z : ℝ × (ι → ℝ) =>
      (Pi.mulSingle i (S.rep z.1 z.2) : Fin k → unitary (K →L[ℂ] K)) j) (Icc 0 1 ×ˢ univ) :=
    fun j => by
      rcases eq_or_ne j i with rfl | h
      · simp only [Pi.mulSingle_eq_same]
        exact S.continuous_rep
      · simp only [Pi.mulSingle_eq_of_ne h]
        exact isStrongOn_const 1 _
  have hπa : IsStrongOn (fun z : ℝ × (ι → ℝ) => π (Pi.mulSingle i (a z.2))) (Icc 0 1 ×ˢ univ) :=
    fun v => ((hπ v).comp ((continuous_mulSingle i).comp (ha.comp continuous_snd))).continuousOn
  have hrep := D.map_strong _ _ _ (hθs _ _ hsingle) hπa
  let S' : LoopSplitting τ' (fun y => Pi.mulSingle i (a y))
      (fun t j => (c t j, WithTrivialAction.mk 0)) :=
    { frame := fun t => ν.frame (R (q t)) s₀
      continuous_frame := ν.continuous_frame.comp_continuousOn
        ((hR.comp_continuousOn hqc).prodMk continuousOn_const)
      proj_frame := fun t ht => (ν.proj_frame _ _).trans ((hRp _).trans
        (funext fun j => congrArg (·, _) (hqp t ht j)))
      rep := fun t y => D.hom (θ (Pi.mulSingle i (S.rep t y)), π (Pi.mulSingle i (a y)))
      continuous_rep := hrep
      rep_add := fun t ht y y' => by
        rw [S.rep_add t ht, hadd, Pi.mulSingle_mul, Pi.mulSingle_mul, map_mul, map_mul,
          ← Prod.mk_mul_mk, map_mul]
      rep_int := fun t ht m => by
        rw [S.rep_int t ht, hint, Pi.mulSingle_one, Pi.mulSingle_one, map_one, map_one,
          Prod.mk_one_one, map_one]
      smul_frame := fun t ht y => by
        rw [← ν.frame_smul, ← hRg, hπs, ← hact]
        refine congrArg (fun q => ν.frame (R q) _) (funext fun j => ?_)
        rcases eq_or_ne j i with rfl | h
        · rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, hqi, S.smul_frame t ht]
        · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, one_smul, τ.act_one] }
  choose w hw using fun j => τ.exists_act_eq (q 0 j) (q 1 j) (by
    rw [hqp 0 (by simp), hqp 1 (by simp), hc])
  refine τ'.hasLoopMonodromy_of_splitting (by rw [hc]) S' (D.hom (θ w, 1)) ?_ fun y => ?_
  · change ν.frame (R (q 1)) s₀ = τ'.act (ν.frame (R (q 0)) s₀) _
    rw [← hDl, ← hRa]
    exact congrArg (fun q => ν.frame (R q) s₀) (funext fun j => (hw j).symm)
  · set φ : UnitAddCircle := ((∑ j, ℓ j * y j : ℝ) : UnitAddCircle)
    have h : w i * S.rep 1 y = phase φ * (S.rep 0 y * w i) := Subtype.ext (by
      rw [coe_phase_mul, AddCircle.toCircle_apply_mk, div_one]
      exact hS S (w i) (by rw [← hqi, ← hqi, hw]) y)
    let W : Fin k → unitary (K →L[ℂ] K) := Pi.mulSingle i (S.rep 0 y) * w
    let ψ : Fin k → UnitAddCircle := Pi.single i φ
    have h' : w * Pi.mulSingle i (S.rep 1 y) = fun j => phase (ψ j) * W j := funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp only [W, ψ, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.single_eq_same, h]
      · simp only [W, ψ, Pi.mul_apply, Pi.mulSingle_eq_of_ne hj, Pi.single_eq_of_ne hj, phase_zero,
          one_mul, mul_one]
    change D.hom (θ w, 1) * D.hom (θ _, _) = phase _ * (D.hom (θ _, _) * D.hom (θ w, 1))
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, ← map_mul, ← map_mul, one_mul,
      mul_one, h', hθp, Finset.sum_pi_single', if_pos (Finset.mem_univ i), D.hom_phase_mul]

end Power

section Circle

variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {g m d : ℕ} {L : Type} [LieRing L]
  [LieAlgebra ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H P Q₀ Q' : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {T : PowerSystem τ d}
  [TopologicalSpace Q₀] [MulAction (Fin (m + 1) → G) Q₀]
  [TopologicalSpace Q'] [MulAction (Fin (m + 1) → G) Q']
  {σ₀ : CompactOperatorBundle (Fin (m + 1) → G)
    (WithTrivialAction (Fin (m + 1) → G) PUnit.{1}) H Q₀}
  {τ' : CompactOperatorBundle (Fin (m + 1) → G) (CirclePower G d (m + 1)) H Q'}
  {F : SurfaceConnection G g 0 m → Q'} {π : (Fin (m + 1) → G) →* unitary (H →L[ℂ] H)}
  {a : (ι → ℝ) → G} {B : Matrix ι ι ℤ}

/-- **The degrees of an outgoing circle**: for the transport to it and its holonomy. -/
theorem hasFrameDegree_annulus (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (ν : Pairing (T.twisting (m + 1)) σ₀ τ' EquivariantMap.fst) (hF : ConnectionFrames τ' F π)
    (ha : Continuous a) (hadd : ∀ y y', a (y + y') = a y * a y')
    (hint : ∀ z : ι → ℤ, a (fun i => (z i : ℝ)) = 1)
    (hB : ∀ i, τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single i s)))
      fun i' => (B i i' : ℝ)) (k : Fin m) (q q' : ι) :
    τ'.HasFrameDegree (fun s t => F (torusConnection a (Pi.single (.inr k, q) s)
      (Pi.single (.inr k, q') t))) (-B q' q) := by
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  have := locallyPathConnectedSpace_group (G := G)
  let x : ι → ℝ → G := fun p t => a (Pi.single p t)
  have hx : ∀ p, Continuous (x p) := fun p => ha.comp (continuous_single (A := fun _ : ι => ℝ) p)
  have hone : ∀ p : ι, (fun i => ((Pi.single p 1 : ι → ℤ) i : ℝ)) = Pi.single p (1 : ℝ) :=
    fun p => funext fun i => by rcases eq_or_ne i p with rfl | h <;> simp [*]
  have hx1 : ∀ p t, x p (t + 1) = x p t := fun p t => by
    change a (Pi.single p (t + 1)) = a (Pi.single p t)
    rw [Pi.single_add, hadd, ← hone, hint, mul_one]
  have ha0 : a 0 = 1 := by simpa using hadd 0 0
  have hneg : ∀ p t, x p (-t) = (x p t)⁻¹ := fun p t => eq_inv_of_mul_eq_one_left (by
    change a (Pi.single p (-t)) * a (Pi.single p t) = 1
    rw [← hadd, ← Pi.single_add, neg_add_cancel, Pi.single_zero, ha0])
  -- the frames with trivial transports and their loop
  let c : ℝ → SurfaceConnection G g 0 m := fun t => circleConnection g k 1 (x q' t)
  have hc : Continuous c := continuous_const.prodMk
    ((continuous_mulSingle (A := fun _ : Fin m => G) k).comp (hx q'))
  let C : ℝ → Fin (m + 1) → Conjugation G := fun t => (SurfaceConnection.outMap _ _ _ _).1 (c t)
  have hhead : ∀ t, (c t).headHolonomy = x q' (1 - t) := fun t => by
    rw [headHolonomy_circleConnection, ← hneg, sub_eq_neg_add, hx1]
  have hC0 : ∀ t, C t 0 = Conjugation.mk (x q' (1 - t)) := fun t =>
    congrArg Conjugation.mk (hhead t)
  have hCs : ∀ t j, C t (Fin.succ j) = Conjugation.mk ((Pi.mulSingle k (x q' t) : Fin m → G) j) :=
    fun t j => rfl
  obtain ⟨-, ⟨S⟩, -⟩ := id (hB q')
  obtain ⟨p₁, hp₁⟩ := τ.surjective_proj (Conjugation.mk 1)
  let r : ℝ → Fin (m + 1) → P := fun t =>
    Fin.cons (S.frame (1 - t)) (Function.update (fun _ => p₁) k (S.frame t))
  have hr : ∀ j, ContinuousOn (fun t => r t j) (Icc 0 1) := fun j => by
    induction j using Fin.cases with
    | zero =>
      exact S.continuous_frame.comp (continuous_const.sub continuous_id).continuousOn fun t ht =>
        ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    | succ j =>
      change ContinuousOn (fun t => Function.update (fun _ => p₁) k (S.frame t) j) (Icc 0 1)
      rcases eq_or_ne j k with rfl | hj
      · simpa only [Function.update_self] using S.continuous_frame
      · simpa only [Function.update_of_ne hj] using continuousOn_const
  have hrp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, τ.proj (r t j) = C t j := fun t ht j => by
    induction j using Fin.cases with
    | zero => exact (S.proj_frame _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩).trans (hC0 t).symm
    | succ j =>
      change τ.proj (Function.update (fun _ => p₁) k (S.frame t) j) = _
      rw [hCs]
      rcases eq_or_ne j k with rfl | hj
      · rw [Function.update_self, Pi.mulSingle_eq_same, S.proj_frame t ht]
      · rw [Function.update_of_ne hj, Pi.mulSingle_eq_of_ne hj, hp₁]
  have hc1 : ∀ t, c (t + 1) = c t := fun t => by simp only [c, hx1]
  have hmon := hasLoopMonodromy_power T ν ha hadd hint (c := C)
    (congrArg (SurfaceConnection.outMap _ _ _ _).1 (by simpa using hc1 0)) hr hrp k.succ
    (ℓ := fun i' => (B q' i' : ℝ)) (by
      simp only [hCs, Pi.mulSingle_eq_same]
      exact hB q')
  -- the torus at the end of the path moves these frames, up to periodic operators, to all others
  obtain ⟨-, ⟨S'⟩, -⟩ := id hmon
  have hFp : ∀ t, τ'.proj (F (c t)) = fun j => (C t j, WithTrivialAction.mk 0) :=
    fun t => hF.proj_frame _
  obtain ⟨v, hv⟩ := τ'.exists_act_eq (S'.frame 0) (F (c 0)) (by
    rw [S'.proj_frame 0 (by simp), hFp])
  have hdeg := hasFrameDegree_of_hasLoopMonodromy
    (fun y y' => by rw [hadd, Pi.mulSingle_mul]) hmon (F₀ := fun t => F (c t))
    (hF.continuous_frame.comp hc) (fun t => by rw [hc1]) (fun t _ => hFp t)
    (π := fun y => star v * S'.rep 0 y * v)
    (fun z => by rw [S'.rep_int 0 (by simp), mul_one, Unitary.star_mul_self]) (fun y => by
      rw [← hv, τ'.smul_act, S'.smul_frame 0 (by simp), τ'.act_mul, τ'.act_mul, ← mul_assoc,
        ← mul_assoc, Unitary.mul_star_self, one_mul]) q (m := B q' q) rfl
  have hcancel : ∀ (p : Q') (V W : unitary (H →L[ℂ] H)),
      τ'.act (τ'.act p V) (star V * W) = τ'.act p W := fun p V W => by
    rw [τ'.act_mul, ← mul_assoc, Unitary.mul_star_self, one_mul]
  have hω := hdeg.act (ω := fun s => star (star v * S'.rep 0 (Pi.single q s) * v) *
    π (Pi.mulSingle k.succ (x q s))) (fun w => ?_) fun s => ?_
  · convert hω using 3 with s t
    have hs : (Pi.mulSingle k.succ (x q (-s)) : Fin (m + 1) → G) *
        Pi.mulSingle k.succ (x q s) = 1 := by
      rw [← Pi.mulSingle_mul, hneg, inv_mul_cancel, Pi.mulSingle_one]
    refine Eq.trans ?_ (hcancel _ _ _).symm
    refine Eq.trans ?_ (congrArg (τ'.act · _) (hF.smul_frame _ _)).symm
    refine Eq.trans ?_ (τ'.act_mul _ _ _).symm
    rw [← map_mul, hs, map_one, τ'.act_one, torusConnection_single_inr ha0,
      ← mulSingle_smul_circleConnection k (show a _ * a _ = a _ * a _ by rw [← hadd, ← hadd,
        add_comm]), ← hneg]
  · have h₁ : IsStrongOn (fun s : ℝ => S'.rep 0 (Pi.single q s)) univ :=
      IsStrongOn.comp (u := fun z : ℝ × (ι → ℝ) => S'.rep z.1 z.2) S'.continuous_rep
        (g := fun s => (0, Pi.single q s)) (continuous_const.prodMk
          (continuous_single (A := fun _ : ι => ℝ) q)).continuousOn fun s _ => ⟨by simp, trivial⟩
    have h₂ : IsStrongOn (fun s : ℝ => π (Pi.mulSingle k.succ (x q s))) univ := fun w =>
      ((hF.continuous_rep w).comp ((continuous_mulSingle (A := fun _ : Fin (m + 1) => G)
        k.succ).comp (hx q))).continuousOn
    exact continuousOn_univ.1 ((((isStrongOn_const (star v) univ).mul h₁).mul
      (isStrongOn_const v univ)).star.mul h₂ w)
  · rw [hx1, Pi.single_add, S'.rep_add 0 (by simp), ← hone, S'.rep_int 0 (by simp), mul_one]

end Circle

end ConjugationTwisting

end KTheory
