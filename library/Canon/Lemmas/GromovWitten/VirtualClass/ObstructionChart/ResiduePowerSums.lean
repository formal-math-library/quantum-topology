/-
The power sums of the branch points in the chart of the residues.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ChartBranch
import Canon.Lemmas.GromovWitten.VirtualClass.GraphValue
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Graph
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.PowerSums

/-!
# Branch points in the chart of the residues

The stable maps near the fixed maps with a graph are vectors at the vertices of the graph for which
the residues are zero.  The power sums of the branch points of these maps extend to all vectors, and
the vectors contract to the fixed maps.

## Main results

* `GromovWitten.FixedMaps.exists_extension_branchMap`: the power sums.
* `GromovWitten.FixedMaps.scale_mem_residueDomain`: the contraction.
-/

open Function Set Topology StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane GromovWitten.VertexChart
open scoped Nat

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- A vector that all scalars fix is zero, if no weight is. -/
theorem WeightVector.eq_zero_of_smul {n : ℕ} {k : Fin n → ℤ} (hk : ∀ i, k i ≠ 0)
    {v : WeightVector k} (h : ∀ t : Unit → ℂˣ, t • v = v) : v = (0 : Fin n → ℂ) := by
  refine funext fun i => by_contra fun h0 => hk i ?_
  have h1 := congrFun (h fun _ => Units.mk0 2 two_ne_zero) i
  rw [WeightVector.smul_apply, Units.smul_def, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    smul_eq_mul] at h1
  have h2 := congrArg norm (mul_right_cancel₀ h0 (h1.trans (one_mul (v i)).symm))
  rw [norm_zpow, norm_one, Complex.norm_ofNat] at h2
  exact (zpow_eq_one_iff_right₀ two_pos.le (by norm_num)).1 h2

/-- The scalars commute with the action by a scalar and its inverse. -/
theorem Orbibundle.inverseAction_scale {B₀ B₁ : Type} [TopologicalSpace B₀] [TopologicalSpace B₁]
    {D₀ D₁ v₀ v₁ : ℕ} {chart₀ : B₀ → OrbifoldChart D₀ B₀} {chart₁ : B₁ → OrbifoldChart D₁ B₁}
    {w₀ : Fin v₀ → ℕ} {w₁ : Fin v₁ → ℕ} (E₀ : Orbibundle chart₀ w₀) (E₁ : Orbibundle chart₁ w₁)
    (t : ℂˣ) (s : ℂ) (x : (E₀.prod E₁).Total) :
    (inverseAction E₀ E₁).act t ((E₀.prod E₁).scale s x) =
      (E₀.prod E₁).scale s ((inverseAction E₀ E₁).act t x) := by
  refine Prod.ext ?_ ?_
  · exact (E₀.mul_scale _ _ _).symm.trans ((congrArg (E₀.scale · x.1) (mul_comm _ _)).trans
      (E₀.mul_scale _ _ _))
  · exact (E₁.mul_scale _ _ _).symm.trans ((congrArg (E₁.scale · x.2) (mul_comm _ _)).trans
      (E₁.mul_scale _ _ _))

/-- The scalars on the vectors at all vertices. -/
theorem CurveBundle.scale_sidesTotal {a b : ℕ} {g n : Fin a ⊕ Fin b → ℕ} {ι : Fin a ⊕ Fin b → Type}
    [∀ v, Fintype (ι v)] {w : ∀ v, ι v → ℕ} (V : ∀ v, CurveBundle (g v) (n v) (w v))
    (hw : ∀ v i, 0 < w v i) (hg : ∀ v, 2 < 2 * g v + n v) (s : ℂ) (x : ∀ v, (V v).Total) :
    (sides V hw hg).scale s (sidesTotal V hw hg x) = sidesTotal V hw hg fun v => s • x v :=
  Prod.ext (funext fun _ => (V _).scale_smallTotal _ _ _ _)
    (funext fun _ => (V _).scale_smallTotal _ _ _ _)

namespace VertexChart

variable {a b m : ℕ} {g n r : Fin a ⊕ Fin b → ℕ} {X : ∀ v, VertexChart (g v) (n v) m (r v)}
  {hg : ∀ v, 2 < 2 * g v + n v} {hm : 0 < m}

/-- Vectors for which the residues are zero, on the small copies. -/
def toSideZeros (y : ∀ v, (X v).bundle.Total) (hy : ∀ v, y v ∈ (X v).zeros) : SideZeros X hg hm :=
  ⟨fun v => (X v).bundle.toSmall (X v).weight_pos (hg v) (y v), fun v => by
    refine mem_of_eq_of_mem (congrArg (fun x => CurveBundle.toSmall _ _ _ ((X v).residue x))
      (Homeomorph.symm_apply_apply _ _)) ?_
    exact (CurveBundle.toSmall_mem_range_zero ..).2 (hy v)⟩

/-- Their branch points. -/
theorem sideBranch_toSideZeros {N : ℕ} (ι : Fin N → Fin a ⊕ Fin b) {y : ∀ v, (X v).bundle.Total}
    (hy : ∀ v, y v ∈ (X v).zeros) : sideBranch ι (toSideZeros (hg := hg) (hm := hm) y hy) =
      ∑ i, (X (ι i)).branch (y (ι i)) :=
  Finset.sum_congr rfl fun i _ => congrArg (X (ι i)).branch (Homeomorph.symm_apply_apply _ _)

variable (X hg hm) in
/-- **The power sums of the branch points extend to all vectors** at the vertices. -/
theorem exists_extension_sideVectors {q : ℕ} (hq : ∑ v, r v = q + 1) :
    ∃ Q : C((sideVectorsAction X hg).Space,
        WeightVector fun i => m * FormSpace.chartWeight (leftNumber hq) i),
      (∀ (t : Unit → ℂˣ) x, Q (t • x) = t • Q x) ∧
        (∀ x, sideResidue X hg hm x ∈ range (sideForms hg hm).zero →
          (Q x = 0 ↔ x ∈ range (sideVectors X hg).zero)) ∧
        ∀ y hy, FormSpace.ofPowerSums (leftNumber hq) (Q (sideVectorsTotal X hg y) : Fin _ → ℂ) =
          sideForm X hg hm hq (toSideZeros y hy) := by
  obtain ⟨Q, hQ, hs⟩ := exists_extension_sidePowerSum X hg hm hq
  let F : C((sideVectors X hg).Total,
      (∀ i, ((X (.inl i)).bundle.small (X _).weight_pos (hg _)).Total) ×
        (∀ i, ((X (.inr i)).bundle.small (X _).weight_pos (hg _)).Total)) :=
    ⟨fun x => (fun i => CurveBundle.toSmall _ _ _ ((sideVectorsTotal X hg).symm x (.inl i)),
      fun i => CurveBundle.toSmall _ _ _ ((sideVectorsTotal X hg).symm x (.inr i))), by fun_prop⟩
  have hF (y) : F (sideVectorsTotal X hg y) = (fun i => CurveBundle.toSmall _ _ _ (y (.inl i)),
      fun i => CurveBundle.toSmall _ _ _ (y (.inr i))) :=
    congrArg (fun y : ∀ v, (X v).bundle.Total =>
      ((fun i => (X (.inl i)).bundle.toSmall (X _).weight_pos (hg _) (y (.inl i))),
        fun i => (X (.inr i)).bundle.toSmall (X _).weight_pos (hg _) (y (.inr i))))
      ((sideVectorsTotal X hg).symm_apply_apply y)
  have hQ' (y hy) : Q (F (sideVectorsTotal X hg y)) = sidePowerSum X hg hm hq (toSideZeros y hy) :=
    (congrArg Q (hF y)).trans (hQ (toSideZeros y hy))
  have hs' (t : Unit → ℂˣ) : ∀ x : (sideVectorsAction X hg).Space, Q (F (t • x)) = t • Q (F x) := by
    refine (sideVectorsTotal X hg).surjective.forall.2 fun y => ?_
    refine (congrArg (fun x => Q (F x)) (CurveBundle.sidesAction_sidesTotal (fun v => (X v).bundle)
      (fun v => (X v).weight_pos) hg (t ()) y)).trans ?_
    change Q (F (sideVectorsTotal X hg _)) = t • Q (F (sideVectorsTotal X hg y))
    rw [hF, hF, ← hs]
    refine congrArg Q (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · exact ((X _).bundle.scale_toSmall _ _ _ _).symm
    · refine ((X _).bundle.scale_toSmall _ _ _ _).symm.trans ?_
      rw [← Units.val_inv_eq_inv_val]
      rfl
  refine ⟨Q.comp F, hs', (sideVectorsTotal X hg).surjective.forall.2 fun y hy => ⟨fun h => ?_, ?_⟩,
    fun y hy => ?_⟩
  · exact (CurveBundle.sidesTotal_mem_range_zero ..).2 fun v =>
      (CurveBundle.toSmall_mem_range_zero ..).1 (mem_range_zero_of_sidePowerSum _ _ _ hq
        ((hQ' y ((sideResidue_mem_range_zero _ _ _).1 hy)).symm.trans h) v)
  · rintro ⟨b, hb⟩
    refine WeightVector.eq_zero_of_smul (fun i => mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') ?_)
      fun t => ?_
    · exact sub_ne_zero.2 fun h => Fin.succAbove_ne (leftNumber hq) i (Fin.ext (by
        exact_mod_cast h.symm))
    · rw [← hb]
      exact (hs' t _).symm.trans (congrArg (fun x => Q (F x))
        ((sideVectorsAction X hg).act_zero (t ()) b))
  · exact (congrArg (FormSpace.ofPowerSums (leftNumber hq)) (hQ' y hy)).trans
      (ofPowerSums_sidePowerSum ..)

/-- Without branch points all vectors with residues zero are zero. -/
theorem mem_range_zero_of_sum_eq_zero (h : ∑ v, r v = 0) {x : (sideVectors X hg).Total}
    (hx : sideResidue X hg hm x ∈ range (sideForms hg hm).zero) :
    x ∈ range (sideVectors X hg).zero := by
  obtain ⟨y, rfl⟩ := (sideVectorsTotal X hg).surjective x
  have hy := (sideResidue_mem_range_zero _ _ _).1 hx
  refine (CurveBundle.sidesTotal_mem_range_zero ..).2 fun v =>
    (X v).eq_zero_of_branch _ (hy v) (Multiset.eq_replicate.2
      ⟨(X v).card_branch _ (hy v), fun z hz => ?_⟩)
  have h0 := ((X v).card_branch _ (hy v)).trans
    (Finset.sum_eq_zero_iff.1 h v (Finset.mem_univ v))
  rw [Multiset.card_eq_zero.1 h0] at hz
  exact absurd hz (Multiset.notMem_zero z)

end VertexChart

namespace FixedMaps

variable {g d a b e : ℕ} (hd : 0 < d) (Γ : FixedGraph g d 0 a b e)

/-- **The branch divisors of the maps** in the chart of the residues. -/
theorem sideForm_toSideZeros {q : ℕ} (hq : ∑ v, branchNumber Γ v = q + 1)
    (hr : q + 1 + 2 = 2 * g + 2 * d) (y : graphDomain Γ hd) :
    sideForm (graphVertex hd Γ) (two_lt_numPoints Γ ![]) d.factorial_pos hq
      (toSideZeros y.1.1 y.1.2) = branchMap hd hr (graphDomainMap Γ hd y) := by
  refine congrFun (eq_of_orbitSpan (χ := powMonoidHom (d !)) (F := fun y : graphDomain Γ hd =>
    sideForm (graphVertex hd Γ) (two_lt_numPoints Γ ![]) d.factorial_pos hq
      (toSideZeros y.1.1 y.1.2)) (G := fun y => branchMap hd hr (graphDomainMap Γ hd y))
    (fun t y => ?_) (fun t y => ?_) fun y => ?_) y
  · refine (congrArg _ (Subtype.ext (funext fun v => ?_))).trans (sideForm_smul _ _ _ hq t _)
    refine ((graphVertex hd Γ v).bundle.scale_toSmall _ _ _ _).symm.trans ?_
    refine congrArg (fun s : ℂ => Orbibundle.scale _ s _) ?_
    rw [vertexScalar]
    split_ifs
    exacts [Units.val_inv_eq_inv_val _, rfl]
  · exact (congrArg _ (graphDomainMap_smul t y)).trans (branchMap_smul ..)
  · obtain ⟨f, hf⟩ := exists_isChartMap (discPartHomeomorph Γ hd y)
    refine Eq.trans ?_ (congrArg (branchMap hd hr) hf.graphDomainMap_eq).symm
    rw [branchMap_toSmallModuli]
    refine congrArg FormSpace.ofPoints (Subtype.ext (Eq.trans ?_ hf.branchPoints_eq.symm))
    exact congrArg₂ (· + ·) (congrArg (Multiset.map _) (sideBranch_toSideZeros .inl y.1.2))
      (congrArg (Multiset.map _) (sideBranch_toSideZeros .inr y.1.2))

/-- **The power sums of the branch points extend to all vectors** of the chart of the residues. -/
theorem exists_extension_branchMap {q : ℕ} (hq : ∑ v, branchNumber Γ v = q + 1)
    (hr : q + 1 + 2 = 2 * g + 2 * d) : ∃ Q : C((residueObstructionChart hd Γ).action.Space,
      WeightVector fun i => (residueObstructionChart hd Γ).power *
        FormSpace.chartWeight (leftNumber hq) i),
      (∀ (t : Unit → ℂˣ) x, Q (t • x) = t • Q x) ∧
      (∀ x, (residueObstructionChart hd Γ).toFun x ∈
          range (residueObstructionChart hd Γ).obstructions.zero →
        (Q x = 0 ↔ x ∈ range (residueObstructionChart hd Γ).deformations.zero)) ∧
      ∀ x : (residueObstructionChart hd Γ).domain, FormSpace.ofPowerSums (leftNumber hq)
        (Q x.1 : Fin (q + 1) → ℂ) = branchMap hd hr ((residueObstructionChart hd Γ).toSpace x) := by
  obtain ⟨Q, hs, hQ, hQf⟩ := exists_extension_sideVectors (graphVertex hd Γ)
    (two_lt_numPoints Γ ![]) d.factorial_pos hq
  refine ⟨Q, hs, hQ, (domainHomeomorph hd Γ).surjective.forall.2 fun y => ?_⟩
  exact (hQf y.1.1 y.1.2).trans ((sideForm_toSideZeros hd Γ hq hr y).trans
    (congrArg (branchMap hd hr) (residueToSpace_domainHomeomorph hd Γ y).symm))

/-- **The vectors that belong to stable maps contract** to the zero vectors. -/
theorem scale_mem_residueDomain (s : unitInterval) : ∀ x ∈ (residueObstructionChart hd Γ).domain,
    (residueObstructionChart hd Γ).deformations.scale ((s : ℝ) : ℂ) x ∈
      (residueObstructionChart hd Γ).domain := by
  rintro _ ⟨y, ⟨t, ht⟩, rfl⟩
  let s' : ℂ := ((s : ℝ) : ℂ)
  let y' : GraphZeros Γ hd := ⟨fun v => s' • y.1 v, fun v => smul_mem_zeros (y.2 v) s'⟩
  refine ⟨y', ⟨t, fun v z hz => ?_⟩, (CurveBundle.scale_sidesTotal ..).symm⟩
  have h1 : (t • y').1 v = s' • (t • y).1 v := by
    rw [graphZeros_smul, graphZeros_smul, smul_smul, mul_comm, mul_smul]
  have h2 := (congrArg (z ∈ (graphModel Γ hd v).branch ·) h1).mp hz
  rw [(graphModel Γ hd v).branch_smul _ ((t • y).2 v)] at h2
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 h2
  have hs : ‖s'‖ ≤ 1 := (Complex.norm_real _).trans_le ((Real.norm_of_nonneg s.2.1).trans_le s.2.2)
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg u) (pow_le_one₀ (norm_nonneg _) hs)).trans_lt
    (ht v u hu)

/-- The torus commutes with the contraction. -/
theorem act_scale_residueObstructionChart (t : ℂˣ) (s : ℂ)
    (x : (residueObstructionChart hd Γ).deformations.Total) :
    (residueObstructionChart hd Γ).action.act t
        ((residueObstructionChart hd Γ).deformations.scale s x) =
      (residueObstructionChart hd Γ).deformations.scale s
        ((residueObstructionChart hd Γ).action.act t x) :=
  Orbibundle.inverseAction_scale _ _ t s x

/-- There are at least as many residues and branch points as vectors. -/
theorem rank_residueObstructionChart_le : (residueObstructionChart hd Γ).rank ≤
    (residueObstructionChart hd Γ).obstructionRank + ∑ v, branchNumber Γ v := by
  have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    (Nat.le_add_right _ _).trans_eq (graphVertex hd Γ v).card_coord
  rw [Finset.sum_add_distrib, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  refine h.trans_eq (congrArg (· + _) ?_)
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => (Fintype.card_fin _).symm)
    (Finset.sum_congr rfl fun _ _ => (Fintype.card_fin _).symm)

/-- Without branch points only the zero vectors belong to stable maps. -/
theorem mem_range_zero_of_sum_branchNumber_eq_zero (h : ∑ v, branchNumber Γ v = 0)
    (x : (residueObstructionChart hd Γ).deformations.Total)
    (hx : (residueObstructionChart hd Γ).toFun x ∈
      range (residueObstructionChart hd Γ).obstructions.zero) :
    x ∈ range (residueObstructionChart hd Γ).deformations.zero :=
  mem_range_zero_of_sum_eq_zero h hx

/-- **The vectors of maps with the fixed branch divisor** are the zero vectors. -/
theorem mem_range_zero_of_branchMap {r : ℕ} (hr : r + 2 = 2 * g + 2 * d) {j : Fin (r + 1)}
    (hj : ∑ v, branchNumber Γ (.inl v) = j) {x : (residueObstructionChart hd Γ).domain}
    (hx : branchMap hd hr ((residueObstructionChart hd Γ).toSpace x) = .point j) :
    x.1 ∈ range (residueObstructionChart hd Γ).deformations.zero := by
  obtain ⟨U, -, hU⟩ := (residueObstructionChart hd Γ).exists_isOpen
  have hx' := ((hU _).1 x.2).2
  have h := sum_branchNumber_add_two hd Γ
  cases r with
  | zero => exact mem_range_zero_of_sum_branchNumber_eq_zero hd Γ (by omega) _ hx'
  | succ q =>
    have hq : ∑ v, branchNumber Γ v = q + 1 := by omega
    obtain ⟨Q, -, hQ0, hQ⟩ := exists_extension_branchMap hd Γ hq hr
    obtain rfl : leftNumber hq = j := Fin.ext hj
    exact (hQ0 _ hx').1 ((FormSpace.ofPowerSums_eq_point_iff _).1 ((hQ x).trans hx))

end FixedMaps

end GromovWitten
