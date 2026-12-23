/-
Compact groups of unitary matrices, the Lie algebra of `SU(2)` and products of groups.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Gauge.SU2

/-!
# Compact groups of unitary matrices; the Lie algebra of `SU(2)` is simple

* `Gauge.isCompact_unitaryGroup`, `Gauge.isCompact_specialUnitaryGroup`: the unitary and the
  special unitary group are compact.
* `Gauge.isCompact_bot`, `Gauge.simplyConnectedSpace_bot`: the trivial group is compact and simply
  connected.
* `Gauge.exists_inv_mem_of_isCompact`: a compact set of invertible matrices that is closed under
  products and contains `1` is closed under inverses.
* `Gauge.exists_mul_ne_mul_lieAlgebra_specialUnitaryGroup_two`: the Lie algebra of `SU(2)` is not
  abelian.
* `Gauge.eq_bot_or_eq_of_ideal_of_cross`: a real Lie algebra of matrices whose bracket is a
  multiple of the cross product has no ideals other than zero and itself.
* `Gauge.eq_bot_or_eq_of_ideal_lieAlgebra_specialUnitaryGroup_two`: the Lie algebra of `SU(2)`
  has no ideals other than zero and itself.
* `Gauge.lieAlgebra_blockDiagonal`, `Gauge.isCompact_blockDiagonal`,
  `Gauge.simplyConnectedSpace_blockDiagonal`: the Lie algebra, compactness and simple
  connectedness of a product of groups, written as a group of block diagonal matrices.
* `Gauge.exists_ideal_lieAlgebra_blockDiagonal_specialUnitaryGroup_two`: the Lie algebra of
  `SU(2) × SU(2)` has an ideal other than zero and itself.
* `Gauge.specialUnitaryCone`, `Gauge.specialUnitaryRay`: the multiples `s • U` of the matrices of
  `SU(2)` by the numbers `0 ≤ s ≤ 1`, and by the numbers `s ≥ 1`.  Both are closed under products,
  simply connected, and have the Lie algebra of `SU(2)`; the first is compact and contains the
  zero matrix, the second consists of invertible matrices and is not compact.
-/

open scoped Matrix.Norms.L2Operator
open Matrix Filter

noncomputable section

namespace Gauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Compactness -/

/-- The unitary group is a closed set of matrices. -/
theorem isClosed_unitaryGroup : IsClosed (unitaryGroup n ℂ : Set (Matrix n n ℂ)) :=
  isClosed_unitary

/-- The unitary group is compact. -/
theorem isCompact_unitaryGroup : IsCompact (unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitaryGroup ?_
  refine (Metric.isBounded_closedBall (x := (0 : Matrix n n ℂ)) (r := 1)).subset ?_
  intro A hA
  rw [mem_closedBall_zero_iff]
  rcases subsingleton_or_nontrivial (Matrix n n ℂ) with h | h
  · rw [Subsingleton.elim A 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hA).le

/-- Unitary matrices are invertible. -/
theorem isUnit_of_mem_unitaryGroup {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : IsUnit U :=
  ⟨⟨U, star U, mem_unitaryGroup_iff.mp hU, mem_unitaryGroup_iff'.mp hU⟩, rfl⟩

/-- The special unitary group is compact. -/
theorem isCompact_specialUnitaryGroup :
    IsCompact (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  have h : (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) =
      (unitaryGroup n ℂ : Set (Matrix n n ℂ)) ∩ (fun A : Matrix n n ℂ => A.det) ⁻¹' {1} := by
    ext A
    simp [mem_specialUnitaryGroup_iff]
  rw [h]
  exact isCompact_unitaryGroup.inter_right
    (isClosed_singleton.preimage (continuous_id.matrix_det))

/-- The trivial group is compact. -/
theorem isCompact_bot : IsCompact ((⊥ : Submonoid (Matrix n n ℂ)) : Set (Matrix n n ℂ)) := by
  rw [Submonoid.coe_bot]
  exact isCompact_singleton

/-- The trivial group is simply connected. -/
theorem simplyConnectedSpace_bot : SimplyConnectedSpace (⊥ : Submonoid (Matrix n n ℂ)) := by
  have : Unique (⊥ : Submonoid (Matrix n n ℂ)) :=
    ⟨⟨1⟩, fun g => Subtype.ext (Submonoid.mem_bot.mp g.2)⟩
  exact SimplyConnectedSpace.ofContractible _

/-! ### Inverses -/

/-- A compact set of invertible matrices that contains `1` and is closed under products is closed
under inverses: it is a group. -/
theorem exists_inv_mem_of_isCompact {G : Submonoid (Matrix n n ℂ)} (hU : ∀ g ∈ G, IsUnit g)
    (hG : IsCompact (G : Set (Matrix n n ℂ))) {g : Matrix n n ℂ} (hg : g ∈ G) :
    ∃ h ∈ G, h * g = 1 ∧ g * h = 1 := by
  obtain ⟨a, haG, φ, hφ, hlim⟩ := hG.tendsto_subseq (x := fun k : ℕ => g ^ k)
    (fun k => pow_mem hg k)
  obtain ⟨b, hbG, ψ, hψ, hlim2⟩ := hG.tendsto_subseq
    (x := fun k : ℕ => g ^ (φ (k + 1) - φ k - 1)) (fun k => pow_mem hg _)
  have hpow : ∀ k, g * g ^ (φ (k + 1) - φ k - 1) * g ^ φ k = g ^ φ (k + 1) := by
    intro k
    have hlt : φ k < φ (k + 1) := hφ (Nat.lt_succ_self k)
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have h1 : Tendsto (fun k => g * g ^ (φ (ψ k + 1) - φ (ψ k) - 1) * g ^ φ (ψ k)) atTop
      (nhds (g * b * a)) :=
    (tendsto_const_nhds.mul hlim2).mul (hlim.comp hψ.tendsto_atTop)
  have h2 : Tendsto (fun k => g ^ φ (ψ k + 1)) atTop (nhds a) :=
    hlim.comp ((tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop)
  have heq : g * b * a = a := by
    refine tendsto_nhds_unique ?_ h2
    simpa only [hpow] using h1
  obtain ⟨u, rfl⟩ := hU a haG
  have hgb : g * b = 1 := by
    have h := congrArg (· * (↑u⁻¹ : Matrix n n ℂ)) heq
    simpa [mul_assoc] using h
  exact ⟨b, hbG, mul_eq_one_comm.mp hgb, hgb⟩

/-! ### The Lie algebra of `SU(2)` -/

/-- Two matrices of the Lie algebra of `SU(2)` that do not commute. -/
theorem su2Mat_mul_ne_mul :
    SU2Rep.su2Mat 1 0 0 * SU2Rep.su2Mat 0 1 0 ≠ SU2Rep.su2Mat 0 1 0 * SU2Rep.su2Mat 1 0 0 := by
  intro h
  have h1 := su2Mat_commutator 1 0 0 0 1 0
  rw [h, sub_self] at h1
  have h2 := (SU2Rep.su2Mat_eq_zero_iff.mp h1.symm).2.2
  norm_num at h2

/-- The Lie algebra of `SU(2)` is not abelian. -/
theorem exists_mul_ne_mul_lieAlgebra_specialUnitaryGroup_two :
    ∃ X ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ),
      ∃ Y ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ), X * Y ≠ Y * X :=
  ⟨SU2Rep.su2Mat 1 0 0, su2Mat_mem_lieAlgebra 1 0 0, SU2Rep.su2Mat 0 1 0,
    su2Mat_mem_lieAlgebra 0 1 0, su2Mat_mul_ne_mul⟩

omit [DecidableEq n] in
/-- A real Lie algebra of matrices with a basis `e 1 0 0`, `e 0 1 0`, `e 0 0 1` whose commutators
are a nonzero multiple `c` of the cross product of the coordinates has no ideals other than zero
and itself. -/
theorem eq_bot_or_eq_of_ideal_of_cross (L : Set (Matrix n n ℂ)) (e : ℝ → ℝ → ℝ → Matrix n n ℂ)
    (c : ℝ) (hc : c ≠ 0) (hL : ∀ X, X ∈ L ↔ ∃ x y z, X = e x y z)
    (hadd : ∀ x y z, e x y z = x • e 1 0 0 + y • e 0 1 0 + z • e 0 0 1)
    (hcomm : ∀ x y z u v w, e x y z * e u v w - e u v w * e x y z =
      e (c * (y * w - z * v)) (c * (z * u - x * w)) (c * (x * v - y * u)))
    (I : Submodule ℝ (Matrix n n ℂ)) (hI : (I : Set (Matrix n n ℂ)) ⊆ L)
    (hid : ∀ X ∈ L, ∀ Y ∈ I, X * Y - Y * X ∈ I) :
    I = ⊥ ∨ (I : Set (Matrix n n ℂ)) = L := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨Y, hYI, hY0⟩ := (Submodule.ne_bot_iff I).mp hbot
  obtain ⟨a, b, d, rfl⟩ := (hL Y).mp (hI hYI)
  -- brackets with the elements of the Lie algebra
  have hbr : ∀ x y z u v w : ℝ, e u v w ∈ I →
      e (c * (y * w - z * v)) (c * (z * u - x * w)) (c * (x * v - y * u)) ∈ I := by
    intro x y z u v w h
    rw [← hcomm]
    exact hid _ ((hL _).mpr ⟨x, y, z, rfl⟩) _ h
  have hsm : ∀ (r : ℝ) (u v w : ℝ), r ≠ 0 → e (r * u) (r * v) (r * w) ∈ I → e u v w ∈ I := by
    intro r u v w hr h
    have : e (r * u) (r * v) (r * w) = r • e u v w := by
      rw [hadd (r * u), hadd u, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    rw [this] at h
    exact (Submodule.smul_mem_iff I hr).mp h
  -- the three basis matrices lie in `I`
  have hbasis : e 1 0 0 ∈ I ∧ e 0 1 0 ∈ I ∧ e 0 0 1 ∈ I := by
    have h1 := hbr 1 0 0 a b d hYI
    have h2 := hbr 0 1 0 a b d hYI
    have h3 := hbr 0 0 1 a b d hYI
    have habc : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0 := by
      by_contra hcon
      rw [not_or, not_or, not_not, not_not, not_not] at hcon
      obtain ⟨rfl, rfl, rfl⟩ := hcon
      apply hY0
      rw [hadd]
      simp
    have hcc : c * c ≠ 0 := mul_ne_zero hc hc
    rcases habc with ha | hb | hd
    · have h21 := hbr 1 0 0 _ _ _ h2
      have h31 := hbr 1 0 0 _ _ _ h3
      have he2 : e 0 1 0 ∈ I := by
        apply hsm (c * c * a) 0 1 0 (mul_ne_zero hcc ha)
        convert h21 using 2 <;> ring
      have he3 : e 0 0 1 ∈ I := by
        apply hsm (c * c * a) 0 0 1 (mul_ne_zero hcc ha)
        convert h31 using 2 <;> ring
      have he1 : e 1 0 0 ∈ I := by
        apply hsm c 1 0 0 hc
        convert hbr 0 1 0 0 0 1 he3 using 2 <;> ring
      exact ⟨he1, he2, he3⟩
    · have h12 := hbr 0 1 0 _ _ _ h1
      have h32 := hbr 0 1 0 _ _ _ h3
      have he1 : e 1 0 0 ∈ I := by
        apply hsm (c * c * b) 1 0 0 (mul_ne_zero hcc hb)
        convert h12 using 2 <;> ring
      have he3 : e 0 0 1 ∈ I := by
        apply hsm (c * c * b) 0 0 1 (mul_ne_zero hcc hb)
        convert h32 using 2 <;> ring
      have he2 : e 0 1 0 ∈ I := by
        apply hsm c 0 1 0 hc
        convert hbr 0 0 1 1 0 0 he1 using 2 <;> ring
      exact ⟨he1, he2, he3⟩
    · have h13 := hbr 0 0 1 _ _ _ h1
      have h23 := hbr 0 0 1 _ _ _ h2
      have he1 : e 1 0 0 ∈ I := by
        apply hsm (c * c * d) 1 0 0 (mul_ne_zero hcc hd)
        convert h13 using 2 <;> ring
      have he2 : e 0 1 0 ∈ I := by
        apply hsm (c * c * d) 0 1 0 (mul_ne_zero hcc hd)
        convert h23 using 2 <;> ring
      have he3 : e 0 0 1 ∈ I := by
        apply hsm c 0 0 1 hc
        convert hbr 1 0 0 0 1 0 he2 using 2 <;> ring
      exact ⟨he1, he2, he3⟩
  refine Set.Subset.antisymm hI ?_
  intro X hX
  obtain ⟨x, y, z, rfl⟩ := (hL X).mp hX
  rw [SetLike.mem_coe, hadd]
  exact I.add_mem (I.add_mem (I.smul_mem _ hbasis.1) (I.smul_mem _ hbasis.2.1))
    (I.smul_mem _ hbasis.2.2)

/-- The Lie algebra of `SU(2)` has no ideals other than zero and itself. -/
theorem eq_bot_or_eq_of_ideal_lieAlgebra_specialUnitaryGroup_two
    (I : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (hI : (I : Set (Matrix (Fin 2) (Fin 2) ℂ)) ⊆ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ))
    (hid : ∀ X ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ), ∀ Y ∈ I, X * Y - Y * X ∈ I) :
    I = ⊥ ∨ (I : Set (Matrix (Fin 2) (Fin 2) ℂ)) = lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  refine eq_bot_or_eq_of_ideal_of_cross _ SU2Rep.su2Mat 2 two_ne_zero ?_ ?_ ?_ I hI hid
  · intro X
    rw [lieAlgebra_specialUnitaryGroup_two]
    exact SU2Rep.mem_su2_iff_exists
  · intro x y z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SU2Rep.su2Mat]
  · intro x y z u v w
    exact su2Mat_commutator x y z u v w

/-! ### Products of groups, as groups of block diagonal matrices -/

section BlockDiagonal

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The exponential of a block diagonal matrix. -/
theorem exp_smul_blockDiagonal (t : ℝ) (X : m → Matrix n n ℂ) :
    NormedSpace.exp (t • blockDiagonal X) = blockDiagonal fun k => NormedSpace.exp (t • X k) := by
  rw [← blockDiagonal_smul, Matrix.exp_blockDiagonal]
  congr 1
  funext k
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (Pi.evalRingHom (fun _ : m => Matrix n n ℂ) k)
    (continuous_apply k) (t • X)
    ((NormedSpace.expSeries_radius_eq_top ℂ (m → Matrix n n ℂ)).symm ▸ edist_lt_top _ _)

/-- The Lie algebra of the group of the block diagonal matrices with `k`-th block in `G k`
consists of the block diagonal matrices with `k`-th block in the Lie algebra of `G k`. -/
theorem lieAlgebra_blockDiagonal (G : m → Submonoid (Matrix n n ℂ))
    (G' : Submonoid (Matrix (n × m) (n × m) ℂ))
    (hG' : ∀ Z, Z ∈ G' ↔ ∃ g : m → Matrix n n ℂ, (∀ k, g k ∈ G k) ∧ Z = blockDiagonal g) :
    lieAlgebra G' = blockDiagonal '' {X : m → Matrix n n ℂ | ∀ k, X k ∈ lieAlgebra (G k)} := by
  ext Y
  constructor
  · intro hY
    -- the linear map measuring the failure of being block diagonal
    let L : Matrix (n × m) (n × m) ℂ →ₗ[ℝ] Matrix (n × m) (n × m) ℂ :=
      { toFun := fun Z => Z - blockDiagonal (blockDiag Z)
        map_add' := by
          intro Z W
          rw [blockDiag_add, blockDiagonal_add]
          abel
        map_smul' := by
          intro c Z
          rw [blockDiag_smul, blockDiagonal_smul]
          simp [smul_sub] }
    have hL0 : ∀ t : ℝ, L (NormedSpace.exp (t • Y)) = 0 := by
      intro t
      obtain ⟨g, -, hg⟩ := (hG' _).1 (hY t)
      show NormedSpace.exp (t • Y) - blockDiagonal (blockDiag (NormedSpace.exp (t • Y))) = 0
      rw [hg, blockDiag_blockDiagonal, sub_self]
    have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) Y 0 := by
      have := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
      simpa using this
    have hd2 : HasDerivAt (fun t : ℝ => L (NormedSpace.exp (t • Y))) (L Y) 0 :=
      (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have hd3 : HasDerivAt (fun t : ℝ => L (NormedSpace.exp (t • Y))) 0 0 := by
      have : (fun t : ℝ => L (NormedSpace.exp (t • Y))) = fun _ => 0 := funext hL0
      rw [this]
      exact hasDerivAt_const _ _
    have hLY : L Y = 0 := hd2.unique hd3
    have hY' : Y = blockDiagonal (blockDiag Y) := sub_eq_zero.1 hLY
    refine ⟨blockDiag Y, ?_, hY'.symm⟩
    intro k t
    obtain ⟨g, hgG, hg⟩ := (hG' _).1 (hY t)
    rw [hY', exp_smul_blockDiagonal] at hg
    have := congrFun (blockDiagonal_injective hg) k
    rw [this]
    exact hgG k
  · rintro ⟨X, hX, rfl⟩ t
    rw [exp_smul_blockDiagonal]
    exact (hG' _).2 ⟨_, fun k => hX k t, rfl⟩

/-- Block diagonal matrices with unitary blocks are unitary. -/
theorem blockDiagonal_mem_unitaryGroup {g : m → Matrix n n ℂ}
    (hg : ∀ k, g k ∈ unitaryGroup n ℂ) : blockDiagonal g ∈ unitaryGroup (n × m) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, blockDiagonal_conjTranspose,
    ← blockDiagonal_mul, ← blockDiagonal_one]
  congr 1
  funext k
  exact mem_unitaryGroup_iff.mp (hg k)

/-- Membership in the image of a product of groups under the block diagonal embedding. -/
theorem mem_map_blockDiagonalRingHom_pi (G : m → Submonoid (Matrix n n ℂ))
    (Z : Matrix (n × m) (n × m) ℂ) :
    Z ∈ (Submonoid.pi Set.univ G).map (blockDiagonalRingHom n m ℂ) ↔
      ∃ g : m → Matrix n n ℂ, (∀ k, g k ∈ G k) ∧ Z = blockDiagonal g := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, fun k => hg k (Set.mem_univ k), rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, fun k _ => hg k, rfl⟩

/-- The group of the block diagonal matrices with `k`-th block in the compact set `G k` is
compact. -/
theorem isCompact_blockDiagonal (G : m → Submonoid (Matrix n n ℂ))
    (hG : ∀ k, IsCompact (G k : Set (Matrix n n ℂ)))
    (G' : Submonoid (Matrix (n × m) (n × m) ℂ))
    (hG' : ∀ Z, Z ∈ G' ↔ ∃ g : m → Matrix n n ℂ, (∀ k, g k ∈ G k) ∧ Z = blockDiagonal g) :
    IsCompact (G' : Set (Matrix (n × m) (n × m) ℂ)) := by
  have h : (G' : Set (Matrix (n × m) (n × m) ℂ)) =
      blockDiagonal '' Set.pi Set.univ fun k => (G k : Set (Matrix n n ℂ)) := by
    ext Z
    rw [SetLike.mem_coe, hG']
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, fun k _ => hg k, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, fun k => hg k (Set.mem_univ k), rfl⟩
  rw [h]
  exact (isCompact_univ_pi hG).image (continuous_id.matrix_blockDiagonal)

/-- The group of the block diagonal matrices with two blocks, in two compact simply connected
groups, is simply connected. -/
theorem simplyConnectedSpace_blockDiagonal (G : Fin 2 → Submonoid (Matrix n n ℂ))
    (hG : ∀ k, IsCompact (G k : Set (Matrix n n ℂ)))
    [SimplyConnectedSpace (G 0)] [SimplyConnectedSpace (G 1)]
    (G' : Submonoid (Matrix (n × Fin 2) (n × Fin 2) ℂ))
    (hG' : ∀ Z, Z ∈ G' ↔ ∃ g : Fin 2 → Matrix n n ℂ, (∀ k, g k ∈ G k) ∧ Z = blockDiagonal g) :
    SimplyConnectedSpace G' := by
  have : CompactSpace (G 0) := isCompact_iff_compactSpace.mp (hG 0)
  have : CompactSpace (G 1) := isCompact_iff_compactSpace.mp (hG 1)
  have : SimplyConnectedSpace (G 0 × G 1) := SimplyConnectedSpace.prod
  let f : G 0 × G 1 → Matrix (n × Fin 2) (n × Fin 2) ℂ :=
    fun p => blockDiagonal ![(p.1 : Matrix n n ℂ), (p.2 : Matrix n n ℂ)]
  have hf : Continuous f := by
    refine Continuous.matrix_blockDiagonal ?_
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_subtype_val.comp continuous_snd
  have hinj : Function.Injective f := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ h
    have h' := blockDiagonal_injective h
    have h0 := congrFun h' 0
    have h1 := congrFun h' 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    subst h0 h1
    rfl
  have hemb : Topology.IsEmbedding f := (hf.isClosedEmbedding hinj).isEmbedding
  have huniv : IsSimplyConnected (Set.univ : Set (G 0 × G 1)) :=
    (Homeomorph.Set.univ (G 0 × G 1)).toHomotopyEquiv.simplyConnectedSpace
  have himg : IsSimplyConnected (f '' Set.univ) := hemb.isSimplyConnected_image.mpr huniv
  have hset : (G' : Set (Matrix (n × Fin 2) (n × Fin 2) ℂ)) = f '' Set.univ := by
    ext Z
    rw [SetLike.mem_coe, hG']
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨(⟨g 0, hg 0⟩, ⟨g 1, hg 1⟩), Set.mem_univ _, ?_⟩
      show blockDiagonal ![g 0, g 1] = blockDiagonal g
      congr 1
      funext k
      fin_cases k <;> rfl
    · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, -, rfl⟩
      refine ⟨![a, b], fun k => ?_, rfl⟩
      fin_cases k
      · exact ha
      · exact hb
  rw [← hset] at himg
  exact himg.simplyConnectedSpace

/-- The Lie algebra of the group of the block diagonal matrices with two blocks in `SU(2)`, the
product `SU(2) × SU(2)`, has an ideal other than zero and itself: the matrices of the Lie
algebra whose second block is zero. -/
theorem exists_ideal_lieAlgebra_blockDiagonal_specialUnitaryGroup_two
    (G' : Submonoid (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (hG' : ∀ Z, Z ∈ G' ↔ ∃ g : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ k, g k ∈ specialUnitaryGroup (Fin 2) ℂ) ∧ Z = blockDiagonal g) :
    ∃ I : Submodule ℝ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      (I : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ⊆ lieAlgebra G' ∧
      (∀ X ∈ lieAlgebra G', ∀ Y ∈ I, X * Y - Y * X ∈ I) ∧ I ≠ ⊥ ∧
      (I : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ≠ lieAlgebra G' := by
  have hLie := lieAlgebra_blockDiagonal (fun _ : Fin 2 => specialUnitaryGroup (Fin 2) ℂ) G' hG'
  -- the first block, as a real linear map
  let ℓ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    { toFun := fun X => blockDiagonal (Pi.single 0 X)
      map_add' := fun X Y => by rw [Pi.single_add, blockDiagonal_add]
      map_smul' := fun c X => by rw [Pi.single_smul, blockDiagonal_smul, RingHom.id_apply] }
  have hℓ : ∀ X, ℓ X = blockDiagonal (Pi.single 0 X) := fun _ => rfl
  have hmem0 : (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
    rw [lieAlgebra_specialUnitaryGroup_two]
    exact SU2Rep.su2.zero_mem
  have hsingle : ∀ (j : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℂ), X ∈ SU2Rep.su2 →
      blockDiagonal (Pi.single j X) ∈ lieAlgebra G' := by
    intro j X hX
    rw [hLie]
    refine ⟨Pi.single j X, fun k => ?_, rfl⟩
    by_cases hk : k = j
    · subst hk
      rw [Pi.single_eq_same, lieAlgebra_specialUnitaryGroup_two]
      exact hX
    · rw [Pi.single_eq_of_ne hk]
      exact hmem0
  have hne : SU2Rep.su2Mat 1 0 0 ≠ 0 := by
    intro h
    have := (SU2Rep.su2Mat_eq_zero_iff.mp h).1
    norm_num at this
  refine ⟨SU2Rep.su2.map ℓ, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact hsingle 0 X hX
  · rintro Z hZ _ ⟨X, hX, rfl⟩
    rw [hLie] at hZ
    obtain ⟨W, hW, rfl⟩ := hZ
    have hW0 : W 0 ∈ SU2Rep.su2 := by
      have := hW 0
      rwa [lieAlgebra_specialUnitaryGroup_two] at this
    refine ⟨W 0 * X - X * W 0, mul_sub_mul_mem_su2 hW0 hX, ?_⟩
    rw [hℓ, hℓ, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_sub]
    congr 1
    funext k
    fin_cases k
    · simp
    · simp
  · intro hbot
    have hmem : ℓ (SU2Rep.su2Mat 1 0 0) ∈ SU2Rep.su2.map ℓ :=
      ⟨_, SU2Rep.su2Mat_mem 1 0 0, rfl⟩
    rw [hbot, Submodule.mem_bot, hℓ] at hmem
    have h1 : Pi.single (0 : Fin 2) (SU2Rep.su2Mat 1 0 0) = 0 :=
      blockDiagonal_injective (by rw [hmem, blockDiagonal_zero])
    exact hne (by simpa using congrFun h1 0)
  · intro heq
    have hmem : blockDiagonal (Pi.single (1 : Fin 2) (SU2Rep.su2Mat 1 0 0)) ∈
        (SU2Rep.su2.map ℓ : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := by
      rw [heq]
      exact hsingle 1 _ (SU2Rep.su2Mat_mem 1 0 0)
    obtain ⟨X, -, hX⟩ := hmem
    rw [hℓ] at hX
    have h1 := congrFun (blockDiagonal_injective hX) 1
    simp at h1
    exact hne h1.symm

/-- The Lie algebra of the group of the block diagonal matrices with two blocks in `SU(2)` is
not abelian. -/
theorem exists_mul_ne_mul_lieAlgebra_blockDiagonal_specialUnitaryGroup_two
    (G' : Submonoid (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (hG' : ∀ Z, Z ∈ G' ↔ ∃ g : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ k, g k ∈ specialUnitaryGroup (Fin 2) ℂ) ∧ Z = blockDiagonal g) :
    ∃ X ∈ lieAlgebra G', ∃ Y ∈ lieAlgebra G', X * Y ≠ Y * X := by
  have hLie := lieAlgebra_blockDiagonal (fun _ : Fin 2 => specialUnitaryGroup (Fin 2) ℂ) G' hG'
  refine ⟨blockDiagonal fun _ => SU2Rep.su2Mat 1 0 0, ?_, blockDiagonal fun _ => SU2Rep.su2Mat 0 1 0,
    ?_, fun h => ?_⟩
  · rw [hLie]
    exact ⟨_, fun _ => su2Mat_mem_lieAlgebra 1 0 0, rfl⟩
  · rw [hLie]
    exact ⟨_, fun _ => su2Mat_mem_lieAlgebra 0 1 0, rfl⟩
  · rw [← blockDiagonal_mul, ← blockDiagonal_mul] at h
    exact su2Mat_mul_ne_mul (congrFun (blockDiagonal_injective h) 0)

end BlockDiagonal

/-! ### Multiples of `SU(2)` -/

/-- The cone over `SU(2)`: the matrices `s • U` with `0 ≤ s ≤ 1` and `U` in `SU(2)`.  It is
closed under products and contains the zero matrix. -/
def specialUnitaryCone : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {Z | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∃ U ∈ specialUnitaryGroup (Fin 2) ℂ, Z = s • U}
  one_mem' := ⟨1, zero_le_one, le_rfl, 1, one_mem _, (one_smul ℝ _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨s, hs0, hs1, U, hU, rfl⟩ ⟨t, ht0, ht1, V, hV, rfl⟩
    exact ⟨s * t, mul_nonneg hs0 ht0, mul_le_one₀ hs1 ht0 ht1, U * V, mul_mem hU hV,
      smul_mul_smul_comm s U t V⟩

/-- The matrices `s • U` with `1 ≤ s` and `U` in `SU(2)`: a closed set of invertible matrices,
closed under products, that is not bounded. -/
def specialUnitaryRay : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {Z | ∃ s : ℝ, 1 ≤ s ∧ ∃ U ∈ specialUnitaryGroup (Fin 2) ℂ, Z = s • U}
  one_mem' := ⟨1, le_rfl, 1, one_mem _, (one_smul ℝ _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨s, hs1, U, hU, rfl⟩ ⟨t, ht1, V, hV, rfl⟩
    exact ⟨s * t, one_le_mul_of_one_le_of_one_le hs1 ht1, U * V, mul_mem hU hV,
      smul_mul_smul_comm s U t V⟩

/-- The determinant of a real multiple of a matrix of `SU(2)`. -/
theorem det_smul_of_mem_specialUnitaryGroup_two (s : ℝ) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) : (s • U).det = ((s ^ 2 : ℝ) : ℂ) := by
  have h : s • U = (s : ℂ) • U := (Complex.coe_smul s U).symm
  rw [h, det_smul, (mem_specialUnitaryGroup_iff.mp hU).2]
  simp

/-- A group between `SU(2)` and its nonnegative multiples, whose scalars are all at most `1` or
all at least `1`, has the Lie algebra of `SU(2)`. -/
theorem lieAlgebra_eq_of_smul_specialUnitaryGroup_two (P : ℝ → Prop)
    (hP : (∀ s, P s → s ≤ 1) ∨ (∀ s, P s → 1 ≤ s)) (G' : Submonoid (Matrix (Fin 2) (Fin 2) ℂ))
    (hle : specialUnitaryGroup (Fin 2) ℂ ≤ G')
    (hG' : ∀ Z ∈ G', ∃ s : ℝ, 0 ≤ s ∧ P s ∧ ∃ U ∈ specialUnitaryGroup (Fin 2) ℂ, Z = s • U) :
    lieAlgebra G' = lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  ext X
  constructor
  · intro hX t
    obtain ⟨s, hs0, hPs, U, hU, hsU⟩ := hG' _ (hX t)
    obtain ⟨s', hs0', hPs', U', hU', hsU'⟩ := hG' _ (hX (-t))
    have hmul : NormedSpace.exp (t • X) * NormedSpace.exp (-t • X) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl X).smul_left t |>.smul_right (-t))]
      simp
    rw [hsU, hsU', smul_mul_smul_comm] at hmul
    have hdet := congrArg Matrix.det hmul
    rw [det_smul_of_mem_specialUnitaryGroup_two _ (mul_mem hU hU'), det_one] at hdet
    have hss : (s * s') ^ 2 = 1 := by exact_mod_cast hdet
    have hss1 : s * s' = 1 := by nlinarith [mul_nonneg hs0 hs0']
    have hs1 : s = 1 := by
      rcases hP with h | h
      · nlinarith [h s hPs, h s' hPs']
      · nlinarith [h s hPs, h s' hPs']
    rw [hsU, hs1, one_smul]
    exact hU
  · intro hX t
    exact hle (hX t)

/-- The cone over `SU(2)` has the Lie algebra of `SU(2)`. -/
theorem lieAlgebra_specialUnitaryCone :
    lieAlgebra specialUnitaryCone = lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  refine lieAlgebra_eq_of_smul_specialUnitaryGroup_two (fun s => s ≤ 1) (Or.inl fun s hs => hs) _
    ?_ ?_
  · intro U hU
    exact ⟨1, zero_le_one, le_rfl, U, hU, (one_smul ℝ U).symm⟩
  · rintro Z ⟨s, hs0, hs1, U, hU, rfl⟩
    exact ⟨s, hs0, hs1, U, hU, rfl⟩

/-- The multiples of `SU(2)` by the numbers `s ≥ 1` have the Lie algebra of `SU(2)`. -/
theorem lieAlgebra_specialUnitaryRay :
    lieAlgebra specialUnitaryRay = lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  refine lieAlgebra_eq_of_smul_specialUnitaryGroup_two (fun s => 1 ≤ s) (Or.inr fun s hs => hs) _
    ?_ ?_
  · intro U hU
    exact ⟨1, le_rfl, U, hU, (one_smul ℝ U).symm⟩
  · rintro Z ⟨s, hs1, U, hU, rfl⟩
    exact ⟨s, zero_le_one.trans hs1, hs1, U, hU, rfl⟩

/-- The cone over `SU(2)` is compact. -/
theorem isCompact_specialUnitaryCone :
    IsCompact (specialUnitaryCone : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have h : (specialUnitaryCone : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      (fun p : ℝ × Matrix (Fin 2) (Fin 2) ℂ => p.1 • p.2) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ))) := by
    ext Z
    constructor
    · rintro ⟨s, hs0, hs1, U, hU, rfl⟩
      exact ⟨(s, U), ⟨⟨hs0, hs1⟩, hU⟩, rfl⟩
    · rintro ⟨⟨s, U⟩, ⟨⟨hs0, hs1⟩, hU⟩, rfl⟩
      exact ⟨s, hs0, hs1, U, hU, rfl⟩
  rw [h]
  exact (isCompact_Icc.prod isCompact_specialUnitaryGroup).image (continuous_fst.smul continuous_snd)

/-- The cone over `SU(2)` is contractible, hence simply connected. -/
theorem simplyConnectedSpace_specialUnitaryCone : SimplyConnectedSpace specialUnitaryCone := by
  have hstar : StarConvex ℝ (0 : Matrix (Fin 2) (Fin 2) ℂ)
      (specialUnitaryCone : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    rintro Z ⟨s, hs0, hs1, U, hU, rfl⟩ a b ha hb hab
    refine ⟨b * s, mul_nonneg hb hs0, ?_, U, hU, ?_⟩
    · nlinarith
    · rw [smul_zero, zero_add, smul_smul]
  have : ContractibleSpace (specialUnitaryCone : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
    hstar.contractibleSpace ⟨1, one_mem _⟩
  exact SimplyConnectedSpace.ofContractible (specialUnitaryCone : Set (Matrix (Fin 2) (Fin 2) ℂ))

/-- The zero matrix belongs to the cone over `SU(2)`. -/
theorem zero_mem_specialUnitaryCone : (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryCone :=
  ⟨0, le_rfl, zero_le_one, 1, one_mem _, (zero_smul ℝ _).symm⟩

/-- The multiples of `SU(2)` by the numbers `s ≥ 1` are invertible matrices. -/
theorem isUnit_of_mem_specialUnitaryRay {Z : Matrix (Fin 2) (Fin 2) ℂ}
    (hZ : Z ∈ specialUnitaryRay) : IsUnit Z := by
  obtain ⟨s, hs1, U, hU, rfl⟩ := hZ
  rw [Matrix.isUnit_iff_isUnit_det, det_smul_of_mem_specialUnitaryGroup_two s hU, isUnit_iff_ne_zero]
  have : (0 : ℝ) < s ^ 2 := by positivity
  exact_mod_cast this.ne'

/-- The multiples of `SU(2)` by the numbers `s ≥ 1` are not a compact set. -/
theorem not_isCompact_specialUnitaryRay :
    ¬ IsCompact (specialUnitaryRay : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro h
  have hdet : IsCompact ((fun Z : Matrix (Fin 2) (Fin 2) ℂ => Z.det) ''
      (specialUnitaryRay : Set (Matrix (Fin 2) (Fin 2) ℂ))) :=
    h.image (continuous_id.matrix_det)
  obtain ⟨C, hC⟩ := hdet.isBounded.exists_norm_le
  have hmem : ((fun Z : Matrix (Fin 2) (Fin 2) ℂ => Z.det) ((|C| + 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∈
      (fun Z : Matrix (Fin 2) (Fin 2) ℂ => Z.det) ''
        (specialUnitaryRay : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
    ⟨_, ⟨|C| + 2, by linarith [abs_nonneg C], 1, one_mem _, rfl⟩, rfl⟩
  have hle := hC _ hmem
  simp only [det_smul_of_mem_specialUnitaryGroup_two _ (one_mem (specialUnitaryGroup (Fin 2) ℂ))]
    at hle
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
  nlinarith [abs_nonneg C, le_abs_self C]

/-- The multiples of `SU(2)` by the numbers `s ≥ 1` form a simply connected space, homeomorphic
to the product of a half-line and `SU(2)`. -/
theorem simplyConnectedSpace_specialUnitaryRay
    [SimplyConnectedSpace (specialUnitaryGroup (Fin 2) ℂ)] :
    SimplyConnectedSpace specialUnitaryRay := by
  have : ContractibleSpace (Set.Ici (1 : ℝ)) :=
    (convex_Ici 1).contractibleSpace ⟨1, Set.mem_Ici.mpr le_rfl⟩
  have : SimplyConnectedSpace (Set.Ici (1 : ℝ)) := SimplyConnectedSpace.ofContractible _
  have : SimplyConnectedSpace (Set.Ici (1 : ℝ) × specialUnitaryGroup (Fin 2) ℂ) :=
    SimplyConnectedSpace.prod
  let f : Set.Ici (1 : ℝ) × specialUnitaryGroup (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun p => (p.1 : ℝ) • (p.2 : Matrix (Fin 2) (Fin 2) ℂ)
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)
  -- a continuous left inverse: the scalar is the square root of the determinant
  let m : Matrix (Fin 2) (Fin 2) ℂ → ℝ := fun Z => max 1 (Real.sqrt ‖Z.det‖)
  let h : Matrix (Fin 2) (Fin 2) ℂ → ℝ × Matrix (Fin 2) (Fin 2) ℂ := fun Z => (m Z, (m Z)⁻¹ • Z)
  have hm : Continuous m :=
    continuous_const.max (Real.continuous_sqrt.comp (continuous_norm.comp continuous_id.matrix_det))
  have hh : Continuous h :=
    hm.prodMk ((hm.inv₀ fun Z => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').smul
      continuous_id)
  have hcomp : ∀ p, h (f p) = ((p.1 : ℝ), (p.2 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rintro ⟨⟨s, hs⟩, ⟨U, hU⟩⟩
    have hs' : (1 : ℝ) ≤ s := hs
    have hm' : m (s • U) = s := by
      show max 1 (Real.sqrt ‖(s • U).det‖) = s
      rw [det_smul_of_mem_specialUnitaryGroup_two s hU, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), Real.sqrt_sq (by linarith), max_eq_right hs']
    show (m (s • U), (m (s • U))⁻¹ • (s • U)) = (s, U)
    rw [hm', smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  have hind : Topology.IsInducing f := by
    refine Topology.IsInducing.of_comp hf hh ?_
    have : h ∘ f = Prod.map Subtype.val Subtype.val := funext hcomp
    rw [this]
    exact Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.subtypeVal
  have hinj : Function.Injective f := by
    intro p q hpq
    have h1 := congrArg h hpq
    rw [hcomp p, hcomp q] at h1
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1))
  have hemb : Topology.IsEmbedding f := ⟨hind, hinj⟩
  have huniv : IsSimplyConnected
      (Set.univ : Set (Set.Ici (1 : ℝ) × specialUnitaryGroup (Fin 2) ℂ)) :=
    (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
  have himg : IsSimplyConnected (f '' Set.univ) := hemb.isSimplyConnected_image.mpr huniv
  have hset : (specialUnitaryRay : Set (Matrix (Fin 2) (Fin 2) ℂ)) = f '' Set.univ := by
    ext Z
    constructor
    · rintro ⟨s, hs1, U, hU, rfl⟩
      exact ⟨(⟨s, hs1⟩, ⟨U, hU⟩), Set.mem_univ _, rfl⟩
    · rintro ⟨⟨⟨s, hs⟩, ⟨U, hU⟩⟩, -, rfl⟩
      exact ⟨s, hs, U, hU, rfl⟩
  rw [← hset] at himg
  exact himg.simplyConnectedSpace

end Gauge
