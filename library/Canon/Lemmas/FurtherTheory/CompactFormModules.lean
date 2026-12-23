/-
Highest weight modules as representations of a simply connected compact group.
-/
import Canon.Lie.CompactForm
import Canon.Lemmas.Lie.HighestWeightMatrix
import Canon.Lemmas.Lie.HighestWeightCharacter.DimensionBound
import Canon.Lemmas.Lie.HighestWeightCharacter.Simple
import Canon.Lemmas.Lie.MatrixGroup.CompactForm

/-!
# Modules of `g` and representations of the group on `ℂ ^ k`

A representation of a simply connected compact form with highest weight `μ`, which is given on
`ℂ ^ k`, is the same as a highest weight module of `g` with highest weight `μ` on an arbitrary
vector space that is finite dimensional or, what is the same, irreducible with dominant `μ`.

* `FurtherTheory.irreducible_dominant_iff_finiteDimensional`: the two conditions on the module.
* `FurtherTheory.finiteDimensional_iff_exists_representation`: such a module is isomorphic to the
  differential of a highest weight representation of the group, and conversely.
* `FurtherTheory.irreducible_dominant_iff_exists_representation`: the same for irreducible
  modules of dominant highest weight, with no hypothesis on the dimension.
* `FurtherTheory.exists_equiv_of_highestWeight`: two representations with one highest weight are
  equivalent as representations of the group.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra.IsKilling UniversalEnvelopingAlgebra
open scoped Matrix.Norms.L2Operator

namespace FurtherTheory

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {μ : Dual ℂ H}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {N : Type*} [AddCommGroup N] [Module ℂ N]
  {ρ : L →ₗ[ℂ] Module.End ℂ M} {σ : L →ₗ[ℂ] Module.End ℂ N}

omit [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- A representation of `g` is a module over the enveloping algebra. -/
theorem exists_envelopingModule (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) :
    ∃ (_ : Module (UniversalEnvelopingAlgebra ℂ L) M)
      (_ : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ L) M),
      ∀ (x : L) (w : M), ι ℂ x • w = ρ x w := by
  have hlie : ∀ {x y : L}, ρ ⁅x, y⁆ = ⁅ρ x, ρ y⁆ := fun {x y} => by
    rw [hρ, LieRing.of_associative_ring_bracket]
  let φ : L →ₗ⁅ℂ⁆ Module.End ℂ M := { ρ with map_lie' := hlie }
  let i : Module (UniversalEnvelopingAlgebra ℂ L) M :=
    Module.compHom _ (UniversalEnvelopingAlgebra.lift ℂ φ).toRingHom
  have h : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ L) M :=
    ⟨fun c u w => LinearMap.congr_fun (map_smul (UniversalEnvelopingAlgebra.lift ℂ φ) c u) w⟩
  exact ⟨i, h, fun x w => LinearMap.congr_fun (lift_ι_apply ℂ φ x) w⟩

/-- A highest weight module without invariant subspaces whose highest weight is dominant is
finite dimensional. -/
theorem finiteDimensional_of_irreducible (h : IsHighestWeightModule H b ρ μ)
    (hirr : ∀ W : Submodule ℂ M, (∀ x, ∀ w ∈ W, ρ x w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hμ : IsDominantWeight H b μ) : FiniteDimensional ℂ M := by
  obtain ⟨hρ, v, hv, hpos, hwt, -⟩ := h
  obtain ⟨_, _, hact⟩ := exists_envelopingModule hρ
  have : Nontrivial M := ⟨⟨v, 0, hv⟩⟩
  have : IsSimpleModule (UniversalEnvelopingAlgebra ℂ L) M := by
    rw [isSimpleModule_iff]
    refine ⟨fun S => (hirr (S.restrictScalars ℂ) fun x w hw => hact x w ▸ S.smul_mem _ hw).imp
      (fun hW => ?_) fun hW => ?_⟩ <;>
    exact SetLike.ext fun w => SetLike.ext_iff.1 hW w
  exact finiteDimensional_of_isSimpleModule hv
    (fun α hα x hx => (hact x v).trans (hpos α hα x hx))
    (fun h => (hact _ v).trans (hwt h)) hμ

/-- The highest weight of a finite-dimensional highest weight module is dominant and integral. -/
theorem isDominantWeight_of_finiteDimensional [FiniteDimensional ℂ M]
    (h : IsHighestWeightModule H b ρ μ) : IsDominantWeight H b μ := by
  obtain ⟨hρ, v, hv, hpos, hwt, -⟩ := h
  obtain ⟨_, _, hact⟩ := exists_envelopingModule hρ
  exact fun α hα => exists_nat_apply_coroot hv
    (fun α hα x hx => (hact x v).trans (hpos α hα x hx))
    (fun h => (hact _ v).trans (hwt h)) hα

/-- **The modules**: of a highest weight module it is the same to be irreducible with dominant
highest weight and to be finite dimensional. -/
theorem irreducible_dominant_iff_finiteDimensional (h : IsHighestWeightModule H b ρ μ) :
    ((∀ W : Submodule ℂ M, (∀ x, ∀ w ∈ W, ρ x w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      IsDominantWeight H b μ) ↔ FiniteDimensional ℂ M :=
  ⟨fun hM => finiteDimensional_of_irreducible h hM.1 hM.2,
    fun _ => ⟨fun _ hW => h.eq_bot_or_eq_top hW, isDominantWeight_of_finiteDimensional h⟩⟩

/-- A highest weight module stays one under an isomorphism of vector spaces. -/
theorem isHighestWeightModule_conj (e : M ≃ₗ[ℂ] N) (h : IsHighestWeightModule H b ρ μ)
    (he : ∀ x w, e (ρ x w) = σ x (e w)) : IsHighestWeightModule H b σ μ := by
  obtain ⟨hρ, v, hv, hpos, hwt, hgen⟩ := h
  refine ⟨fun x y => LinearMap.ext fun w => ?_, e v, fun h0 => hv (e.map_eq_zero_iff.1 h0),
    fun α hα x hx => ?_, fun h => ?_, fun W hW hvW => ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective w
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    rw [← he, ← he, ← he, ← he, ← he, hρ, ← map_sub]
    rfl
  · rw [← he, hpos α hα x hx, map_zero]
  · rw [← he, hwt, map_smul]
  · have htop : W.comap e.toLinearMap = ⊤ :=
      hgen _ (fun x w hw => by
        simp only [Submodule.mem_comap, LinearEquiv.coe_coe] at hw ⊢
        exact he x w ▸ hW x _ hw) hvW
    refine Submodule.eq_top_iff'.2 fun w => ?_
    obtain ⟨w, rfl⟩ := e.surjective w
    exact (htop.ge Submodule.mem_top : w ∈ W.comap e.toLinearMap)

/-- Two finite-dimensional highest weight modules with the same highest weight are isomorphic. -/
theorem exists_equiv_of_finiteDimensional [FiniteDimensional ℂ M] [FiniteDimensional ℂ N]
    (hM : IsHighestWeightModule H b ρ μ) (hN : IsHighestWeightModule H b σ μ) :
    ∃ e : M ≃ₗ[ℂ] N, ∀ x w, e (ρ x w) = σ x (e w) := by
  have hMirr := fun (W : Submodule ℂ M) hW => hM.eq_bot_or_eq_top (W := W) hW
  have hNirr := fun (W : Submodule ℂ N) hW => hN.eq_bot_or_eq_top (W := W) hW
  obtain ⟨hρ, v, hv, hpos, hwt, -⟩ := hM
  obtain ⟨hσ, v', hv', hpos', hwt', -⟩ := hN
  obtain ⟨_, _, hact⟩ := exists_envelopingModule hρ
  obtain ⟨_, _, hact'⟩ := exists_envelopingModule hσ
  have : Nontrivial M := ⟨⟨v, 0, hv⟩⟩
  have : Nontrivial N := ⟨⟨v', 0, hv'⟩⟩
  have : IsSimpleModule (UniversalEnvelopingAlgebra ℂ L) M := by
    rw [isSimpleModule_iff]
    refine ⟨fun S => (hMirr (S.restrictScalars ℂ) fun x w hw => hact x w ▸ S.smul_mem _ hw).imp
      (fun hW => ?_) fun hW => ?_⟩ <;>
    exact SetLike.ext fun w => SetLike.ext_iff.1 hW w
  have : IsSimpleModule (UniversalEnvelopingAlgebra ℂ L) N := by
    rw [isSimpleModule_iff]
    refine ⟨fun S => (hNirr (S.restrictScalars ℂ) fun x w hw => hact' x w ▸ S.smul_mem _ hw).imp
      (fun hW => ?_) fun hW => ?_⟩ <;>
    exact SetLike.ext fun w => SetLike.ext_iff.1 hW w
  obtain ⟨i⟩ := nonempty_linearEquiv_of_highest H b hv
    (fun α hα x hx => (hact x v).trans (hpos α hα x hx)) fun h => (hact _ v).trans (hwt h)
  obtain ⟨j⟩ := nonempty_linearEquiv_of_highest H b hv'
    (fun α hα x hx => (hact' x v').trans (hpos' α hα x hx)) fun h => (hact' _ v').trans (hwt' h)
  refine ⟨(i.symm.trans j).restrictScalars ℂ, fun x w => ?_⟩
  rw [← hact, ← hact']
  exact map_smul (i.symm.trans j) _ _

section Group

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {k k' : ℕ}

omit [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- Two complex linear differentials of one homomorphism are equal. -/
theorem differential_ext (hinj : Function.Injective φ)
    (hrange : LinearMap.range φ = Submodule.span ℂ (Gauge.lieAlgebra G))
    {π : G →* Matrix (Fin k) (Fin k) ℂ} {ρ ρ' : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ}
    (hρ : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
      π ⟨NormedSpace.exp (t • φ x), hx t⟩ = NormedSpace.exp (t • ρ x))
    (hρ' : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
      π ⟨NormedSpace.exp (t • φ x), hx t⟩ = NormedSpace.exp (t • ρ' x)) : ρ = ρ' := by
  refine LinearMap.ext fun x => ?_
  have hle : Submodule.span ℂ (Gauge.lieAlgebra G) ≤ (LinearMap.eqLocus ρ ρ').map φ := by
    refine Submodule.span_le.2 fun X hX => ?_
    obtain ⟨y, rfl⟩ := (hrange ▸ Submodule.subset_span hX : X ∈ LinearMap.range φ)
    refine ⟨y, ?_, rfl⟩
    have hA := hasDerivAt_exp_smul_const (ρ y) (0 : ℝ)
    have hB := hasDerivAt_exp_smul_const (ρ' y) (0 : ℝ)
    rw [funext fun t => (hρ y hX t).symm.trans (hρ' y hX t)] at hA
    simpa using hA.unique hB
  obtain ⟨y, hy, hyx⟩ := hle (by rw [← hrange]; exact ⟨x, rfl⟩)
  exact hinj hyx ▸ hy

/-- A linear map that intertwines two matrices intertwines their exponentials. -/
theorem map_exp_mulVec (e : (Fin k → ℂ) →ₗ[ℂ] (Fin k' → ℂ)) {A : Matrix (Fin k) (Fin k) ℂ}
    {B : Matrix (Fin k') (Fin k') ℂ} (h : ∀ w, e (A.mulVec w) = B.mulVec (e w))
    (w : Fin k → ℂ) :
    e ((NormedSpace.exp A).mulVec w) = (NormedSpace.exp B).mulVec (e w) := by
  let S : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (Fin k' → ℂ) :=
    e ∘ₗ (Matrix.mulVecBilin ℂ ℂ).flip w
  let T : Matrix (Fin k') (Fin k') ℂ →ₗ[ℂ] (Fin k' → ℂ) :=
    (Matrix.mulVecBilin ℂ ℂ).flip (e w)
  have hpow : ∀ i : ℕ, e ((A ^ i).mulVec w) = (B ^ i).mulVec (e w) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, ih]
  have hA := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map S
    S.continuous_of_finiteDimensional
  have hB := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).map T
    T.continuous_of_finiteDimensional
  refine hA.unique (hB.congr_fun fun i => ?_)
  simp [S, T, Function.comp_apply, hpow]

/-- **From the module to the group and back.** A representation of `g` on a space of any
dimension is a finite-dimensional highest weight module with highest weight `μ` exactly when it
is isomorphic to the differential of a representation of the group with highest weight `μ`. -/
theorem finiteDimensional_iff_exists_representation (hG : IsSimplyConnectedCompactForm G φ) :
    (IsHighestWeightModule H b ρ μ ∧ FiniteDimensional ℂ M) ↔
      ∃ (k : ℕ) (π : G →* Matrix (Fin k) (Fin k) ℂ) (ρ' : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
        (e : M ≃ₗ[ℂ] (Fin k → ℂ)), IsHighestWeightRepresentation H b φ π μ ∧
        (∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
          π ⟨NormedSpace.exp (t • φ x), hx t⟩ = NormedSpace.exp (t • ρ' x)) ∧
        ∀ x w, e (ρ x w) = (ρ' x).mulVec (e w) := by
  constructor
  · rintro ⟨h, hfd⟩
    let e := (Module.finBasis ℂ M).equivFun
    let ρ' : L →ₗ[ℂ] Matrix (Fin (finrank ℂ M)) (Fin (finrank ℂ M)) ℂ :=
      LinearMap.toMatrix'.toLinearMap ∘ₗ e.conj.toLinearMap ∘ₗ ρ
    have he : ∀ x w, e (ρ x w) = (ρ' x).mulVec (e w) := fun x w => by
      simp [ρ', ← Matrix.toLin'_apply, LinearEquiv.conj_apply]
    have hm : IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ') μ :=
      isHighestWeightModule_conj e h fun x w => by simpa using he x w
    obtain ⟨hρ, v, hv, -⟩ := hm.exists_matrix
    have hk : 0 < finrank ℂ M := Nat.pos_of_ne_zero fun h0 => hv <| funext fun i => by
      rw [h0] at i
      exact i.elim0
    have := hG.simplyConnectedSpace
    obtain ⟨ψ, hψ⟩ := hG.exists_clm ρ'
    obtain ⟨π, hπ, hexp⟩ := Gauge.exists_monoidHom_forall_exp hG.isCompact.isClosed hG.exists_inv ψ
      fun X hX Y hY => by
        obtain ⟨x, rfl⟩ : X ∈ LinearMap.range φ := hG.range_eq ▸ Submodule.subset_span hX
        obtain ⟨y, rfl⟩ : Y ∈ LinearMap.range φ := hG.range_eq ▸ Submodule.subset_span hY
        rw [← hG.map_lie, hψ, hψ, hψ, hρ]
    have hd : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
        π ⟨NormedSpace.exp (t • φ x), hx t⟩ = NormedSpace.exp (t • ρ' x) := fun x hx t => by
      rw [hexp _ hx t, hψ]
    exact ⟨_, π, ρ', e, ⟨hG.map_lie, hG.injective, hG.range_eq,
      Gauge.closure_exp_lieAlgebra_eq hG.isCompact.isClosed hG.exists_inv, hπ, hk,
      eq_bot_or_eq_top_of_differential hG.injective hG.range_eq hd
        (fun _ hW => hm.eq_bot_or_eq_top hW), ρ', hd, hm⟩, hd, he⟩
  · rintro ⟨k, π, ρ', e, hπ, hd, he⟩
    obtain ⟨ρ'', hd'', hm⟩ := hπ.exists_highest
    rw [differential_ext hπ.injective hπ.range_eq hd'' hd] at hm
    refine ⟨isHighestWeightModule_conj e.symm hm fun x w => ?_, e.symm.finiteDimensional⟩
    obtain ⟨w, rfl⟩ := e.surjective w
    simp [← he]

/-- **The highest weight representations of the group are the irreducible modules of dominant
highest weight**, on a space of any dimension. -/
theorem irreducible_dominant_iff_exists_representation (hG : IsSimplyConnectedCompactForm G φ) :
    (IsHighestWeightModule H b ρ μ ∧
      (∀ W : Submodule ℂ M, (∀ x, ∀ w ∈ W, ρ x w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      IsDominantWeight H b μ) ↔
      ∃ (k : ℕ) (π : G →* Matrix (Fin k) (Fin k) ℂ) (ρ' : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
        (e : M ≃ₗ[ℂ] (Fin k → ℂ)), IsHighestWeightRepresentation H b φ π μ ∧
        (∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
          π ⟨NormedSpace.exp (t • φ x), hx t⟩ = NormedSpace.exp (t • ρ' x)) ∧
        ∀ x w, e (ρ x w) = (ρ' x).mulVec (e w) := by
  rw [← finiteDimensional_iff_exists_representation hG]
  exact ⟨fun h => ⟨h.1, finiteDimensional_of_irreducible h.1 h.2.1 h.2.2⟩,
    fun h => ⟨h.1, (irreducible_dominant_iff_finiteDimensional h.1).2 h.2⟩⟩

/-- The highest weight of a representation of the group is dominant and integral. -/
theorem isDominantWeight_of_highestWeight {π : G →* Matrix (Fin k) (Fin k) ℂ}
    (hπ : IsHighestWeightRepresentation H b φ π μ) : IsDominantWeight H b μ := by
  obtain ⟨ρ, -, hm⟩ := hπ.exists_highest
  exact isDominantWeight_of_finiteDimensional hm

/-- **The highest weight determines the representation** of the group up to equivalence. -/
theorem exists_equiv_of_highestWeight {π : G →* Matrix (Fin k) (Fin k) ℂ}
    {π' : G →* Matrix (Fin k') (Fin k') ℂ} (hπ : IsHighestWeightRepresentation H b φ π μ)
    (hπ' : IsHighestWeightRepresentation H b φ π' μ) :
    ∃ e : (Fin k → ℂ) ≃ₗ[ℂ] (Fin k' → ℂ), ∀ g w, e ((π g).mulVec w) = (π' g).mulVec (e w) := by
  obtain ⟨ρ, hd, hm⟩ := hπ.exists_highest
  obtain ⟨ρ', hd', hm'⟩ := hπ'.exists_highest
  obtain ⟨e, he⟩ := exists_equiv_of_finiteDimensional hm hm'
  refine ⟨e, ?_⟩
  rintro ⟨g, hg⟩
  have hgen : g ∈ Submonoid.closure (NormedSpace.exp '' Gauge.lieAlgebra G) := by
    rw [hπ.generated]; exact hg
  suffices ∀ g ∈ Submonoid.closure (NormedSpace.exp '' Gauge.lieAlgebra G),
      ∃ hg : g ∈ G, ∀ w, e ((π ⟨g, hg⟩).mulVec w) = (π' ⟨g, hg⟩).mulVec (e w) by
    obtain ⟨_, h⟩ := this g hgen
    exact h
  intro g hg
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨X, hX, rfl⟩ := hg
    obtain ⟨x, rfl⟩ : X ∈ LinearMap.range φ := hπ.range_eq ▸ Submodule.subset_span hX
    have h1 : NormedSpace.exp (φ x) ∈ G := by simpa using hX 1
    refine ⟨h1, fun w => ?_⟩
    have e1 : (⟨NormedSpace.exp (φ x), h1⟩ : G) = ⟨NormedSpace.exp ((1 : ℝ) • φ x), hX 1⟩ :=
      Subtype.ext (by simp)
    rw [e1, hd x hX 1, hd' x hX 1, one_smul, one_smul]
    exact map_exp_mulVec e.toLinearMap (fun w => by simpa using he x w) w
  | one => exact ⟨one_mem G, fun w => by simp [show (⟨1, one_mem G⟩ : G) = 1 from rfl]⟩
  | mul g g' _ _ hg hg' =>
    obtain ⟨hg, h⟩ := hg
    obtain ⟨hg', h'⟩ := hg'
    refine ⟨mul_mem hg hg', fun w => ?_⟩
    rw [show (⟨g * g', mul_mem hg hg'⟩ : G) = ⟨g, hg⟩ * ⟨g', hg'⟩ from rfl, map_mul, map_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, h']

end Group

end FurtherTheory

end
