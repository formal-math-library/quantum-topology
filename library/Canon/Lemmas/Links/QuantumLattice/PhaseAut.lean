/-
Automorphisms of qubit systems by infinite products of diagonal signs.
-/
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Lemmas.Quantum.Lattice.TwoDim.Blocks
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Function.DependsOn

/-!
# Products of infinitely many diagonal signs

For qubits on a lattice `V`, a function of the configurations `V → ZMod 2` that depends on finitely
many sites, with values in `ZMod 2`, gives a diagonal unitary with entries `±1`. A sum of infinitely
many such functions has no value, but if every site matters for finitely many of them only, then the
conjugation with the formal product of the unitaries is an automorphism of the quasi-local algebra.

## Main definitions

* `Published.QuantumLattice.LocalFun V`: the functions of finitely many sites.
* `Published.QuantumLattice.phase`: the diagonal unitary of a function.
* `Published.QuantumLattice.IsPhaseAut`: the automorphism of a formal sum of functions.
-/

noncomputable section

namespace Published.QuantumLattice

open Quantum.Lattice Filter Topology

variable {V : Type*} [DecidableEq V]

variable (V) in
/-- The functions of the configurations of qubits that depend on finitely many sites. -/
def LocalFun : Subring ((V → ZMod 2) → ZMod 2) where
  carrier := {φ | ∃ X : Finset V, DependsOn φ X}
  zero_mem' := ⟨∅, fun _ _ _ => rfl⟩
  one_mem' := ⟨∅, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro φ ψ ⟨X, hX⟩ ⟨Y, hY⟩
    refine ⟨X ∪ Y, fun s t h => ?_⟩
    simp only [Finset.coe_union, Set.mem_union] at h
    exact congrArg₂ (· + ·) (hX fun i hi => h i (.inl hi)) (hY fun i hi => h i (.inr hi))
  mul_mem' := by
    rintro φ ψ ⟨X, hX⟩ ⟨Y, hY⟩
    refine ⟨X ∪ Y, fun s t h => ?_⟩
    simp only [Finset.coe_union, Set.mem_union] at h
    exact congrArg₂ (· * ·) (hX fun i hi => h i (.inl hi)) (hY fun i hi => h i (.inr hi))
  neg_mem' := by
    rintro φ ⟨X, hX⟩
    exact ⟨X, fun s t h => congrArg Neg.neg (hX h)⟩

/-- The sign `(-1) ^ a` of a residue modulo two. -/
def sign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

theorem sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  have h : ∀ a b : ZMod 2, a + b = 0 ↔ (a = 0 ↔ b = 0) := by decide
  unfold sign
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [h, ha, hb]

theorem star_sign (a : ZMod 2) : star (sign a) = sign a := by
  unfold sign
  split_ifs <;> simp

/-- The levels of a qubit as residues modulo two. -/
def bit (a : Fin 2) : ZMod 2 := (a : ℕ)

/-- The configuration that extends one of a finite volume by zero. -/
def extendZero (X : Finset V) (u : X → Fin 2) (v : V) : ZMod 2 :=
  if h : v ∈ X then bit (u ⟨v, h⟩) else 0

/-- The diagonal operator of a volume with the signs of a function. -/
def volumeSign (X : Finset V) (φ : (V → ZMod 2) → ZMod 2) : VolumeOp (fun _ => 2) X :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun u => sign (φ (extendZero X u)))

theorem opMatrix_volumeSign (X : Finset V) (φ : (V → ZMod 2) → ZMod 2) :
    opMatrix (volumeSign X φ) = Matrix.diagonal fun u => sign (φ (extendZero X u)) :=
  StarAlgEquiv.symm_apply_apply _ _

theorem volumeSign_add (X : Finset V) (φ ψ : (V → ZMod 2) → ZMod 2) :
    volumeSign X (φ + ψ) = volumeSign X φ * volumeSign X ψ := by
  rw [volumeSign, volumeSign, volumeSign, ← map_mul, Matrix.diagonal_mul_diagonal]
  simp only [Pi.add_apply, sign_add]

theorem volumeSign_zero (X : Finset V) : volumeSign X (0 : (V → ZMod 2) → ZMod 2) = 1 := by
  rw [volumeSign, ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ)), ← Matrix.diagonal_one]
  simp [sign]

theorem star_volumeSign (X : Finset V) (φ : (V → ZMod 2) → ZMod 2) :
    star (volumeSign X φ) = volumeSign X φ := by
  rw [volumeSign, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  exact congrArg _ (congrArg _ (funext fun u => star_sign _))

/-- The diagonal operators of two volumes agree if the function depends on the smaller one. -/
theorem includeOp_volumeSign {X Y : Finset V} (h : X ⊆ Y) {φ : (V → ZMod 2) → ZMod 2}
    (hφ : DependsOn φ X) : includeOp h (volumeSign X φ) = volumeSign Y φ := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [opMatrix_includeOp, opMatrix_volumeSign, opMatrix_volumeSign]
  have e : ∀ w : Y → Fin 2, φ (extendZero X fun i : X => w ⟨i, h i.2⟩) = φ (extendZero Y w) :=
    fun w => hφ fun i hi => by
      rw [extendZero, extendZero, dif_pos (Finset.mem_coe.1 hi), dif_pos (h (Finset.mem_coe.1 hi))]
  by_cases huv : u = v
  · subst huv
    rw [if_pos fun _ _ => rfl, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, e]
  · rw [Matrix.diagonal_apply_ne _ huv]
    split_ifs with h1
    · refine Matrix.diagonal_apply_ne _ fun h2 => huv (funext fun i => ?_)
      by_cases hi : (i : V) ∈ X
      · exact congrFun h2 ⟨i, hi⟩
      · exact h1 i hi
    · rfl

/-- The diagonal operator of a function that does not depend on a volume commutes with the operators
of the volume. -/
theorem commute_volumeSign {X Y : Finset V} (h : X ⊆ Y) {φ : (V → ZMod 2) → ZMod 2}
    (hφ : DependsOn φ (X : Set V)ᶜ) (a : VolumeOp (fun _ => 2) X) :
    Commute (volumeSign Y φ) (includeOp h a) := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [show opMatrix (volumeSign Y φ * includeOp h a) = opMatrix (volumeSign Y φ) *
    opMatrix (includeOp h a) from map_mul _ _ _, show opMatrix (includeOp h a * volumeSign Y φ) =
    opMatrix (includeOp h a) * opMatrix (volumeSign Y φ) from map_mul _ _ _, opMatrix_volumeSign,
    Matrix.diagonal_mul, Matrix.mul_diagonal, opMatrix_includeOp]
  split_ifs with h1
  · rw [mul_comm, hφ (y := extendZero Y v) fun i hi => ?_]
    by_cases hY : i ∈ Y
    · rw [extendZero, extendZero, dif_pos hY, dif_pos hY]
      exact congrArg bit (h1 ⟨i, hY⟩ hi)
    · rw [extendZero, extendZero, dif_neg hY, dif_neg hY]
  · simp

variable {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

variable (ι) in
/-- The diagonal unitary of a function of finitely many sites. -/
def phase (φ : LocalFun V) : A := ι φ.2.choose (volumeSign φ.2.choose φ)

section Phase

variable (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
include hι

/-- The diagonal unitary can be computed in every volume on which the function depends. -/
theorem phase_eq (φ : LocalFun V) {X : Finset V} (h : DependsOn (φ : (V → ZMod 2) → ZMod 2) X) :
    phase ι φ = ι X (volumeSign X φ) := by
  rw [phase, ← hι.apply_includeOp (Finset.subset_union_left (s₂ := X)),
    includeOp_volumeSign _ φ.2.choose_spec,
    ← hι.apply_includeOp (Finset.subset_union_right (s₁ := φ.2.choose)) (volumeSign X φ),
    includeOp_volumeSign _ h]

theorem phase_add (φ ψ : LocalFun V) : phase ι (φ + ψ) = phase ι φ * phase ι ψ := by
  obtain ⟨X, hX⟩ := φ.2
  obtain ⟨Y, hY⟩ := ψ.2
  have h1 : DependsOn (φ : (V → ZMod 2) → ZMod 2) (X ∪ Y : Finset V) := hX.mono (by simp)
  have h2 : DependsOn (ψ : (V → ZMod 2) → ZMod 2) (X ∪ Y : Finset V) := hY.mono (by simp)
  rw [phase_eq hι φ h1, phase_eq hι ψ h2, phase_eq hι (φ + ψ) (X := X ∪ Y)
    fun s t h => congrArg₂ (· + ·) (h1 h) (h2 h), ← map_mul, ← volumeSign_add]
  rfl

theorem phase_zero : phase ι (0 : LocalFun V) = 1 := by
  rw [phase_eq hι 0 (X := ∅) fun _ _ _ => rfl]
  exact (congrArg (ι ∅) (volumeSign_zero ∅)).trans (map_one _)

omit hι in
theorem star_phase (φ : LocalFun V) : star (phase ι φ) = phase ι φ := by
  rw [phase, ← map_star, star_volumeSign]

/-- The diagonal unitaries square to one. -/
theorem phase_mul_self (φ : LocalFun V) : phase ι φ * phase ι φ = 1 := by
  rw [← phase_add hι, ← phase_zero hι]
  exact congrArg (phase ι) (Subtype.ext (funext fun s => CharTwo.add_self_eq_zero _))

theorem phase_mem_unitary (φ : LocalFun V) : phase ι φ ∈ unitary A :=
  ⟨by rw [star_phase, phase_mul_self hι], by rw [star_phase, phase_mul_self hι]⟩

/-- The diagonal unitary of a function that does not depend on a volume commutes with its
operators. -/
theorem commute_phase (φ : LocalFun V) {X : Finset V}
    (h : DependsOn (φ : (V → ZMod 2) → ZMod 2) (X : Set V)ᶜ) (a : VolumeOp (fun _ => 2) X) :
    Commute (phase ι φ) (ι X a) := by
  obtain ⟨Y, hY⟩ := φ.2
  rw [phase_eq hι φ (X := X ∪ Y) (hY.mono (by simp)),
    ← hι.apply_includeOp (Finset.subset_union_left (s₂ := Y)) a]
  have h1 := commute_volumeSign (Finset.subset_union_left (s₂ := Y)) h a
  rw [commute_iff_eq, ← map_mul, h1.eq, map_mul]

/-- The diagonal unitary of a function of the sites of a region lies in the algebra of the
region. -/
theorem phase_mem_regionAlgebra (φ : LocalFun V) {Γ : Set V}
    (h : DependsOn (φ : (V → ZMod 2) → ZMod 2) Γ) : phase ι φ ∈ hι.regionAlgebra Γ := by
  classical
  obtain ⟨Y, hY⟩ := φ.2
  rw [phase_eq hι φ (X := Y.filter (· ∈ Γ)) fun s t hst => ?_]
  · exact hι.apply_mem_regionAlgebra (fun i hi => by simpa using (Finset.mem_filter.1 hi).2) _
  · refine (h (y := fun i => if i ∈ Γ then s i else t i) fun i hi => by simp [hi]).trans
      (hY fun i hi => ?_)
    by_cases hΓ : i ∈ Γ
    · simpa [hΓ] using hst i (by simpa [hΓ] using hi)
    · simp [hΓ]

end Phase

section PhaseAut

variable {I : Type*}

/-- Every site matters for finitely many of the functions only. -/
def IsTame (f : I → LocalFun V) : Prop :=
  ∀ X : Finset V, {i | ¬ DependsOn (f i : (V → ZMod 2) → ZMod 2) (X : Set V)ᶜ}.Finite

variable (ι) in
/-- The automorphism `α` is the conjugation with the formal product of the diagonal unitaries of the
functions `f i`: on a finite volume it is the conjugation with sufficiently many of them. -/
def IsPhaseAut (f : I → LocalFun V) (α : A ≃⋆ₐ[ℂ] A) : Prop :=
  ∀ X : Finset V, ∀ᶠ T in atTop, ∀ a,
    α (ι X a) = phase ι (∑ i ∈ T, f i) * ι X a * phase ι (∑ i ∈ T, f i)

theorem dependsOn_sum {f : I → LocalFun V} {T : Finset I} {S : Set V}
    (h : ∀ i ∈ T, DependsOn (f i : (V → ZMod 2) → ZMod 2) S) :
    DependsOn ((∑ i ∈ T, f i : LocalFun V) : (V → ZMod 2) → ZMod 2) S := fun s t hst => by
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => h i hi hst

variable (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
include hι

/-- Further factors that do not depend on a volume do not matter for it. -/
theorem conj_phase_add (φ ψ : LocalFun V) {X : Finset V}
    (h : DependsOn (ψ : (V → ZMod 2) → ZMod 2) (X : Set V)ᶜ) (a : VolumeOp (fun _ => 2) X) :
    phase ι (φ + ψ) * ι X a * phase ι (φ + ψ) = phase ι φ * ι X a * phase ι φ := by
  calc phase ι (φ + ψ) * ι X a * phase ι (φ + ψ)
      = phase ι φ * phase ι ψ * ι X a * (phase ι ψ * phase ι φ) := by
        rw [← phase_add hι, ← phase_add hι ψ φ, add_comm ψ φ]
    _ = phase ι φ * (phase ι ψ * ι X a) * phase ι ψ * phase ι φ := by simp only [mul_assoc]
    _ = phase ι φ * ι X a * (phase ι ψ * phase ι ψ) * phase ι φ := by
        rw [(commute_phase hι ψ h a).eq]; simp only [mul_assoc]
    _ = _ := by rw [phase_mul_self hι, mul_one]

/-- The conjugation with a diagonal unitary keeps the operators of finite volumes. -/
theorem exists_conj_phase_eq (φ : LocalFun V) (X : Finset V) :
    ∃ Y, ∀ a : VolumeOp (fun _ => 2) X, ∃ b, phase ι φ * ι X a * phase ι φ = ι Y b := by
  obtain ⟨Y, hY⟩ := φ.2
  refine ⟨X ∪ Y, fun a => ⟨volumeSign (X ∪ Y) φ * includeOp Finset.subset_union_left a *
    volumeSign (X ∪ Y) φ, ?_⟩⟩
  rw [map_mul, map_mul, hι.apply_includeOp, phase_eq hι φ (X := X ∪ Y) (hY.mono (by simp))]

/-- The conjugations of a volume with the finite products stabilise. -/
theorem IsTame.exists_conj_eq {f : I → LocalFun V} (hf : IsTame f) (X : Finset V) :
    ∃ T₀ : Finset I, ∀ T, T₀ ⊆ T → ∀ a : VolumeOp (fun _ => 2) X,
      phase ι (∑ i ∈ T, f i) * ι X a * phase ι (∑ i ∈ T, f i) =
        phase ι (∑ i ∈ T₀, f i) * ι X a * phase ι (∑ i ∈ T₀, f i) := by
  classical
  refine ⟨(hf X).toFinset, fun T hT a => ?_⟩
  rw [← Finset.sum_sdiff hT, add_comm]
  refine conj_phase_add hι _ _ (dependsOn_sum fun i hi => ?_) a
  simpa using (Finset.mem_sdiff.1 hi).2

/-- **Formal products of diagonal unitaries give automorphisms.** -/
theorem IsTame.exists_isPhaseAut {f : I → LocalFun V} (hf : IsTame f) :
    ∃ α, IsPhaseAut ι f α := by
  classical
  choose T₀ hT₀ using hf.exists_conj_eq hι
  let W : Finset I → A := fun T => phase ι (∑ i ∈ T, f i)
  have hWu : ∀ T, W T ∈ unitary A := fun T => phase_mem_unitary hι _
  have hW1 : ∀ T, W T * W T = 1 := fun T => phase_mul_self hι _
  let C : Finset I → A ≃⋆ₐ[ℂ] A := fun T => Unitary.conjStarAlgAut ℂ A ⟨W T, hWu T⟩
  have hC : ∀ T x, C T x = W T * x * W T := fun T x =>
    (Unitary.conjStarAlgAut_apply _ _).trans (congrArg (W T * x * ·) (star_phase _))
  have hnorm : ∀ T x, ‖C T x‖ = ‖x‖ := fun T x => StarAlgEquiv.norm_map (C T) x
  have hconv : ∀ x, ∃ y, Tendsto (fun T => C T x) atTop (𝓝 y) := by
    intro x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 (hι.dense x) (ε / 2) (half_pos hε)
    obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 hz
    rw [dist_eq_norm] at hxz
    refine ⟨T₀ X, fun T hT => ?_⟩
    rw [dist_eq_norm, show C T x - C (T₀ X) x = C T (x - ι X a) - C (T₀ X) (x - ι X a) by
      rw [map_sub, map_sub, hC T (ι X a), hC _ (ι X a), hT₀ X T hT a]; abel]
    exact (norm_sub_le _ _).trans_lt (by rw [hnorm, hnorm]; linarith)
  choose α hα using hconv
  let g : A →⋆ₐ[ℂ] A :=
    { toFun := α
      map_one' := tendsto_nhds_unique (hα 1) (by simp)
      map_mul' := fun x y => tendsto_nhds_unique (hα (x * y)) (by
        simpa [map_mul] using (hα x).mul (hα y))
      map_zero' := tendsto_nhds_unique (hα 0) (by simp)
      map_add' := fun x y => tendsto_nhds_unique (hα (x + y)) (by
        simpa [map_add] using (hα x).add (hα y))
      commutes' := fun r => tendsto_nhds_unique (hα _) (by simp [AlgHomClass.commutes])
      map_star' := fun x => tendsto_nhds_unique (hα (star x)) (by
        simpa [map_star] using (hα x).star) }
  have hg : ∀ X T, T₀ X ⊆ T → ∀ a, g (ι X a) = W T * ι X a * W T := fun X T hT a =>
    tendsto_nhds_unique (hα _) (tendsto_const_nhds.congr' ((eventually_ge_atTop (T₀ X)).mono
      fun T' hT' => ((hT₀ X T hT a).trans (hT₀ X T' hT' a).symm).trans (hC T' (ι X a)).symm))
  have hgg : ∀ X a, g (g (ι X a)) = ι X a := fun X a => by
    obtain ⟨Y, hY⟩ := exists_conj_phase_eq hι (∑ i ∈ T₀ X, f i) X
    obtain ⟨b, hb⟩ := hY a
    rw [hg X _ subset_rfl, hb, hg Y _ (Finset.subset_union_right (s₁ := T₀ X)), ← hb,
      ← hg X _ subset_rfl, hg X _ (Finset.subset_union_left (s₂ := T₀ Y))]
    calc _ = (W (T₀ X ∪ T₀ Y) * W (T₀ X ∪ T₀ Y)) * ι X a *
          (W (T₀ X ∪ T₀ Y) * W (T₀ X ∪ T₀ Y)) := by simp only [mul_assoc]
      _ = _ := by rw [hW1, one_mul, mul_one]
  refine ⟨StarAlgEquiv.ofStarAlgHom g g (hι.hom_ext hgg) (hι.hom_ext hgg), fun X =>
    (eventually_ge_atTop (T₀ X)).mono fun T hT a => hg X T hT a⟩

variable {f f' : I → LocalFun V} {α α' : A ≃⋆ₐ[ℂ] A}

/-- A formal product has only one automorphism. -/
theorem IsPhaseAut.unique (h : IsPhaseAut ι f α) (h' : IsPhaseAut ι f α') : α = α' :=
  StarAlgEquiv.ext fun a => DFunLike.congr_fun (hι.hom_ext (f := (α : A →⋆ₐ[ℂ] A))
    (g := (α' : A →⋆ₐ[ℂ] A)) fun X a => by
      obtain ⟨T, hT, hT'⟩ := ((h X).and (h' X)).exists
      exact (hT a).trans (hT' a).symm) a

/-- The product of two formal products. -/
theorem IsPhaseAut.add (h : IsPhaseAut ι f α) (h' : IsPhaseAut ι f' α') :
    IsPhaseAut ι (f + f') (α * α') := fun X => by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (h' X)
  obtain ⟨Y, hY⟩ := exists_conj_phase_eq hι (∑ i ∈ T₀, f' i) X
  filter_upwards [h Y, eventually_ge_atTop T₀] with T hT hT' a
  obtain ⟨b, hb⟩ := hY a
  rw [StarAlgEquiv.mul_apply, hT₀ T₀ le_rfl, hb, hT, ← hb, ← hT₀ T₀ le_rfl, hT₀ T hT',
    show ∑ i ∈ T, (f + f') i = ∑ i ∈ T, f i + ∑ i ∈ T, f' i from Finset.sum_add_distrib]
  calc _ = phase ι (∑ i ∈ T, f i) * phase ι (∑ i ∈ T, f' i) * ι X a *
        (phase ι (∑ i ∈ T, f' i) * phase ι (∑ i ∈ T, f i)) := by simp only [mul_assoc]
    _ = _ := by rw [← phase_add hι, ← phase_add hι, add_comm (∑ i ∈ T, f' i)]

omit hι in
/-- A formal product may be numbered in another way. -/
theorem IsPhaseAut.reindex {J : Type*} (h : IsPhaseAut ι f α) (σ : J ≃ I) :
    IsPhaseAut ι (f ∘ σ) α := fun X => by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (h X)
  filter_upwards [eventually_ge_atTop (T₀.map σ.symm.toEmbedding)] with T hT a
  rw [hT₀ (T.map σ.toEmbedding) (fun i hi => Finset.mem_map_equiv.2 (hT (by simpa using hi)))]
  simp

/-- A formal product of constants acts trivially, as does every formal product whose factors do not
depend on a given volume in the end. -/
theorem isPhaseAut_one (h : ∀ i, DependsOn (f i : (V → ZMod 2) → ZMod 2) ∅) : IsPhaseAut ι f 1 :=
  fun X => .of_forall fun T a => by
    have h1 := conj_phase_add hι 0 (∑ i ∈ T, f i) (X := X)
      (dependsOn_sum fun i _ => (h i).mono (Set.empty_subset _)) a
    rw [zero_add, phase_zero hι, one_mul, mul_one] at h1
    exact h1.symm

/-- A formal product that is finite is the conjugation with the product. -/
theorem isPhaseAut_of_finite {T₁ : Finset I} (h : ∀ i ∉ T₁, f i = 0) :
    IsPhaseAut ι f (Unitary.conjStarAlgAut ℂ A ⟨_, phase_mem_unitary hι (∑ i ∈ T₁, f i)⟩) :=
  fun X => by
    filter_upwards [eventually_ge_atTop T₁] with T hT a
    rw [← Finset.sum_subset hT fun i _ hi => h i hi, Unitary.conjStarAlgAut_apply]
    exact congrArg (_ * ·) (star_phase _)

/-- The square of a formal product of signs is trivial. -/
theorem IsPhaseAut.mul_self (h : IsPhaseAut ι f α) : α * α = 1 := by
  refine (h.add hι h).unique hι (isPhaseAut_one hι fun i => ?_)
  rw [show (f + f) i = 0 from Subtype.ext (funext fun s => CharTwo.add_self_eq_zero _)]
  exact fun _ _ _ => rfl

/-- Formal products of diagonal unitaries keep the diagonal unitaries. -/
theorem IsPhaseAut.apply_phase (h : IsPhaseAut ι f α) (φ : LocalFun V) :
    α (phase ι φ) = phase ι φ := by
  obtain ⟨X, hX⟩ := φ.2
  obtain ⟨T, hT⟩ := (h X).exists
  rw [phase_eq hι φ hX, hT, ← phase_eq hι φ hX, ← phase_add hι, add_comm, phase_add hι, mul_assoc,
    phase_mul_self hι, mul_one]

/-- Factors that cancel after a renumbering cancel. -/
theorem IsTame.isPhaseAut_add_reindex (hf : IsTame f) (σ : I ≃ I) : IsPhaseAut ι (f + f ∘ σ) 1 := by
  obtain ⟨α, hα⟩ := hf.exists_isPhaseAut hι
  rw [← hα.mul_self hι]
  exact hα.add hι (hα.reindex σ)

/-- A formal product of functions of the sites of a region is an automorphism of the region. -/
theorem IsPhaseAut.mem_supportedAut (h : IsPhaseAut ι f α) {Γ : Set V}
    (hf : ∀ i, DependsOn (f i : (V → ZMod 2) → ZMod 2) Γ) : α ∈ hι.supportedAut Γ := by
  have hcont : ∀ g : A →⋆ₐ[ℂ] A, Continuous g := fun g =>
    AddMonoidHomClass.continuous_of_bound g 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le g a
  have hmem : ∀ a ∈ hι.regionAlgebra Γ, α a ∈ hι.regionAlgebra Γ := fun a ha =>
    hι.map_mem_regionAlgebra (α : A →⋆ₐ[ℂ] A) (fun X hX a => by
      obtain ⟨T, hT⟩ := (h X).exists
      have h1 := phase_mem_regionAlgebra hι _ (dependsOn_sum (T := T) fun i _ => hf i)
      exact (hT a).symm ▸ mul_mem (mul_mem h1 (hι.apply_mem_regionAlgebra hX a)) h1) ha
  have hsymm : ∀ a, α.symm a = α a := fun a => by
    rw [StarAlgEquiv.symm_apply_eq, ← StarAlgEquiv.mul_apply, h.mul_self hι]
    rfl
  refine ⟨fun a ha => ?_, fun a ha => ⟨hmem a ha, hsymm a ▸ hmem a ha⟩⟩
  refine hι.regionAlgebra_le (C := StarAlgHom.equalizer (α : A →⋆ₐ[ℂ] A) (StarAlgHom.id ℂ A))
    (isClosed_eq (hcont _) continuous_id) (fun X hX a => ?_) ha
  obtain ⟨T, hT⟩ := (h X).exists
  refine (hT a).trans ?_
  rw [(commute_phase hι _ (dependsOn_sum fun i _ => (hf i).mono fun v hv hvX => hX hvX hv) a).eq,
    mul_assoc, phase_mul_self hι, mul_one]
  rfl

end PhaseAut

section Flip

/-- The matrix that adds `g` to the level of a qubit. -/
def flipMatrix (g : ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => if bit a = bit b + g then 1 else 0

theorem flipMatrix_mul (g h : ZMod 2) : flipMatrix g * flipMatrix h = flipMatrix (g + h) := by
  have h1 : ∀ h : ZMod 2, ∀ b : Fin 2, ∃ c, ∀ k, bit k = bit b + h ↔ k = c := by decide
  ext a b
  obtain ⟨c, hc⟩ := h1 h b
  simp only [Matrix.mul_apply, flipMatrix, Matrix.of_apply, hc, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [(hc c).2 rfl, add_right_comm, add_assoc]

theorem star_flipMatrix (g : ZMod 2) : star (flipMatrix g) = flipMatrix g := by
  have h1 : ∀ g : ZMod 2, ∀ a b : Fin 2, bit b = bit a + g ↔ bit a = bit b + g := by decide
  ext a b
  simp only [Matrix.star_apply, flipMatrix, Matrix.of_apply, h1]
  split_ifs <;> simp

theorem flipMatrix_zero : flipMatrix 0 = 1 := by
  have h1 : ∀ a b : Fin 2, bit a = bit b + 0 ↔ a = b := by decide
  ext a b
  simp only [flipMatrix, Matrix.of_apply, h1, Matrix.one_apply]

/-- The representation of the group with two elements on a qubit that exchanges the two levels. -/
def flipHom : Multiplicative (ZMod 2) →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun g := ⟨flipMatrix g.toAdd, by
    rw [Matrix.mem_unitaryGroup_iff, star_flipMatrix, flipMatrix_mul, CharTwo.add_self_eq_zero,
      flipMatrix_zero]⟩
  map_one' := Subtype.ext flipMatrix_zero
  map_mul' g h := Subtype.ext (flipMatrix_mul _ _).symm

open scoped Classical in
/-- The function `φ` at the configuration whose levels on `Γ` are changed by `g`. -/
def shift (Γ : Set V) (g : ZMod 2) : LocalFun V →+* LocalFun V where
  toFun φ := ⟨fun s => (φ : (V → ZMod 2) → ZMod 2) fun v => s v + if v ∈ Γ then g else 0, by
    obtain ⟨X, hX⟩ := φ.2
    exact ⟨X, fun s t h => hX fun i hi => by rw [h i hi]⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

open scoped Classical in
theorem shift_apply (Γ : Set V) (g : ZMod 2) (φ : LocalFun V) (s : V → ZMod 2) :
    (shift Γ g φ : (V → ZMod 2) → ZMod 2) s =
      (φ : (V → ZMod 2) → ZMod 2) fun v => s v + if v ∈ Γ then g else 0 := rfl

theorem dependsOn_shift {Γ S : Set V} {g : ZMod 2} {φ : LocalFun V}
    (h : DependsOn (φ : (V → ZMod 2) → ZMod 2) S) :
    DependsOn (shift Γ g φ : (V → ZMod 2) → ZMod 2) S := fun s t hst =>
  h fun i hi => by rw [hst i hi]

variable {hι : IsQuasiLocalAlgebra (fun _ => 2) ι} {Γ : Set V}
  {β : Multiplicative (ZMod 2) → A ≃⋆ₐ[ℂ] A}

/-- The on-site flips act on the diagonal unitaries by the shifts of the functions. -/
theorem onSite_phase (hβ : hι.IsOnSiteAction flipHom Γ β) (g : Multiplicative (ZMod 2))
    (φ : LocalFun V) : β g (phase ι φ) = phase ι (shift Γ g.toAdd φ) := by
  classical
  obtain ⟨X, hX⟩ := φ.2
  rw [phase_eq hι φ hX, phase_eq hι _ (dependsOn_shift hX), hβ]
  refine congrArg (ι X) ?_
  set P : VolumeOp (fun _ => 2) X := productOp fun x : X =>
    if (x : V) ∈ Γ then (flipHom g : Matrix (Fin 2) (Fin 2) ℂ) else 1 with hP
  have hPP : P * star P = 1 := by
    rw [hP, star_productOp, productOp_mul, ← productOp_one]
    refine congrArg productOp (funext fun x => ?_)
    split_ifs
    · exact Matrix.mem_unitaryGroup_iff.1 (flipHom g).2
    · simp
  suffices h : P * volumeSign X φ = volumeSign X (shift Γ g.toAdd φ) * P by
    rw [h, mul_assoc, hPP, mul_one]
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [show opMatrix (P * volumeSign X φ) = opMatrix P * opMatrix (volumeSign X φ) from
      map_mul _ _ _,
    show opMatrix (volumeSign X (shift Γ g.toAdd φ) * P) =
      opMatrix (volumeSign X (shift Γ g.toAdd φ)) * opMatrix P from map_mul _ _ _,
    opMatrix_volumeSign, opMatrix_volumeSign, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases huv : ∀ x : X, bit (v x) = bit (u x) + if (x : V) ∈ Γ then g.toAdd else 0
  · rw [mul_comm, shift_apply]
    congr 2
    refine hX fun i hi => ?_
    simp only [extendZero, Finset.mem_coe.1 hi, dif_pos]
    exact huv ⟨i, hi⟩
  · have h0 : opMatrix P u v = 0 := by
      push Not at huv
      obtain ⟨x, hx⟩ := huv
      rw [hP, opMatrix_productOp]
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      have h1 : ∀ a b : Fin 2, ∀ c, bit b ≠ bit a + c → bit a ≠ bit b + c := by decide
      split_ifs at hx ⊢
      · exact if_neg (h1 _ _ _ hx)
      · exact Matrix.one_apply_ne fun h => hx (by rw [h, add_zero])
    rw [h0, zero_mul, mul_zero]

/-- Conjugating a formal product with the on-site flips shifts its factors. -/
theorem IsPhaseAut.conj {I : Type*} {f : I → LocalFun V} {α : A ≃⋆ₐ[ℂ] A} (h : IsPhaseAut ι f α)
    (hβ : hι.IsOnSiteAction flipHom Γ β) (g : Multiplicative (ZMod 2)) :
    IsPhaseAut ι (fun i => shift Γ g.toAdd (f i)) (β g * α * (β g)⁻¹) := fun X => by
  classical
  filter_upwards [h X] with T hT a
  have hinv : (β g)⁻¹ = β g⁻¹ := (map_inv hβ.toMonoidHom g).symm
  obtain ⟨b, hb⟩ : ∃ b, β g⁻¹ (ι X a) = ι X b := ⟨_, hβ g⁻¹ X a⟩
  have hgb : β g (ι X b) = ι X a := by
    rw [← hb, ← hinv]
    exact (β g).apply_symm_apply _
  show β g (α ((β g)⁻¹ (ι X a))) = _
  rw [hinv, hb, hT, map_mul, map_mul, onSite_phase hβ, hgb, map_sum]

end Flip

end Published.QuantumLattice
