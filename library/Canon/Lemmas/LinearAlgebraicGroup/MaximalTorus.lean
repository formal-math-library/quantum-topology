/-
The Lie algebra of a maximal torus of a reductive group is a Cartan subalgebra.
-/
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.Module.Submodule.Union
import Canon.Lemmas.LinearAlgebraicGroup.ReductiveLie

/-!
# The Lie algebra of a maximal torus

Let `T` be a maximal torus of a reductive subgroup `G` of `GL n ℂ`, and let `P` diagonalise `T`.
A diagonalisable element of `𝔤` that commutes with `Lie T` lies in it, by the maximality of `T`.
An element of the centraliser is therefore the sum of an element of `Lie T` and a nilpotent
element, and the nilpotent elements of the centraliser are orthogonal to `𝔤` for the trace form,
so they lie in the centre by Cartan's criterion and vanish.

## Main results

* `LinearAlgebraicGroup.IsMaximalTorus.mem_lieAlgebra_of_commute`: the Lie algebra of `T` is its
  own centraliser in `𝔤`.
* `LinearAlgebraicGroup.IsMaximalTorus.isCartanSubalgebra`: it is a Cartan subalgebra.
-/

open scoped Matrix.Norms.L2Operator Topology

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}

/-- The Lie algebra is monotone in the subgroup. -/
theorem lieAlgebra_le_lieAlgebra {H K : Subgroup (GL n ℂ)} (h : H ≤ K) :
    lieAlgebra H ≤ lieAlgebra K :=
  LieSubalgebra.lieSpan_mono fun _ hX t => (hX t).imp fun _ hg => ⟨h hg.1, hg.2⟩

/-- A matrix that diagonalises a closed subgroup diagonalises its Lie algebra. -/
theorem isDiag_conj_of_mem_lieAlgebra (hT : IsClosed[zariskiTopology n ℂ] (T : Set (GL n ℂ)))
    {P : GL n ℂ} (hP : ∀ t ∈ T, ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag)
    {X : Matrix n n ℂ} (hX : X ∈ lieAlgebra T) :
    ((P : Matrix n n ℂ) * X * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)).IsDiag := by
  intro a b hab
  set Y := (P : Matrix n n ℂ) * X * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)
  have h0 : ∀ z : ℂ, NormedSpace.exp (z • Y) a b = 0 := fun z => by
    have h := hP _ (expUnit_mem_of_mem_lieAlgebra hT ((lieAlgebra T).smul_mem z hX)) hab
    rw [← expUnit_conj, val_expUnit] at h
    simpa [Y, Matrix.mul_smul, Matrix.smul_mul] using h
  have hY : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • Y)) Y 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℂ) Y (0 : ℂ)
  have hexp : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • Y) a b) (Y a b) 0 :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ a b)).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℂ) hY
  simp only [h0] at hexp
  exact hexp.unique (hasDerivAt_const _ _)

/-- Two matrices that one matrix conjugates to diagonal ones commute. -/
theorem commute_of_isDiag_conj {P : GL n ℂ} {X Y : Matrix n n ℂ}
    (hX : ((P : Matrix n n ℂ) * X * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)).IsDiag)
    (hY : ((P : Matrix n n ℂ) * Y * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)).IsDiag) : Commute X Y := by
  have h : Commute ((P : Matrix n n ℂ) * X * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ))
      ((P : Matrix n n ℂ) * Y * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) := by
    rw [← hX.diagonal_diag, ← hY.diagonal_diag]
    exact Matrix.commute_diagonal _ _
  have h' := congrArg (fun M => ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) * M * (P : Matrix n n ℂ)) h.eq
  change X * Y = Y * X
  simpa [mul_assoc] using h'

/-- A matrix conjugate to a diagonal one is diagonalisable. -/
theorem iSup_eigenspace_of_isDiag_conj {P : GL n ℂ} {X : Matrix n n ℂ}
    (hX : ((P : Matrix n n ℂ) * X * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)).IsDiag) :
    ⨆ μ, Module.End.eigenspace (Matrix.toLin' X) μ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = ∑ a, (P : Matrix n n ℂ).mulVec v a •
      ((P⁻¹ : GL n ℂ) : Matrix n n ℂ).mulVec (Pi.single a 1) := by
    conv_lhs => rw [show v = ((P⁻¹ : GL n ℂ) : Matrix n n ℂ).mulVec
      ((P : Matrix n n ℂ).mulVec v) by simp [Matrix.mulVec_mulVec]]
    simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
    congr 1
    exact pi_eq_sum_univ' _
  rw [hv]
  refine sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem
    (((P : Matrix n n ℂ) * X * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) a a)
    (Module.End.mem_eigenspace_iff.2 ?_))
  set Y := (P : Matrix n n ℂ) * X * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) with hY
  have e : X * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) =
      ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) * Y := by
    simp [hY, mul_assoc]
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, ← hX.diagonal_diag,
    ← Matrix.mulVec_smul]
  congr 1
  funext b
  rcases eq_or_ne b a with rfl | hb <;> simp [Matrix.mulVec_diagonal, *]

/-- A diagonalisable element of the Lie algebra of `G` that commutes with the Lie algebra of a
maximal torus lies in it. -/
theorem IsMaximalTorus.mem_lieAlgebra_of_semisimple (hT : IsMaximalTorus G T)
    (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))) {s : Matrix n n ℂ}
    (hs : s ∈ lieAlgebra G) (hd : ⨆ μ, Module.End.eigenspace (Matrix.toLin' s) μ = ⊤)
    (hc : ∀ Y ∈ lieAlgebra T, Commute s Y) : s ∈ lieAlgebra T := by
  obtain ⟨⟨hTcl, hTconn, P, hP⟩, hTG, hmax⟩ := hT
  have hcT : ∀ X ∈ lieAlgebra T, ∀ Y ∈ lieAlgebra T, Commute X Y := fun X hX Y hY =>
    commute_of_isDiag_conj (isDiag_conj_of_mem_lieAlgebra hTcl hP hX)
      (isDiag_conj_of_mem_lieAlgebra hTcl hP hY)
  let S : Set (Matrix n n ℂ) := insert s (lieAlgebra T : Set (Matrix n n ℂ))
  obtain ⟨Q, hQ⟩ := exists_conj_isDiag (fun X : S => (X : Matrix n n ℂ))
    (by
      rintro ⟨X, rfl | hX⟩ ⟨Y, rfl | hY⟩
      · exact Commute.refl _
      · exact hc Y hY
      · exact (hc X hX).symm
      · exact hcT X hX Y hY)
    (by
      rintro ⟨X, rfl | hX⟩
      · exact hd
      · exact iSup_eigenspace_of_isDiag_conj (isDiag_conj_of_mem_lieAlgebra hTcl hP hX))
  let a : Submodule ℂ (Matrix n n ℂ) := Submodule.span ℂ S
  have hdiag : ∀ X ∈ a, ((Q : Matrix n n ℂ) * X * ((Q⁻¹ : GL n ℂ) : Matrix n n ℂ)).IsDiag := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx => exact hQ ⟨x, hx⟩
    | zero => simp [Matrix.isDiag_zero]
    | add x y _ _ hx hy => rw [mul_add, add_mul]; exact hx.add hy
    | smul c x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact hx.smul c
  have ha : ∀ X ∈ a, ∀ Y ∈ a, Commute X Y := fun X hX Y hY =>
    commute_of_isDiag_conj (hdiag X hX) (hdiag Y hY)
  set T' := zariskiClosure (expSubgroup a ha)
  have hle : a ≤ (lieAlgebra G).toSubmodule :=
    Submodule.span_le.2 (Set.insert_subset hs fun X hX => lieAlgebra_le_lieAlgebra hTG hX)
  have hTT' : T ≤ T' := by
    intro t ht
    obtain ⟨F, hF⟩ := (AlgebraicSet.isClosed_iff (regularFunctions n ℂ) _).mp
      (isClosed_zariskiClosure (expSubgroup a ha))
    change t ∈ (T' : Set (GL n ℂ))
    rw [hF]
    intro f hf
    refine eq_zero_of_forall_mem_closure_exp hTcl hTconn f.2 (fun g hg => ?_) ht
    have hg' : g ∈ (T' : Set (GL n ℂ)) := by
      refine (Subgroup.closure_le T').2 ?_ hg
      rintro _ ⟨X, hX, rfl⟩
      exact le_zariskiClosure _ (expUnit_mem_expSubgroup
        (Submodule.subset_span (Set.mem_insert_of_mem s hX)))
    rw [hF] at hg'
    exact hg' f hf
  have hT' := hmax T' (isTorus_zariskiClosure_expSubgroup Q hdiag)
    (zariskiClosure_expSubgroup_le hG hle) hTT'
  have hmem := mem_lieAlgebra_zariskiClosure_expSubgroup (ha := ha)
    (Submodule.subset_span (Set.mem_insert s (lieAlgebra T : Set (Matrix n n ℂ))))
  rwa [show zariskiClosure (expSubgroup a ha) = T from hT'] at hmem

/-- An element of the Lie algebra of `G` that commutes with the Lie algebra of a maximal torus is
the sum of an element of that Lie algebra and a nilpotent one commuting with it. -/
theorem IsMaximalTorus.exists_add_nilpotent (hT : IsMaximalTorus G T)
    (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))) {X : Matrix n n ℂ}
    (hX : X ∈ lieAlgebra G) (hc : ∀ Y ∈ lieAlgebra T, Commute X Y) :
    ∃ s N : Matrix n n ℂ, s ∈ lieAlgebra T ∧ N ∈ lieAlgebra G ∧ X = s + N ∧ IsNilpotent N ∧
      ∀ Y ∈ lieAlgebra T, Commute N Y := by
  obtain ⟨s, N, hs, hN, e, hd, hnil, -, hcomm⟩ := exists_jordan_parts hG hX
  exact ⟨s, N, hT.mem_lieAlgebra_of_semisimple hG hs hd
      fun Y hY => (hcomm Y (hc Y hY).symm).1.symm, hN, e, hnil,
    fun Y hY => (hcomm Y (hc Y hY).symm).2.symm⟩

/-- The centraliser of the Lie algebra of `T` in the Lie algebra of `G`. -/
def centraliser (G T : Subgroup (GL n ℂ)) : LieSubalgebra ℂ (lieAlgebra G) where
  carrier := {X | ∀ Y ∈ lieAlgebra T, Commute (X : Matrix n n ℂ) Y}
  zero_mem' Y _ := Commute.zero_left Y
  add_mem' hX hX' Y hY := (hX Y hY).add_left (hX' Y hY)
  smul_mem' c _ hX Y hY := (hX Y hY).smul_left c
  lie_mem' {X X'} hX hX' Y hY := by
    change Commute ⁅(X : Matrix n n ℂ), (X' : Matrix n n ℂ)⁆ Y
    rw [Ring.lie_def]
    exact ((hX Y hY).mul_left (hX' Y hY)).sub_left ((hX' Y hY).mul_left (hX Y hY))

/-- The centraliser of a maximal torus is a nilpotent Lie algebra. -/
theorem IsMaximalTorus.isNilpotent_centraliser (hT : IsMaximalTorus G T)
    (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))) :
    LieRing.IsNilpotent (centraliser G T) := by
  rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)]
  intro X
  obtain ⟨s, N, hs, hN, e, hnil, hNc⟩ :=
    hT.exists_add_nilpotent hG (X : lieAlgebra G).2 X.2
  obtain ⟨k, hk⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := ℂ) hnil
  have hpow : ∀ (j : ℕ) (Y : centraliser G T),
      (((LieAlgebra.ad ℂ (centraliser G T) X ^ j) Y : lieAlgebra G) : Matrix n n ℂ) =
        (LieAlgebra.ad ℂ (Matrix n n ℂ) N ^ j) ((Y : lieAlgebra G) : Matrix n n ℂ) := by
    intro j
    induction j with
    | zero => intro Y; rfl
    | succ j ih =>
      intro Y
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih,
        LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket,
        LieSubalgebra.coe_bracket, e]
      have h : Commute s
          ((((LieAlgebra.ad ℂ (centraliser G T) X ^ j) Y : centraliser G T) :
            lieAlgebra G) : Matrix n n ℂ) :=
        (((LieAlgebra.ad ℂ (centraliser G T) X ^ j) Y).2 s hs).symm
      rw [Ring.lie_def, Ring.lie_def, add_mul, mul_add, h.eq]
      abel
  refine ⟨k, LinearMap.ext fun Y => Subtype.ext (Subtype.ext ?_)⟩
  rw [hpow, hk]
  rfl

/-- The trace of the product of a nilpotent element of the centraliser of a maximal torus with
any element of the centraliser is zero. -/
theorem IsMaximalTorus.trace_mul_eq_zero_of_mem_centraliser (hT : IsMaximalTorus G T)
    (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))) {N X : centraliser G T}
    (hN : IsNilpotent ((N : lieAlgebra G) : Matrix n n ℂ)) :
    Matrix.trace (((N : lieAlgebra G) : Matrix n n ℂ) * ((X : lieAlgebra G) : Matrix n n ℂ)) =
      0 := by
  have := hT.isNilpotent_centraliser hG
  let φ : centraliser G T →ₗ⁅ℂ⁆ Module.End ℂ (n → ℂ) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).toAlgHom.toLieHom.comp
      ((lieAlgebra G).incl.comp (centraliser G T).incl)
  let _ := LieRingModule.compLieHom (n → ℂ) φ
  have : LieModule ℂ (centraliser G T) (n → ℂ) := LieModule.compLieHom (n → ℂ) φ
  have h := LieModule.traceForm_eq_sum_finrank_nsmul_mul (K := ℂ) (L := centraliser G T)
    (M := n → ℂ) N X
  have hz : ∀ χ : LieModule.Weight ℂ (centraliser G T) (n → ℂ), χ N = 0 := fun χ =>
    LieModule.Weight.apply_eq_zero_of_isNilpotent N
      (hN.map (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).toAlgHom.toRingHom) χ
  simp only [hz, zero_mul, smul_zero, Finset.sum_const_zero] at h
  rw [LieModule.traceForm_apply_apply, ← Module.End.mul_eq_comp] at h
  rw [← Matrix.trace_toLin'_eq]
  refine Eq.trans ?_ h
  congr 1
  exact map_mul (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)) _ _

/-- An element of the Lie algebra of `G` is the sum of one that commutes with the Lie algebra of
the torus and a commutator with an element of that Lie algebra. -/
theorem exists_centraliser_add_lie (hT : IsClosed[zariskiTopology n ℂ] (T : Set (GL n ℂ)))
    (hTG : T ≤ G) {P : GL n ℂ}
    (hP : ∀ t ∈ T, ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag) (Y : lieAlgebra G) :
    ∃ h : lieAlgebra G, (h : Matrix n n ℂ) ∈ lieAlgebra T ∧
      ∃ (Z : centraliser G T) (U : lieAlgebra G), Y = Z + ⁅h, U⁆ := by
  let cj : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    (LinearMap.mulLeft ℂ (P : Matrix n n ℂ)).comp
      (LinearMap.mulRight ℂ ((P⁻¹ : GL n ℂ) : Matrix n n ℂ))
  have hcj : ∀ M, cj M = (P : Matrix n n ℂ) * M * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) := fun M => by
    simp [cj, mul_assoc]
  have hinj : Function.Injective cj := fun M M' h => by
    rw [hcj, hcj] at h
    simpa [mul_assoc] using
      congrArg (fun A => ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) * A * (P : Matrix n n ℂ)) h
  -- the differences of two diagonal entries that are not zero on the torus
  let ε : n → Module.Dual ℂ (lieAlgebra T) := fun a =>
    ((Matrix.entryLinearMap ℂ ℂ a a).comp cj).comp (lieAlgebra T).toSubmodule.subtype
  obtain ⟨h₀, hh₀⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun p : {p : n × n // ε p.1 ≠ ε p.2} => ε p.1.1 - ε p.1.2) fun p => by
      by_contra hx
      push Not at hx
      exact p.2 (LinearMap.ext fun x => sub_eq_zero.1 (hx x))
  have hentry : ∀ (k : lieAlgebra T) (M : Matrix n n ℂ) (a b : n),
      cj ⁅(k : Matrix n n ℂ), M⁆ a b = (ε a k - ε b k) * cj M a b := by
    intro k M a b
    have hd : (cj k).IsDiag := by rw [hcj]; exact isDiag_conj_of_mem_lieAlgebra hT hP k.2
    have e : cj ⁅(k : Matrix n n ℂ), M⁆ = cj k * cj M - cj M * cj k := by
      simp [hcj, Ring.lie_def, mul_assoc, mul_sub, sub_mul]
    rw [e, ← hd.diagonal_diag]
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    change cj k a a * cj M a b - cj M a b * cj k b b = _
    change _ = (cj k a a - cj k b b) * cj M a b
    ring
  let h : lieAlgebra G := ⟨h₀, lieAlgebra_le_lieAlgebra hTG h₀.2⟩
  let A : Module.End ℂ (lieAlgebra G) := LieAlgebra.ad ℂ (lieAlgebra G) h
  have hker : ∀ U : lieAlgebra G, A (A U) = 0 → A U = 0 := by
    intro U hU
    refine Subtype.ext (hinj ?_)
    rw [ZeroMemClass.coe_zero, map_zero]
    ext a b
    have h2 := congrArg (fun M : lieAlgebra G => cj M a b) hU
    simp only [A, h, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, hentry,
      ZeroMemClass.coe_zero, map_zero, Matrix.zero_apply] at h2 ⊢
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [h3, zero_mul]
    · exact h3
  have hdisj : Disjoint (LinearMap.ker A) (LinearMap.range A) := by
    refine Submodule.disjoint_def.2 fun x hx hx' => ?_
    obtain ⟨U, rfl⟩ := hx'
    exact hker U hx
  have htop : LinearMap.ker A ⊔ LinearMap.range A = ⊤ := by
    refine Submodule.eq_top_of_disjoint _ _ ?_ hdisj
    rw [add_comm, LinearMap.finrank_range_add_finrank_ker]
  obtain ⟨z, hz, w, ⟨U, rfl⟩, e⟩ :=
    Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : Y ∈ LinearMap.ker A ⊔ LinearMap.range A)
  have hzc : z ∈ centraliser G T := by
    intro k hk
    have e' : ∀ a b, (ε a ⟨k, hk⟩ - ε b ⟨k, hk⟩) * cj z a b = 0 := fun a b => by
      by_cases hab : ε a = ε b
      · rw [hab, sub_self, zero_mul]
      · have h2 := congrArg (fun M : lieAlgebra G => cj M a b) (LinearMap.mem_ker.1 hz)
        simp only [A, h, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, hentry,
          ZeroMemClass.coe_zero, map_zero, Matrix.zero_apply] at h2
        have h3 : ε a h₀ - ε b h₀ ≠ 0 := hh₀ ⟨(a, b), hab⟩
        rw [(mul_eq_zero.1 h2).resolve_left h3, mul_zero]
    have h4 : ⁅k, (z : Matrix n n ℂ)⁆ = 0 := hinj (by
      rw [map_zero]
      ext a b
      exact (hentry ⟨k, hk⟩ z a b).trans (e' a b))
    rw [Ring.lie_def, sub_eq_zero] at h4
    exact h4.symm
  exact ⟨h, h₀.2, ⟨z, hzc⟩, U, e.symm⟩

/-- A Lie algebra with a faithful representation whose trace form is zero is solvable. -/
theorem isSolvable_of_trace_mul_eq_zero {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (φ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (hφ : Function.Injective φ)
    (h : ∀ A B : L, LinearMap.trace ℂ V (φ A * φ B) = 0) : LieAlgebra.IsSolvable L := by
  let _ := LieRingModule.compLieHom V φ
  have : LieModule ℂ L V := LieModule.compLieHom V φ
  have h0 : LieModule.traceForm ℂ L V = 0 := by
    ext A B
    rw [LieModule.traceForm_apply_apply, ← Module.End.mul_eq_comp]
    exact h A B
  have hnilp := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero h0
  rw [LieModule.isNilpotent_iff_forall' (R := ℂ)] at hnilp
  set D := LieAlgebra.derivedSeries ℂ L 1
  have hD : LieRing.IsNilpotent D := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)]
    intro A
    obtain ⟨k, hk⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := ℂ)
      (show IsNilpotent (φ (A : L)) from hnilp A)
    have hpow : ∀ (j : ℕ) (B : D), φ ((LieAlgebra.ad ℂ D A ^ j) B : D) =
        (LieAlgebra.ad ℂ (Module.End ℂ V) (φ A) ^ j) (φ B) := by
      intro j
      induction j with
      | zero => intro B; rfl
      | succ j ih =>
        intro B
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
        exact LieHom.map_lie φ _ _
    refine ⟨k, LinearMap.ext fun B => Subtype.ext (hφ ?_)⟩
    rw [hpow, hk]
    exact (map_zero φ).symm
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable ℂ D
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  refine LieAlgebra.IsSolvable.mk (R := ℂ) (k := k + 1) ?_
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_add]
  exact hk

/-- **The Lie algebra of a maximal torus of a reductive group is its own centraliser.** -/
theorem IsMaximalTorus.mem_lieAlgebra_of_commute (hT : IsMaximalTorus G T) (hG : IsReductive G)
    {X : Matrix n n ℂ} (hX : X ∈ lieAlgebra G) (hc : ∀ Y ∈ lieAlgebra T, Commute X Y) :
    X ∈ lieAlgebra T := by
  obtain ⟨s, N, hs, hN, e, hnil, hNc⟩ := hT.exists_add_nilpotent hG.1 hX hc
  obtain ⟨P, hP⟩ := hT.1.2.2
  let K : LieIdeal ℂ (lieAlgebra G) :=
    { carrier := {M | ∀ Y : lieAlgebra G,
        Matrix.trace ((M : Matrix n n ℂ) * (Y : Matrix n n ℂ)) = 0}
      zero_mem' := fun Y => by simp
      add_mem' := fun {M M'} hM hM' Y => by simp [add_mul, hM Y, hM' Y]
      smul_mem' := fun c M hM Y => by simp [hM Y]
      lie_mem := fun {A M} hM Y => by
        have e1 : ((⁅A, M⁆ : lieAlgebra G) : Matrix n n ℂ) * (Y : Matrix n n ℂ) =
            (A : Matrix n n ℂ) * ((M : Matrix n n ℂ) * Y) -
              (M : Matrix n n ℂ) * ((A : Matrix n n ℂ) * Y) := by
          simp [Ring.lie_def, sub_mul, mul_assoc]
        rw [e1, Matrix.trace_sub, Matrix.trace_mul_comm, mul_assoc, ← Matrix.trace_sub, ← mul_sub]
        exact hM ⁅Y, A⁆ }
  have hNK : (⟨N, hN⟩ : lieAlgebra G) ∈ K := by
    intro Y
    obtain ⟨h, hh, Z, U, rfl⟩ := exists_centraliser_add_lie hT.1.1 hT.2.1 hP Y
    have h1 := hT.trace_mul_eq_zero_of_mem_centraliser hG.1
      (N := ⟨⟨N, hN⟩, hNc⟩) (X := Z) hnil
    change Matrix.trace (N * (((Z : lieAlgebra G) : Matrix n n ℂ) +
      ⁅(h : Matrix n n ℂ), (U : Matrix n n ℂ)⁆)) = 0
    rw [mul_add, Matrix.trace_add, h1, zero_add, Ring.lie_def, mul_sub, Matrix.trace_sub,
      ← mul_assoc N, (hNc _ hh).eq, ← mul_assoc N, mul_assoc (h : Matrix n n ℂ),
      Matrix.trace_mul_comm, sub_self]
  have hsolv : LieAlgebra.IsSolvable K := by
    let φ : K →ₗ⁅ℂ⁆ Module.End ℂ (n → ℂ) :=
      (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).toAlgHom.toLieHom.comp
        ((lieAlgebra G).incl.comp K.incl)
    refine isSolvable_of_trace_mul_eq_zero φ ?_ fun A B => ?_
    · exact (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).injective.comp
        (Subtype.val_injective.comp Subtype.val_injective)
    · refine Eq.trans ?_ (A.2 (B : lieAlgebra G))
      rw [← Matrix.trace_toLin'_eq]
      congr 1
      exact (map_mul (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)) _ _).symm
  have hcent : (⟨N, hN⟩ : lieAlgebra G) ∈ LieAlgebra.center ℂ (lieAlgebra G) :=
    hG.radical_eq_center ▸ (LieAlgebra.LieIdeal.solvable_iff_le_radical ℂ _ K).1 hsolv hNK
  have hN0 : N = 0 := hG.eq_zero_of_central_of_isNilpotent hN (fun Y hY => by
    have h := congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule ℂ _ _ _).1 hcent ⟨Y, hY⟩)
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero, sub_eq_zero] at h
    exact h.symm) hnil
  rwa [e, hN0, add_zero]

/-- The Lie algebra of a maximal torus is abelian. -/
theorem IsMaximalTorus.isLieAbelian (hT : IsMaximalTorus G T) :
    IsLieAbelian (lieSubalgebra G T) := by
  obtain ⟨P, hP⟩ := hT.1.2.2
  refine ⟨fun A B => Subtype.ext (Subtype.ext ?_)⟩
  have h := commute_of_isDiag_conj (isDiag_conj_of_mem_lieAlgebra hT.1.1 hP A.2)
    (isDiag_conj_of_mem_lieAlgebra hT.1.1 hP B.2)
  exact sub_eq_zero.2 h.eq

/-- **The Lie algebra of a maximal torus of a reductive group is a Cartan subalgebra.** -/
theorem IsMaximalTorus.isCartanSubalgebra (hT : IsMaximalTorus G T) (hG : IsReductive G) :
    (lieSubalgebra G T).IsCartanSubalgebra := by
  have := hT.isLieAbelian
  refine ⟨inferInstance, le_antisymm (fun X hX => ?_) (LieSubalgebra.le_normalizer _)⟩
  obtain ⟨P, hP⟩ := hT.1.2.2
  refine hT.mem_lieAlgebra_of_commute hG X.2 fun Y hY => ?_
  have hnorm := (LieSubalgebra.mem_normalizer_iff' _ X).1 hX
    ⟨Y, lieAlgebra_le_lieAlgebra hT.2.1 hY⟩ hY
  -- `[Y, X]` is diagonal, and its diagonal vanishes
  have h1 := isDiag_conj_of_mem_lieAlgebra hT.1.1 hP hY
  have h2 := isDiag_conj_of_mem_lieAlgebra hT.1.1 hP (X := ⁅Y, (X : Matrix n n ℂ)⁆) hnorm
  set cP := fun M : Matrix n n ℂ => (P : Matrix n n ℂ) * M * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)
    with hcP
  have hmul : ∀ M M', cP (M * M') = cP M * cP M' := fun M M' => by simp [hcP, mul_assoc]
  have e : cP ⁅Y, (X : Matrix n n ℂ)⁆ = cP Y * cP X - cP X * cP Y := by
    rw [← hmul, ← hmul]; simp [hcP, Ring.lie_def, mul_sub, sub_mul]
  have h0 : cP ⁅Y, (X : Matrix n n ℂ)⁆ = 0 := by
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · rw [e, ← Matrix.IsDiag.diagonal_diag (A := cP Y) h1]
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
    · exact h2 hab
  have h3 : ⁅Y, (X : Matrix n n ℂ)⁆ = 0 := by
    simpa [hcP, mul_assoc] using congrArg
      (fun A => ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) * A * (P : Matrix n n ℂ)) h0
  rw [Ring.lie_def, sub_eq_zero] at h3
  exact h3.symm

end LinearAlgebraicGroup
