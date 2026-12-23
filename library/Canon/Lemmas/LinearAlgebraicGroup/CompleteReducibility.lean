/-
Complete reducibility of the rational representations of a complex reductive group.
-/
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Projection
import Canon.Lemmas.LinearAlgebraicGroup.RationalWeights
import Canon.Lemmas.LinearAlgebraicGroup.TorusModule

/-!
# Reductive groups are linearly reductive

Let `G` be a reductive subgroup of `GL n ℂ` and `R` a rational representation of finite dimension.
The centre of the Lie algebra lies in that of a torus, so it acts diagonalisably, and Weyl's
theorem gives a projection on a stable subspace that commutes with the Lie algebra.  The stabiliser
of this projection is a subgroup cut out by regular functions that contains the exponentials of
the Lie algebra, hence has finite index, and the average of the conjugates of the projection
commutes with `G`.  The group need not be connected.

## Main results

* `LinearAlgebraicGroup.finite_quotient_of_forall_expUnit_mem`: a subgroup cut out by regular
  functions that contains the exponentials of the Lie algebra has finite index.
* `LinearAlgebraicGroup.IsReductive.exists_isCompl`: a stable subspace of a rational
  representation of a reductive group has a stable complement.
-/

open scoped Matrix.Norms.L2Operator Topology

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A subgroup of a closed group that is the common zero set of finitely many regular functions
and contains the exponentials of the Lie algebra has finite index. -/
theorem finite_quotient_of_forall_expUnit_mem
    (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))) (H : Subgroup G) {ι : Type*}
    [Finite ι] (F : ι → regularFunctions n ℂ)
    (hH : ∀ g : G, g ∈ H ↔ ∀ i, (F i : GL n ℂ → ℂ) g = 0)
    (hexp : ∀ X (hX : X ∈ lieAlgebra G), ⟨expUnit X, expUnit_mem_of_mem_lieAlgebra hG hX⟩ ∈ H) :
    Finite (G ⧸ H) := by
  classical
  have := regularFunctions_isNoetherianRing n
  have := Fintype.ofFinite ι
  -- a function that is one at `1` and zero outside `H`
  have hloc : ∀ i, ∃ a : regularFunctions n ℂ, (a : GL n ℂ → ℂ) 1 = 1 ∧
      a * F i ∈ AlgebraicSet.vanishingIdeal (regularFunctions n ℂ) (G : Set (GL n ℂ)) := by
    intro i
    obtain ⟨r, hr, hrI⟩ := exists_one_sub_mul_mem (m := idealOne) fun k =>
      mem_pow_sup_of_forall_exp hG (f := F i) (fun X hX => (hH _).1 (hexp X hX) i) k
    exact ⟨1 - r, by simp [hr 1 rfl], hrI⟩
  choose a ha1 haI using hloc
  let u : regularFunctions n ℂ := ∏ i, a i
  have hu1 : (u : GL n ℂ → ℂ) 1 = 1 := by
    simp only [u, SubmonoidClass.coe_finsetProd, Finset.prod_apply]
    exact Finset.prod_eq_one fun i _ => ha1 i
  have huH : ∀ g : G, (u : GL n ℂ → ℂ) g ≠ 0 → g ∈ H := by
    intro g hg
    refine (hH g).2 fun i => ?_
    have h := haI i g g.2
    simp only [MulMemClass.coe_mul, Pi.mul_apply, mul_eq_zero] at h
    refine h.resolve_left fun h0 => hg ?_
    simp only [u, SubmonoidClass.coe_finsetProd, Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  -- finitely many of its translates have no common zero on `G`
  let t : G → regularFunctions n ℂ := fun y =>
    ⟨fun x => (u : GL n ℂ → ℂ) ((y : GL n ℂ)⁻¹ * x),
      translate_left_mem_regularFunctions _ u.2⟩
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (IsNoetherian.noetherian (Submodule.span (regularFunctions n ℂ) (Set.range t)))
  choose! y hy using fun f (hf : f ∈ s) => hs hf
  refine Finite.of_surjective
    (fun f : (s : Set (regularFunctions n ℂ)) => QuotientGroup.mk (s := H) (y f)) fun q => ?_
  induction q using QuotientGroup.induction_on with
  | H g =>
    by_contra hne
    push Not at hne
    have hzero : Submodule.span (regularFunctions n ℂ) (s : Set (regularFunctions n ℂ)) ≤
        AlgebraicSet.vanishingIdeal (regularFunctions n ℂ) {(g : GL n ℂ)} := by
      refine Submodule.span_le.2 fun f hf => ?_
      rintro x rfl
      by_contra hne0
      rw [← hy f hf] at hne0
      exact hne ⟨f, Finset.mem_coe.2 hf⟩ (QuotientGroup.eq.2 (huH ((y f)⁻¹ * g) hne0))
    have htg : t g ∈ Submodule.span (regularFunctions n ℂ) (s : Set (regularFunctions n ℂ)) := by
      rw [← hspan]
      exact Submodule.subset_span (Set.mem_range_self g)
    have hg := hzero htg g rfl
    simp [t, hu1] at hg

/-- A projection on a stable subspace that commutes with a subgroup of finite index gives, by
averaging, one that commutes with the group. -/
theorem exists_isProj_commute_of_finite {Γ : Type*} [Group Γ] (R : Representation ℂ Γ V)
    {S : Submodule ℂ V} (hS : ∀ g, ∀ v ∈ S, R g v ∈ S) {p : Module.End ℂ V}
    (hp : LinearMap.IsProj S p) (H : Subgroup Γ) [Finite (Γ ⧸ H)]
    (hH : ∀ h ∈ H, R h * p = p * R h) :
    ∃ q : Module.End ℂ V, LinearMap.IsProj S q ∧ ∀ g, R g * q = q * R g := by
  classical
  have := Fintype.ofFinite (Γ ⧸ H)
  let F : Γ ⧸ H → Module.End ℂ V := fun c => R c.out * p * R c.out⁻¹
  have hF : ∀ g : Γ, F g = R g * p * R g⁻¹ := by
    intro g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    simp only [F, hh, mul_inv_rev, map_mul]
    rw [mul_assoc (R g) _ p, hH h h.2]
    simp only [mul_assoc]
    rw [← mul_assoc (R (h : Γ)), ← map_mul R (h : Γ), mul_inv_cancel, map_one, one_mul]
  have hmove : ∀ (x : Γ) (c : Γ ⧸ H), R x * F c = F (x • c) * R x := by
    intro x c
    induction c using QuotientGroup.induction_on with
    | H g =>
      rw [show x • (g : Γ ⧸ H) = ((x * g : Γ) : Γ ⧸ H) from rfl, hF, hF, mul_inv_rev, map_mul,
        map_mul]
      simp only [mul_assoc, ← map_mul R x⁻¹, inv_mul_cancel, map_one, mul_one]
  have hcard : (Fintype.card (Γ ⧸ H) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨(Fintype.card (Γ ⧸ H) : ℂ)⁻¹ • ∑ c, F c, ⟨fun v => ?_, fun v hv => ?_⟩, fun x => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, F, Module.End.mul_apply]
    exact S.smul_mem _ (S.sum_mem fun c _ => hS _ _ (hp.map_mem _))
  · have h1 : ∀ c, F c v = v := fun c => by
      simp only [F, Module.End.mul_apply]
      rw [hp.map_id _ (hS _ _ hv), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, h1, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    simp only [hmove]
    exact congrArg _ (Fintype.sum_equiv (MulAction.toPerm x) _ _ fun c => rfl)

/-- **Reductive groups are linearly reductive.**  A stable subspace of a rational representation
of finite dimension of a reductive group has a stable complement. -/
theorem IsReductive.exists_isCompl [Module.Finite ℂ V] (hG : IsReductive G)
    {R : Representation ℂ G V} (hR : IsRational G R) {S : Submodule ℂ V}
    (hS : ∀ g, ∀ v ∈ S, R g v ∈ S) :
    ∃ S' : Submodule ℂ V, (∀ g, ∀ v ∈ S', R g v ∈ S') ∧ IsCompl S S' := by
  classical
  obtain ⟨σ, hσ⟩ := hR.exists_lieHom_isDifferential hG.1
  have hSσ : IsStable σ S := by
    intro A v hv
    by_contra hne
    obtain ⟨φ, hφ, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
    obtain ⟨γ, hγ⟩ := exists_oneParameter_of_isClosed_zariski hG.1 A
    refine hφ ((hσ A γ hγ v φ).unique ?_)
    have h0 : (fun t : ℝ => φ (R (γ t) v)) = fun _ => 0 := funext fun t => by
      rw [← Submodule.mem_bot ℂ, ← hφS]
      exact Submodule.mem_map_of_mem (hS (γ t) v hv)
    rw [h0]
    exact hasDerivAt_const _ _
  -- the centre lies in the Lie algebra of a torus
  let a : Submodule ℂ (Matrix n n ℂ) := Submodule.map (lieAlgebra G).toSubmodule.subtype
    (LieAlgebra.center ℂ (lieAlgebra G)).toSubmodule
  have hmem : ∀ X ∈ a, X ∈ lieAlgebra G ∧ ∀ Y ∈ lieAlgebra G, Commute X Y := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z.2, fun Y hY => ?_⟩
    have h := congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule ℂ _ _ _).1 hz ⟨Y, hY⟩)
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero, sub_eq_zero] at h
    exact h.symm
  have ha : ∀ X ∈ a, ∀ Y ∈ a, Commute X Y := fun X hX Y hY => (hmem X hX).2 Y (hmem Y hY).1
  obtain ⟨P, hP⟩ := exists_conj_isDiag (fun X : a => (X : Matrix n n ℂ))
    (fun X Y => ha X X.2 Y Y.2)
    (fun X => hG.iSup_eigenspace_of_central (hmem X X.2).1 (hmem X X.2).2)
  let T := zariskiClosure (expSubgroup a ha)
  have hT : IsTorus T := isTorus_zariskiClosure_expSubgroup P fun X hX => hP ⟨X, hX⟩
  have hTG : T ≤ G := zariskiClosure_expSubgroup_le hG.1 fun X hX => (hmem X hX).1
  have hcT : ∀ z ∈ LieAlgebra.center ℂ (lieAlgebra G), z ∈ lieSubalgebra G T := fun z hz =>
    mem_lieAlgebra_zariskiClosure_expSubgroup ⟨z, hz, rfl⟩
  obtain ⟨Q, hQ⟩ := hT.2.2
  have hdiag : IsTorusDiag T σ := by
    rw [IsTorusDiag, eq_top_iff,
      ← IsDifferential.iSup_iInf_eigenspace_characterLattice hσ hR hTG hT.1 hQ]
    exact iSup_le fun l => le_iSup_of_le (l : Module.Dual ℂ (lieSubalgebra G T)) le_rfl
  -- Weyl's projection
  obtain ⟨S', hS', -, hd, hsup⟩ := hdiag.exists_isStable_complement_of_center_le hG hcT
    (E := ⊤) (fun A v _ => trivial) hSσ le_top
  have hc : IsCompl S S' := ⟨hd, codisjoint_iff.2 hsup⟩
  let p : Module.End ℂ V := S.subtype ∘ₗ S.projectionOnto S' hc
  have hp : LinearMap.IsProj S p :=
    ⟨fun v => (S.projectionOnto S' hc v).2, fun v hv => by
      simp [p, Submodule.projectionOnto_apply_left hc ⟨v, hv⟩]⟩
  have hpσ : ∀ A, p ∘ₗ σ A = σ A ∘ₗ p := by
    intro A
    refine LinearMap.ext fun v => ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1
      (hsup.symm ▸ trivial : v ∈ S ⊔ S')
    have hy0 : ∀ z ∈ S', p z = 0 := fun z hz => by
      simp [p, Submodule.projectionOnto_apply_right hc ⟨z, hz⟩]
    simp [hp.map_id _ hx, hp.map_id _ (hSσ A x hx), hy0 y hy, hy0 _ (hS' A y hy)]
  -- its stabiliser has finite index
  let H : Subgroup G :=
    { carrier := {g | R g * p = p * R g}
      one_mem' := by simp
      mul_mem' := fun {g h} (hg : R g * p = p * R g) (hh : R h * p = p * R h) => by
        change R (g * h) * p = p * R (g * h)
        rw [map_mul, mul_assoc, hh, ← mul_assoc, hg, mul_assoc]
      inv_mem' := fun {g} (hg : R g * p = p * R g) => by
        change R g⁻¹ * p = p * R g⁻¹
        have e1 : R g⁻¹ * R g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        have e2 : R g * R g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        calc R g⁻¹ * p = R g⁻¹ * p * (R g * R g⁻¹) := by rw [e2, mul_one]
          _ = R g⁻¹ * (R g * p) * R g⁻¹ := by rw [hg]; simp only [mul_assoc]
          _ = p * R g⁻¹ := by rw [← mul_assoc (R g⁻¹), e1, one_mul] }
  let b := Module.Free.chooseBasis ℂ V
  have hF : ∀ i : Module.Free.ChooseBasisIndex ℂ V × Module.Free.ChooseBasisIndex ℂ V,
      ∃ F : regularFunctions n ℂ, ∀ g : G,
        (F : GL n ℂ → ℂ) g = b.coord i.1 ((R g * p - p * R g) (b i.2)) := by
    intro i
    obtain ⟨f, hf, hfR⟩ := hR (p (b i.2)) (b.coord i.1)
    obtain ⟨f', hf', hfR'⟩ := hR (b i.2) (b.coord i.1 ∘ₗ p)
    refine ⟨⟨f, hf⟩ - ⟨f', hf'⟩, fun g => ?_⟩
    simp only [AddSubgroupClass.coe_sub, Pi.sub_apply, LinearMap.sub_apply, map_sub,
      Module.End.mul_apply, ← hfR g, ← hfR' g, LinearMap.comp_apply]
  choose F hF using hF
  have := finite_quotient_of_forall_expUnit_mem hG.1 H F
    (fun g => by
      refine ⟨fun h i => ?_, fun h => sub_eq_zero.1 (b.ext fun j => b.ext_elem fun i => ?_)⟩
      · rw [hF, show R g * p - p * R g = 0 from sub_eq_zero.2 h, LinearMap.zero_apply, map_zero]
      · simpa [hF] using h (i, j))
    (fun X hX => by
      obtain ⟨γ, hγ⟩ := exists_oneParameter_of_isClosed_zariski hG.1 ⟨X, hX⟩
      have e : γ 1 = ⟨expUnit X, expUnit_mem_of_mem_lieAlgebra hG.1 hX⟩ :=
        Subtype.ext (Units.ext (by simp [hγ]))
      change R _ * p = p * R _
      rw [← e]
      exact (hσ.comp_oneParameter hσ p ⟨X, hX⟩ (hpσ _) γ hγ 1).symm)
  obtain ⟨q, hq, hqc⟩ := exists_isProj_commute_of_finite R hS hp H fun h hh => hh
  refine ⟨LinearMap.ker q, fun g v hv => ?_, hq.isCompl⟩
  rw [LinearMap.mem_ker] at hv ⊢
  rw [← Module.End.mul_apply, ← hqc, Module.End.mul_apply, hv, map_zero]

end LinearAlgebraicGroup

end
