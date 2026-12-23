import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.LoopAdmissible
import Canon.Lemmas.LatticeConjectures.Modular.StateSum
import Canon.Lemmas.LatticeConjectures.Skein.FixedQuotient

/-!
# The Walker–Wang ground space as a quotient

If on admissible configurations the loops of a plaquette fuse by the fusion rules and those of
different plaquettes commute, the ground space is the quotient of the
configuration space by the configurations that are not admissible and by the relations that
replace a loop with label `s` round a plaquette by the number `d_s`.

## Main results

* `LatticeConjectures.Skein.groundRelations`: these relations.
* `LatticeConjectures.Skein.nonempty_groundSpace_equiv_quotient`: the quotient by them is the
  ground space.
-/

namespace LatticeConjectures.Skein

open FusionTheory LinearMap Modular

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) (T : FusionTheory M)
  (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- The relations of the ground space: configurations that are not admissible at a vertex, and
the differences of a loop with label `s` round a plaquette and the number `d_s`. -/
noncomputable def groundRelations :
    Submodule ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :=
  (⨆ v, range (1 - (T.vertexProj Γ b v).toLinearMap)) ⊔
    ⨆ p, ⨆ s, range ((L.loopOp T B b p s).toLinearMap - (T.qdim s : ℂ) • 1)

/-- The weights of a plaquette operator, paired with the quantum dimensions, add up to one. -/
theorem sum_weight_mul_qdim :
    ∑ s, ((∑ t : M, T.qdim t * T.qdim t : ℝ) : ℂ)⁻¹ * (T.qdim s : ℂ) * (T.qdim s : ℂ) = 1 := by
  have hpos : 0 < ∑ t : M, T.qdim t * T.qdim t :=
    Finset.sum_pos (fun t _ => mul_pos (T.qdim_pos t) (T.qdim_pos t)) ⟨T.one, Finset.mem_univ _⟩
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast
  exact inv_mul_cancel₀ (by exact_mod_cast hpos.ne')

/-- If the loops of a plaquette fuse by the fusion rules on admissible configurations, a loop in
front of its plaquette operator is the number `d_s` there. -/
theorem plaquetteOp_mul_loopOp_mul (p : P) (s : M)
    (hfuse : ∀ s t, (L.loopOp T B b p s).toLinearMap * (L.loopOp T B b p t).toLinearMap *
      admissibleProjection T b = (∑ u, (Fintype.card (T.V s t u) : ℂ) •
        (L.loopOp T B b p u).toLinearMap) * admissibleProjection T b) :
    (L.plaquetteOp T B b p).toLinearMap * (L.loopOp T B b p s).toLinearMap *
        admissibleProjection T b =
      (T.qdim s : ℂ) • ((L.plaquetteOp T B b p).toLinearMap * admissibleProjection T b) := by
  simp only [toLinearMap_plaquetteOp T b L B, Finset.sum_mul, smul_mul_assoc, hfuse,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_qdim_mul_card_V_first T s u)
  push_cast at h
  rw [Finset.sum_congr rfl fun t _ => mul_assoc _ _ _, ← Finset.mul_sum, h]
  ring

/-- The configurations that are not admissible somewhere span the kernel of the projection onto
admissible ones. -/
theorem iSup_range_one_sub_vertexProj :
    ⨆ v, range (1 - (T.vertexProj Γ b v).toLinearMap) = range (1 - admissibleProjection T b) := by
  have hA : ∀ v, IsIdempotentElem (T.vertexProj Γ b v).toLinearMap := fun v => by
    refine congrArg ContinuousLinearMap.toLinearMap
      (?_ : T.vertexProj Γ b v * T.vertexProj Γ b v = T.vertexProj Γ b v)
    rw [vertexProj, ← map_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    funext c
    split_ifs <;> simp
  have hAA : ∀ v w, Commute (T.vertexProj Γ b v).toLinearMap (T.vertexProj Γ b w).toLinearMap :=
    fun v w => congrArg ContinuousLinearMap.toLinearMap
      (((Matrix.commute_diagonal _ _).map (Matrix.toEuclideanCLM (𝕜 := ℂ))).eq)
  have hqA : ∀ v, admissibleProjection T b * (T.vertexProj Γ b v).toLinearMap =
      (T.vertexProj Γ b v).toLinearMap * admissibleProjection T b := fun v =>
    congrArg ContinuousLinearMap.toLinearMap
      (((Matrix.commute_diagonal _ _).map (Matrix.toEuclideanCLM (𝕜 := ℂ))).eq)
  have hfix : ∀ y v, T.vertexProj Γ b v (admissibleProjection T b y) =
      admissibleProjection T b y := fun y =>
    (admissibleProjection_apply_eq_iff T b _).1
      (LinearMap.congr_fun (admissibleProjection_mul_self T b) y)
  have hle : ⨆ v, range (1 - (T.vertexProj Γ b v).toLinearMap) ≤
      ker (admissibleProjection T b) := by
    refine iSup_le fun v => ?_
    rintro _ ⟨y, rfl⟩
    rw [mem_ker, LinearMap.sub_apply, Module.End.one_apply, map_sub, sub_eq_zero,
      ← Module.End.mul_apply, hqA, Module.End.mul_apply, ContinuousLinearMap.coe_coe, hfix]
  refine le_antisymm (hle.trans fun x hx => ⟨x, by simp [mem_ker.1 hx]⟩) ?_
  rintro _ ⟨x, rfl⟩
  have hcompl := isCompl_iInf_ker_iSup_range hA hAA
  obtain ⟨f, hf, r, hr, hfr⟩ := Submodule.mem_sup.1
    (hcompl.sup_eq_top.ge (Submodule.mem_top (x := (1 - admissibleProjection T b) x)))
  have hqf : admissibleProjection T b f = f := (admissibleProjection_apply_eq_iff T b f).2
    fun v => sub_eq_zero.1 (mem_ker.1 ((Submodule.mem_iInf _).1 hf v))
  have h0 : admissibleProjection T b ((1 - admissibleProjection T b) x) = 0 := by
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, sub_eq_zero, ← Module.End.mul_apply,
      admissibleProjection_mul_self]
  rw [← hfr, map_add, hqf, mem_ker.1 (hle hr), add_zero] at h0
  rwa [← hfr, h0, zero_add]

/-- If on admissible configurations the loops of one plaquette fuse by the fusion rules, those of
different plaquettes commute, and loops commute with the vertex projections, then the ground space
is the quotient by the ground relations. -/
theorem nonempty_groundSpace_equiv_quotient [Finite P]
    (hfuse : ∀ p s t, (L.loopOp T B b p s).toLinearMap * (L.loopOp T B b p t).toLinearMap *
      admissibleProjection T b = (∑ u, (Fintype.card (T.V s t u) : ℂ) •
        (L.loopOp T B b p u).toLinearMap) * admissibleProjection T b)
    (hcomm : ∀ p q, p ≠ q → ∀ s t,
      (L.loopOp T B b p s).toLinearMap * (L.loopOp T B b q t).toLinearMap *
          admissibleProjection T b =
        (L.loopOp T B b q t).toLinearMap * (L.loopOp T B b p s).toLinearMap *
          admissibleProjection T b) :
    Nonempty (L.groundSpace T B b ≃ₗ[ℂ]
      (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b)) := by
  classical
  have := Fintype.ofFinite P
  set q := admissibleProjection T b with hq
  let X : P → M → Module.End ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :=
    fun p s => (L.loopOp T B b p s).toLinearMap
  let Bp : P → Module.End ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :=
    fun p => (L.plaquetteOp T B b p).toLinearMap
  have hqq : q * q = q := admissibleProjection_mul_self T b
  have hXA : ∀ p s v, Commute (T.vertexProj Γ b v) (L.loopOp T B b p s) := fun p s v =>
    PlaquetteCurves.commute_vertexProj_loopOp L.trivalent v p s
  have hqX : ∀ p s, q * X p s * q = X p s * q := fun p s =>
    admissibleProjection_mul_mul (hXA p s)
  have hqB : ∀ p, q * Bp p * q = Bp p * q := fun p => by
    simp only [Bp, toLinearMap_plaquetteOp T b L B, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
    exact Finset.sum_congr rfl fun s _ => by rw [hqX p s]
  have hBB : ∀ p r, Bp p * q * (Bp r * q) = Bp p * Bp r * q := fun p r => by
    rw [mul_assoc, ← mul_assoc q, hqB, ← mul_assoc]
  let Q : Option P → Module.End ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :=
    fun i => i.elim q fun p => Bp p * q
  have hQ : ∀ i, IsIdempotentElem (Q i) := by
    rintro (_ | p)
    · exact hqq
    · exact (hBB p p).trans (plaquetteOp_mul_self_mul T b L B p (hfuse p))
  have hc : ∀ i j, Commute (Q i) (Q j) := by
    rintro (_ | p) (_ | r)
    · exact Commute.refl _
    · change q * (Bp r * q) = Bp r * q * q
      rw [← mul_assoc, hqB, mul_assoc, hqq]
    · change Bp p * q * q = q * (Bp p * q)
      rw [← mul_assoc q, hqB, mul_assoc, hqq]
    · change Bp p * q * (Bp r * q) = Bp r * q * (Bp p * q)
      rcases eq_or_ne p r with rfl | hne
      · rfl
      rw [hBB, hBB]
      exact plaquetteOp_mul_comm_mul T b L B p r (hcomm p r hne)
  have hG : L.groundSpace T B b = ⨅ i, ker (Q i - 1) := by
    ext w
    simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf, mem_ker,
      LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, Option.forall, Q, Option.elim,
      ContinuousLinearMap.coe_coe, Module.End.mul_apply, Bp, hq,
      ← admissibleProjection_apply_eq_iff]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, fun p => by rw [h₁]; exact h₂ p⟩,
      fun ⟨h₁, h₂⟩ => ⟨h₁, fun p => by simpa [h₁] using h₂ p⟩⟩
  have hR : ⨆ i, range (1 - Q i) = groundRelations L T B b := by
    have hq' : range (1 - q) ≤ groundRelations L T B b :=
      (iSup_range_one_sub_vertexProj T b).ge.trans le_sup_left
    rw [iSup_option]
    refine le_antisymm (sup_le hq' (iSup_le fun p => ?_)) (sup_le ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      have h1 := sum_weight_mul_qdim T
      set w : M → ℂ := fun s => ((∑ t : M, T.qdim t * T.qdim t : ℝ) : ℂ)⁻¹ * (T.qdim s : ℂ)
      have h : (1 - Q (some p)) x = (1 - q) x -
          ∑ s, w s • (X p s - (T.qdim s : ℂ) • 1) (q x) := by
        simp only [Q, Option.elim, Bp, X, toLinearMap_plaquetteOp T b L B, LinearMap.sub_apply,
          Module.End.one_apply, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, w, h1, one_smul]
        abel
      rw [h]
      exact Submodule.sub_mem _ (hq' ⟨x, rfl⟩) (Submodule.sum_mem _ fun s _ =>
        Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem p
          (Submodule.mem_iSup_of_mem s ⟨q x, rfl⟩))))
    · exact (iSup_range_one_sub_vertexProj T b).le.trans le_sup_left
    · refine iSup_le fun p => iSup_le fun s => ?_
      have hd : Q (some p) * ((X p s - (T.qdim s : ℂ) • 1) * q) = 0 := by
        have h := plaquetteOp_mul_loopOp_mul L T B b p s (hfuse p)
        rw [show Q (some p) = Bp p * q from rfl, sub_mul, smul_mul_assoc, one_mul, mul_sub,
          mul_smul_comm, mul_assoc, ← mul_assoc q, hqX, ← mul_assoc, h, mul_assoc (Bp p), hqq,
          sub_self]
      have hkeep : ∀ y, X p s ((1 - q) y) ∈ range (1 - q) := fun y => by
        have hle : ⨆ v, range (1 - (T.vertexProj Γ b v).toLinearMap) ≤
            (⨆ v, range (1 - (T.vertexProj Γ b v).toLinearMap)).comap (X p s) := by
          refine iSup_le fun v => ?_
          rintro _ ⟨z, rfl⟩
          refine Submodule.mem_iSup_of_mem v ⟨X p s z, ?_⟩
          simp only [X, LinearMap.sub_apply, Module.End.one_apply, ContinuousLinearMap.coe_coe,
            map_sub]
          exact congrArg (_ - ·) (DFunLike.congr_fun (hXA p s v).eq z)
        exact (iSup_range_one_sub_vertexProj T b).le
          (hle ((iSup_range_one_sub_vertexProj T b).ge ⟨y, rfl⟩))
      rintro _ ⟨x, rfl⟩
      rw [← add_sub_cancel (q x) x, map_add, ← show (1 - q) x = x - q x by simp]
      refine add_mem (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem p ?_))
        (Submodule.mem_sup_left ?_)
      · refine ⟨(X p s - (T.qdim s : ℂ) • 1) (q x), ?_⟩
        rw [LinearMap.sub_apply, Module.End.one_apply]
        exact (sub_eq_self.2 (LinearMap.congr_fun hd x))
      · exact sub_mem (hkeep x) (Submodule.smul_mem _ _ ⟨x, rfl⟩)
  exact ⟨(LinearEquiv.ofEq _ _ hG).trans ((fixedEquivQuotient hQ hc).trans
    (Submodule.quotEquivOfEq _ _ hR))⟩

end LatticeConjectures.Skein
