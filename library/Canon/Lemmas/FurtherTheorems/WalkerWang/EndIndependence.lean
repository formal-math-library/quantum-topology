/-
Strings that start in different states are linearly independent.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.LaidIsometry
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathTensor

/-!
# Strings that start in different states are linearly independent

As laying a string is an isometry, the operators of strings along a path that start in different
states are linearly independent, and so are those of pairs of strings that start side by side and
end apart. This needs a configuration on which the strings can be laid: another string along the
first path, on the empty configuration, makes one with any label on the first edge.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.linearIndependent_endOp`: strings along an open path.
* `FurtherNotions.BoundaryStrings.StringPath.linearIndependent_endOp_mul_layOp`,
  `FurtherNotions.BoundaryStrings.StringPath.linearIndependent_sum_F_smul`: pairs of strings.
-/

set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.PlaquetteCurves
  FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q} {C : StringPath K}
  {T : FusionTheory M} {B : T.Braiding} {b : {dir : E → D // Γ.IsBranching dir}} {s : M}

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The labels that a junction shows at the start of a path along the edge. -/
theorem labels_start (hb : b.1 (Γ.edge C.start.1) ≠ C.start.1) (ψ : Σ a b c, T.V a b c) :
    T.stringLabel Γ b (C.start.1, K.sideOfEnd b C.start) ψ = ψ.1 ∧
      T.innerLabel Γ b (C.start.1, K.sideOfEnd b C.start) ψ = ψ.2.1 ∧
      T.outerLabel Γ b (C.start.1, K.sideOfEnd b C.start) ψ = ψ.2.2.1 := by
  simp [sideOfEnd, stringLabel, innerLabel, outerLabel, C.ends_mid.1, hb]

/-- **Laying a string from an edge along the path is an isometry** for the junctions on this
edge. -/
theorem sum_inner_endOp (hC : C.stop ≠ C.start) (hb : b.1 (Γ.edge C.start.1) ≠ C.start.1)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : ∀ w ∈ C.vertices, T.IsAdmissibleAt Γ b.1 c w)
    {ψ : Σ x y, T.V s x y} (hψ : ψ.1 = T.dartLabel Γ c (b.1 (Γ.edge C.start.1)))
    (ψ₂ : Σ x y, T.V s x y) (v : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    ∑ κ, Inner.inner ℂ (C.endOp T B b s κ ψ (EuclideanSpace.single c 1))
      (C.endOp T B b s κ ψ₂ v) = if ψ = ψ₂ then v c else 0 := by
  obtain ⟨h₁, h₂, -⟩ := labels_start (C := C) (T := T) hb ⟨s, ψ⟩
  refine (sum_junction (f := fun κ => Inner.inner ℂ (C.layOp T B b s κ ⟨s, ψ⟩
    (EuclideanSpace.single c 1)) (C.layOp T B b s κ ⟨s, ψ₂⟩ v)) fun κ hκ => ?_).trans
      ((sum_inner_layOp hC hc h₁ (h₂.trans hψ) ⟨s, ψ₂⟩ v).trans
        (if_congr sigma_mk_injective.eq_iff rfl rfl))
  rw [layOp_eq_zero fun h => hκ h.1, zero_apply, inner_zero_left]

omit [DecidableEq E] [Fintype V] [Fintype E] in
/-- Off a path an admissible configuration stays admissible, except at the two ends. -/
theorem isAdmissibleAt_of_agreeOff {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} (h : C.AgreeOff b c' c)
    {w : V} (hw : w ∉ C.vertices) (hs : w ≠ C.source) (ht : w ≠ C.target)
    (hc : T.IsAdmissibleAt Γ b.1 c w) : T.IsAdmissibleAt Γ b.1 c' w := by
  rw [isAdmissibleAt_iff_exists_stateConfig b.2 K.trivalent] at hc ⊢
  rwa [show localConfig Γ b.1 c' w = localConfig Γ b.1 c w from
    Prod.ext (funext fun d => h.1 _ fun x => C.edge_ne (by rwa [d.2])
      (fun e => hs (by rw [← d.2, e, C.source_eq])) fun e => ht (by rw [← d.2, e, C.target_eq]))
      (h.2 w hw)]

/-- There is a configuration with the label `x` on the first edge of an open path that is admissible
at all vertices but the two at the ends. -/
theorem exists_label_start (B : T.Braiding) (hC : C.stop ≠ C.start)
    (hb : b.1 (Γ.edge C.start.1) ≠ C.start.1) (x : M) :
    ∃ c : (x : E ⊕ V) → T.SiteBasis Γ x, T.dartLabel Γ c (b.1 (Γ.edge C.start.1)) = x ∧
      ∀ w, w ≠ C.source → w ≠ C.target → T.IsAdmissibleAt Γ b.1 c w := by
  -- a string with the label `x` is laid on the configuration in which all labels are the unit
  obtain ⟨c, hc⟩ := exists_localConfig_eq (T := T) b.2 T.dual_dual
    (fun v => stateConfig Γ b.1 v ⟨T.one, T.one, T.one, T.unitL T.one⟩) fun d => by
      simp [stateConfig, stateLabel]
  have hadm : ∀ w, T.IsAdmissibleAt Γ b.1 c w := fun w =>
    (isAdmissibleAt_iff_exists_stateConfig b.2 K.trivalent c w).2 ⟨_, hc w⟩
  have hone : T.dartLabel Γ c (b.1 (Γ.edge C.start.1)) = T.one :=
    (congrFun (congrArg Prod.fst (hc (Γ.vert C.start.1))) ⟨_, rfl⟩).trans
      (by simp [stateConfig, stateLabel])
  have hsum := sum_inner_endOp (B := B) hC hb (fun w _ => hadm w) (ψ := ⟨T.one, x, T.unitL x⟩)
    hone.symm ⟨T.one, x, T.unitL x⟩ (EuclideanSpace.single c 1)
  obtain ⟨ψ', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne (by simp))
  rw [PiLp.inner_apply] at h
  obtain ⟨c', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [RCLike.inner_apply'] at h
  obtain ⟨c₁, hc₁, hoff, hv, ⟨-, -, hx⟩, -⟩ := exists_of_layOp_apply_ne_zero hC
    (right_ne_zero_of_mul h)
  obtain rfl : c₁ = c := by_contra fun h => hc₁ (by simp [h])
  refine ⟨c', hx.symm.trans (labels_start hb _).2.2, fun w hs ht => ?_⟩
  by_cases hw : w ∈ C.vertices
  · exact (hv w hw).1
  · exact isAdmissibleAt_of_agreeOff hoff hw hs ht (hadm w)

/-- Strings that start at one configuration in different states are linearly independent. -/
theorem linearIndependent_endOp_single (hC : C.stop ≠ C.start)
    (hb : b.1 (Γ.edge C.start.1) ≠ C.start.1) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ w ∈ C.vertices, T.IsAdmissibleAt Γ b.1 c w) (y : M) :
    LinearIndependent ℂ fun (j : T.V s (T.dartLabel Γ c (b.1 (Γ.edge C.start.1))) y) κ =>
      C.endOp T B b s κ ⟨_, y, j⟩ (EuclideanSpace.single c 1) := by
  refine Fintype.linearIndependent_iff.2 fun g hg j => ?_
  have h : ∀ j', ∑ κ, Inner.inner ℂ
      (C.endOp T B b s κ ⟨_, y, j⟩ (EuclideanSpace.single c 1))
      (C.endOp T B b s κ ⟨_, y, j'⟩ (EuclideanSpace.single c 1)) = if j = j' then 1 else 0 := by
    intro j'
    rw [sum_inner_endOp hC hb hc rfl]
    simp
  have hsum : ∑ j', g j' * (if j = j' then 1 else 0) = (0 : ℂ) := by
    simp only [← h, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun κ _ => ?_
    simp only [← inner_smul_right, ← inner_sum]
    have hκ := congrFun hg κ
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hκ
    rw [hκ, inner_zero_right]
  simpa using hsum

/-- **Strings that start in different states are linearly independent.** -/
theorem linearIndependent_endOp (hC : C.stop ≠ C.start) (hb : b.1 (Γ.edge C.start.1) ≠ C.start.1)
    (s x y : M) :
    LinearIndependent ℂ fun (j : T.V s x y) κ => C.endOp T B b s κ ⟨x, y, j⟩ := by
  obtain ⟨c, rfl, hc⟩ := exists_label_start B hC hb x
  have hc : ∀ w ∈ C.vertices, T.IsAdmissibleAt Γ b.1 c w := fun w hw => by
    obtain ⟨h₁, h₂⟩ := ends_notMem_vertices hC
    exact hc w (fun h => h₁ (by rwa [← C.source_eq, ← h])) fun h => h₂ (by rwa [← C.target_eq, ← h])
  exact (linearIndependent_endOp_single (B := B) hC hb hc y).of_comp
    (LinearMap.compLeft (ContinuousLinearMap.apply ℂ _ (EuclideanSpace.single c 1)).toLinearMap _)

/-- **Two strings that start side by side in different states are linearly independent.** -/
theorem linearIndependent_endOp_mul_layOp {C' : StringPath K} (hC : C.stop ≠ C.start)
    (hC' : C'.stop ≠ C'.start) (hd : C'.start.1 = C.start.1) (ht : C.target ∉ C'.vertices)
    (hb : b.1 (Γ.edge C.start.1) ≠ C.start.1) (t s x u : M) :
    LinearIndependent ℂ fun (r : Σ y, T.V t y u × T.V s x y) κ ι =>
      C'.endOp T B b t κ ⟨r.1, u, r.2.1⟩ * C.endOp T B b s ι ⟨x, r.1, r.2.2⟩ := by
  obtain ⟨c, rfl, hc⟩ := exists_label_start B hC hb x
  obtain ⟨h₁, h₂⟩ := ends_notMem_vertices hC
  refine Fintype.linearIndependent_iff.2 fun g hg ⟨y, k, j⟩ => ?_
  refine Fintype.linearIndependent_iff.1 (linearIndependent_endOp_single (B := B) hC hb
    (fun w hw => hc w (fun h => h₁ (by rwa [← C.source_eq, ← h]))
      fun h => h₂ (by rwa [← C.target_eq, ← h])) y) (fun j => g ⟨y, k, j⟩)
    (funext fun ι => PiLp.ext fun c₁ => by_contra fun hne => ?_) j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    WithLp.ofLp_zero, smul_eq_mul] at hne
  obtain ⟨j', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨c₂, hc₂, hoff, hv, ⟨-, -, hy⟩, -⟩ := exists_of_layOp_apply_ne_zero hC
    (right_ne_zero_of_mul h)
  obtain rfl : c₂ = c := by_contra fun h => hc₂ (by simp [h])
  -- the second string can be laid after the first
  have hadm : ∀ w ∈ C'.vertices, T.IsAdmissibleAt Γ b.1 c₁ w := fun w hw => by
    by_cases hw' : w ∈ C.vertices
    · exact (hv w hw').1
    have hs : w ≠ C.source := fun h => (ends_notMem_vertices hC').1 (by
      rwa [hd, ← C.source_eq, ← h])
    have ht : w ≠ C.target := fun h => ht (h ▸ hw)
    exact isAdmissibleAt_of_agreeOff hoff hw' hs ht (hc w hs ht)
  have hy : y = T.dartLabel Γ c₁ (b.1 (Γ.edge C'.start.1)) := by
    rw [hd, ← hy, (labels_start hb _).2.2]
  have hsum : ∑ r : Σ y, T.V t y u × T.V s _ y, g r *
      (if (⟨y, u, k⟩ : Σ b c, T.V t b c) = ⟨r.1, u, r.2.1⟩ then
        C.endOp T B b s ι ⟨_, r.1, r.2.2⟩ (EuclideanSpace.single c₂ 1) c₁ else 0) = 0 := by
    simp only [← sum_inner_endOp (B := B) hC' (hd ▸ hb) hadm (ψ := ⟨y, u, k⟩) hy, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun κ _ => ?_
    simp only [← inner_smul_right, ← inner_sum]
    have h := congrArg (fun W => W (EuclideanSpace.single c₂ 1)) (congrFun (congrFun hg κ) ι)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, sum_apply, smul_apply,
      zero_apply] at h
    exact (congrArg (Inner.inner ℂ _) h).trans (inner_zero_right _)
  refine hne (Eq.trans ?_ hsum)
  rw [Fintype.sum_sigma, Finset.sum_eq_single y, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp
  · exact fun k' _ hk => Finset.sum_eq_zero fun j _ => by simp [hk.symm]
  · simp
  · exact fun y' _ hy => Finset.sum_eq_zero fun r _ => by simp [hy.symm]
  · simp

/-- Two strings that are joined in different states of one total charge where they start are
linearly independent. -/
theorem linearIndependent_sum_F_smul {C' : StringPath K} (hC : C.stop ≠ C.start)
    (hC' : C'.stop ≠ C'.start) (hd : C'.start.1 = C.start.1) (ht : C.target ∉ C'.vertices)
    (hb : b.1 (Γ.edge C.start.1) ≠ C.start.1) {t s p x u : M} (χ : T.V p x u) :
    LinearIndependent ℂ fun (ν : T.V t s p) κ ι => ∑ r : Σ y, T.V t y u × T.V s x y,
      T.F t s x u ⟨p, ν, χ⟩ r •
        (C'.endOp T B b t κ ⟨r.1, u, r.2.1⟩ * C.endOp T B b s ι ⟨x, r.1, r.2.2⟩) := by
  refine Fintype.linearIndependent_iff.2 fun g hg ν₀ => ?_
  have h := Fintype.linearIndependent_iff.1
    (linearIndependent_endOp_mul_layOp (B := B) hC hC' hd ht hb t s x u)
    (fun r => ∑ ν, g ν * T.F t s x u ⟨p, ν, χ⟩ r) (by
      funext κ ι
      refine Eq.trans ?_ (congrFun (congrFun hg κ) ι)
      simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm)
  calc g ν₀ = ∑ ν, g ν * ∑ r, T.F t s x u ⟨p, ν, χ⟩ r * star (T.F t s x u ⟨p, ν₀, χ⟩ r) := by
        simp only [T.F_mul_star]
        simp
    _ = ∑ r, (∑ ν, g ν * T.F t s x u ⟨p, ν, χ⟩ r) * star (T.F t s x u ⟨p, ν₀, χ⟩ r) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun r _ => by rw [h r, zero_mul]

end FurtherNotions.BoundaryStrings.StringPath
