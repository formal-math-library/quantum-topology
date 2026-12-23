/-
The first page of a cube of circle algebras with the action of the arcs.
-/
import Canon.Lemmas.Dowlin.CubePage

/-!
# The first page with the action of the arcs

`Dowlin.CircleCube.exists_chainMap` identifies the cycles of the vertices of a cube modulo the
marked variable with the reduced chains.  Here the identification is built with the
property needed for two marked points in place of the grading: a multiple of an arc becomes the
raising of the label of its circle.

## Main results

* `FloerLinks.Detection.exists_chainMap_point`: the identification.
-/

namespace FloerLinks.Detection

open MvPolynomial Function KhovanovB Diagram Dowlin

variable {D : PD} {ι : Type*} {V : D.State → Type*} [∀ s, AddCommGroup (V s)]
  [∀ s, Module (MvPolynomial ι ℚ) (V s)] [∀ s, Module ℚ (V s)]
  [∀ s, IsScalarTower ℚ (MvPolynomial ι ℚ) (V s)] (Q : CircleCube D ι V)

omit [∀ s, IsScalarTower ℚ (MvPolynomial ι ℚ) (V s)] in
/-- Scalars of the circle algebras with which the edges act on the generators. -/
theorem exists_scaled_rep :
    ∃ (rep : D.State → D.Crossing → MvPolynomial ι ℚ) (η : D.State → ℚ), (∀ s, η s ≠ 0) ∧
      (∀ s c, s c = false → Q.edge s (update s c true) (Q.gen s) -
        rep s c • Q.gen (update s c true) ∈ LinearMap.range (Q.diff (update s c true))) ∧
      ∀ r, circleChain Q.pt η (fun t => ∑ c, if t c = true then
        r (update t c false) * Q.toArcs (rep (update t c false) c) else 0) =
          reducedDifferential ℚ D Q.pt (circleChain Q.pt η r) := by
  classical
  have h₁ : ∀ s c, ∃ r : MvPolynomial ι ℚ, s c = false → r.IsHomogeneous
      (if D.circleOf s (D.edgeOf (c, 0)) = D.circleOf s (D.edgeOf (c, 2)) then 1 else 0) ∧
      Q.edge s (update s c true) (Q.gen s) - r • Q.gen (update s c true) ∈
        LinearMap.range (Q.diff (update s c true)) := fun s c => by
    by_cases hc : s c = false
    · obtain ⟨r, hr⟩ := Q.exists_rep s c hc
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose rep hrep using h₁
  -- two steps along a square
  have htwo : ∀ s c c', s c = false → update s c true c' = false →
      Q.edge (update s c true) (update (update s c true) c' true)
          (Q.edge s (update s c true) (Q.gen s)) -
        (rep s c * rep (update s c true) c') • Q.gen (update (update s c true) c' true) ∈
      LinearMap.range (Q.diff (update (update s c true) c' true)) := fun s c c' hc hc' => by
    have e₁ := Q.edge_mem_range hc' (hrep s c hc).2
    have e₂ := Submodule.smul_mem _ (rep s c) (hrep _ _ hc').2
    rw [map_sub, map_smul] at e₁
    rw [smul_sub, ← mul_smul] at e₂
    simpa using add_mem e₁ e₂
  obtain ⟨η, hη, hd⟩ := exists_scale_circleChain (fun s c => Q.toArcs (rep s c))
    (fun s c hc => (Q.toArcs_isHomogeneous _ _ (hrep s c hc).1).rename_isHomogeneous)
    (fun s c hc r hr => by
      obtain ⟨a, rfl⟩ := Q.toArcs_surjective r
      have e := sub_mem (Q.edge_mem_range hc ((Q.smul_gen_mem_range_iff s a).2 hr))
        (Submodule.smul_mem _ a (hrep s c hc).2)
      rw [map_smul, smul_sub, sub_sub_cancel, ← mul_smul] at e
      rw [← map_mul Q.toArcs]
      exact (Q.smul_gen_mem_range_iff _ _).1 e)
    (fun s c c' hne hc hc' => by
      have e₁ := htwo s c c' hc (by rw [update_of_ne hne.symm]; exact hc')
      have e₂ := htwo s c' c hc' (by rw [update_of_ne hne]; exact hc)
      rw [update_comm hne.symm] at e₂
      rw [← map_mul Q.toArcs, ← map_mul Q.toArcs, ← map_add Q.toArcs,
        ← Q.smul_gen_mem_range_iff, add_smul]
      convert sub_mem (Q.edge_edge s c c' hne hc hc' _ (Q.diff_gen s)) (add_mem e₁ e₂) using 1
      abel)
    Q.base
    (fun s c hc hlater h0 => Q.edge_gen_notMem s c hc hlater (by
      simpa using add_mem (hrep s c hc).2 ((Q.smul_gen_mem_range_iff _ _).2 h0)))
    Q.pt
  exact ⟨rep, η, hη, fun s c hc => (hrep s c hc).2, hd⟩

/-- **The first page with the action of the arcs.**  Linear maps from the cycles of the vertices
modulo the marked variable onto the reduced chains at these states, killing exactly the boundaries
and marked multiples, carry the edges to the reduced differential and a multiple of an arc to the
raising of the label of its circle. -/
theorem exists_chainMap_point :
    ∃ Ψ : ∀ s : D.State, ((Q.markedRange s).comap (Q.diff s)).restrictScalars ℚ →ₗ[ℚ]
        (ReducedState D Q.pt → ℚ),
      (∀ s v x, Ψ s v x ≠ 0 → x.1.state = s) ∧
      (∀ s f, (∀ x, f x ≠ 0 → x.1.state = s) → ∃ v, Ψ s v = f) ∧
      (∀ s v, Ψ s v = 0 ↔ v.1 ∈ LinearMap.range (Q.diff s) ⊔ Q.markedRange s) ∧
      (∀ s v (w : ∀ c : D.Crossing, ((Q.markedRange (update s c true)).comap
            (Q.diff (update s c true))).restrictScalars ℚ),
        (∀ c, s c = false → (w c).1 = Q.edge s (update s c true) v.1) →
          reducedDifferential ℚ D Q.pt (Ψ s v) =
            ∑ c, if s c = false then Ψ (update s c true) (w c) else 0) ∧
      ∀ (t : MvPolynomial ι ℚ) (e : ℚ) (q : D.Edge), Q.toArcs t = MvPolynomial.C e * X q →
        ∀ s v w, w.1 = t • v.1 → ∀ x,
          (x.1.label (D.circleOf x.1.state q) = false → Ψ s w x = 0) ∧
          ∀ y : ReducedState D Q.pt, x.1.label (D.circleOf x.1.state q) = true →
            y.1 = ⟨x.1.state, update x.1.label (D.circleOf x.1.state q) false⟩ →
              Ψ s w x = e * Ψ s v y := by
  classical
  obtain ⟨rep, η, hη, hrep, hd⟩ := exists_scaled_rep Q
  -- the chain of a multiple of the generator
  let G : ∀ s : D.State, MvPolynomial ι ℚ →ₗ[ℚ] (ReducedState D Q.pt → ℚ) := fun s =>
    circleChain Q.pt η ∘ₗ LinearMap.single ℚ (fun _ : D.State => MvPolynomial D.Edge ℚ) s ∘ₗ
      Q.toArcs.toLinearMap
  have hG : ∀ s r, G s r = circleChain Q.pt η (Pi.single s (Q.toArcs r)) := fun s r => rfl
  have hGx : ∀ s r x, G s r x = η x.1.state * coeff (labelExp x.1.label)
      (rename (D.circleOf x.1.state)
        ((Pi.single s (Q.toArcs r) : D.State → MvPolynomial D.Edge ℚ) x.1.state)) :=
    fun s r x => rfl
  have hoff : ∀ s r x, x.1.state ≠ s → G s r x = 0 := fun s r x hx => by
    rw [hGx, Pi.single_eq_of_ne hx, map_zero, coeff_zero, mul_zero]
  have hzero : ∀ s r, G s r = 0 ↔
      r • Q.gen s ∈ LinearMap.range (Q.diff s) ⊔ Q.markedRange s := fun s r => by
    rw [hG, circleChain_eq_zero_iff _ hη, Q.smul_gen_mem_iff]
    constructor
    · intro h
      simpa using h s
    · intro h t
      rcases eq_or_ne t s with rfl | ht
      · simpa using h
      · simp [Pi.single_eq_of_ne ht]
  let Cy := fun s => ((Q.markedRange s).comap (Q.diff s)).restrictScalars ℚ
  choose R hR using fun (s : D.State) (v : Cy s) => Q.exists_smul_sub_mem v.2
  have hval : ∀ s (v : Cy s) r,
      v.1 - r • Q.gen s ∈ LinearMap.range (Q.diff s) ⊔ Q.markedRange s → G s (R s v) = G s r :=
    fun s v r h => sub_eq_zero.1 <| by
      rw [← map_sub, hzero, sub_smul]
      simpa using sub_mem h (hR s v)
  let Ψ : ∀ s, Cy s →ₗ[ℚ] (ReducedState D Q.pt → ℚ) := fun s =>
    { toFun := fun v => G s (R s v)
      map_add' := fun v w => by
        rw [← map_add]
        refine hval s _ _ ?_
        convert add_mem (hR s v) (hR s w) using 1
        rw [Submodule.coe_add, add_smul]
        abel
      map_smul' := fun a v => by
        rw [RingHom.id_apply, ← map_smul]
        refine hval s _ _ ?_
        rw [Submodule.coe_smul, smul_assoc, ← smul_sub, ← algebraMap_smul (MvPolynomial ι ℚ) a]
        exact Submodule.smul_mem _ _ (hR s v) }
  refine ⟨Ψ, fun s v x h => by_contra fun hx => h (hoff s _ x hx), fun s f hf => ?_,
    fun s v => ?_, fun s v w hw => ?_, fun t e q ht s v w hw x => ?_⟩
  · obtain ⟨r, hr⟩ := circleChain_surjective Q.pt hη f
    obtain ⟨a, ha⟩ := Q.toArcs_surjective (r s)
    let v : Cy s := ⟨a • Q.gen s, show Q.diff s (a • Q.gen s) ∈ Q.markedRange s by
      rw [map_smul, Q.diff_gen, smul_zero]; exact zero_mem _⟩
    refine ⟨v, (hval s v a (by simp [v])).trans (funext fun x => ?_)⟩
    by_cases hx : x.1.state = s
    · subst hx
      rw [hGx, Pi.single_eq_same, ha, ← hr]
      rfl
    · rw [hoff s a x hx, of_not_not fun h => hx (hf x h)]
  · refine (hzero s _).trans ⟨fun h => ?_, fun h => ?_⟩
    · simpa using add_mem (hR s v) h
    · simpa using sub_mem h (hR s v)
  · show reducedDifferential ℚ D Q.pt (G s (R s v)) = _
    rw [hG, ← hd]
    have hs : (fun u => ∑ c, if u c = true then
        (Pi.single s (Q.toArcs (R s v)) : D.State → MvPolynomial D.Edge ℚ) (update u c false) *
          Q.toArcs (rep (update u c false) c) else 0) =
        ∑ c, if s c = false then
          Pi.single (update s c true) (Q.toArcs (R s v * rep s c)) else 0 := funext fun u => by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : s c = false
      · rw [if_pos hc]
        by_cases hu : u = update s c true
        · subst hu
          rw [if_pos (update_self ..), Pi.single_eq_same, update_idem, ← hc, update_eq_self,
            Pi.single_eq_same, map_mul]
        · rw [Pi.single_eq_of_ne hu]
          split_ifs with huc
          · rw [Pi.single_eq_of_ne, zero_mul]
            intro h
            exact hu (by rw [← h, update_idem, ← huc, update_eq_self])
          · rfl
      · rw [if_neg hc, Pi.zero_apply]
        split_ifs with huc
        · rw [Pi.single_eq_of_ne, zero_mul]
          intro h
          exact hc (by rw [← h, update_self])
        · rfl
    rw [hs, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · refine ((hval _ (w c) _ ?_).trans (hG _ _)).symm
      rw [hw c hc, mul_smul]
      have h := add_mem (Q.edge_mem_sup hc (hR s v))
        (Submodule.smul_mem _ (R s v) (Submodule.mem_sup_left (hrep s c hc)))
      rw [map_sub, map_smul, smul_sub] at h
      simpa using h
    · exact map_zero _
  · have h : Ψ s w = G s (t * R s v) := hval s w _ (by
      rw [hw, mul_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ (hR s v))
    have hs : (Pi.single s (MvPolynomial.C e * X q * Q.toArcs (R s v)) :
          D.State → MvPolynomial D.Edge ℚ) x.1.state = MvPolynomial.C e * (X q *
        (Pi.single s (Q.toArcs (R s v)) : D.State → MvPolynomial D.Edge ℚ) x.1.state) := by
      rcases eq_or_ne x.1.state s with hx | hx
      · subst hx; rw [Pi.single_eq_same, Pi.single_eq_same, mul_assoc]
      · rw [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hx, mul_zero, mul_zero]
    have hw' : Ψ s w x = η x.1.state * (e *
        if x.1.label (D.circleOf x.1.state q) = true then
          coeff (labelExp x.1.label - Finsupp.single (D.circleOf x.1.state q) 1)
            (rename (D.circleOf x.1.state) ((Pi.single s (Q.toArcs (R s v)) :
              D.State → MvPolynomial D.Edge ℚ) x.1.state))
        else 0) := by
      rw [h, hGx, map_mul, ht, hs]
      simp only [map_mul, rename_C, rename_X, coeff_C_mul, coeff_X_mul',
        Finsupp.mem_support_iff, labelExp_apply]
      cases x.1.label (D.circleOf x.1.state q) <;> simp
    refine ⟨fun hx => by rw [hw', if_neg (by simp [hx]), mul_zero, mul_zero],
      fun ⟨⟨u, ℓ⟩, hℓ⟩ hx hy => ?_⟩
    cases hy
    rw [hw', if_pos hx, mul_left_comm]
    show e * (_ * _) = e * (η x.1.state * coeff _ _)
    congr 3
    ext C
    rcases eq_or_ne C (D.circleOf x.1.state q) with rfl | hC
    · simp [hx]
    · simp [hC]

end FloerLinks.Detection
