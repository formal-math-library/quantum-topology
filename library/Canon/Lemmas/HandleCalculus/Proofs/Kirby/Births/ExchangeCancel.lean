/-
Cancelling a tube between two exchanges.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Exchange

/-!
# A tube shared by two exchanges cancels

Let `ψ` exchange two tubes `β` and `α` of `M` for `β'` and `α'` in `N`, and `φ` exchange tubes `τ`,
apart from `β`, and `α` for tubes `σ` and `γ` in `P`.  Reading `α'` as `γ` and everything else
backwards through `ψ` and then through `φ` is an exchange of the images of `τ` and of `β'` for `σ`
and the image of `β`: the surgery on `α` is undone and done again.

## Main results

* `Canon.IsSurgeryExchange.exists_cancel`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Type*}
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  {k : ℕ} {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {o'' : ManifoldOrientation (𝓡 3) P} {ψ : M → N} {φ : M → P}
  {β α : ℝ × ℂ → M} {β' α' : ℝ × ℂ → N} {γ : ℝ × ℂ → P}
  {τ : Fin k → ℝ × ℂ → M} {σ : Fin k → ℝ × ℂ → P}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The cores of tubes with one more. -/
theorem _root_.HandleCalculus.mem_tubeCores_append_one {x : M} :
    x ∈ tubeCores (Fin.append τ fun _ : Fin 1 => α) ↔
      x ∈ tubeCores τ ∨ ∃ t, α (t, 0) = x := by
  rw [tubeCores_append]
  simp [tubeCores]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The cores of two tubes. -/
theorem _root_.HandleCalculus.mem_tubeCores_pair {x : M} :
    x ∈ tubeCores ![β, α] ↔ (∃ t, β (t, 0) = x) ∨ ∃ t, α (t, 0) = x := by
  simp [tubeCores, Fin.exists_fin_two]

/-- **A shared tube cancels** between two exchanges. -/
theorem IsSurgeryExchange.exists_cancel [Nonempty M] [T2Space M]
    (s : IsSurgeryExchange o o' ![β, α] ![β', α'] ψ)
    (g : IsSurgeryExchange o o'' (Fin.append τ fun _ : Fin 1 => α)
      (Fin.append σ fun _ : Fin 1 => γ) φ)
    (hd : ∀ i p q, τ i p ≠ β q) :
    ∃ χ : N → P, IsSurgeryExchange o' o'' (Fin.append (fun i => ψ ∘ τ i) fun _ : Fin 1 => β')
      (Fin.append σ fun _ : Fin 1 => φ ∘ β) χ ∧
      ∀ x ∉ tubeCores ![β, α], χ (ψ x) = φ x := by
  classical
  have hsI : IsTubeSystem ![β, α] := s.source_tubes
  have htI : IsTubeSystem ![β', α'] := s.target_tubes
  have hgI := g.source_tubes
  have hgT := g.target_tubes
  set f := invFunOn ψ (tubeCores ![β, α])ᶜ
  -- points of the tubes off the cores
  have hβα : ∀ p q, β p ≠ α q := fun p q e => by
    simpa using (hsI.eq_imp 0 1 p q e).1
  have hβα' : ∀ p q, β' p ≠ α' q := fun p q e => by
    simpa using (htI.eq_imp 0 1 p q e).1
  have hτα : ∀ i p q, τ i p ≠ α q := fun i p q e => by
    have := (hgI.eq_imp (Fin.castAdd 1 i) (Fin.natAdd k 0) p q (by simpa using e)).1
    exact absurd (congrArg Fin.val this) (by simp; omega)
  have hσγ : ∀ i p q, σ i p ≠ γ q := fun i p q e => by
    have := (hgT.eq_imp (Fin.castAdd 1 i) (Fin.natAdd k 0) p q (by simpa using e)).1
    exact absurd (congrArg Fin.val this) (by simp; omega)
  have hτs : ∀ i p, τ i p ∉ tubeCores ![β, α] := fun i p hm => by
    rcases HandleCalculus.mem_tubeCores_pair.1 hm with ⟨t, e⟩ | ⟨t, e⟩
    exacts [hd i p _ e.symm, hτα i p _ e.symm]
  have hβg : ∀ p, β p ∉ tubeCores (Fin.append τ fun _ : Fin 1 => α) := fun p hm => by
    rcases HandleCalculus.mem_tubeCores_append_one.1 hm with hm | ⟨t, e⟩
    · obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
      exact hd i _ p e
    · exact hβα p _ e.symm
  -- the map
  have hγ : ∀ p q, α' p = α' q → γ p = γ q := fun p q e => by
    obtain ⟨-, h2, h3⟩ := htI.eq_imp 1 1 p q (by simpa using e)
    simpa using hgT.congr_apply (i := Fin.natAdd k (0 : Fin 1)) (j := Fin.natAdd k (0 : Fin 1))
      ⟨rfl, h2, h3⟩
  let χ : N → P := fun y => if h : ∃ p, α' p = y then γ h.choose else φ (f y)
  have hχα : ∀ p, χ (α' p) = γ p := fun p => by
    have h : ∃ q, α' q = α' p := ⟨p, rfl⟩
    simp only [χ, dif_pos h]
    exact hγ _ _ h.choose_spec
  have hχf : ∀ y ∉ tubeCores ![β', α'], χ y = φ (f y) := fun y hy => by
    by_cases h : ∃ p, α' p = y
    · obtain ⟨p, rfl⟩ := h
      have hp : p.2 ≠ 0 := fun hp => hy (HandleCalculus.mem_tubeCores_pair.2
        (.inr ⟨p.1, congrArg α' (Prod.ext rfl hp.symm)⟩))
      obtain ⟨r, u, hr, e⟩ := exists_eq_mul_unitPoint hp
      have e1 : γ p = φ (α (u, r * unitPoint p.1)) := by
        have := g.exchange (Fin.natAdd k (0 : Fin 1)) p.1 u r hr
        simp only [Fin.append_right] at this
        rw [← this, ← e]
      have e2 : α' p = ψ (α (u, r * unitPoint p.1)) := by
        have := s.exchange 1 p.1 u r hr
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
        rw [← this, ← e]
      rw [hχα, e1, e2]
      refine congrArg φ (s.injOn.leftInvOn_invFunOn fun hm => ?_).symm
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
        ((hsI.mem_tubeCores_iff (i := 1) (p := (u, r * unitPoint p.1))).1 (by simpa using hm))
    · simp only [χ, dif_neg h]
  have hχψ : ∀ x ∉ tubeCores ![β, α], χ (ψ x) = φ x := fun x hx =>
    (hχf _ (s.notMem_tubeCores hx)).trans (congrArg φ (s.injOn.leftInvOn_invFunOn hx))
  -- the new systems
  have hsrc : IsTubeSystem (Fin.append (fun i => ψ ∘ τ i) fun _ : Fin 1 => β') := by
    refine ((IsTubeSystem.comp (τ := τ) ?_ (U := (tubeCores ![β, α])ᶜ) hτs
      s.isLocalDiffeomorphAt s.injOn)).append ?_ fun i _ => disjoint_left.2 ?_
    · exact ⟨fun i => by simpa using hgI.isLocalDiffeomorph (Fin.castAdd 1 i),
        fun i t z => by simpa using hgI.periodic (Fin.castAdd 1 i) t z, fun i j p q e => by
          obtain ⟨h1, h2⟩ := hgI.eq_imp (Fin.castAdd 1 i) (Fin.castAdd 1 j) p q (by simpa using e)
          exact ⟨Fin.castAdd_injective _ _ h1, h2⟩⟩
    · exact ⟨fun _ => htI.isLocalDiffeomorph 0, fun _ => htI.periodic 0, fun _ _ p q e =>
        ⟨Subsingleton.elim _ _, (htI.eq_imp 0 0 p q e).2⟩⟩
    · rintro _ ⟨p, rfl⟩ ⟨q, e⟩
      have hm := s.notMem_tubeCores (hτs i p)
      rw [show ψ (τ i p) = β' q from e.symm] at hm
      obtain ⟨q', hq', e'⟩ := s.exists_eq 0 (p := q)
        fun hq => hm (HandleCalculus.mem_tubeCores_pair.2 (.inl ⟨q.1, congrArg β' (Prod.ext rfl
            hq.symm)⟩))
      refine hd i p q' (s.injOn (hτs i p) (fun hm' => hq' ?_) (e.symm.trans e'))
      exact (hsI.mem_tubeCores_iff (i := 0)).1 hm'
  have htgt : IsTubeSystem (Fin.append σ fun _ : Fin 1 => φ ∘ β) := by
    refine IsTubeSystem.append ?_ ?_ fun i _ => disjoint_left.2 ?_
    · exact ⟨fun i => by simpa using hgT.isLocalDiffeomorph (Fin.castAdd 1 i),
        fun i t z => by simpa using hgT.periodic (Fin.castAdd 1 i) t z, fun i j p q e => by
          obtain ⟨h1, h2⟩ := hgT.eq_imp (Fin.castAdd 1 i) (Fin.castAdd 1 j) p q (by simpa using e)
          exact ⟨Fin.castAdd_injective _ _ h1, h2⟩⟩
    · exact (IsTubeSystem.comp (τ := fun _ : Fin 1 => β)
        ⟨fun _ => hsI.isLocalDiffeomorph 0, fun _ => hsI.periodic 0, fun _ _ p q e =>
          ⟨Subsingleton.elim _ _, (hsI.eq_imp 0 0 p q e).2⟩⟩ (fun _ => hβg)
        g.isLocalDiffeomorphAt g.injOn)
    · rintro _ ⟨p, rfl⟩ ⟨q, e⟩
      have hm := g.notMem_tubeCores (hβg q)
      rw [show φ (β q) = σ i p from e] at hm
      obtain ⟨p', hp', e'⟩ := g.exists_eq (Fin.castAdd 1 i) (p := p) fun hp => hm <|
        HandleCalculus.mem_tubeCores_append_one.2 (.inl (mem_iUnion.2
          ⟨i, p.1, congrArg (σ i) (Prod.ext rfl hp.symm)⟩))
      simp only [Fin.append_left] at e'
      refine hd i p' q (g.injOn (fun hm' => hp' ?_) (hβg q) (e'.symm.trans e.symm))
      exact (hgI.mem_tubeCores_iff (i := Fin.castAdd 1 i)).1 (by simpa using hm')
  -- the points off the new cores
  have hcases : ∀ y ∉ tubeCores (Fin.append (fun i => ψ ∘ τ i) fun _ : Fin 1 => β'),
      (∃ t, α' (t, 0) = y) ∨
        ∃ x, (x ∉ tubeCores ![β, α] ∧ x ∉ tubeCores (Fin.append τ fun _ : Fin 1 => α)) ∧
          ψ x = y := fun y hy => by
    by_cases hc : ∃ t, α' (t, 0) = y
    · exact .inl hc
    have hy' : y ∉ tubeCores ![β', α'] := fun hm => by
      rcases HandleCalculus.mem_tubeCores_pair.1 hm with h | h
      exacts [hy (HandleCalculus.mem_tubeCores_append_one.2 (.inr h)), hc h]
    obtain ⟨x, hx, rfl⟩ := s.image_compl.ge hy'
    refine .inr ⟨x, ⟨hx, fun hm => ?_⟩, rfl⟩
    rcases HandleCalculus.mem_tubeCores_append_one.1 hm with hm | ⟨t, e⟩
    · obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
      exact hy (HandleCalculus.mem_tubeCores_append_one.2 (.inl (mem_iUnion.2 ⟨i, t, congrArg ψ
          e⟩)))
    · exact hx (HandleCalculus.mem_tubeCores_pair.2 (.inr ⟨t, e⟩))
  have hold : ∀ x ∉ tubeCores ![β, α], IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ (ψ x) := fun x hx hφ => by
    refine (s.isLocalDiffeomorphAt x hx).of_comp_right (hφ.congr_of_eventuallyEq ?_)
    filter_upwards [hsI.isOpen_compl_tubeCores.mem_nhds hx] with z hz using hχψ z hz
  have hloc : ∀ y ∉ tubeCores (Fin.append (fun i => ψ ∘ τ i) fun _ : Fin 1 => β'),
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ y := fun y hy => by
    rcases hcases y hy with ⟨t, rfl⟩ | ⟨x, ⟨hx, hx'⟩, rfl⟩
    · refine (htI.isLocalDiffeomorph 1 (t, 0)).of_comp_right ?_
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show χ ∘ α' = γ from funext hχα]
      simpa using hgT.isLocalDiffeomorph (Fin.natAdd k 0) (t, 0)
    · exact hold x hx (g.isLocalDiffeomorphAt x hx')
  have hpres : ∀ x, x ∉ tubeCores ![β, α] →
      x ∉ tubeCores (Fin.append τ fun _ : Fin 1 => α) →
      PreservesOrientationAt o' o'' χ (ψ x) := fun x hx hx' =>
    (s.preservesOrientationAt hx).of_comp_right
      ((g.preservesOrientationAt hx').congr (by
        filter_upwards [hsI.isOpen_compl_tubeCores.mem_nhds hx] with z hz using hχψ z hz))
      ((hold x hx (g.isLocalDiffeomorphAt x hx')).mdifferentiableAt (by simp))
      ((s.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp))
  refine ⟨χ, ⟨hsrc, htgt, hloc, ?_, ?_, ?_, ?_⟩, hχψ⟩
  · intro y hy y' hy' e
    have hcore : ∀ t x, x ∉ tubeCores (Fin.append τ fun _ : Fin 1 => α) → γ (t, 0) ≠ φ x :=
      fun t x hx e => g.notMem_tubeCores hx (HandleCalculus.mem_tubeCores_append_one.2 (.inr ⟨t,
          e⟩))
    rcases hcases y hy with ⟨t, rfl⟩ | ⟨x, ⟨hx, hx'⟩, rfl⟩ <;>
      rcases hcases y' hy' with ⟨t', rfl⟩ | ⟨z, ⟨hz, hz'⟩, rfl⟩
    · rw [hχα, hχα] at e
      obtain ⟨-, h2, h3⟩ := hgT.eq_imp (Fin.natAdd k (0 : Fin 1)) (Fin.natAdd k (0 : Fin 1))
        (t, 0) (t', 0) (by simpa using e)
      simpa using htI.congr_apply (i := 1) (j := 1) (p := (t, 0)) (q := (t', 0)) ⟨rfl, h2, h3⟩
    · rw [hχα, hχψ z hz] at e
      exact (hcore t z hz' e).elim
    · rw [hχα, hχψ x hx] at e
      exact (hcore t' x hx' e.symm).elim
    · rw [hχψ x hx, hχψ z hz] at e
      rw [g.injOn hx' hz' e]
  · ext w
    constructor
    · rintro ⟨y, hy, rfl⟩ hm
      rcases hcases y hy with ⟨t, rfl⟩ | ⟨x, ⟨hx, hx'⟩, rfl⟩
      · rw [hχα] at hm
        rcases HandleCalculus.mem_tubeCores_append_one.1 hm with hm | ⟨u, e⟩
        · obtain ⟨i, u, e⟩ := mem_iUnion.1 hm
          exact hσγ i _ _ e
        · exact g.notMem_tubeCores (hβg (u, 0)) (HandleCalculus.mem_tubeCores_append_one.2 (.inr
            ⟨t, e.symm⟩))
      · rw [hχψ x hx] at hm
        rcases HandleCalculus.mem_tubeCores_append_one.1 hm with hm | ⟨u, e⟩
        · exact g.notMem_tubeCores hx' (HandleCalculus.mem_tubeCores_append_one.2 (.inl hm))
        · exact hx (HandleCalculus.mem_tubeCores_pair.2 (.inl ⟨u, g.injOn (hβg _) hx' e⟩))
    · intro hw
      by_cases hc : ∃ t, γ (t, 0) = w
      · obtain ⟨t, rfl⟩ := hc
        refine ⟨α' (t, 0), fun hm => ?_, hχα _⟩
        rcases HandleCalculus.mem_tubeCores_append_one.1 hm with hm | ⟨u, e⟩
        · obtain ⟨i, u, e⟩ := mem_iUnion.1 hm
          exact s.notMem_tubeCores (hτs i (u, 0)) (HandleCalculus.mem_tubeCores_pair.2 (.inr ⟨t,
              e.symm⟩))
        · exact hβα' _ _ e
      · have hw' : w ∉ tubeCores (Fin.append σ fun _ : Fin 1 => γ) := fun hm => by
          rcases HandleCalculus.mem_tubeCores_append_one.1 hm with hm | h
          exacts [hw (HandleCalculus.mem_tubeCores_append_one.2 (.inl hm)), hc h]
        obtain ⟨x, hx', rfl⟩ := g.image_compl.ge hw'
        have hx : x ∉ tubeCores ![β, α] := fun hm => by
          rcases HandleCalculus.mem_tubeCores_pair.1 hm with ⟨u, e⟩ | ⟨u, e⟩
          · exact hw (HandleCalculus.mem_tubeCores_append_one.2 (.inr ⟨u, congrArg φ e⟩))
          · exact hx' (HandleCalculus.mem_tubeCores_append_one.2 (.inr ⟨u, e⟩))
        refine ⟨ψ x, fun hm => ?_, hχψ x hx⟩
        rcases HandleCalculus.mem_tubeCores_append_one.1 hm with hm | ⟨u, e⟩
        · obtain ⟨i, u, e⟩ := mem_iUnion.1 hm
          exact hx' (HandleCalculus.mem_tubeCores_append_one.2
            (.inl (mem_iUnion.2 ⟨i, u, s.injOn (hτs i _) hx e⟩)))
        · exact s.notMem_tubeCores hx (HandleCalculus.mem_tubeCores_pair.2 (.inl ⟨u, e⟩))
  · intro y hy
    show PreservesOrientationAt o' o'' χ y
    rcases hcases y hy with ⟨t, rfl⟩ | ⟨x, ⟨hx, hx'⟩, rfl⟩
    · refine PreservesOrientationAt.of_frequently ((hloc _ hy).contMDiffAt.of_le (by simp))
        (bijective_differential (hloc _ hy) (by simp)) ?_
      have hcl : (t, (0 : ℂ)) ∈ closure {q : ℝ × ℂ | q.2 ≠ 0} :=
        (dense_compl_singleton (0 : ℂ)).preimage isOpenMap_snd _
      have hcont : Continuous α' := (htI.isLocalDiffeomorph 1).contMDiff.continuous
      refine hcont.continuousAt.tendsto.frequently ?_
      refine (mem_closure_iff_frequently.1 hcl).mono fun q hq => ?_
      have hq' : α' q ∉ tubeCores ![β', α'] := fun hm =>
        hq ((htI.mem_tubeCores_iff (i := 1) (p := q)).1 (by simpa using hm))
      obtain ⟨x, hx, e⟩ := s.image_compl.ge hq'
      rw [← e]
      refine hpres x hx fun hm => ?_
      rcases HandleCalculus.mem_tubeCores_append_one.1 hm with hm | ⟨u, e'⟩
      · obtain ⟨i, u, e'⟩ := mem_iUnion.1 hm
        rw [show x = τ i (u, 0) from e'.symm] at e
        obtain ⟨q', hq'', e''⟩ := s.exists_eq 1 (p := q) hq
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at e''
        exact hτα i _ q' (s.injOn (hτs i _)
          (fun hm' => hq'' ((hsI.mem_tubeCores_iff (i := 1)).1 (by simpa using hm')))
          (e.trans e''))
      · exact hx (HandleCalculus.mem_tubeCores_pair.2 (.inr ⟨u, e'⟩))
    · exact hpres x hx hx'
  · refine Fin.addCases (fun i t u r hr => ?_) fun j t u r hr => ?_
    · simp only [Fin.append_left, comp_apply]
      have := g.exchange (Fin.castAdd 1 i) t u r hr
      simp only [Fin.append_left] at this
      rw [this, hχψ _ (hτs i _)]
    · simp only [Fin.append_right, comp_apply]
      have hne : (r : ℂ) * unitPoint u ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
      have := s.exchange 0 u t r hr
      simp only [Matrix.cons_val_zero] at this
      rw [this, hχψ _ fun hm => hne ((hsI.mem_tubeCores_iff (i := 0)).1 (by simpa using hm))]

end Canon

end
