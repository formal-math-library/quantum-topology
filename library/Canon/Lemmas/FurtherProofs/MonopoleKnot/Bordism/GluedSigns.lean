/-
One sign for all unions of two parts of a bordism along longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.ClosureMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.CompositeMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Stretching

/-!
# One sign for all necks

A bordism is composed of two parts along longer and longer necks.  The signs of monopoles on it are
the products of the signs on the parts, up to a sign which may depend on the neck.  This sign is the
same for infinitely many necks, so on a subsequence it does not depend on the neck.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.IsComposite.exists_hasGluedSigns`: composites.
* `FurtherProofs.MonopoleKnot.Bordism.IsClosure.exists_hasGluedSigns`: joined ends.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

/-- A sequence of signs is constant on a subsequence. -/
private theorem exists_strictMono_eq {ρ : ℕ → ℤ} (h : ∀ n, ρ n * ρ n = 1) :
    ∃ (ε : ℤˣ) (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ n, ρ (ψ n) = ε := by
  obtain ⟨ε, hε⟩ := Finite.exists_infinite_fiber fun n => (⟨ρ n, ρ n, h n, h n⟩ : ℤˣ)
  obtain ⟨ψ, hψ, h1⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (infinite_coe_iff.1 hε))
  exact ⟨ε, ψ, hψ, fun n => congrArg Units.val (h1 n)⟩

variable {l m n : ℕ} {Y : Fin l → FramedSlice} {Y' : Fin m → FramedSlice}

section Composite

variable {Y'' : Fin n → FramedSlice} {X : Bordism Y Y''} {L : Bordism Y Y'} {R : Bordism Y' Y''}
  {j : OpenPartialHomeomorph L.Space X.Space} {j' : OpenPartialHomeomorph R.Space X.Space}

/-- **One sign for all necks** of a composite, if the sign for each neck is the same for all spin-c
structures. -/
theorem IsComposite.exists_hasGluedSigns (h : X.IsComposite L R j j') {σ : X.SignSystem}
    {σ₁ : L.SignSystem} {σ₂ : R.SignSystem}
    (hρ : ∀ {s : L.Space → ℝ} {s' : R.Space → ℝ} {X₁ : ℕ → Bordism Y Y''}
      {i : ∀ n, OpenPartialHomeomorph (X₁ n).Space X.Space}
      (hi : ∀ n, (X₁ n).IsInnerDiffeomorphism X (i n))
      (Z₀ : ∀ n : ℕ, LongNeck L.frame s R.frame s' (X₁ n).frame (n + 1)),
      ∃ ρ : ℕ → ℤ, (∀ n, ρ n * ρ n = 1) ∧ ∀ (ψ : ℕ → ℕ), StrictMono ψ →
      ∀ {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} {N'' : ∀ i, (Y'' i).FloerData}
        {M₁ : L.Model N N'} {M₂ : R.Model N' N''} {P₁ : M₁.bundle.Family Unit}
        {P₂ : M₂.bundle.Family Unit} (h₁ : P₁.IsOver M₁.ends) (h₂ : P₂.IsOver M₂.ends),
        P₁.metric () = 1 → P₂.metric () = 1 →
      ∀ {M : ∀ n, (X₁ (ψ n)).Model N N''}
        {Z : ∀ n, LongNeck M₁.frame s M₂.frame s' (M n).frame (ψ n + 1)}
        {P : ∀ n, (M n).bundle.Family (Unit × Unit)} (hP : ∀ n, (P n).IsOver (M n).ends),
        (∀ n, (Z n).left = (Z₀ (ψ n)).left ∧ (Z n).right = (Z₀ (ψ n)).right) →
        IsStretching atTop Z M₁.ends.swap M₂.ends (fun n => (M n).ends) P P₁ P₂
          (fun _ _ _ => ((), ())) (fun _ _ => ()) (fun _ _ => ()) →
      ∀ x u y {z z'}, IsMatched M₁.ends.swap M₂.ends (P₁.problem fun _ _ => ())
          (P₂.problem fun _ _ => ()) x y z z' →
        (P₁.problem fun _ _ => ()).IsRegular z → (P₂.problem fun _ _ => ()).IsRegular z' →
        z.2 ∈ withLimits M₁.ends.toEnd (limits x u) →
        z'.2 ∈ withLimits M₂.ends.toEnd (limits u y) →
        ∀ v : ∀ n, (Unit × Unit) × ((X₁ (ψ n)).Space → PairSpace), (∀ᶠ n in atTop,
          v n ∈ ((P n).problem fun _ _ => ((), ())).solutions
            {w | w.2 ∈ withLimits (M n).ends.toEnd (limits x y)} ∧
              ((P n).problem fun _ _ => ((), ())).IsRegular (v n) ∧
                (M n).bundle.pairs.IsBounded (v n).2) →
          (∀ d > 0, ∀ᶠ n in atTop, (M n).bundle.IsWithin d (v n).2 ((Z n).glue z.2 z'.2)) →
          ∀ᶠ n in atTop, (σ.sign (hi (ψ n)).toIsDiffeomorphism (M n) (hP n).isCylindrical
            (limits x y)).sgn (v n) (((P n).problem fun _ _ => ((), ())).linearization (v n)) =
              ρ (ψ n) * ((σ₁.sign L.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₁
                h₁.isCylindrical (limits x u)).sgn z ((P₁.problem fun _ _ => ()).linearization z) *
              (σ₂.sign R.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₂ h₂.isCylindrical
                (limits u y)).sgn z' ((P₂.problem fun _ _ => ()).linearization z'))) :
    ∃ ε : ℤˣ, h.HasGluedSigns σ σ₁ σ₂ ε := by
  obtain ⟨s, s', X₁, i, Z₀, H⟩ := h.exists_isStretching
  by_cases hi : ∀ n, (X₁ n).IsInnerDiffeomorphism X (i n)
  · obtain ⟨ρ, hρ1, key⟩ := hρ hi Z₀
    obtain ⟨ε, ψ, hψ, hε⟩ := exists_strictMono_eq hρ1
    refine ⟨ε, ?_⟩
    intro N N' N'' M₁ M₂ S hS P₁ P₂ h₁ h₂ hm₁ hm₂ hc₁ hc₂
    obtain ⟨-, M, Z, P, hZ, hM, hP, hX⟩ := H hS h₁ h₂ hc₁ hc₂
    have hX' := hX.comp hψ.tendsto_atTop
    refine ⟨s, s', fun n => X₁ (ψ n), fun n => i (ψ n), fun n => hi (ψ n), fun n => M (ψ n),
      fun n => ψ n + 1, fun n => Z (ψ n), fun n => P (ψ n), fun n => hP (ψ n),
      fun n => hM (ψ n), hX', fun x u y z z' hz hz₁ hz₂ hu hu' v hv hvz => ?_⟩
    refine (key ψ hψ h₁ h₂ hm₁ hm₂ (fun n => hP (ψ n)) (fun n => hZ (ψ n)) hX' x u y hz hz₁ hz₂ hu
      hu' v hv hvz).mono fun n hn => ?_
    rwa [hε] at hn
  · exact ⟨1, fun hS _ _ h₁ h₂ _ _ hc₁ hc₂ => (hi (H hS h₁ h₂ hc₁ hc₂).1).elim⟩

end Composite

section Closure

variable {K : FramedSlice} {X : Bordism Y Y'} {L : Bordism (Fin.cons K Y) (Fin.cons K Y')}
  {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K} {j : OpenPartialHomeomorph L.Space X.Space}
  {j' : OpenPartialHomeomorph R.Space X.Space} {D : K.FloerData}

/-- **One sign for all necks** between joined ends, if the sign for each neck is the same for all
spin-c structures. -/
theorem IsClosure.exists_hasGluedSigns (h : X.IsClosure L R j j') {σ : X.SignSystem}
    {σ₁ : L.SignSystem} {σ₂ : R.SignSystem} {s : D.CriticalClass}
    (hρ : ∀ {t : L.Space → ℝ} {t' : R.Space → ℝ} {X₁ : ℕ → Bordism Y Y'}
      {i : ∀ n, OpenPartialHomeomorph (X₁ n).Space X.Space}
      (hi : ∀ n, (X₁ n).IsInnerDiffeomorphism X (i n))
      (Z₀ : ∀ n : ℕ, LongNeck L.frame t R.frame t' (X₁ n).frame (n + 1)),
      ∃ ρ : ℕ → ℤ, (∀ n, ρ n * ρ n = 1) ∧ ∀ (ψ : ℕ → ℕ), StrictMono ψ →
      ∀ {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
        {M₁ : L.Model (consData D N) (consData D N')} {M₂ : R.Model (fun _ => D) fun _ => D}
        {W' : M₁.bundle.Ends (Sum.elim (fun b => (bif b then D else D).toSliceDatum)
          (Sum.elim (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum))
          (Sum.elim (fun b => bif b then 1 else -1) (Sum.elim (fun _ => -1) fun _ => 1))}
        {W'' : M₂.bundle.Ends (Sum.elim (fun b => (bif b then D else D).toSliceDatum) Empty.elim)
          (Sum.elim (fun b => bif b then -1 else 1) Empty.elim)},
        (∀ k, W'.toEnd k = M₁.ends.toEnd (closureEnd k)) → W'.time = M₁.ends.time →
        (∀ b, W''.toEnd (.inl b) = M₂.ends.toEnd (bif b then .inl 0 else .inr 0)) →
        W''.time = M₂.ends.time → ∀ {P₁ : M₁.bundle.Family Unit} {P₂ : M₂.bundle.Family Unit}
          (h₁ : P₁.IsOver M₁.ends) (h₂ : P₂.IsOver M₂.ends), P₁.metric () = 1 → P₂.metric () = 1 →
      ∀ {M : ∀ n, (X₁ (ψ n)).Model N N'}
        {Z : ∀ n, LongNeck M₁.frame t M₂.frame t' (M n).frame (ψ n + 1)}
        {W : ∀ n, (M n).bundle.Ends (Sum.elim (Sum.elim (fun i => (N i).toSliceDatum)
          fun i => (N' i).toSliceDatum) Empty.elim)
            (Sum.elim (Sum.elim (fun _ => -1) fun _ => 1) Empty.elim)}
        {P : ∀ n, (M n).bundle.Family (Unit × Unit)} (hP : ∀ n, (P n).IsOver (M n).ends),
        (∀ n k, (W n).toEnd (.inl k) = (M n).ends.toEnd k) →
        (∀ n, (W n).time = (M n).ends.time) → (∀ n, (P n).IsOver (W n)) →
        (∀ n, (Z n).left = (Z₀ (ψ n)).left ∧ (Z n).right = (Z₀ (ψ n)).right) →
        IsStretching atTop Z W' W'' W P P₁ P₂ (fun _ _ _ => ((), ())) (fun _ _ => ())
          (fun _ _ => ()) →
      ∀ x y {z z'}, IsMatched W' W'' (P₁.problem fun _ _ => ()) (P₂.problem fun _ _ => ())
          (limits x y) (fun k => k.elim) z z' →
        (P₁.problem fun _ _ => ()).IsRegular z → (P₂.problem fun _ _ => ()).IsRegular z' →
        z.2 ∈ withLimits M₁.ends.toEnd (consLimits s x y) →
        z'.2 ∈ withLimits M₂.ends.toEnd (limits (fun _ => s) fun _ => s) →
        ∀ v : ∀ n, (Unit × Unit) × ((X₁ (ψ n)).Space → PairSpace), (∀ᶠ n in atTop,
          v n ∈ ((P n).problem fun _ _ => ((), ())).solutions
            {w | w.2 ∈ withLimits (M n).ends.toEnd (limits x y)} ∧
              ((P n).problem fun _ _ => ((), ())).IsRegular (v n) ∧
                (M n).bundle.pairs.IsBounded (v n).2) →
          (∀ d > 0, ∀ᶠ n in atTop, (M n).bundle.IsWithin d (v n).2 ((Z n).glue z.2 z'.2)) →
          ∀ᶠ n in atTop, (σ.sign (hi (ψ n)).toIsDiffeomorphism (M n) (hP n).isCylindrical
            (limits x y)).sgn (v n) (((P n).problem fun _ _ => ((), ())).linearization (v n)) =
              ρ (ψ n) * ((σ₁.sign L.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₁
                h₁.isCylindrical (consLimits s x y)).sgn z
                  ((P₁.problem fun _ _ => ()).linearization z) *
              (σ₂.sign R.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₂ h₂.isCylindrical
                (limits (fun _ => s) fun _ => s)).sgn z'
                  ((P₂.problem fun _ _ => ()).linearization z'))) :
    ∃ ε : ℤˣ, h.HasGluedSigns σ σ₁ σ₂ s ε := by
  obtain ⟨t, t', X₁, i, Z₀, H⟩ := h.exists_isStretching
  by_cases hi : ∀ n, (X₁ n).IsInnerDiffeomorphism X (i n)
  · obtain ⟨ρ, hρ1, key⟩ := hρ hi Z₀
    obtain ⟨ε, ψ, hψ, hε⟩ := exists_strictMono_eq hρ1
    refine ⟨ε, ?_⟩
    intro N N' M₁ M₂ W' W'' hW' ht' hW'' ht'' S hS P₁ P₂ h₁ h₂ hm₁ hm₂ hc₁ hc₂
    obtain ⟨-, M, Z, W, P, hZ, hM, hW, ht, hP, hX⟩ := H hW' ht' hW'' ht'' hS h₁ h₂ hc₁ hc₂
    have hP' (n) : (P n).IsOver (M n).ends :=
      (hP n).reorder (f := Sum.inl) ⟨Sum.inl_injective, Sum.rec (fun k => ⟨k, rfl⟩) fun k => k.elim⟩
        fun k => (hW n k).symm
    have hX' := hX.comp hψ.tendsto_atTop
    refine ⟨t, t', fun n => X₁ (ψ n), fun n => i (ψ n), fun n => hi (ψ n), fun n => M (ψ n),
      fun n => ψ n + 1, fun n => Z (ψ n), fun n => W (ψ n), fun n => P (ψ n),
      fun n => (hP' (ψ n)).isCylindrical, fun n => hM (ψ n), fun n => hP (ψ n),
      fun n => hW (ψ n), hX', fun x y z z' hz hz₁ hz₂ hu hu' v hv hvz => ?_⟩
    refine (key ψ hψ hW' ht' hW'' ht'' h₁ h₂ hm₁ hm₂ (fun n => hP' (ψ n)) (fun n => hW (ψ n))
      (fun n => ht (ψ n)) (fun n => hP (ψ n)) (fun n => hZ (ψ n)) hX' x y hz hz₁ hz₂ hu hu' v hv
      hvz).mono fun n hn => ?_
    rwa [hε] at hn
  · exact ⟨1, fun hW' ht' hW'' ht'' _ hS _ _ h₁ h₂ _ _ hc₁ hc₂ =>
      (hi (H hW' ht' hW'' ht'' hS h₁ h₂ hc₁ hc₂).1).elim⟩

end Closure

end FurtherProofs.MonopoleKnot.Bordism
