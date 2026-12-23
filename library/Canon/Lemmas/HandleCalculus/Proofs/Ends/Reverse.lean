/-
Manifolds with standard ends upside down.
-/
import Canon.Lemmas.Bordism.UpsideDown
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Interior

/-!
# Standard ends upside down

With the height and the field negated and the time of the flow reversed, standard ends are again
standard ends, with the two ends exchanged.  Tame functions, Morse functions, pseudo-gradients and
cuts turn into their negatives and a linear zero of index `i` into one of index `n - i`, so what
lies above a cut is what lies below the opposite cut.  For the interior of a bordism these are
the ends of the bordism turned upside down.

## Main definitions

* `HandleCalculus.Ends.reverse`: the ends upside down.

## Main results

* `HandleCalculus.Ends.IsGradient.reverse`, `HandleCalculus.Ends.IsStdCut.reverse`: the negatives;
* `Canon.IsFlowCut.neg_lt_zero_iff`: the zeros below the opposite cut;
* `BordismB.IsCollarField.upsideDown`, `BordismB.IsCollaredHeight.upsideDown`: bordisms.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f h : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)}

omit [IsManifold (𝓡 n) ∞ M] in
/-- The rate of the negative function along the opposite vector. -/
theorem differential_neg_apply_neg (f : M → ℝ) (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -f z) x (-v) = differential (𝓡 n) 𝓘(ℝ, ℝ) f x v := by
  have hd : differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -f z) x =
      -differential (𝓡 n) 𝓘(ℝ, ℝ) f x := mfderiv_neg
  rw [hd, neg_apply, map_neg, neg_neg]

/-- The opposite field is a pseudo-gradient of the negative function. -/
theorem IsPseudoGradient.neg (hX : IsPseudoGradient f X) :
    IsPseudoGradient (fun x => -f x) fun x => -X x where
  contMDiff_field := hX.contMDiff_field.neg_section
  eq_zero p hp := by rw [hX.eq_zero p (isCriticalPoint_neg_iff.1 hp), neg_zero]
  pos x hx := by
    rw [differential_neg_apply_neg]
    exact hX.pos x fun hc => hx (isCriticalPoint_neg_iff.2 hc)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The opposite cut is crossed upwards by the opposite field. -/
theorem IsFlowCut.neg (hh : IsFlowCut X h) : IsFlowCut (fun x => -X x) fun x => -h x where
  contMDiff := hh.contMDiff.neg
  pos x hx := by
    rw [differential_neg_apply_neg]
    exact hh.pos x (neg_eq_zero.1 hx)

/-- A linear zero of the opposite field is one of the field, with complementary index. -/
theorem isLinearZero_neg_iff {p : M} {i : ℕ} (hi : i ≤ n) :
    IsLinearZero (fun x => -X x) p i ↔ IsLinearZero X p (n - i) :=
  ⟨fun h => by simpa using h.neg, fun h => by simpa [Nat.sub_sub_self hi] using h.neg⟩

/-- If exactly the zeros of index at most `k` lie below a cut then exactly those of index at most
`n - (k + 1)` of the opposite field lie below the opposite cut. -/
theorem IsFlowCut.neg_lt_zero_iff (hh : IsFlowCut X h) {k : ℕ} (hk : k < n)
    (hz : ∀ p i, IsLinearZero X p i → (h p < 0 ↔ i ≤ k)) (p : M) (i : ℕ)
    (hp : IsLinearZero (fun x => -X x) p i) : -h p < 0 ↔ i ≤ n - (k + 1) := by
  have hi : i ≤ n := hp.1
  have hq := (isLinearZero_neg_iff hi).1 hp
  have hne := hh.ne_zero_of_field_eq_zero hq.field_eq_zero
  have hiff := hz p _ hq
  rw [neg_lt_zero]
  constructor
  · intro h0
    have : ¬n - i ≤ k := fun hle => h0.not_gt (hiff.2 hle)
    omega
  · intro hle
    refine hne.lt_or_gt.resolve_left fun h0 => ?_
    have := hiff.1 h0
    omega

end Canon

namespace HandleCalculus.Ends

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (E : Ends n M)

/-- The ends upside down: the height and the field negated, the flow run backwards. -/
def reverse : Ends n M where
  height x := -E.height x
  field x := -E.field x
  flow t := E.flow (-t)
  contMDiff_height := E.contMDiff_height.neg
  contMDiff_field := E.contMDiff_field.neg_section
  isFlow := E.isFlow.reverse
  tendsto_abs := by simpa only [abs_neg] using E.tendsto_abs
  pos := E.pos.mono fun x hx => by rwa [differential_neg_apply_neg]

/-- The upper end upside down is the lower end. -/
@[simp]
theorem reverse_top : E.reverse.top = E.bot := by simp [top, bot, reverse]

/-- The lower end upside down is the upper end. -/
@[simp]
theorem reverse_bot : E.reverse.bot = E.top := by simp [top, bot, reverse]

/-- Turning twice gives the ends back. -/
@[simp]
theorem reverse_reverse : E.reverse.reverse = E := by
  obtain ⟨h, X, φ⟩ := E
  simp [reverse]

variable {E} {f h : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)}

/-- The negative of a tame function is tame upside down. -/
theorem IsTame.reverse (hf : E.IsTame f) : E.reverse.IsTame fun x => -f x where
  tendsto_top := by
    rw [reverse_top]
    exact tendsto_neg_atBot_atTop.comp hf.tendsto_bot
  tendsto_bot := by
    rw [reverse_bot]
    exact tendsto_neg_atTop_atBot.comp hf.tendsto_top
  pos := hf.pos.mono fun x hx => by
    show 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -f z) x (-E.field x)
    rwa [differential_neg_apply_neg]

/-- The negative of a tame Morse function is one upside down. -/
theorem IsMorse.reverse (hf : E.IsMorse f) : E.reverse.IsMorse fun x => -f x :=
  ⟨⟨hf.isMorse.1.neg, fun x hx => (hf.isMorse.2 x (isCriticalPoint_neg_iff.1 hx)).neg⟩,
    hf.isTame.reverse⟩

/-- The opposite of a standard field is standard upside down. -/
theorem IsStdField.reverse (hX : E.IsStdField X) : E.reverse.IsStdField fun x => -X x :=
  hX.mono fun _ h => congrArg Neg.neg h

/-- The opposite of a standard cut is standard upside down. -/
theorem IsStdCut.reverse (hh : E.IsStdCut h) : E.reverse.IsStdCut fun x => -h x where
  pos := by
    rw [reverse_top]
    exact hh.neg.mono fun _ h => neg_pos.2 h
  neg := by
    rw [reverse_bot]
    exact hh.pos.mono fun _ h => neg_lt_zero.2 h

/-- The opposite of a standard pseudo-gradient is one of the negative upside down. -/
theorem IsGradient.reverse (hX : E.IsGradient f X) :
    E.reverse.IsGradient (fun x => -f x) fun x => -X x :=
  ⟨hX.pseudo.neg, hX.std.reverse⟩

end HandleCalculus.Ends

namespace BordismB

open HandleCalculus

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}

instance nonempty_reverse [h : Nonempty M.carrier] : Nonempty M.reverse.carrier := h

/-- A height collared with width `δ` gives one collared with the same width upside down. -/
theorem IsCollaredHeight.upsideDown {f : W.carrier → ℝ} {δ : ℝ} (hf : IsCollaredHeight W f δ) :
    IsCollaredHeight W.upsideDown (fun x => 1 - f x) δ where
  pos := hf.pos
  le_eighth := hf.le_eighth
  inCollar p hp := by
    show 1 - f (W.outCollar p) = _
    rw [hf.outCollar p hp, sub_sub_cancel]
  outCollar p hp := by
    show 1 - f (W.inCollar p) = _
    rw [hf.inCollar p hp]
  mem_Icc x hx := by
    obtain ⟨h1, h2⟩ := hf.mem_Icc x (fun h => hx (h.symm))
    exact ⟨by linarith, by linarith⟩

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U]
  [IsManifold (𝓡 (m + 1)) ∞ U] {ι : U → W.carrier} [Nonempty M.carrier] [Nonempty N.carrier]
  {X : U → EuclideanSpace ℝ (Fin (m + 1))}

omit [IsManifold (𝓡 (m + 1)) ∞ U] in
/-- Negating the line coordinate of a map to `ℝ × L` negates the line component of the
differential, where this differential is seen to exist by a non-zero value. -/
theorem mfderiv_negFst_comp {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] {ρ ρ' : U → ℝ × L} {u : U}
    {v : EuclideanSpace ℝ (Fin (m + 1))} (hρ : ∀ w, ρ' w = (-(ρ w).1, (ρ w).2))
    (h : mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u v = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) :
    mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ' u (-v) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) := by
  have hd : MDifferentiableAt (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u := by
    by_contra hnd
    rw [mfderiv_zero_of_not_mdifferentiableAt hnd] at h
    exact zero_ne_one (congrArg Prod.fst h)
  have hn : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Neg.neg : ℝ → ℝ) (ρ u).1 (-ContinuousLinearMap.id ℝ ℝ) :=
    (hasFDerivAt_id (ρ u).1).neg.hasMFDerivAt
  have hi := hasMFDerivAt_id (I := 𝓡 m) (ρ u).2
  have hσ : HasMFDerivAt (𝓘(ℝ).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)) (Prod.map Neg.neg id) (ρ u)
      ((-ContinuousLinearMap.id ℝ ℝ).prodMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))) :=
    (hn.prodMap hi).congr_mfderiv (by rw [hn.mfderiv, hi.mfderiv]; rfl)
  rw [show ρ' = Prod.map Neg.neg id ∘ ρ from funext hρ, (hσ.comp u hd.hasMFDerivAt).mfderiv]
  have hv : mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u (-v) =
      (((-1 : ℝ)), (0 : EuclideanSpace ℝ (Fin m))) :=
    ((map_neg (mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u) v).trans (congrArg Neg.neg h)).trans
      (Prod.ext rfl neg_zero)
  exact (congrArg ((-ContinuousLinearMap.id ℝ ℝ).prodMap
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))) hv).trans (Prod.ext (neg_neg _) rfl)

omit [IsManifold (𝓡 (m + 1)) ∞ U] in
/-- The opposite of a collar field is a collar field upside down. -/
theorem IsCollarField.upsideDown (hX : IsCollarField W ι X) :
    IsCollarField W.upsideDown ι fun u => -X u :=
  hX.mono fun _ hu =>
    ⟨fun p hp hlt => mfderiv_negFst_comp (fun w => by
        simp [Manifold.collarCoord, BordismB.upsideDown]; rfl) (hu.2 p hp hlt),
      fun p hp hlt => mfderiv_negFst_comp (fun w => by
        simp [Manifold.collarCoord, BordismB.upsideDown]; rfl) (hu.1 p hp hlt)⟩

end BordismB

end
