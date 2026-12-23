/-
The signs of long necks between bordisms with one end on each side.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ExistsNeckSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.SliceParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.EndOrder

/-!
# The signs of long necks between bordisms

Two bordisms, each with one end on each side, are the halves of a bordism with a longer and longer
neck.  The signs on the neck are the products of those on the halves, up to a sign which belongs to
the neck.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.exists_isNeckSign`
-/

open scoped Manifold ContDiff
open Set Manifold Filter Module Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Degree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}

/-- No end comes after the only end on its side. -/
private theorem laterSum_eq_zero {κ : Type*} {ε : κ → ℝ} {k : κ} (h : ∀ j, ε j = ε k → j = k)
    (r : κ → ℕ) (v : κ → ZMod 2) : laterSum ε r v k = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun j =>
    have : IsEmpty (ε j = ε k ∧ r k < r j) := ⟨fun hj => (h j hj.1 ▸ hj.2).false⟩
    finsum_of_isEmpty _

namespace LongNeck

section Changes

variable {η κ : Type*} [DecidableEq η] [DecidableEq κ] {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {dK : ∀ k, (K k).CriticalClass → ZMod 2} {dN : ∀ k, (N k).CriticalClass → ZMod 2}
  {a : (∀ k, (Sum.elim K N k).CriticalClass) → ZMod 2} (h : ChangesBy (Sum.rec dK dN) a)
  (z : ∀ k, (K k).CriticalClass) (x : ∀ k, (N k).CriticalClass)
include h

private theorem ChangesBy.update_left (k : η) (t : (K k).CriticalClass) :
    a (Sum.rec (update z k t) x) = dK k (z k) + dK k t + a (Sum.rec z x) :=
  (congrArg a (Sum.rec_update_left z x k t)).trans
    (CharTwo.add_eq_iff_eq_add.1 (h (Sum.rec z x) (.inl k) t))

private theorem ChangesBy.update_right (k : κ) (t : (N k).CriticalClass) :
    a (Sum.rec z (update x k t)) = dN k (x k) + dN k t + a (Sum.rec z x) :=
  (congrArg a (Sum.rec_update_right z x k t)).trans
    (CharTwo.add_eq_iff_eq_add.1 (h (Sum.rec z x) (.inr k) t))

end Changes

/-- **The sign of the exchange of the halves** changes with the limits like the signs on the halves
and on the whole, if there is one end on each side. -/
private theorem isUnionDegree_mul {K N N' : SliceDatum J} {dK : K.CriticalClass → ZMod 2}
    {dN : N.CriticalClass → ZMod 2} {dN' : N'.CriticalClass → ZMod 2} (r₁ r₂ r : Unit ⊕ Unit → ℕ)
    {a' : (∀ k, (Sum.elim (fun _ : Unit => K) (fun _ : Unit => N) k).CriticalClass) → ZMod 2}
    {a'' : (∀ k, (Sum.elim (fun _ : Unit => K) (fun _ : Unit => N') k).CriticalClass) → ZMod 2}
    (ha' : ChangesBy (Sum.rec (fun _ => dK) fun _ => dN) a')
    (ha'' : ChangesBy (Sum.rec (fun _ => dK) fun _ => dN') a'') :
    IsUnionDegree (fun _ => -1) (fun _ => 1) r₁ r₂ r (fun _ => dK) (fun _ => dN) (fun _ => dN') a'
      a'' fun z x y => a' (Sum.rec z x) * a'' (Sum.rec z y) := by
  have h1 (r : Unit ⊕ Unit → ℕ) (v k) : laterSum (Sum.elim (fun _ => 1) fun _ => -1) r v k = 0 :=
    laterSum_eq_zero (by rcases k with _ | _ <;> rintro (_ | _) <;> norm_num) r v
  have h2 (r : Unit ⊕ Unit → ℕ) (v k) : laterSum (Sum.elim (fun _ => -1) fun _ => 1) r v k = 0 :=
    laterSum_eq_zero (by rcases k with _ | _ <;> rintro (_ | _) <;> norm_num) r v
  have h3 {a b d u v l l' : ZMod 2} (hu : u = d + a) (hv : v = d + b) (hl : l = 0) (hl' : l' = 0) :
      u * v + a * b = d * (l + l' + a + b + d) := by
    subst hu hv hl hl'
    revert a b d
    decide
  have h4 {a b d u l l' : ZMod 2} (hu : u = d + a) (hl : l = 0) (hl' : l' = 0) :
      u * b + a * b = d * (l + l' + b) ∧ b * u + b * a = d * (l + l' + b) := by
    subst hu hl hl'
    revert a b d
    decide
  exact ⟨fun z x y k t => h3 (ha'.update_left z x k t) (ha''.update_left z y k t) (h1 _ _ _)
      (h2 _ _ _),
    fun z x y k t => (h4 (ha'.update_right z x k t) (h2 _ _ _) (h1 _ _ _)).1.trans
      (by rw [if_neg (by norm_num)]),
    fun z x y k t => (h4 (ha''.update_right z y k t) (h2 _ _ _) (h2 _ _ _)).2.trans
      (by rw [if_pos rfl])⟩

end LongNeck

end Degree

namespace Bordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {X : LongNeck T' s T'' s' T r} {N K N' : FloerSlice}
  {W' : F'.Ends (slice (fun _ : Unit => N) fun _ : Unit => K) (endSign Unit Unit)}
  {W'' : F''.Ends (slice (fun _ : Unit => K) fun _ : Unit => N') (endSign Unit Unit)}
  {W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N') (endSign Unit Unit)}
  {V' : F'.Ends (Sum.elim (fun _ : Unit => K.datum) fun _ : Unit => N.datum)
    (Sum.elim (fun _ => 1) fun _ => -1)}
  {V'' : F''.Ends (Sum.elim (fun _ : Unit => K.datum) fun _ : Unit => N'.datum)
    (Sum.elim (fun _ => -1) fun _ => 1)}
  {V : F.Ends (Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => N'.datum)
    (Sum.elim (fun _ => -1) fun _ => 1)}
  {Q : Perturbation F} {Q' : Perturbation F'} {Q'' : Perturbation F''}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {n m n₁ m₁ n₂ m₂ : Unit → ℕ} {ι : Type*} {l : Filter ι}
  {a : ι → ℝ} {ρ₀ ρ₁ : ℝ}

/-- **Long necks between bordisms have signs**, which are the same for all families of metrics and
perturbations. -/
theorem exists_isNeckSign (hX : X.JoinsEnds F V' V'') (hX' : X.HasOuterEnds V' V'' V) (S : Slab r)
    (ha : ∀ i, 0 ≤ a i) (σ : SignSystem W Q o₀ n m) (σ' : SignSystem W' Q' o₀ n₁ m₁)
    (σ'' : SignSystem W'' Q'' o₀ n₂ m₂) (hV : V.IsReindexed W (Equiv.refl _))
    (hV' : V'.IsReindexed W' (Equiv.sumComm Unit Unit)) (hV'' : V''.IsReindexed W'' (Equiv.refl _))
    (hl : Tendsto a l atTop) (hE : finrank ℝ E = 4) (hE₁ : finrank ℝ E₁ = 4)
    (hE₂ : finrank ℝ E₂ = 4) (hρ₀ : 0 < ρ₀) (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x)
    (hQl : Q.IsLocalOver W.time) (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁) :
    ∃ χ : ι → ℤ, (∀ i, χ i * χ i = 1) ∧ LongNeck.IsNeckSign hX hX' S l ha (incomingFirst σ hV)
      (outgoingFirst σ' hV') (incomingFirst σ'' hV'') χ :=
  LongNeck.exists_isNeckSign hX hX' S ha hl hρ₀
    (fun x hx => (hQ x hx).trans_eq (by rw [hV.time_eq])) (hV.time_eq ▸ hQl)
    (hV.isSliceTermAfter_iff.2 hQ₁) (fun _ => K.isRegular) (fun _ => N.isRegular)
    (fun _ => N'.isRegular) hE₁ hE₂ hE (by simp) (fun _ => K.hasParity_cylinder)
    (fun _ => N.hasParity_cylinder) (fun _ => N'.hasParity_cylinder)
    (fun _ _ => LongNeck.isUnionDegree_mul _ _ _) _ _ _

end Bordism

end FurtherProofs.InstantonKnot
