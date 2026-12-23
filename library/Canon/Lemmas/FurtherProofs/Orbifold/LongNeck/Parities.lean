/-
The parities of the linearised equations on a neck and on its halves, over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.ConstantNecks
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NeckIndices
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Index

/-!
# Parities and necks over orbifolds

If some of the ends of two four-orbifolds are joined in a neck, then the parity of the linearised
equations on the whole is the sum of those on the halves, for all limits on the neck.

## Main result

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.parity_eq_add`
-/

open scoped Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}

namespace QuaternionBundle.Ends.IsConstant

variable {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {B : ∀ k, {B // (N k).term.IsCritical B}} {A : M → FormSpace} (h : W.IsConstant B A)
include h

omit [FiniteDimensional ℝ Λ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] in
/-- A connection has no charge where it is constant. -/
private theorem chargeDensity_eq_zero {x : M} (hx : 1 < W.time x) : F.chargeDensity A x = 0 :=
  W.isEndSystem.chargeDensity_eq_zero (Φ := W.toEnd) h.isConnection (fun k => (B k).2.1)
    h.apply_map ((max_eq_right zero_le_one).trans_lt hx)

/-- The parity and the charge give the index. -/
private theorem exists_index_eq [Finite κ] {e : (∀ k, (N k).CriticalClass) → ZMod 2}
    {c : (∀ k, (N k).CriticalClass) → ℝ} (he : W.HasParity P e) (hP : P.IsCylindrical W)
    (hN : ∀ k, (N k).term.IsRegular) (hc : W.HasIndices P.fixedTerm c) :
    ∃ n : ℤ, (n : ZMod 2) = e (fun k => ⟦B k⟧) ∧ (n : ℝ) = 4 * F.charge A + c fun k => ⟦B k⟧ := by
  have hx (k : κ) : (W.toEnd k).IsConstantAfter A ⟦B k⟧ 1 := ⟨B k, rfl, h.apply_map k⟩
  have hb := W.exists_norm_le h.isConnection hx
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  exact ⟨_, he.index_eq hP hN h.isConnection hb hC hx, hc h.isConnection hb hC hx⟩

end QuaternionBundle.Ends.IsConstant

omit [FiniteDimensional ℝ Λ] in
/-- The charges of constant connections and numbers for their limits give the indices. -/
private theorem Family.IsCylindrical.exists_hasIndices {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
    {ε : κ → ℝ} {W : F.Ends N ε} (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular) :
    ∃ c, W.HasIndices P.fixedTerm c := by
  obtain ⟨c, -, hc, -⟩ := W.exists_hasIndices hN hP.isAdapted (Q := fun k => (N k).perturbation)
    fun k => ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  exact ⟨c, hc⟩

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {X : LongNeck T' s T'' s' T r} {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Λ' Λ'' : Type*} [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  [FiniteDimensional ℝ Λ''] {P' : Family F' Λ'} {P'' : Family F'' Λ''}

/-- **The parity on a neck** is the sum of the parities on the halves. -/
theorem LongNeck.JoinsEnds.parity_eq_add (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (hK : ∀ k, (K k).term.IsRegular) (hN : ∀ k, (N k).term.IsRegular)
    (hN' : ∀ k, (N' k).term.IsRegular) (hP : P.IsCylindrical W) (hP' : P'.IsCylindrical W')
    (hP'' : P''.IsCylindrical W'') {e : (∀ k, (Sum.elim N N' k).CriticalClass) → ZMod 2}
    {e' : (∀ k, (Sum.elim K N k).CriticalClass) → ZMod 2}
    {e'' : (∀ k, (Sum.elim K N' k).CriticalClass) → ZMod 2} (he : W.HasParity P e)
    (he' : W'.HasParity P' e') (he'' : W''.HasParity P'' e'') (ξ : ∀ k, (K k).CriticalClass)
    (x : ∀ k, (N k).CriticalClass) (y : ∀ k, (N' k).CriticalClass) :
    e (Sum.rec x y) = e' (Sum.rec ξ x) + e'' (Sum.rec ξ y) := by
  have hKN : ∀ k, (Sum.elim K N k).term.IsRegular := Sum.rec hK hN
  have hKN' : ∀ k, (Sum.elim K N' k).term.IsRegular := Sum.rec hK hN'
  have hNN' : ∀ k, (Sum.elim N N' k).term.IsRegular := Sum.rec hN hN'
  obtain ⟨c, hc⟩ := hP.exists_hasIndices hNN'
  obtain ⟨c', hc'⟩ := hP'.exists_hasIndices hKN
  obtain ⟨c'', hc''⟩ := hP''.exists_hasIndices hKN'
  -- connections which are constant on the ends
  let B (k : η ⊕ κ) := Quotient.out (Sum.rec ξ x k : (Sum.elim K N k).CriticalClass)
  let B' (k : η ⊕ κ') := Quotient.out (Sum.rec ξ y k : (Sum.elim K N' k).CriticalClass)
  have hB (k : η) : B (.inl k) = B' (.inl k) := rfl
  obtain ⟨A', hA'⟩ := W'.exists_isConstant B
  obtain ⟨A'', hA''⟩ := W''.exists_isConstant B'
  have hA := hW.isConstant_glue hX hB hA' hA''
  have hx : (fun k => ⟦B k⟧) = (Sum.rec ξ x : ∀ k, (Sum.elim K N k).CriticalClass) :=
    funext fun k => Quotient.out_eq _
  have hy : (fun k => ⟦B' k⟧) = (Sum.rec ξ y : ∀ k, (Sum.elim K N' k).CriticalClass) :=
    funext fun k => Quotient.out_eq _
  have hxy : (fun k => ⟦LongNeck.outerLimits B B' k⟧) =
      (Sum.rec x y : ∀ k, (Sum.elim N N' k).CriticalClass) :=
    funext (Sum.rec (fun _ => Quotient.out_eq _) fun _ => Quotient.out_eq _)
  -- their indices
  obtain ⟨n, h1, h2⟩ := hA.exists_index_eq he hP hNN' hc
  obtain ⟨n', h1', h2'⟩ := hA'.exists_index_eq he' hP' hKN hc'
  obtain ⟨n'', h1'', h2''⟩ := hA''.exists_index_eq he'' hP'' hKN' hc''
  rw [hxy] at h1 h2
  rw [hx] at h1' h2'
  rw [hy] at h1'' h2''
  have := OrbifoldSpace.sigmaCompactSpace_quotient I₁ L
  have := OrbifoldSpace.sigmaCompactSpace_quotient I₂ R
  rw [← h1, ← h1', ← h1'', ← Int.cast_add]
  refine congrArg Int.cast (Int.cast_injective (α := ℝ) ?_)
  rw [Int.cast_add, h2, h2', h2'', hX.eq_add_of_hasIndices hW hK hN hN' hP.isAdapted hP'.isAdapted
    hP''.isAdapted hc hc' hc'' ξ x y, hX.charge_eq_add hA.isConnection
      (W.isEndSystem.integrable_chargeDensity hA.isConnection
        (fun k => (LongNeck.outerLimits B B' k).2.1) hA.apply_map)
      (fun _ => hX.glue_left hB hA' hA'') (fun _ => hX.glue_right hB hA' hA'')
      (fun _ => hA'.chargeDensity_eq_zero) fun _ => hA''.chargeDensity_eq_zero]
  ring

end FurtherProofs.Orbifold
