/-
Signs of the linearised equations with given limits at the ends over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GivenLimitSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LimitSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NearLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.LimitParity
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldCorners
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitClasses

/-!
# Signs of the linearised equations with given limits over orbifolds

On a four-orbifold with ends the linearised equations at the connections with given limits lie in
one class of operators.  An orientation of these equations gives signs of the whole class.  If the
orientations for all limits are coherent, so are the signs.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreSigns W o l B σ`: the signs `σ` are the
  orientations `o` at the connections which tend to `B`.
* `FurtherProofs.Orbifold.changeDegree`: the degree of the sign of a change of a limit, if
  the cylinder always stands in the second place.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCoherent.hasCoherentSigns`: **coherent
  orientations give coherent signs**.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction HasCoherentSigns ImaginaryForm Multiplies Orientation Orients
  Pieces laterSum neg_one_pow_val_mul)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The degree of the sign of a change of the limit `x k` to `s`, if the cylinder always stands in
the second place.  The operators over the orbifold have the parities `a`. -/
def changeDegree (ε : κ → ℝ) (r : κ → ℕ) (d : ∀ k, (N k).CriticalClass → ZMod 2)
    (a : (∀ k, (N k).CriticalClass) → ZMod 2) (x : ∀ k, (N k).CriticalClass) (k : κ)
    (s : (N k).CriticalClass) : ZMod 2 :=
  (d k (x k) + d k s) * (laterSum ε r (fun j => d j (x j)) k + if ε k = 1 then a x else 0)

namespace QuaternionBundle.Ends

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

variable [FiniteDimensional ℝ Λ] {W : F.Ends N ε} {l : Λ}

end QuaternionBundle.Ends

namespace SliceDatum

variable {N : SliceDatum J}

/-- **The signs over the cylinder.** -/
theorem exists_areSigns (hN : N.term.IsRegular) (o : N.Signs) (B C : {B // N.term.IsCritical B}) :
    ∃ τ, Orients (N.limitLines 1 B C) τ ∧ N.cylinder.AreSigns o () (limitPair B C) τ := by
  obtain ⟨A, hA, h₁, h₂, h⟩ := N.cylinder.exists_operator_mem_limitLines (Λ := Unit) (.inr 0) B C
  obtain ⟨_, h3⟩ := ((N.cylinder.hasCylinder (.inr 0) hN).isGlueing B B C).exists
  exact QuaternionBundle.Ends.exists_areSigns o () h3.second hA (mem_near_of_forall hA.1 (R := 1)
    (fun t y ht => h₁ t y (show (1 : ℝ) * t < -1 by linarith))
      fun t y ht => h₂ t y (show 1 < (1 : ℝ) * t by linarith)) (h ())

/-- The operators over the cylinder, reversed. -/
theorem limitLines_neg_one (B C : {B // N.term.IsCritical B}) :
    N.limitLines (-1) B C = N.limitLines 1 C B := by
  ext K
  refine exists_congr fun b => ?_
  simp only [one_mul, neg_one_mul]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨?_, ?_, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨?_, ?_, h₃⟩⟩
  · simpa [comp_def] using h₂.comp tendsto_neg_atBot_atTop
  · simpa [comp_def] using h₁.comp tendsto_neg_atTop_atBot
  · exact h₂.comp tendsto_neg_atBot_atTop
  · exact h₁.comp tendsto_neg_atTop_atBot

/-- The signs over the cylinder over an end of the sign `s`. -/
private theorem orients_limitLines {s : ℝ} (hs : s * s = 1)
    {τ : ∀ _ _ : {B // N.term.IsCritical B}, BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (hτ : ∀ B C, Orients (N.limitLines 1 B C) (τ B C)) (B C : {B // N.term.IsCritical B}) :
    Orients (N.limitLines s B C) (if s = 1 then τ B C else τ C B) := by
  rcases mul_self_eq_one_iff.1 hs with rfl | rfl
  · rw [if_pos rfl]
    exact hτ B C
  · rw [if_neg (by norm_num), limitLines_neg_one]
    exact hτ C B

variable {o : N.Signs} {s : ℝ}
  {τ : ∀ _ _ : {B // N.term.IsCritical B},
    BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
  (hτ : ∀ B C, N.cylinder.AreSigns o () (limitPair B C) (τ B C)) (B C : {B // N.term.IsCritical B})
include hτ

private theorem areSigns_outgoing (hs : s = 1) :
    N.cylinder.AreSigns o () (limitPair B C) (if s = 1 then τ B C else τ C B) := by
  rw [if_pos hs]
  exact hτ B C

private theorem areSigns_incoming (hs : s = -1) :
    N.cylinder.AreSigns o () (limitPair C B) (if s = 1 then τ B C else τ C B) := by
  rw [if_neg (by rw [hs]; norm_num)]
  exact hτ C B

end SliceDatum

namespace QuaternionBundle.Ends

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {W : F.Ends N ε} {l : Λ} [Fintype κ] [DecidableEq κ] {k : κ}
  {B : ∀ k, {B // (N k).term.IsCritical B}} {C : {B // (N k).term.IsCritical B}}
  {L : ∀ i, {B // (Sum.elim (fun _ : Fin 1 => N k) (fun _ : Fin 1 => N k) i).term.IsCritical B}}

/-- The signs multiply if the orientations are glued. -/
private theorem multiplies_of_isGlued (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    (hl : ∀ x, IsStraight ((P.metric l).toFun x))
    (hL : ∀ A : ℝ × (N k).Slice → FormSpace, (N k).bundle.cylinder.IsConnection A →
      (∀ t y, ε k * t < -1 → A (t, y) = liftForm ((B k).1 y)) →
      (∀ t y, 1 < ε k * t → A (t, y) = liftForm (C.1 y)) → A ∈ (N k).cylinder.near L)
    {o : ∀ x, P.Signs (W.withLimits x)} {o₀ : (N k).Signs} {χ : ℤ} {U : Set Λ} (hU : U ∈ 𝓝 l)
    (h : Orientation.IsGlued atTop (W.pieces k) (fun _ _ _ => χ)
      (fun _ => W.nearSigns o U (update B k C)) (W.nearSigns o U B)
      ((N k).cylinder.nearSigns o₀ univ L))
    {σ σ' : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hσ : Orients (W.limitClass P l (update B k C)) σ) (hσ' : W.AreSigns o l (update B k C) σ)
    (hτ : Orients (W.limitClass P l B) σ') (hτ' : W.AreSigns o l B σ')
    {ρ : BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    (hρ : Orients ((N k).limitLines (ε k) (B k) C) ρ) (hρ' : (N k).cylinder.AreSigns o₀ () L ρ) :
    Multiplies atTop (W.pieces k) χ (W.limitClass P l (update B k C)) σ (W.limitClass P l B) σ'
      ((N k).limitLines (ε k) (B k) C) ρ := by
  obtain ⟨A, hA⟩ := W.exists_mem_constant B
  obtain ⟨A₂, hA₂, h₁, h₂, h₃⟩ := W.exists_operator_mem_limitLines (Λ := Unit) k (B k) C
  obtain ⟨A', hA', hs⟩ := exists_isSplitting_joined hP hA l hA₂ h₁ h₂
  have hL₂ := hL A₂ hA₂.1 h₁ h₂
  exact ((hasEnds hN hP hl).isGlueing B k C).multiplies_of_isGlued h hσ hτ hρ
    (z₁ := ⟨(l, A), mem_of_mem_nhds hU, constant_subset_near hA⟩)
    (z₂ := ⟨((), A₂), trivial, hL₂⟩)
    (z := fun r => ⟨(l, A' r), mem_of_mem_nhds hU, constant_subset_near (hA' r)⟩)
    (fun r => operator_mem_limitClass hP (isField_of_mem_constant (hA' r))
      (constant_subset_near (hA' r)))
    (operator_mem_limitClass hP (isField_of_mem_constant hA) (constant_subset_near hA)) (h₃ ()) hs
    (fun r _ _ R => hσ' (isField_of_mem_constant (hA' r)) (constant_subset_near (hA' r)) R)
    (fun R => hτ' (isField_of_mem_constant hA) (constant_subset_near hA) R)
    (fun R => hρ' hA₂ hL₂ R)

section Coherent

variable {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
  {o : ∀ x, P.Signs (W.withLimits x)} (ho : W.IsCoherent r d o₀ P o) (hP : P.IsCylindrical W)
  (hN : ∀ k, (N k).term.IsRegular) (hl : ∀ x, IsStraight ((P.metric l).toFun x))
  {σ : (∀ k, {B // (N k).term.IsCritical B}) →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  (hσ : ∀ B, Orients (W.limitClass P l B) (σ B)) (hσ' : ∀ B, W.AreSigns o l B (σ B))
include ho hP hN hl hσ hσ'

/-- The signs at an incoming end. -/
private theorem IsCoherent.multiplies_incoming (a : (∀ k, (N k).CriticalClass) → ZMod 2)
    (B : ∀ k, {B // (N k).term.IsCritical B}) {k : κ} (hk : ε k = -1)
    (C : {B // (N k).term.IsCritical B})
    {τ : BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    (hτ : Orients ((N k).limitLines (ε k) (B k) C) τ)
    (hτ' : (N k).cylinder.AreSigns (o₀ k) () (SliceDatum.limitPair C (B k)) τ) :
    Multiplies atTop (W.pieces k) ((-1) ^ (changeDegree ε r d a (fun j => ⟦B j⟧) k ⟦C⟧).val)
      (W.limitClass P l (update B k C)) (σ (update B k C)) (W.limitClass P l B) (σ B)
      ((N k).limitLines (ε k) (B k) C) τ := by
  obtain rfl : ‹DecidableEq κ› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  obtain ⟨U, hU, h⟩ := ho.incoming l B C hk
  have h1 : W.changeSign r d (fun j => ⟦B j⟧) k ⟦C⟧ =
      (-1) ^ (changeDegree ε r d a (fun j => ⟦B j⟧) k ⟦C⟧).val := by
    rw [changeDegree, if_neg (by rw [hk]; norm_num), add_zero]
    rfl
  rw [h1] at h
  refine multiplies_of_isGlued hP hN hl (fun A hA h₁ h₂ => ?_) hU h (hσ _) (hσ' _) (hσ B) (hσ' B)
    hτ hτ'
  exact SliceDatum.mem_near_of_forall hA (R := 1) (fun t y ht => h₂ t y (by rw [hk]; linarith))
    fun t y ht => h₁ t y (by rw [hk]; linarith)

variable {a : (∀ k, (N k).CriticalClass) → ZMod 2} (ha : W.HasParity P a)
include ha

/-- The signs at an outgoing end. -/
private theorem IsCoherent.multiplies_outgoing {k : κ}
    (hd : (N k).cylinder.HasParity ((N k).family Unit) fun x =>
      d k (x (.inl 0)) + d k (x (.inr 0))) (B : ∀ k, {B // (N k).term.IsCritical B})
    (hk : ε k = 1) (C : {B // (N k).term.IsCritical B})
    {τ : BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    (hτ : Orients ((N k).limitLines (ε k) (B k) C) τ)
    (hτ' : (N k).cylinder.AreSigns (o₀ k) () (SliceDatum.limitPair (B k) C) τ) :
    Multiplies atTop (W.pieces k) ((-1) ^ (changeDegree ε r d a (fun j => ⟦B j⟧) k ⟦C⟧).val)
      (W.limitClass P l (update B k C)) (σ (update B k C)) (W.limitClass P l B) (σ B)
      ((N k).limitLines (ε k) (B k) C) τ := by
  obtain rfl : ‹DecidableEq κ› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  obtain ⟨U, hU, h⟩ := ho.outgoing l B C hk
  have h0 : (-1) ^ ((d k ⟦B k⟧ + d k ⟦C⟧) * a fun j => ⟦B j⟧).val *
      W.changeSign r d (fun j => ⟦B j⟧) k ⟦C⟧ =
        (-1) ^ (changeDegree ε r d a (fun j => ⟦B j⟧) k ⟦C⟧).val := by
    rw [changeDegree, if_pos hk, mul_add, ← neg_one_pow_val_mul]
    exact mul_comm _ _
  have h1 := (h.swap (W.isEndSystem.isExhausting_piecesSwap k _ _ _)
    (fun z _ _ S hS hi => hd ((N k).cylinder.near_subset _ z.2.2) hS hi)
    (fun z _ _ S hS hi => ha (W.near_subset _ z.2.2) hS hi)).of_eq (funext fun r =>
      (congrArg Pieces.swap (W.isEndSystem.piecesSwap_eq (ImaginaryForm 4) _ _ r)).trans
        (Pieces.swap_swap _)) (funext fun _ => funext fun _ => funext fun _ => h0)
  refine multiplies_of_isGlued hP hN hl (fun A hA h₁ h₂ => ?_) hU h1 (hσ _) (hσ' _) (hσ B) (hσ' B)
    hτ hτ'
  exact SliceDatum.mem_near_of_forall hA (R := 1) (fun t y ht => h₁ t y (by rw [hk]; linarith))
    fun t y ht => h₂ t y (by rw [hk]; linarith)

variable
  (hd : ∀ k, (N k).cylinder.HasParity ((N k).family Unit) fun x =>
    d k (x (.inl 0)) + d k (x (.inr 0)))
  {τ : ∀ k (_ _ : {B // (N k).term.IsCritical B}),
    BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
  (hτ : ∀ k B C, Orients ((N k).limitLines 1 B C) (τ k B C))
  (hτ' : ∀ k B C, (N k).cylinder.AreSigns (o₀ k) () (SliceDatum.limitPair B C) (τ k B C))
include hd hτ hτ'

/-- The signs at an end. -/
private theorem IsCoherent.multiplies (B : ∀ k, {B // (N k).term.IsCritical B}) (k : κ)
    (C : {B // (N k).term.IsCritical B}) :
    Multiplies atTop (W.pieces k) ((-1) ^ (changeDegree ε r d a (fun j => ⟦B j⟧) k ⟦C⟧).val)
      (W.limitClass P l (update B k C)) (σ (update B k C)) (W.limitClass P l B) (σ B)
      ((N k).limitLines (ε k) (B k) C) (if ε k = 1 then τ k (B k) C else τ k C (B k)) := by
  have h1 := SliceDatum.orients_limitLines (W.sign_mul_self k) (hτ k) (B k) C
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hk | hk
  · exact ho.multiplies_outgoing hP hN hl hσ hσ' ha (hd k) B hk C h1
      (SliceDatum.areSigns_outgoing (hτ' k) (B k) C hk)
  · exact ho.multiplies_incoming hP hN hl hσ hσ' a B hk C h1
      (SliceDatum.areSigns_incoming (hτ' k) (B k) C hk)

/-- **Coherent orientations** give coherent signs of the classes of operators with given limits. -/
theorem IsCoherent.hasCoherentSigns :
    HasCoherentSigns atTop W.pieces (W.limitClass P l) σ (fun k => (N k).limitLines (ε k))
      (fun k B C => if ε k = 1 then τ k B C else τ k C B)
      fun B k C => (-1) ^ (changeDegree ε r d a (fun j => ⟦B j⟧) k ⟦C⟧).val := by
  refine InstantonKnot.AreEndCuts.hasCoherentSigns (D := P.operator l 0)
    (K := fun k => (N k).limitLine) (𝒟₀ := fun k => (N k).limitLines (ε k)) W.areEndCuts
    (fun k => W.hasCylinder k (hN k)) (hasEnds hN hP hl) hσ
    (fun k B C => SliceDatum.orients_limitLines (W.sign_mul_self k) (hτ k) B C)
    (ho.multiplies hP hN hl hσ hσ' ha hd hτ hτ') fun B k => ?_
  rw [changeDegree, CharTwo.add_self_eq_zero, zero_mul, ZMod.val_zero, pow_zero]

end Coherent

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
