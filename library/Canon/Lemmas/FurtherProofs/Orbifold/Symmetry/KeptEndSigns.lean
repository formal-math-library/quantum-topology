/-
Automorphisms keep the signs of operators over a cylinder with a small weight.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SmallWeightClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedLabels
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving.Glueing
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SignContinuation

/-!
# Automorphisms keep the signs for small weights

The signs of the operators which orient critical connections belong to operators over a cylinder
with a small exponential weight.  They continue the signs of the limits without a weight.  An
automorphism of the bundle of a slice which keeps the signs of the limits keeps these signs, too.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsCylinderAction.carriesTerm_complexPart`: complex linear
  parts.
* `FurtherProofs.Orbifold.SliceDatum.AreContinuedSigns.isMultiple_carried`: **automorphisms keep
  the signs** for small weights.
-/

open scoped Manifold Quaternion
open Set Filter MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open FurtherProofs.InstantonKnot (BorderFunction CarriesTerm ImaginaryForm IsMultiple IsNormalLine
  IsOperatorClass Orients OrientsMoving carried complexSigns corner corner_carried
  exists_isMultiple_mul isInvertible_carried)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.SliceDatum

section Terms

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {D : Module.End ℝ S}
  {U : S ≃ₗᵢ[ℝ] S} {b b' : Completion S →L[ℝ] Completion S}

/-- Multiples of the identity are carried along. -/
theorem _root_.FurtherProofs.InstantonKnot.CarriesTerm.sub_smul_id (h : CarriesTerm D U b b')
    (δ : ℝ) : CarriesTerm D U (b - δ • .id ℝ _) (b' - δ • .id ℝ _) := fun u => by
  change b' (U u) - δ • (U u : Completion S) + D (U u) =
    completionCongr U (b u - δ • (u : Completion S) + D u)
  rw [sub_add_eq_add_sub, h u, sub_add_eq_add_sub, map_sub, map_smul, completionCongr_coe]

/-- Signs which agree with third ones agree. -/
private theorem eq_one_of_isMultiple {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {𝒟 : Set (E →L[ℝ] F)} (h : IsOperatorClass 𝒟)
    {σ τ γ : BorderFunction E F} (hσ : Orients 𝒟 σ) {e : ℤ} (he : IsMultiple e 𝒟 σ τ)
    (h1 : IsMultiple 1 𝒟 σ γ) (h2 : IsMultiple 1 𝒟 τ γ) : e = 1 := by
  obtain ⟨p, q, S, hS, i⟩ := h.exists_isInvertible
  have h3 := hσ.mul_self hS i
  have h4 := (he S hS i).symm.trans ((one_mul _).symm.trans ((h2 S hS i).symm.trans (h1 S hS i)))
  exact mul_right_cancel₀ (left_ne_zero_of_mul (h3.trans_ne one_ne_zero)) h4

end Terms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J}

section Carried

variable {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (h : N.bundle.IsTurn N.bundle u c)
  {a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hab : N.IsCylinderAction u a b)
  {Φ : SmoothSection N.bundle.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection N.bundle.imaginaryPairs}
  (hΦ : ∀ v y, (Φ v y).1.fst = (u y).symm (v y).1.fst ∧
    ∀ i, (Φ v y).1.snd i = (u y).symm ((v y).1.snd i))
include h hab hΦ

/-- **Complex linear parts** of terms which correspond. -/
theorem IsCylinderAction.carriesTerm_complexPart (v : N.UnitForm) {β β' : N.ZeroTerm}
    (hβ : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator Φ β β') :
    CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator Φ (v.complexPart β)
      (v.complexPart β') := by
  have h1 {β β' : N.ZeroTerm} (hβ : CarriesTerm
      N.bundle.isParallelSymbol_imaginaryPairs.operator Φ β β')
      (K : N.bundle.cylinder.imaginaryForms.jets) :
      N.line (.const ℝ β') (a K) = b (N.line (.const ℝ β) K) :=
    hab.line_apply h hΦ (fun _ => hβ) K
  obtain ⟨γ, hγ⟩ := hβ.exists_term (v.complexPart β)
  have h2 : γ = v.complexPart β' := by
    refine injective_line_const (ContinuousLinearMap.ext fun K => ?_)
    obtain ⟨K, rfl⟩ := a.surjective K
    refine (h1 hγ K).trans (Eq.trans ?_ (v.line_complexPart _ _).symm)
    rw [v.line_complexPart, map_smul, map_sub, hab.lpStructure_apply h, ← h1 hβ, ← h1 hβ,
      hab.jetStructure_apply h]
  exact h2 ▸ hγ

variable {D : N.NormalSigns} (hD : D.IsKeptBy u) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
  {ς : Icc 0 δ₀ → LabelSigns D.unitForm}
  (h₀ : ∀ s t, IsMultiple 1 (N.lines (-1) s.term t.term) (D.signs s t)
    (ς ⟨0, left_mem_Icc.2 hδ₀⟩ s t))
  (hς : ∀ s t, ∃ K, OrientsMoving K (fun δ : Icc 0 δ₀ => N.lines (-1) (s.weightedTerm δ)
    (t.weightedTerm δ)) fun δ => ς δ s t)

omit h hab hΦ in
private theorem carriesTerm_weightedTerm {s s' : Label D.unitForm} (hs : N.CarriesLabel u s s')
    (hs' : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator Φ s.term s'.term) (δ : ℝ) :
    CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator Φ (s.weightedTerm δ)
      (s'.weightedTerm δ) := by
  rcases s with B | C <;> rcases s' with B' | C'
  · exact hs'.sub_smul_id δ
  · exact hs.elim
  · exact hs.elim
  · exact hs'

include hD h₀ hς in
/-- **Signs which are continued** from signs which are kept. -/
private theorem isMultiple_weightedTerm {s t s' t' : Label D.unitForm} (hs : N.CarriesLabel u s s')
    (ht : N.CarriesLabel u t t')
    (hs' : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator Φ s.term s'.term)
    (ht' : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator Φ t.term t'.term)
    (δ : Icc 0 δ₀) : IsMultiple 1 (N.lines (-1) (s.weightedTerm δ) (t.weightedTerm δ)) (ς δ s t)
      ((ς δ s' t').carried a.symm b.symm) := by
  obtain ⟨K, hK⟩ := hς s t
  obtain ⟨K', hK'⟩ := hς s' t'
  have : Nonempty (Icc 0 δ₀) := ⟨δ⟩
  obtain ⟨r, -, h1⟩ := hK.exists_isMultiple_carried hK' (e := id) (a := a) (b := fun _ => b)
    (fun δ T hT => hab.comp_comp_mem_lines h hΦ (carriesTerm_weightedTerm hs hs' δ)
      (carriesTerm_weightedTerm ht ht' δ) hT) fun z₀ z₁ => by
        have h1 : Continuous fun t : ℝ => projIcc 0 δ₀ hδ₀ (z₀ + t * (z₁ - z₀)) := by fun_prop
        exact ⟨_, h1, h1, continuous_const, by simp, by simp⟩
  let z : Icc 0 δ₀ := ⟨0, left_mem_Icc.2 hδ₀⟩
  obtain ⟨p, q, S, hS, i⟩ := (hK.isOperatorClass z).exists_isInvertible
  have h2 := (hK.orients z).mul_self hS i
  have h3 : corner S ∈ N.lines (-1) s.term t.term := by
    rwa [← s.weightedTerm_zero, ← t.weightedTerm_zero]
  have h4 {s s' : Label D.unitForm} (hs : CarriesTerm
      N.bundle.isParallelSymbol_imaginaryPairs.operator Φ s.term s'.term) :
      N.line (.const ℝ s'.term) ∘L a.toContinuousLinearMap =
        b.toContinuousLinearMap ∘L N.line (.const ℝ s.term) :=
    ContinuousLinearMap.ext fun K => (ContinuousLinearMap.comp_apply ..).trans
      (hab.line_apply h hΦ (β := .const ℝ s.term) (β' := .const ℝ s'.term) (fun _ => hs) K)
  have h5 := hD a b hab.toForm_apply hab.jetValue_apply s t s' t' hs ht (h4 hs') (h4 ht') S h3 i
  have h6 := h₀ s' t' (carried a b S) (by
    rw [corner_carried]
    exact hab.comp_comp_mem_lines h hΦ hs' ht' h3) (isInvertible_carried i)
  have h7 := h₀ s t S h3 i
  have h8 := h1 z S hS i
  have h9 : r * ς z s t S = 1 * ς z s t S :=
    h8.symm.trans (h6.trans ((congrArg (1 * ·) h5).trans (congrArg (1 * ·) h7.symm)))
  have h10 : r = 1 := mul_right_cancel₀ (left_ne_zero_of_mul (h2.trans_ne one_ne_zero)) h9
  exact h10 ▸ h1 δ

end Carried

section Compare

variable {v : N.UnitForm} {σ : LabelSigns v} {ε₀ ε : ℝ} {ς : ℝ → N.EndLabel → N.EndLabel →
    BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (h : AreContinuedSigns σ ε₀ ς)
  (hε : ε ∈ Ioc 0 ε₀)
include h hε

/-- The ends with a small weight as limits. -/
private theorem exists_labels : ∃ m : N.EndLabel → Label v, (∀ B, m (.inl B) = .inl B) ∧
    (∀ B, ∃ C, m (.inr B) = .inr C) ∧ ∀ s, (m s).weightedTerm ε = endTerm v ε s :=
  ⟨Sum.map id fun B => ⟨endTerm v ε (.inr B), h.areEndSigns.isInvertible hε _,
    line_endTerm_comp_jetStructure ε B⟩, fun _ => rfl, fun _ => ⟨_, rfl⟩,
      Sum.rec (fun _ => rfl) fun _ => rfl⟩

variable {ς₁ : Icc 0 ε → LabelSigns v}
  (h₁ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts (-1) (by norm_num) a)
    (fun s t : Label v => N.lines (-1) (s.weightedTerm ε) (t.weightedTerm ε)) N.conjugateJets
    N.conjugateLp (range .inr) (fun _ _ => complexSigns v.jetStructure v.lpStructure)
      (ς₁ ⟨ε, right_mem_Icc.2 hε.1.le⟩))
  (h₀ : ∀ s t, IsMultiple 1 (N.lines (-1) s.term t.term) (σ s t)
    (ς₁ ⟨0, left_mem_Icc.2 hε.1.le⟩ s t))
  (hς : ∀ s t, ∃ K, OrientsMoving K (fun δ : Icc 0 ε => N.lines (-1) (s.weightedTerm δ)
    (t.weightedTerm δ)) fun δ => ς₁ δ s t) {m : N.EndLabel → Label v}
  (hm : ∀ B, m (.inl B) = .inl B) (hm' : ∀ B, ∃ C, m (.inr B) = .inr C)
  (hmε : ∀ s, (m s).weightedTerm ε = endTerm v ε s)
include h₁ h₀ hς hm hm' hmε

/-- **Signs for a small weight** which continue the same signs differ at most by one sign at the
operators which are complex linear early. -/
private theorem exists_isMultiple_endLines : ∃ κ : ℤ, κ ≠ 0 ∧ ∀ B, IsMultiple κ
    (endLines v ε (.inl B) (.inr B)) (ς ε (.inl B) (.inr B))
      (ς₁ ⟨ε, right_mem_Icc.2 hε.1.le⟩ (m (.inl B)) (m (.inr B))) := by
  have hi := h.areEndSigns.isInvertible hε
  have hn := h.areEndSigns.isNormalLine hε
  have hd (s t : N.EndLabel) : N.lines (-1) ((m s).weightedTerm ε) ((m t).weightedTerm ε) =
      endLines v ε s t := congrArg₂ (N.lines (-1)) (hmε s) (hmε t)
  have hg (r s t : N.EndLabel) : ∀ᶠ a : Ioi (0 : ℝ) in atTop,
      InstantonKnot.IsGlueing atTop (fun b : Ioi (0 : ℝ) => N.cuts (-1) (by norm_num) a b)
        (endLines v ε r t) (endLines v ε r s) (endLines v ε s t) :=
    .of_forall fun a => isGlueing_lines (by norm_num) hi a r s t
  obtain ⟨ρ, hρ, h1⟩ := exists_isMultiple_mul hg hn.orients
    (τ := fun s t => ς₁ ⟨ε, right_mem_Icc.2 hε.1.le⟩ (m s) (m t))
    (fun s t => hd s t ▸ h₁.orients (m s) (m t)) hn.multiplies
    fun r s t => by
      have h2 := h₁.multiplies (m r) (m s) (m t)
      simp only [hd] at h2
      exact h2
  have hc (s t : N.EndLabel) : IsOperatorClass (endLines v ε s t) :=
    (isGlueing_lines (by norm_num) hi 0 s s t).whole
  -- critical connections
  have h2 (X Y : {B // N.term.IsCritical B}) : ρ (.inl X) * ρ (.inl Y) = 1 := by
    obtain ⟨K, hK⟩ := (h.mono hε.1 hε.2).orientsMoving X Y
    obtain ⟨K', hK'⟩ := hς (.inl X) (.inl Y)
    have : PreconnectedSpace (Icc 0 ε) := Subtype.preconnectedSpace isPreconnected_Icc
    have h3 := hK'.isMultiple (hK.of_isMoving hK'.toIsMoving) (c := 1)
      (z₀ := ⟨0, left_mem_Icc.2 hε.1.le⟩) (fun p q S hS i => by
        have h4 := h.isMultiple X Y S hS i
        have h5 := h₀ (.inl X) (.inl Y) S (by
          rwa [← Label.weightedTerm_zero, ← Label.weightedTerm_zero]) i
        exact (h4.trans h5.symm).trans (one_mul _).symm) ⟨ε, right_mem_Icc.2 hε.1.le⟩
    refine eq_one_of_isMultiple (hc _ _) (hn.orients _ _) (h1 (.inl X) (.inl Y)) (.refl _ _) ?_
    simp only [hm]
    exact h3
  have h3 (X Y : {B // N.term.IsCritical B}) : ρ (.inr X) * ρ (.inr Y) = 1 := by
    have h4 (X : {B // N.term.IsCritical B}) : m (.inr X) ∈ range (.inr : _ → Label v) :=
      (hm' X).imp fun _ => Eq.symm
    refine eq_one_of_isMultiple (hc _ _) (hn.orients _ _) (h1 (.inr X) (.inr Y))
      (hn.eq_given (mem_range_self _) (mem_range_self _)) ?_
    rw [← hd]
    exact h₁.eq_given (h4 X) (h4 Y)
  rcases isEmpty_or_nonempty {B // N.term.IsCritical B} with _ | ⟨⟨X⟩⟩
  · exact ⟨1, one_ne_zero, isEmptyElim⟩
  have h4 (s : N.EndLabel) : ρ s ≠ 0 := left_ne_zero_of_mul ((hρ s).trans_ne one_ne_zero)
  refine ⟨ρ (.inl X) * ρ (.inr X), mul_ne_zero (h4 _) (h4 _), fun B => ?_⟩
  have h5 {s t : N.EndLabel} (hst : ρ s * ρ t = 1) : ρ s = ρ t :=
    mul_right_cancel₀ (h4 t) (hst.trans (hρ t).symm)
  rw [h5 (h2 X B), h5 (h3 X B)]
  exact h1 _ _

end Compare

/-- **Automorphisms keep the signs** for small weights which orient critical connections. -/
theorem AreContinuedSigns.isMultiple_carried {D : N.NormalSigns} {ε₀ ε : ℝ}
    {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (h : AreContinuedSigns D.signs ε₀ ς)
    (hε : ε ∈ Ioc 0 ε₀) (hN : N.term.IsRegular) {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {hu : N.bundle.IsTurn N.bundle u c}
    (hk : hu.Keeps N.term.toFun) (hD : D.IsKeptBy u)
    {a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets}
    {b : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hab : N.IsCylinderAction u a b)
    {B B' : {B // N.term.IsCritical B}} (hB : hu.carry B.1 = B'.1) :
    IsMultiple 1 (endLines D.unitForm ε (.inl B) (.inr B)) (ς ε (.inl B) (.inr B))
      ((ς ε (.inl B') (.inr B')).carried a.symm b.symm) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := hu.exists_carriesTerm hk
  obtain ⟨ς₁, k1, k2, k3⟩ := exists_weightedSigns (by norm_num) hε.1.le (fun δ hδ s => by
    rcases s with B | C
    · exact h.isInvertible_line hN ⟨hδ.1, hδ.2.trans hε.2⟩ B
    · exact C.2.1) (D.areNormalSigns.isNormalLine (by norm_num))
  obtain ⟨m, hm, hm', hmε⟩ := exists_labels h hε
  obtain ⟨κ, hκ, h1⟩ := exists_isMultiple_endLines h hε (k1 ⟨ε, right_mem_Icc.2 hε.1.le⟩) k2 k3 hm
    hm' hmε
  have h2 : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator Φ
      (N.term.limitTerm B.2.1) (N.term.limitTerm B'.2.1) := by
    have h3 := hΦ' B.2.1
    simpa only [hB] using h3
  have h3 : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator Φ
      (endTerm D.unitForm ε (.inr B)) (endTerm D.unitForm ε (.inr B')) :=
    (hab.carriesTerm_complexPart hu hΦ D.unitForm h2).sub_smul_id ε
  have h4 (X : {B // N.term.IsCritical B}) :
      (m (.inr X)).term = endTerm D.unitForm ε (.inr X) := by
    obtain ⟨C, hC⟩ := hm' X
    rw [← hmε, hC]
    rfl
  have h5 := isMultiple_weightedTerm hu hab hΦ hD hε.1.le k2 k3 (s := m (.inl B)) (t := m (.inr B))
    (s' := m (.inl B')) (t' := m (.inr B')) (by rw [hm, hm]; exact ⟨c, hu, hB⟩) (by
      obtain ⟨C, hC⟩ := hm' B
      obtain ⟨C', hC'⟩ := hm' B'
      rw [hC, hC']
      trivial) (by rw [hm, hm]; exact h2) (by rw [h4, h4]; exact h3) ⟨ε, right_mem_Icc.2 hε.1.le⟩
  intro p q S hS i
  have h6 := h5 S (by rw [hmε, hmε]; exact hS) i
  have h7 := h1 B S hS i
  have h8 := h1 B' (carried a b S) (by
    rw [corner_carried]
    exact hab.comp_comp_mem_lines hu hΦ (h2.sub_smul_id ε) h3 hS) (isInvertible_carried i)
  have h9 := mul_left_cancel₀ hκ (h8.symm.trans (h6.trans ((one_mul _).trans h7)))
  exact h9.trans (one_mul _).symm

end FurtherProofs.Orbifold.SliceDatum
