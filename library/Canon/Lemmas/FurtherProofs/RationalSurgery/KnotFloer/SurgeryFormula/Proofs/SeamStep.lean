/-
The inputs of one step of the seam at prescribed paths and families.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.HookCoefficients
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.MiddleMoveQuadruple
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamBack

/-!
# One step of the seam at prescribed paths

In a quadruple read at `(w, w, z)` whose corners are cycles with unit product at generic choices,
paths of the five pairs other than that of the move, in generic sets, leave generic sets for the
families of the two triples that end at the cores, and families in them give the inputs of the
move with the zero homotopy of corners.  Where the move back is generically injective, paths of
its two pairs leave a move that reflects boundaries.  These are the steps in the shape that the
seam at generic choices takes.

## Main results

* `KnotFloer.SurgeryFormula.exists_generic_forward`: the move.
* `KnotFloer.SurgeryFormula.IsGenericallyInjective.exists_generic_back`: the move back.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
  FloerAnalysis.FlavourLevels
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {M : MultiDiagram 4}

/-- **The move at prescribed paths and families.** -/
theorem exists_generic_forward [Fact (1 ≤ (3 : ℝ≥0∞))] (Δ : MultiAnalyticData M)
    (I : MinusParity.SystemInputs) (hk : M.k = 1) (hadm : M.IsAdmissible)
    (hfacts : Plus.HasPlusTriangleFacts) (m₀ : Fin M.k) {w z : M.Surface} (hwm : M.w m₀ = w)
    (hz : ∀ i, z ∉ circleSet (M.curve i))
    {T : Set M.Surface} (hT : IsPreconnected T) (hwT : w ∈ T) (hzT : z ∈ T)
    (hTd : ∀ i, i ≠ 3 → Disjoint T (circleSet (M.curve i))) {N : ℕ}
    {μ : Gen (M.curve 1) (M.curve 2)} {θ' : Gen (M.curve 1) (M.curve 3)}
    {θ'' : Gen (M.curve 2) (M.curve 3)}
    (hprod : ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∃ P₁₂ P₂₃ P₁₃ : M.PathOn → Prop,
      (Δ.pairData 1 2 (by decide)).HoldsForGenericPath P₁₂ ∧
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath P₂₃ ∧
      (Δ.pairData 1 3 (by decide)).HoldsForGenericPath P₁₃ ∧
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
        (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
        P₁₂ J₁ → P₂₃ J₂ → P₁₃ J₃ →
        (∀ y, discSum (twistedValue N 0) (M.curve 1) (M.curve 2) ![w, w, z] J₁ μ y = 0) ∧
        (∀ y, discSum (twistedValue N 0) (M.curve 1) (M.curve 3) ![w, w, z] J₃ θ' y = 0) ∧
        (∀ y, discSum (twistedValue N 0) (M.curve 2) (M.curve 3) ![w, w, z] J₂ θ'' y = 0) ∧
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ M.curve 1) (range ∘ M.curve 2)
            (range ∘ M.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Q →
          ∃ L, Q L ∧ ∀ [DecidableEq (Gen (M.curve 1) (M.curve 3))] v,
            triangleSum (twistedValue N 0) (M.curve 1) (M.curve 2) (M.curve 3) ![w, w, z] L μ θ'' v
              = if v = θ' then 1 else 0) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∃ G₁ G₁' G₂ G₂' G₃ : M.PathOn → Prop,
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath G₁ ∧
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath G₁' ∧
      (Δ.pairData 1 3 (by decide)).HoldsForGenericPath G₂ ∧
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath G₂' ∧
      (Δ.pairData 0 3 (by decide)).HoldsForGenericPath G₃ ∧
      ∀ J₁ ∈ O, ∀ J₁' ∈ O, ∀ J₂ ∈ O, ∀ J₂' ∈ O, ∀ J₃ ∈ O,
        (Δ.pairData 0 1 (by decide)).IsPath J₁ → (Δ.pairData 0 2 (by decide)).IsPath J₁' →
        (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 2 3 (by decide)).IsPath J₂' →
        (Δ.pairData 0 3 (by decide)).IsPath J₃ →
        G₁ J₁ → G₁' J₁' → G₂ J₂ → G₂' J₂' → G₃ J₃ → ∃ F F' : M.FamilyOn → Prop,
        HoldsForGenericTriangleFamily (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ F ∧
        HoldsForGenericTriangleFamily (range ∘ M.curve 0) (range ∘ M.curve 2) (range ∘ M.curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric J₁' J₂' J₃ F' ∧
        ∀ K₄ K₂, F K₄ → F' K₂ → ∀ [Fintype (Gen (M.curve 1) (M.curve 2))]
          [Fintype (Gen (M.curve 1) (M.curve 3))] [DecidableEq (Gen (M.curve 1) (M.curve 3))],
        ∃ (Jm : M.PathOn) (K₁ K₃ : M.FamilyOn)
          (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
            TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x)
          (e : Unit → Gen (M.curve 1) (M.curve 3) → TwistedRing N 0),
          MiddleMoveInputs N 0 (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) ![w, w, z]
            J₁ Jm J₂' J₁' J₂ J₃ K₁ K₂ K₃ K₄ Jr (fun _ : Unit => μ) (fun _ => θ') (fun _ => θ'')
            (fun _ => 0) e ∧
          ∀ y, IsEffective (e () y) := by
  classical
  subst hwm
  obtain ⟨S, hS, hinputs⟩ := exists_generic_middleMoveInputs Δ I hk hadm hfacts m₀
    (w := M.w m₀) (fun i => M.w_notMem m₀ i) hz hT hwT hzT hTd
  obtain ⟨O, hO, P₁₂, P₂₃, P₁₃, h₁₂, h₂₃, h₁₃, hP⟩ := hprod
  refine ⟨O, hO, S 0 1 (by decide), S 0 2 (by decide),
    fun J => ∀ b : Bool, if b then S 1 3 (by decide) J else P₁₃ J,
    fun J => ∀ b : Bool, if b then S 2 3 (by decide) J else P₂₃ J, S 0 3 (by decide),
    hS 0 1 _, hS 0 2 _,
    (Δ.pairData 1 3 (by decide)).holdsForGenericPath_forall (fun b => by
      cases b
      exacts [h₁₃, hS 1 3 _]),
    (Δ.pairData 2 3 (by decide)).holdsForGenericPath_forall (fun b => by
      cases b
      exacts [h₂₃, hS 2 3 _]),
    hS 0 3 _, ?_⟩
  intro J₁ o₁ J₁' o₁' J₂ o₂ J₂' o₂' J₃ o₃ p₁ p₁' p₂ p₂' p₃ g₁ g₁' g₂ g₂' g₃
  -- the path of the move
  obtain ⟨J', hJ'⟩ := HS.exists_paths Δ hO
    (fun (b : Bool) i j h J => if b then S i j h J else i = 1 ∧ j = 2 → P₁₂ J) fun b i j h => by
    cases b
    · by_cases e : i = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e
        obtain ⟨U, hU, hd, hUP⟩ := h₁₂
        exact ⟨U, hU, hd, fun J hJ _ => hUP J hJ⟩
      · exact HS.holdsForGenericPath_of_forall _ fun _ he => absurd he e
    · exact hS i j h
  obtain ⟨oJ, pJ, gJ⟩ := hJ' 1 2 (by decide)
  have gS : S 1 2 (by decide) (J' 1 2) := by simpa using gJ true
  have gS₂ : S 1 3 (by decide) J₂ := by simpa using g₂ true
  have gS₂' : S 2 3 (by decide) J₂' := by simpa using g₂' true
  let J : Fin 4 → Fin 4 → M.PathOn := fun i j =>
    if i = 0 ∧ j = 1 then J₁ else if i = 0 ∧ j = 2 then J₁' else if i = 0 ∧ j = 3 then J₃
    else if i = 1 ∧ j = 3 then J₂ else if i = 2 ∧ j = 3 then J₂' else J' i j
  have hJ : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j) ∧ S i j h (J i j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | exact ⟨p₁, g₁⟩
      | exact ⟨p₁', g₁'⟩
      | exact ⟨p₃, g₃⟩
      | exact ⟨p₂, gS₂⟩
      | exact ⟨p₂', gS₂'⟩
      | exact ⟨pJ, gS⟩
  obtain ⟨hμ, hθ', hθ'', hQ⟩ := hP (J' 1 2) oJ J₂' o₂' J₂ o₂ pJ p₂' p₂
    (gJ false ⟨rfl, rfl⟩) (by simpa using g₂' false) (by simpa using g₂ false)
  obtain ⟨F, hF, hin⟩ := hinputs J hJ
  refine ⟨F 0 1 3, F 0 2 3, hF 0 1 3 (by decide) (by decide), hF 0 2 3 (by decide) (by decide),
    fun K₄ K₂ hK₄ hK₂ _ _ _ => ?_⟩
  obtain ⟨L₃, hL₃, hsum⟩ := hQ (F 1 2 3) (hF 1 2 3 (by decide) (by decide))
  obtain ⟨L', hL'⟩ := HS.exists_families Δ (fun i j h => (hJ i j h).1) (fun _ : Unit => F)
    fun _ i j l a b => hF i j l a b
  let L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn := fun i j l =>
    if i = 0 ∧ j = 1 ∧ l = 3 then K₄ else if i = 0 ∧ j = 2 ∧ l = 3 then K₂
    else if i = 1 ∧ j = 2 ∧ l = 3 then L₃ else L' i j l
  have hL : ∀ i j l, i < j → j < l → F i j l (L i j l) := by
    intro i j l a b
    fin_cases i <;> fin_cases j <;> fin_cases l <;> first
      | exact absurd a (by decide)
      | exact absurd b (by decide)
      | exact hK₄
      | exact hK₂
      | exact hL₃
      | exact hL' () 0 1 2 (by decide) (by decide)
  obtain ⟨Jr, h⟩ := hin L hL (N := N) (m := 0) (θ := fun _ : Unit => μ) (θ' := fun _ : Unit => θ')
    (θ'' := fun _ : Unit => θ'') (ℓ := fun _ => 0) (e := fun _ _ => 0)
    (fun y => by rw [Fintype.sum_unique]; exact hμ y) (fun _ => hθ') (fun _ => hθ'')
    fun _ v => by
      rw [Fintype.sum_unique]
      refine (hsum v).trans ?_
      simp [AddMonoidAlgebra.one_def]
  exact ⟨_, _, _, Jr, _, h, fun _ => isEffective_zero⟩

/-- **The move back at prescribed paths.** -/
theorem IsGenericallyInjective.exists_generic_back [Fact (1 ≤ (3 : ℝ≥0∞))]
    {Δ : MultiAnalyticData M} {θ : M.Generator 1 2} (hinj : IsGenericallyInjective Δ θ)
    (I : MinusParity.SystemInputs) (hk : M.k = 1) (hadm : M.IsAdmissible)
    (hfacts : Plus.HasPlusTriangleFacts) (m₀ : Fin M.k) {w z : M.Surface} (hwm : M.w m₀ = w)
    (hz : ∀ i, z ∉ circleSet (M.curve i))
    {T : Set M.Surface} (hT : IsPreconnected T) (hwT : w ∈ T) (hzT : z ∈ T)
    (hTd : ∀ i, i ≠ 3 → Disjoint T (circleSet (M.curve i))) {N : ℕ} (hN : 0 < N) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∃ G₁ G₂ : M.PathOn → Prop,
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath G₁ ∧
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath G₂ ∧
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
        (Δ.pairData 0 2 (by decide)).IsPath J₂ → G₁ J₁ → G₂ J₂ →
        ∀ [Fintype (Gen (M.curve 0) (M.curve 1))] [Fintype (Gen (M.curve 0) (M.curve 2))],
        ∃ (Jm : M.PathOn) (K : M.FamilyOn),
          TriangleEnds (baseValue N) (M.curve 0) (M.curve 1) (M.curve 2) ![w, w, z] J₁ Jm J₂ K ∧
          levelMap (coefficientsAt (middleMoveMap N 0 (M.curve 0) (M.curve 1) (M.curve 2)
                ![w, w, z] K fun _ : Unit => θ)) Flavour.hat.levels ∘ₗ
              levelMap (coefficientsAt (middleDifferential N 0 (M.curve 0) (M.curve 1)
                ![w, w, z] J₁)) Flavour.hat.levels =
            levelMap (coefficientsAt (middleDifferential N 0 (M.curve 0) (M.curve 2)
                ![w, w, z] J₂)) Flavour.hat.levels ∘ₗ
              levelMap (coefficientsAt (middleMoveMap N 0 (M.curve 0) (M.curve 1) (M.curve 2)
                ![w, w, z] K fun _ : Unit => θ)) Flavour.hat.levels ∧
          ∀ v, levelMap (coefficientsAt (middleDifferential N 0 (M.curve 0) (M.curve 1)
              ![w, w, z] J₁)) Flavour.hat.levels v = 0 →
            levelMap (coefficientsAt (middleMoveMap N 0 (M.curve 0) (M.curve 1) (M.curve 2)
                ![w, w, z] K fun _ : Unit => θ)) Flavour.hat.levels v ∈
              LinearMap.range (levelMap (coefficientsAt (middleDifferential N 0 (M.curve 0)
                (M.curve 2) ![w, w, z] J₂)) Flavour.hat.levels) →
            v ∈ LinearMap.range (levelMap (coefficientsAt (middleDifferential N 0 (M.curve 0)
              (M.curve 1) ![w, w, z] J₁)) Flavour.hat.levels) := by
  subst hwm
  obtain ⟨O, hO, G₁, G, G₂, h₁, h, h₂, hgen⟩ := hinj.exists_backMove I hk hadm hfacts m₀
    (w := M.w m₀) (fun i => M.w_notMem m₀ i) hz hT hwT hzT hTd
  refine ⟨O, hO, G₁, G₂, h₁, h₂, fun J₁ o₁ J₂ o₂ p₁ p₂ g₁ g₂ _ _ => ?_⟩
  obtain ⟨J', hJ'⟩ := HS.exists_paths Δ hO (fun (_ : Unit) i j _ J => i = 1 ∧ j = 2 → G J)
    fun _ i j hij => by
    by_cases e : i = 1 ∧ j = 2
    · obtain ⟨rfl, rfl⟩ := e
      obtain ⟨U, hU, hd, hUP⟩ := h
      exact ⟨U, hU, hd, fun J hJ _ => hUP J hJ⟩
    · exact HS.holdsForGenericPath_of_forall _ fun _ he => absurd he e
  obtain ⟨oJ, pJ, gJ⟩ := hJ' 1 2 (by decide)
  obtain ⟨K, hK⟩ := hgen J₁ o₁ (J' 1 2) oJ J₂ o₂ p₁ pJ p₂ g₁ (gJ () ⟨rfl, rfl⟩) g₂ hN
  exact ⟨_, K, hK⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
