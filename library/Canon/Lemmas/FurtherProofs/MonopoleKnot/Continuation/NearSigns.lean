/-
Signs over a four-manifold near a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LineSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.NearLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GreenSigns

/-!
# Signs over a four-manifold near a cylinder

A four-manifold leads from one datum of monopole Floer theory to another one.  Two operators over
it, with limits `x` and `y`, may be near constant operators over one line.  Over the cylinders over
both ends there are operators from `y` to `x`, and all of them may be near one operator over this
line.  Then their signs are the ratio of the signs of the two operators over the four-manifold.

## Main definition

* `FurtherProofs.InstantonKnot.IsSignBound`: signs within a distance are those of a line.

## Main results

* `FurtherProofs.InstantonKnot.IsGreen.exists_isSignBound`: **there is such a distance.**
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.sign_eq_mul`: **signs near a cylinder.**
-/

open scoped ContDiff
open Function Set Filter MeasureTheory UniformSpace
open private hull_carriedClass_lines from Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GreenSigns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

namespace InstantonKnot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {R : SquarePaths V →L[ℝ] SquarePaths V} {β : V →L[ℝ] V} {p q : ℕ}
  {S : SquarePaths V × (Fin p → ℝ) →L[ℝ] SquarePaths V × (Fin q → ℝ)} {a a' δ : ℝ}

variable (R β S a a' δ) in
/-- The operator `S` over a line has the limits `0` at the beginning and `β` at the end of the time.
If it is glued with the constant operators of `0` or of `β`, the signs agree, and so they do for all
operators within `δ`, also if these do not belong to a line. -/
def IsSignBound : Prop :=
  ∀ (hε : (1 : ℝ) * 1 = 1) (hε' : (-1 : ℝ) * -1 = 1) ⦃T T' S₁ S₂⦄, ‖T - .id ℝ _‖ ≤ δ →
    ‖T' - greenOperator R (.const ℝ β)‖ ≤ δ → ‖S₁ - S‖ ≤ δ → ‖S₂ - S‖ ≤ δ →
    ∀ ⦃𝒟 𝒟₁ 𝒟₂ 𝒟₃ 𝒟₄ ς s r⦄, IsGlueing atTop (timePieces hε a) 𝒟 𝒟₁ 𝒟₂ →
    IsGlueing atTop (timePieces hε' a') 𝒟 𝒟₃ 𝒟₄ → Orients 𝒟 ς → T ∈ 𝒟₁ → corner S₁ ∈ 𝒟₂ →
    T' ∈ 𝒟₃ → corner S₂ ∈ 𝒟₄ →
    HasGluedSign atTop (timePieces hε a) 𝒟 ς (withoutBorder T) S₁ s →
    HasGluedSign atTop (timePieces hε' a') 𝒟 ς (withoutBorder T') S₂ r → s * r = 1

private theorem greenOperator_zero (R : SquarePaths V →L[ℝ] SquarePaths V) :
    greenOperator R (.const ℝ 0) = .id ℝ _ :=
  ContinuousLinearMap.ext fun f => add_eq_left.2 (norm_le_zero_iff.1
    ((norm_fibreMul_le (fun _ => norm_zero.le) (R f)).trans_eq (zero_mul _)))

/-- **Signs near a line** are those of the line, up to some distance. -/
theorem IsGreen.exists_isSignBound [CompleteSpace V] (hR : IsGreen R)
    (hβ : (greenOperator R (.const ℝ β)).IsInvertible) (hS : corner S ∈ greenHull (-1) R β 0)
    (iS : S.IsInvertible) (a a' : ℝ) : ∃ δ > 0, IsSignBound R β S a a' δ := by
  obtain ⟨τ, hτ⟩ := hR.exists_isGreenLine_of_isInvertible (σ := 1) (one_mul 1)
    (β := fun b : Bool => if b then β else 0) (by
      rintro (_ | _)
      · simp only [Bool.false_eq_true, if_false, greenOperator_zero]
        exact ⟨.refl ℝ _, rfl⟩
      · exact hβ)
  have h1 : greenHull (-1) R β 0 = greenHull 1 R 0 β := greenHull_neg rfl
  obtain ⟨δ, hδ, h⟩ := hτ.exists_mul_eq_one (σ' := -1) (by norm_num) (by norm_num) (x := false)
    (y := true) (h1 ▸ hS) iS a a'
  refine ⟨δ, hδ, fun hε hε' T T' S₁ S₂ hT hT' h₁ h₂ => h ?_ hT' h₁ h₂⟩
  simpa only [Bool.false_eq_true, if_false, greenOperator_zero] using hT

/-- Signs which multiply in two ways. -/
private theorem IsSignBound.mul_eq_one (h : IsSignBound R β S a a' δ) {hε : (1 : ℝ) * 1 = 1}
    {hε' : (-1 : ℝ) * -1 = 1} {𝒟 𝒟' 𝒟₁ 𝒟₂ 𝒟₃ 𝒟₄ : Set (SquarePaths V →L[ℝ] SquarePaths V)}
    {ς ς' ς₁ ς₂ ς₃ ς₄ : BorderFunction (SquarePaths V) (SquarePaths V)} {χ χ' : ℤ}
    (g : IsGlueing atTop (timePieces hε a) 𝒟 𝒟₁ 𝒟₂)
    (m : Multiplies atTop (timePieces hε a) χ 𝒟 ς 𝒟₁ ς₁ 𝒟₂ ς₂)
    (g' : IsGlueing atTop (timePieces hε' a') 𝒟' 𝒟₃ 𝒟₄)
    (m' : Multiplies atTop (timePieces hε' a') χ' 𝒟' ς' 𝒟₃ ς₃ 𝒟₄ ς₄) (e : 𝒟' = 𝒟) (e' : ς' = ς)
    (hς : Orients 𝒟 ς) (hχ : χ = 1) (hχ' : χ' = 1) {T T' : SquarePaths V →L[ℝ] SquarePaths V}
    {S₁ S₂ : SquarePaths V × (Fin p → ℝ) →L[ℝ] SquarePaths V × (Fin q → ℝ)}
    (hT : T ∈ 𝒟₁) (iT : T.IsInvertible) (hS₁ : corner S₁ ∈ 𝒟₂) (iS₁ : S₁.IsInvertible)
    (hT' : T' ∈ 𝒟₃) (iT' : T'.IsInvertible) (hS₂ : corner S₂ ∈ 𝒟₄) (iS₂ : S₂.IsInvertible)
    (n : ‖T - .id ℝ _‖ ≤ δ) (n' : ‖T' - greenOperator R (.const ℝ β)‖ ≤ δ) (n₁ : ‖S₁ - S‖ ≤ δ)
    (n₂ : ‖S₂ - S‖ ≤ δ) :
    ς₁ (withoutBorder T) * ς₂ S₁ * (ς₃ (withoutBorder T') * ς₄ S₂) = 1 := by
  subst e e' hχ hχ'
  have h1 := m (withoutBorder T) S₁ hT hS₁ (isInvertible_withoutBorder iT) iS₁
  have h2 := m' (withoutBorder T') S₂ hT' hS₂ (isInvertible_withoutBorder iT') iS₂
  have h3 := h hε hε' n n' n₁ n₂ g g' hς hT hS₁ hT' hS₂ h1 h2
  simpa using h3

section Carried

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {𝒟 : Set (E →L[ℝ] F)}

/-- The signs of a class give signs of the operators which it is carried to. -/
private theorem exists_carried_hull [CompleteSpace G] [CompleteSpace H] {σ : BorderFunction E F}
    [CompleteSpace E] [CompleteSpace F] (h : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ) (a : E ≃L[ℝ] G)
    (b : F ≃L[ℝ] H) : ∃ τ, Orients (hull (carriedClass a b 𝒟)) τ ∧
      ∀ p q (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)), corner S ∈ 𝒟 → S.IsInvertible →
        τ (carried a b S) = σ S := by
  obtain ⟨σ', h3, h4⟩ := hσ.exists_hull h
  refine ⟨σ'.carried a b, ?_, fun p q S hS i => ?_⟩
  · rw [hull_carriedClass]
    exact h3.carried h.hull
  · exact (σ'.carried_apply _ _ S).trans ((h4 S hS i).trans (one_mul _))

private theorem isInvertible_comp_comp (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) (K : E ≃L[ℝ] F) :
    (b.toContinuousLinearMap ∘L K.toContinuousLinearMap ∘L
      a.symm.toContinuousLinearMap).IsInvertible := ⟨(a.symm.trans K).trans b, rfl⟩

/-- Invertible operators have the parity zero. -/
private theorem HasParity.eq_zero {e : ZMod 2} (h : HasParity 𝒟 e) {K : E ≃L[ℝ] F}
    (hK : K.toContinuousLinearMap ∈ 𝒟) : e = 0 :=
  (h (S := withoutBorder K.toContinuousLinearMap) hK
    (isInvertible_withoutBorder ⟨K, rfl⟩)).symm.trans (by simp)

end Carried

/-- No factor belongs to a change of a limit if the operators are invertible. -/
private theorem endSign_eq_one {κ : Type*} {𝓛 : κ → Type*} {ε : κ → ℝ} {d : ∀ k, 𝓛 k → ZMod 2}
    {a : (∀ k, 𝓛 k) → ZMod 2} {x : ∀ k, 𝓛 k} {k : κ} {t : 𝓛 k} (h : a x = 0) :
    endSign ε (fun _ => 0) d a x k t = 1 := by
  simp [endSign, h]

private theorem eq_mul_of_mul_eq_one {a b c d a' b' c' d' : ℤ} (h : a * b * (c * d) = 1)
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') : a' = c' * (d' * b') := by
  subst ha hb hc hd
  exact Int.eq_of_mul_eq_one (Eq.trans (by ring) h)

end InstantonKnot

namespace MonopoleKnot

open InstantonKnot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Slices

variable {N : SliceDatum} {x₀ : N.Label} (h₀ : (N.line (.const ℝ x₀.term)).IsInvertible)
  (A : Completion (SmoothSection N.pairs) ≃L[ℝ] V) {ε : ℝ} (hε : ε * ε = 1)

/-- The signs over the cylinder over an end as signs of operators on paths. -/
private theorem exists_greenSigns_lines [CompleteSpace V] (hN : N.IsRegular) (σ : N.NormalSigns)
    (s t : N.Label) : ∃ τ, Orients (greenHull ε (operatorEquiv A (N.green x₀.term))
      (A.arrowCongr A (s.term - x₀.term)) (A.arrowCongr A (t.term - x₀.term))) τ ∧
      ∀ p q (S : N.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
        Lp PairSpace 2 N.metric.cylinder.volume × (Fin q → ℝ)),
          corner S ∈ N.lines ε hε s.term t.term → S.IsInvertible →
            τ (carried ((SliceDatum.jetPaths h₀).trans (pathEquiv A))
              (N.valuePaths.trans (pathEquiv A)) S) = endSigns ε σ.line s t S := by
  have h1 (s t : N.Label) : IsOperatorClass (N.lines (-1) (by norm_num) s.term t.term) :=
    SliceDatum.isOperatorClass_lines (SliceDatum.isInvertible_line hN.hasRegularLines s)
      (SliceDatum.isInvertible_line hN.hasRegularLines t)
  have h2 : IsOperatorClass (N.lines ε hε s.term t.term) := by
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · rw [SliceDatum.lines_of_neg (ε := -1) (by norm_num) hε (by norm_num)]
      exact h1 t s
    · exact h1 s t
  have h3 := exists_carried_hull h2
    (SliceDatum.orients_endSigns (σ.isNormalLine (by norm_num)) hε s t)
    ((SliceDatum.jetPaths h₀).trans (pathEquiv A)) (N.valuePaths.trans (pathEquiv A))
  rwa [hull_carriedClass_lines h₀ A hε] at h3

private theorem corner_carried_mem {s t : N.Label} {p q : ℕ}
    {S : N.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
      Lp PairSpace 2 N.metric.cylinder.volume × (Fin q → ℝ)}
    (hS : corner S ∈ N.lines ε hε s.term t.term) :
    corner (carried ((SliceDatum.jetPaths h₀).trans (pathEquiv A))
      (N.valuePaths.trans (pathEquiv A)) S) ∈ greenHull ε (operatorEquiv A (N.green x₀.term))
        (A.arrowCongr A (s.term - x₀.term)) (A.arrowCongr A (t.term - x₀.term)) := by
  rw [← hull_carriedClass_lines h₀ A hε, corner_carried]
  exact subset_hull _ (comp_comp_mem_carriedClass hS)

end Slices

namespace SpincBundle.Continuation

open SpincBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum} {W : S.Continuation N N'}
  {ρ : ∀ k, (slices N N' k).metric.FormTerm} {o : FormSigns T}

/-- **Signs near a cylinder.**  The invertible operators `K` and `K'` over a four-manifold have the
limits `x` and `y`.  If `K` is read as the identity, `K'` is near a constant operator over a line.
Let operators `L' k` over the cylinders over the ends lead from `y k` to `x k`, both near one
operator over the line.  Then the signs of `K` and `K'` differ by the signs of these operators. -/
theorem sign_eq_mul [CompleteSpace V] (σ : W.NormalSigns (fun _ => 0) parity (endSigns N N') ρ o)
    {x y : ∀ k, (slices N N' k).Label} {G : T.Metric}
    {K K' : S.pairs.jets ≃L[ℝ] Lp PairSpace 2 T.volume}
    (hK : K.toContinuousLinearMap ∈ W.operators x G)
    (hK' : K'.toContinuousLinearMap ∈ W.operators y G)
    (h₀ : ∀ k, ((slices N N' k).line (.const ℝ (x k).term)).IsInvertible)
    {b : Lp PairSpace 2 T.volume ≃L[ℝ] SquarePaths V}
    {A : ∀ k, Completion (SmoothSection (slices N N' k).pairs) ≃L[ℝ] V} {a : Unit ⊕ Unit → ℝ}
    (hb : ∀ k r, (W.pieces k r).values.IsCarried (timePieces (W.sign_mul_self k) (a k) r) b b
      (b.prodCongr ((slices N N' k).valuePaths.trans (pathEquiv (A k))))
      (b.prodCongr ((slices N N' k).valuePaths.trans (pathEquiv (A k)))))
    {R : SquarePaths V →L[ℝ] SquarePaths V} {β : V →L[ℝ] V} {p q : ℕ}
    {L : SquarePaths V × (Fin p → ℝ) →L[ℝ] SquarePaths V × (Fin q → ℝ)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : IsSignBound R β L (a (.inr ())) (a (.inl ())) δ)
    (hKK' : ‖b.toContinuousLinearMap ∘L K'.toContinuousLinearMap ∘L
      (K.trans b).symm.toContinuousLinearMap - greenOperator R (.const ℝ β)‖ ≤ δ)
    {L' : ∀ k, (slices N N' k).spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
      Lp PairSpace 2 (slices N N' k).metric.cylinder.volume × (Fin q → ℝ)}
    (hL' : ∀ k, corner (L' k) ∈ (slices N N' k).lines (-1) (by norm_num) (y k).term (x k).term)
    (iL' : ∀ k, (L' k).IsInvertible)
    (hL : ∀ k, ‖carried ((SliceDatum.jetPaths (h₀ k)).trans (pathEquiv (A k)))
      ((slices N N' k).valuePaths.trans (pathEquiv (A k))) (L' k) - L‖ ≤ δ) :
    σ.sign x G (withoutBorder K.toContinuousLinearMap) =
      σ.sign y G (withoutBorder K'.toContinuousLinearMap) *
        ((endSigns N N' (.inl ())).line (y (.inl ())) (x (.inl ())) (L' (.inl ())) *
          (endSigns N N' (.inr ())).line (y (.inr ())) (x (.inr ())) (L' (.inr ()))) := by
  have e1 : (1 : ℝ) * 1 = 1 := one_mul 1
  have e2 : (-1 : ℝ) * -1 = 1 := by norm_num
  obtain ⟨ς, h1, h2⟩ := σ.areCoherent.exists_greenSigns isRegular_slices hK h₀ hb
  obtain ⟨g₁, m₁⟩ := h2 (.inr ()) x (y (.inr ()))
  obtain ⟨g₂, m₂⟩ := h2 (.inl ()) y (x (.inl ()))
  have e3 : update y (.inl ()) (x (.inl ())) = update x (.inr ()) (y (.inr ())) := by
    funext k
    rcases k with ⟨⟩ | ⟨⟩ <;> rfl
  obtain ⟨τ₁, o₁, t₁⟩ := exists_greenSigns_lines (h₀ (.inr ())) (A (.inr ())) e1
    (isRegular_slices (.inr ())) (endSigns N N' (.inr ())) (x (.inr ())) (y (.inr ()))
  obtain ⟨τ₂, o₂, t₂⟩ := exists_greenSigns_lines (h₀ (.inl ())) (A (.inl ())) e2
    (isRegular_slices (.inl ())) (endSigns N N' (.inl ())) (y (.inl ())) (x (.inl ()))
  have p₁ : σ.parity x = 0 := (σ.hasParity x G).eq_zero hK
  have p₂ : σ.parity y = 0 := (σ.hasParity y G).eq_zero hK'
  have h5 : corner (L' (.inr ())) ∈ (slices N N' (.inr ())).lines 1 e1 (x (.inr ())).term
      (y (.inr ())).term := SliceDatum.lines_of_neg e1 e2 rfl _ _ ▸ hL' (.inr ())
  have h3 : b.toContinuousLinearMap ∘L K.toContinuousLinearMap ∘L
      (K.trans b).symm.toContinuousLinearMap = .id ℝ _ := by
    ext f
    simp
  have h4 := h.mul_eq_one g₁ (m₁ o₁ t₁) g₂ (m₂ o₂ t₂) (congrArg (W.valueOperators K b · G) e3)
    (congrArg ς e3) (h1 _).1 (endSign_eq_one p₁) (endSign_eq_one p₂)
    (subset_hull _ (comp_comp_mem_carriedClass hK)) (isInvertible_comp_comp _ _ _)
    (corner_carried_mem (h₀ (.inr ())) (A (.inr ())) e1 h5) (isInvertible_carried (iL' _))
    (subset_hull _ (comp_comp_mem_carriedClass hK')) (isInvertible_comp_comp _ _ _)
    (corner_carried_mem (h₀ (.inl ())) (A (.inl ())) e2 (hL' (.inl ())))
    (isInvertible_carried (iL' _)) (by rw [h3, sub_self, norm_zero]; exact hδ) hKK' (hL _) (hL _)
  exact eq_mul_of_mul_eq_one h4
    ((h1 x).2 0 0 (withoutBorder K.toContinuousLinearMap) hK (isInvertible_withoutBorder ⟨K, rfl⟩))
    ((t₁ _ _ _ h5 (iL' _)).trans
      (congrArg (fun τ : BorderFunction _ _ => τ (L' (.inr ()))) (endSigns_one _ _)))
    ((h1 y).2 0 0 (withoutBorder K'.toContinuousLinearMap) hK'
      (isInvertible_withoutBorder ⟨K', rfl⟩))
    ((t₂ _ _ _ (hL' (.inl ())) (iL' _)).trans
      (congrArg (fun τ : BorderFunction _ _ => τ (L' (.inl ()))) (endSigns_neg_one _ _)))

end SpincBundle.Continuation

end MonopoleKnot

end FurtherProofs
