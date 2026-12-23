/-
Operators with given limits over unions along long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SliceEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AttachedTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionTerms

/-!
# Operators over unions with given limits

Some ends of two manifolds are joined in longer and longer necks.  Let operators of Dirac type over
the two manifolds have limits at the ends which agree on the joined ends.  They are glued to
operators over the union with the limits at the other ends.

## Main definition

* `FurtherProofs.InstantonKnot.MetricSlice.Ends.limitClass`: operators of Dirac type with given
  limits at the ends.

## Main result

* `FurtherProofs.InstantonKnot.MetricSlice.isGlueingAlong`: **operators with given limits** over
  unions.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP (approximable)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricSlice

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {n : ℕ}
  {V₀ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {𝒮 : Type*} {A : 𝒮 → MetricSlice J n} {F₀ : ∀ S, MetricBundle (A S).frame V₀}
  {F : ∀ S, MetricBundle (A S).frame.cylinder V}
  (hF : ∀ S c, (F S).IsIdentification (F S) (translate (A S).Slice c))
  (γ : Fin (n + 1) → V →L[ℝ] Y) (B : V →L[ℝ] V₀) (B' : V₀ →L[ℝ] Y)

private theorem glueF_comp_mem_of_eq {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {P : Pieces E F (E₁ × E₂) (F₁ × F₂)} {C₁ C₁' : E₁ →L[ℝ] F₁} {C₂ C₂' : E₂ →L[ℝ] F₂}
    {C : E →L[ℝ] F} {D : E →L[ℝ] E} (h₁ : C₁ = C₁') (h₂ : C₂ = C₂')
    (h : P.glueF ∘L C₁'.prodMap C₂' ∘L P.cut = C) (hC : C ∘L D ∈ approximable E F) :
    (P.glueF ∘L C₁.prodMap C₂ ∘L P.cut) ∘L D ∈ approximable E F := by
  rwa [h₁, h₂, h]

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M (n + 1)} {κ : Type*} [Fintype κ]
  {N : κ → 𝒮} {ε : κ → ℝ} (W : Ends T (fun k => A (N k)) ε) {G : MetricBundle T V}
  (hG : ∀ k, (F (N k)).IsIdentification G (W.map k))
  (b : ∀ k, Completion (SmoothSection (F₀ (N k))) →L[ℝ] Completion (SmoothSection (F₀ (N k))))

section Terms

set_option maxSynthPendingDepth 3

variable (F) in
/-- The operator with the symbol `γ` over the cylinder over `S`, with the operator `β` on each
slice.  The maps `B` and `B'` compare the values over the cylinder with those over the slice. -/
def limitOperator (S : 𝒮) (β : Completion (SmoothSection (F₀ S)) →L[ℝ]
    Completion (SmoothSection (F₀ S))) : (F S).jets →L[ℝ] Lp Y 2 (A S).frame.cylinder.volume :=
  (F S).diracOperator γ (B'.compLpL 2 _ ∘L (F₀ S).sliceTerm (.const ℝ β) ∘L B.compLpL 2 _)

variable (F) in
/-- The part of order zero. -/
private def zeroTerm (S : 𝒮) (β : Completion (SmoothSection (F₀ S)) →L[ℝ]
    Completion (SmoothSection (F₀ S))) : (F S).jets →L[ℝ] Lp Y 2 (A S).frame.cylinder.volume :=
  (B'.compLpL 2 _ ∘L (F₀ S).sliceTerm (.const ℝ β) ∘L B.compLpL 2 _) ∘L (F S).jetValue

end Terms

/-- The operators with the symbol `γ` whose limits at the ends have the operators `b` on the slices
of the cylinders. -/
def Ends.limitClass : Set (G.jets →L[ℝ] Lp Y 2 T.volume) :=
  endClass atTop (W.pieces Y hF hG) (G.diracOperator γ 0) fun k =>
    limitOperator F γ B B' (N k) (b k)

private theorem Ends.eventually_mem : ∀ᶠ a in atTop, G.diracOperator γ 0 + ∑ k,
    (W.pieces Y hF hG k a).attach (zeroTerm F B B' (N k) (b k)) ∈ W.limitClass hF γ B B' hG b :=
  W.isEndSystem.eventually_add_sum_attach_mem (fun k => hF (N k)) hG (F := fun k => F₀ (N k))

omit [Fintype κ] in
private theorem Ends.isSplitting_zero (k : κ) :
    IsSplitting atTop (W.pieces Y hF hG k) (fun _ => G.diracOperator γ 0)
      ((G.diracOperator γ 0).prodMap ((F (N k)).diracOperator γ 0)) :=
  W.isEndSystem.isSplitting_diracOperator_zero (fun k => hF (N k)) hG k

private theorem Ends.comp_core_mem (t : Lp V 2 T.volume →L[ℝ] Lp Y 2 T.volume) (a : Ioi (0 : ℝ)) :
    (t ∘L G.jetValue) ∘L core (W.pieces Y hF hG) a ∈ approximable G.jets (Lp Y 2 T.volume) :=
  W.isEndSystem.comp_core_mem (fun k => hF (N k)) hG t a

omit [Fintype κ] in
private theorem Ends.isSplitting_of_mem_approximable {C : G.jets →L[ℝ] Lp Y 2 T.volume}
    (hC : C ∈ approximable G.jets (Lp Y 2 T.volume)) (k : κ) :
    IsSplitting atTop (W.pieces Y hF hG k) (fun _ => C) (C.prodMap 0) :=
  W.isEndSystem.isSplitting_of_isSmallFarOut (hF (N k)) (hG k)
    (isSmallFarOut_of_mem_approximable _ hC)

private theorem Ends.exists_sum_eq (a : Ioi (0 : ℝ)) : ∃ t : Lp V 2 T.volume →L[ℝ] Lp Y 2 T.volume,
    ∑ k, (W.pieces Y hF hG k a).attach (zeroTerm F B B' (N k) (b k)) = t ∘L G.jetValue := by
  refine ⟨∑ k, W.isEndSystem.endTerm (fun k => F₀ (N k)) B B' a k (b k), ?_⟩
  rw [ContinuousLinearMap.finsetSum_comp]
  exact Finset.sum_congr rfl fun k _ => (W.isEndSystem.neck k a.2).attach_comp_jetValue _ _ _

end Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L] {T' : MetricFrame I' L (n + 1)}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T'' : MetricFrame I'' R (n + 1)} {s : L → ℝ} {s' : R → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K κ κ' : Type*} {N : K → 𝒮} {N₁ : κ → 𝒮} {N₂ : κ' → 𝒮} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : Ends T' (fun k => A (Sum.elim N N₁ k)) (Sum.elim ε ε₁)}
  {W'' : Ends T'' (fun k => A (Sum.elim N N₂ k)) (Sum.elim ε' ε₂)} {G' : MetricBundle T' V}
  {G'' : MetricBundle T'' V} (hG' : ∀ k, (F (Sum.elim N N₁ k)).IsIdentification G' (W'.map k))
  (hG'' : ∀ k, (F (Sum.elim N N₂ k)).IsIdentification G'' (W''.map k))

section Neck

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M (n + 1)} {W : Ends T (fun k => A (Sum.elim N₁ N₂ k)) (Sum.elim ε₁ ε₂)}
  {r : ℝ} {X : LongNeck T' s T'' s' T r} {G : MetricBundle T V} (hl : G'.IsIdentification G X.left)
  (hl' : G''.IsIdentification G X.right) (a : Ioi (0 : ℝ))

/-- Attached slice terms on joined ends commute with cutting in the neck. -/
private theorem commutes (hX : IsUnion X W' W'' W) (k : K)
    {β β' : Completion (SmoothSection (F₀ (N k))) →L[ℝ] Completion (SmoothSection (F₀ (N k)))}
    (hβ : β' = β) (ha : 3 * a ≤ r) :
    (X.pieces Y hl hl').Commutes
      (((W'.pieces Y hF hG' (.inl k) a).attach (zeroTerm F B B' (N k) β)).prodMap
        ((W''.pieces Y hF hG'' (.inl k) a).attach (zeroTerm F B B' (N k) β'))) := by
  subst hβ
  exact (hX.areSides a.2 k ha).commutes (Ψ := W'.toEnd (.inl k))
    ((neg_mul_neg _ _).trans (W'.sign_mul_self (.inl k)))
    ((neg_mul_neg _ _).trans (W''.sign_mul_self (.inl k))) (F₀ (N k)) B B' β' (hF (N k)) _ _ _ _ _ _

/-- Attached slice terms are limits of operators of finite rank off the ends of the union. -/
private theorem glueF_comp_core_mem [Fintype K] [Fintype κ] [Fintype κ'] (W : Ends T
      (fun k => A (Sum.elim N₁ N₂ k)) (Sum.elim ε₁ ε₂))
    (hG : ∀ k, (F (Sum.elim N₁ N₂ k)).IsIdentification G (W.map k))
    (b₁ : ∀ k, Completion (SmoothSection (F₀ (Sum.elim N N₁ k))) →L[ℝ]
      Completion (SmoothSection (F₀ (Sum.elim N N₁ k))))
    (b₂ : ∀ k, Completion (SmoothSection (F₀ (Sum.elim N N₂ k))) →L[ℝ]
      Completion (SmoothSection (F₀ (Sum.elim N N₂ k)))) (a' : Ioi (0 : ℝ)) :
    ((X.pieces Y hl hl').glueF ∘L
      (∑ k, (W'.pieces Y hF hG' k a).attach (zeroTerm F B B' _ (b₁ k))).prodMap
        (∑ k, (W''.pieces Y hF hG'' k a).attach (zeroTerm F B B' _ (b₂ k))) ∘L
          (X.pieces Y hl hl').cut) ∘L core (W.pieces Y hF hG) a' ∈
      approximable G.jets (Lp Y 2 T.volume) := by
  refine (W'.exists_sum_eq hF B B' hG' b₁ a).elim fun t₁ h₁ => ?_
  refine (W''.exists_sum_eq hF B B' hG'' b₂ a).elim fun t₂ h₂ => ?_
  refine (X.exists_eq_comp_jetValue (W := Y) hl hl' t₁ t₂).elim fun t h => ?_
  exact glueF_comp_mem_of_eq h₁ h₂ h (W.comp_core_mem hF hG t a')

end Neck

variable [Fintype K] [Fintype κ] [Fintype κ'] {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) (n + 1)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, Ends (T i) (fun k => A (Sum.elim N₁ N₂ k)) (Sum.elim ε₁ ε₂)}
  {G : ∀ i, MetricBundle (T i) V} {𝓛 : 𝒮 → Type*} {x : ∀ k, 𝓛 (Sum.elim N N₁ k)}
  {y : ∀ k, 𝓛 (Sum.elim N N₂ k)} {w : ∀ k, 𝓛 (Sum.elim N₁ N₂ k)}
  (b : ∀ S, 𝓛 S → Completion (SmoothSection (F₀ S)) →L[ℝ] Completion (SmoothSection (F₀ S)))

omit [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] [J.Boundaryless] [Fintype K]
  [Fintype κ] [Fintype κ'] in
private theorem isExhausting (hr : Tendsto r l atTop) (hX : ∀ i, IsUnion (X i) W' W'' (W i))
    (hl : ∀ i, G'.IsIdentification (G i) (X i).left)
    (hl' : ∀ i, G''.IsIdentification (G i) (X i).right) :
    IsExhausting l fun i => (X i).pieces Y (hl i) (hl' i) := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · rw [l.filter_eq_bot_of_isEmpty]
    exact ⟨⟨0, eventually_bot⟩, fun _ => tendsto_bot, fun _ => tendsto_bot⟩
  · exact LongNeck.isExhausting_pieces Y X hr (hX i).isEndTime_left.contMDiff.continuous.measurable
      (hX i).isEndTime_right.contMDiff.continuous.measurable hl hl'

/-- **Operators with given limits** over unions. -/
theorem isGlueingAlong (hr : Tendsto r l atTop) (hX : ∀ i, IsUnion (X i) W' W'' (W i))
    (hG : ∀ i k, (F (Sum.elim N₁ N₂ k)).IsIdentification (G i) ((W i).map k))
    (hl : ∀ i, G'.IsIdentification (G i) (X i).left)
    (hl' : ∀ i, G''.IsIdentification (G i) (X i).right) (h : AreJoinedLimits x y w)
    (hO : ∀ i, IsOperatorClass ((W i).limitClass hF γ B B' (hG i) fun k => b _ (w k)))
    (hO' : IsOperatorClass (W'.limitClass hF γ B B' hG' fun k => b _ (x k)))
    (hO'' : IsOperatorClass (W''.limitClass hF γ B B' hG'' fun k => b _ (y k))) :
    IsGlueingAlong l (fun i => (X i).pieces Y (hl i) (hl' i))
      (fun i => (W i).limitClass hF γ B B' (hG i) fun k => b _ (w k))
      (W'.limitClass hF γ B B' hG' fun k => b _ (x k))
      (W''.limitClass hF γ B B' hG'' fun k => b _ (y k)) := by
  refine ((W'.eventually_mem hF γ B B' hG' fun k => b _ (x k)).and
    (W''.eventually_mem hF γ B B' hG'' fun k => b _ (y k))).exists.elim fun a ha => ?_
  refine (areUnions Y hF hr hX hG' hG'' hG hl hl').isGlueingAlong (isExhausting hr hX hl hl')
    (LongNeck.isSplitting_diracOperator_zero X hr hl hl') (D₀ := fun S => (F S).diracOperator γ 0)
    (fun i k => (W i).isSplitting_zero hF γ (hG i) k)
    (fun k => W'.isSplitting_zero hF γ hG' (.inr k))
    (fun k => W''.isSplitting_zero hF γ hG'' (.inr k)) ha.1 ha.2 ?_ ?_ ?_
    (fun i => .of_forall fun a' => glueF_comp_core_mem hF B B' hG' hG'' (hl i) (hl' i) a (W i)
      (hG i) (fun k => b _ (x k)) (fun k => b _ (y k)) a')
    (fun i k C hC => (W i).isSplitting_of_mem_approximable hF (hG i) hC k) hO hO' hO''
  · exact fun k => congrArg (fun z => limitOperator F γ B B' (N₁ k) (b _ z)) (h.left k)
  · exact fun k => congrArg (fun z => limitOperator F γ B B' (N₂ k) (b _ z)) (h.right k)
  · exact fun k => (hr.eventually_ge_atTop (3 * a)).mono fun i hi =>
      commutes hF B B' hG' hG'' (hl i) (hl' i) a (hX i) k (congrArg (b (N k)) (h.joined k)) hi

end FurtherProofs.InstantonKnot.MetricSlice
