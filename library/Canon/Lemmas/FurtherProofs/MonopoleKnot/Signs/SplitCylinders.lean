/-
Coherent signs over a cylinder for sums of two bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoherentLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwistedLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GaugeParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SummedLines

/-!
# Coherent signs for sums of two bundles over a cylinder

The limits of the operators over a cylinder may act on both parts of a sum of two bundles.  Let the
limits of the second part be complex linear for one complex structure, and those of the first part
for structures which may depend on the limit.  An isomorphism which fixes the first part, and is
complex linear on the second one, keeps coherent signs which are the complex signs if the limits of
the first part agree.

## Main definition

* `FurtherProofs.InstantonKnot.IsLineStructure F G γ L K b A A'`: the operator with
  the constant term `b` is complex linear.

## Main result

* `FurtherProofs.InstantonKnot.AreLineSigns.isMultiple_one_of_parts`
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

open MetricBundle (prodJets prodTerm)
open MetricFrame.End (laterPieces)
open PropertyP (IsAlmostComplex)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' X X' W W' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup X'] [InnerProductSpace ℝ X']
  [FiniteDimensional ℝ X'] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame V'}
  {G : MetricBundle Ψ.frame.cylinder X} {G' : MetricBundle Ψ.frame.cylinder X'}
  {γ : Fin (n + 1) → X →L[ℝ] W} {γ' : Fin (n + 1) → X' →L[ℝ] W'} {L : X →L[ℝ] V} {L' : X' →L[ℝ] V'}
  {K : V →L[ℝ] W} {K' : V' →L[ℝ] W'} {L₀ : WithLp 2 (X × X') →L[ℝ] WithLp 2 (V × V')}
  {K₀ : WithLp 2 (V × V') →L[ℝ] WithLp 2 (W × W')}

/-- The complex structures `A` and `A'` of sections over a cylinder act on the fibres, and the
operator with the constant term `b` is complex linear. -/
structure IsLineStructure (F : MetricBundle Ψ.frame V)
    (G : MetricBundle Ψ.frame.cylinder X) (γ : Fin (n + 1) → X →L[ℝ] W) (L : X →L[ℝ] V)
    (K : V →L[ℝ] W) (b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (A : G.jets →L[ℝ] G.jets)
    (A' : Lp W 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume) : Prop where
  exists_jetValue_eq : ∃ Y : Ψ.Slice → X →L[ℝ] X, ∀ u,
    G.jetValue (A u) =ᵐ[Ψ.frame.cylinder.volume] fun p => Y p.2 (G.jetValue u p)
  exists_eq : ∃ Y : Ψ.Slice → W →L[ℝ] W, ∀ f,
    A' f =ᵐ[Ψ.frame.cylinder.volume] fun p => Y p.2 (f p)
  jets_comp_jets : A ∘L A = -.id ℝ G.jets
  lp_comp_lp : A' ∘L A' = -.id ℝ _
  line_comp : F.lineOperator G γ L K (.const ℝ b) ∘L A = A' ∘L F.lineOperator G γ L K (.const ℝ b)

/-- Complex structures are isomorphisms. -/
private theorem exists_equiv {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {B : Z →L[ℝ] Z}
    (hB : B ∘L B = -.id ℝ Z) : ∃ e : Z ≃L[ℝ] Z, ∀ z, e z = B z :=
  have h (z) : B (B z) = -z := DFunLike.congr_fun hB z
  ⟨.equivOfInverse B (-B) (fun z => by simp [h]) fun z => by simp [h], fun _ => rfl⟩

namespace IsLineStructure

variable {A : G.jets →L[ℝ] G.jets}
  {A' : Lp W 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
  {b b' : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  (h : IsLineStructure F G γ L K b A A') (hG : ∀ t, G.IsIdentification G (translate Ψ.Slice t))
include h hG

/-- Operators with complex linear limits are almost complex linear. -/
theorem isAlmostComplex (h' : IsLineStructure F G γ L K b' A A')
    {D : G.jets →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume} (hD : D ∈ F.lineOperators G γ L K b b') :
    IsAlmostComplex A A' D :=
  h.exists_jetValue_eq.elim fun _ h1 => h.exists_eq.elim fun _ h2 =>
    MetricBundle.isAlmostComplex_of_mem_lineOperators hG h1 h2 h.jets_comp_jets h.lp_comp_lp
      h.line_comp h'.line_comp hD

omit [FiniteDimensional ℝ W] in
/-- The cylinder is cut by complex linear maps. -/
theorem isComplex_laterPieces (a : ℝ) (r : Ioi (0 : ℝ)) :
    (laterPieces W hG a r).IsComplex A A' (A.prodMap A) (A'.prodMap A') := by
  obtain ⟨Y, h1⟩ := h.exists_jetValue_eq
  obtain ⟨Y', h2⟩ := h.exists_eq
  obtain ⟨e, he⟩ := exists_equiv h.jets_comp_jets
  obtain ⟨e', he'⟩ := exists_equiv h.lp_comp_lp
  have h3 := MetricFrame.End.isCarried_laterPieces hG (a₀ := e) (b₀ := e')
    (fun u => by rw [he]; exact h1 u) (fun f => by rw [he']; exact h2 f) a r
  obtain rfl : e.toContinuousLinearMap = A := ContinuousLinearMap.ext he
  obtain rfl : e'.toContinuousLinearMap = A' := ContinuousLinearMap.ext he'
  exact ⟨h3.cut, h3.cutF, h3.glue, h3.glueF⟩

end IsLineStructure

variable {P Q : Type*} {b : P → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {c : Q → Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}
  {β : P × Q → Completion (SmoothSection (F.prod F')) →L[ℝ] Completion (SmoothSection (F.prod F'))}
  {hG₀ : ∀ t, (G.prod G').IsIdentification (G.prod G') (translate Ψ.Slice t)}
  {σ : P × Q → P × Q →
    BorderFunction (G.prod G').jets (Lp (WithLp 2 (W × W')) 2 Ψ.frame.cylinder.volume)}
  {A : P → G.jets →L[ℝ] G.jets}
  {A' : P → Lp W 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
  {B : G'.jets →L[ℝ] G'.jets}
  {B' : Lp W' 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W' 2 Ψ.frame.cylinder.volume}
  {A₀ : P → (G.prod G').jets →L[ℝ] (G.prod G').jets}
  {A₀' : P → Lp (WithLp 2 (W × W')) 2 Ψ.frame.cylinder.volume →L[ℝ]
    Lp (WithLp 2 (W × W')) 2 Ψ.frame.cylinder.volume}

/-- Coherent signs of the first part which are complex at equal limits. -/
private theorem exists_firstSigns (hG : ∀ t, G.IsIdentification G (translate Ψ.Slice t))
    (hb : ∀ p, (F.lineOperator G γ L K (.const ℝ (b p))).IsInvertible)
    (hA : ∀ p, IsLineStructure F G γ L K (b p) (A p) (A' p)) :
    ∃ σ : P → P → BorderFunction G.jets (Lp W 2 Ψ.frame.cylinder.volume),
      AreLineSigns γ L K hG b σ ∧
      ∀ p, IsMultiple 1 (F.lineOperators G γ L K (b p) (b p)) (σ p p)
        (complexSigns (A p) (A' p)) := by
  obtain ⟨σ, hσ, m⟩ := MetricBundle.exists_lineSigns hG hb (χ := fun _ _ => 1)
    (fun _ _ => one_mul 1)
  refine ⟨σ, ⟨hb, hσ, m⟩, fun p => ?_⟩
  obtain ⟨Y, h1⟩ := (hA p).exists_jetValue_eq
  obtain ⟨Y', h2⟩ := (hA p).exists_eq
  obtain ⟨ρ, hρ, h3⟩ := MetricBundle.exists_isMultiple_complexSigns hG h1 h2 (hA p).jets_comp_jets
    (hA p).lp_comp_lp (β := fun _ : Unit => b p) (fun _ => hb p) (fun _ => (hA p).line_comp)
    (σ := fun _ _ => σ p p) (fun _ _ => hσ p p) fun _ _ _ => m p p p
  exact hρ () ▸ h3 () ()

variable (hσ : AreLineSigns (prodSymbol γ γ') L₀ K₀ hG₀ β σ)
  (hβ : ∀ s, β s = prodTerm F F' (b s.1, c s.2))
  (hL : ∀ p, L₀ p = toLp 2 (L p.fst, L' p.snd)) (hK : ∀ p, K₀ p = toLp 2 (K p.fst, K' p.snd))
  (hG : ∀ t, G.IsIdentification G (translate Ψ.Slice t))
  (hG' : ∀ t, G'.IsIdentification G' (translate Ψ.Slice t))
  (hb : ∀ p, (F.lineOperator G γ L K (.const ℝ (b p))).IsInvertible)
  (hc : ∀ s, (F'.lineOperator G' γ' L' K' (.const ℝ (c s))).IsInvertible)
  (hA : ∀ p, IsLineStructure F G γ L K (b p) (A p) (A' p))
  (hB : ∀ s, IsLineStructure F' G' γ' L' K' (c s) B B')
  (hA₀ : ∀ p u, prodJets G G' (A₀ p u) = (A p).prodMap B (prodJets G G' u))
  (hA₀' : ∀ p f, lpProd W W' Ψ.frame.cylinder.volume (A₀' p f) =
    (A' p).prodMap B' (lpProd W W' Ψ.frame.cylinder.volume f))
  (e : ∀ p s t, IsMultiple 1 ((F.prod F').lineOperators (G.prod G') (prodSymbol γ γ') L₀ K₀
    (β (p, s)) (β (p, t))) (σ (p, s) (p, t)) (complexSigns (A₀ p) (A₀' p)))
include hσ hβ hL hK hG hG' hb hc hA hB hA₀ hA₀' e

/-- Coherent signs are products of signs for both parts. -/
private theorem exists_isSum :
    ∃ σ' : P → P → BorderFunction G.jets (Lp W 2 Ψ.frame.cylinder.volume),
      (∀ p q, Orients (F.lineOperators G γ L K (b p) (b q)) (σ' p q)) ∧
      ∀ p q s t, IsSum (F.lineOperators G γ L K (b p) (b q)) (σ' p q)
        (F'.lineOperators G' γ' L' K' (c s) (c t)) (complexSigns B B')
        (carriedClass (prodJets G G') (lpProd W W' Ψ.frame.cylinder.volume)
          ((F.prod F').lineOperators (G.prod G') (prodSymbol γ γ') L₀ K₀ (β (p, s)) (β (q, t))))
        ((σ (p, s) (q, t)).carried (prodJets G G') (lpProd W W' Ψ.frame.cylinder.volume)) := by
  obtain rfl : β = fun s => prodTerm F F' (b s.1, c s.2) := funext hβ
  obtain ⟨σ₁, hσ₁, e₁⟩ := exists_firstSigns hG hb hA
  rcases isEmpty_or_nonempty Q with hQ | ⟨⟨s₀⟩⟩
  · exact ⟨σ₁, hσ₁.orients, fun _ _ s => isEmptyElim s⟩
  exact exists_isSum_of_complexSigns (l := atTop) (Y := fun i : Ioi (0 : ℝ) => laterPieces _ hG₀ i)
    (Y₁ := fun i : Ioi (0 : ℝ) => laterPieces W hG i)
    (Y₂ := fun i : Ioi (0 : ℝ) => laterPieces W' hG' i)
    (𝒟 := fun s t => (F.prod F').lineOperators (G.prod G') (prodSymbol γ γ') L₀ K₀
      (prodTerm F F' (b s.1, c s.2)) (prodTerm F F' (b t.1, c t.2)))
    (𝒟₁ := fun p q => F.lineOperators G γ L K (b p) (b q))
    (𝒟₂ := fun s t => F'.lineOperators G' γ' L' K' (c s) (c t)) (σ₁ := σ₁)
    (fun r s t => .of_forall fun i =>
      MetricBundle.isGlueing_lineOperators hG₀ hσ.isInvertible i r s t)
    (fun r s t => .of_forall fun i => MetricBundle.isGlueing_lineOperators hG hb i r s t)
    (fun r s t => .of_forall fun i => MetricBundle.isGlueing_lineOperators hG' hc i r s t)
    hσ.orients hσ₁.orients hσ.multiplies hσ₁.multiplies
    (.of_forall fun i => .of_forall fun j => (Ψ.laterNeck i j.2).isCarried_pieces_prod _ _ _ _)
    (.of_forall fun i => .of_forall fun j => (hB s₀).isComplex_laterPieces hG' i j)
    (fun p => (hA p).jets_comp_jets) (fun p => (hA p).lp_comp_lp) (hB s₀).jets_comp_jets
    (hB s₀).lp_comp_lp hA₀ hA₀' (fun p _ hD => (hA p).isAlmostComplex hG (hA p) hD)
    (fun s t _ hD => (hB s).isAlmostComplex hG' (hB t) hD)
    (fun p q s t _ _ h₁ h₂ => MetricBundle.prodMap_mem_lineOperators hL hK h₁ h₂) e e₁

/-- **Isomorphisms keep coherent signs** if they fix the first part and are complex linear on the
second one. -/
theorem AreLineSigns.isMultiple_one_of_parts {a : (G.prod G').jets ≃L[ℝ] (G.prod G').jets}
    {a' : Lp (WithLp 2 (W × W')) 2 Ψ.frame.cylinder.volume ≃L[ℝ]
      Lp (WithLp 2 (W × W')) 2 Ψ.frame.cylinder.volume} {a₂ : G'.jets ≃L[ℝ] G'.jets}
    {a₂' : Lp W' 2 Ψ.frame.cylinder.volume ≃L[ℝ] Lp W' 2 Ψ.frame.cylinder.volume}
    (ha : ∀ u, prodJets G G' (a u) = ((prodJets G G' u).1, a₂ (prodJets G G' u).2))
    (ha' : ∀ f, lpProd W W' Ψ.frame.cylinder.volume (a' f) =
      ((lpProd W W' Ψ.frame.cylinder.volume f).1, a₂' (lpProd W W' Ψ.frame.cylinder.volume f).2))
    (ha₂ : ∀ u, a₂ (B u) = B (a₂ u)) (ha₂' : ∀ f, a₂' (B' f) = B' (a₂' f)) {p q : P} {s t s' t' : Q}
    (m : ∀ D ∈ (F.prod F').lineOperators (G.prod G') (prodSymbol γ γ') L₀ K₀ (β (p, s)) (β (q, t)),
      a'.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap ∈
        (F.prod F').lineOperators (G.prod G') (prodSymbol γ γ') L₀ K₀ (β (p, s')) (β (q, t'))) :
    IsMultiple 1 ((F.prod F').lineOperators (G.prod G') (prodSymbol γ γ') L₀ K₀ (β (p, s))
      (β (q, t))) (σ (p, s) (q, t)) ((σ (p, s') (q, t')).carried a.symm a'.symm) := by
  obtain ⟨σ', hσ', h⟩ := exists_isSum hσ hβ hL hK hG hG' hb hc hA hB hA₀ hA₀' e
  have h₀ (s t : P × Q) := MetricBundle.isOperatorClass_lineOperators hG₀ (hσ.isInvertible s)
    (hσ.isInvertible t)
  have h₂ (s t : Q) := MetricBundle.isOperatorClass_lineOperators hG' (hc s) (hc t)
  have h₁ := MetricBundle.isOperatorClass_lineOperators hG (hb p) (hb q)
  have c₂ (s t : Q) : ∀ D ∈ F'.lineOperators G' γ' L' K' (c s) (c t), IsAlmostComplex B B' D :=
    fun _ hD => (hB s).isAlmostComplex hG' (hB t) hD
  exact (h p q s t).isMultiple_one (h p q s' t') (h₀ (p, s) (q, t)) (h₀ (p, s') (q, t')) h₁
    (h₂ s t) (h₂ s' t') (hσ.orients (p, s) (q, t)) (hσ.orients (p, s') (q, t')) (hσ' p q)
    (hB s).jets_comp_jets (hB s).lp_comp_lp (c₂ s t) (c₂ s' t') ha ha' ha₂ ha₂' m

end FurtherProofs.InstantonKnot
