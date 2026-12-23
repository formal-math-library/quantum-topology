/-
The signs of monopoles near matched pairs from signs of classes of operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BasisSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GaugeSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.PairSigns

/-!
# Signs near matched pairs which are given by signs of classes

The linearised monopole equations on four-manifolds with long necks and on the halves are oriented
by signs of classes of operators.  If these signs multiply along longer and longer necks, then so do
the signs of monopoles near a matched pair.

## Main results

* `FurtherProofs.InstantonKnot.MultipliesAlong.isGlued`: orientations which are given by signs
  that multiply.
* `FurtherProofs.MonopoleKnot.IsStretching.eventually_sgn_eq_of_isGivenBy`: the signs of
  monopoles.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter Manifold Set

noncomputable section

namespace FurtherProofs

namespace InstantonKnot

variable {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)] {E₁ F₁ E₂ F₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {χ : ι → ℤ} {𝒟 : ∀ i, Set (E i →L[ℝ] F i)}
  {σ : ∀ i, BorderFunction (E i) (F i)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {σ₁ : BorderFunction E₁ F₁}
  {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ₂ : BorderFunction E₂ F₂} {Y : ι → Type*} {Y₁ Y₂ : Type*}
  [∀ i, TopologicalSpace (Y i)] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
  {A : ∀ i, Y i → E i →L[ℝ] F i} {A₁ : Y₁ → E₁ →L[ℝ] F₁} {A₂ : Y₂ → E₂ →L[ℝ] F₂}
  {o : ∀ i, Orientation (A i)} {o₁ : Orientation A₁} {o₂ : Orientation A₂}

/-- **Orientations which are given by signs that multiply** along longer and longer necks are
compatible with glueing. -/
theorem MultipliesAlong.isGlued (h : MultipliesAlong l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (ho : ∀ i, (o i).IsGivenBy (fun _ => 𝒟 i) fun _ => σ i)
    (ho₁ : o₁.IsGivenBy (fun _ => 𝒟₁) fun _ => σ₁) (ho₂ : o₂.IsGivenBy (fun _ => 𝒟₂) fun _ => σ₂) :
    Orientation.IsGlued l P (fun i _ _ => χ i) o o₁ o₂ := by
  intro y₁ y₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε, hε, h2⟩ := h.exists_eq (hS₁ ▸ ho₁.mem y₁) (hS₂ ▸ ho₂.mem y₂) i₁ i₂
  obtain ⟨ε', hε', h3⟩ := h.isExhausting.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  refine ⟨min ε ε', lt_min hε hε', ?_⟩
  filter_upwards [h2, h3] with i h2 h3 y hy
  rw [← hS₁, ← hS₂] at hy
  rw [(ho i).sign_eq (Pieces.corner_glued ..) (h3 _ (by
      rw [corner_together]
      exact hy.mono (min_le_right _ _))), h2 _ ((ho i).mem y) (hy.mono (min_le_left _ _)),
    ho₁.sign_eq hS₁ i₁, ho₂.sign_eq hS₂ i₂, mul_assoc]

end InstantonKnot

namespace MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  [Finite K] [Finite κ] [Finite κ']
  {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ}
  {ε₂ : κ' → ℝ} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {P : ∀ i, (S i).Family (Unit × Unit)}
  {P' : S'.Family Unit} {P'' : S''.Family Unit} {a : ∀ k, (N₁ k).CriticalClass}
  {b : ∀ k, (N₂ k).CriticalClass} {t : ∀ k, (N k).CriticalClass} {z : Unit × (L → PairSpace)}
  {z' : Unit × (R → PairSpace)} {χ : ι → ℤ} {v : ∀ i, (Unit × Unit) × (M i → PairSpace)}
  {o : ∀ i x, (P i).Signs (withLimits (W i).toEnd x)} {o' : ∀ x, P'.Signs (withLimits W'.toEnd x)}
  {o'' : ∀ x, P''.Signs (withLimits W''.toEnd x)}
  {𝒟 : ∀ i, (∀ k, (Sum.elim N₁ N₂ k).Monopole) →
    Set ((S i).pairs.jets →L[ℝ] Lp PairSpace 2 (T i).volume)}
  {σ : ∀ i, (∀ k, (Sum.elim N₁ N₂ k).Monopole) →
    BorderFunction (S i).pairs.jets (Lp PairSpace 2 (T i).volume)}
  {𝒟' : (∀ k, (Sum.elim N N₁ k).Monopole) → Set (S'.pairs.jets →L[ℝ] Lp PairSpace 2 T'.volume)}
  {σ' : (∀ k, (Sum.elim N N₁ k).Monopole) →
    BorderFunction S'.pairs.jets (Lp PairSpace 2 T'.volume)}
  {𝒟'' : (∀ k, (Sum.elim N N₂ k).Monopole) → Set (S''.pairs.jets →L[ℝ] Lp PairSpace 2 T''.volume)}
  {σ'' : (∀ k, (Sum.elim N N₂ k).Monopole) →
    BorderFunction S''.pairs.jets (Lp PairSpace 2 T''.volume)}

/-- **The signs of monopoles near a matched pair** multiply, up to the signs `χ i`, if those of the
classes of operators do so. -/
theorem IsStretching.eventually_sgn_eq_of_isGivenBy
    (hX : IsStretching l X W' W'' W P P' P'' (fun _ _ _ => ((), ())) (fun _ _ => ()) fun _ _ => ())
    (ho : ∀ i B, ((W i).nearSigns (o i) univ B).IsGivenBy (fun _ => 𝒟 i B) fun _ => σ i B)
    (ho' : ∀ B, (W'.nearSigns o' univ B).IsGivenBy (fun _ => 𝒟' B) fun _ => σ' B)
    (ho'' : ∀ B, (W''.nearSigns o'' univ B).IsGivenBy (fun _ => 𝒟'' B) fun _ => σ'' B)
    (hz : IsMatched W' W'' (P'.problem fun _ _ => ()) (P''.problem fun _ _ => ()) a b z z')
    (hz' : (P'.problem fun _ _ => ()).IsRegular z) (hz'' : (P''.problem fun _ _ => ()).IsRegular z')
    (ht : z.2 ∈ withLimits W'.toEnd (Sum.rec t a)) (ht' : z'.2 ∈ withLimits W''.toEnd (Sum.rec t b))
    (hχ : ∀ (B : ∀ k, (Sum.elim N N₁ k).Monopole) (B' : ∀ k, (Sum.elim N N₂ k).Monopole),
      (∀ k, B (.inl k) = B' (.inl k)) → (∀ k, (B (.inl k)).toClass = t k) →
      (∀ k, (B (.inr k)).toClass = a k) → (∀ k, (B' (.inr k)).toClass = b k) →
      MultipliesAlong l (fun i => (X i).pieces PairSpace
          (SpincBundle.isIdentification_pairs (hX.isNeckOf i).isIdentification_plus_left)
          (SpincBundle.isIdentification_pairs (hX.isNeckOf i).isIdentification_plus_right)) χ
        (fun i => 𝒟 i (Sum.rec (motive := fun k => (Sum.elim N₁ N₂ k).Monopole)
          (fun k => B (.inr k)) fun k => B' (.inr k)))
        (fun i => σ i (Sum.rec (motive := fun k => (Sum.elim N₁ N₂ k).Monopole)
          (fun k => B (.inr k)) fun k => B' (.inr k))) (𝒟' B) (σ' B) (𝒟'' B') (σ'' B'))
    (hv : ∀ᶠ i in l, ((P i).problem fun _ _ => ((), ())).IsSolution (v i) ∧
      ((P i).problem fun _ _ => ((), ())).IsRegular (v i) ∧ (S i).pairs.IsBounded (v i).2)
    (hvz : ∀ e > 0, ∀ᶠ i in l, (S i).IsWithin e (v i).2 ((X i).glue z.2 z'.2)) :
    ∀ᶠ i in l, (o i (Sum.rec a b)).sgn (v i)
        (((P i).problem fun _ _ => ((), ())).linearization (v i)) =
      χ i * ((o' (Sum.rec t a)).sgn z ((P'.problem fun _ _ => ()).linearization z) *
        (o'' (Sum.rec t b)).sgn z' ((P''.problem fun _ _ => ()).linearization z')) := by
  have h0 : gluedSign Unit Unit Unit Unit = 1 := by
    rw [gluedSign, productSign_mul_self, Module.finrank_zero_of_subsingleton, zero_mul, pow_zero,
      one_mul]
  have h1 := hX.eventually_sgn_eq_of_isMatched hz hz' hz'' ht ht' (o := o) (χ := χ)
    (fun B B' h1 h2 h3 h4 => ⟨univ, univ_mem, univ, univ_mem, fun i _ _ => χ i,
      (hχ B B' h1 h2 h3 h4).isGlued (fun i => by rw [univ_prod_univ]; exact ho i _) (ho' B)
        (ho'' B'), fun _ _ _ => rfl⟩) hv
    fun e he => (hvz e he).mono fun i hi => ⟨by simpa using he.le, hi⟩
  simpa only [h0, one_mul] using h1

end MonopoleKnot

end FurtherProofs
