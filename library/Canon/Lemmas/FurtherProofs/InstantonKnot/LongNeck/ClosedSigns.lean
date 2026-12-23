/-
The signs on closed four-manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OrderedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherCoordinates

/-!
# Signs on closed manifolds with long necks

On a closed manifold the signs of the linearised equations do not depend on limits.  On long necks
they are the products of those on the halves, up to a sign which depends on the sum of the degrees
of the limits.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.card_neckSigns_sum`: the signs on two necks.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isGlued_of_isEmpty`: the union law.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Module MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The signs on two necks** between connected halves. -/
theorem QuaternionBundle.Ends.card_neckSigns_sum {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] {E₂ : Type*}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
    [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
    {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {κ κ' : Type*}
    {K : Unit ⊕ Unit → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ}
    {ε' : κ' → ℝ} [PreconnectedSpace L] [PreconnectedSpace R] [∀ k, Nonempty (K k).Slice]
    (W : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) :
    Nat.card ((Unit ⊕ Unit → ℤˣ) ⧸ W.neckSigns W') = 2 := by
  let φ : (Unit ⊕ Unit → ℤˣ) →* ℤˣ := Pi.evalMonoidHom _ (.inl ()) * Pi.evalMonoidHom _ (.inr ())
  have h1 : W.neckSigns W' = φ.ker := by
    ext ζ
    refine ⟨fun ⟨σ, hσ, τ, hτ, h⟩ => ?_, fun h => ?_⟩
    · have y (k) : (K k).Slice := Classical.arbitrary _
      have h2 (k) : ζ k = σ ((W.endAt (.inl (.inl ()))).map (1, y _)) *
          τ ((W'.endAt (.inl (.inl ()))).map (-1, y _)) :=
        (h k 1 (y k) one_pos).trans (congrArg₂ (· * ·) (hσ.apply_eq_of_preconnectedSpace _ _)
          (hτ.apply_eq_of_preconnectedSpace _ _))
      exact (congrArg₂ (· * ·) (h2 _) (h2 _)).trans (Int.units_mul_self _)
    · have h2 : ζ (.inl ()) = ζ (.inr ()) := by
        have h3 : ζ (.inl ()) * ζ (.inr ()) = 1 := h
        rw [eq_inv_of_mul_eq_one_left h3, Int.units_inv_eq_self]
      refine ⟨fun _ => ζ (.inl ()), .const _, 1, .const 1, fun k _ _ _ => ?_⟩
      rcases k with _ | _
      · exact (mul_one _).symm
      · exact h2.symm.trans (mul_one _).symm
  have h2 : Surjective φ := fun a => ⟨Sum.elim (fun _ => a) 1, mul_one a⟩
  rw [h1, ← Subgroup.index, Subgroup.index_ker, MonoidHom.range_eq_top.2 h2, Subgroup.card_top]
  simp

section Signs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The trivial parameters in another form. -/
private theorem family_prod (P : Perturbation F) : P.family (Unit × Unit) =
    (P.family Unit).comp (ContinuousLinearEquiv.prodUnique ℝ Unit Unit).contDiff := by
  unfold Perturbation.family Family.comp
  congr 1
  exact funext (Empty.rec _)

/-- The orientations do not depend on trivial parameters. -/
private theorem exists_signs_prod [BoundarylessManifold I M] [T2Space M] {P : Perturbation F}
    {S : Set (M → FormSpace)} {o : (P.family Unit).Signs S} (ho : o.IsInvariant) :
    ∃ o₁ : (P.family (Unit × Unit)).Signs S, o₁.IsInvariant ∧
      ∀ (z : T.FieldSpace {z : (Unit × Unit) × (M → FormSpace) | z.2 ∈ S}) {p q : ℕ}
        (L : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
          Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)), o₁.sign z L =
        o.sign (⟨((), z.1.2), z.2⟩ : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S}) L := by
  rw [family_prod]
  exact ⟨o.change _, ho.change _, fun _ _ _ _ => rfl⟩

/-- The same for the orientations near connections with given limits. -/
private theorem exists_nearSigns_prod [BoundarylessManifold I M] [T2Space M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
    {P : Perturbation F} {o : (P.family Unit).Signs univ} (ho : o.IsInvariant) :
    ∃ o₁ : (P.family (Unit × Unit)).Signs univ, o₁.IsInvariant ∧
      ∀ B : ∀ k, {B // (N k).term.IsCritical B},
        ∃ f : T.FieldSpace {z : Unit × (M → FormSpace) | z.1 ∈ univ ∧ z.2 ∈ W.near B} →
          T.FieldSpace {z : (Unit × Unit) × (M → FormSpace) |
            z.1 ∈ univ ×ˢ univ ∧ z.2 ∈ W.near B},
          (∀ z, ((P.family Unit).problem fun _ _ => ()).fieldOperator z.1 =
            ((P.family (Unit × Unit)).problem fun _ _ => ()).fieldOperator (f z).1) ∧
          ∀ z {p q : ℕ} (L : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
            Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)),
            (W.nearSigns (fun _ => o.mono fun _ _ => trivial) univ B).sign z L =
              (W.nearSigns (fun _ => o₁.mono fun _ _ => trivial) (univ ×ˢ univ) B).sign
                (f z) L := by
  obtain ⟨o₁, h1, h2⟩ := exists_signs_prod ho
  refine ⟨o₁, h1, fun B => ⟨fun z => ⟨(((), ()), z.1.2), ⟨trivial, trivial⟩, z.2.2⟩,
    fun z => (P.fieldOperator_family z.1.2).symm, fun z p q L => ?_⟩⟩
  exact (h2 ⟨(((), ()), z.1.2), trivial⟩ L).symm

end Signs

/-- The families over the glued manifolds in another form. -/
private theorem Orientation.IsGlued.congr_left {ι : Type*} {l : Filter ι} {E F Z Z' : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] [∀ i, TopologicalSpace (Z i)] [∀ i, TopologicalSpace (Z' i)]
    {D : ∀ i, Z i → E i →L[ℝ] F i} {D' : ∀ i, Z' i → E i →L[ℝ] F i} {E₁ F₁ Z₁ E₂ F₂ Z₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [TopologicalSpace Z₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [TopologicalSpace Z₂] {D₁ : Z₁ → E₁ →L[ℝ] F₁} {D₂ : Z₂ → E₂ →L[ℝ] F₂}
    {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {χ χ' : ι → ℤ}
    {o : ∀ i, Orientation (D i)} {o' : ∀ i, Orientation (D' i)} {o₁ : Orientation D₁}
    {o₂ : Orientation D₂} (h : Orientation.IsGlued l P (fun i _ _ => χ i) o o₁ o₂) (hχ : χ = χ')
    (hf : ∀ i, ∃ f : Z' i → Z i, (∀ z, D' i z = D i (f z)) ∧
      ∀ z {p q : ℕ} (S : E i × (Fin p → ℝ) →L[ℝ] F i × (Fin q → ℝ)),
        (o' i).sign z S = (o i).sign (f z) S) :
    Orientation.IsGlued l P (fun i _ _ => χ' i) o' o₁ o₂ := by
  choose f hD ho using hf
  intro z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ i₁ i₂
  obtain ⟨ε, hε, h3⟩ := h z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ i₁ i₂
  refine ⟨ε, hε, h3.mono fun i h4 z hz => ?_⟩
  rw [hD] at hz ⊢
  rw [← hχ]
  exact (ho _ _ _).trans (h4 _ hz)

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {ρ : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (ρ i)}
  {η κ κ' : Type*} {K : η → FloerSlice} {N : κ → FloerSlice} {N' : κ' → FloerSlice} {ε : κ → ℝ}
  {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim (fun k => (K k).datum) fun k => (N k).datum) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun k => (K k).datum) fun k => (N' k).datum)
    (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim (fun k => (N k).datum) fun k => (N' k).datum) (Sum.elim ε ε')}
  {Q' : Perturbation F'} {Q'' : Perturbation F''} {Q : ∀ i, Perturbation (F i)}

/-- **The union law of signs** for closed manifolds. -/
theorem IsStretching.exists_isGlued_of_isEmpty [l.NeBot] [Fintype η] [IsEmpty κ] [IsEmpty κ']
    (h : IsStretching l X W' W'' W (Q'.family Unit) (Q''.family Unit)
      (fun i => (Q i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hQ : ∀ i, ((Q i).family Unit).IsCylindrical (W i)) (hE : finrank ℝ E = 4)
    {r₁ : η ⊕ κ → ℕ} {r₂ : η ⊕ κ' → ℕ}
    (hη : ∀ j k, r₁ (.inl j) < r₁ (.inl k) ↔ r₂ (.inl j) < r₂ (.inl k))
    {oK : ∀ k, (K k).datum.Signs} {oN : ∀ k, (N k).datum.Signs} {oN' : ∀ k, (N' k).datum.Signs}
    {o' : ∀ x, (Q'.family Unit).Signs (W'.withLimits x)}
    {o'' : ∀ x, (Q''.family Unit).Signs (W''.withLimits x)}
    (ho' : W'.IsCoherent r₁ (Sum.rec (fun k => (K k).degree) fun k => (N k).degree)
      (Sum.rec oK oN) (Q'.family Unit) o')
    (ho'' : W''.IsCoherent r₂ (Sum.rec (fun k => (K k).degree) fun k => (N' k).degree)
      (Sum.rec oK oN') (Q''.family Unit) o'') (o : ∀ i, ((Q i).family Unit).Signs univ)
    (ho : ∀ i, (o i).IsInvariant) :
    ∃ (χ : ι → ℤˣ) (τ : ZMod 2 → ℤˣ),
      ∀ (B : ∀ k, {B // (Sum.elim (fun k => (K k).datum) (fun k => (N k).datum) k).term.IsCritical
            B})
        (B' : ∀ k, {B // (Sum.elim (fun k => (K k).datum)
            (fun k => (N' k).datum) k).term.IsCritical B}), (∀ k, B (.inl k) = B' (.inl k)) →
          Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
              (h.isGluedProblem i).left.isIdentification_imaginaryForms
              (h.isGluedProblem i).right.isIdentification_imaginaryForms)
            (fun i _ _ => (χ i * τ (∑ k, (K k).degree ⟦B (.inl k)⟧) : ℤˣ))
            (fun i => (W i).nearSigns (fun _ => (o i).mono fun _ _ => trivial) univ
              (outerLimits B B'))
            (W'.nearSigns o' univ B) (W''.nearSigns o'' univ B') := by
  let _ : Fintype κ := .ofIsEmpty
  let _ : Fintype κ' := .ofIsEmpty
  choose o₁ hinv ho₁ using fun i => exists_nearSigns_prod (W i) (ho i)
  have hcoh (i) : (W i).IsCoherent isEmptyElim (Sum.rec (fun k => (N k).degree) fun k =>
      (N' k).degree) (Sum.rec oN oN') ((Q i).family (Unit × Unit)) fun _ =>
        (o₁ i).mono fun _ _ => trivial :=
    ⟨fun x g z z' => hinv i g ⟨z.1, trivial⟩ ⟨z'.1, trivial⟩, fun _ _ k => isEmptyElim k,
        fun _ _ k => isEmptyElim k⟩
  have hcyl (i) : ((Q i).family (Unit × Unit)).IsCylindrical (W i) := by
    rw [family_prod]
    exact ⟨fun _ => (hQ i).posDef (), (hQ i).isAdapted, (hQ i).exists_isLocalOver⟩
  have h0 := h.exists_isGlued_of_order hcyl hE isEmptyElim isEmptyElim
    isEmptyElim isEmptyElim isEmptyElim hη isEmptyElim isEmptyElim ho' ho'' hcoh
  obtain ⟨χ, τ, h1⟩ := h0
  refine ⟨χ, τ (fun k => (N k).degree (isEmptyElim k)) fun k => (N' k).degree (isEmptyElim k),
    fun B B' hB => ?_⟩
  specialize h1 isEmptyElim isEmptyElim () () B B' hB isEmptyElim isEmptyElim
  obtain ⟨U₁, hU₁, h1⟩ := h1
  obtain ⟨U₂, hU₂, h1⟩ := h1
  obtain rfl : U₁ = univ := eq_univ_of_forall fun _ => mem_of_mem_nhds hU₁
  obtain rfl : U₂ = univ := eq_univ_of_forall fun _ => mem_of_mem_nhds hU₂
  exact h1.congr_left (funext fun i => (Units.val_mul _ _).symm) fun i => ho₁ i (outerLimits B B')

end LongNeck

end FurtherProofs.InstantonKnot
