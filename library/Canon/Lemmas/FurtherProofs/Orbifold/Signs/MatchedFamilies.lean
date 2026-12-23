/-
Coherent orientations of families which correspond to each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndCuts
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends

/-!
# Families which correspond

Connections, one-forms and values over one manifold with ends are carried to another one, such that
the linearised equations of two families correspond, and so do the limits, the gauge transformations
and the places where the ends are cut.  Then coherent orientations of the second family are carried
back to coherent orientations of the first one.  On the ends nothing changes, or the connections are
moved by gauge transformations of the slices, which keep the orientations over the cylinders, or by
isomorphisms of the bundles of the slices.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsMatching W W' P P' φ a b c G a₀ b₀`: the
  families `P` and `P'` correspond.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsMatching.signs`: the orientations which are
  carried back.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsMatching.isCoherent_signs_of_isPullback`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsMatching.isCoherent_signs`: **they are
  coherent**.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Function Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm Pieces carried isInvertible_carried)

/-- Operators which are carried over by isomorphisms which commute. -/
private theorem carried_carried {X Y X' Y' U W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : X ≃L[ℝ] X'} {b : Y ≃L[ℝ] Y'} {c : X ≃L[ℝ] X}
    {d : Y ≃L[ℝ] Y} {c' : X' ≃L[ℝ] X'} {d' : Y' ≃L[ℝ] Y'} (hc : ∀ x, c' (a x) = a (c x))
    (hd : ∀ y, d' (b y) = b (d y)) (S : X × U →L[ℝ] Y × W) :
    carried a b (carried c d S) = carried c' d' (carried a b S) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : c.symm (a.symm x.1) = a.symm (c'.symm x.1) :=
    c.symm_apply_eq.2 (a.symm_apply_eq.2 (by rw [← hc]; simp))
  simp [carried, Prod.map, h1, hd]

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I' N] [MeasurableSpace N] [BorelSpace N] [T2Space N] {T : MetricFrame I M 4}
  {T' : MetricFrame I' N 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'} {E₀ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀]
  [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless]
  {κ : Type*} {S S' : κ → SliceDatum J} {ε : κ → ℝ} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

/-- The families `P` and `P'` correspond.  The map `φ` carries connections, the isomorphisms `a` and
`b` carry one-forms and values.  They respect the linearised equations, the limits, the gauge
transformations and the places where the ends are cut.  On the end `k` they are the map `G k` of the
critical connections, that of the classes being `c k`, and the isomorphisms `a₀ k` and `b₀ k` over
the cylinder. -/
structure IsMatching (W : F.Ends S ε) (W' : F'.Ends S' ε) (P : Family F Λ) (P' : Family F' Λ)
    (φ : (M → FormSpace) → N → FormSpace)
    (a : F.imaginaryForms.jets ≃L[ℝ] F'.imaginaryForms.jets)
    (b : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume)
    (c : ∀ k, (S k).CriticalClass → (S' k).CriticalClass)
    (G : ∀ k, {B // (S k).term.IsCritical B} → {B // (S' k).term.IsCritical B})
    (a₀ : ∀ k, (S k).bundle.cylinder.imaginaryForms.jets ≃L[ℝ]
      (S' k).bundle.cylinder.imaginaryForms.jets)
    (b₀ : ∀ k, Lp (ImaginaryForm 4) 2 (S k).frame.cylinder.volume ≃L[ℝ]
      Lp (ImaginaryForm 4) 2 (S' k).frame.cylinder.volume) : Prop where
  exists_sectionDist_le : ∃ C : ℝ≥0, ∀ A B : M → FormSpace,
    T'.sectionDist (φ A) (φ B) ≤ C * T.sectionDist A B
  isField {A : M → FormSpace} : F.theory.IsField A → F'.theory.IsField (φ A)
  mem_withLimits {x : ∀ k, (S k).CriticalClass} {A : M → FormSpace} :
    A ∈ W.withLimits x → φ A ∈ W'.withLimits fun k => c k (x k)
  mem_near {B : ∀ k, {B // (S k).term.IsCritical B}} {A : M → FormSpace} :
    A ∈ W.near B → φ A ∈ W'.near fun k => G k (B k)
  mk_apply (k : κ) (B : {B // (S k).term.IsCritical B}) : (⟦G k B⟧ : (S' k).CriticalClass) = c k ⟦B⟧
  fieldOperator_apply (z : Λ × (M → FormSpace)) (J : F.imaginaryForms.jets) :
    (P'.problem fun _ _ => ()).fieldOperator (z.1, φ z.2) (a J) =
      b ((P.problem fun _ _ => ()).fieldOperator z J)
  exists_boundedGaugeGroup (g : F.boundedGaugeGroup) : ∃ g' : F'.boundedGaugeGroup,
    (∀ A, φ (F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) =
      F'.gaugeTransform (fun x => (g'.1.1 x)⁻¹) (φ A)) ∧
    (∀ J, conjugateJets g' (a J) = a (conjugateJets g J)) ∧
      ∀ f, conjugateLp g'.1 (b f) = b (conjugateLp g.1 f)
  eventually_isCarried (k : κ) : ∀ᶠ r in atTop, (W.pieces k r).IsCarried (W'.pieces k r) a b
    (a.prodCongr (a₀ k)) (b.prodCongr (b₀ k))

namespace IsMatching

variable {W : F.Ends S ε} {W' : F'.Ends S' ε} {P : Family F Λ} {P' : Family F' Λ}
  {φ : (M → FormSpace) → N → FormSpace} {a : F.imaginaryForms.jets ≃L[ℝ] F'.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume}
  {c : ∀ k, (S k).CriticalClass → (S' k).CriticalClass}
  {G : ∀ k, {B // (S k).term.IsCritical B} → {B // (S' k).term.IsCritical B}}
  {a₀ : ∀ k, (S k).bundle.cylinder.imaginaryForms.jets ≃L[ℝ]
      (S' k).bundle.cylinder.imaginaryForms.jets}
  {b₀ : ∀ k, Lp (ImaginaryForm 4) 2 (S k).frame.cylinder.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2
      (S' k).frame.cylinder.volume}
  (h : IsMatching W W' P P' φ a b c G a₀ b₀)

/-- The parameters and connections which correspond. -/
private def pairs (_ : IsMatching W W' P P' φ a b c G a₀ b₀) {C : Set (Λ × (M → FormSpace))}
    {C' : Set (Λ × (N → FormSpace))} (hC : ∀ z ∈ C, (z.1, φ z.2) ∈ C') (z : T.FieldSpace C) :
    T'.FieldSpace C' := ⟨(z.1.1, φ z.1.2), hC z.1 z.2⟩

private theorem continuous_pairs {C : Set (Λ × (M → FormSpace))} {C' : Set (Λ × (N → FormSpace))}
    (hC : ∀ z ∈ C, (z.1, φ z.2) ∈ C') : Continuous (h.pairs hC) := by
  obtain ⟨D, hD⟩ := h.exists_sectionDist_le
  refine LipschitzWith.continuous (K := max 1 D) fun z w => max_le ?_ ?_
  · exact (le_max_left _ _).trans
      (le_mul_of_one_le_left' (ENNReal.coe_le_coe.2 (le_max_left 1 D)))
  · exact (hD _ _).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right 1 D)) (le_max_right _ _))

/-- The orientations which are carried back, at the connections in `C`. -/
def signsOn {C : Set (M → FormSpace)} {C' : Set (N → FormSpace)} (hC : MapsTo φ C C')
    (o : P'.Signs C') : P.Signs C :=
  o.pullback (h.continuous_pairs (C' := {z | z.2 ∈ C'}) fun _ hz => hC hz)
    fun z J => h.fieldOperator_apply z.1 J

theorem isInvariant_signsOn {C : Set (M → FormSpace)} {C' : Set (N → FormSpace)}
    (hC : MapsTo φ C C') {o : P'.Signs C'} (ho : o.IsInvariant) : (h.signsOn hC o).IsInvariant := by
  intro g z z' hz hz' p q L hL hi
  obtain ⟨g', h1, h2, h3⟩ := h.exists_boundedGaugeGroup g
  have h4 := carried_carried (a := a) (b := b) (c := conjugateJets g) (c' := conjugateJets g')
    (d := (conjugateLp g.1).toContinuousLinearEquiv)
    (d' := (conjugateLp g'.1).toContinuousLinearEquiv) h2 h3 L
  have h5 : (z'.1.1, φ z'.1.2) =
      (z.1.1, F'.gaugeTransform (fun x => (g'.1.1 x)⁻¹) (φ z.1.2)) := by rw [hz', h1]
  exact (congrArg (o.sign _) h4).trans (ho g' (h.pairs (fun _ hz => hC hz) z)
    (h.pairs (fun _ hz => hC hz) z') (h.isField hz) h5
      (InstantonKnot.Orientation.corner_carried_eq (h.fieldOperator_apply z.1) hL)
          (isInvertible_carried hi))

/-- **The orientations which are carried back.** -/
def signs (o : ∀ x, P'.Signs (W'.withLimits x)) (x : ∀ k, (S k).CriticalClass) :
    P.Signs (W.withLimits x) :=
  h.signsOn (fun _ hz => h.mem_withLimits hz) (o fun k => c k (x k))

variable {o : ∀ x, P'.Signs (W'.withLimits x)}

/-- Pieces which are carried over, in the other order. -/
private theorem isCarried_piecesSwap {k : κ} {r : Ioi (0 : ℝ)}
    (h : (W.pieces k r).IsCarried (W'.pieces k r) a b (a.prodCongr (a₀ k)) (b.prodCongr (b₀ k))) :
    (W.piecesSwap k r).IsCarried (W'.piecesSwap k r) a b ((a₀ k).prodCongr a)
      ((b₀ k).prodCongr b) := by
  have h1 : W'.piecesSwap k r = (W'.pieces k r).swap := W'.isEndSystem.piecesSwap_eq _ _ _ r
  have h2 : W.piecesSwap k r = (W.pieces k r).swap := W.isEndSystem.piecesSwap_eq _ _ _ r
  exact (congrArg₂ (fun P P' => InstantonKnot.Pieces.IsCarried P P' a b _ _) h2 h1).mpr h.swap

/-- The orientations at the connections near given ones are carried back. -/
private theorem sign_nearSigns {B : ∀ k, {B // (S k).term.IsCritical B}}
    {B' : ∀ k, {B // (S' k).term.IsCritical B}} (hB : B' = fun k => G k (B k)) {V : Set Λ}
    (hV : ∀ z ∈ {z : Λ × (M → FormSpace) | z.1 ∈ V ∧ z.2 ∈ W.near B},
      (z.1, φ z.2) ∈ {z : Λ × (N → FormSpace) | z.1 ∈ V ∧ z.2 ∈ W'.near B'})
    (z : T.FieldSpace {z : Λ × (M → FormSpace) | z.1 ∈ V ∧ z.2 ∈ W.near B}) {p q : ℕ}
    (L : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)) :
    (W.nearSigns (h.signs o) V B).sign z L =
      (W'.nearSigns o V B').sign (h.pairs hV z) (carried a b L) := by
  have key {x y : ∀ k, (S' k).CriticalClass} (hxy : x = y) {w : Λ × (N → FormSpace)}
      (hx : w.2 ∈ W'.withLimits x) (hy : w.2 ∈ W'.withLimits y) :
      (o x).sign ⟨w, hx⟩ (carried a b L) = (o y).sign ⟨w, hy⟩ (carried a b L) := by
    subst hxy
    rfl
  exact key (funext fun k => by rw [hB, h.mk_apply]) _ _

/-- **Coherent orientations** are carried back to coherent orientations, if those over the cylinders
correspond. -/
theorem isCoherent_signs_of_isPullback {r : κ → ℕ} {d : ∀ k, (S k).CriticalClass → ZMod 2}
    {d' : ∀ k, (S' k).CriticalClass → ZMod 2} (hd : ∀ k s, d' k (c k s) = d k s)
    {o₀ : ∀ k, (S k).Signs} {o₀' : ∀ k, (S' k).Signs}
    (h₀ : ∀ k (B C : {B // (S k).term.IsCritical B}), ∃ e,
      InstantonKnot.Orientation.IsPullback
          ((S k).cylinder.nearSigns (o₀ k) univ fun | .inl _ => B | .inr _ => C)
        ((S' k).cylinder.nearSigns (o₀' k) univ fun | .inl _ => G k B | .inr _ => G k C) e (a₀ k)
          (b₀ k)) (ho : W'.IsCoherent r d' o₀' P' o) : W.IsCoherent r d o₀ P (h.signs o) := by
  classical
  have h1 (B : ∀ k, {B // (S k).term.IsCritical B}) (k : κ) (C : {B // (S k).term.IsCritical B}) :
      update (fun k => G k (B k)) k (G k C) = fun j => G j (update B k C j) :=
    funext fun j => (apply_update G B k C j).symm
  have h2 {B : ∀ k, {B // (S k).term.IsCritical B}} {B' : ∀ k, {B // (S' k).term.IsCritical B}}
      (hB : B' = fun k => G k (B k)) (V : Set Λ) :
      ∀ z ∈ {z : Λ × (M → FormSpace) | z.1 ∈ V ∧ z.2 ∈ W.near B},
        (z.1, φ z.2) ∈ {z : Λ × (N → FormSpace) | z.1 ∈ V ∧ z.2 ∈ W'.near B'} :=
    fun z hz => ⟨hz.1, hB ▸ h.mem_near hz.2⟩
  have h3 (x : ∀ k, (S k).CriticalClass) (k : κ) (s : (S k).CriticalClass) :
      W'.changeSign r d' (fun k => c k (x k)) k (c k s) = W.changeSign r d x k s := by
    simp only [changeSign, hd]
  refine ⟨fun x => h.isInvariant_signsOn _ (ho.isInvariant _), fun l B k C hk => ?_,
    fun l B k C hk => ?_⟩
  · obtain ⟨V, hV, hg⟩ := ho.incoming l (fun k => G k (B k)) (G k C) hk
    obtain ⟨e, he⟩ := h₀ k C (B k)
    simp only [h.mk_apply, h3 fun j => ⟦B j⟧] at hg
    exact ⟨V, hV, hg.of_isPullback (h.eventually_isCarried k)
      (e := h.pairs (h2 (h1 B k C) V)) (fun z => h.fieldOperator_apply z.1)
        (h.sign_nearSigns (h1 B k C) _) (e₁ := h.pairs (h2 rfl V))
          ⟨fun z => h.fieldOperator_apply z.1, fun _ _ => h.sign_nearSigns rfl _ _ _⟩ he⟩
  · obtain ⟨V, hV, hg⟩ := ho.outgoing l (fun k => G k (B k)) (G k C) hk
    obtain ⟨e, he⟩ := h₀ k (B k) C
    simp only [h.mk_apply, h3 fun j => ⟦B j⟧] at hg
    exact ⟨V, hV, hg.of_isPullback ((h.eventually_isCarried k).mono fun r hr =>
      isCarried_piecesSwap hr) (e := h.pairs (h2 (h1 B k C) V))
        (fun z => h.fieldOperator_apply z.1) (h.sign_nearSigns (h1 B k C) _) he
          (e₂ := h.pairs (h2 rfl V))
            ⟨fun z => h.fieldOperator_apply z.1, fun _ _ => h.sign_nearSigns rfl _ _ _⟩⟩

/-- **Coherent orientations** are carried back to coherent orientations, if nothing changes on the
ends. -/
theorem isCoherent_signs {W' : F'.Ends S ε} {o : ∀ x, P'.Signs (W'.withLimits x)}
    (h : IsMatching W W' P P' φ a b (fun _ => id) (fun _ => id) (fun _ => .refl ℝ _)
      fun _ => .refl ℝ _) {r : κ → ℕ} {d : ∀ k, (S k).CriticalClass → ZMod 2}
    {o₀ : ∀ k, (S k).Signs} (ho : W'.IsCoherent r d o₀ P' o) :
    W.IsCoherent r d o₀ P (h.signs o) :=
  h.isCoherent_signs_of_isPullback (fun _ _ => rfl)
    (fun _ _ _ => ⟨id, InstantonKnot.Orientation.isPullback_refl _⟩) ho

end IsMatching

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
