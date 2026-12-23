/-
Halves over several three-manifolds which are joined by tubes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MarkedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MixedPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetDegree
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolvedNet
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumSteps
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FramedUnion

/-!
# Nets of halves over several three-manifolds

The ends of finitely many halves of twisted spaces are three-manifolds, which correspond to the ends
of tubes.  Then the halves and the tubes are the parts of the two halves of a twisted space, and the
index of a solution on the union is given by its limits and the degrees of the parts.

## Main definitions

* `FurtherProofs.PropertyP.MixedPiece.HasEnds`: the frame and the complex structure at the ends.
* `FurtherProofs.PropertyP.MixedPiece.marked`: a half with a solution, with its ends as labels.

## Main results

* `FurtherProofs.PropertyP.MixedPiece.exists_isSum`: disjoint unions of the halves and the tubes.
* `FurtherProofs.PropertyP.MixedPiece.hasUnionIndex`: the index on the union.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP.MixedPiece

section Ends

variable {ϑ K E : Type} {N : E → Type} [∀ e, TopologicalSpace (N e)]
  [∀ e, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N e)] [∀ e, MulAction (Fin 2 → ℤˣ) (N e)]

/-- At the end `e` the slices are the copy `p.copy e` of `N e` with the frame `σ e • f e`, the frame
of the half is turned by `σ e • A e`, and the complex structure is `c e`. -/
structure HasEnds (p : MixedPiece ϑ N K) (f : ∀ e, Fin 3 → (y : N e) → TangentSpace (𝓡 3) y)
    (σ : E → ℤˣ) (A : ∀ e, N e → Matrix (Fin 4) (Fin 4) ℝ) (c : ∀ e, N e → ℍ[ℝ]) : Prop where
  isFrameEmbedding (e : E) : IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
    (fun i y => ((σ e : ℤ) : ℝ) • f e i y) p.frame (p.copy e)
  bijective : Bijective fun z : Σ e, N e => p.copy z.1 z.2
  turn_eq (e : E) (y : N e) : p.turn (p.copy e y) = ((σ e : ℤ) : ℝ) • A e y
  field_eq (e : E) (y : N e) : p.field (p.copy e y) = c e y

variable {p : MixedPiece ϑ N K} {f : ∀ e, Fin 3 → (y : N e) → TangentSpace (𝓡 3) y}
  {σ : E → ℤˣ} {A : ∀ e, N e → Matrix (Fin 4) (Fin 4) ℝ} {c : ∀ e, N e → ℍ[ℝ]}

/-- The action of the group on the slices. -/
theorem HasEnds.isTwist (h : p.HasEnds f σ A c) (ht : ∀ e, IsTwist (f e) pairTwist) :
    IsTwist p.frame pairTwist :=
  isTwist_of_parts h.isFrameEmbedding (fun x => ⟨_, _, (h.bijective.2 x).choose_spec⟩) fun e => by
    rcases Int.units_eq_one_or (σ e) with h1 | h1
    · simpa [h1] using ht e
    · simpa [h1] using (ht e).neg

/-- The half with the solution `s`, whose ends are their own labels. -/
abbrev marked [Fintype ϑ] [Fintype E] (p : MixedPiece ϑ N K) (r : ℝ≥0) (s : p.solutions) :
    MarkedHalf ϑ N (𝓡 3) where
  slices := p.slices
  frame := p.frame
  turn := p.turn
  field := p.field
  half := p.solved r s
  ends := E
  label := id
  copy := p.copy

variable [∀ e, IsManifold (𝓡 3) ∞ (N e)] [∀ e, CompactSpace (N e)] [∀ e, MeasurableSpace (N e)]
  [∀ e, BorelSpace (N e)] [∀ e, T2Space (N e)] [Fintype E]
  {o : ∀ e, Manifold.Orientation (𝓡 3) (N e)} {f : ∀ e, OrientedFrame (o e)}
  {ht : ∀ e, IsTwist (f e).toFun pairTwist} {δ : ℝ}

/-- A number is no eigenvalue on the slices if it and its opposite are none at the ends. -/
theorem HasEnds.injective_sliceOperator (h : p.HasEnds (fun e => (f e).toFun) σ A c)
    (hδ : ∀ e, ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      (f e).isFrame) (sliceOperator (ht e) (f e).isFrame)
        ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    {o' : Manifold.Orientation (𝓡 3) p.slices} {g : OrientedFrame o'} (hg : g.toFun = p.frame)
    {ht' : IsTwist g.toFun pairTwist} :
    Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms g.isFrame)
      (sliceOperator ht' g.isFrame) (δ • ContinuousLinearMap.id ℝ _)) := by
  have h1 (e : E) : ∃ (o' : Manifold.Orientation (𝓡 3) (N e)) (g : OrientedFrame o')
      (ht' : IsTwist g.toFun pairTwist), g.toFun = (fun i y => ((σ e : ℤ) : ℝ) • (f e).toFun i y) ∧
        Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms g.isFrame)
          (sliceOperator ht' g.isFrame) (δ • ContinuousLinearMap.id ℝ _)) := by
    rcases Int.units_eq_one_or (σ e) with h1 | h1
    · exact ⟨o e, f e, ht e, by simp [h1], by simpa using hδ e 1⟩
    · obtain ⟨o', f', hff'⟩ := exists_orientedFrame (isLocalFrameOn_neg_fun (f e).isFrame)
      exact ⟨o', f', hff' ▸ (ht e).neg, by simpa [h1] using hff',
        by simpa using injective_sliceOperator_add_neg hff' (hδ e (-1))⟩
  choose o₁ g₁ ht₁ hg₁ hi using h1
  obtain ⟨U, V, hU, -⟩ := exists_isOperatorSum (fun e => by
    rw [hg, hg₁]
    exact h.isFrameEmbedding e) h.bijective g.isFrame (fun e => (g₁ e).isFrame) ht' ht₁
  refine hU.injective_perturbed ?_ hi
  exact fun v e => congrFun (map_smul V δ v) e

/-- The weighted operator on a half is a Fredholm operator. -/
theorem HasEnds.isFredholm (h : p.HasEnds (fun e => (f e).toFun) σ A c)
    (hδ : ∀ e, ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      (f e).isFrame) (sliceOperator (ht e) (f e).isFrame)
        ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _))) :
    (p.half.weightedOperator δ).IsFredholm := by
  obtain ⟨o', ⟨e, he, he'⟩, hF⟩ := exists_orientedFrame p.isFrame
  have h1 := h.injective_sliceOperator hδ hF (ht' := hF.symm ▸ h.isTwist ht)
  obtain rfl : e = p.frame := hF
  exact p.half.isFredholm_weightedOperator (f := ⟨p.frame, he, he'⟩) h1

end Ends

section Union

variable {ϑ K α β : Type} {N : β → Type} [∀ b, TopologicalSpace (N b)]
  [∀ b, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N b)] [∀ b, MulAction (Fin 2 → ℤˣ) (N b)]
  {f : ∀ b, Fin 3 → (y : N b) → TangentSpace (𝓡 3) y} {E : α → Type} {μ : (Σ a, E a) ≃ β × ℤˣ}
  {p : ∀ a, MixedPiece ϑ (fun e : E a => N (μ ⟨a, e⟩).1) K}
  {q : ∀ b, MixedPiece ϑ (fun _ : ℤˣ => N b) K} {A : ∀ b, N b → Matrix (Fin 4) (Fin 4) ℝ}
  {c : ∀ b, N b → ℍ[ℝ]}

/-- **Halves which are joined by tubes** over several three-manifolds: the end `e` of the half `p a`
is the end `μ ⟨a, e⟩` of a tube. -/
theorem exists_isSum [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (ht : ∀ b, IsTwist (f b) pairTwist)
    (hp : ∀ a, (p a).HasEnds (fun e => f (μ ⟨a, e⟩).1) (fun e => (μ ⟨a, e⟩).2)
      (fun e => A (μ ⟨a, e⟩).1) fun e => c (μ ⟨a, e⟩).1)
    (hq : ∀ b, (q b).HasEnds (fun _ => f b) (fun s => -s) (fun _ => A b) fun _ => c b) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) S)
      (_ : MulAction (Fin 2 → ℤˣ) S) (_ : IsManifold (𝓡 3) ∞ S) (_ : MeasurableSpace S)
      (_ : BorelSpace S) (_ : T2Space S) (_ : CompactSpace S) (_ : Nonempty S)
      (F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y)
      (_ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ) (_ : IsTwist F pairTwist)
      (U : S → Matrix (Fin 4) (Fin 4) ℝ) (v : S → ℍ[ℝ]) (L : TwistedHalf F U v)
      (R : TwistedHalf (fun i y => -F i y) (fun y => -U y) v)
      (φ : ∀ a, (p a).slices → S) (φ' : ∀ b, (q b).slices → S)
      (j : ∀ a, (p a).half.toPiece → L.toPiece) (j' : ∀ b, (q b).half.toPiece → R.toPiece),
      L.IsSum (fun a => (p a).half) φ j ∧ R.IsSum (fun b => (q b).half) φ' j' ∧
      ∀ a e y, φ a ((p a).copy e y) = φ' (μ ⟨a, e⟩).1 ((q _).copy (μ ⟨a, e⟩).2 y) := by
  obtain ⟨S, _, _, _, _, _, _, F, φ', hF, hFt, hφ', hb'⟩ := exists_framed_union
    (fun b => isLocalFrameOn_neg_fun (q b).isFrame) fun b => ((hq b).isTwist fun _ => ht b).neg
  let _ : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  have : Nonempty S := ⟨φ' (Classical.arbitrary β) (Classical.arbitrary _)⟩
  let Eφ := Equiv.ofBijective _ hb'
  let U : S → Matrix (Fin 4) (Fin 4) ℝ := fun z => -(q (Eφ.symm z).1).turn (Eφ.symm z).2
  let v : S → ℍ[ℝ] := fun z => (q (Eφ.symm z).1).field (Eφ.symm z).2
  have hU (b : β) (y : (q b).slices) : U (φ' b y) = -(q b).turn y :=
    congrArg (fun z : Σ b, (q b).slices => -(q z.1).turn z.2) (Eφ.symm_apply_apply ⟨b, y⟩)
  have hv (b : β) (y : (q b).slices) : v (φ' b y) = (q b).field y :=
    congrArg (fun z : Σ b, (q b).slices => (q z.1).field z.2) (Eφ.symm_apply_apply ⟨b, y⟩)
  -- the ends of the halves
  have h1 (a : α) (e : E a) : IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => (((μ ⟨a, e⟩).2 : ℤ) : ℝ) • f (μ ⟨a, e⟩).1 i y) F
      (φ' (μ ⟨a, e⟩).1 ∘ (q _).copy (μ ⟨a, e⟩).2) := by
    have h2 := ((hq (μ ⟨a, e⟩).1).isFrameEmbedding (μ ⟨a, e⟩).2).neg
    simp only [Units.val_neg, Int.cast_neg, neg_smul, neg_neg] at h2
    exact (hφ' _).comp h2
  have h2 (w w' : β × ℤˣ) (y : N w.1) (y' : N w'.1)
      (h : φ' w.1 ((q w.1).copy w.2 y) = φ' w'.1 ((q w'.1).copy w'.2 y')) :
      (⟨w, y⟩ : Σ w : β × ℤˣ, N w.1) = ⟨w', y'⟩ := by
    obtain ⟨b, s⟩ := w
    obtain ⟨b', s'⟩ := w'
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (hb'.1 (a₁ := ⟨b, _⟩) (a₂ := ⟨b', _⟩) h)
    cases (hq b).bijective.1 (a₁ := ⟨s, y⟩) (a₂ := ⟨s', y'⟩) (eq_of_heq h3)
    rfl
  have h3 (x x' : Σ a, E a) (y : N (μ x).1) (y' : N (μ x').1)
      (h : φ' _ ((q _).copy (μ x).2 y) = φ' _ ((q _).copy (μ x').2 y')) :
      (⟨x, y⟩ : Σ x, N (μ x).1) = ⟨x', y'⟩ := by
    obtain ⟨h4, h5⟩ := Sigma.mk.inj_iff.1 (h2 _ _ y y' h)
    cases μ.injective h4
    cases h5
    rfl
  have h4 (a : α) : ∃ φ : (p a).slices → S, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) (p a).frame
      F φ ∧ ∀ e y, φ ((p a).copy e y) = φ' (μ ⟨a, e⟩).1 ((q _).copy (μ ⟨a, e⟩).2 y) :=
    exists_isFrameEmbedding_of_sigma (hp a).isFrameEmbedding (hp a).bijective (h1 a)
      fun ⟨e, y⟩ ⟨e', y'⟩ h => by
        cases h3 ⟨a, e⟩ ⟨a, e'⟩ y y' h
        rfl
  choose φ hφ hφe using h4
  have h5 (a : α) (y : (p a).slices) : ∃ e z, (p a).copy e z = y :=
    ⟨_, _, ((hp a).bijective.2 y).choose_spec⟩
  have h6 : Bijective fun z : Σ a, (p a).slices => φ z.1 z.2 := by
    refine ⟨fun ⟨a, y⟩ ⟨a', y'⟩ h => ?_, fun z => ?_⟩
    · obtain ⟨e, y, rfl⟩ := h5 a y
      obtain ⟨e', y', rfl⟩ := h5 a' y'
      cases h3 ⟨a, e⟩ ⟨a', e'⟩ y y' ((hφe a e y).symm.trans (Eq.trans h (hφe a' e' y')))
      rfl
    · obtain ⟨⟨b, y⟩, rfl⟩ := hb'.2 z
      obtain ⟨⟨s, y⟩, rfl⟩ := (hq b).bijective.2 y
      obtain ⟨⟨a, e⟩, h7⟩ := μ.surjective (b, s)
      obtain rfl : (μ ⟨a, e⟩).1 = b := congrArg Prod.fst h7
      obtain rfl : (μ ⟨a, e⟩).2 = s := congrArg Prod.snd h7
      exact ⟨⟨a, (p a).copy e y⟩, hφe a e y⟩
  obtain ⟨L, j, hL⟩ := TwistedHalf.exists_isSum (A := U) (c := v) (fun a => (p a).half) hφ h6
    (fun a y => by
      obtain ⟨e, y, rfl⟩ := h5 a y
      rw [hφe, hU, (hq _).turn_eq, (hp a).turn_eq, Units.val_neg, Int.cast_neg, neg_smul, neg_neg])
    fun a y => by
      obtain ⟨e, y, rfl⟩ := h5 a y
      rw [hφe, hv, (hq _).field_eq, (hp a).field_eq]
  obtain ⟨R, j', hR⟩ := TwistedHalf.exists_isSum (A := fun y => -U y) (c := v)
    (fun b => (q b).half) (fun b => by simpa using (hφ' b).neg) hb'
    (fun b y => by rw [hU, neg_neg]) hv
  exact ⟨S, _, _, _, ‹_›, _, ‹_›, ‹_›, ‹_›, ‹_›, F, hF, hFt, U, v, L, R, φ, φ', j, j', hL, hR, hφe⟩

variable [∀ b, IsManifold (𝓡 3) ∞ (N b)] [∀ b, CompactSpace (N b)] [∀ b, MeasurableSpace (N b)]
  [∀ b, BorelSpace (N b)] [∀ b, T2Space (N b)] [Fintype α] [Fintype β] [∀ a, Fintype (E a)]
  {o : ∀ b, Manifold.Orientation (𝓡 3) (N b)} {f : ∀ b, OrientedFrame (o b)}
  {ht : ∀ b, IsTwist (f b).toFun pairTwist} {δ : ℝ} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S] [MulAction (Fin 2 → ℤˣ) S] [IsManifold (𝓡 3) ∞ S]
  [MeasurableSpace S] [BorelSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
  {F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y} {U U' : S → Matrix (Fin 4) (Fin 4) ℝ} {v : S → ℍ[ℝ]}
  {L : TwistedHalf F U v} {R : TwistedHalf (fun i y => -F i y) U' v} {φ : ∀ a, (p a).slices → S}
  {j : ∀ a, (p a).half.toPiece → L.toPiece} {φ' : ∀ b, (q b).slices → S}
  {j' : ∀ b, (q b).half.toPiece → R.toPiece}

/-- **The index on a net** over several three-manifolds: the constants of the halves and the tubes
are sums of numbers that belong to their ends, less the degrees. -/
theorem hasUnionIndex (hL : L.IsSum (fun a => (p a).half) φ j)
    (hR : R.IsSum (fun b => (q b).half) φ' j')
    (hp : ∀ a, (p a).HasEnds (fun e => (f (μ ⟨a, e⟩).1).toFun) (fun e => (μ ⟨a, e⟩).2)
      (fun e => A (μ ⟨a, e⟩).1) fun e => c (μ ⟨a, e⟩).1)
    (hq : ∀ b, (q b).HasEnds (fun _ => (f b).toFun) (fun s => -s) (fun _ => A b) fun _ => c b)
    (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ)
    (hδ : ∀ b, ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      (f b).isFrame) (sliceOperator (ht b) (f b).isFrame)
        ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (G : β → ℤˣ → ℝ) (r r' : ℝ≥0) :
    (L.later r).HasUnionIndex (R.later r')
      (∑ a, (∑ e, G (μ ⟨a, e⟩).1 (μ ⟨a, e⟩).2 - (p a).half.degree δ))
      (∑ b, (-∑ s, G b s - (q b).half.degree (-δ))) := by
  have ht' (a : α) := (hp a).isTwist fun e => ht (μ ⟨a, e⟩).1
  have hFt : IsTwist F pairTwist := isTwist_of_parts hL.isFrameEmbedding
    (fun x => ⟨_, _, (hL.bijective_slices.2 x).choose_spec⟩) ht'
  have hδ' (b : β) (s : ℤˣ) : Injective (perturbed (twistedValue (twistForm pairTwist)
      imaginaryForms (f b).isFrame) (sliceOperator (ht b) (f b).isFrame)
        ((((s : ℤ) : ℝ) * -δ) • ContinuousLinearMap.id ℝ _)) := by
    have h1 := hδ b (-s)
    rwa [Units.val_neg, Int.cast_neg, neg_mul_comm] at h1
  obtain ⟨o', ⟨e, he, he'⟩, hF'⟩ := exists_orientedFrame hF
  obtain rfl : e = F := hF'
  have h1 : Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms he)
      (sliceOperator hFt he) (δ • ContinuousLinearMap.id ℝ _)) := by
    choose o₁ g hg using fun a => exists_orientedFrame (p a).isFrame
    obtain ⟨U, V, hU, -⟩ := exists_isOperatorSum
      (fun a => by rw [hg]; exact hL.isFrameEmbedding a) hL.bijective_slices he
      (fun a => (g a).isFrame) hFt fun a => (hg a).symm ▸ ht' a
    refine hU.injective_perturbed ?_ fun a =>
      (hp a).injective_sliceOperator (fun e => hδ (μ ⟨a, e⟩).1) (hg a)
    exact fun v a => congrFun (map_smul V δ v) a
  let _ : MeasurableSpace L.toPiece := borel _
  have : BorelSpace L.toPiece := ⟨rfl⟩
  let _ : MeasurableSpace R.toPiece := borel _
  have : BorelSpace R.toPiece := ⟨rfl⟩
  obtain ⟨T₀, H⟩ := hL.hasUnionIndex_later (f := ⟨e, he, he'⟩) hR h1
    (fun a => (hp a).isFredholm fun e => hδ (μ ⟨a, e⟩).1)
    (fun b => (hq b).isFredholm fun _ => hδ' b) r r'
  have h2 : ∑ a, ∑ e, G (μ ⟨a, e⟩).1 (μ ⟨a, e⟩).2 = ∑ b, ∑ s, G b s := by
    rw [← Fintype.sum_prod_type' G, ← Fintype.sum_sigma' fun a e => G (μ ⟨a, e⟩).1 (μ ⟨a, e⟩).2]
    exact Fintype.sum_equiv μ _ _ fun _ => rfl
  refine ⟨T₀, fun X i k T hT hX hX0 P B D hP hB hb hE hB0 hD =>
    (H X i k T hT hX hX0 hP hB hb hE hB0 hD).trans ?_⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, h2]
  ring

end Union

end FurtherProofs.PropertyP.MixedPiece
