/-
Nets of halves of twisted spaces whose slices are several three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetNumber
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckSystemUnion

/-!
# Nets over several three-manifolds

The ends of finitely many halves of twisted spaces are three-manifolds, which may differ from end to
end, and the halves are joined by tubes.  The number of solutions on the union is the sum of signs
over all families of solutions on the halves which have the same limits at the ends of every tube.

## Main definitions

* `FurtherProofs.PropertyP.NeckTerm`: a term on a three-manifold with its critical points.
* `FurtherProofs.PropertyP.MixedPiece`: a half with a three-manifold `N e` for each end `e`, and
  with solutions.
* `FurtherProofs.PropertyP.MixedPiece.IsRegular`: the solutions are those of data in general
  position.

## Main results

* `FurtherProofs.PropertyP.MixedPiece.exists_forall_number_eq`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- A term on the three-manifold `N` with its critical points and their levels. -/
structure NeckTerm {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N]
    {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (K : Type) where
  /-- The term. -/
  term : SliceTerm hf pairTwist
  /-- The critical points. -/
  point : K → Fin 3 → N → ℍ[ℝ]
  /-- The levels of the critical points. -/
  level : K → ℝ

/-- A half of a twisted space whose slices are three-manifolds `N e`, with data and finitely many
solutions.  At the end `e` the solution `s` tends to the critical point `point s e`. -/
structure MixedPiece (ϑ : Type) {E : Type} (N : E → Type) (K : Type) where
  /-- The slices of the neck. -/
  slices : Type
  [topologicalSpace : TopologicalSpace slices]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) slices]
  [mulAction : MulAction (Fin 2 → ℤˣ) slices]
  [isManifold : IsManifold (𝓡 3) ∞ slices]
  [measurableSpace : MeasurableSpace slices]
  [borelSpace : BorelSpace slices]
  [nonempty : Nonempty slices]
  [compactSpace : CompactSpace slices]
  [t2Space : T2Space slices]
  /-- The frame of the slices. -/
  frame : Fin 3 → (y : slices) → TangentSpace (𝓡 3) y
  isFrame : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ
  /-- The rotation of the frame on the neck. -/
  turn : slices → Matrix (Fin 4) (Fin 4) ℝ
  /-- The complex structure on the neck. -/
  field : slices → ℍ[ℝ]
  /-- The half. -/
  half : TwistedHalf frame turn field
  [measurableSpace_half : MeasurableSpace half.toPiece]
  [borelSpace_half : BorelSpace half.toPiece]
  /-- The ends. -/
  copy : ∀ e, N e → slices
  /-- The places of the insertions. -/
  places : List (Place half.toPiece)
  /-- The perturbation. -/
  perturbation : Perturbation (I := 𝓡 4) half.toPiece.frame pairTwist
  /-- The insertions. -/
  insertions : Insertions half.toPiece.frame (Fin 2 → ℤˣ) (Fin places.length) ϑ ℂ
  /-- The solutions. -/
  solutions : Type
  [fintype : Fintype solutions]
  /-- The critical points to which the solutions tend. -/
  point : solutions → E → K
  /-- The connections, and the points of the insertions. -/
  value : solutions → (Fin 4 → half.toPiece → ℍ[ℝ]) × (Fin places.length → half.toPiece)
  /-- The limits of the connections. -/
  limit : solutions → Fin 4 → half.toPiece → ℍ[ℝ]
  /-- The gauge transformations of the limits. -/
  gauge : solutions → slices → ℍ[ℝ]

section Instances

variable {ϑ K E : Type} {N : E → Type} (p : MixedPiece ϑ N K)

instance MixedPiece.instTopologicalSpace : TopologicalSpace p.slices := p.topologicalSpace

instance MixedPiece.instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) p.slices :=
  p.chartedSpace

instance MixedPiece.instMulAction : MulAction (Fin 2 → ℤˣ) p.slices := p.mulAction

instance MixedPiece.instIsManifold : IsManifold (𝓡 3) ∞ p.slices := p.isManifold

instance MixedPiece.instMeasurableSpace : MeasurableSpace p.slices := p.measurableSpace

instance MixedPiece.instBorelSpace : BorelSpace p.slices := p.borelSpace

instance MixedPiece.instNonempty : Nonempty p.slices := p.nonempty

instance MixedPiece.instCompactSpace : CompactSpace p.slices := p.compactSpace

instance MixedPiece.instT2Space : T2Space p.slices := p.t2Space

instance MixedPiece.instMeasurableSpaceHalf : MeasurableSpace p.half.toPiece :=
  p.measurableSpace_half

instance MixedPiece.instBorelSpaceHalf : BorelSpace p.half.toPiece := p.borelSpace_half

instance MixedPiece.instFintype : Fintype p.solutions := p.fintype

end Instances

namespace MixedPiece

variable {ϑ K E : Type} {N : E → Type} [∀ e, TopologicalSpace (N e)]
  [∀ e, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N e)] [∀ e, IsManifold (𝓡 3) ∞ (N e)]
  [∀ e, MeasurableSpace (N e)] [∀ e, BorelSpace (N e)] [∀ e, MulAction (Fin 2 → ℤˣ) (N e)]
  {f : ∀ e, Fin 3 → (y : N e) → TangentSpace (𝓡 3) y}
  {hf : ∀ e, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f e) univ} [Fintype ϑ] [Fintype E]

/-- The term `S` on the slices is `T e` at the end `e`, where the frame has the sign `σ e`. -/
structure HasTerm (p : MixedPiece ϑ N K) (S : SliceTerm p.isFrame pairTwist)
    (X : (E → K) → Fin 3 → p.slices → ℍ[ℝ]) (σ : E → ℤˣ) (T : ∀ e, NeckTerm (hf e) K) : Prop where
  toFun_eq (D : Fin 3 → p.slices → ℍ[ℝ]) (e : E) (i : Fin 3) (y : N e) :
    S.toFun D i (p.copy e y) =
      (T e).term.toFun (fun i y => ((σ e : ℤ) : ℝ) • D i (p.copy e y)) i y
  deriv_eq (D d : Fin 3 → p.slices → ℍ[ℝ]) (e : E) (i : Fin 3) (y : N e) :
    S.deriv D d i (p.copy e y) =
      (T e).term.deriv (fun i y => ((σ e : ℤ) : ℝ) • D i (p.copy e y))
        (fun i y => ((σ e : ℤ) : ℝ) • d i (p.copy e y)) i y
  form_eq (k : E → K) (e : E) (i : Fin 3) (y : N e) :
    X k i (p.copy e y) = ((σ e : ℤ) : ℝ) • (T e).point (k e) i y

/-- The solutions are those of data in general position on the half with a later start of the neck.
The term on the neck is `T e` at the end `e`, where the frame has the sign `σ e`. -/
def IsRegular (p : MixedPiece ϑ N K) (r : ℝ≥0) (σ : E → ℤˣ) (T : ∀ e, NeckTerm (hf e) K)
    (V : ∀ e, Set (N e)) (u : ℝ) : Prop :=
  ∃ (S : SliceTerm p.isFrame pairTwist) (X : (E → K) → Fin 3 → p.slices → ℍ[ℝ]),
    p.HasTerm S X σ T ∧ (∃ ht, S.IsLoopSum ht (⋃ e, p.copy e '' V e)) ∧
    S.IsNeckSystem (⋃ e, p.copy e '' V e) X (fun k => ∑ e, ((σ e : ℤ) : ℝ) * (T e).level (k e)) ∧
    (p.half.later r).IsSolutionFamily S (⋃ e, p.copy e '' V e) X
      (fun k => ∑ e, ((σ e : ℤ) : ℝ) * (T e).level (k e)) u p.perturbation p.insertions p.point
      p.value p.limit p.gauge

/-- The half with the solution `s`. -/
abbrev solved (p : MixedPiece ϑ N K) (r : ℝ≥0) (s : p.solutions) :
    SolvedHalf ϑ p.frame p.turn p.field :=
  (p.half.later r).solved p.perturbation p.insertions (p.value s) (p.limit s) (p.gauge s)

end MixedPiece

section Net

variable {ϑ K : Type} [Fintype ϑ] {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] {N : β → Type} [∀ e, TopologicalSpace (N e)]
  [∀ e, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N e)] [∀ e, IsManifold (𝓡 3) ∞ (N e)]
  [∀ e, MeasurableSpace (N e)] [∀ e, BorelSpace (N e)] [∀ e, MulAction (Fin 2 → ℤˣ) (N e)]
  {f : ∀ e, Fin 3 → (y : N e) → TangentSpace (𝓡 3) y}
  {hf : ∀ e, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f e) univ}
  {E : α → Type} [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)] [Fintype K]
  {μ : (Σ a, E a) ≃ β × ℤˣ}
  {p : ∀ a, MixedPiece ϑ (fun e : E a => N (μ ⟨a, e⟩).1) K}
  {q : ∀ b, MixedPiece ϑ (fun _ : ℤˣ => N b) K}
  {σ : ∀ a, E a → ℤˣ} {T : ∀ b, NeckTerm (hf b) K} {V : ∀ b, Set (N b)}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [MulAction (Fin 2 → ℤˣ) S] [IsManifold (𝓡 3) ∞ S] [MeasurableSpace S] [BorelSpace S] [T2Space S]
  [CompactSpace S] [Nonempty S] {F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y}
  {A : S → Matrix (Fin 4) (Fin 4) ℝ} {c : S → ℍ[ℝ]} {L : TwistedHalf F A c}
  {R : TwistedHalf (fun i y => -F i y) (fun y => -A y) c} {φ : ∀ a, (p a).slices → S}
  {j : ∀ a, (p a).half.toPiece → L.toPiece} {φ' : ∀ r, (q r).slices → S}
  {j' : ∀ r, (q r).half.toPiece → R.toPiece} {r r' : ℝ≥0} {u : α → ℝ} {u' : β → ℝ}
  {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
  {k₀ : OpenPartialHomeomorph R.toPiece X} {t : ℝ}

open scoped Classical in
/-- **The number of solutions on a net** over several three-manifolds: the end `e` of the half `p a`
is the end `μ ⟨a, e⟩` of a tube. -/
theorem MixedPiece.exists_forall_number_eq (hL : L.IsSum (fun a => (p a).half) φ j)
    (hR : R.IsSum (fun r => (q r).half) φ' j')
    (hq : ∀ b, Bijective fun z : ℤˣ × N b => (q b).copy z.1 z.2)
    (hφ : ∀ a e y, φ a ((p a).copy e y) = φ' (μ ⟨a, e⟩).1 ((q _).copy (μ ⟨a, e⟩).2 y))
    (hμ : ∀ a e, (μ ⟨a, e⟩).2 = σ a e) (hpr : ∀ a, (p a).IsRegular r (σ a)
      (fun e => T (μ ⟨a, e⟩).1) (fun e => V (μ ⟨a, e⟩).1) (u a))
    (hqr : ∀ b, (q b).IsRegular r' (fun s => -s) (fun _ => T b) (fun _ => V b) (u' b))
    (hS : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ) (hF : IsTwist F pairTwist)
    (h : L.IsUnion R X i k₀ t) (hX : X.IsConnected)
    (hi : (L.later r).HasUnionIndex (R.later r') (∑ a, u a) (∑ b, u' b))
    (hl : ∀ a, ∀ l ∈ (p a).places, l.region ⊆ {x | (p a).half.neckTime x < 1})
    (hl' : ∀ b, ∀ l ∈ (q b).places, l.region ⊆ {x | (q b).half.neckTime x < 1}) {U : Ultrafilter ℝ}
    (hU : (U : Filter ℝ) ≤ atTop) :
    ∃ (s : (∀ a, (p a).solutions) → (∀ b, (q b).solutions) → ℤ) (d : ℕ),
      (∀ v v', (∀ a e, (p a).point (v a) e = (q _).point (v' (μ ⟨a, e⟩).1) (μ ⟨a, e⟩).2) →
        (s v v' = 1 ∨ s v v' = -1) ∧
        ∃ (L' : SolvedHalf ϑ F A c) (R' : SolvedHalf ϑ (fun i y => -F i y) (fun y => -A y) c)
          (j : _) (g : _) (j' : _) (g' : _), L'.IsSum (fun a => (p a).solved r (v a)) φ j g ∧
          R'.IsSum (fun b => (q b).solved r' (v' b)) φ' j' g' ∧
          (∃ (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ)
            (Q : SliceTerm hF pairTwist) (V : Set S), L'.IsRegular Q V) ∧
          (∃ (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -F i y) univ)
            (Q : SliceTerm hF pairTwist) (V : Set S), R'.IsRegular Q V) ∧ L'.Glues R' ∧
          SolvedHalf.HasSign U L' R' (s v v')) ∧
      (∀ v v', (∃ a e, (p a).point (v a) e ≠ (q _).point (v' (μ ⟨a, e⟩).1) (μ ⟨a, e⟩).2) →
        s v v' = 0) ∧
      d * (∏ a, Nat.card (signFunctions (p a).half.toPiece)) *
        (∏ b, Nat.card (signFunctions (q b).half.toPiece)) = 2 * Nat.card (signFunctions S) ∧
      ∀ (X : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X)
        (k₀ : OpenPartialHomeomorph R.toPiece X) (t : ℝ), L.IsUnion R X i k₀ t →
        ∀ (n : ∀ _ : α, List (Place X.toPiece)) (n' : ∀ _ : β, List (Place X.toPiece))
          (n₀ : List (Place X.toPiece)),
          (∀ a, List.Forall₂ (Place.IsImage fun x => i (j a x)) (p a).places (n a)) →
          (∀ b, List.Forall₂ (Place.IsImage fun x => k₀ (j' b x)) (q b).places (n' b)) →
          (n₀ : Multiset (Place X.toPiece)) = ∑ a, (n a : Multiset (Place X.toPiece)) +
            ∑ b, (n' b : Multiset (Place X.toPiece)) → IsSeparated n₀ → number X n₀ =
            d * ∑ v with ∀ a, HasTrivialEnds (p a).half.toPiece.frame pairTwist (p a).half.time
                ((p a).value (v a)).1,
              ∑ v' with ∀ b, HasTrivialEnds (q b).half.toPiece.frame pairTwist (q b).half.time
                ((q b).value (v' b)).1, s v v' := by
  choose P Y hPY hPl hPs hPf using hpr
  choose P' Y' hPY' hPl' hPs' hPf' using hqr
  choose ht hPl using hPl
  have hS' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -F i y) univ :=
    isLocalFrameOn_neg_fun hS
  obtain ⟨Q, X₀, hQ, hQX, h1, h2, h3⟩ := SliceTerm.exists_isNeckSystem_union (hf := hS) (ht := hF)
    hL.isFrameEmbedding hL.bijective_slices hPl hPs
  let τ : (∀ a, E a → K) ≃ ∀ _ : β, ℤˣ → K :=
    { toFun := fun k b s => k (μ.symm (b, s)).1 (μ.symm (b, s)).2
      invFun := fun k a e => k (μ ⟨a, e⟩).1 (μ ⟨a, e⟩).2
      left_inv := fun k => funext₂ fun a e =>
        congrArg (fun z : Σ a, E a => k z.1 z.2) (μ.symm_apply_apply ⟨a, e⟩)
      right_inv := fun k => funext₂ fun b s =>
        congrArg (fun z : β × ℤˣ => k z.1 z.2) (μ.apply_symm_apply (b, s)) }
  have hτ : ∀ k a e, τ k (μ ⟨a, e⟩).1 (μ ⟨a, e⟩).2 = k a e := fun k a e =>
    congrFun (congrFun (τ.symm_apply_apply k) a) e
  -- the slices of the tubes
  have key : ∀ G : ∀ b, (q b).slices → Prop,
      (∀ a e z, G (μ ⟨a, e⟩).1 ((q _).copy (μ ⟨a, e⟩).2 z)) → ∀ b y, G b y := fun G hG b y => by
    obtain ⟨⟨s, z⟩, rfl⟩ := (hq b).2 y
    obtain ⟨⟨a, e⟩, h4⟩ := μ.surjective (b, s)
    obtain rfl : (μ ⟨a, e⟩).1 = b := congrArg Prod.fst h4
    obtain rfl : (μ ⟨a, e⟩).2 = s := congrArg Prod.snd h4
    exact hG a e z
  have hneg : ∀ (a : α) (e : E a), ((-(μ ⟨a, e⟩).2 : ℤˣ) : ℤ) = -((σ a e : ℤ) : ℝ) := fun a e => by
    rw [hμ, Units.val_neg, Int.cast_neg]
  have hσ : ∀ (a : α) (e : E a) (x : ℍ[ℝ]),
      (((-(μ ⟨a, e⟩).2 : ℤˣ) : ℤ) : ℝ) • x = ((σ a e : ℤ) : ℝ) • -x := fun a e x => by
    rw [hneg, neg_smul, smul_neg]
  have g1 : ∀ b D i y, (Q.reverse hS').toFun D i (φ' b y) =
      (P' b).toFun (fun i y => D i (φ' b y)) i y := fun b D i => key (fun b y =>
    (Q.reverse hS').toFun D i (φ' b y) = (P' b).toFun (fun i y => D i (φ' b y)) i y)
      (fun a e z => by
        have h4 := SliceTerm.reverse_toFun_neg (S := Q) (hf' := hS') (-D)
        rw [neg_neg] at h4
        rw [(hPY' _).toFun_eq, h4, ← hφ, h1, (hPY _).toFun_eq]
        simp only [hσ, hφ, Pi.neg_apply]) b
  have g2 : ∀ b D D' i y, (Q.reverse hS').deriv D D' i (φ' b y) =
      (P' b).deriv (fun i y => D i (φ' b y)) (fun i y => D' i (φ' b y)) i y := fun b D D' i =>
    key (fun b y => (Q.reverse hS').deriv D D' i (φ' b y) =
      (P' b).deriv (fun i y => D i (φ' b y)) (fun i y => D' i (φ' b y)) i y) (fun a e z => by
        have h4 := SliceTerm.reverse_deriv_neg (S := Q) (hf' := hS') (-D) (-D')
        rw [neg_neg, neg_neg] at h4
        rw [(hPY' _).deriv_eq, h4, ← hφ, h2, (hPY _).deriv_eq]
        simp only [hσ, hφ, Pi.neg_apply]) b
  have g3 : ∀ k b i y, -X₀ k i (φ' b y) = Y' b (τ k b) i y := fun k b i => key (fun b y =>
    -X₀ k i (φ' b y) = Y' b (τ k b) i y) (fun a e z => by
      rw [(hPY' _).form_eq, ← hφ, h3, (hPY _).form_eq, hσ, smul_neg, hτ]) b
  have g4 : ∀ k : ∀ a, E a → K, (∑ b, ∑ s : ℤˣ, (((-s : ℤˣ) : ℤ) : ℝ) * (T b).level (τ k b s)) =
      -∑ a, ∑ e, ((σ a e : ℤ) : ℝ) * (T (μ ⟨a, e⟩).1).level (k a e) := fun k => by
    rw [← Fintype.sum_prod_type' fun b s => (((-s : ℤˣ) : ℤ) : ℝ) * (T b).level (τ k b s),
      ← Fintype.sum_sigma' fun a e => ((σ a e : ℤ) : ℝ) * (T (μ ⟨a, e⟩).1).level (k a e),
      ← Finset.sum_neg_distrib]
    refine (Fintype.sum_equiv μ _ _ fun z => ?_).symm
    rw [hτ, hneg, neg_mul]
  have g5 : ⋃ b, φ' b '' ⋃ s, (q b).copy s '' V b =
      ⋃ a, φ a '' ⋃ e, (p a).copy e '' V (μ ⟨a, e⟩).1 := by
    ext x
    simp only [image_iUnion, mem_iUnion, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨b, s, z, hz, rfl⟩
      obtain ⟨⟨a, e⟩, h4⟩ := μ.surjective (b, s)
      obtain rfl : (μ ⟨a, e⟩).1 = b := congrArg Prod.fst h4
      obtain rfl : (μ ⟨a, e⟩).2 = s := congrArg Prod.snd h4
      exact ⟨a, e, z, hz, hφ a e z⟩
    · rintro ⟨a, e, z, hz, rfl⟩
      exact ⟨_, _, z, hz, (hφ a e z).symm⟩
  obtain ⟨s, d, h4, h5, hd, h6⟩ := TwistedHalf.IsSum.exists_forall_number_eq (S := Q) (hf' := hS')
    (X₀ := X₀) hL hR hPf hPf' h1 h2 g1 g2 τ h3 g3 g4 g5 hQX hF h hX hi hl hl' hU
  have hpt : ∀ (v : ∀ a, (p a).solutions) (v' : ∀ b, (q b).solutions),
      (τ fun a => (p a).point (v a)) =
      (fun b => (q b).point (v' b)) ↔
        ∀ a e, (p a).point (v a) e = (q _).point (v' (μ ⟨a, e⟩).1) (μ ⟨a, e⟩).2 := fun v v' => by
    rw [← Equiv.eq_symm_apply]
    exact ⟨fun h a e => congrFun (congrFun h a) e, fun h => funext₂ h⟩
  refine ⟨s, d, fun v v' hv => ?_, fun v v' hv => h5 v v' fun h7 => ?_, hd, h6⟩
  · obtain ⟨h7, L', R', j, g, j', g', h8, h9, h10, h11, h12, h13⟩ := h4 v v' ((hpt v v').2 hv)
    exact ⟨h7, L', R', j, g, j', g', h8, h9, ⟨hS, Q, _, h10⟩, ⟨hS', _, _, h11⟩, h12, h13⟩
  · obtain ⟨a, e, h8⟩ := hv
    exact h8 ((hpt v v').1 h7 a e)

end Net

end FurtherProofs.PropertyP
