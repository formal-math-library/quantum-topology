/-
The index on nets of solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesLevel
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumDegree

/-!
# The index on nets

The slices of finitely many halves of twisted spaces are copies of a three-manifold `N`, and the
halves are joined by tubes.  The index of a solution on a half is given by its limits up to a
constant, which is the sum of numbers that belong to the ends, less the degree of the half.  The
numbers at both sides of an end are opposite, so that the constants give the index on the union.

## Main results

* `FurtherProofs.PropertyP.isTwist_of_parts`: the action of the group on a disjoint union.
* `FurtherProofs.PropertyP.isFredholm_copies`: the operator on a half.
* `FurtherProofs.PropertyP.NetPiece.hasUnionIndex`: the index on the union.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The action of the group** on a space is determined by that on its parts. -/
theorem isTwist_of_parts {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {G : Type*} [Group G] {q : G → ℍ[ℝ]} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [MulAction G M] [Nonempty M] {ι α : Type*}
    {f : ι → (x : M) → TangentSpace J x} {K : α → Type*} [∀ a, TopologicalSpace (K a)]
    [∀ a, ChartedSpace H (K a)] [∀ a, MulAction G (K a)]
    {e : ∀ a, ι → (x : K a) → TangentSpace J x} {φ : ∀ a, K a → M}
    (hφ : ∀ a, IsFrameEmbedding J J G (e a) f (φ a)) (hφ' : ∀ x, ∃ a y, φ a y = x)
    (ht : ∀ a, IsTwist (e a) q) : IsTwist f q := by
  have h1 (a : α) (y : K a) (g : G) : (fun x => g • x) =ᶠ[𝓝 (φ a y)]
      fun x => φ a (g • ((hφ a).isLocalDiffeomorph y).localInverse x) := by
    filter_upwards [((hφ a).isLocalDiffeomorph y).localInverse_eventuallyEq_right] with x hx
    exact (congrArg (g • ·) hx.symm).trans ((hφ a).map_smul g _).symm
  have h2 (a : α) (y : K a) (g : G) : ContMDiffAt J J ∞ (fun x : M => g • x) (φ a y) := by
    have h3 := ((hφ a).isLocalDiffeomorph y).localInverse_contMDiffAt
    exact (((hφ a).isLocalDiffeomorph.contMDiff _).comp _
      (((ht a).contMDiff_smul g _).comp _ h3)).congr_of_eventuallyEq (h1 a y g)
  obtain ⟨a₀, -, -⟩ := hφ' (Classical.arbitrary M)
  refine ⟨fun g x => ?_, fun g x hx => ?_, fun g i x => ?_, (ht a₀).norm_eq_one, (ht a₀).mul⟩ <;>
    obtain ⟨a, y, rfl⟩ := hφ' x
  · exact h2 a y g
  · exact (ht a).eq_one_of_smul_eq g y ((hφ a).injective (((hφ a).map_smul g y).trans hx))
  · have h3 := (hφ a).isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)
    rw [← (hφ a).mfderiv_eq, ← (hφ a).map_smul, ← (hφ a).mfderiv_eq, ← (ht a).mfderiv_smul]
    refine (mfderiv_comp_apply y ((h2 a y g).mdifferentiableAt (by simp)) (h3 y) _).symm.trans ?_
    refine Eq.trans ?_ (mfderiv_comp_apply y (h3 _)
      (((ht a).contMDiff_smul g).mdifferentiable (by simp) y) _)
    exact congrArg (fun F => mfderiv J J F y (e a i y)) (funext fun y => ((hφ a).map_smul g y).symm)

/-- The weighted operator on a half is a Fredholm operator if the slices are copies of `N`. -/
theorem isFredholm_copies {N K : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N] [T2Space N] [MulAction (Fin 2 → ℤˣ) N] [TopologicalSpace K]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K] [IsManifold (𝓡 3) ∞ K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [T2Space K] [MulAction (Fin 2 → ℤˣ) K]
    {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {ht : IsTwist f.toFun pairTwist}
    {δ : ℝ} {g : Fin 3 → (y : K) → TangentSpace (𝓡 3) y} {α : Type*} [Fintype α] {ε : α → ℤˣ}
    {φ : α → N → K} (hφ : ∀ a, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => ((ε a : ℤ) : ℝ) • f.toFun i y) g (φ a))
    (hb : Bijective fun p : Σ _ : α, N => φ p.1 p.2)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ) (ht₁ : IsTwist g pairTwist)
    {A : K → Matrix (Fin 4) (Fin 4) ℝ} {c : K → ℍ[ℝ]} (L : TwistedHalf g A c)
    [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] : (L.weightedOperator δ).IsFredholm := by
  obtain ⟨o', ⟨e, he, he'⟩, hF⟩ := exists_orientedFrame hg
  obtain rfl : e = g := hF
  exact L.isFredholm_weightedOperator (f := ⟨e, he, he'⟩)
    (SliceTerm.injective_sliceOperator_copies (g := ⟨e, he, he'⟩) (ht₁ := ht₁) hφ hb hδ)

namespace NetPiece

variable {ϑ N P : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {ht : IsTwist f.toFun pairTwist} {δ : ℝ} {α β : Type} [Fintype α] [Fintype β] {E : α → Type}
  [∀ a, Fintype (E a)] {p : ∀ a, NetPiece ϑ N (E a) P} {q : β → NetPiece ϑ N ℤˣ P}
  {μ : (Σ a, E a) ≃ β × ℤˣ} {A : β → N → Matrix (Fin 4) (Fin 4) ℝ} {c : β → N → ℍ[ℝ]} {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S] [MulAction (Fin 2 → ℤˣ) S]
  [IsManifold (𝓡 3) ∞ S] [MeasurableSpace S] [BorelSpace S] [T2Space S] [CompactSpace S]
  [Nonempty S] {F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y} {U U' : S → Matrix (Fin 4) (Fin 4) ℝ}
  {v : S → ℍ[ℝ]} {L : TwistedHalf F U v} {R : TwistedHalf (fun i y => -F i y) U' v}
  {φ : ∀ a, (p a).slices → S} {j : ∀ a, (p a).half.toPiece → L.toPiece}
  {φ' : ∀ b, (q b).slices → S} {j' : ∀ b, (q b).half.toPiece → R.toPiece}

/-- **The index on a net**: the constants of the halves and the tubes are sums of numbers that
belong to their ends, less the degrees. -/
theorem hasUnionIndex (hL : L.IsSum (fun a => (p a).half) φ j)
    (hR : R.IsSum (fun b => (q b).half) φ' j')
    (hp : ∀ a, (p a).HasEnds f.toFun (fun e => (μ ⟨a, e⟩).2) (fun e => A (μ ⟨a, e⟩).1)
      fun e => c (μ ⟨a, e⟩).1)
    (hq : ∀ b, (q b).HasEnds f.toFun (fun s => -s) (fun _ => A b) fun _ => c b)
    (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (G : ℤˣ → ℝ) (r r' : ℝ≥0) :
    (L.later r).HasUnionIndex (R.later r')
      (∑ a, (∑ e, G (μ ⟨a, e⟩).2 - (p a).half.degree δ))
      (∑ b, (-∑ s, G s - (q b).half.degree (-δ))) := by
  have hb {E : Type} {σ : E → ℤˣ} {A c} {o : NetPiece ϑ N E P}
      (h : o.HasEnds f.toFun σ A c) : Bijective fun z : Σ _ : E, N => o.copy z.1 z.2 :=
    h.bijective.comp (Equiv.sigmaEquivProd E N).bijective
  have hts : ∀ s : ℤˣ, IsTwist (fun i y => ((s : ℤ) : ℝ) • f.toFun i y) pairTwist := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using ht
    · simpa using ht.neg
  have ht' {E : Type} {σ : E → ℤˣ} {A c} {o : NetPiece ϑ N E P} (h : o.HasEnds f.toFun σ A c) :
      IsTwist o.frame pairTwist :=
    isTwist_of_parts h.isFrameEmbedding (fun x => ⟨_, _, (h.bijective.2 x).choose_spec⟩)
      fun e => hts (σ e)
  have hFt : IsTwist F pairTwist := isTwist_of_parts hL.isFrameEmbedding
    (fun x => ⟨_, _, (hL.bijective_slices.2 x).choose_spec⟩) fun a => ht' (hp a)
  have hδ' : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame)
        ((((s : ℤ) : ℝ) * -δ) • ContinuousLinearMap.id ℝ _)) := fun s => by
    have h1 := hδ (-s)
    rwa [Units.val_neg, Int.cast_neg, neg_mul_comm] at h1
  obtain ⟨o', ⟨e, he, he'⟩, hF'⟩ := exists_orientedFrame hF
  obtain rfl : e = F := hF'
  have h1 : Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms he)
      (sliceOperator hFt he) (δ • ContinuousLinearMap.id ℝ _)) := by
    choose o₁ g hg using fun a => exists_orientedFrame (p a).isFrame
    have h2 := fun a => SliceTerm.injective_sliceOperator_copies (g := g a)
      (ht₁ := (hg a).symm ▸ ht' (hp a)) (fun s => by rw [hg]; exact (hp a).isFrameEmbedding s)
        (hb (hp a)) hδ
    obtain ⟨U, V, hU, -⟩ := exists_isOperatorSum
      (fun a => by rw [hg]; exact hL.isFrameEmbedding a) hL.bijective_slices he
      (fun a => (g a).isFrame) hFt fun a => (hg a).symm ▸ ht' (hp a)
    refine hU.injective_perturbed ?_ h2
    exact fun v a => congrFun (map_smul V δ v) a
  let _ : MeasurableSpace L.toPiece := borel _
  have : BorelSpace L.toPiece := ⟨rfl⟩
  let _ : MeasurableSpace R.toPiece := borel _
  have : BorelSpace R.toPiece := ⟨rfl⟩
  obtain ⟨T₀, H⟩ := hL.hasUnionIndex_later (f := ⟨e, he, he'⟩) hR h1
    (fun a => isFredholm_copies (hp a).isFrameEmbedding (hb (hp a)) hδ (p a).isFrame (ht' (hp a)) _)
    (fun b => isFredholm_copies (hq b).isFrameEmbedding (hb (hq b)) hδ' (q b).isFrame (ht' (hq b))
      _) r r'
  have h2 : ∑ a, ∑ e, G (μ ⟨a, e⟩).2 = ∑ _ : β, ∑ s, G s := by
    rw [← Fintype.sum_prod_type' fun (_ : β) s => G s,
      ← Fintype.sum_sigma' fun a e => G (μ ⟨a, e⟩).2]
    exact Fintype.sum_equiv μ _ _ fun _ => rfl
  refine ⟨T₀, fun X i k T hT hX hX0 P B D hP hB hb hE hB0 hD =>
    (H X i k T hT hX hX0 hP hB hb hE hB0 hD).trans ?_⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, h2]
  ring

end NetPiece

end FurtherProofs.PropertyP
