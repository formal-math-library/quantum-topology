/-
Linearised problems with a dense image over quotients by finitely many moves.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Quotient

/-!
# Linearised problems with a dense image over quotients

Let an orbifold be the quotient of the manifold over it by finitely many moves.  If the image of a
linearised problem is dense over the manifold, then it is dense over the orbifold, since solutions
may be replaced by their means over the moves.

## Main result

* `FurtherProofs.Orbifold.Problem.IsBelow.denseRange`: the theorem.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Function
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (ImaginaryForm toForm)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {s : Finset (Move I M)} {a : Move I M}

namespace OrbifoldSpace.IsUniformized

variable (hs : IsUniformized (univ : Set (Cover I M)) s) (ha : a ∈ s)
include hs ha

/-- Sums over the moves do not change when the point is moved. -/
private theorem sum_move_move {V : Type*} [AddCommMonoid V] (g : Cover I M → V) {y : Cover I M}
    (hy : y ∈ regular) : ∑ b ∈ s, g (move b (move a y)) = ∑ b ∈ s, g (move b y) := by
  have h1 {y : Cover I M} (hy : y ∈ regular) :
      ∑ b ∈ s, g (move b y) = ∑ᶠ z ∈ proj ⁻¹' {proj y}, g z := by
    have h2 : proj ⁻¹' {proj y} = ((fun b => move b y) '' s : Set (Cover I M)) := by
      refine subset_antisymm (fun z hz => hs.surjOn (mem_univ y) ⟨mem_univ z, hz⟩) ?_
      rintro _ ⟨b, hb, rfl⟩
      exact proj_move b (hs.subset_source hb (mem_univ y))
    rw [h2, finsum_mem_image (hs.injOn (mem_univ y) hy), finsum_mem_coe_finset]
  have h2 := hs.subset_source ha (mem_univ y)
  rw [h1 ((move_mem_regular_iff a h2).2 hy), h1 hy, proj_move a h2]

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] {n : ℕ} {T : MetricFrame I M n}

/-- Sums over the moves of square integrable functions are kept by the moves. -/
private theorem compLp_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : Lp V 2 T.cover.volume) : (hs.increasesAtMost_move T ha).compLp V
      (∑ b : s, (hs.increasesAtMost_move T b.2).compLp V g) =
        ∑ b : s, (hs.increasesAtMost_move T b.2).compLp V g := by
  have h1 : ∀ᵐ y ∂T.cover.volume, (∑ b : s, (hs.increasesAtMost_move T b.2).compLp V g :
      Lp V 2 T.cover.volume) y = ∑ b ∈ s, g (move b y) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun b : s =>
      (hs.increasesAtMost_move T b.2).compLp V g, Filter.eventually_all.2 fun b : s =>
        (hs.increasesAtMost_move T b.2).coeFn_compLp g] with y h2 h3
    rw [h2, Finset.sum_apply, ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun b _ => h3 b
  refine Lp.ext ?_
  filter_upwards [h1, (hs.increasesAtMost_move T ha).coeFn_compLp
    (∑ b : s, (hs.increasesAtMost_move T b.2).compLp V g),
    (hs.increasesAtMost_move T ha).quasiMeasurePreserving.ae h1,
    measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular] with y h2 h3 h4 h5
  rw [h2, h3, comp_apply, h4]
  exact hs.sum_move_move ha g (not_not.1 h5)

variable [T2Space M] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (F : MetricBundle T V) (J : F.cover.jets)

private theorem moveJets_sum : hs.moveJets F ha (∑ b : s, hs.moveJets F b.2 J) =
    ∑ b : s, hs.moveJets F b.2 J := by
  have h1 := map_sum (WithLp.fstL 2 ℝ (Lp V 2 T.cover.volume) _ ∘L F.cover.jets.subtypeL)
    (fun b : s => hs.moveJets F b.2 J) Finset.univ
  have h2 := map_sum (WithLp.sndL 2 ℝ (Lp V 2 T.cover.volume) _ ∘L F.cover.jets.subtypeL)
    (fun b : s => hs.moveJets F b.2 J) Finset.univ
  refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · exact ((congrArg ((hs.increasesAtMost_move T ha).compLp V) h1).trans
      (hs.compLp_sum ha J.1.fst)).trans h1.symm
  · exact ((congrArg ((hs.increasesAtMost_move T ha).compLp _) h2).trans
      (hs.compLp_sum ha J.1.snd)).trans h2.symm

end OrbifoldSpace.IsUniformized

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} [MeasurableSpace M] [BorelSpace M]
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Problem F.theory Λ Φ} {P' : InstantonKnot.Problem F.onCover.theory Λ Φ}
  {z : Λ × (M → FormSpace)}
  {L' : Λ × F.onCover.theory.bundle.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.cover.volume × Φ}
  {L : Λ × F.theory.bundle.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}

/-- **The linearised problem over a quotient by finitely many moves has a dense image** if it has
one over the manifold. -/
theorem Problem.IsBelow.denseRange (h : P.IsBelow P' s)
    (hs : IsUniformized (univ : Set (Cover I M)) s) (hz : F.IsConnection z.2)
    (hL' : P'.IsLinearization (z.1, z.2 ∘ proj) L') (h' : DenseRange L')
    (hL : P.IsLinearization z L) : DenseRange L := by
  have := hs.t2Space
  obtain rfl := hL.eq (h.isLinearization hs hz hL')
  let push : Lp (ImaginaryForm 4) 2 T.cover.volume × Φ →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ :=
    (T.increasesAtMost_lift.compLp (ImaginaryForm 4)).prodMap (.id ℝ Φ)
  let turn (b : s) : Lp (ImaginaryForm 4) 2 T.cover.volume × Φ →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.cover.volume × Φ :=
    ((hs.increasesAtMost_move T b.2).compLp (ImaginaryForm 4)).prodMap (.id ℝ Φ)
  -- the means over the moves
  let K (J : F.theory.bundle.cover.jets) : F.theory.bundle.cover.jets :=
    J + (s.card : ℝ)⁻¹ • ∑ b : s, (hs.moveJets F.theory.bundle b.2 J - J)
  have h1 (J : F.theory.bundle.cover.jets) (a : Move I M) (ha : a ∈ s) :
      hs.moveJets F.theory.bundle ha (K J) = K J := by
    have h2 : K J = (s.card : ℝ)⁻¹ • ∑ b : s, hs.moveJets F.theory.bundle b.2 J := by
      simp only [K, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        smul_sub]
      rw [← Nat.cast_smul_eq_nsmul ℝ,
        inv_smul_smul₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem ha)), add_sub_cancel]
    rw [h2, map_smul, hs.moveJets_sum ha]
  have h2 (x : Λ × F.onCover.theory.bundle.jets) :
      L' (x.1, K x.2) = L' x + (s.card : ℝ)⁻¹ • ∑ b : s, (turn b (L' x) - L' x) := by
    let y (b : s) : Λ × F.onCover.theory.bundle.jets :=
      (x.1, hs.moveJets F.theory.bundle b.2 x.2)
    have h3 (b : s) : L' (y b) = turn b (L' x) := h.linearization_moveJets hs hz hL' b.2 x.1 x.2
    have h4 : (x.1, K x.2) = x + (s.card : ℝ)⁻¹ • ∑ b : s, (y b - x) := by
      refine Prod.ext ?_ ?_
      · simp [y, Prod.fst_sum]
      · rw [Prod.snd_add, Prod.smul_snd, Prod.snd_sum]
        rfl
    rw [show L' (x.1, K x.2) = _ from congrArg L' h4, map_add, map_smul, map_sum]
    simp only [map_sub, h3]
  have h3 : DenseRange fun g => push (g + (s.card : ℝ)⁻¹ • ∑ b : s, (turn b g - g)) :=
    Surjective.denseRange fun f => by
      refine ⟨((hs.increasesAtMost_proj T).compLp (ImaginaryForm 4) f.1, f.2), ?_⟩
      have h4 (b : s) : turn b ((hs.increasesAtMost_proj T).compLp (ImaginaryForm 4) f.1, f.2) =
          ((hs.increasesAtMost_proj T).compLp (ImaginaryForm 4) f.1, f.2) :=
        Prod.ext (hs.compLp_move_compLp_proj T b.2 f.1) rfl
      simp only [h4, sub_self, Finset.sum_const_zero, smul_zero, add_zero]
      exact Prod.ext (hs.compLp_lift_compLp_proj T f.1) rfl
  refine (h3.comp h' (by fun_prop)).mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨(x.1, hs.pushJets F.theory.bundle (K x.2)), ?_⟩
  show push (L' (x.1, hs.pullJets F.theory.bundle (hs.pushJets F.theory.bundle (K x.2)))) = _
  rw [hs.pullJets_pushJets (h1 x.2), h2]
  rfl

end FurtherProofs.Orbifold
