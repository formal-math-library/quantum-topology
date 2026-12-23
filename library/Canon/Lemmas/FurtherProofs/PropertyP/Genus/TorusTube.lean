/-
Tubes around odd tori in coverings, and odd tori in the slices of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ThinNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.OddTorus
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusPoint
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameSign

/-!
# Tubes around odd tori

Coordinates around a torus in a four-manifold give a part of a covering, if the covering is
connected over the torus.  The orientation of the coordinates does not matter, since the plane has a
reflection.  So insertions at such tori in the slices of a neck around a surface give zero.

## Main definitions

* `FurtherProofs.PropertyP.tubeFrame`: the frame of the product of the plane and a torus.

## Main results

* `FurtherProofs.PropertyP.exists_isPart_tube`
* `FurtherProofs.PropertyP.VanishesOnTori.place_eq_zero`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The frame of the product of the plane and a torus over the coordinates. -/
def tubeFrame (i : Fin 4) (p : ℂ × EuclideanSpace ℝ (Fin 2)) :
    TangentSpace (𝓘(ℝ, ℂ).prod (𝓡 2)) p :=
  (stableFrame planeFrame torusNormal (torusTangent 0) i (p.1, FlatTorus.proj p.2) :
    ℂ × EuclideanSpace ℝ (Fin 2))

theorem isLocalFrameOn_tubeFrame : IsLocalFrameOn (𝓘(ℝ, ℂ).prod (𝓡 2))
    (ℂ × EuclideanSpace ℝ (Fin 2)) ∞ tubeFrame univ := by
  have h1 := torusPiece.isLocalDiffeomorph_mk 0 isLocalFrameOn_planeFrame
  convert isLocalFrameOn_mpullback h1 (torusPiece 0 isLocalFrameOn_planeFrame).isLocalFrameOn
    using 1
  funext i p
  exact ((h1 p).mfderivToContinuousLinearEquiv (by simp)).injective
    ((torusPiece.mfderiv_mk 0 isLocalFrameOn_planeFrame p i).trans
      (mfderiv_mpullback h1 ((torusPiece 0 isLocalFrameOn_planeFrame).frame i) p).symm)

/-- The reflection of the plane reverses the orientation. -/
theorem mfderiv_conj_tubeFrame (p : ℂ × EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) (fun p => (Complex.conjCLE p.1, p.2)) p
      (tubeFrame i p) =
        (![1, -1, 1, 1] : Fin 4 → ℝ) i • tubeFrame i (Complex.conjCLE p.1, p.2) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Complex.conjCLE p.1
      Complex.conjCLE.toContinuousLinearMap := Complex.conjCLE.hasFDerivAt.hasMFDerivAt
  have h2 := HasMFDerivAt.prodMap (p := p) h1 (hasMFDerivAt_id (I := 𝓡 2) p.2)
  rw [mfderiv_id, h1.mfderiv] at h2
  refine (DFunLike.congr_fun h2.mfderiv _).trans ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Prod.ext ?_ (one_smul ℝ _).symm
    show conj (1 : ℂ) = (1 : ℝ) • (1 : ℂ)
    simp
  · fin_cases i
    · refine Prod.ext ?_ ?_
      · show conj ((1 : ℝ) • Complex.I) = (-1 : ℝ) • ((1 : ℝ) • Complex.I)
        simp
      · show (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = (-1 : ℝ) • !₂[0, 0]
        ext i
        fin_cases i <;> simp
    all_goals
      refine Prod.ext ?_ (one_smul ℝ _).symm
      show conj ((0 : ℝ) • Complex.I) = (1 : ℝ) • ((0 : ℝ) • Complex.I)
      simp

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W} {hA : IsLabelling I A U} {hE : finrank ℝ E = 4}
  {he : IsLocalFrameOn I E ∞ e univ}

/-- **Tubes around odd tori.**  Coordinates around a torus over which the covering is connected
give a part of the covering. -/
theorem exists_isPart_tube [Nonempty (hA.piece hE he)]
    {g : ℂ × EuclideanSpace ℝ (Fin 2) → W} (hg : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 2)) I ∞ g)
    (hgU : ∀ p, g p ∈ U) {ρ : Fin 2 → ℂ × EuclideanSpace ℝ (Fin 2) → ℂ}
    (hρ : ∀ i, Continuous (ρ i)) (h : ∀ i p, ρ i p ^ 2 = A i (g p))
    (hper : ∀ p s s' (m : Fin 2 → ℤ), (∀ i, (s' i : ℝ) = s i + m i) →
      g (p, s') = g (p, s) ∧ ∀ i, ρ i (p, s') = (-1) ^ m i * ρ i (p, s))
    (hgi : ∀ p p', g p = g p' → p.1 = p'.1 ∧ ∀ i, ∃ m : ℤ, p.2 i = p'.2 i + m) :
    ∃ τ : torusPiece 0 isLocalFrameOn_planeFrame → hA.piece hE he, Piece.IsPart τ ∧
      ∀ x, hA.base hE he x ∈ range g ↔ x ∈ range τ := by
  have key (κ : ℂ ≃L[ℝ] ℂ) (hM : ∀ p, ∃ M : Matrix (Fin 4) (Fin 4) ℝ, 0 < M.det ∧ ∀ i,
      mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) I (fun p => g (κ p.1, p.2)) p (tubeFrame i p) =
        ∑ j, M i j • e j (g (κ p.1, p.2))) :
      ∃ τ : torusPiece 0 isLocalFrameOn_planeFrame → hA.piece hE he, Piece.IsPart τ ∧
        ∀ x, hA.base hE he x ∈ range g ↔ x ∈ range τ := by
    have hκ : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
        fun p : ℂ × EuclideanSpace ℝ (Fin 2) => (κ p.1, p.2) :=
      (κ.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    obtain ⟨τ, hτ, hτ1⟩ := exists_isPart_torusPiece (hA := hA) (hE := hE) (he := he) 0
      isLocalFrameOn_planeFrame (hg.contMDiff.comp hκ) (fun p => hgU _)
      (ρ := fun i p => ρ i (κ p.1, p.2)) (fun i => (hρ i).comp hκ.continuous) (fun i p => h i _)
      (fun p => hper (κ p)) (fun p p' hp => (hgi _ _ hp).imp_left fun h => κ.injective h) hM
    refine ⟨τ, hτ, fun x => ⟨fun ⟨p, hp⟩ => ?_, ?_⟩⟩
    · obtain ⟨a, ha⟩ := IsLabelling.base_eq_iff.1 (((hτ1 (κ.symm p.1, p.2)).1.trans (by
        rw [Function.comp_apply, κ.apply_symm_apply])).trans hp)
      exact ⟨a • torusPiece.mk 0 isLocalFrameOn_planeFrame (κ.symm p.1, p.2),
        (hτ.map_smul a _).trans ha⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨p, rfl⟩ := torusPiece.exists_mk_eq 0 isLocalFrameOn_planeFrame y
      exact ⟨_, (hτ1 p).1.symm⟩
  obtain ⟨N, hN, hN0, hN1⟩ := exists_frameMatrix hg isLocalFrameOn_tubeFrame he
  rcases forall_det_pos_or_neg hN hN0 with h1 | h1
  · exact key (.refl ℝ ℂ) fun p => ⟨N p, h1 p, hN1 p⟩
  · refine key Complex.conjCLE fun p => ⟨.diagonal ![1, -1, 1, 1] * N (Complex.conjCLE p.1, p.2),
      ?_, fun i => ?_⟩
    · rw [Matrix.det_mul, Matrix.det_diagonal]
      simpa [Fin.prod_univ_four] using h1 _
    · have h2 : MDifferentiableAt (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2))
          (fun p : ℂ × EuclideanSpace ℝ (Fin 2) => (Complex.conjCLE p.1, p.2)) p :=
        ((Complex.conjCLE.contDiff.contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd).mdifferentiableAt (n := ∞) (by simp)
      refine (mfderiv_comp_apply p ((hg _).contMDiffAt.mdifferentiableAt (by simp)) h2 _).trans ?_
      rw [mfderiv_conj_tubeFrame]
      refine (map_smul (mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) I g _) _ _).trans ?_
      rw [hN1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, Matrix.diagonal_mul]

end Map

/-- **Odd tori in slices.**  If the surface of a map to the circle in one slice is an odd torus,
then the insertions in all slices give zero. -/
theorem VanishesOnTori.place_eq_zero {n : Counting} (h : VanishesOnTori n) (hn : IsInvariant n)
    {K : SurfaceNeck} {E : ℂ × K → ℂ} (hE : K.slab.IsAngle fun x => E (K.angle x))
    {j : torusPiece 0 isLocalFrameOn_planeFrame → K.piece} (hj : Piece.IsPart j)
    (hjE : ∀ x, K.slab.time x = 1 / 2 → E (K.angle x) = -1 → x ∈ range j)
    {X : TwistedSpace} (hX : X.IsConnected) {k : K.piece → X.toPiece} (hk : Piece.IsPart k)
    {a b : ℝ} (hab : 0 < a ∧ a < b ∧ b < 1) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlf : (K.slab.map hk).IsFree l a b) :
    n X ((K.slab.map hk).place (hE.map hk) hab :: l) = 0 := by
  obtain ⟨σ, hσ, hσ1, t, ht, hσ2⟩ := K.exists_thinNeck hab.1.le hab.2.1 hab.2.2.le
  obtain ⟨δ, hδ, h1, h2⟩ : ∃ δ > 0, a ≤ t - δ ∧ t + δ ≤ b :=
    ⟨min (t - a) (b - t), lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2),
      by linarith [min_le_left (t - a) (b - t)], by linarith [min_le_right (t - a) (b - t)]⟩
  have hδ' : 0 < t - δ ∧ t - δ < t + δ ∧ t + δ < 1 :=
    ⟨hab.1.trans_le h1, by linarith, h2.trans_lt hab.2.2⟩
  have hlf' := hlf.mono h1 h2
  have hkS (x : K.piece) : (K.slab.map hk).time (k x) = K.slab.time x :=
    hk.injective.extend_apply _ _ x
  rw [hn.place_eq hX (hE.map hk) hab hδ' hl hlf hlf']
  refine h.eq_zero hn hX ((hk.comp hσ).comp hj) (List.pairwise_cons.2
    ⟨hlf'.disjoint fun _ => Slab.time_mem_of_mem_zeros _ hδ', hl⟩) ?_ fun p hp =>
      disjoint_left.2 ?_
  · rintro _ ⟨⟨x, -, rfl⟩, hx⟩
    have h3 : (stepBetween (t - δ) (t + δ) (K.slab.time x) : ℂ) +
        (1 - stepBetween (t - δ) (t + δ) (K.slab.time x)) * E (K.angle x) = 0 := by
      have h3 : Function.extend k (fun x => E (K.angle x)) 0 (k x) = E (K.angle x) :=
        hk.injective.extend_apply _ _ x
      rwa [← hkS, ← h3]
    have h4 := eq_half_of_add_eq_zero (hE.norm_eq_one x trivial) h3
    have h5 := (stepBetween_eq_half_iff hδ'.2.1).1 h4
    obtain ⟨y, hy, rfl⟩ := hσ2 x (h5.trans (by ring))
    rw [h4, (hσ1 y).2] at h3
    obtain ⟨z, rfl⟩ := hjE y hy (by
      push_cast at h3
      linear_combination 2 * h3)
    exact ⟨z, rfl⟩
  · rintro _ hx ⟨y, rfl⟩
    exact hlf p hp _ hx ⟨σ (j y), trivial, rfl⟩ ((hkS _).symm ▸ Ioo_subset_Icc_self (hσ1 _).1)

end FurtherProofs.PropertyP
