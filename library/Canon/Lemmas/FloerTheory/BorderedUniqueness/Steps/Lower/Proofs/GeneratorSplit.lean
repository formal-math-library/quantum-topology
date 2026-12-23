/-
Lemmas only: the generators of the families of a lower slide split over the two cores.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Setting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Map
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSumRegion
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.BandCores
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.NeckRegions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Swap

/-!
# The generators of a lower slide

In a family of a lower slide the left circles stay off the right core and the α-circles of the
piece off the left core.  The upper circles lie inside the cores, as many in the left one as the
left piece has handles, so a generator puts exactly one arc on either side and splits as a tuple of
a capped piece and one of the piece left to it.  Two families of a half slide meet only at zeros of
the wave, which are in the band cores.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_glue_of_sides`: the splitting.
* `FloerTheory.BorderedUniqueness.Lower.eventually_lowerGenerators_split`: the three families.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave)
open FarFloer.Based hiding MultiDiagram
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue (fixedSide)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- An α-circle of the piece is in the right core, one of the left piece in the left core. -/
theorem range_lowerCircle_subset_core :
    (∀ a : Fin H.alphaCount, range (lowerCircle L H (.inl (.inr a))) ⊆ rightCore L H) ∧
      ∀ a : Fin L.alphaCount, range (lowerCircle L H (.inl (.inl a))) ⊆ leftCore L H :=
  ⟨fun a => range_subset_iff.2 fun t =>
      ⟨_, notMem_disc H (alpha_notMem H a t) (ball_subset_ball (by norm_num)), rfl⟩,
    fun a => range_subset_iff.2 fun t =>
      ⟨_, notMem_disc L (alpha_notMem L a t) (ball_subset_ball (by norm_num)), rfl⟩⟩

/-- The two cores are disjoint. -/
theorem disjoint_cores : Disjoint (leftCore L H) (rightCore L H) :=
  (disjoint_leftPart_rightPart L H).mono (cores_subset_parts L H).1 (cores_subset_parts L H).2

/-- **The splitting of a generator.**  When the left members of a family numbered as the glued
lower circles miss the right core and the members of the α-circles of the piece the left core, a
tuple on it and on the upper circles is one of a capped piece and one of the piece left to it. -/
theorem exists_glue_of_sides (hn : H.genus + L.genus = (gluedBased L H).d)
    {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (hcl : ∀ a, Disjoint (range (c ((lowerIndex L H).symm (.inl (.inl a))))) (rightCore L H))
    (hcr : ∀ a, Disjoint (range (c ((lowerIndex L H).symm (.inl (.inr a))))) (leftCore L H))
    {z : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d}
    (hz : z ∈ torus (range ∘ c) ∩ torus (range ∘ (gluedBased L H).upper)) :
    ∃ (i : Fin 2) (gR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (gL : SymmetricProductSpace (gluedBased L H).Surface L.genus),
      gR ∈ torus (range ∘ cappedSelect c i) ∩ torus (range ∘ (cappedBased L H i).upper) ∧
      gL ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) ∧
      (∀ r ∈ points gR, r ∈ interior (rightCore L H)) ∧
      (∀ r ∈ points gL, r ∈ interior (leftCore L H)) ∧
      z = castTuple hn (gluePair (OpenPartialHomeomorph.refl (GluedSurface L H)) (gR, gL)) := by
  classical
  obtain ⟨t, ht, htz⟩ : ∃ t : Fin (L.genus + H.genus) → GluedSurface L H,
      (∀ k, t k ∈ range (c k)) ∧ SymmetricProductSpace.mk t = z := hz.1
  obtain ⟨p, hp, hpz⟩ : ∃ p : Fin (L.genus + H.genus) → GluedSurface L H,
      (∀ k, p k ∈ range ((gluedBased L H).upper k)) ∧ SymmetricProductSpace.mk p = z := hz.2
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff t p).1 (htz.trans hpz.symm)
  -- the point on each member and the upper circle through it
  let T : (Fin L.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin 2 → GluedSurface L H :=
    fun q => t ((lowerIndex L H).symm q)
  let e : (Fin L.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin 2 ≃ Fin L.genus ⊕ Fin H.genus :=
    (lowerIndex L H).symm.trans (σ.symm.trans (upperIndex L H))
  have hup : ∀ q, T q ∈ range (upperCircle L H (e q)) := fun q => by
    set k := σ.symm ((lowerIndex L H).symm q) with hk
    have h1 : p k = T q := by rw [hσ, comp_apply, hk, Equiv.apply_symm_apply]
    exact h1 ▸ (hp k : p k ∈ range (upperCircle L H (upperIndex L H k)))
  have hP := isSplitPiece_cappedBased L H 0
  have hL : ∀ l, range (upperCircle L H (.inl l)) ⊆ interior (leftCore L H) := fun l =>
    (congrArg range (upper_pieceUpper L H (.inl l))).symm.trans_le (hP.upper_left l)
  have hsideL : ∀ q, (e q).isLeft → T q ∈ interior (leftCore L H) := fun q hq => by
    obtain ⟨l, hl⟩ := Sum.isLeft_iff.1 hq
    exact hL l (hl ▸ hup q)
  have hsideR : ∀ q, (e q).isLeft = false → T q ∈ interior (rightCore L H) := fun q hq => by
    obtain ⟨j, hj⟩ := Sum.isRight_iff.1 (by simpa using hq)
    exact hP.upper_subset j (show T q ∈ range (upperCircle L H (.inr j)) from hj ▸ hup q)
  have hal : ∀ a, (e (.inl (.inl a))).isLeft = true := fun a => by
    by_contra hne
    exact disjoint_left.1 (hcl a) (ht _) (interior_subset (hsideR _ (by simpa using hne)))
  have har : ∀ a, (e (.inl (.inr a))).isLeft = false := fun a => by
    by_contra hne
    exact disjoint_left.1 (hcr a) (ht _) (interior_subset (hsideL _ (by simpa using hne)))
  -- one arc is on each side
  have hcount : ∑ q, (if (e q).isLeft then 1 else 0 : ℕ) = L.genus := by
    rw [e.sum_comp (fun s => if s.isLeft then 1 else 0), Fintype.sum_sum_type]
    simp
  obtain ⟨i, hi, hi'⟩ : ∃ i : Fin 2, (e (.inr i)).isLeft = false ∧
      (e (.inr (Fin.rev i))).isLeft = true := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two] at hcount
    simp only [hal, har] at hcount
    cases h0 : (e (.inr 0)).isLeft <;> cases h1 : (e (.inr 1)).isLeft <;>
      simp [h0, h1, AnalyticBorderedDiagram.genus] at hcount
    all_goals first
      | exact ⟨0, h0, h1⟩
      | exact ⟨1, h1, h0⟩
      | omega
  have hleft : ∀ k, ∃ l, e (lowerPlace L H i (.inl k)) = Sum.inl l := fun k => by
    apply Sum.isLeft_iff.1
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective k
    rcases u with u | a <;> simp [lowerPlace, hi', hal]
  have hright : ∀ k, ∃ j, e (lowerPlace L H i (.inr k)) = Sum.inr j := fun k => by
    refine Sum.isRight_iff.1 (Sum.not_isLeft.1 ?_)
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective k
    rcases u with u | a <;> simp [lowerPlace, cappedIndex, hi, har]
  choose f hf using hleft
  choose g hg using hright
  let fe := Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun a b hab => Sum.inl_injective
    ((lowerPlace_bijective L H i).1 (e.injective (by rw [hf, hf, hab]))))
  let ge := Equiv.ofBijective g (Finite.injective_iff_bijective.1 fun a b hab => Sum.inr_injective
    ((lowerPlace_bijective L H i).1 (e.injective (by rw [hg, hg, hab]))))
  let tL : Fin L.genus → GluedSurface L H := fun k => T (lowerPlace L H i (.inl k))
  let tR : Fin H.genus → GluedSurface L H := fun k => T (lowerPlace L H i (.inr k))
  refine ⟨i, SymmetricProductSpace.mk tR, SymmetricProductSpace.mk tL,
    ⟨⟨tR, fun k => ht _, rfl⟩, tR ∘ ge.symm, fun l => ?_,
      ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨ge.symm, rfl⟩).symm⟩,
    ⟨⟨tL, fun k => ht _, rfl⟩, tL ∘ fe.symm, fun l => ?_,
      ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨fe.symm, rfl⟩).symm⟩, fun r hr => ?_,
    fun r hr => ?_, ?_⟩
  · have := hup (lowerPlace L H i (.inr (ge.symm l)))
    rwa [hg, show g (ge.symm l) = l from ge.apply_symm_apply l] at this
  · have := hup (lowerPlace L H i (.inl (fe.symm l)))
    rwa [hf, show f (fe.symm l) = l from fe.apply_symm_apply l] at this
  · erw [SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn] at hr
    obtain ⟨k, rfl⟩ := hr
    exact hsideR _ (by simp [hg])
  · erw [SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn] at hr
    obtain ⟨k, rfl⟩ := hr
    exact hsideL _ (by simp [hf])
  · have hcast : ∀ {n n' : ℕ} (h : n = n') (f : Fin n → GluedSurface L H),
        castTuple h (SymmetricProductSpace.mk f) =
          SymmetricProductSpace.mk (f ∘ finCongr h.symm) := fun h f => by
      subst h
      rfl
    refine htz.symm.trans ?_
    erw [gluePair_mk, hcast]
    have key : ∀ q : Fin (H.genus + L.genus),
        Fin.append (OpenPartialHomeomorph.refl (GluedSurface L H) ∘ tR) tL q =
          t ((lowerIndex L H).symm (lowerPlace L H i (finSumFinEquiv.symm q).swap)) := fun q => by
      refine Fin.addCases (fun a => ?_) (fun a => ?_) q <;> simp [tL, tR, T]
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨(finCongr hn).symm.trans
      (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans
        ((Equiv.ofBijective _ (lowerPlace_bijective L H i)).trans (lowerIndex L H).symm))),
      funext fun k => key _⟩

section Setting

variable {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- A zero of a wave on a core is in the band cores of every arc. -/
theorem zero_mem_bandCores (hG : IsNeckBands L H Q G) (i : Fin 2) {ρ κ : ℝ} (hρ : 0 ≤ ρ)
    (hκ : 0 ≤ κ) (k : Fin (L.genus + H.genus)) {u : ℝ} (hu : Real.sin u = 0) :
    G k (u, 0) ∈ leftBandCore L H G i ρ κ ∪ rightBandCore L H G i ρ κ := by
  have hmem : G k (u, 0) ∈ range (lowerCircle L H (lowerIndex L H k)) :=
    (hG.core k).subset ⟨u, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, lowerIndex L H k = a := ⟨_, rfl⟩
  rw [ha] at hmem
  rcases a with (a | a) | l
  · exact .inl (.inl (range_lowerCircle_subset_core.2 a hmem))
  · exact .inr (.inl (range_lowerCircle_subset_core.1 a hmem))
  obtain rfl : k = arcPlace L H l := (lowerIndex L H).eq_symm_apply.2 ha
  obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 hu
  have hper := (hG.bands.isBand (arcPlace L H l)).periodic_int
  have hκ' : (0 : ℝ) ∈ Icc (-κ) κ := ⟨by linarith, hκ⟩
  obtain ⟨v, hv, he⟩ : ∃ v : ℝ, (v = 0 ∨ v = π) ∧
      G (arcPlace L H l) (n * π, 0) = G (arcPlace L H l) (v, 0) := by
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [show ((m + m : ℤ) : ℝ) * π = 0 + (m : ℝ) * (2 * π) by push_cast; ring]
      exact hper _ _ _
    · refine ⟨π, Or.inr rfl, ?_⟩
      rw [show ((2 * m + 1 : ℤ) : ℝ) * π = π + (m : ℝ) * (2 * π) by push_cast; ring]
      exact hper _ _ _
  rw [he]
  rcases eq_or_ne l i with rfl | hne
  · refine .inr (.inr ?_)
    rcases hv with rfl | rfl
    · rw [← (hG.bands.isBand _).periodic 0 0, zero_add]
      exact ⟨_, ⟨⟨by linarith [Real.pi_pos], by linarith⟩, hκ'⟩, rfl⟩
    · exact ⟨_, ⟨⟨by linarith, by linarith [Real.pi_pos]⟩, hκ'⟩, rfl⟩
  · obtain rfl : l = Fin.rev i := by fin_cases i <;> fin_cases l <;> simp_all [Fin.rev]
    refine .inl (.inr ⟨_, ⟨?_, hκ'⟩, rfl⟩)
    rcases hv with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]

/-- Small waves of a circle off a closed set stay off it. -/
theorem eventually_range_wave_subset (hG : IsNeckBands L H Q G) {C : Set (GluedSurface L H)}
    (hC : IsClosed C) {k : Fin (L.genus + H.genus)}
    (hk : Disjoint (range (lowerCircle L H (lowerIndex L H k))) C) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), Disjoint (range (bandCurve G (τ, 0) k)) C := by
  have hc : Continuous fun p : ℝ × ℝ => G k (p.2, p.1 * Real.sin p.2) :=
    (hG.bands.isBand k).contMDiff.continuous.comp (by fun_prop)
  have h : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 (2 * π), G k (t, τ * Real.sin t) ∉ C :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (hC.isOpen_compl.preimage hc).mem_nhds (by
        show G k (t, 0 * Real.sin t) ∉ C
        rw [zero_mul]
        exact disjoint_left.1 hk ((hG.core k).subset ⟨t, rfl⟩))
  filter_upwards [h] with τ hτ
  rw [hG.bands.range_bandCurve, disjoint_left]
  rintro _ ⟨t, rfl⟩
  obtain ⟨u, hu, he⟩ := Periodic.exists_mem_Ico₀
    (f := fun t => G k (t, τ * Real.sin t))
    (fun t => by simp only [Real.sin_add_two_pi, (hG.bands.isBand k).periodic])
    Real.two_pi_pos t
  simp only [wave, zero_mul, add_zero] at he ⊢
  exact he ▸ hτ u (Ico_subset_Icc_self hu)

/-- **The generators of a lower slide split**: each generator of a lower family of a slide and
the upper circles is a tuple of one capped piece and of the piece left to it, inside the cores, and
two families of a half meet in the band cores. -/
theorem eventually_lowerGenerators_split (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ)
    (hn : H.genus + L.genus = (gluedBased L H).d) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) :
    EventuallyHalved L H Q G s j ψ u₀ w₀ fun A hx τ =>
      (∀ i, circleSet (bandCurve G (τ, 0)) ∩ circleSet (slidLower A hx) ⊆
          leftBandCore L H G i ρ κ ∪ rightBandCore L H G i ρ κ ∧
        circleSet (gluedBased L H).lower ∩ circleSet (bandCurve G (τ, 0)) ⊆
          leftBandCore L H G i ρ κ ∪ rightBandCore L H G i ρ κ) ∧
      ∀ c ∈ ({slidLower A hx, bandCurve G (τ, 0), (gluedBased L H).lower} :
          Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)),
      ∀ z ∈ torus (range ∘ c) ∩ torus (range ∘ (gluedBased L H).upper),
        ∃ (i : Fin 2) (gR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
          (gL : SymmetricProductSpace (gluedBased L H).Surface L.genus),
          gR ∈ torus (range ∘ cappedSelect c i) ∩ torus (range ∘ (cappedBased L H i).upper) ∧
          gL ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) ∧
          (∀ r ∈ points gR, r ∈ interior (rightCore L H)) ∧
          (∀ r ∈ points gL, r ∈ interior (leftCore L H)) ∧
          z = castTuple hn (gluePair (OpenPartialHomeomorph.refl (GluedSurface L H)) (gR, gL)) := by
  have hψ := hS.path
  have hG := hS.bands
  have hδ1 : δ < 1 := hψ.lt.trans (by norm_num)
  obtain ⟨hcompL, hcompR⟩ := isCompact_cores L H
  have hright : ∀ p, p ∉ fixedSide L H → p ∈ rightCore L H := fun p hp => by
    obtain ⟨y, hy, rfl⟩ := not_not.1 hp
    exact ⟨y, notMem_disc H (fun h => hy (subset_closure h)) (ball_subset_ball (by norm_num)), rfl⟩
  -- small waves keep the sides of the circles
  have hwave : ∀ᶠ τ in 𝓝 (0 : ℝ),
      (∀ a, Disjoint (range (bandCurve G (τ, 0) ((lowerIndex L H).symm (.inl (.inl a)))))
        (rightCore L H)) ∧
      ∀ a, Disjoint (range (bandCurve G (τ, 0) ((lowerIndex L H).symm (.inl (.inr a)))))
        (leftCore L H) :=
    (eventually_all.2 fun a => eventually_range_wave_subset hG hcompR.isClosed (by
      rw [Equiv.apply_symm_apply]
      exact disjoint_cores.mono_left (range_lowerCircle_subset_core.2 a))).and
    (eventually_all.2 fun a => eventually_range_wave_subset hG hcompL.isClosed (by
      rw [Equiv.apply_symm_apply]
      exact disjoint_cores.symm.mono_left (range_lowerCircle_subset_core.1 a)))
  unfold EventuallyHalved
  filter_upwards [Ioo_mem_nhdsGT hψ.pos] with ε hε
  filter_upwards [Ioo_mem_nhdsGT hψ.pos] with η hη
  intro A hx hsum _
  filter_upwards [nhdsWithin_le_nhds hwave, Ioo_mem_nhdsGT hη.1] with τ hτw hτ
  have hτ1 : τ < 1 := (hτ.2.trans hη.2).trans hδ1
  have hwl : ∀ t : ℝ, |τ * Real.sin t| ≤ τ := fun t => by
    rw [abs_mul, abs_of_pos hτ.1]
    exact mul_le_of_le_one_right hτ.1.le (Real.abs_sin_le_one t)
  have hcore : ∀ k t l u, G k (t, τ * Real.sin t) = G l (u, 0) → k = l ∧ Real.sin t = 0 := by
    intro k t l u he
    have h1 : |τ * Real.sin t| < 1 := (hwl t).trans_lt hτ1
    have hkl := hG.bands.eq_of_apply_eq k l (t, τ * Real.sin t) (u, 0) h1 (by simp) he
    subst hkl
    exact ⟨rfl, (mul_eq_zero.1 ((hG.bands.isBand k).injective (t, τ * Real.sin t) (u, 0) h1
      (by simp) he).1).resolve_left hτ.1.ne'⟩
  have hwr : ∀ k, range (bandCurve G (τ, 0) k) = range fun t => G k (t, τ * Real.sin t) :=
    fun k => by simp [hG.bands.range_bandCurve, wave]
  obtain ⟨g, -, -, -, hg, -, hslid⟩ := hsum.range_slid
  have hrect : ∀ y ∈ Icc 0 (1 - η), (g y, y) ∈ Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 ∧
      (-g y, y) ∈ Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 := fun y hy => by
    obtain ⟨h1, h2⟩ := hg y hy
    have h3 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, by linarith [hy.2, hη.1]⟩
    exact ⟨⟨⟨by linarith [hε.2], by linarith [hε.2]⟩, h3⟩,
      ⟨by linarith [hε.2], by linarith [hε.2]⟩, h3⟩
  -- the wave meets the band sum only on the cores
  have hmeet : ∀ k t l p, p ∈ range (slidLower A hx l) → G k (t, τ * Real.sin t) = p →
      Real.sin t = 0 := by
    intro k t l p hp he
    rcases eq_or_ne l s with rfl | hls
    · rw [hslid] at hp
      obtain ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩ | hp := or_assoc.1 hp
      · exact (hcore k t _ u he).2
      · exfalso
        have h1 : |τ * Real.sin t| < 1 := (hwl t).trans_lt hτ1
        have h2 : |η| < 1 := by rw [abs_of_pos hη.1]; linarith [hη.2]
        have hkj := hG.bands.eq_of_apply_eq k j (t, τ * Real.sin t) (u, η) h1 h2 he
        subst hkj
        have he' : τ * Real.sin t = η :=
          ((hG.bands.isBand k).injective (t, τ * Real.sin t) (u, η) h1 h2 he).1
        linarith [(le_abs_self _).trans (hwl t), hτ.2]
      · exfalso
        obtain ⟨X, Y, hXY, hY, rfl⟩ : ∃ X Y, (X, Y) ∈ Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 ∧
            Y ≤ 1 - η ∧ ψ (X, Y) = p := by
          rcases hp with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
          exacts [⟨_, _, (hrect y hy).1, hy.2, rfl⟩, ⟨_, _, (hrect y hy).2, hy.2, rfl⟩]
        have hq : |τ * Real.sin t| ≤ δ := (hwl t).trans (hτ.2.trans hη.2).le
        rcases rect_eq_band hG.bands hψ (abs_le.2 hXY.1) hXY.2 (q := (t, τ * Real.sin t)) hq
            he.symm with ⟨rfl, hYt⟩ | ⟨-, hYt, -⟩
        · have hY' : |Y| ≤ δ := by
            rw [show Y = τ * Real.sin t from hYt]
            exact hq
          rw [hψ.apply_start X Y (abs_le.2 hXY.1) hY'] at he
          obtain ⟨-, n, hn'⟩ := (hG.bands.isBand k).injective (t, τ * Real.sin t) (u₀ + X, Y)
            (hq.trans_lt hδ1) (hY'.trans_lt hδ1) he
          have hsin : Real.sin t < 0 := by
            rw [show t = u₀ + X + (n : ℝ) * (2 * π) by linarith [show t - (u₀ + X) = _ from hn'],
              Real.sin_add_int_mul_two_pi]
            obtain ⟨hs1, hs2⟩ := hψ.start
            have := Real.sin_pos_of_pos_of_lt_pi (show 0 < u₀ + X - π by linarith [hXY.1.1])
              (show u₀ + X - π < π by linarith [hXY.1.2])
            rw [Real.sin_sub_pi] at this
            linarith
          have hYt' : Y = τ * Real.sin t := hYt
          linarith [mul_neg_of_pos_of_neg hτ.1 hsin, hXY.2.1]
        · have hYt' : 1 - Y = τ * Real.sin t := hYt
          linarith [(le_abs_self _).trans (hwl t), hτ.2]
    · rw [hsum.range_other l hls] at hp
      obtain ⟨u, rfl⟩ := hp
      exact (hcore k t l u he).2
  refine ⟨fun i => ⟨?_, ?_⟩, fun c hc z hz => ?_⟩
  · rintro p ⟨hp, hp'⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    obtain ⟨l, hl⟩ := mem_iUnion.1 hp'
    obtain ⟨t, rfl⟩ := (hwr k).subset hk
    have h0 := hmeet k t l _ hl rfl
    show G k (t, τ * Real.sin t) ∈ _
    rw [h0, mul_zero]
    exact zero_mem_bandCores hG i hρ.le hκ.le k h0
  · rintro p ⟨hp', hp⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    obtain ⟨l, hl⟩ := mem_iUnion.1 hp'
    obtain ⟨t, rfl⟩ := (hwr k).subset hk
    obtain ⟨u, hu⟩ := (hG.core l).superset hl
    have h0 := (hcore k t l u hu.symm).2
    show G k (t, τ * Real.sin t) ∈ _
    rw [h0, mul_zero]
    exact zero_mem_bandCores hG i hρ.le hκ.le k h0
  · refine exists_glue_of_sides hn (fun a => ?_) (fun a => ?_) hz
    · rcases hc with rfl | rfl | rfl
      · have hne : (lowerIndex L H).symm (.inl (.inl a)) ≠ s := fun h => hS.source a (by
          rw [← h, Equiv.apply_symm_apply])
        rw [hsum.range_other _ hne, hG.core, Equiv.apply_symm_apply]
        exact disjoint_cores.mono_left (range_lowerCircle_subset_core.2 a)
      · exact hτw.1 a
      · show Disjoint (range (lowerCircle L H (lowerIndex L H _))) _
        rw [Equiv.apply_symm_apply]
        exact disjoint_cores.mono_left (range_lowerCircle_subset_core.2 a)
    · rcases hc with rfl | rfl | rfl
      · refine disjoint_cores.symm.mono_left ?_
        set k := (lowerIndex L H).symm (.inl (.inr a)) with hk
        have hcorek : (range fun u => G k (u, 0)) ⊆ rightCore L H := by
          rw [hG.core, hk, Equiv.apply_symm_apply]
          exact range_lowerCircle_subset_core.1 a
        rcases eq_or_ne k s with hks | hks
        · rw [hks] at hcorek ⊢
          rw [hslid]
          rintro p ((⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) | hp)
          · exact hcorek ⟨u, rfl⟩
          · exact hright _ (hS.band_off (u, η) (by
              rw [abs_of_pos hη.1]; linarith [hη.2]))
          · refine hright p fun hf => disjoint_left.1 hS.path_off ?_ (Or.inl hf)
            rcases hp with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
            exacts [mem_image_of_mem ψ (hrect y hy).1, mem_image_of_mem ψ (hrect y hy).2]
        · rw [hsum.range_other _ hks]
          exact hcorek
      · exact hτw.2 a
      · show Disjoint (range (lowerCircle L H (lowerIndex L H _))) _
        rw [Equiv.apply_symm_apply]
        exact disjoint_cores.symm.mono_left (range_lowerCircle_subset_core.1 a)

end Setting

end FloerTheory.BorderedUniqueness.Lower

end
