/-
A uniform bound on the integral of the density over free compact pieces.
-/
import Canon.Lemmas.Goldman.Ergodicity.MassBound.Local
import Canon.Lemmas.Goldman.Ergodicity.HaarChart
import Canon.Lemmas.Goldman.Ergodicity.FiniteMass

/-!
# A uniform bound on free compact pieces

Thicken finitely many free compact pieces of families with `d = orbitSpaceDim ℝ E G g` parameters by
the orbit directions and the directions normal to the relation to sets of tuples in `G ^ (2 g)`.
Their Haar measure is at least a multiple of `r ^ k * ε ^ k` times the integral of the density of
the pairing, and at most a multiple of `r ^ k * ε ^ k`, so the integral is bounded independently of
the pieces.

## Main results

* `Goldman.exists_sum_setLIntegral_pairingDensity_le_of_frame`: the bound, given the comparison of
  the density with the determinant of the frame.
-/

open Set Filter Function MeasureTheory Metric LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] [ConnectedSpace G]
  {π : Type} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a, a ≠ 0 → 0 < Bc a a)

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G]
  [ConnectedSpace G] [TopologicalSpace G] [ChartedSpace E G] in
/-- Conjugating the values on the generators is conjugating the representation. -/
private theorem conjTuple_genValues (k : G) (φ : π →* G) :
    conjTuple k (genValues e φ) = genValues e (conjHom k φ) :=
  funext fun i => by simp [conjTuple, genValues]

include hB hsym hpos in
/-- **A bound on free compact pieces**, given a bound of the density of the pairing by the
determinant of the frame: the sum of the integrals of the density over finitely many compact
pieces of families with minimal infinitesimal centralisers, without two points with the same class
and with stabilisers the centre, is bounded by a constant. -/
theorem exists_sum_setLIntegral_pairingDensity_le_of_frame (hg : 2 ≤ g)
    (hframe : ∀ Lp : (Fin g ⊕ Fin g → E) ≃L[ℝ]
        ↥(Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G)) ×
          (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) ×
            ↥(Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G))),
      ∃ κ : ℝ, 0 ≤ κ ∧
        ∀ (σ : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G))
          (q : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))),
        (∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) 𝓘(ℝ, E) ∞
          (fun z => σ z γ) q) →
        ∀ s : ↥(Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G)) →L[ℝ]
            (Fin g ⊕ Fin g → E),
          (∀ w, relatorDifferential ((chartAdRep 𝓘(ℝ, E)).comp
              (translatedFamily 𝓘(ℝ, E) (genValues e (σ q)) (basePoint 𝓘(ℝ, E) g G)))
            (fun i => FreeGroup.of (Sum.inl i)) (fun i => FreeGroup.of (Sum.inr i))
            (fun i => s w (Sum.inl i), fun i => s w (Sum.inr i)) = w) →
          pairingDensity 𝓘(ℝ, E) B c σ q ≤
            κ * |(thickFrame e σ q s ∘L (Lp : (Fin g ⊕ Fin g → E) →L[ℝ] _)).det|) :
    ∃ A : ℝ≥0, ∀ {ι : Type} (t : Finset ι)
      (D K : ι → Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))))
      (σ : ι → EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G)),
      (∀ i, IsOpen (D i)) →
      (∀ i, ∀ q ∈ D i, ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)))
        𝓘(ℝ, E) ∞ (fun z => σ i z γ) q) →
      (∀ i, ∀ q ∈ D i, σ i q ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) →
      (∀ i, IsCompact (K i) ∧ K i ⊆ D i) →
      (∀ i, ∀ q ∈ K i, pairingDensity 𝓘(ℝ, E) B c (σ i) q ≠ 0) →
      (∀ i ∈ t, ∀ j ∈ t, ∀ q ∈ K i, ∀ q' ∈ K j, ∀ k : G, conjHom k (σ i q) = σ j q' →
        i = j ∧ q = q' ∧ k ∈ Subgroup.center G) →
      ∑ i ∈ t, ∫⁻ q in K i, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ i) q) ≤ A := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  have hnd : ∀ a, (∀ b, Bc a b = 0) → a = 0 := fun a ha =>
    by_contra fun h => (hpos a h).ne' (ha a)
  -- the complement of the centre and the dimensions
  set C : Submodule ℝ E := Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G) with hCo
  have hrefl : Bc.toBilinForm.IsRefl := fun x y h => by
    show Bc y x = 0
    rw [hsym]
    exact h
  have hC : IsCompl (centerSubmodule 𝓘(ℝ, E) G) C :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hrefl).2
      (Submodule.disjoint_def.2 fun x hx hx' => by_contra fun h =>
        (hpos x h).ne' (hx' x hx))
  have hdim : Module.finrank ℝ (Fin g ⊕ Fin g → E) = Module.finrank ℝ
      (C × (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) × C)) := by
    rw [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_prod,
      finrank_euclideanSpace_fin, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, smul_eq_mul, orbitSpaceDim]
    have h := Submodule.finrank_add_eq_of_isCompl hC
    have h2 : 2 * Module.finrank ℝ E ≤ 2 * g * Module.finrank ℝ E :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (g + g) * Module.finrank ℝ E = 2 * g * Module.finrank ℝ E := by ring
    omega
  let Lp : (Fin g ⊕ Fin g → E) ≃L[ℝ]
      C × (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) × C) :=
    (LinearEquiv.ofFinrankEq _ _ hdim).toContinuousLinearEquiv
  obtain ⟨κ, hκ, hfr⟩ := hframe Lp
  -- the constants
  obtain ⟨U, hUo, hU0, -, a, b, ha0, ha1, -, -, hch⟩ :=
    exists_haar_pi_chart (G := G) μ (Measure.addHaar : Measure E)
  obtain ⟨A₁, L, hL, hloc⟩ := exists_thickening_estimates e Bc hB hsym hnd hCo Lp hκ hfr μ
    (Measure.pi fun _ : Fin g ⊕ Fin g => (Measure.addHaar : Measure E))
    (pow_ne_zero (Fintype.card (Fin g ⊕ Fin g)) ha0) (ENNReal.pow_ne_top ha1)
    (W := univ.pi fun _ => U)
    ((isOpen_set_pi finite_univ fun _ _ => hUo).mem_nhds fun i _ => hU0)
    fun x S hS hSU => (hch (Fin g ⊕ Fin g) x S hSU hS).1
  obtain ⟨A₂, hcount⟩ := exists_sum_measure_thickening_le (G := G) μ hC.disjoint hg hL
  refine ⟨A₁ * A₂, fun {ι} t D K σ hD hsm hmin hK hne hfree => ?_⟩
  -- finitely many parts on which the estimates hold
  choose O δ y hOo hqO hOD hδ hyc hy0 hrel hvol using fun (i : t) (q : K i) =>
    hloc (D i) (σ i) (hD i) (hsm i) (hmin i) q ((hK i).2 q.2) (hne i q q.2)
  choose T hT using fun i : t => (hK i).1.elim_finite_subcover (O i) (hOo i)
    fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, hqO i ⟨q, hq⟩⟩
  let pt : ∀ i : t, Fin (T i).card → K i := fun i m => ((T i).equivFin.symm m).1
  let piece : ∀ i : t, Fin (T i).card → Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) :=
    fun i => disjointed fun m => O i (pt i m) ∩ K i
  have hm : ∀ (i : t) m, MeasurableSet (O i (pt i m) ∩ K i) := fun i m =>
    (hOo i _).measurableSet.inter (hK i).1.measurableSet
  have hpm : ∀ i m, MeasurableSet (piece i m) := fun i m =>
    disjointedRec (fun _ j hs => hs.diff (hm i j)) (hm i m)
  have hpsub : ∀ i m, piece i m ⊆ O i (pt i m) ∩ K i := fun i m => disjointed_subset _ m
  have hpcov : ∀ i : t, ⋃ m, piece i m = K i := fun i => by
    rw [iUnion_disjointed]
    refine subset_antisymm (iUnion_subset fun m => inter_subset_right) fun q hq => ?_
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hT i hq)
    exact mem_iUnion.2 ⟨(T i).equivFin ⟨p, hp⟩, by simpa [pt] using hqp, hq⟩
  have hsum : ∑ i ∈ t, ∫⁻ q in K i, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ i) q) =
      ∑' p : (i : t) × Fin (T i).card,
        ∫⁻ q in piece p.1 p.2, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ p.1) q) := by
    rw [← Finset.sum_coe_sort, tsum_fintype, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (congrArg (fun S : Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) => ∫⁻ q in S,
      ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ i) q)) (hpcov i).symm).trans
        ((lintegral_iUnion (hpm i) (disjoint_disjointed _) _).trans (tsum_fintype _))
  rw [hsum]
  refine tsum_setLIntegral_le_of_isCompact (A := fun p : (i : t) × Fin (T i).card => piece p.1 p.2)
    (fun p => hpm p.1 p.2) _ fun s K' hK' => ?_
  -- counting the thickened parts
  have hsub : ∀ p : s, K' p ⊆ O p.1.1 (pt p.1.1 p.1.2) ∩ K p.1.1 := fun p =>
    ((hK' p).2).trans (hpsub _ _)
  obtain ⟨δ₀, hδ₀le, hδ₀⟩ : ∃ δ₀, (∀ p : s, δ₀ ≤ δ p.1.1 (pt p.1.1 p.1.2)) ∧ 0 < δ₀ :=
    (((eventually_all.2 fun p : s => eventually_le_nhds (hδ p.1.1 (pt p.1.1 p.1.2))).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), _).exists
  obtain ⟨r₁, hr₁, hcr⟩ := hcount (fun p : s => K' p) (fun p => y p.1.1 (pt p.1.1 p.1.2)) δ₀ hδ₀
    (fun p => (hK' p).1)
    (fun p => (hyc _ _).mono (Set.prod_mono ((hsub p).trans inter_subset_left)
      (closedBall_subset_closedBall (hδ₀le p))))
    (fun p q hq w hw => hrel _ _ q (hsub p hq).1 w (hw.trans (hδ₀le p)))
    fun p p' q hq q' hq' k hk => by
      rw [hy0 _ _ q (hsub p hq).1, hy0 _ _ q' (hsub p' hq').1, conjTuple_genValues] at hk
      obtain ⟨hi, rfl, hk'⟩ := hfree _ p.1.1.2 _ p'.1.1.2 q (hsub p hq).2 q' (hsub p' hq').2 k
        (genValues_injective e hk)
      refine ⟨?_, hk'⟩
      obtain ⟨⟨i, m⟩, hp⟩ := p
      obtain ⟨⟨j, m'⟩, hp'⟩ := p'
      obtain rfl : i = j := Subtype.ext hi
      obtain rfl : m = m' := by_contra fun h => Set.disjoint_left.1
        (disjoint_disjointed (fun m => O i (pt i m) ∩ K i) h) ((hK' _).2 hq) ((hK' _).2 hq')
      rfl
  set r := min r₁ δ₀ with hr
  have hr0 : 0 < r := lt_min hr₁ hδ₀
  obtain ⟨ε₁, hε₁, hce⟩ := hcr r hr0 (min_le_left _ _)
  set ε := min ε₁ δ₀ with hε
  have hε0 : 0 < ε := lt_min hε₁ hδ₀
  set X := ENNReal.ofReal (r ^ Module.finrank ℝ C * ε ^ Module.finrank ℝ C) with hX
  have hX0 : X ≠ 0 := by rw [hX, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine (ENNReal.mul_le_mul_iff_right hX0 ENNReal.ofReal_ne_top).1 ?_
  rw [Finset.mul_sum, ← Finset.sum_coe_sort]
  refine le_trans (Finset.sum_le_sum fun (p : s) _ => hvol p.1.1 (pt p.1.1 p.1.2) (K' p)
    ((hsub p).trans inter_subset_left) (hK' p).1.measurableSet r ε hr0.le
    ((min_le_right _ _).trans (hδ₀le p)) hε0.le ((min_le_right _ _).trans (hδ₀le p))) ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul' le_rfl (hce ε hε0 (min_le_left _ _))).trans (le_of_eq ?_)
  push_cast
  ring

end Goldman

end
