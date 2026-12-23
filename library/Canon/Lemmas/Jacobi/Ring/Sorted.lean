/-
The limit on thin rings of the integrals over increasing parameters.
-/
import Canon.Lemmas.Jacobi.NamingOrbits
import Canon.Lemmas.Jacobi.Ring.Limit

/-!
# Increasing parameters

The configurations of a diagram on the circle split by the turn of its legs after which the
parameters increase, so the integral is the sum over the turns of the integrals of the turned
diagrams over increasing parameters.  On thin rings these tend to the sums over the patterns of the
integrals over the coordinates whose order at distance zero is that of the legs.

## Main definitions

* `Jacobi.ThinRing.increasingSet`: the configurations with increasing parameters.

## Main results

* `Jacobi.ThinRing.knotConfigurationIntegral_eq_sum_turns`
* `Jacobi.ThinRing.tendsto_sortedIntegral`
* `Jacobi.ThinRing.tendsto_knotConfigurationIntegral_turns`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Jacobi.ThinRing

open Convergence (Config)
open TangleDiagram (halfEdgeEquiv)
open Invariance (renameConfig)
open NamingOrbits (rotations)

variable {t s : ℕ}

/-- The configurations with increasing parameters. -/
def increasingSet (t s : ℕ) : Set (Config t s) := {c | StrictMono c.1}

theorem measurableSet_setOf_strictMono_comp (g : Equiv.Perm (Fin s)) :
    MeasurableSet {c : Config t s | StrictMono (c.1 ∘ g)} := by
  have e : {c : Config t s | StrictMono (c.1 ∘ g)} =
      ⋂ (i) (j) (_ : i < j), {c | c.1 (g i) < c.1 (g j)} := by
    ext c
    simp [StrictMono]
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt ((measurable_pi_apply _).comp measurable_fst)
      ((measurable_pi_apply _).comp measurable_fst)

theorem measurableSet_increasingSet (t s : ℕ) : MeasurableSet (increasingSet t s) :=
  measurableSet_setOf_strictMono_comp (t := t) (s := s) 1

open Classical in
/-- **The integral is the sum over the turns of the integrals over increasing parameters.** -/
theorem knotConfigurationIntegral_eq_sum_turns (D : Diagram (Fin t) (Fin s)) {γ : ℝ → Space}
    (hγ : Continuous γ)
    (hint : IntegrableOn (D.knotConfigurationDensity D.edgeTails γ)
      (D.knotConfigurationDomain γ)) :
    D.knotConfigurationIntegral γ = ∑ r : rotations s,
      ∫ c in (D.map (halfEdgeEquiv (Equiv.refl _) r.1)).knotConfigurationDomain γ ∩ increasingSet t s,
        (D.map (halfEdgeEquiv (Equiv.refl _) r.1)).knotConfigurationDensity
          (D.map (halfEdgeEquiv (Equiv.refl _) r.1)).edgeTails γ c := by
  set U : rotations s → Set (Config t s) := fun g => {c | StrictMono (c.1 ∘ g.1)} with hU
  have hdm := Universality.measurableSet_domain D hγ
  have hcover : D.knotConfigurationDomain γ = ⋃ g ∈ (Finset.univ : Finset (rotations s)),
      D.knotConfigurationDomain γ ∩ U g := by
    refine Subset.antisymm (fun c hc => ?_) (iUnion₂_subset fun _ _ => inter_subset_left)
    obtain ⟨r, hr, hp⟩ := hc.2.1
    have hlen : r.length = s := by simpa using hr.perm.length_eq
    have hnd : r.Nodup := hr.nodup_iff.2 (List.nodup_finRange s)
    set f : Fin s → Fin s := fun i => r.get (i.cast hlen.symm)
    have hinj : Function.Injective f := fun i j h => by
      simpa [Fin.ext_iff] using hnd.injective_get h
    set g : Equiv.Perm (Fin s) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
    have hmap : (List.finRange s).map g = r := List.ext_get (by simp [hlen]) fun i h1 h2 => by
      simp [g, f]
    refine mem_iUnion₂.2 ⟨⟨g, show ((List.finRange s).map g).IsRotated _ from hmap.symm ▸ hr⟩,
      Finset.mem_univ _, hc, fun i j hij => ?_⟩
    exact List.pairwise_iff_get.1 hp (i.cast hlen.symm) (j.cast hlen.symm) hij
  have hdisj : (↑(Finset.univ : Finset (rotations s)) : Set (rotations s)).Pairwise
      (Function.onFun Disjoint fun g => D.knotConfigurationDomain γ ∩ U g) := fun g _ h _ hne => by
    refine disjoint_left.2 fun c hg hh => hne ?_
    have hinj : Function.Injective c.1 := fun a b e => by
      simpa using hg.1.2.2 (a₁ := Sum.inr a) (a₂ := Sum.inr b) (by simp [Diagram.knotPosition, e])
    have e := (hg.2.range_inj hh.2).1 (by
      rw [g.1.surjective.range_comp, h.1.surjective.range_comp])
    exact Subtype.ext (Equiv.ext fun i => hinj (congrFun e i))
  rw [Diagram.knotConfigurationIntegral]
  conv_lhs => rw [hcover]
  rw [integral_biUnion_finset _ (fun g _ => hdm.inter (measurableSet_setOf_strictMono_comp g.1)) hdisj
    fun g _ => hint.mono_set inter_subset_left]
  refine Fintype.sum_equiv (Equiv.inv (rotations s)) _ _ fun g => ?_
  set e := halfEdgeEquiv (Equiv.refl (Fin t)) (g⁻¹ : rotations s).1 with he
  have hrot : ((List.finRange s).map (g⁻¹ : rotations s).1).IsRotated (List.finRange s) :=
    (g⁻¹ : rotations s).2
  have hpre : renameConfig (Equiv.refl (Fin t)) (g⁻¹ : rotations s).1 ⁻¹'
      (D.knotConfigurationDomain γ ∩ U g) =
        (D.map e).knotConfigurationDomain γ ∩ increasingSet t s := by
    rw [preimage_inter, Invariance.renameConfig_preimage_domain hrot]
    congr 1
    ext c
    simp [hU, increasingSet, Function.comp_def]
  rw [← (Invariance.measurePreserving_renameConfig (Equiv.refl (Fin t))
      (g⁻¹ : rotations s).1).setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _),
    hpre]
  exact integral_congr_ae (Eventually.of_forall fun c =>
    (Invariance.knotConfigurationDensity_rename (Equiv.refl (Fin t)) _ D
      (Invariance.isEdgeDirection_edgeTails D) γ (Invariance.isEdgeDirection_edgeTails _) c).symm)

/-- Eventually the parameters are ordered as at distance zero. -/
theorem Pattern.eventually_strictMono_iff {R : RingData} {P : Pattern t s R.laps} (hP : P.Valid)
    (y : Config t s) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (StrictMono (P.param ε y) ↔ (List.finRange s).Pairwise (P.LimitBefore y)) := by
  refine (Pattern.eventually_param_lt_iff hP y).mono fun ε h => ?_
  rw [List.pairwise_iff_get]
  constructor
  · exact fun hm i j hij => (h _ _).1 (hm (by simpa using hij))
  · intro hp i j hij
    simpa using (h _ _).2 (hp (i.cast (List.length_finRange).symm)
      (j.cast (List.length_finRange).symm) hij)

/-- **The limit of the integrals over increasing parameters.** -/
theorem tendsto_sortedIntegral (R : RingData) (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree) :
    Tendsto (fun ε => ∫ c in D.knotConfigurationDomain (ringCurve R ε) ∩ increasingSet t s,
        D.knotConfigurationDensity D.edgeTails (ringCurve R ε) c) (𝓝[>] 0)
      (𝓝 (∑ᶠ P ∈ {P : Pattern t s R.laps | P.Valid},
        ∫ y in P.limitDomain ∩ {y | (List.finRange s).Pairwise (P.LimitBefore y)},
          P.density D 0 y)) :=
  tendsto_setIntegral_knotConfigurationDensity R D hD (measurableSet_setOf_strictMono_comp 1)
    (fun P => {y | (List.finRange s).Pairwise (P.LimitBefore y)}) fun _ hP =>
      Eventually.of_forall fun y => Pattern.eventually_strictMono_iff hP y

open Classical in
/-- **The limit of the integrals as a sum over the turns of the legs.** -/
theorem tendsto_knotConfigurationIntegral_turns (R : RingData) (D : Diagram (Fin t) (Fin s))
    (hD : D.IsLoopFree) :
    Tendsto (fun ε => D.knotConfigurationIntegral (ringCurve R ε)) (𝓝[>] 0)
      (𝓝 (∑ r : rotations s, ∑ᶠ P ∈ {P : Pattern t s R.laps | P.Valid},
        ∫ y in P.limitDomain ∩ {y | (List.finRange s).Pairwise (P.LimitBefore y)},
          P.density (D.map (halfEdgeEquiv (Equiv.refl _) r.1)) 0 y)) := by
  refine (tendsto_finsetSum _ fun r _ => tendsto_sortedIntegral R
    (D.map (halfEdgeEquiv (Equiv.refl _) r.1))
      ((Invariance.isLoopFree_rename_iff _ _ D).2 hD)).congr' ?_
  obtain ⟨C, ε₀, hε₀, hC, -⟩ :=
    exists_uniform_bounds R D hD (Invariance.isEdgeDirection_edgeTails D)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hε₀)] with ε hε hle
  refine (knotConfigurationIntegral_eq_sum_turns D (contDiff_ringCurve R ε).continuous
    ⟨(Convergence.measurable_density (contDiff_ringCurve R ε) D _).aestronglyMeasurable,
      ((lintegral_mono_set (knotConfigurationDomain_subset D ε)).trans
        (hC ε hε hle)).trans_lt ENNReal.ofReal_lt_top⟩).symm

end Jacobi.ThinRing

end
