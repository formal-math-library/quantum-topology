/-
The step from a side to the complement of a lens is read by towers.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.CompositeReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.DoubleMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.GermComposites
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensCollapse
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensFunctions
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.UpperCopies

/-!
# From a side to the complement of a lens

A side and the complement of a lens over its boundary agree about a core of the side. So steps off
the core lead from the one to the other, and they are read by every tower whose discs are bounded by
upper copies of circles that bound on the other side.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_isOrdered_side`: the ordered function of
  the complement of a lens;
* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_reading`: the steps and their readings.
-/

noncomputable section

open CategoryTheory Set Filter Function Canon FloerAnalysis FundamentalGroup
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {V : BasedSide X} {R : SideReading S T}

namespace SideReading.Lens

variable (L : R.Lens V)

/-- The points of the collar over a closed part of its parameters. -/
theorem isClosed_image_flow {Q : Set (ℝ × R.surface V)} (hQ : IsClosed Q)
    (h : ∀ z ∈ Q, z.1 ∈ Icc (-4 : ℝ) 4) :
    IsClosed ((fun z : ℝ × R.surface V => L.flow z.1 (R.incl V z.2)) '' Q) :=
  ((IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_univ) hQ fun z hz =>
    ⟨h z hz, mem_univ _⟩).image (L.isCollared.isFlowOf.continuous.comp
      (continuous_fst.prodMk ((R.incl V).continuous.comp continuous_snd)))).isClosed

/-- **The ordered function of the complement of a lens**, which is the time below the edge. -/
theorem exists_isOrdered_side : ∃ (g : X.carrier → ℝ) (Z : X.carrier → E3), IsOrdered g Z ∧
    L.side.carrier = {x | g x < 0} ∧ ∀ x, L.time x < 4 → (∀ z, ∀ t ∈ Icc (-4 : ℝ) 4,
      L.height z + 1 / 2 ≤ t → L.flow t (R.incl V z) ≠ x) → g =ᶠ[𝓝 x] L.time := by
  obtain ⟨g, Z, hg, hlow, hhigh, hmid⟩ := exists_lensFunction (R.isSmoothEmbedding V) L.isCollared
    L.range_incl L.isFold L.isLensHeight
  have hc := L.isCollared.isOrdered.splitting.cut.contMDiff.continuous
  have heq : ∀ x, ∀ t ∈ Icc (-4 : ℝ) 4, t ≤ L.height x + 1 / 2 → g (L.flow t (R.incl V x)) = t :=
    fun x t ht h => by rw [hmid x t ht, L.isFold.apply_of_le _ (by linarith)]; ring
  have hcol : ∀ y, L.time y ∈ Icc (-4 : ℝ) 4 → ∃ x, L.flow (L.time y) (R.incl V x) = y :=
    fun y hy => L.exists_flow_eq (Icc_subset_Icc (by norm_num) (by norm_num) hy)
  refine ⟨g, Z, hg, ?_, fun x hx4 hx => ?_⟩
  · rw [← compl_inj_iff, L.compl_side, R.compl_setOf_lt L.isCollared L.carrier_eq hlow hhigh hmid]
  · set Q : Set (ℝ × R.surface V) := {z | z.1 ∈ Icc (-4 : ℝ) 4 ∧ L.height z.2 + 1 / 2 ≤ z.1}
    have hQ := L.isClosed_image_flow (Q := Q) ((isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le ((L.isLensHeight.isMorseFunction.1.continuous.comp continuous_snd).add
        continuous_const) continuous_fst)) fun z hz => hz.1
    have hxQ : x ∉ (fun z : ℝ × R.surface V => L.flow z.1 (R.incl V z.2)) '' Q :=
      fun ⟨z, hz, h⟩ => hx z.2 z.1 hz.1 hz.2 h
    filter_upwards [hQ.isOpen_compl.mem_nhds hxQ,
      hc.continuousAt.eventually (eventually_lt_nhds hx4)] with y hy hy4
    by_cases hy' : L.time y ≤ -4
    · exact hlow y hy'
    · have h1 : L.time y ∈ Icc (-4 : ℝ) 4 := ⟨(not_le.1 hy').le, hy4.le⟩
      obtain ⟨z, hz⟩ := hcol y h1
      have h2 : L.time y ≤ L.height z + 1 / 2 :=
        not_lt.1 fun h => hy ⟨(L.time y, z), ⟨h1, h.le⟩, hz⟩
      have h3 := heq z _ h1 h2
      rwa [hz] at h3

/-- Near every core the ordered function of the complement of a lens is the time. -/
theorem IsCore.eventuallyEq {L : R.Lens V} {a g : X.carrier → ℝ} (ha : L.IsCore a)
    (hg : ∀ x, L.time x < 4 → (∀ z, ∀ t ∈ Icc (-4 : ℝ) 4, L.height z + 1 / 2 ≤ t →
      L.flow t (R.incl V z) ≠ x) → g =ᶠ[𝓝 x] L.time) {x : X.carrier} (hx : a x ≤ 0) :
    g =ᶠ[𝓝 x] L.time := by
  refine hg x ?_ fun z t ht h e => by linarith [ha.le_height z t ht (e ▸ hx)]
  by_cases hxw : x = X.basepoint
  · rw [hxw, ← R.incl_point V, L.time_incl]
    exact four_pos
  · exact (ha.time_neg x hx hxw).trans four_pos

/-- **The step from a side to the complement of a lens** is read by every tower over the loops of
the double whose discs are bounded by upper copies of circles that bound. -/
theorem exists_reading (hT : T.TowersAgree) (hn : S.IsNatural)
    [(T.upper (R.pair V)).Normal] :
    ∃ (p q : C(R.surface L.side, R.surface V)) (h : L.IsCollapse p q)
      (φ : S.obj V ≅ S.obj L.side) (K : Set X.carrier), X.basepoint ∈ K ∧
      S.IsCompositeOff (fun _ => True) K φ ∧
      ∀ {t : Tower (R.surface V) (R.surface L.side)}
        (hP : T.towerPair t (R.pair V) = R.pair L.side),
        t.IsOver ((MonoidHom.id _).prod (QuotientGroup.mk' (T.upper (R.pair V))))
          (MonoidHom.snd _ _) h.loops →
        (∀ {G : Type} [Group G] {ψ : R.surface L.side → R.surface L.side → G},
          (R.surface L.side).IsCocycle ψ →
            (∀ γ γ', L.IsUpperCopy γ γ' → (T.upper (R.pair V)).Bounds γ → Killed ψ γ'.range) →
              t.Extends ψ) →
        φ.hom ≫ R.hom L.side =
          R.hom V ≫ (T.towerBend t (R.pair V) ≪≫ eqToIso (congrArg T.obj hP)).hom := by
  obtain ⟨a, ha⟩ := L.exists_isCore
  obtain ⟨g, Z, hg, hgs, hga⟩ := L.exists_isOrdered_side
  have hw : L.time X.basepoint = 0 := by rw [← R.incl_point V, L.time_incl]
  have ho := L.isCollared.isOrdered
  obtain ⟨φ, hφ⟩ := exists_isCompositeOff_of_germ S ho hg ha.isSplitting ha.apply_basepoint hw
    (fun x hx h => ha.time_neg x h hx) (fun x => ha.eventuallyEq hga) L.carrier_eq hgs
  obtain ⟨p, q, c, h1, h2, h3, h4, hc, hcL, hp, H, hH⟩ := L.exists_collapse ha
  have h : L.IsCollapse p q := ⟨h1, h2, h3, h4⟩
  refine ⟨p, q, h, φ, _, ha.apply_basepoint.le, hφ, fun hP ht hd => ?_⟩
  exact R.hom_eq_towerBend hT hn ho.morse ha.isSplitting ho.splitting L.isCollared.isFlowOf
    ha.apply_basepoint hw (fun x hx h => ha.time_neg x h hx) L.carrier_eq hφ hc hcL hp h.map_point.1
    h.map_point.2 ⟨H, hH⟩ hP ht fun hψ he => hd hψ fun γ γ' hγ hB =>
      L.killed_of_extendsOff (fun x hx hxw => ha.time_neg x hx hxw) he hγ.1 hB hγ.2

end SideReading.Lens

end FurtherProofs.FloerNaturality

end
