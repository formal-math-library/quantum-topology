/-
The gluing cobordism of a surface that is cut twice and the cobordism of the first cut.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.CutCaps
import Canon.Lemmas.FurtherTheory.FRSGluing.CutCobordism
import Canon.Lemmas.FurtherTheory.FRSGluing.CutUnique

/-!
# The gluing cobordism and the cobordism of the first cut

When a surface is cut twice, a gluing cobordism that closes the hemispheres of what is left is, but
for its ribbons, the cobordism back from the surface after the first cut.

## Main results

* `FurtherTheory.FRSGluing.TwiceCut.identified_arcPairs_iff`: the points that are identified.
* `FurtherTheory.FRSGluing.TwiceCut.exists_homeomorph_cobordism`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint sqLength_spacePoint ofSpace_spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

/-- Two quotients of a compact space with the same fibres are homeomorphic. -/
theorem exists_homeomorph_of_fibres {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] {q : X → Y} {q' : X → Z}
    (hq : Continuous q) (hs : Function.Surjective q) (hq' : Continuous q')
    (hs' : Function.Surjective q') (h : ∀ a b, q' a = q' b ↔ q a = q b) :
    ∃ e : Y ≃ₜ Z, ∀ a, e (q a) = q' a := by
  let Q : C(X, Y) := ⟨q, hq⟩
  let Q' : C(X, Z) := ⟨q', hq'⟩
  have hQ : Topology.IsQuotientMap Q := .of_surjective_continuous hs hq
  have hQ' : Topology.IsQuotientMap Q' := .of_surjective_continuous hs' hq'
  have hf : Function.FactorsThrough Q' Q := fun a b e => (h a b).2 e
  have hf' : Function.FactorsThrough Q Q' := fun a b e => (h a b).1 e
  have e1 : ∀ a, hQ.lift Q' hf (q a) = q' a := DFunLike.congr_fun (hQ.lift_comp Q' hf)
  have e2 : ∀ a, hQ'.lift Q hf' (q' a) = q a := DFunLike.congr_fun (hQ'.lift_comp Q hf')
  exact ⟨{ toFun := hQ.lift Q' hf
           invFun := hQ'.lift Q hf'
           left_inv := fun x => by obtain ⟨a, rfl⟩ := hs x; rw [e1, e2]
           right_inv := fun x => by obtain ⟨a, rfl⟩ := hs' x; rw [e2, e1]
           continuous_toFun := (hQ.lift Q' hf).continuous
           continuous_invFun := (hQ'.lift Q hf').continuous }, e1⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U U' : ι → C}
  (T : TwiceCut E f ε U U' S H) {n : ℕ} (σ : ι ≃ Fin n) (coupon : ∀ i, (U' i)ᘁ ⟶ U i)

namespace TwiceCut

/-- The hemispheres of a circle are identified by the reflection. -/
theorem identified_arcPairs_iff {y y' : S.surface.carrier} :
    (T.arcPairs σ coupon).Identified y y' ↔ ∃ i u, 0 ≤ height u ∧
      ((y = T.cap i true u ∧ y' = T.cap i false (mirror u)) ∨
        (y' = T.cap i true u ∧ y = T.cap i false (mirror u))) := by
  have h : ∀ j b u, (T.arcPairs σ coupon).cap j b (spacePoint u) = T.cap (σ.symm j) b u :=
    fun j b u => congrArg (T.cap (σ.symm j) b) (ofSpace_spacePoint u)
  constructor
  · rintro ⟨j, p, hp, e⟩
    obtain ⟨u, rfl⟩ : ∃ u, spacePoint u = p := ⟨ofSpace p, spacePoint_ofSpace_of_sqLength hp.1⟩
    rw [← spacePoint_mirror, h, h] at e
    exact ⟨_, u, by simpa [height] using hp.2, e⟩
  · rintro ⟨i, u, hu, e⟩
    have h' : ∀ b v, (T.arcPairs σ coupon).cap (σ i) b (spacePoint v) = T.cap i b v := fun b v =>
      (h (σ i) b v).trans (congrArg (fun j => T.cap j b v) (σ.symm_apply_apply i))
    rw [← h', ← h', spacePoint_mirror] at e
    exact ⟨σ i, spacePoint u, ⟨sqLength_spacePoint u, by simpa [height] using hu⟩, e⟩

variable {σ coupon} {glue : S.surface.carrier → E.surface.carrier} {N : DecoratedCobordism S E}

/-- **The gluing cobordism of the hemispheres is the cobordism of the first cut** but for its
ribbons: a homeomorphism is over both ends what matches the pieces. -/
theorem exists_homeomorph_cobordism (hN : IsFoldedCobordism (T.arcPairs σ coupon) glue N)
    (hg : ∀ x ∉ equators f, glue (T.rest x) = x) :
    ∃ (h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.middle.surface.carrier)
      (e : N.toBordismB.carrier ≃ₜ T.first.cobordism.toBordismB.carrier),
      (∀ x ∉ equators f, h (T.rest x) = T.first.rest x) ∧
      (∀ i b, ∀ u ∈ polarCap ε b, h (T.cap i b u) = T.first.cap i b u) ∧
      (∀ s, e (N.toBordismB.inEnd s) = T.first.cobordism.toBordismB.inEnd (h s)) ∧
      ∀ x, e (N.toBordismB.outEnd x) = T.first.cobordism.toBordismB.outEnd x := by
  obtain ⟨h, -, h1, h2⟩ := T.pieces.exists_diffeomorph T.first.toPieces
  replace h1 : ∀ x ∉ equators f, h (T.rest x) = T.first.rest x := h1
  replace h2 : ∀ i b, ∀ u ∈ polarCap ε b, h (T.cap i b u) = T.first.cap i b u := h2
  obtain ⟨-, q, hq, hs, heq, hin, hout, hsurj, -⟩ := hN
  have hε := T.first.width.1
  set q' : Icc (0 : ℝ) 1 × S.surface.carrier → T.first.cobordism.toBordismB.carrier :=
    fun a => T.first.proj (a.1, h a.2) with hq'
  have hc' : Continuous q' :=
    T.first.proj_continuous.comp (continuous_fst.prodMk (h.continuous.comp continuous_snd))
  have hs' : Function.Surjective q' := fun x => by
    obtain ⟨a, rfl⟩ := T.first.proj_surjective x
    exact ⟨(a.1, h.symm a.2), by simp [hq']⟩
  have hcap : ∀ {i b u y}, 0 ≤ side b * height u → (h y = T.first.cap i b u ↔ y = T.cap i b u) :=
    fun {i b u y} hu => by
      rw [← h2 i b u (mem_polarCap_of_nonneg hε hu)]
      exact h.injective.eq_iff
  have heq' : ∀ a b, q' a = q' b ↔ q a = q b := fun a b => by
    rw [heq, T.first.proj_eq_iff, T.identified_arcPairs_iff]
    refine or_congr ?_ (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun i =>
      exists_congr fun u => and_congr_right fun hu => ?_)
    · rw [Prod.ext_iff, Prod.ext_iff]
      exact and_congr_right fun _ => h.injective.eq_iff
    · have hu1 : 0 ≤ side true * height u := by simpa [side] using hu
      have hu2 : 0 ≤ side false * height (mirror u) := by simpa [side] using hu
      exact or_congr (and_congr (hcap hu1) (hcap hu2)) (and_congr (hcap hu1) (hcap hu2))
  obtain ⟨e, he⟩ := exists_homeomorph_of_fibres hq hs hc' hs' heq'
  have hrest : ∀ x ∉ equators f,
      e (N.toBordismB.outEnd x) = T.first.cobordism.toBordismB.outEnd x := fun x hx => by
    have hn : T.rest x ∉ (T.arcPairs σ coupon).openCaps := fun hx' => by
      obtain ⟨j, b, p, ⟨hp, -⟩, hpx⟩ : ∃ j b, ∃ p ∈ {p ∈ hemisphere b | p.2.2 ≠ 0},
        (T.arcPairs σ coupon).cap j b p = T.rest x := by simpa [ArcPairs.openCaps] using hx'
      refine T.pieces.rest_ne_cap hx (u := ofSpace p) ?_ hpx.symm
      rw [height, spacePoint_ofSpace_of_sqLength hp.1]
      exact hp.2
    rw [← T.first.proj_top x hx, ← h1 x hx]
    refine Eq.trans ?_ (he (⟨1, right_mem_Icc.2 zero_le_one⟩, T.rest x))
    rw [hout _ hn, hg x hx]
  refine ⟨h, e, h1, h2, fun s => ?_, fun x => ?_⟩
  · rw [← hin, he]
    refine Eq.trans ?_ (T.first.proj_bottom (halfLineMk 0, h s))
    simp [hq', cylinderInCollar, collarProfile_zero]
  · by_cases hx : x ∈ equators f
    · obtain ⟨i, u, hu, rfl⟩ := mem_equators_iff.1 hx
      obtain ⟨w, hw, hs⟩ := exists_tendsto_of_height_eq_zero hu true
      have hu' : |height u| < ε := by rwa [hu, abs_zero]
      have hf : Filter.Tendsto (fun n => f i (w n)) Filter.atTop (𝓝 (f i u)) :=
        (T.first.collar_oriented i u hu').1.continuousAt.tendsto.comp hw
      refine tendsto_nhds_unique
        (((e.continuous.comp N.toBordismB.outEnd.continuous).tendsto _).comp hf)
        (Filter.Tendsto.congr' ?_
          ((T.first.cobordism.toBordismB.outEnd.continuous.tendsto _).comp hf))
      filter_upwards [hw.eventually
        ((isOpen_lt continuous_height.abs continuous_const).mem_nhds hu')] with n hn
      exact (hrest _ (T.pieces.collar_notMem hn fun h0 => by simpa [h0] using hs n)).symm
    · exact hrest x hx

end TwiceCut

end FurtherTheory.FRSGluing

end
