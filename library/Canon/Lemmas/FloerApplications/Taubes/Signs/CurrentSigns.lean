/-
Each current of immersed curves with a translation border has exactly one sign.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.CurveTransport
import Canon.Lemmas.FloerApplications.Taubes.Signs.Admissible
import Canon.Lemmas.FloerApplications.Taubes.Signs.EvenFramings
import Canon.Lemmas.FloerApplications.Taubes.Signs.ExistsComplexFraming
import Canon.Lemmas.FloerApplications.Taubes.Signs.Reordering
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.TransportChange

/-!
# Signs of currents

The sign of a current is defined by choices: a parametrisation, labels of its ends, an order of the
ends at one orbit, and two framings.  All of them give one sign.

## Main results

* `FarFloer.Taubes.exists_carriesWithSign`: two choices give the same sign.
* `FarFloer.Taubes.existsUnique_hasCurrentSign`: the sign of a current.
-/

universe u

open EmbeddedContact Filter Manifold3 Set Topology
open FloerAnalysis.Orientation (transportSign_change_left transportSign_change_right)
open SingularInstanton (Border IsLinearOn relSign isFraming_of_relSign_ne_zero TransportSign)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

/-- Framings with the relative signs one are transported with the same sign. -/
private theorem transportSign_of_relSign {U T : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] {D : ℝ → U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}
    {f₀ f₁ g₀ g₁ : Border U T} {s : ℤ} (h : TransportSign D U0 T0 Q0 f₀ f₁ s)
    (h₀ : relSign (D 0) U0 T0 Q0 g₀ f₀ = 1) (h₁ : relSign (D 1) U0 T0 Q0 f₁ g₁ = 1) :
    TransportSign D U0 T0 Q0 g₀ g₁ s := by
  obtain ⟨⟨E, rfl, h2⟩, F, rfl⟩ := h.1 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨k₀, k₀', -⟩ := isFraming_of_relSign_ne_zero (h₀.trans_ne one_ne_zero)
  obtain ⟨k₁, k₁', -⟩ := isFraming_of_relSign_ne_zero (h₁.trans_ne one_ne_zero)
  have h3 := transportSign_change_left h2 k₀ k₀' h
  rw [h₀, one_mul] at h3
  have h4 := transportSign_change_right (h.1 1 ⟨zero_le_one, le_rfl⟩).isLinearMap k₁ k₁' h3
  rwa [h₁, mul_one] at h4

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

section Lists

variable {ι : Type*} {u u' : ι → Parametrisation M} {d : OrientationData α J} {lab : EndLabels u}
  {lab' : EndLabels u'}

/-- Curves glue with at most one sign. -/
theorem EndLabels.CarriesWithSign.eq_sign {neg pos : List (Σ k, (u k).Domain)}
    {b c : Border (SectionAlong u) (FormAlong u)} {a a' : ℤ}
    (ha : lab.CarriesWithSign d neg pos b c a) (ha' : lab.CarriesWithSign d neg pos b c a') :
    a = a' := by
  obtain ⟨T, hT⟩ := ha
  obtain ⟨T', hT'⟩ := ha'
  exact (hT _ (le_max_left T T')).eq_sign (hT' _ (le_max_right T T'))

/-- Complex framings are framings with evenly many unknowns. -/
theorem IsComplexNormalFraming.isFraming_and_even {c : Border (SectionAlong u) (FormAlong u)}
    (hc : IsComplexNormalFraming α J u c) : c.IsFraming (normalOperator α J u 1)
      (normalSections α J u) (normalTargets α J u) (normalForms u) ∧ Even c.m := by
  obtain ⟨k, l, ψ, Q, A, rfl, -, h⟩ := hc
  exact ⟨h, even_two.mul_left k⟩

/-- The ends of reparametrised curves in the same order. -/
theorem EndLabels.IsListing.map {φ : (k : ι) → (u k).Domain ≃ₜ (u' k).Domain}
    (hφ : ∀ k, IsReparametrisation (u k) (u' k) (φ k))
    (hl : ∀ k, ∀ p ∈ (u k).punctures, lab'.sign k (φ k p) = lab.sign k p ∧
      lab'.orbit k (φ k p) = lab.orbit k p) {s : ℤˣ} {L : List (Σ k, (u k).Domain)}
    (h : lab.IsListing d s L) :
    lab'.IsListing d s (L.map fun x => (⟨x.1, φ x.1 x.2⟩ : Σ k, (u' k).Domain)) := by
  let E : (Σ k, (u k).Domain) ≃ Σ k, (u' k).Domain := Equiv.sigmaCongrRight fun k => (φ k).toEquiv
  refine ⟨h.1.map E.injective, fun x => ?_, ?_⟩
  · obtain ⟨⟨k, p⟩, rfl⟩ := E.surjective x
    refine (List.mem_map_of_injective E.injective).trans ((h.2.1 ⟨k, p⟩).trans ?_)
    refine (and_congr_right fun hp => ?_).trans (and_congr_left' ((hφ k).mem_punctures_iff p).symm)
    rw [← (hl k p hp).1]
    rfl
  · refine List.pairwise_map.2 (h.2.2.imp_of_mem fun {x y} hx hy hxy => ?_)
    have h1 := (hl _ _ ((h.2.1 x).1 hx).1).2
    have h2 := (hl _ _ ((h.2.1 y).1 hy).1).2
    simp only [h1, h2]
    exact hxy

variable [CompactSpace M] [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J) (hu : ∀ k, (u k).IsCurve α J) (h : lab.IsLabelling d)
  (hc : ∀ k, ∀ p ∈ (u k).punctures, IsEndCover α (lab.orbit k p) (lab.cover k p))
include hα hn hJ hu h hc

omit [CompactSpace M] [T2Space M] hα hJ hu in
/-- **The order of the ends at one orbit does not matter** for framings of the normal operator. -/
theorem EndLabels.IsListing.relSign_eq_one
    (hh : ∀ x y : Σ k, (u k).Domain, x.2 ∈ (u x.1).punctures → y.2 ∈ (u y.1).punctures →
      lab.sign x.1 x.2 = lab.sign y.1 y.2 → lab.orbit x.1 x.2 = lab.orbit y.1 y.2 →
        IsHyperbolicOrbit α (lab.orbit x.1 x.2) → x = y) {s : ℤˣ} {L L' : List (Σ k, (u k).Domain)}
    (hL : lab.IsListing d s L) (hL' : lab.IsListing d s L') {D : SectionAlong u → FormAlong u}
    {U0 : Set (SectionAlong u)} {T0 : Set (FormAlong u)} {Q0 : Set (SectionAlong u → ℝ)}
    (hD : IsLinearOn D U0 T0) {b : Border (SectionAlong u) (FormAlong u)} {T : ℝ}
    (hb : (lab.withEnds d b L T).IsFraming D U0 T0 Q0) :
    relSign D U0 T0 Q0 (lab.withEnds d b L T) (lab.withEnds d b L' T) = 1 := by
  have hO (x) (hx : x ∈ L) : lab.orbit x.1 x.2 ∈ reebOrbits α :=
    (h _ _ ((hL.2.1 x).1 hx).1).1.mem_reebOrbits
  refine hL.relSign_withEnds hL' (fun x hx => ?_) (fun x hx y hy hxy ho => ?_) hD hb
  · obtain ⟨φ, hφ, -⟩ := id hn
    obtain ⟨γ, -, -, hγ⟩ := d.isReebOrbit _ (hO x hx)
    exact (d.isFraming _ (hO x hx) _ (hc _ _ ((hL.2.1 x).1 hx).1) φ hφ _ hγ).2.1
  · obtain ⟨hx', hxs⟩ := (hL.2.1 x).1 hx
    obtain ⟨hy', hys⟩ := (hL.2.1 y).1 hy
    exact d.even_n hn (hO x hx) (fun h => hxy (hh x y hx' hy' (hxs.trans hys.symm) ho h))
      (hc _ _ hx').1

/-- Transport of framings does not depend on the order of the ends at one orbit. -/
theorem EndLabels.IsListing.transportSign
    (hi : ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z))
    (hh : ∀ x y : Σ k, (u k).Domain, x.2 ∈ (u x.1).punctures → y.2 ∈ (u y.1).punctures →
      lab.sign x.1 x.2 = lab.sign y.1 y.2 → lab.orbit x.1 x.2 = lab.orbit y.1 y.2 →
        IsHyperbolicOrbit α (lab.orbit x.1 x.2) → x = y)
    {neg neg' pos pos' : List (Σ k, (u k).Domain)} (hneg : lab.IsListing d (-1) neg)
    (hneg' : lab.IsListing d (-1) neg') (hpos : lab.IsListing d 1 pos)
    (hpos' : lab.IsListing d 1 pos') {b c : Border (SectionAlong u) (FormAlong u)} {T : ℝ} {a : ℤ}
    (ha : a ≠ 0) (hs : TransportSign (fun r => normalOperator α J u (lab.switchFunction T r))
      (normalSections α J u) (normalTargets α J u) (normalForms u) (lab.withEnds d b neg (-T))
      (lab.withEnds d c pos T) a) :
    TransportSign (fun r => normalOperator α J u (lab.switchFunction T r)) (normalSections α J u)
      (normalTargets α J u) (normalForms u) (lab.withEnds d b neg' (-T))
      (lab.withEnds d c pos' T) a := by
  have hD (r : ℝ) := isLinearOn_normalOperator hα hn hJ hu hi (lab.switchFunction T r)
  obtain ⟨hb, hc'⟩ := hs.isFraming ha
  have h1 := hneg.relSign_eq_one hn h hc hh hneg' (hD 0) hb
  exact transportSign_of_relSign hs (hneg'.relSign_eq_one hn h hc hh hneg (hD 0)
    (isFraming_of_relSign_ne_zero (h1.trans_ne one_ne_zero)).2.1)
      (hpos.relSign_eq_one hn h hc hh hpos' (hD 1) hc')

end Lists

variable {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}

/-- **Two choices give the same sign.**  Parametrisations of one current by immersed curves, with
labels and orders of the ends, translation borders and complex framings, glue with one sign. -/
theorem exists_carriesWithSign [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (d : OrientationData α J)
    (hp : IsAdmissibleOrbitSet α p) (hm : IsAdmissibleOrbitSet α m)
    {u u' : ↥𝒞.support → Parametrisation M} (hu : Parametrises α J p m 𝒞 u)
    (hu' : Parametrises α J p m 𝒞 u')
    (hi : ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z))
    (hi' : ∀ k, ∀ z ∈ (u' k).interior, Function.Injective (curveDeriv (u' k) z))
    {lab : EndLabels u} {neg pos : List (Σ k, (u k).Domain)} (h : lab.IsOrderedLabelling d neg pos)
    {lab' : EndLabels u'} {neg' pos' : List (Σ k, (u' k).Domain)}
    (h' : lab'.IsOrderedLabelling d neg' pos') {b c : Border (SectionAlong u) (FormAlong u)}
    (hb : IsTranslationBorder α J u b) (hc : IsComplexNormalFraming α J u c)
    {b' c' : Border (SectionAlong u') (FormAlong u')} (hb' : IsTranslationBorder α J u' b')
    (hc' : IsComplexNormalFraming α J u' c') : ∃ a : ℤ, IsUnit a ∧
      lab.CarriesWithSign d neg pos b c a ∧ lab'.CarriesWithSign d neg' pos' b' c' a := by
  let e := (Finite.equivFin ↥𝒞.support).symm
  obtain ⟨S⟩ := nonempty_sectionModel hα hn hJ hu.isCurve hi h.1 e
  have hφ (k) := exists_isReparametrisation hα hJ (hu.isCurve k) (hu'.isCurve k)
    ((hu.image_eq k).trans (hu'.image_eq k).symm)
  choose φ hφ using hφ
  obtain ⟨β, hβ, hβ'⟩ := S.isIdentification.exists_isReading hb.2.2.1.1
  obtain ⟨γ, hγ, hγ'⟩ := S.isIdentification.exists_isReading hc.isFraming_and_even.1.1
  have h0 {v : ↥𝒞.support → Parametrisation M} (hv : ∀ k, (v k).IsCurve α J)
      {φ : (k : ↥𝒞.support) → (u k).Domain ≃ₜ (v k).Domain}
      (hφ : ∀ k, IsReparametrisation (u k) (v k) (φ k)) {b' : Border (SectionAlong v) (FormAlong v)}
      (hb' : IsTranslationBorder α J v b') :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.FramesLike hφ δ 0 β b' := by
    obtain ⟨b₁, h1, h2⟩ := hb'.exists_isReading hα hJ hu.isCurve hv hφ
    exact S.eventually_framesLike hα hJ hβ hβ' hφ (hb.relSign_eq_one hα hn hJ hu.isCurve hi h1)
      ⟨0, h1.1⟩ h2 hb'.2.2.1.2.1
  have h1 {v : ↥𝒞.support → Parametrisation M} (hv : ∀ k, (v k).IsCurve α J)
      {φ : (k : ↥𝒞.support) → (u k).Domain ≃ₜ (v k).Domain}
      (hφ : ∀ k, IsReparametrisation (u k) (v k) (φ k)) {c' : Border (SectionAlong v) (FormAlong v)}
      (hc' : IsComplexNormalFraming α J v c') :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.FramesLike hφ δ 1 γ c' := by
    obtain ⟨c₁, h1, h2⟩ := hc'.exists_isReading hα hJ hu.isCurve hv hφ
    exact S.eventually_framesLike hα hJ hγ hγ' hφ (hc.relSign_eq_one hα hn hJ hu.isCurve hi h1)
      h1.isFraming_and_even.2 h2 hc'.isFraming_and_even.1.2.1
  have hr (k) : IsReparametrisation (u k) (u k) (.refl _) :=
    ⟨contMDiff_id, contMDiff_id, fun _ => Iff.rfl, fun _ _ => rfl⟩
  have hβ₀ := S.eventually_isBaseFraming hα hJ hβ hβ' hb.2.2.1 ⟨0, hb.1⟩
  have hγ₀ := S.eventually_isBaseFraming hα hJ hγ hγ' hc.isFraming_and_even.1
    hc.isFraming_and_even.2
  obtain ⟨δ, ⟨hA, hβδ, hγδ, k1, k2, k3, k4⟩, hδ⟩ :=
    ((S.isSurfacePotential.eventually_nondegenerate.and (hβ₀.and (hγ₀.and
      ((h0 hu.isCurve hr hb).and ((h1 hu.isCurve hr hc).and ((h0 hu'.isCurve hφ hb').and
        (h1 hu'.isCurve hφ hc'))))))).and self_mem_nhdsWithin).exists
  have hC (k) : CompactSpace (u k).Domain := (hu.isCurve k).1
  have hT (k) : T2Space (u k).Domain := (hu.isCurve k).2.1
  have : CompactSpace (sumCurve e u).Domain :=
    inferInstanceAs (CompactSpace (Σ k, (u (e k)).Domain))
  have : T2Space (sumCurve e u).Domain := inferInstanceAs (T2Space (Σ k, (u (e k)).Domain))
  have := isManifold_sumCurve (e := e) fun k => (hu.isCurve k).2.2.2.1
  obtain ⟨a, ha, key⟩ := S.exists_transportSign hα hn hJ hu.isCurve h.1
    (h.1.isEndCover hp hm hu).1 hδ hA h.2.1 h.2.2 hβδ hγδ
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have glue {v : ↥𝒞.support → Parametrisation M} (hv : Parametrises α J p m 𝒞 v)
      (hi : ∀ k, ∀ z ∈ (v k).interior, Function.Injective (curveDeriv (v k) z))
      {φ : (k : ↥𝒞.support) → (u k).Domain ≃ₜ (v k).Domain}
      (hφ : ∀ k, IsReparametrisation (u k) (v k) (φ k)) {lab' : EndLabels v}
      {neg' pos' : List (Σ k, (v k).Domain)} (h' : lab'.IsOrderedLabelling d neg' pos')
      {b' c' : Border (SectionAlong v) (FormAlong v)} (hb' : S.FramesLike hφ δ 0 β b')
      (hc' : S.FramesLike hφ δ 1 γ c') : lab'.CarriesWithSign d neg' pos' b' c' a := by
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (key hv.isCurve hφ h'.1 hb' hc')
    have hl (k) (q) (hq : q ∈ (u k).punctures) :
        lab'.sign k (φ k q) = lab.sign k q ∧ lab'.orbit k (φ k q) = lab.orbit k q := by
      obtain ⟨h1, h2, -⟩ := h.1.exists_tendsto hα hφ h'.1 hq
      exact ⟨h1, h2⟩
    obtain ⟨h1, h2⟩ := h'.1.isEndCover hp hm hv
    exact ⟨T₀, fun T hT => (h.2.1.map hφ hl).transportSign hα hn hJ hv.isCurve h'.1 h1 hi h2 h'.2.1
      (h.2.2.map hφ hl) h'.2.2 ha0 (hT₀ T hT)⟩
  exact ⟨a, .of_mul_eq_one a ha, glue hu hi hr h k1 k2, glue hu' hi' hφ h' k3 k4⟩

/-- **Signs of currents.**  A current between admissible orbit sets with immersed curves and a
translation border has exactly one sign. -/
theorem existsUnique_hasCurrentSign [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (d : OrientationData α J)
    (hp : IsAdmissibleOrbitSet α p) (hm : IsAdmissibleOrbitSet α m)
    {u : ↥𝒞.support → Parametrisation M} (hu : Parametrises α J p m 𝒞 u)
    (hi : ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z))
    {b : Border (SectionAlong u) (FormAlong u)} (hb : IsTranslationBorder α J u b) :
    ∃! σ, HasCurrentSign d p m 𝒞 σ := by
  obtain ⟨lab, neg, pos, h⟩ := exists_isOrderedLabelling hα d hu.isCurve
  obtain ⟨c, hc⟩ := exists_isComplexNormalFraming hα hn hJ hu.isCurve hi
  obtain ⟨a, ha, h1, -⟩ := exists_carriesWithSign hα hn hJ d hp hm hu hu hi hi h h hb hc hb hc
  have h2 : IsGivenSign d p m 𝒞 a :=
    isGivenSign_iff.2 ⟨ha, u, hu, hi, lab, neg, pos, b, c, h, hb, hc, h1⟩
  refine ⟨a, ⟨h2, fun τ hτ => ?_⟩, fun τ hτ => (hτ.2 a h2).symm⟩
  obtain ⟨-, u', hu', hi', lab', neg', pos', b', c', h', hb', hc', h3⟩ := isGivenSign_iff.1 hτ
  obtain ⟨a', -, h4, h5⟩ := exists_carriesWithSign hα hn hJ d hp hm hu hu' hi hi' h h' hb hc hb' hc'
  exact (h3.eq_sign h5).trans (h4.eq_sign h1)

end FarFloer.Taubes
