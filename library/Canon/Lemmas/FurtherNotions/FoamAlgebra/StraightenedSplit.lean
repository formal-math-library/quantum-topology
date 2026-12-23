/-
Split diagrams moved to straight split diagrams.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Carried
import Canon.Lemmas.FurtherTheory.TreeChart.SplitPair
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.FurtherNotions.FoamAlgebra.SplitCollar
import Canon.Lemmas.FurtherNotions.FoamAlgebra.StraightSplit

/-!
# Split diagrams straightened

A split diagram is carried by an isotopy of space that keeps the two sides of the plane `x₀ = 0`,
its inner links by the same isotopy after another one which fixes the points of the output link.
The result is seen in a chart of the ball, so there is a straight split diagram between the new
links, and its values correspond to those of the split diagram.

## Main results

* `FurtherNotions.FoamAlgebra.Spans.of_transport`: corresponding values span together.
* `FurtherNotions.FoamAlgebra.exists_straightened_transport`,
  `FurtherNotions.FoamAlgebra.exists_straightened`: the straight split diagram.
-/

open Set Function Filter Metric Knot FoamCat Lasagna FurtherTheory.TreeChart Manifold
open scoped ContDiff Topology Manifold DirectSum InnerProductSpace

noncomputable section

namespace FurtherNotions.FoamAlgebra

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : R4) 1

variable {N : ℕ} {k : Type} [CommRing k]

/-- Values of corresponding diagrams on corresponding labels span together. -/
theorem Spans.of_transport {A : Theory.{0} k N} {ι : Type} [Fintype ι] [LinearOrder ι]
    {L L' : ι → SphereLink} {T T' : SphereLink} {D : Lasagna.Diagram L T}
    {D' : Lasagna.Diagram L' T'} (e : ∀ i p, A.space (L i) p ≃ₗ[k] A.space (L' i) p)
    (f : ∀ p, A.space T p ≃ₗ[k] A.space T' p)
    (h : ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
      DirectSum.of (fun p => A.space T' p) (D'.surface.degree N d)
          (A.evaluate D' d fun i => e i (d i) (v i)) =
        DirectSum.of (fun p => A.space T' p) (D.surface.degree N d) (f _ (A.evaluate D d v)))
    (hD : Spans A D') : Spans A D := by
  let F : (⨁ p, A.space T p) ≃ₗ[k] ⨁ p, A.space T' p := DFinsupp.mapRange.linearEquiv f
  have hF : ∀ p x, F (DirectSum.of (fun p => A.space T p) p x) =
      DirectSum.of (fun p => A.space T' p) p (f p x) := fun p x =>
    DFinsupp.mapRange_single (f := fun i => f i) (hf := fun i => map_zero _)
  have hle : (⊤ : Submodule k (⨁ p, A.space T' p)) ≤ Submodule.map F.toLinearMap
      (Submodule.span k (range fun q : Σ d : ι → ℤ × ℤ, ∀ i, A.space (L i) (d i) =>
        DirectSum.of (fun p => A.space T p) (D.surface.degree N q.1) (A.evaluate D q.1 q.2))) := by
    rw [← hD, Submodule.span_le]
    rintro _ ⟨⟨d, v⟩, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨⟨d, fun i => (e i _).symm (v i)⟩, rfl⟩, ?_⟩
    show F _ = _
    rw [hF, ← h]
    simp only [LinearEquiv.apply_symm_apply]
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := hle (Submodule.mem_top (x := F x))
  exact F.injective hxy ▸ hy

/-- A family supported off the plane `x₀ = 0` keeps its sides. -/
theorem side_apply {Θ : ℝ → R3 → R3} (hΘ : IsSupportedFamily {x | x 0 ≠ 0} Θ) (t : ℝ) {x : R3}
    (hx : x 0 ≠ 0) : side (Θ t x) = side x := by
  have hl : IsLocallyConstant fun s => side (Θ s x) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
      (hΘ.1.continuous.comp (Continuous.prodMk_left x)).continuousAt.eventually
        (eventually_side (hΘ.mapsTo s hx))
  rw [hl.apply_eq_of_preconnectedSpace t 0, hΘ.2.1]

variable {L L' : Bool → SphereLink} {T T' : SphereLink}

/-- **Split diagrams straightened**: the values of the straight diagram on the labels carried along
are the values of the split diagram, carried along. -/
theorem exists_straightened_transport (A : Theory.{0} k N) {E : Lasagna.Diagram L T}
    (hE : E.IsSplit) {K : Bool → Set R3} (hKc : ∀ b, IsCompact (K b)) (hKx : ∀ b, Convex ℝ (K b))
    (hKn : ∀ b, (K b).Nonempty) (hneg : ∀ x ∈ K false, x 0 < 0) (hpos : ∀ x ∈ K true, 0 < x 0)
    (hmem : ∀ b, ∀ p ∈ (L' b).carrier, ∃ x ∈ K b, stereoInv x = p)
    {h : Bool → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hi : ∀ b, IsSmoothlyIsotopicRefl (h b))
    (hh : ∀ b (q : S3), (h b q : R4) =
      ‖(q : R4) - splitCentre b‖⁻¹ • ((q : R4) - splitCentre b))
    {Θ G : ℝ → R3 → R3} (hΘ : IsSupportedFamily {x | x 0 ≠ 0} Θ)
    (hG : IsSupportedFamily {x | x 0 ≠ 0} G)
    (hfix : ∀ t x, stereoInv x ∈ T.carrier → Θ t x = x) {θ g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hθi : IsSmoothlyIsotopicRefl θ) (hθ : ∀ x, θ (stereoInv x) = stereoInv (Θ 1 x))
    (hgi : IsSmoothlyIsotopicRefl g) (hg : ∀ x, g (stereoInv x) = stereoInv (G 1 x))
    (hT : T.IsMappedTo g T')
    (hL : ∀ b, (L b).IsMappedTo ((h b).symm.trans (θ.trans g)) (L' b)) :
    ∃ E' : Lasagna.Diagram L' T', IsStraightSplit E' ∧
      ∀ (hγ : ∀ b, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
          ((h b).symm.trans (θ.trans g)))
        (hg₀ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
        (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)),
          DirectSum.of (fun p => A.space T' p) (E'.surface.degree N d)
              (A.evaluate E' d fun b => A.transport _ (hγ b) _ _ (hL b) (d b) (v b)) =
            DirectSum.of (fun p => A.space T' p) (E.surface.degree N d)
              (A.transport g hg₀ _ _ hT _ (A.evaluate E d v)) := by
  -- the isotopies run backwards
  obtain ⟨Θ', hΘ', hΘi⟩ := hΘ.exists_inverse
  obtain ⟨G', hG', hGi⟩ := hG.exists_inverse
  let P : ℝ → R3 → R3 := fun t x => G 1 (Θ (1 - t) x)
  let P' : ℝ → R3 → R3 := fun t x => Θ' (1 - t) (G' 1 x)
  have hP : ContDiff ℝ ∞ (uncurry P) := (hG.contDiff 1).comp
    (hΘ.1.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
  have hP' : ContDiff ℝ ∞ (uncurry P') := hΘ'.1.comp
    ((contDiff_const.sub contDiff_fst).prodMk ((hG'.contDiff 1).comp contDiff_snd))
  have hPP : ∀ t x, P t (P' t x) = x ∧ P' t (P t x) = x := fun t x => by
    simp only [P, P', (hΘi _ _).1, (hΘi _ _).2, (hGi _ _).1, (hGi _ _).2, and_self]
  have hne : ∀ t {x : R3}, x 0 ≠ 0 → P' t x 0 ≠ 0 := fun t x hx =>
    hΘ'.mapsTo _ (hG'.mapsTo _ hx)
  have hsd : ∀ t {x : R3}, x 0 ≠ 0 → side (P' t x) = side x := fun t x hx => by
    rw [side_apply hΘ' _ (hG'.mapsTo _ hx), side_apply hG' _ hx]
  -- the diagram is carried
  obtain ⟨Φ, hΦ, hn, hr⟩ := exists_shellExtension hgi
  have hΦg : ∀ p : S3, Φ p = g p := fun p => by simpa using hr p 1 (by norm_num)
  have hγi : ∀ b, IsSmoothlyIsotopicRefl ((h b).symm.trans (θ.trans g)) := fun b =>
    (hi b).symm.trans (hθi.trans hgi)
  choose φ hφ hφn hφr using fun b => exists_shellExtension (hγi b)
  have hφγ : ∀ b (p : S3), φ b p = ((h b).symm.trans (θ.trans g)) p := fun b p => by
    simpa using hφr b p 1 (by norm_num)
  obtain ⟨D, hDs, hDb, hDv⟩ := exists_carriedDiagram A hΦ hn hΦg (preserves_of_isotopicRefl hgi)
    hφ hφn hφγ (fun b => preserves_of_isotopicRefl (hγi b)) hL hT E
  have hcol : IsCollaredPair D K {q | q.1 0 ≠ 0} fun q =>
      Φ (coneRay (splitCentre (side (P' q.2 q.1))) (P' q.2 q.1, q.2)) := by
    have hside : ∀ b, ∀ x ∈ K b, x 0 ≠ 0 ∧ side x = b := fun b x hx => by
      cases b
      · exact ⟨(hneg x hx).ne, side_of_neg (hneg x hx)⟩
      · exact ⟨(hpos x hx).ne', side_of_pos (hpos x hx)⟩
    have hQ0 : ∀ x ∈ K false ∪ K true, x 0 ≠ 0 := by
      rintro x (hx | hx)
      exacts [(hside _ x hx).1, (hside _ x hx).1]
    have hQ : IsCompact (K false ∪ K true) := (hKc _).union (hKc _)
    have hO : IsOpen {x : R3 | x 0 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    -- the composite of the maps of a ball
    have hγ : ∀ b x, ((h b).symm.trans (θ.trans g)) (h b (stereoInv (P' 0 x))) = stereoInv x :=
      fun b x => by
        show g (θ ((h b).symm (h b _))) = _
        rw [(h b).symm_apply_apply, hθ, hg]
        refine congrArg stereoInv (.trans ?_ (hPP 0 x).1)
        simp only [P, sub_zero]
    have hkey : ∀ b x, ∀ p ∈ (L b).carrier, ((h b).symm.trans (θ.trans g)) p = stereoInv x →
        h b (stereoInv (P' 0 x)) = p ∧ ∀ t, P' t x = P' 0 x := fun b x p hp e => by
      have e' : h b (stereoInv (P' 0 x)) = p :=
        ((h b).symm.trans (θ.trans g)).injective ((hγ b x).trans e.symm)
      have hz : stereoInv (P' 0 x) ∈ T.carrier := by
        have h1 : (stereoInv (P' 0 x) : R4) ∈ E.surface.carrier := by
          rw [hE.2.2]
          refine ⟨b, p, hp, ?_⟩
          rw [splitRay_eq (z := P' 0 x) (by rw [← e', hh])]
          exact ⟨1, by simp, (coneRay_one _ _).symm⟩
        obtain ⟨q, hq, e⟩ := E.crosses_standard'.1.le ⟨h1, stereoInv (P' 0 x), rfl⟩
        exact (show q = stereoInv (P' 0 x) from Subtype.ext e) ▸ hq
      refine ⟨e', fun t => ?_⟩
      have hPz : P t (P' 0 x) = x := by
        conv_rhs => rw [← (hPP 0 x).1]
        simp only [P, hfix _ _ hz]
      conv_lhs => rw [← hPz, (hPP t _).2]
    have hc : IsCompact (uncurry P' '' Icc (0 : ℝ) 1 ×ˢ (K false ∪ K true)) :=
      (isCompact_Icc.prod hQ).image hP'.continuous
    refine ⟨hKc, hKx, hKn, hmem, hneg, hpos, isCollarChart_carried (isCollarChart_coneRay hc ?_) hQ
        (hO.preimage continuous_fst) (fun q hq => hQ0 _ hq.1) hP' hP hPP (fun q hq => hne _ hq)
        (fun t ht x hx => ⟨(t, x), ⟨ht, hx⟩, rfl⟩) hn,
      Eventually.of_forall fun x => ?_, fun b => ?_, ?_⟩
    · rintro _ ⟨⟨t, x⟩, hx, rfl⟩
      exact hne t (hQ0 x hx.2)
    · show Φ (coneRay _ (P' 1 x, 1)) = _
      rw [coneRay_one, hΦg, hg]
      refine congrArg (fun x => (stereoInv x : R4)) (.trans ?_ (hPP 1 x).1)
      simp only [P, sub_self, hΘ.2.1]
    · rw [eventually_nhdsSet_iff_forall]
      intro x hx
      filter_upwards [eventually_side (hside b x hx).1,
        hO.mem_nhds (hside b x hx).1] with y hy hy0
      have hb : side (P' 0 y) = b := by rw [hsd 0 hy0, hy, (hside b x hx).2]
      show (D.ball b).toFun (stereoInv y) = _
      rw [← hγ b y, ← hφγ, hDb, hE.1 b _ (sphere_subset_closedBall (Subtype.prop _)), hh]
      simp only [hb, coneRay, sub_zero, add_zero]
      rw [smul_smul, one_div, one_div, mul_inv]
    · rw [hDs]
      show Φ '' E.surface.carrier = _
      rw [hE.2.2]
      ext y
      constructor
      · rintro ⟨y, ⟨b, p, hp, hy⟩, rfl⟩
        have hp' : ((h b).symm.trans (θ.trans g)) p ∈ (L' b).carrier :=
          OrientedFramedLink.carrier_eq_image (hL b) ▸ mem_image_of_mem _ hp
        obtain ⟨x, hx, e⟩ := hmem b _ hp'
        obtain ⟨e', hc⟩ := hkey b x p hp e.symm
        rw [splitRay_eq (z := P' 0 x) (by rw [← e', hh])] at hy
        obtain ⟨t, ht, rfl⟩ := hy
        refine ⟨b, x, e ▸ hp', t, ht, ?_⟩
        simp only [hc t, hsd 0 (hside b x hx).1, (hside b x hx).2]
      · rintro ⟨b, x, hx, t, ht, rfl⟩
        obtain ⟨x', hxK, e⟩ := hmem b _ hx
        obtain rfl := stereoInv_injective e
        rw [OrientedFramedLink.carrier_eq_image (hL b)] at hx
        obtain ⟨p, hp, e⟩ := hx
        obtain ⟨e', hc⟩ := hkey b _ p hp e
        refine mem_image_of_mem _ ⟨b, p, hp, ?_⟩
        rw [splitRay_eq (z := P' 0 x') (by rw [← e', hh])]
        refine ⟨t, ht, ?_⟩
        simp only [hc t, hsd 0 (hside b _ hxK).1, (hside b _ hxK).2]
  obtain ⟨E', hE', hv⟩ := exists_isStraightSplit A hcol
  exact ⟨E', hE', fun _ _ d v => (hv d _).trans (hDv d v)⟩

/-- **Split diagrams straightened**, with some isomorphisms of the modules of the links. -/
theorem exists_straightened (A : Theory.{0} k N) {E : Lasagna.Diagram L T} (hE : E.IsSplit)
    {K : Bool → Set R3} (hKc : ∀ b, IsCompact (K b)) (hKx : ∀ b, Convex ℝ (K b))
    (hKn : ∀ b, (K b).Nonempty) (hneg : ∀ x ∈ K false, x 0 < 0) (hpos : ∀ x ∈ K true, 0 < x 0)
    (hmem : ∀ b, ∀ p ∈ (L' b).carrier, ∃ x ∈ K b, stereoInv x = p)
    {h : Bool → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hi : ∀ b, IsSmoothlyIsotopicRefl (h b))
    (hh : ∀ b (q : S3), (h b q : R4) =
      ‖(q : R4) - splitCentre b‖⁻¹ • ((q : R4) - splitCentre b))
    {Θ G : ℝ → R3 → R3} (hΘ : IsSupportedFamily {x | x 0 ≠ 0} Θ)
    (hG : IsSupportedFamily {x | x 0 ≠ 0} G)
    (hfix : ∀ t x, stereoInv x ∈ T.carrier → Θ t x = x) {θ g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hθi : IsSmoothlyIsotopicRefl θ) (hθ : ∀ x, θ (stereoInv x) = stereoInv (Θ 1 x))
    (hgi : IsSmoothlyIsotopicRefl g) (hg : ∀ x, g (stereoInv x) = stereoInv (G 1 x))
    (hT : T.IsMappedTo g T')
    (hL : ∀ b, (L b).IsMappedTo ((h b).symm.trans (θ.trans g)) (L' b)) :
    ∃ E' : Lasagna.Diagram L' T', IsStraightSplit E' ∧
      ∃ (e : ∀ b p, A.space (L b) p ≃ₗ[k] A.space (L' b) p)
        (f : ∀ p, A.space T p ≃ₗ[k] A.space T' p),
        ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)),
          DirectSum.of (fun p => A.space T' p) (E'.surface.degree N d)
              (A.evaluate E' d fun b => e b (d b) (v b)) =
            DirectSum.of (fun p => A.space T' p) (E.surface.degree N d)
              (f _ (A.evaluate E d v)) := by
  obtain ⟨E', hE', hv⟩ := exists_straightened_transport A hE hKc hKx hKn hneg hpos hmem hi hh hΘ hG
    hfix hθi hθ hgi hg hT hL
  exact ⟨E', hE', fun b p => A.transport _ (preserves_of_isotopicRefl
      ((hi b).symm.trans (hθi.trans hgi))) _ _ (hL b) p,
    fun p => A.transport _ (preserves_of_isotopicRefl hgi) _ _ hT p, hv _ _⟩

end FurtherNotions.FoamAlgebra

end
