/-
The part of a band just above its lower level.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Slab
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.Proofs.ConnectedHandles.BandCopy

/-!
# The lower end of the band of a bordism

A function on the double of a bordism which has, off the band, the germ of the copied height is near
the lower level the collar coordinate.  So the part of the band below a level close to the lower one
is a product with the incoming end.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_homotopyEquiv_low`: the lower part and the incoming
  end.
* `FurtherProofs.InvolutiveCobordism.nonempty_singularCohomologyB_equiv_band`: the band and the
  bordism.
-/

open scoped Manifold ContDiff Topology
open Set AlgebraicTopology BordismB
open FurtherProofs.DInvariant.BordismB

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} {f : W.carrier → ℝ} {b δ : ℝ}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
  [IsManifold (𝓡 (m + 1)) ∞ X] {j : W.carrier → X} {g g' : X → ℝ} {O : Set X}

/-- A function with the germ of the copied height off the band is the height just above the lower
level. -/
theorem exists_eq_low (hB : IsBandCopy W f b j g O) (hf : Continuous f)
    (hg' : Continuous g') (hband : HandleCalculus.IsHeightBand (m + 1) g' O b (1 - b))
    (hout : ∀ z ∉ O, g' =ᶠ[𝓝 z] g) {c : ℝ} (hc : b < c) :
    ∃ s, b < s ∧ s ≤ c ∧ ∀ w, f w ∈ Ioo b (1 - b) → g' (j w) < s ∨ f w < s → g' (j w) = f w := by
  have hO : ∀ {w}, f w ∈ Ioo b (1 - b) → j w ∈ O := fun {w} hw => hB.eq_image ▸ ⟨w, hw, rfl⟩
  have hnO : ∀ {w}, f w ∉ Ioo b (1 - b) → j w ∉ O := fun {w} hw h => by
    obtain ⟨v, hv, e⟩ := hB.eq_image.subset h
    exact hw (hB.injective e ▸ hv)
  set Z := {w | f w ∈ Icc b (1 - b)} \ interior {w | g' (j w) = f w}
  have hZ : IsCompact Z := ((isClosed_Icc.preimage hf).sdiff isOpen_interior).isCompact
  have hpos : ∀ w ∈ Z, b < min (g' (j w)) (f w) := fun w hw => by
    have hends : f w = b ∨ f w = 1 - b → w ∈ interior {w | g' (j w) = f w} := fun he => by
      have h : g' ∘ j =ᶠ[𝓝 w] f := ((hout _ (hnO (by
        rcases he with he | he <;> rw [he] <;> simp))).comp_tendsto
          hB.continuous.continuousAt).trans (hB.eventuallyEq w he)
      exact mem_interior_iff_mem_nhds.2 h
    rcases eq_or_lt_of_le hw.1.1 with h | h
    · exact absurd (hends (Or.inl h.symm)) hw.2
    rcases eq_or_lt_of_le hw.1.2 with h' | h'
    · exact absurd (hends (Or.inr h')) hw.2
    · exact lt_min (hband.mem_Ioo _ (hO ⟨h, h'⟩)).1 h
  obtain ⟨s, hbs, hsc, hsZ⟩ : ∃ s, b < s ∧ s ≤ c ∧ ∀ w ∈ Z, s ≤ min (g' (j w)) (f w) := by
    rcases Z.eq_empty_or_nonempty with h | h
    · exact ⟨c, hc, le_rfl, fun w hw => absurd hw (h ▸ notMem_empty w)⟩
    · obtain ⟨w₀, hw₀, hmin⟩ := hZ.exists_isMinOn h ((hg'.comp hB.continuous).min hf).continuousOn
      exact ⟨min c (min (g' (j w₀)) (f w₀)), lt_min hc (hpos w₀ hw₀), min_le_left _ _,
        fun w hw => (min_le_right _ _).trans (hmin hw)⟩
  refine ⟨s, hbs, hsc, fun w hw hlow => by_contra fun hne => ?_⟩
  have := hsZ w ⟨Ioo_subset_Icc_self hw, fun h => hne (interior_subset h :)⟩
  rcases hlow with h | h <;> linarith [min_le_left (g' (j w)) (f w), min_le_right (g' (j w)) (f w)]

/-- **The lower end of the band.**  Below levels close to the lower one the band has the homotopy
type of the incoming end. -/
theorem exists_homotopyEquiv_low [T2Space X] (hB : IsBandCopy W f b j g O)
    (hh : IsCollaredHeight W f δ) (hf : Continuous f) (hb : 0 < b) (hbδ : b < δ)
    (hg' : Continuous g') (hband : HandleCalculus.IsHeightBand (m + 1) g' O b (1 - b))
    (hout : ∀ z ∉ O, g' =ᶠ[𝓝 z] g) {c : ℝ} (hc : b < c) :
    ∃ s, b < s ∧ s ≤ c ∧
      Nonempty (ContinuousMap.HomotopyEquiv ↥{x | x ∈ O ∧ g' x < s} M.carrier) := by
  have hδ := hh.le_eighth
  obtain ⟨s, hbs, hsc, hs⟩ := exists_eq_low hB hf hg' hband hout (c := min c (min δ (1 - b)))
    (lt_min hc (lt_min hbδ (by linarith)))
  have hsδ : s ≤ δ := hsc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsb : s ≤ 1 - b := hsc.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨s, hbs, hsc.trans (min_le_left _ _), ?_⟩
  have hjc : Topology.IsClosedEmbedding j := hB.continuous.isClosedEmbedding hB.injective
  have hlow : {x | x ∈ O ∧ g' x < s} = j '' {w | f w ∈ Ioo b s} := by
    ext x
    constructor
    · rintro ⟨hx, hlt⟩
      obtain ⟨w, hw, rfl⟩ := hB.eq_image.subset hx
      exact ⟨w, ⟨hw.1, (hs w hw (Or.inl hlt)) ▸ hlt⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hwb : f w ∈ Ioo b (1 - b) := ⟨hw.1, hw.2.trans_le hsb⟩
      exact ⟨hB.eq_image ▸ ⟨w, hwb, rfl⟩, by rw [hs w hwb (Or.inr hw.2)]; exact hw.2⟩
  let γ : C(↥(Ioo b s) × M.carrier, W.carrier) :=
    ⟨fun p => W.inCollar (Manifold.halfLineMk p.1.1, p.2), W.continuous_inCollar.comp
      ((Manifold.continuous_halfLineMk.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)⟩
  have hcoord : ∀ t : ↥(Ioo b s), (Manifold.halfLineMk t.1).1 0 = t.1 := fun t =>
    Manifold.halfLineCoord_mk_of_nonneg (hb.trans t.2.1).le
  have hγf : ∀ p, f (γ p) = p.1.1 := fun p =>
    (hh.inCollar _ ((hcoord p.1).symm ▸ p.1.2.2.trans_le hsδ :
      ((Manifold.halfLineMk p.1.1, p.2) : EuclideanHalfSpace 1 × M.carrier).1.1 0 < δ)).trans
      (hcoord p.1)
  let γ' : C(↥(Ioo b s) × M.carrier, ↥({w | f w ∈ Ioo b s})) :=
    ⟨fun p => ⟨γ p, show f (γ p) ∈ Ioo b s from (hγf p).symm ▸ p.1.2⟩, γ.continuous.subtype_mk _⟩
  have hγ' : IsHomeomorph γ' := by
    refine ⟨γ'.continuous, ?_, fun p q e => ?_, fun w => ?_⟩
    · have hmk : IsOpenMap fun t : ↥(Ioo b s) => Manifold.halfLineMk t.1 := fun U hU => by
        rw [show (fun t : ↥(Ioo b s) => Manifold.halfLineMk t.1) '' U =
            Manifold.halfLineCoord ⁻¹' (Subtype.val '' U) from Set.ext fun p =>
          ⟨fun ⟨t, ht, e⟩ => ⟨t, ht, by rw [← e]; exact (hcoord t).symm⟩,
            fun ⟨t, ht, e⟩ => ⟨t, ht, by
              show Manifold.halfLineMk t.1 = p
              rw [e, Manifold.halfLineMk_coord]⟩⟩]
        exact (isOpen_Ioo.isOpenMap_subtype_val U hU).preimage Manifold.continuous_halfLineCoord
      exact (W.isOpenEmbedding_inCollar.isOpenMap.comp (hmk.prodMap IsOpenMap.id)).codRestrict _
    · have e' : W.inCollar (Manifold.halfLineMk p.1.1, p.2) =
          W.inCollar (Manifold.halfLineMk q.1.1, q.2) := congrArg Subtype.val e
      have e'' := W.injective_inCollar e'
      exact Prod.ext (Subtype.ext (by rw [← hγf p, ← hγf q, show γ p = γ q from e']))
        (congrArg Prod.snd e'' :)
    · obtain ⟨p, hp, hpw⟩ := hh.exists_inCollar (x := w.1) (w.2.2.trans_le hsδ)
      refine ⟨(⟨f w.1, w.2⟩, p.2), Subtype.ext ?_⟩
      show W.inCollar (Manifold.halfLineMk (f w.1), p.2) = w.1
      rw [← hp]
      exact (congrArg (fun t => W.inCollar (t, p.2)) (Manifold.halfLineMk_coord p.1)).trans hpw
  have : ContractibleSpace ↥(Ioo b s) := (convex_Ioo b s).contractibleSpace (nonempty_Ioo.2 hbs)
  obtain ⟨e₁⟩ := ContractibleSpace.hequiv_unit ↥(Ioo b s)
  exact ⟨((((hjc.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hlow.symm)).symm.trans
    hγ'.homeomorph.symm).toHomotopyEquiv.trans
      (e₁.prodCongr (ContinuousMap.HomotopyEquiv.refl _))).trans
        (Homeomorph.punitProd _).toHomotopyEquiv⟩

/-- The band has the cohomology of the bordism. -/
theorem nonempty_singularCohomologyB_equiv_band [T2Space X] (hB : IsBandCopy W f b j g O)
    (hh : IsCollaredHeight W f δ) (hf : Continuous f) (hb : 0 < b) (hbδ : b < δ) (R : Type)
    [CommRing R] (k : ℕ) :
    Nonempty (singularCohomologyB R W.carrier R k ≃ₗ[R] singularCohomologyB R ↥O R k) := by
  let r : C(↥{w | f w ∈ Ioo b (1 - b)}, W.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let e := ((hB.continuous.isClosedEmbedding hB.injective).isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr hB.eq_image.symm)
  exact ⟨(LinearEquiv.ofBijective _ (hh.bijective_map_band hf hb hbδ R k r fun _ => rfl)).trans
    (singularCohomologyB.equivOfHomotopyEquiv R R k e.symm.toHomotopyEquiv)⟩

end FurtherProofs.InvolutiveCobordism

end
