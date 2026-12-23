/-
The completed cobordism of a foam in the coordinates of space-time.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SharpAtlas
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamStrata
import Canon.Lemmas.FurtherProofs.FoamMaps.Stacked

/-!
# The singular set of a foam in space-time

The line times the 3-sphere is space-time with a line at infinity, on which the completed cobordism
of a foam has no singular points.  In the coordinates of space-time the singular set is closed; near
a point of the foam it is the foam, and the Hopf links are surfaces.

## Main definitions

* `FoamBifolds.toCylinder`, `FoamBifolds.fromLinks`: coordinates of the line times the 3-sphere.

## Main results

* `FoamBifolds.isClosed_foamSharpSet`, `FoamBifolds.isCompact_preimage_foamSharpSet`
* `FoamBifolds.eventually_toCylinder_mem_iff`: the singular set near a point of the foam.
* `FoamBifolds.isSurfaceAt_of_notMem_foamSlice`: the Hopf links.
-/

open scoped ContDiff Topology Manifold
open Set Filter Metric InstantonWeb InstantonWeb.SphereModel GaugeAnalysis.WebAtlas
open FurtherProofs.FoamMaps

noncomputable section

namespace FoamBifolds

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {r₀ r₁ : ℝ} {ρ : ℝ → ℝ}

/-- Space-time is the line times the 3-sphere without the line at infinity. -/
def toCylinder (q : SpaceTime) : CylinderSpace := (q.1, toSphere q.2)

/-- Coordinates near the line at infinity, in which all Hopf links have the size one. -/
def fromLinks (ρ : ℝ → ℝ) (q : SpaceTime) : CylinderSpace := (q.1, fromInfinity (ρ q.1 • q.2))

theorem injective_toSphere : Function.Injective toSphere :=
  signedPoint_true ▸ signedPoint_injective _

theorem injective_fromInfinity : Function.Injective fromInfinity :=
  signedPoint_false ▸ signedPoint_injective _

theorem injective_toCylinder : Function.Injective toCylinder := fun _ _ h =>
  Prod.ext (Prod.ext_iff.1 h).1 (injective_toSphere (Prod.ext_iff.1 h).2)

private theorem isLocalDiffeomorph_prodMap (b : Bool) : IsLocalDiffeomorph 𝓘(ℝ, SpaceTime)
    (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Prod.map id (coordMap b) : SpaceTime → CylinderSpace) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap
    (isLocalDiffeomorphAt_coordMap b)

theorem isLocalDiffeomorph_toCylinder :
    IsLocalDiffeomorph 𝓘(ℝ, SpaceTime) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ toCylinder := by
  have h1 := isLocalDiffeomorph_prodMap true
  rwa [coordMap, signedPoint_true] at h1

/-- Coordinates of the links are coordinates of the cylinder. -/
theorem isLocalDiffeomorph_fromLinks (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ t, 0 < ρ t) :
    IsLocalDiffeomorph 𝓘(ℝ, SpaceTime) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fromLinks ρ) := fun q => by
  let D : SpaceTime ≃ₘ^∞⟮𝓘(ℝ, SpaceTime), 𝓘(ℝ, SpaceTime)⟯ SpaceTime :=
  { toFun := fun q => (q.1, ρ q.1 • q.2)
    invFun := fun q => (q.1, (ρ q.1)⁻¹ • q.2)
    left_inv := fun q => Prod.ext rfl (inv_smul_smul₀ (h0 _).ne' _)
    right_inv := fun q => Prod.ext rfl (smul_inv_smul₀ (h0 _).ne' _)
    contMDiff_toFun := (contDiff_fst.prodMk ((hρ.comp contDiff_fst).smul contDiff_snd)).contMDiff
    contMDiff_invFun := (contDiff_fst.prodMk (((hρ.comp contDiff_fst).inv fun _ =>
      (h0 _).ne').smul contDiff_snd)).contMDiff }
  have h1 := isLocalDiffeomorph_prodMap false
  rw [coordMap, signedPoint_false] at h1
  exact (D.isLocalDiffeomorph q).comp _ _ (h1 (D q))

theorem injective_fromLinks (h0 : ∀ t, 0 < ρ t) : Function.Injective (fromLinks ρ) := by
  intro q q' h
  have h1 : q.1 = q'.1 := (Prod.ext_iff.1 h).1
  refine Prod.ext h1 (smul_right_injective _ (h0 q.1).ne' ?_)
  have h2 := injective_fromInfinity (Prod.ext_iff.1 h).2
  rwa [← h1] at h2

private theorem smul_mem_hopfLink_iff {r : ℝ} (hr : 0 < r) {y : Space} :
    r • y ∈ hopfLink r ↔ y ∈ hopfLink 1 := by
  have e (a b : ℝ) : (r * a) ^ 2 + (r * b) ^ 2 = (r / 4) ^ 2 ↔ a ^ 2 + b ^ 2 = (1 / 4) ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, div_eq_mul_one_div, mul_pow, mul_right_inj' (by positivity)]
  have e1 : r * y 0 + r / 8 = r * (y 0 + 1 / 8) := by ring
  have e2 : r * y 0 - r / 8 = r * (y 0 - 1 / 8) := by ring
  simp [hopfLink, hr.ne', e1, e2, e]

/-- The foam in the cylinder. -/
private def foamPart (F : Foam K₀ K₁) : Set CylinderSpace := {p | p.2 ∈ toSphere '' foamSlice F p.1}

/-- The Hopf links in the cylinder. -/
private def linkPart (ρ : ℝ → ℝ) : Set CylinderSpace :=
  {p | p.2 ∈ fromInfinity '' hopfLink (ρ p.1)}

private theorem fromLinks_mem_iff (h0 : ∀ t, 0 < ρ t) (q : SpaceTime) :
    fromLinks ρ q ∈ linkPart ρ ↔ q.2 ∈ hopfLink 1 :=
  injective_fromInfinity.mem_set_image.trans (smul_mem_hopfLink_iff (h0 q.1))

private theorem isClosed_foamPart (F : Foam K₀ K₁) : IsClosed (foamPart F) := by
  have h1 : foamPart F = toCylinder '' F.carrier ∪ Iic 0 ×ˢ (toSphere '' K₀.carrier) ∪
      Ici 1 ×ˢ (toSphere '' K₁.carrier) := by
    obtain ⟨ε, hε, h₀, h₁⟩ := exists_foamSlice_eq F
    refine Subset.antisymm ?_ (union_subset (union_subset ?_ ?_) ?_)
    · rintro ⟨t, -⟩ ⟨x, hx | hx | hx, rfl⟩
      exacts [.inl (.inl ⟨(t, x), hx, rfl⟩), .inl (.inr ⟨hx.1.le, x, hx.2, rfl⟩),
        .inr ⟨hx.1.le, x, hx.2, rfl⟩]
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q.2, .inl hq, rfl⟩
    · rintro ⟨t, -⟩ ⟨ht, x, hx, rfl⟩
      exact ⟨x, h₀ t (hε.trans_le' ht) ▸ hx, rfl⟩
    · rintro ⟨t, -⟩ ⟨ht, x, hx, rfl⟩
      exact ⟨x, h₁ t (by linarith [mem_Ici.1 ht]) ▸ hx, rfl⟩
  have hc : Continuous toSphere := signedPoint_true ▸ continuous_signedPoint _
  rw [h1]
  refine ((F.isCompact_carrier.image ?_).isClosed.union ?_).union ?_
  · exact isLocalDiffeomorph_toCylinder.contMDiff.continuous
  · exact isClosed_Iic.prod (K₀.isCompact_carrier.image hc).isClosed
  · exact isClosed_Ici.prod (K₁.isCompact_carrier.image hc).isClosed

private theorem isClosed_linkPart (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ t, 0 < ρ t) :
    IsClosed (linkPart ρ) := by
  have : CompactSpace (hopfLink 1) := isCompact_iff_compactSpace.1
    (hopfWeb one_pos).isCompact_carrier
  have hc : Continuous fromInfinity := signedPoint_false ▸ continuous_signedPoint _
  have h1 : IsClosed {p : CylinderSpace × hopfLink 1 | fromInfinity (ρ p.1.1 • p.2) = p.1.2} :=
    isClosed_eq (hc.comp (((hρ.continuous.comp (continuous_fst.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)))) (continuous_snd.comp continuous_fst)
  convert isClosedMap_fst_of_compactSpace _ h1 using 1
  ext p
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨(p, ⟨(ρ p.1)⁻¹ • y, ?_⟩), ?_, rfl⟩
    · rwa [← smul_mem_hopfLink_iff (h0 p.1), smul_inv_smul₀ (h0 _).ne']
    · simpa [smul_inv_smul₀ (h0 _).ne'] using e
  · rintro ⟨⟨p, y⟩, e, rfl⟩
    exact ⟨_, (smul_mem_hopfLink_iff (h0 p.1)).2 y.2, e⟩

/-- The singular set of the completed cobordism is closed. -/
theorem isClosed_foamSharpSet (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ t, 0 < ρ t) :
    IsClosed (foamSharpSet F ρ) :=
  (isClosed_foamPart F).union (isClosed_linkPart hρ h0)

private theorem disjoint_parts (hρ : IsBallPath F r₀ r₁ ρ) :
    Disjoint (foamPart F) (linkPart ρ) := by
  refine Set.disjoint_left.2 ?_
  rintro ⟨t, -⟩ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  refine toSphere_notMem hρ hx ⟨y, mem_closedBall_zero_iff.2 ?_, e⟩
  linarith [norm_le_of_mem_hopfWeb (hρ.2.1 t) hy, hρ.2.1 t]

/-- Near a point of a foam the singular set is the foam. -/
theorem eventually_toCylinder_mem_iff (hρ : IsBallPath F r₀ r₁ ρ) {q : SpaceTime}
    (hq : q.2 ∈ foamSlice F q.1) :
    ∀ᶠ r in 𝓝 q, toCylinder r ∈ foamSharpSet F ρ ↔ r.2 ∈ foamSlice F r.1 := by
  have h1 : toCylinder q ∉ linkPart ρ :=
    Set.disjoint_left.1 (disjoint_parts hρ) ⟨q.2, hq, rfl⟩
  filter_upwards [isLocalDiffeomorph_toCylinder.contMDiff.continuous.continuousAt.eventually
    ((isClosed_linkPart hρ.1 hρ.2.1).isOpen_compl.mem_nhds h1)] with r hr
  exact (or_iff_left hr).trans injective_toSphere.mem_set_image

/-- The Hopf links are surfaces. -/
theorem isSurfaceAt_of_notMem_foamSlice (hρ : IsBallPath F r₀ r₁ ρ) {q : SpaceTime}
    (hq : toCylinder q ∈ foamSharpSet F ρ) (hq' : q.2 ∉ foamSlice F q.1) :
    IsSurfaceAt (toCylinder ⁻¹' foamSharpSet F ρ) q := by
  obtain ⟨y, hy, e⟩ : toCylinder q ∈ linkPart ρ := hq.resolve_left fun ⟨x, hx, e⟩ =>
    hq' (injective_toSphere e ▸ hx)
  have hr := hρ.2.1 q.1
  let q' : SpaceTime := (q.1, (ρ q.1)⁻¹ • y)
  have h1 : fromLinks ρ q' = toCylinder q :=
    Prod.ext rfl ((congrArg fromInfinity (smul_inv_smul₀ hr.ne' y)).trans e)
  have h2 : q'.2 ∈ hopfLink 1 := by rwa [← smul_mem_hopfLink_iff hr, smul_inv_smul₀ hr.ne']
  have h3 := isLocalDiffeomorph_fromLinks hρ.1 hρ.2.1 q'
  have h4 := h3.localInverse_isLocalDiffeomorphAt
  have h5 := h3.localInverse_eventuallyEq_right
  have h6 : h3.localInverse (toCylinder q) = q' := by
    rw [← h1]
    exact h3.localInverse_left_inv h3.localInverse_mem_target
  rw [h1] at h4 h5
  have h7 : IsSurfaceAt {r : SpaceTime | r.2 ∈ hopfLink 1} q' := isSurfaceAt_of_facetModel
    (((hopfWeb one_pos).smooth_edge q'.2 ⟨h2, notMem_empty _⟩).line_prod q'.1)
  have h8 : Tendsto toCylinder (𝓝 q) (𝓝 (toCylinder q)) :=
    isLocalDiffeomorph_toCylinder.contMDiff.continuous.continuousAt
  refine (isSurfaceAt_iff ((isLocalDiffeomorph_toCylinder q).comp (g := h3.localInverse) _ _ h4)
    (T := {r : SpaceTime | r.2 ∈ hopfLink 1}) ?_).2 (by rwa [Function.comp_apply, h6])
  have h9 : toCylinder q ∉ foamPart F :=
    Set.disjoint_right.1 (disjoint_parts hρ) ⟨y, hy, e⟩
  filter_upwards [h8.eventually h5, h8 ((isClosed_foamPart F).isOpen_compl.mem_nhds h9)]
    with r h10 h11
  have h12 : fromLinks ρ (h3.localInverse (toCylinder r)) = toCylinder r := h10
  have h13 := fromLinks_mem_iff hρ.2.1 (h3.localInverse (toCylinder r))
  rw [h12] at h13
  exact (or_iff_right h11).trans h13

/-- The rest of the cylinder is the line at infinity, and there are no singular points on it. -/
theorem mem_range_toCylinder_or (h0 : ∀ t, 0 < ρ t) (p : CylinderSpace) :
    p ∈ range toCylinder ∨ p ∈ range (fromLinks ρ) ∧ p ∉ foamSharpSet F ρ := by
  obtain ⟨t, z⟩ := p
  have h1 {x} (hx : toSphere x = z) : (t, z) ∈ range toCylinder := ⟨(t, x), Prod.ext rfl hx⟩
  obtain ⟨⟨x, hx⟩, -⟩ | ⟨x, -, hx⟩ | ⟨y, hy, rfl⟩ := exists_coordinates z
  · exact .inl (h1 hx)
  · exact .inl (h1 hx)
  · obtain rfl := norm_eq_zero.1 hy
    refine .inr ⟨⟨(t, 0), by simp [fromLinks]⟩, ?_⟩
    rintro (⟨x, -, e⟩ | ⟨y, hy, e⟩)
    · simpa using norm_mul_norm_eq_one e
    · obtain rfl := injective_fromInfinity e
      have h2 := h0 t
      obtain ⟨-, h⟩ | ⟨-, h⟩ := hy <;> simp at h <;> nlinarith

/-- The singular points at the times between the ends are a compact set. -/
theorem isCompact_preimage_foamSharpSet (hρ : IsBallPath F r₀ r₁ ρ) {a b : ℝ} :
    IsCompact (toCylinder ⁻¹' foamSharpSet F ρ ∩ {q | q.1 ∈ Icc a b}) := by
  have h1 : Topology.IsOpenEmbedding toCylinder := .of_continuous_injective_isOpenMap
    isLocalDiffeomorph_toCylinder.contMDiff.continuous injective_toCylinder
      isLocalDiffeomorph_toCylinder.isOpenMap
  have h2 : IsCompact (foamSharpSet F ρ ∩ Icc a b ×ˢ univ) :=
    (isCompact_Icc.prod isCompact_univ).inter_left (isClosed_foamSharpSet hρ.1 hρ.2.1)
  convert (h1.isInducing.isCompact_preimage_iff ?_).2 h2 using 1
  · ext q
    simp [toCylinder]
  · exact fun p hp => (mem_range_toCylinder_or hρ.2.1 p).resolve_right fun h => h.2 hp.1

end FoamBifolds
