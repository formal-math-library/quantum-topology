/-
The composite law for the maps of foams.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.ChainLaw
import Canon.Lemmas.FurtherProofs.FoamMaps.ConicalComposite
import Canon.Lemmas.FurtherProofs.FoamMaps.IsometricParts
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedPoints
import Canon.Lemmas.FurtherProofs.FoamMaps.Stacked
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.TorusSet

/-!
# The composite law for the maps of foams

Good data on a composite of two foams may have the metrics of the foams, and no perturbations near
the neck.  Then the map of the composite is homotopic to the composite of the maps.

## Main results

* `FurtherProofs.FoamMaps.Composite.middle_mem_iff`,
  `FurtherProofs.FoamMaps.Composite.middle_mem_closure_iff`: sets which are products on the neck.
* `FurtherProofs.FoamMaps.FoamCobordism.IsGood.exists_homotopy_comp`: **the composite law**.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb FoamBifolds
open FurtherProofs.InstantonKnot (AllAvoid exists_isClosed_allAvoid)

noncomputable section

namespace FurtherProofs.FoamMaps

section Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism g π g' π' S₁ U₁ w₁} {Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂}
  {Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃} (h : Composite X Y Z) {R : Set (ℝ × M)} {R' : Set M}
  {s : ℝ} (hs : s ∈ Ioo (-1) 1) (y : M)
include hs

/-- Sets which are products on the ends of the parts are products on the neck. -/
theorem Composite.middle_mem_iff {R₁ R₂ : Set (ℝ × M)}
    (hR : IsStacked h.early h.late (h.middle 0) R₁ R' R₂ R)
    (h₁ : ∀ t y, 2 < t → ((t, y) ∈ R₁ ↔ y ∈ R')) (h₂ : ∀ t y, t < -1 → ((t, y) ∈ R₂ ↔ y ∈ R')) :
    (h.middle s, y) ∈ R ↔ y ∈ R' := by
  rcases lt_trichotomy s 0 with h0 | rfl | h0
  · have h1 : 2 < 1 - s⁻¹ := by
      have := (inv_lt_inv_of_neg h0 (by norm_num)).2 hs.1
      norm_num at this
      linarith
    have h2 := h.early_eq h1
    rw [sub_sub_cancel_left, inv_neg, neg_neg, inv_inv] at h2
    rw [← h₁ _ y h1, ← hR.1, ← h2]
    rfl
  · exact Set.ext_iff.1 hR.2.2 y
  · have h1 : -s⁻¹ < -1 := neg_lt_neg ((one_lt_inv₀ h0).2 hs.2)
    have h2 := h.late_eq h1
    rw [inv_neg, neg_neg, inv_inv] at h2
    rw [← h₂ _ y h1, ← hR.2.1, ← h2]
    rfl

/-- The closure of a set which is a product on the neck. -/
theorem Composite.middle_mem_closure_iff
    (hR : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ y, (h.middle s, y) ∈ R ↔ y ∈ R') :
    (h.middle s, y) ∈ closure R ↔ y ∈ closure R' := by
  have : Nonempty M := ⟨y⟩
  let e : OpenPartialHomeomorph (ℝ × M) (ℝ × M) := Orbifold.Official.IsPiece.map h.isPiece_middle
  have hs' : (s, y) ∈ e.source := ⟨hs, mem_univ y⟩
  have h1 : (h.middle s, y) ∈ closure R ↔ (s, y) ∈ closure (e ⁻¹' R) := by
    have := Set.ext_iff.1 (e.preimage_closure R) (s, y)
    rwa [mem_inter_iff, mem_inter_iff, and_iff_right hs', and_iff_right hs'] at this
  refine h1.trans ⟨fun h2 => ?_, fun h2 => ?_⟩
  · have h3 : e.source ∩ e ⁻¹' R ⊆ univ ×ˢ R' := fun p hp =>
      ⟨trivial, (hR p.1 hp.1.1 p.2).1 hp.2⟩
    exact (closure_prod_eq.subset (closure_mono h3 (e.open_source.inter_closure ⟨hs', h2⟩))).2
  · have h3 : ({s} : Set ℝ) ×ˢ R' ⊆ e ⁻¹' R := by
      rintro ⟨t, z⟩ ⟨rfl, hz⟩
      exact (hR t hs z).2 hz
    exact closure_mono h3 (closure_prod_eq.superset ⟨subset_closure rfl, h2⟩)

end Neck

variable {K₀ K₁ K₂ : Web} {F : Foam K₀ K₁} {G : Foam K₁ K₂} {a : SharpData K₀}
  {b : SharpData K₁} {c : SharpData K₂} {ρ₁ ρ₂ ρ : ℝ → ℝ} {X : FoamCobordism F a b ρ₁}
  {Y : FoamCobordism G b c ρ₂} {Z : FoamCobordism (Foam.stack G F) a c ρ}

/-- The singular set of a foam after its end. -/
private theorem mem_foamSharpSet_iff_of_one_lt {r₀ r₁ : ℝ} (hρ : IsBallPath F r₀ r₁ ρ) {t : ℝ}
    (ht : 1 < t) {y : ThreeSphere} : (t, y) ∈ foamSharpSet F ρ ↔ y ∈ sharpSet K₁ r₁ := by
  change y ∈ toSphere '' foamSlice F t ∪ fromInfinity '' hopfLink (ρ t) ↔ _
  rw [foamSlice_of_one_lt ht, hρ.2.2.2.1 t ht.le]
  rfl

/-- The singular set of a foam before its beginning. -/
private theorem mem_foamSharpSet_iff_of_neg {r₀ r₁ : ℝ} (hρ : IsBallPath F r₀ r₁ ρ) {t : ℝ}
    (ht : t < 0) {y : ThreeSphere} : (t, y) ∈ foamSharpSet F ρ ↔ y ∈ sharpSet K₀ r₀ := by
  change y ∈ toSphere '' foamSlice F t ∪ fromInfinity '' hopfLink (ρ t) ↔ _
  rw [foamSlice_of_neg ht, hρ.2.2.1 t ht.le]
  rfl

/-- **The composite law** for the maps of foams: good data on a composite of two foams, which have
the same metrics and are not perturbed near the neck. -/
theorem FoamCobordism.IsGood.exists_homotopy_comp (hX : X.IsGood) (hY : Y.IsGood) (hZ : Z.IsGood)
    (h₁ : IsBallPath F a.radius b.radius ρ₁) (h₂ : IsBallPath G b.radius c.radius ρ₂)
    (h₃ : IsBallPath (Foam.stack G F) a.radius c.radius ρ) {h : Composite X Y Z} {ε : ℝ}
    (hε : 0 < ε) (hl : IsEarlyTime ε h.early) (hr : IsEarlyTime ε fun t => 1 - h.late (1 - t))
    (hS : IsStacked h.early h.late (1 / 2) (foamSharpSet F ρ₁) (sharpSet K₁ b.radius)
      (foamSharpSet G ρ₂) (foamSharpSet (Foam.stack G F) ρ))
    (hm : ∀ p : CylinderSpace, p.1 ∈ Ioo 0 1 →
      X.metric.IsIsometryAt Z.metric (Prod.map h.early id) p ∧
        Y.metric.IsIsometryAt Z.metric (Prod.map h.late id) p)
    (hX0 : ∀ s ≤ 2, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
      X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
    (hY0 : ∀ s ≤ 2, Y.leftEnd.cutoff s = 0 ∧ Y.leftEnd.bump s = 0 ∧
      Y.rightEnd.cutoff s = 0 ∧ Y.rightEnd.bump s = 0)
    (hZ0 : ∀ s ≤ 2, Z.leftEnd.cutoff s = 0 ∧ Z.leftEnd.bump s = 0 ∧
      Z.rightEnd.cutoff s = 0 ∧ Z.rightEnd.bump s = 0) :
    ∃ H, Z.chainMap + Y.chainMap ∘ₗ X.chainMap =
      H ∘ₗ a.data.differential + c.data.differential ∘ₗ H := by
  have : ConnectedSpace ThreeSphere := Manifold.connectedSpace_sphere 3
  have := WebHomology.finite_criticalClass a
  have := WebHomology.finite_criticalClass b
  have := WebHomology.finite_criticalClass c
  have := (StandardPosition.finite_tetrahedralPoints F).fintype
  have := (StandardPosition.finite_tetrahedralPoints G).fintype
  have h0 : h.middle 0 = 1 / 2 := Iio_injective (h.range_early.symm.trans (hl.range_eq hε))
  have hle := strictMono_of_deriv_pos hl.deriv_pos
  have hlr := strictMono_of_deriv_pos hr.deriv_late_pos
  have hl2 (t) : h.early t < 1 / 2 := (hl.range_eq hε).subset (mem_range_self t)
  have hr2 (t) : 1 / 2 < h.late t := (hr.range_late hε).subset (mem_range_self t)
  -- the solid tori of the perturbations over the neck
  have hA {K K' : Set ThreeSphere} {π : InstantonWeb.Perturbation b.data.atlas
      (markedBall b.radius) (hopfArc b.radius)} (h : AllAvoid π Kᶜ) (hK : K ⊆ K') :
      AllAvoid π K'ᶜ :=
    h.imp fun _ h k s y hy hx => h k s y hy fun hx' => hx (hK hx')
  obtain ⟨K, hK, hKS, hbK, hXK, hYK⟩ : ∃ K : Set ThreeSphere, IsClosed K ∧
      Disjoint K (sharpSet K₁ b.radius) ∧ AllAvoid b.data.perturbation Kᶜ ∧
        AllAvoid X.rightEnd.auxiliary Kᶜ ∧ AllAvoid Y.leftEnd.auxiliary Kᶜ := by
    obtain ⟨B₁, h1, h2, h3⟩ := exists_isClosed_allAvoid b.data.perturbation
    obtain ⟨B₂, h4, h5, h6⟩ := exists_isClosed_allAvoid X.rightEnd.auxiliary
    obtain ⟨B₃, h7, h8, h9⟩ := exists_isClosed_allAvoid Y.leftEnd.auxiliary
    exact ⟨B₁ ∪ B₂ ∪ B₃, (h1.union h4).union h7, (h2.union_left h5).union_left h8,
      hA h3 fun _ h => .inl (.inl h), hA h6 fun _ h => .inl (.inr h), hA h9 subset_union_right⟩
  have hB : IsClosed (Icc (h.early 2) (h.late (-1)) ×ˢ K) := isClosed_Icc.prod hK
  have hBS : Disjoint (Icc (h.early 2) (h.late (-1)) ×ˢ K) (foamSharpSet (Foam.stack G F) ρ) :=
    disjoint_left.2 fun ⟨t, y⟩ ⟨ht, hy⟩ hyS => disjoint_left.1 hKS hy (by
      rcases lt_trichotomy t (1 / 2) with h1 | rfl | h1
      · obtain ⟨u, rfl⟩ := (hl.range_eq hε).superset h1
        exact (mem_foamSharpSet_iff_of_one_lt h₁ (one_lt_two.trans_le (hle.le_iff_le.1 ht.1))).1
          (hS.1.subset hyS)
      · exact hS.2.2.subset hyS
      · obtain ⟨u, rfl⟩ := (hr.range_late hε).superset h1
        exact (mem_foamSharpSet_iff_of_neg h₂ ((hlr.le_iff_le.1 ht.2).trans_lt (by norm_num))).1
          (hS.2.1.subset hyS))
  -- the tetrahedral points
  obtain ⟨e₁, r₁, O₁, hcX⟩ := X.exists_isConical h₁ hX.convex hX.isFoamMetric isClosed_empty
    (empty_disjoint _)
  obtain ⟨e₂, r₂, O₂, hcY⟩ := Y.exists_isConical h₂ hY.convex hY.isFoamMetric isClosed_empty
    (empty_disjoint _)
  obtain ⟨e₃, r₃, O, hcZ⟩ := Z.exists_isConical h₃ hZ.convex hZ.isFoamMetric hB hBS
  obtain ⟨e, r, hcZ⟩ := h.exists_isConical hcX hcY hcZ
  obtain ⟨V, hV, hqV, hVX, hVY⟩ := h.exists_isIsometry_ofSet (hX := hX.convex) (hY := hY.convex)
    (hZ := hZ.convex) (q₁ := fun z : F.tetrahedralPoints => toCylinder z.1)
    (q₂ := fun z : G.tetrahedralPoints => toCylinder z.1) (fun z => (hm _ z.2.2.1).1)
    fun z => (hm _ z.2.2.1).2
  have hg {K K' : Web} {F : Foam K K'} {a : SharpData K} {b : SharpData K'} {ρ : ℝ → ℝ}
      {X : FoamCobordism F a b ρ} (hX : X.IsGood) : X.IsGoodUpTo 0 :=
    fun I hI k hk => hX.isGoodUpTo I hI k (hk.trans zero_le_one)
  have h2 : (1 : ℝ) + 1 = 2 := one_add_one_eq_two
  refine Composite.exists_homotopy_chainMap a.data.convex_domain b.data.convex_domain
    c.data.convex_domain (WebHomology.isFree_data a) (WebHomology.isFree_data b)
    (WebHomology.isFree_data c) hcX hcY hcZ hV hqV hVX hVY isSlight_tetrahedralLink (hg hX) (hg hY)
    (hg hZ) one_pos (h2.symm ▸ hX0) (h2.symm ▸ hY0) (h2.symm ▸ hZ0)
    (B := closure (markedBall b.radius) ∪ K) (isClosed_closure.union hK)
    (hA hbK subset_union_right) (hA hXK subset_union_right) (hA hYK subset_union_right)
    (fun s hs y => ?_) (fun _ => WebHomology.isCodimTwoAt_hopfArc b.ball.2)
    (hX.chainMap_comp_differential h₁).1 (hY.chainMap_comp_differential h₂).1
  -- the marked region on the neck
  have h3 : h.middle s ∈ Icc (h.early 2) (h.late (-1)) :=
    (h.middle_mem_iff hs y (R' := univ) (R := {p | p.1 ∈ Icc (h.early 2) (h.late (-1))})
      ⟨rfl, rfl, eq_univ_of_forall fun _ => h0 ▸ ⟨(hl2 2).le, (hr2 (-1)).le⟩⟩
        (fun t _ ht => iff_of_true ⟨hle.monotone ht.le, ((hl2 t).trans (hr2 _)).le⟩ trivial)
          fun t _ ht => iff_of_true ⟨((hl2 _).trans (hr2 t)).le, hlr.monotone ht.le⟩ trivial).2
            trivial
  have h4 : ¬(h.middle s ≤ 0 ∨ 1 ≤ h.middle s) := by
    have h4 := hle zero_lt_two
    have h5 := hlr (show (-1 : ℝ) < 1 by norm_num)
    rw [hl.eq_self le_rfl] at h4
    rw [hr.late_eq_self le_rfl] at h5
    exact not_or.2 ⟨(h4.trans_le h3.1).not_ge, (h3.2.trans_lt h5).not_ge⟩
  exact or_congr ((or_iff_right h4).trans (h.middle_mem_closure_iff hs y fun s hs y =>
    h.middle_mem_iff hs y h.isStacked_marking (fun t y ht => by
      change y ∈ markedBall (ρ₁ t) ↔ _
      rw [h₁.2.2.2.1 t (one_lt_two.trans ht).le]) fun t y ht => by
        change y ∈ markedBall (ρ₂ t) ↔ _
        rw [h₂.2.2.1 t (ht.trans (by norm_num)).le]))
          ⟨fun h => h.2, fun h => ⟨h3, h⟩⟩

end FurtherProofs.FoamMaps
