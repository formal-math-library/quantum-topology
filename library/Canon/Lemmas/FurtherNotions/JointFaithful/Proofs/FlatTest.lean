/-
A skein whose pairings with all 3-manifolds with coloured tangles vanish lies in the radical.
-/
import Canon.Lemmas.FusionFieldTheory.Closed.SeamOrientation
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.ColourSpan
import Canon.Lemmas.FurtherNotions.FlatCrossing.FlatImage
import Canon.Lemmas.FurtherNotions.JointFaithful.Proofs.FlatValue
import Canon.Lemmas.FurtherNotions.PointAction.FlatSeam
import Canon.Lemmas.FurtherNotions.PointAction.ThinCharts
import Canon.Lemmas.Skein.SolidTorusCopies

/-!
# Skeins whose pairings vanish lie in the radical

Let `P` be banded points of a connected surface.  A skein of the thickened surface without the
intervals of `P` lies in the radical if its pairings with all 3-manifolds with tangles vanish, for
all colourings of `P` with colours of the theory.

Otherwise this skein, with flat framed links beside it, spans modulo the radical all the skeins of
the thickened surface without the marked points.  In the 3-sphere, which contains the surface, a
flat framed link is cut into two tangles, so its value together with the skein is a pairing and
vanishes.  But the value of the 3-sphere is not zero.

## Main results

* `FurtherNotions.JointFaithful.exists_value_eq_pairing`: the values of a flat framed link together with
  framed links near the surface are pairings.
* `FurtherNotions.JointFaithful.mem_radical_of_pairing_eq_zero`
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Metric Set Skein WRT FurtherNotions.FlatCrossing FurtherNotions.PointAction

noncomputable section

namespace FurtherNotions.JointFaithful

open PointFilling (Test)
open QuantumAction (collarHeight)
open MarkedPoints (theoryColours)

/-- The thickened seam is embedded in the gluing. -/
theorem embedding_seam {M N R : ClosedOrientedManifold 2} {W₁ : BordismB M N} {W₂ : BordismB N R}
    {X : BordismB M R} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ (bicollar W₁ W₂ j₁ j₂ ∘ Prod.swap) ∧
      Injective (bicollar W₁ W₂ j₁ j₂ ∘ Prod.swap) ∧
      (thickenedOrientation N.orientation).Preserves X.orientation
        (bicollar W₁ W₂ j₁ j₂ ∘ Prod.swap) := by
  have hs : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (Prod.swap : N.carrier × ℝ → ℝ × N.carrier) := contMDiff_snd.prodMk contMDiff_fst
  exact ⟨h.contMDiff_bicollar.comp hs, h.injective_bicollar.comp Prod.swap_injective, fun q =>
    Manifold.Orientation.PreservesAt.comp (f := Prod.swap)
      (FusionFieldTheory.preserves_bicollar h _)
      (N.orientation.preserves_prod_swap_of_even lineOrientation (by simp) q)
      (h.contMDiff_bicollar.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) q)⟩

/-- The heights of a skein put into a collar. -/
theorem abs_collarHeight_le {ε : ℝ} (hε : 0 < ε) {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (t : ℝ) :
    |collarHeight ε β t| ≤ ε :=
  (abs_of_nonneg (QuantumAction.collarHeight_nonneg hε hβ t)).trans_le
    (QuantumAction.collarHeight_lt hε t).le

variable {S : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
  (hA : orderOf A = 2 * p)

section Value

variable {E₀ E₁ : ExtendedSurface} [IsEmpty E₀.surface.carrier] [IsEmpty E₁.surface.carrier]
  {W₁ : ExtendedBordismB E₀ S} {W₂ : ExtendedBordismB S E₁} {Z : ExtendedBordismB E₀ E₁}
  {j₁ : W₁.toBordismB.carrier → Z.toBordismB.carrier}
  {j₂ : W₂.toBordismB.carrier → Z.toBordismB.carrier} (h : W₁.IsGluing W₂ Z j₁ j₂)
  {Φ : SkeinModule Z.toBordismB.orientation ℂ A →ₗ[ℂ] ℂ}
  (hΦ : ∀ K, IsExtendedValue p A Z K (Φ (SkeinModule.mk Z.toBordismB.orientation ℂ A K)))
  {E : Fin P.count → ℂ → S.surface.carrier}
  (hEl : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
  (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j))) {r : ℝ} (hr : 0 < r)
  (hr1 : r < 1) (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i (0 + r * t : ℝ) = P.interval i t)
include h hΦ hEl hEi hEd hr hr1 hE

/-- **The values of a flat framed link.**  A closed 3-manifold is cut along a surface, and a framed
link `J` crosses the surface in flat strips close to the intervals of banded points.  The values of
`J` together with framed links near the surface are pairings with two tangles, whose colours are the
numbers of the strips. -/
theorem exists_value_eq_pairing {N : Fin P.count → ℕ} {a m r' : ℝ} (ha : 0 < a) (hr' : 0 < r')
    (hm : 0 < m - r') (hm1 : m + r' < 1) {β : ℝ → ℝ} (hβ : IsCylinderReparam β)
    {J : FramedLink (𝓡∂ (2 + 1)) Z.toBordismB.carrier}
    (hJ : IsFlat (ball 0 1)
      (fun i q => bicollar W₁.toBordismB W₂.toBordismB j₁ j₂ (q.2, E i q.1)) a m r' N J)
    (hJE : ∀ z, |z| ≤ a → ∀ y, bicollar W₁.toBordismB W₂.toBordismB j₁ j₂ (z, y) ∈ J →
      ∃ i, ∃ v ∈ ball 0 1, E i v = y) :
    ∃ (t : Test { P with colour := N }) (F : PointFilling { P with colour := N }),
      ∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ))
        (L' K : FramedLink (𝓡∂ (2 + 1)) Z.toBordismB.carrier),
        (∀ q ∈ L, ∀ i, (q.1 : S.surface.carrier) ∉ range (E i)) →
        (L' : Set Z.toBordismB.carrier) = (fun q : QuantumRep.punctured (intervalSet P) × ℝ =>
          bicollar W₁.toBordismB W₂.toBordismB j₁ j₂ (collarHeight a β q.2, q.1)) '' L →
        (K : Set Z.toBordismB.carrier) = (L' : Set _) ∪ J →
        Φ (SkeinModule.mk Z.toBordismB.orientation ℂ A K) =
          pairing hp hA t F (SkeinModule.mk (offOrientation P) ℂ A L) := by
  set B : ℝ × S.surface.carrier → Z.toBordismB.carrier :=
    bicollar W₁.toBordismB W₂.toBordismB j₁ j₂
  have heT : IsTubes (𝓡∂ (2 + 1)) (ball 0 1 ×ˢ Ioo (-(a + 1)) (a + 1))
      (fun i q => B (q.2, E i q.1)) := by
    refine ⟨fun i q _ => ?_, fun i j q _ q' _ he => ?_⟩
    · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
          (Prod.map (E i) (id : ℝ → ℝ)) q := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact (hEl i).prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q
      exact (h1.comp _ _ ((Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) S.surface.carrier ℝ
        ∞).isLocalDiffeomorph _)).comp _ _ (h.1.isLocalDiffeomorph_bicollar _)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (h.1.injective_bicollar he)
      obtain rfl : i = j := by_contra fun hij =>
        disjoint_left.1 (hEd hij) (mem_range_self q.1) ⟨q'.1, h2.symm⟩
      exact ⟨rfl, Prod.ext (hEi i h2) h1⟩
  -- the strips are moved to the cables of the banded points
  obtain ⟨ρ, hρm, hρr, hρ1⟩ : ∃ ρ, m + r' ≤ ρ ∧ r ≤ ρ ∧ ρ < 1 :=
    ⟨max (m + r') r, le_max_left _ _, le_max_right _ _, max_lt hm1 hr1⟩
  have hball : ∀ u ∈ Icc (-ρ) ρ, (u : ℂ) ∈ ball (0 : ℂ) 1 := fun u hu => by
    rw [mem_ball_zero_iff, Complex.norm_real]
    exact (abs_le.2 hu).trans_lt hρ1
  obtain ⟨C, J', -, hCO, hmove, hJ'⟩ := (isFlat_iff.1 hJ).exists_isFlat (m := 0) (r := r)
    isOpen_ball (lt_add_one a) heT hball (fun i k => by
      have : (0 : ℝ) < N i := by exact_mod_cast k.pos
      positivity) (fun i k l hkl => cablePlace_add_lt hr' hkl) (fun i k => by
      obtain ⟨h1, h2⟩ := cablePlace_mem (m := m) hr' k
      constructor <;> linarith) hr (by linarith) (by linarith)
  have hJ'E : ∀ z, |z| ≤ a → ∀ y, B (z, y) ∈ J' → ∃ i, ∃ v ∈ ball 0 1, E i v = y := by
    intro z hz y hy
    rcases hmove.1 hy with h1 | h1
    · exact hJE z hz y h1
    · obtain ⟨i, q, hq, hqy⟩ := mem_iUnion.1 h1
      exact ⟨i, q.1, (hCO hq).1, congrArg Prod.snd (h.1.injective_bicollar hqy)⟩
  have hD : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 + r * t : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := fun t ht =>
    hball _ (abs_le.1 (by
      rw [zero_add, abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (abs_le.2 ht)).trans hρr))
  have hrun := runsThrough_of_isFlat (P := { P with colour := N }) (B := B) ha
    (fun _ _ _ _ _ => rfl) hD hE hJ' hJ'E h.1.injective_bicollar
  have hcab : ∀ z, |z| ≤ a → ∀ y, B (z, y) ∈ J' ↔
      y ∈ BandedPoints.cableSet { P with colour := N } := fun z hz =>
    mem_iff_of_isFlat (P := { P with colour := N }) (B := B) (fun _ _ _ _ _ => rfl) hD hE hJ' hJ'E
      hz
  refine ⟨⟨⟨E₁, ‹_›⟩, W₂, _, hrun.isTangle_right h.1⟩, ⟨⟨E₀, ‹_›⟩, W₁, _, hrun.isTangle_left h.1⟩,
    fun L L' K hL hL' hK => ?_⟩
  have hd : Disjoint (L' : Set _)
      ((J : Set _) ∪ ⋃ i, (fun q : ℂ × ℝ => B (q.2, E i q.1)) '' C) := by
    rw [hL', disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ (h1 | h1)
    · obtain ⟨i, v, -, hv⟩ := hJE _ (abs_collarHeight_le ha hβ q.2) _ h1
      exact hL q hq i ⟨v, hv⟩
    · obtain ⟨i, v, -, hv⟩ := mem_iUnion.1 h1
      exact hL q hq i ⟨v.1, congrArg Prod.snd (h.1.injective_bicollar hv)⟩
  obtain ⟨K', hK'⟩ := exists_union (hd.mono_right hmove.1)
  rw [SkeinModule.mk_eq_of_isotopic _ ℂ A (hmove.2 L' K K' hd hK hK')]
  refine value_eq_pairing hp hA ⟨⟨E₁, ‹_›⟩, W₂, _, hrun.isTangle_right h.1⟩
    ⟨⟨E₀, ‹_›⟩, W₁, _, hrun.isTangle_left h.1⟩ h (J := J') ?_ ha (fun q hq => ?_) hβ hΦ L ?_
  · change _ = j₁ '' (j₁ ⁻¹' J') ∪ j₂ '' (j₂ ⁻¹' J')
    rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left,
      h.1.range_union, inter_univ]
  · have h0 := halfLineCoord_nonneg q.1
    rw [← hcab _ ((abs_of_nonneg h0).trans_le hq.le)]
    exact iff_of_eq (congrArg (· ∈ J') (congrFun h.1.comp_inCollar_eq q))
  · rw [hK', hL']
    exact congrArg (· ∪ _) (image_congr fun q _ =>
      h.1.bicollar_of_nonneg (QuantumAction.collarHeight_nonneg ha hβ _) _)

end Value

include hp hA in
/-- Every connected surface cuts a closed 3-manifold with non-zero value. -/
theorem exists_gluing_value_ne_zero (S : ExtendedSurface) [ConnectedSpace S.surface.carrier] :
    ∃ (W₁ : ExtendedBordismB ExtendedSurface.empty S)
      (W₂ : ExtendedBordismB S ExtendedSurface.empty)
      (Z : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
      (j₁ : W₁.toBordismB.carrier → Z.toBordismB.carrier)
      (j₂ : W₂.toBordismB.carrier → Z.toBordismB.carrier)
      (Φ : SkeinModule Z.toBordismB.orientation ℂ A →ₗ[ℂ] ℂ), W₁.IsGluing W₂ Z j₁ j₂ ∧
      (∀ K, IsExtendedValue p A Z K (Φ (SkeinModule.mk Z.toBordismB.orientation ℂ A K))) ∧
      Φ (SkeinModule.mk Z.toBordismB.orientation ℂ A ∅) ≠ 0 := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  have : SimplyConnectedSpace (BordismB.sphere 2).carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨f, hf, hfi, hfo⟩ := ColouredCylinder.exists_thickened_embedding S.surface.orientation
  obtain ⟨hs, hsi, hso⟩ := ColouredCylinder.spaceSphere_comp hf hfi hfo
  obtain ⟨n, W₁, W₂, j₁, j₂, h, -⟩ := QuantumAction.exists_isGluing_of_embedding S hs hsi hso
  let Z : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty := ⟨BordismB.sphere 2, n⟩
  obtain ⟨Φ, hΦ⟩ := exists_skeinValue hp hA' Z
  have hη : eta p A ≠ 0 := eta_eq_so3Eta p A ▸ Canon.LinkDiagram.eta_ne_zero hA' hp
  have hκ : kappa p A ≠ 0 := kappa_eq_bhmvKappa p A ▸ Canon.LinkDiagram.bhmvKappa_ne_zero hA' hp
  refine ⟨W₁, W₂, Z, j₁, j₂, Φ, h, hΦ, ?_⟩
  rw [(existsUnique_isExtendedValue hp hA' Z ∅).unique (hΦ ∅)
    (FurtherTheory.TwistEigenvalue.isExtendedValue_sphere_empty p A n)]
  exact mul_ne_zero (zpow_ne_zero _ hκ) hη

/-- **Skeins whose pairings vanish lie in the radical.**  A skein of the thickened surface without
the intervals of banded points lies in the radical if its pairings with all 3-manifolds with tangles
vanish, for all colourings of the points with colours of the theory. -/
theorem mem_radical_of_pairing_eq_zero [ConnectedSpace S.surface.carrier]
    (hP : (markedPoints P).Nonempty) {x : SkeinModule (offOrientation P) ℂ A}
    (hx : ∀ n : Fin P.count → ℕ, (∀ i, n i ∈ theoryColours p) →
      ∀ (t : Test { P with colour := n }) (F : PointFilling { P with colour := n }),
        pairing hp hA t F x = 0) :
    offEquiv P A x ∈ QuantumRep.radical (markedOrientation P) A := by
  by_contra hrad
  obtain ⟨w, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (SkeinModule.span_range_mk (offOrientation P) ℂ A ▸ Submodule.mem_top :
      x ∈ Submodule.span ℂ (range (SkeinModule.mk (offOrientation P) ℂ A)))
  -- charts round the intervals which miss the skein
  let v : QuantumRep.punctured (intervalSet P) × ℝ → S.surface.carrier := fun q => q.1
  have hv : Continuous v := continuous_subtype_val.comp continuous_fst
  obtain ⟨E, hEl, hEi, hEd, hEw, hEt⟩ := exists_thinCharts P
    (K := ⋃ L ∈ w.support, v '' (L : Set (QuantumRep.punctured (intervalSet P) × ℝ)))
    (w.support.finite_toSet.isCompact_biUnion fun L _ => L.isCompact_coe.image hv).isClosed (by
      rw [disjoint_left]
      intro y hy
      obtain ⟨L, -, q, -, rfl⟩ := mem_iUnion₂.1 hy
      exact fun h => q.1.2 (subset_closure h)) 0 (one_half_pos (α := ℝ))
  have hE0 : ∀ i, E i 0 = P.interval i 0 := fun i => by
    simpa using hEt i 0 (by norm_num)
  have hwE : ∀ L ∈ w.support, ∀ q ∈ L, ∀ i, (q.1 : S.surface.carrier) ∉ range (E i) :=
    fun L hL q hq i => disjoint_left.1 (hEw i) (mem_biUnion hL (mem_image_of_mem v hq))
  -- the surface in a closed 3-manifold
  obtain ⟨W₁, W₂, Z, j₁, j₂, Φ, h, hΦ, hne⟩ := exists_gluing_value_ne_zero hp hA S
  obtain ⟨hB, hBi, hBo⟩ := embedding_seam h.1
  have hι : ContMDiff (𝓡 2) (𝓡 2) ∞
      (Subtype.val : QuantumRep.punctured (markedPoints P) → S.surface.carrier) :=
    contMDiff_subtype_val
  have hι' := contMDiff_prodMap_id hι
  let κ : QuantumRep.punctured (markedPoints P) × ℝ → Z.toBordismB.carrier :=
    (bicollar W₁.toBordismB W₂.toBordismB j₁ j₂ ∘ Prod.swap) ∘ Prod.map Subtype.val id
  have hκ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ κ := hB.comp hι'
  have hκi : Injective κ := hBi.comp (Subtype.val_injective.prodMap injective_id)
  have hκo : (markedOrientation P).Preserves Z.toBordismB.orientation κ := fun q => (hBo _).comp
    (preserves_prodMap_id_of_contMDiff hι (S.surface.orientation.restrictOpens_preserves _) q)
    (hB.mdifferentiable (by simp) _) (hι'.mdifferentiable (by simp) q)
  have hΨ : ∀ K, Φ (SkeinModule.unionRight (markedOrientation P) Z.toBordismB.orientation ℂ A κ ∅
      (SkeinModule.mk (markedOrientation P) ℂ A K)) =
        Φ (SkeinModule.mk Z.toBordismB.orientation ℂ A (K.map κ)) := fun K => by
    rw [SkeinModule.unionRight_mk hκ hκi hκo (by simp), FramedLink.union_empty]
  -- the skein near the surface
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨hi, hii, hio⟩ := offInclusion_embedding P
  choose L' hL' hiso using fun L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (QuantumRep.punctured (intervalSet P) × ℝ) =>
      (L.map (offInclusion P) : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (QuantumRep.punctured (markedPoints P) × ℝ)).exists_bandIsotopic_heightChange
        (QuantumAction.contDiff_collarHeight (ε := 1) hβ)
        (QuantumAction.deriv_collarHeight_pos one_pos hβ)
  have hcoe : ∀ L, (L' L : Set (QuantumRep.punctured (markedPoints P) × ℝ)) =
      (fun q => ((offInclusion P q).1, collarHeight 1 β q.2)) '' L := fun L => by
    rw [hL', FramedLink.coe_map hi hii hio, image_image]
    rfl
  have hLa : ∀ L ∈ w.support, ∀ y ∈ L' L, |y.2| ≤ 1 ∧
      ∀ i, (y.1 : S.surface.carrier) ∉ E i '' ball 0 1 := by
    intro L hL y hy
    obtain ⟨q, hq, rfl⟩ := (hcoe L).le hy
    exact ⟨abs_collarHeight_le one_pos hβ q.2, fun i h =>
      hwE L hL q hq i (image_subset_range _ _ h)⟩
  have hrad' : ∑ L ∈ w.support, w L • SkeinModule.mk (markedOrientation P) ℂ A (L' L) ∉
      QuantumRep.radical (markedOrientation P) A := by
    refine fun h' => hrad ((congrArg (· ∈ QuantumRep.radical (markedOrientation P) A) ?_).mp h')
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul, SkeinModule.mk_eq_of_isotopic _ ℂ A (hiso L).isotopic]
    exact congrArg _ (SkeinModule.map_mk hi hii hio L).symm
  -- the functional of the closed 3-manifold vanishes
  obtain ⟨e, heT, he⟩ : ∃ e : Fin P.count → ℂ × ℝ → QuantumRep.punctured (markedPoints P) × ℝ,
      IsTubes ((𝓡 2).prod 𝓘(ℝ, ℝ)) (annulus ×ˢ univ) e ∧
        ∀ i, ∀ v ∈ annulus, ∀ z, Prod.map Subtype.val id (e i (v, z)) = (E i v, z) :=
    ColouredCylinder.exists_isTubes hEl hEi hEd hE0
  have : Nonempty (Fin P.count) := ⟨hP.some_mem.choose⟩
  have hker : Submodule.span ℂ {x | ∃ (J : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (QuantumRep.punctured (markedPoints P) × ℝ)) (N : Fin P.count → ℕ),
      (∀ i, N i ∈ theoryColours p) ∧ IsFlat annulus e 1 (1 / 2) (1 / 4) N J ∧
      (∀ y ∈ J, |y.2| ≤ 1 → ∃ i, ∃ v ∈ annulus, e i (v, y.2) = y) ∧
      ∑ L ∈ w.support, w L • SkeinModule.mk (markedOrientation P) ℂ A ((L' L).union J) = x} ≤
      LinearMap.ker (Φ.comp (SkeinModule.unionRight (markedOrientation P)
        Z.toBordismB.orientation ℂ A κ ∅)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨J, N, hN, hJ, hJe, rfl⟩
    have hJκ := FramedLink.coe_map hκ hκi hκo J
    have heκ : ∀ i, ∀ v ∈ annulus, ∀ z, κ (e i (v, z)) =
        bicollar W₁.toBordismB W₂.toBordismB j₁ j₂ (z, E i v) := fun i v hv z =>
      congrArg (bicollar W₁.toBordismB W₂.toBordismB j₁ j₂ ∘ Prod.swap) (he i v hv z)
    have hflat : IsFlat (ball 0 1) (fun i q => bicollar W₁.toBordismB W₂.toBordismB j₁ j₂
        (q.2, E i q.1)) 1 (1 / 2) (1 / 4) N (J.map κ) :=
      isFlat_image hκ hκi hκo hJ heκ
        (fun i k t ht => cableStrand_mem (by norm_num) (fun u hu => ofReal_mem_annulus
          (by norm_num) (by norm_num) hu) k ht) hJκ fun i v hv z hz => by
        obtain ⟨q, -, hq⟩ := hJκ.le hz
        have h1 : (q.1 : S.surface.carrier) = E i v :=
          congrArg Prod.snd (h.1.injective_bicollar hq)
        have h2 : v = 0 := by_contra fun h0 => hv.2 ⟨norm_pos_iff.2 h0, mem_ball_zero_iff.1 hv.1⟩
        exact q.1.2 (subset_closure ⟨i, by rw [h1, h2, hE0]⟩)
    obtain ⟨t, F, htF⟩ := exists_value_eq_pairing hp hA h hΦ hEl hEi hEd one_half_pos
      one_half_lt_one hEt one_pos (by norm_num) (by norm_num) (by norm_num) hβ hflat
      fun z hz y hy => by
        obtain ⟨q, hq, hqy⟩ := hJκ.le hy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.1.injective_bicollar hqy)
        obtain ⟨i, v, hv, hvq⟩ := hJe q hq hz
        exact ⟨i, v, mem_ball_zero_iff.2 hv.2, (congrArg Prod.fst (he i v hv q.2)).symm.trans
          (congrArg (fun q => (q.1 : S.surface.carrier)) hvq)⟩
    let φ : SkeinModule (offOrientation P) ℂ A →ₗ[ℂ] ℂ :=
      pairing (P := { P with colour := N }) hp hA t F
    have h0 : φ (∑ L ∈ w.support, w L • SkeinModule.mk (offOrientation P) ℂ A L) = 0 := hx N hN t F
    rw [map_sum] at h0
    refine LinearMap.mem_ker.2 (Eq.trans ?_ h0)
    rw [LinearMap.comp_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L hL => ?_
    have hd : Disjoint (L' L : Set (QuantumRep.punctured (markedPoints P) × ℝ)) J := by
      rw [disjoint_left]
      intro y hy hyJ
      obtain ⟨h1, h2⟩ := hLa L hL y hy
      obtain ⟨i, v, hv, hvy⟩ := hJe y hyJ h1
      exact h2 i ⟨v, mem_ball_zero_iff.2 hv.2, (congrArg Prod.fst (he i v hv y.2)).symm.trans
        (congrArg (fun q => (q.1 : S.surface.carrier)) hvy)⟩
    rw [map_smul, map_smul, map_smul, hΨ]
    refine congrArg _ (htF L ((L' L).map κ) _ (hwE L hL) ?_ ?_)
    · rw [FramedLink.coe_map hκ hκi hκo, hcoe, image_image]
      rfl
    · rw [FramedLink.coe_map hκ hκi hκo, FramedLink.coe_union hd, image_union,
        FramedLink.coe_map hκ hκi hκo, hJκ]
  have htop := ColouredCylinder.radical_sup_span_colours_eq_top hEl hE0 heT he hp hA (a := 1)
    (m := 1 / 2) (r := 1 / 4) one_pos (by norm_num) (by norm_num) (by norm_num) (s := w.support) w
    (L := L') hLa hrad'
  have h0 : SkeinModule.mk (markedOrientation P) ℂ A ∅ ∈
      LinearMap.ker (Φ.comp (SkeinModule.unionRight (markedOrientation P)
        Z.toBordismB.orientation ℂ A κ ∅)) :=
    sup_le (fun y hy => ColouredCylinder.value_punctured_eq_zero S.surface (finite_markedPoints P)
      hP hp hA hy hΦ hκ hκi hκo (by simp)) hker (htop.ge Submodule.mem_top)
  refine hne (Eq.trans ?_ ((hΨ ∅).symm.trans h0))
  rw [FramedLink.map_empty]

end FurtherNotions.JointFaithful
