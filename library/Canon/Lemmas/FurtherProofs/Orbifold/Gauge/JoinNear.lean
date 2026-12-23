/-
Isomorphisms of bundles over cylinders which are joined near the middle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Inner
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.JoinIsomorphisms

/-!
# Isomorphisms which are joined near the middle of a cylinder

A closed orbifold of dimension three consists of two parts, which meet in a simply connected part
without singular points.  Near the middle of the cylinder let isomorphisms of its bundle with
another one be given over both parts.  Then there is an isomorphism over a shorter cylinder.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isCovered_near`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {T' : MetricFrame I' X' 4} {F' : QuaternionBundle T'} {c : OpenPartialHomeomorph (ℝ × X) X'}
  {χ : X → ℝ} {U V : ℝ × X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Isomorphisms over two parts of a cylinder are joined over a shorter cylinder. -/
private theorem exists_isCovered_of_lt (h : IsLocallyDouble I X) {δ : ℝ} (hδ : 0 < δ)
    (hc : Ioo (-δ) δ ×ˢ univ ⊆ c.source) (hχ : IsSmoothFunction I χ)
    [SimplyConnectedSpace {x | 0 < χ x ∧ χ x < 1}]
    (hχs : Disjoint {x | 0 < χ x ∧ χ x < 1} (singularSet I X))
    (hUmul : ∀ x p q, U x (p * q) = U x p * U x q) (hVmul : ∀ x p q, V x (p * q) = V x p * V x q)
    (hU : ∀ p : ℝ × X, |p.1| < δ → χ p.2 < 1 →
      F.cylinder.toMetricBundle.IsCoveredAt F'.toMetricBundle c U p)
    (hV : ∀ p : ℝ × X, |p.1| < δ → 0 < χ p.2 →
      F.cylinder.toMetricBundle.IsCoveredAt F'.toMetricBundle c V p) :
    ∃ W : ℝ × X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, W x (p * q) = W x p * W x q) ∧
      F.cylinder.IsCovered F'.toMetricBundle (c.restrOpen {p | |p.1| < δ / 2}
        (isOpen_lt (by fun_prop) continuous_const)) W := by
  have hχc : Continuous fun p : ℝ × X => χ p.2 := hχ.continuous.comp continuous_snd
  have hδo : IsOpen {p : ℝ × X | |p.1| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hA : IsOpen {p : ℝ × X | |p.1| < δ ∧ χ p.2 < 1} := hδo.inter (isOpen_lt hχc continuous_const)
  have hB : IsOpen {p : ℝ × X | |p.1| < δ ∧ 0 < χ p.2} := hδo.inter (isOpen_lt continuous_const hχc)
  have key {O : Set (ℝ × X)} {hO : IsOpen O} {R : ℝ × X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
      (h : ∀ p ∈ O, F.cylinder.toMetricBundle.IsCoveredAt F'.toMetricBundle c R p) :
      F.cylinder.IsCovered F'.toMetricBundle (c.restrOpen O hO) R :=
    .of_forall fun p hp => ⟨R, .rfl, (h p hp.2).imp fun _ h1 => ⟨h1.1, h1.2.1, h1.2.2.2⟩⟩
  have hU' := key (hO := hA) fun p hp => hU p hp.1 hp.2
  have hV' := key (hO := hB) fun p hp => hV p hp.1 hp.2
  let D : Set (ℝ × X) := Ioo (-δ) δ ×ˢ {x | 0 < χ x ∧ χ x < 1}
  have hD : IsOpen D := isOpen_Ioo.prod ((isOpen_lt continuous_const hχ.continuous).inter
    (isOpen_lt hχ.continuous continuous_const))
  have hD1 (p) (hp : p ∈ D) : p ∈ (c.restrOpen _ hB).source ∧ p ∈ (c.restrOpen _ hA).source :=
    ⟨⟨hc ⟨hp.1, trivial⟩, abs_lt.2 hp.1, hp.2.1⟩, hc ⟨hp.1, trivial⟩, abs_lt.2 hp.1, hp.2.2⟩
  have h1 : F.cylinder.IsCovered F.cylinder.toMetricBundle (.ofSet D hD)
      fun p => (V p).trans (U p).symm := by
    refine .of_forall fun p hp => ⟨_, ?_, _, ?_, ?_, hV'.trans hU'.symm⟩
    · filter_upwards [hD.mem_nhds hp] with z hz
      exact congrArg (fun w => (V z).trans (U w).symm) ((c.restrOpen _ hA).left_inv (hD1 z hz).2)
    · exact ⟨(hD1 p hp).1, (c.restrOpen _ hA).map_source (hD1 p hp).2⟩
    · filter_upwards [hD.mem_nhds hp] with z hz using (c.restrOpen _ hA).left_inv (hD1 z hz).2
  have hUsymm (x : ℝ × X) (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
    (U x).injective (by simp [hUmul])
  have : ContractibleSpace (Ioo (-δ) δ) :=
    (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 (by linarith))
  have : SimplyConnectedSpace (Ioo (-δ) δ × {x | 0 < χ x ∧ χ x < 1}) := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace D :=
    (Homeomorph.Set.prod (Ioo (-δ) δ) {x | 0 < χ x ∧ χ x < 1}).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨s, hs1, hs, hsU⟩ := F.cylinder.exists_isSmoothAt_conj hD (by
    rw [singularSet_prod]
    exact disjoint_left.2 fun p hp hp' => disjoint_left.1 hχs hp.2 hp'.2)
    (fun x p q => by simp [hVmul, hUsymm]) h1
  obtain ⟨W, hW, hW', -⟩ := exists_isCovered_glue h hδ hχ hA hB (fun p hp => and_iff_right hp)
    (fun p hp => and_iff_right hp) hU' hV' hUmul hVmul hs1 fun p hp hp' =>
      ⟨hs p ⟨abs_lt.1 hp', hp.2.2, hp.1.2⟩, fun q => by
        rw [← hsU p ⟨abs_lt.1 hp', hp.2.2, hp.1.2⟩]
        simp⟩
  exact ⟨W, hW, hW'⟩

/-- **Isomorphisms near the middle of a cylinder** over two parts are joined, if the parts meet in a
simply connected set without singular points. -/
theorem exists_isCovered_near (h : IsLocallyDouble I X) (hc : ∀ x, (0, x) ∈ c.source)
    (hχ : IsSmoothFunction I χ) [SimplyConnectedSpace {x | 0 < χ x ∧ χ x < 1}]
    (hχs : Disjoint {x | 0 < χ x ∧ χ x < 1} (singularSet I X))
    (hUmul : ∀ x p q, U x (p * q) = U x p * U x q) (hVmul : ∀ x p q, V x (p * q) = V x p * V x q)
    (hU : ∀ᶠ p in 𝓝ˢ ({0} ×ˢ {x | χ x ≤ 1}),
      F.cylinder.toMetricBundle.IsCoveredAt F'.toMetricBundle c U p)
    (hV : ∀ᶠ p in 𝓝ˢ ({0} ×ˢ {x | 0 ≤ χ x}),
      F.cylinder.toMetricBundle.IsCoveredAt F'.toMetricBundle c V p) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo (-δ) δ ×ˢ univ ⊆ c.source ∧ ∃ W : ℝ × X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ x p q, W x (p * q) = W x p * W x q) ∧ F.cylinder.IsCovered F'.toMetricBundle
        (c.restrOpen (Ioo (-δ) δ ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)) W := by
  have key {S : Set X} (hS : IsCompact S) {P : ℝ × X → Prop} (hP : ∀ᶠ p in 𝓝ˢ ({0} ×ˢ S), P p) :
      ∃ δ > 0, ∀ p : ℝ × X, |p.1| < δ → p.2 ∈ S → P p := by
    obtain ⟨O, hO, hSO, hOP⟩ := mem_nhdsSet_iff_exists.1 hP
    obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma isCompact_singleton hS hO hSO
    obtain ⟨δ, hδ, hδu⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
    exact ⟨δ, hδ, fun p hp hp' => hOP (huv ⟨hδu (by simpa using hp), hv hp'⟩)⟩
  obtain ⟨δ₁, h1, h1'⟩ := key (isClosed_le hχ.continuous continuous_const).isCompact hU
  obtain ⟨δ₂, h2, h2'⟩ := key (isClosed_le continuous_const hχ.continuous).isCompact hV
  obtain ⟨δ₃, h3, h3'⟩ := key (P := (· ∈ c.source)) isCompact_univ
    (c.open_source.mem_nhdsSet.2 fun p hp => by
      obtain ⟨t, x⟩ := p
      obtain rfl : t = 0 := hp.1
      exact hc x)
  set δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min h1 (lt_min h2 h3)
  have hδc : Ioo (-δ) δ ×ˢ univ ⊆ c.source := fun p hp => h3' p ((abs_lt.2 hp.1).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))) trivial
  obtain ⟨W, hW, hW'⟩ := exists_isCovered_of_lt h hδ hδc hχ hχs hUmul hVmul
    (fun p hp hp' => h1' p (hp.trans_le (min_le_left _ _)) hp'.le)
    fun p hp hp' => h2' p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hp'.le
  refine ⟨δ / 2, half_pos hδ, ?_, W, hW, ?_⟩
  · exact (prod_mono (Ioo_subset_Ioo (by linarith) (by linarith)) subset_rfl).trans hδc
  · have h4 : {p : ℝ × X | |p.1| < δ / 2} = Ioo (-(δ / 2)) (δ / 2) ×ˢ univ := by
      ext p
      simp [abs_lt]
    simpa only [h4] using hW'

end FurtherProofs.Orbifold.QuaternionBundle
