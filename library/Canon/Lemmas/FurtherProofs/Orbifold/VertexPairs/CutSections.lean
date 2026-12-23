/-
Sections over orbifolds which are cut off and carried along identifications.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CarriedMajorant
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Leibniz
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Series
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CarriedFamilies

/-!
# Sections which are cut off

Let parts of two orbifolds be identified, with bundles over them, and let the support of a smooth
function on the second orbifold lie in this part.  The product of a section over the second orbifold
with this function is carried to the first orbifold.

## Main definitions

* `FurtherProofs.Orbifold.cutSection i θ f`: the section over the first orbifold.
* `FurtherProofs.Orbifold.IsCutoff`: functions with support in the part.

## Main results

* `FurtherProofs.Orbifold.IsCutoff.isSmooth_cutSection`
* `FurtherProofs.Orbifold.IsCutoff.exists_eLpNorm_orderSize_le`: the derivatives.
* `FurtherProofs.Orbifold.exists_isCutoff`: existence.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

section Cut

variable {X X' V : Type*} [TopologicalSpace X] [TopologicalSpace X']
  {i : OpenPartialHomeomorph X X'} {θ : X' → ℝ} {x : X}

section Module

variable [AddCommGroup V] [Module ℝ V] (f g : X' → V)

variable (i θ) in
/-- The section `f` is multiplied with the function `θ` and carried back along `i`. -/
def cutSection : X → V := carrySection i.symm fun y => θ y • f y

theorem cutSection_apply (hx : x ∈ i.source) : cutSection i θ f x = θ (i x) • f (i x) :=
  indicator_of_mem (show x ∈ i.symm.target from hx) _

theorem cutSection_of_notMem (hx : x ∉ i.source) : cutSection i θ f x = 0 :=
  indicator_of_notMem (show x ∉ i.symm.target from hx) _

/-- Nothing is changed where the function is one. -/
theorem cutSection_eventuallyEq (hx : x ∈ i.source) (h : θ =ᶠ[𝓝 (i x)] 1) :
    cutSection i θ f =ᶠ[𝓝 x] f ∘ i := by
  filter_upwards [i.open_source.mem_nhds hx, (i.continuousAt hx).eventually h] with z hz h1
  rw [cutSection_apply f hz, h1, Pi.one_apply, one_smul, Function.comp_apply]

theorem cutSection_add : cutSection i θ (f + g) = cutSection i θ f + cutSection i θ g :=
  (congrArg (carrySection i.symm) (funext fun _ => smul_add _ _ _)).trans (carrySection_add _ _)

theorem cutSection_smul (c : ℝ) : cutSection i θ (c • f) = c • cutSection i θ f :=
  (congrArg (carrySection i.symm) (funext fun _ => smul_comm _ _ _)).trans (carrySection_smul _ _)

/-- Sections over cylinders are cut off on each slice. -/
theorem cutSection_prod (f : ℝ × X' → V) (p : ℝ × X) :
    cutSection ((OpenPartialHomeomorph.refl ℝ).prod i) (fun q => θ q.2) f p =
      cutSection i θ (fun y => f (p.1, y)) p.2 :=
  carrySection_prod (i := i.symm) (fun q => θ q.2 • f q) p

end Module

/-- The derivatives along a path. -/
theorem deriv_cutSection [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → X' → V) (t : ℝ) :
    (fun x => deriv (fun s => cutSection i θ (f s) x) t) =
      cutSection i θ fun y => deriv (fun s => f s y) t := by
  funext x
  by_cases hx : x ∈ i.source
  · simp only [cutSection_apply _ hx]
    exact deriv_fun_const_smul_field (θ (i x)) fun s => f s (i x)
  · simp only [cutSection_of_notMem _ hx]
    exact deriv_const t _

end Cut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {i : OpenPartialHomeomorph X X'} {θ : X' → ℝ}

variable (I') in
/-- The support of the smooth function `θ` is carried back along `i` to a closed set. -/
structure IsCutoff (i : OpenPartialHomeomorph X X') (θ : X' → ℝ) : Prop where
  isSmooth : IsSmoothFunction I' θ
  tsupport_subset : tsupport θ ⊆ i.target
  isClosed_image : IsClosed (i.symm '' tsupport θ)

/-- **Existence.** -/
theorem exists_isCutoff [I'.Boundaryless] [CompactSpace X] [T2Space X] [CompactSpace X']
    [T2Space X'] {K : Set X} (hK : IsClosed K) (hKi : K ⊆ i.source) :
    ∃ θ, IsCutoff I' i θ ∧ ∀ x ∈ K, θ =ᶠ[𝓝 (i x)] 1 := by
  have hK' : IsClosed (i '' K) :=
    (hK.isCompact.image_of_continuousOn (i.continuousOn.mono hKi)).isClosed
  obtain ⟨U, hU, hKU, hUi⟩ := normal_exists_closure_subset hK' i.open_target
    (image_subset_iff.2 fun x hx => i.map_source (hKi hx))
  obtain ⟨θ, hθ, hθ1, hθ0, -⟩ :=
    exists_isSmoothFunction_one_nhds I' hK' (hKU.trans hU.interior_eq.ge)
  have h1 : tsupport θ ⊆ i.target :=
    (closure_mono fun y (hy : θ y ≠ 0) => by_contra fun h => hy (hθ0 y h)).trans hUi
  exact ⟨θ, ⟨hθ, h1, ((isClosed_tsupport θ).isCompact.image_of_continuousOn
    (i.continuousOn_symm.mono h1)).isClosed⟩,
      fun x hx => eventually_nhdsSet_iff_forall.1 hθ1 _ (mem_image_of_mem i hx)⟩

namespace IsCutoff

variable (h : IsCutoff I' i θ)
include h

/-- The function on the cylinder. -/
theorem cylinder : IsCutoff (𝓘(ℝ, ℝ).prod I') ((OpenPartialHomeomorph.refl ℝ).prod i)
    fun p : ℝ × X' => θ p.2 := by
  have h1 : tsupport (fun p : ℝ × X' => θ p.2) = univ ×ˢ tsupport θ :=
    (isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd θ.support).symm.trans
      univ_prod.symm
  refine ⟨ContMDiff.comp (g := θ ∘ OrbifoldSpace.proj) h.isSmooth contMDiff_snd, ?_, ?_⟩
  · rw [h1]
    exact prod_mono (subset_univ _) h.tsupport_subset
  · rw [h1]
    have h2 : ((OpenPartialHomeomorph.refl ℝ).prod i).symm '' univ ×ˢ tsupport θ =
        univ ×ˢ (i.symm '' tsupport θ) :=
      (prodMap_image_prod id i.symm univ (tsupport θ)).trans (by rw [image_id])
    exact h2 ▸ isClosed_univ.prod h.isClosed_image

variable [I.Boundaryless] [I'.Boundaryless] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n}

section Bundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} (hi : F.IsIdentification F' i)
include hi

/-- **Smooth sections** are cut off to smooth sections. -/
theorem isSmooth_cutSection {f : X' → V} (hf : F'.IsSmooth f) : F.IsSmooth (cutSection i θ f) :=
  hi.symm.isSmooth_carrySection (hf.smul h.isSmooth) h.isClosed_image h.tsupport_subset
    fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

/-- **Smooth families** are cut off to smooth families. -/
theorem isSmoothFamily_cutSection {d : ℕ} {f : (Fin d → ℝ) → X' → V}
    (hf : F'.IsSmoothFamily univ f) : F.IsSmoothFamily univ fun c => cutSection i θ (f c) :=
  hi.symm.isSmoothFamily_carrySection (fun k => ((ContMDiff.comp (g := θ ∘ OrbifoldSpace.proj)
    h.isSmooth contMDiff_snd).contMDiffOn.smul (hf k)).congr fun _ _ => map_smul _ _ _)
      h.isClosed_image h.tsupport_subset fun c y hy => by
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

end Bundle

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  (hi : F.IsIdentification F'.toMetricBundle i)
include hi

/-- **Connections** are cut off to connections. -/
theorem isConnection_cutSection {A : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F'.IsConnection A) :
    F.IsConnection (cutSection i θ A) := by
  refine ⟨h.isSmooth_cutSection hi.forms hA.1, fun x k => ?_⟩
  by_cases hx : x ∈ i.source
  · rw [cutSection_apply _ hx, PiLp.smul_apply, Quaternion.re_smul, hA.2, smul_zero]
  · rw [cutSection_of_notMem _ hx]
    rfl

/-- **Paths of connections** are cut off to paths of connections. -/
theorem isConnectionPath_cutSection {B : ℝ → X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hB : F'.IsConnectionPath B) : F.IsConnectionPath fun t => cutSection i θ (B t) :=
  ⟨(congrArg F.forms.cylinder.IsSmooth (funext (cutSection_prod fun p => B p.1 p.2))).mp
    (h.cylinder.isSmooth_cutSection hi.forms.cylinder hB.isSmooth),
      fun t => (h.isConnection_cutSection hi (hB.isConnection t)).2⟩

/-- **The derivatives** of a one-form on the cylinder which is cut off. -/
theorem exists_eLpNorm_orderSize_le [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [BorelSpace X] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X']
    [CompactSpace X'] (m : ℕ) : ∃ C : ℝ≥0, ∀ a, F'.cylinder.IsConnection a →
      eLpNorm (F.cylinder.forms.orderSize m (cutSection
        ((OpenPartialHomeomorph.refl ℝ).prod i) (fun p => θ p.2) a)) 2 T.cylinder.volume ≤
          C * eLpNorm (F'.cylinder.forms.orderSize m a) 2 T'.cylinder.volume := by
  have hθ : (MetricBundle.trivial T' ℝ).IsSmooth θ := MetricBundle.isSmooth_trivial.2 h.isSmooth
  obtain ⟨C, hC⟩ := hθ.exists_orderSize_le_of_isCompact isCompact_univ m
  obtain ⟨D, hD⟩ := F'.cylinder.forms.isParallelPairing_smul.exists_orderSize_le m
  have h' := h.cylinder
  have hi' := hi.symm.cylinder
  set j := (OpenPartialHomeomorph.refl ℝ).prod i
  refine ⟨D * C, fun a ha => ?_⟩
  have h1 (p : ℝ × X) : F.cylinder.forms.orderSize m (cutSection j (fun p => θ p.2) a) p ≤
      ((D * C : ℝ≥0) : ℝ≥0∞) * j.source.indicator (F'.cylinder.forms.orderSize m a ∘ j) p := by
    by_cases hp : p ∈ j.symm '' tsupport fun q : ℝ × X' => θ q.2
    · obtain ⟨q, hq, rfl⟩ := hp
      have hq' := h'.tsupport_subset hq
      refine (hi'.forms.orderSize_carrySection (ha.1.smul h'.isSmooth) m hq').trans_le ?_
      rw [indicator_of_mem (j.map_target hq'), Function.comp_apply, j.right_inv hq',
        ENNReal.coe_mul]
      have h2 {k : ℕ} (hk : k ≤ m) : (MetricBundle.trivial T'.cylinder ℝ).orderSize k
          (fun q : ℝ × X' => θ q.2) q ≤ C := by
        rw [← MetricBundle.cylinder_trivial, MetricBundle.orderSize_cylinder _ k hθ]
        exact (MetricBundle.orderSize_le_orderSize hk).trans (hC q.2 (mem_univ _))
      refine (hD _ a (MetricBundle.isSmooth_trivial.2 h'.isSmooth) ha.1 q 1 C _ le_rfl
        (fun k hk => by simpa using h2 hk) fun k hk => ?_).trans_eq (by rw [one_pow, mul_one])
      simpa using MetricBundle.orderSize_le_orderSize hk
    · exact (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
        (notMem_tsupport_iff_eventuallyEq.2 (carrySection_eventuallyEq_zero h'.isClosed_image
          (fun q hq => smul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hq) _) hp))).trans_le
            zero_le
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
    (g := j.source.indicator (F'.cylinder.forms.orderSize m a ∘ j)) (ae_of_all _ fun p => h1 p)
      2).trans ?_
  rw [ENNReal.smul_def, smul_eq_mul]
  exact mul_le_mul_right (hi'.toIsIdentification.symm.eLpNorm_indicator_comp_le subset_rfl
    (MetricBundle.measurable_orderSize m ha.1) 2) _

end IsCutoff

end FurtherProofs.Orbifold
