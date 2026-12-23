/-
The model connection of a bundle over a cobordism of links which is changed in a small set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Glue
import Canon.Lemmas.FurtherProofs.SingularCobordism.PathForm

/-!
# Model connections of glued bundles

Over the complement of surface and sheet a bundle over a cobordism is trivial, with a model
connection.  Let the bundle be changed near some points of the surface by a section of norm one.
Over the complement the new bundle is the old one, with another model connection: the old one is
changed by a multiple of the derivative of the section.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.potential_glue`: potentials of glued bundles.
* `FurtherProofs.Orbifold.IsCobordism.exists_isGlued`: the model connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter SingularInstanton
open FurtherProofs.InstantonKnot (IsSmoothOver component component_add readPath readPath_add)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs

/-- **The potentials of a glued bundle.** -/
theorem InstantonKnot.QuaternionBundle.potential_glue {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompleteSpace E] {n : ℕ}
    {T : InstantonKnot.MetricFrame I M n} {F : InstantonKnot.QuaternionBundle T} {ι : Type}
    [Countable ι] {s : ι → Set M} {u : ι → M → ℍ[ℝ]} {c : ι → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F.IsGluing s u c) (hs : ∀ a, IsOpen (s a)) (hx : ∀ x, ∃ a, x ∈ s a) (k : T.Index × ι)
    (i : Fin n) (x : M) : (F.glue h hs hx).potential k i x =
      F.potential k.1 i x + F.turn k.1 x (c k.2 x i) := by
  refine InstantonKnot.eq_of_forall_lie rfl ?_ fun v => ?_
  · rw [Quaternion.re_add, re_potential, F.re_turn, h.re_eq_zero, add_zero]
  · refine ((F.glue h hs hx).form_apply k i x v).symm.trans ?_
    show F.form k.1 i x v + (F.turn k.1 x (c k.2 x i) * v - v * F.turn k.1 x (c k.2 x i)) = _
    simp only [form_apply, Ring.lie_def, add_mul, mul_add]
    abel

namespace Orbifold

open OrbifoldSpace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A : PairPath}
  {r : X → ℝ × ℍ[ℝ]} {O O' C D : Set X} {v : X → ℍ[ℝ]} {f : X → ℝ}

/-- **The model connection of a glued bundle.**  The bundle `F` over a cobordism is changed over the
small set `O'` by the section `v`, and `O` contains the complement of surface and sheet. -/
theorem IsCobordism.exists_isGlued (h : IsCobordism W G A R F r) (hO : IsOpen O) (hO' : IsOpen O')
    (hOO' : O ∪ O' = univ) (hOW : ∀ x, (r x).2 ∈ W (r x).1 → x ∈ O)
    (hv : ∀ x ∈ O ∩ O', F.IsSmoothAt v x ∧ ‖v x‖ = 1) (hf : IsSmoothFunction I f)
    (hf0 : ∀ x ∉ O', f =ᶠ[𝓝 x] 0) (hf1 : ∀ x ∉ O, f =ᶠ[𝓝 x] 1)
    (hD : IsCompact D) (hDC : Disjoint D C) (hO'D : O' ⊆ D) :
    ∃ (T' : MetricFrame I X 4) (F' : QuaternionBundle T') (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (b b' : X → FormSpace), F'.IsRelative F C ∧ F'.IsGlued F O O' v U b b' ∧
        IsCobordism W G (A + ofPath W R r fun x => f x • F.gaugeTransform (fun y => (v y)⁻¹) 0 x) R
          F' r := by
  have hs (a : Bool) : IsOpen (bif a then O else O') := by cases a <;> assumption
  have hcov (x : X) : ∃ a : Bool, x ∈ bif a then O else O' :=
    (hOO'.ge (mem_univ x)).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  obtain ⟨u, c, h1, hu, huv, hc⟩ := exists_isGluing hO hO' hv hf
    (eventually_nhdsSet_iff_forall.2 hf0) (eventually_nhdsSet_iff_forall.2 hf1)
  have hcD (x : X) (hx : x ∉ D) : c true x = 0 := by
    rw [hc]
    exact indicator_of_notMem (fun h => hx (hO'D h.2)) _
  obtain ⟨h2, U, b', h3⟩ := isGlued_glue hs hcov h1 hu huv hD hDC hcD hO'D
  refine ⟨_, F.glue h1 hs hcov, U, _, b', h2, h3, ?_⟩
  -- the change of the model connection
  set a : X → FormSpace := fun x => f x • F.gaugeTransform (fun y => (v y)⁻¹) 0 x
  have ha {x : X} (hx : (r x).2 ∈ W (r x).1) : readPath R r (ofPath W R r a) x = c true x := by
    rw [h.readPath_ofPath hx, hc]
    by_cases hx' : x ∈ O'
    · exact (indicator_of_mem (s := O ∩ O') ⟨hOW x hx, hx'⟩ _).symm
    · refine Eq.trans ?_ (indicator_of_notMem (fun h => hx' h.2) _).symm
      simp [a, (hf0 x hx').eq_of_nhds]
  have hi (x : X) (μ : Fin 4) : (c true x μ).re = 0 := by
    have h4 := h1.re_eq_zero true (lift x) μ
    rwa [Function.comp_apply, proj_lift] at h4
  have hs' : IsSmoothSection W (ofPath W R r a) := by
    refine h.isSmoothSection h.isReading.isSmoothOver (fun _ _ hx => (h.isReading.det_pos hx).ne')
      (fun y hy μ => ?_) hi (fun x hx => ha hx) fun ν _ _ hq =>
        ν.cases (indicator_of_notMem hq _) fun _ => indicator_of_notMem hq _
    obtain ⟨k, hk, h4⟩ := h.isReading.exists_gauge hy
    refine ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) μ).contDiff.contMDiff.contMDiffAt.comp y
      ((InstantonKnot.MetricBundle.isSmoothAt_iff hk).1
        (h1.isSmoothAt (a := true) (hOW _ hy)))).congr_of_eventuallyEq ?_
    filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz
    refine Eq.trans ?_ (F.onCover.forms_turn_apply k z _ μ).symm
    simp [(h4 z hz).2.1, (h4 z hz).2.2.1, Matrix.one_apply]
  refine ⟨⟨h.isReading.contMDiff, h.isReading.norm_eq_one, h.isReading.isOpen,
    h.isReading.isSmoothOver, h.isReading.mul_mul_transpose, h.isReading.det_pos,
    h.isReading.apply_zero_succ, h.isReading.mfderiv_frame, fun {y} hy => ?_⟩, h.injective,
    h.mem_range, fun hK => ⟨(h.isThin hK).isClosed, (h.isThin hK).exists_bound⟩, fun μ => ?_,
    fun μ t x hx => ?_⟩
  · obtain ⟨k, hk, h4⟩ := h.isReading.exists_gauge hy
    refine ⟨(k, true), ⟨hk, hOW _ hy⟩, fun z hz => ⟨(h4 z hz.1).1, (h4 z hz.1).2.1, fun q => ?_,
      fun μ => ?_⟩⟩
    · show F.cover.turn k z (u true (proj z) * q * star (u true (proj z))) = q
      rw [hu, star_one, one_mul, mul_one]
      exact (h4 z hz.1).2.2.1 q
    · refine (InstantonKnot.QuaternionBundle.potential_glue h1 _ _ (k, true) μ z).trans ?_
      rw [(h4 z hz.1).2.2.2 μ, (h4 z hz.1).2.2.1, readPath_add, PiLp.add_apply]
      exact congrArg _ (congrArg (fun w : FormSpace => w μ) (ha (h4 z hz.1).1).symm)
  · have h4 : IsSmoothOver W (component (ofPath W R r a) μ) := μ.cases hs'.1 hs'.2.1
    exact ((h.isSmoothOver μ).add h4).congr fun q _ => component_add _ _ μ _ _
  · have h4 : (component (ofPath W R r a) μ t x).re = 0 :=
      μ.cases (hs'.2.2 t x).1 fun k => ((hs'.2.2 t x).2.2 k).1
    rw [component_add, Quaternion.re_add, h.re_eq_zero μ hx, h4, add_zero]

end Orbifold

end FurtherProofs
