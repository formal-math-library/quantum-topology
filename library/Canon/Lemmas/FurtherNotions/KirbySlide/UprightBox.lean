/-
The box of a handle slide stands upright in space.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.DisjointSupports
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.RadialGerms
import Canon.Lemmas.FurtherNotions.KirbySlide.FrontOrientation
import Canon.Lemmas.FurtherNotions.KirbySlide.StandardGerm

/-!
# Upright boxes

A piece in the front boundary of 1-handles is a product of a plane region with an interval.  By an
isotopy a compact part of it becomes a small upright box in space: the plane region is parallel to
the plane of the picture, and the interval points to the viewer.  This box does not meet the pages
of some interval of radii.

## Main definitions and results

* `FurtherNotions.KirbySlide.boxVector`: the directions of an upright box.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_uprightBox`: a part of a piece becomes an
  upright box.
-/

open Set Function Filter Metric Topology TopologicalSpace Skein FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

open RelativeHandlebody

namespace KirbySlide

/-- The directions of an upright box: the plane `ℂ` is the plane of the picture, and the second
factor points to the viewer. -/
def boxVector : (ℂ × ℝ) ≃ₗ[ℝ] Space where
  toFun y := !₂[y.1.re, -y.2, y.1.im]
  invFun p := (⟨p 0, p 2⟩, -p 1)
  map_add' y z := by
    ext j
    fin_cases j <;> simp [add_comm]
  map_smul' r y := by
    ext j
    fin_cases j <;> simp
  left_inv y := by simp
  right_inv p := by
    ext j
    fin_cases j <;> simp

/-- The coordinates of a direction of an upright box. -/
theorem boxVector_apply (y : ℂ × ℝ) : boxVector y = !₂[y.1.re, -y.2, y.1.im] :=
  rfl

/-- The derivative of the parametrisation of an upright box. -/
theorem hasFDerivAt_add_boxVector (p : Space) (y : ℂ × ℝ) :
    HasFDerivAt (fun y => p + boxVector y)
      (boxVector.toContinuousLinearEquiv : ℂ × ℝ →L[ℝ] Space) y :=
  boxVector.toContinuousLinearEquiv.hasFDerivAt.const_add p

end KirbySlide

namespace RelativeHandlebody

open KirbySlide

/-- The front boundary has an orientation for which upright boxes have a given orientation. -/
theorem Region.exists_orientation_boxVector (R : Region) (x₀ : R.Front)
    (v : Orientation ℝ (ℂ × ℝ) (Fin (Module.finrank ℝ (ℂ × ℝ)))) :
    ∃ o : Manifold.Orientation (𝓡 3) R.Front, ∀ p y, p + boxVector y ∈ R.outside →
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ) v).PreservesAt o
        (fun y => R.point x₀ (p + boxVector y)) y := by
  let u : Orientation ℝ Space (Fin (Module.finrank ℝ Space)) :=
    Orientation.reindex ℝ Space (finCongr boxVector.finrank_eq)
      (Orientation.map (Fin (Module.finrank ℝ (ℂ × ℝ))) boxVector v)
  obtain ⟨o, ho⟩ := R.exists_orientation u
  refine ⟨o, fun p y hy => ?_⟩
  have hd := hasFDerivAt_add_boxVector p y
  have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ) v).PreservesAt
      (Manifold.Orientation.ofModel (𝓡 3) u) (fun y => p + boxVector y) y :=
    ⟨boxVector, fun w => by rw [mfderiv_eq_fderiv, hd.fderiv]; rfl, rfl⟩
  have h2 : (Manifold.Orientation.ofModel (𝓡 3) u).PreservesAt o (R.point x₀)
      (p + boxVector y) := by
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
      (w := (⟨_, hy⟩ : R.outside)) (Manifold.Orientation.restrictOpens_preserves _ _ _) ?_
      ((contMDiffAt_point hy).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
    rw [show R.point x₀ ∘ Subtype.val = R.toFront from funext point_coe]
    exact ho _
  exact Manifold.Orientation.PreservesAt.comp (f := fun y => p + boxVector y) h2 h1
    ((contMDiffAt_point hy).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {x₀ : V.region.Front} {a b : ℝ}

/-- A point of the region of a cut which gives a point of the front boundary off the pages of an
interval belongs to the regions of all cuts at these pages. -/
theorem mem_cut_of_mem_cut {c c' : ℝ} (hc : c ∈ Ioo a b) (hc' : c' ∈ Ioo a b) (ha : 1 / 2 ≤ a)
    (hb : b ≤ 2) {p : Space} (hp : p ∈ V.cut (cutRadius fun _ => c))
    (h : ∀ r ∈ Ioo a b, V.region.point x₀ p ∉ V.region.pages {r}) :
    p ∈ V.cut (cutRadius fun _ => c') := by
  have hpo := cut_le_outside (isCut_cutRadius fun _ _ => Ioo_subset_Ioo ha hb hc) hp
  refine mem_cut.2 ⟨(mem_cut.1 hp).1, fun φ hφ e v hv => ?_⟩
  by_contra! hn
  have h1 := (mem_cut.1 hp).2 φ hφ e v hv
  have h0 : 0 < c := by linarith [hc.1]
  have h0' : 0 < c' := by linarith [hc'.1]
  refine h (if e then ‖v‖⁻¹ else ‖v‖) ?_ (Region.mem_pages_of_mem_trace hφ (e := e) rfl
    (by rw [hv]; exact (Region.mem_trace_iff_point hpo).2 rfl))
  cases e
  · exact ⟨hc.1.trans h1, hn.trans_lt hc'.2⟩
  · have hv0 : 0 < ‖v‖ := (inv_pos.2 h0).trans h1
    exact ⟨hc'.1.trans_le ((le_inv_comm₀ h0' hv0).2 hn), ((inv_lt_comm₀ h0 hv0).1 h1).trans hc.2⟩

/-- **Upright boxes.**  By an isotopy inside a piece of the front boundary a compact part of it
becomes an upright box in space, off the pages of some interval of radii. -/
theorem exists_uprightBox {P : ℂ × ℝ → V.region.Front} {Ω : Opens (ℂ × ℝ)}
    {C : FramedLink (𝓡 3) V.region.Front} (hP : IsPiece P Ω C) {O K : Set (ℂ × ℝ)} (hO : IsOpen O)
    (h0 : 0 ∈ O) (hs : StarConvex ℝ 0 O) (hOΩ : O ⊆ Ω) (hK : IsCompact K) (hKO : K ⊆ O)
    {o : Manifold.Orientation (𝓡 3) V.region.Front}
    {v : Orientation ℝ (ℂ × ℝ) (Fin (Module.finrank ℝ (ℂ × ℝ)))}
    (hPo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ) v).PreservesAt o P 0)
    (ho : ∀ p y, p + boxVector y ∈ V.region.outside →
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ) v).PreservesAt o
        (fun y => V.region.point x₀ (p + boxVector y)) y) :
    ∃ a b : ℝ, 1 / 2 ≤ a ∧ a < b ∧ b ≤ 2 ∧
      ∃ (p₀ : Space) (δ : ℝ) (f : V.region.Front → V.region.Front),
      0 < δ ∧ IsIsotopyEnd (𝓡 3) (P '' O) f ∧ ∀ y ∈ K, ∀ c ∈ Ioo a b,
        p₀ + δ • boxVector y ∈ V.cut (cutRadius fun _ => c) ∧
        f (P y) ∈ (V.region.pages {c})ᶜ ∧ V.region.point x₀ (p₀ + δ • boxVector y) = f (P y) := by
  have hF : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ Space := boxVector.finrank_eq
  obtain ⟨U, hU, a, b, ha, hab, hb, hd⟩ := Region.exists_nhds_disjoint_pages (P 0)
  obtain ⟨c, hc⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
  have hc' := Ioo_subset_Ioo ha hb hc
  obtain ⟨p, hp, hpP⟩ : P 0 ∈ V.region.point x₀ '' V.cut (cutRadius fun _ => c) := by
    rw [image_cut hc']
    exact disjoint_left.1 (hd c hc) (mem_of_mem_nhds hU)
  have hle := cut_le_outside (isCut_cutRadius (V := V) fun _ _ => hc')
  let B : ℂ × ℝ → V.region.Front := fun y => V.region.point x₀ (p + boxVector y)
  have hp0 : p + boxVector 0 = p := by rw [map_zero, add_zero]
  have hB : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ B 0 := by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (fun y => p + boxVector y) 0 :=
      Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun _ =>
        (contDiff_const.add boxVector.toContinuousLinearEquiv.contDiff).contDiffAt)
        (hasFDerivAt_add_boxVector p 0) boxVector.bijective
    exact h1.comp (𝓡 3) V.region.Front
      (Region.isLocalDiffeomorphAt_point (by rw [hp0]; exact hle hp))
  have hPO : IsOpen (P '' O) := Manifold.isOpen_image_of_isLocalDiffeomorphAt hO
    fun z hz => hP.isLocalDiffeomorphAt hF (hOΩ hz)
  obtain ⟨N, hN, hNB⟩ := exists_isIsotopyEnd_eventuallyEq (hP.isLocalDiffeomorphAt hF (hOΩ h0)) hB
    ((congrArg _ hp0).trans hpP) hPo (ho p 0 (by rw [hp0]; exact hle hp)) hPO
    (mem_image_of_mem P h0)
  obtain ⟨C', hC', -⟩ := hN.exists_image C
  have hW : {y | N (P y) = B y ∧ B y ∈ U ∧ p + boxVector y ∈ V.cut (cutRadius fun _ => c)} ∈
      𝓝 (0 : ℂ × ℝ) := by
    have h1 := (hasFDerivAt_add_boxVector p 0).continuousAt
    filter_upwards [hNB, hB.contMDiffAt.continuousAt.preimage_mem_nhds (by
      rwa [show B 0 = P 0 from (congrArg _ hp0).trans hpP]),
      h1.preimage_mem_nhds ((V.cut _).isOpen.mem_nhds (by rwa [hp0]))] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ, F, hF', hFW⟩ :=
    (hP.isIsotopyEnd_comp hN hC').exists_shrinking hF hK hO hs hKO hOΩ hW
  have hNO : (N ∘ P) '' O ⊆ P '' O := by
    rintro _ ⟨y, hy, rfl⟩
    exact hN.mem_iff.2 (mem_image_of_mem P hy)
  refine ⟨a, b, ha, hab, hb, p, δ, F ∘ N, hδ, ((hF'.mono hNO).comp hN).mono (union_self _).subset,
    fun y hy r hr => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hFW y hy
  have e : V.region.point x₀ (p + δ • boxVector y) = F (N (P y)) := by
    rw [← map_smul]
    exact (h1.trans h2).symm
  have hdU : ∀ r ∈ Ioo a b, V.region.point x₀ (p + δ • boxVector y) ∉ V.region.pages {r} :=
    fun r hr => by
      rw [← map_smul]
      exact disjoint_left.1 (hd r hr) h3
  exact ⟨mem_cut_of_mem_cut hc hr ha hb (by rwa [← map_smul]) hdU,
    fun h => hdU r hr (by rwa [e]), e⟩

end OneHandlebody

end RelativeHandlebody

end FurtherNotions

end
