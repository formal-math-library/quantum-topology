/-
Continuous families of smooth maps.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Continuous families of smooth maps

A family of smooth maps depends continuously on its parameter in the smooth compact-open topology
when the maps and all their derivatives depend continuously on the parameter and the point.

## Main definitions

* `FurtherNotions.SmoothFamilies.JetContinuousAt`: families of maps between vector spaces.
* `FurtherNotions.SmoothFamilies.ContinuousJets`: families of maps from the plane to a surface.

## Main results

* `FurtherNotions.SmoothFamilies.contDiffAt_iteratedFDeriv`: the derivatives of the members of a smooth
  family depend smoothly on the parameter and the point.
* `FurtherNotions.SmoothFamilies.JetContinuousAt.comp`: composition of families.
* `FurtherNotions.SmoothFamilies.ContinuousJets.of_charts`: one chart around each point is enough.
* `FurtherNotions.SmoothFamilies.ContinuousJets.isOpen_setOf_norm_sub_lt`: the members that are near a
  map on a compact set have parameters in an open set.
-/

open Set Filter
open scoped ContDiff Manifold Topology

namespace FurtherNotions.SmoothFamilies

variable {X : Type*} [TopologicalSpace X] {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The derivatives of the members of a smooth family depend smoothly on the parameter and the
point. -/
theorem contDiffAt_iteratedFDeriv {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} {z : E × F}
    (hf : ContDiffAt ℝ ∞ (fun z : E × F => f z.1 z.2) z) (m : ℕ) :
    ContDiffAt ℝ ∞ (fun z : E × F => iteratedFDeriv ℝ m (f z.1) z.2) z := by
  induction m with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ F G).symm.contDiff.contDiffAt.comp z hf
  | succ m ih =>
    have h : ContDiffAt ℝ ∞ (fun z : E × F => fderiv ℝ (iteratedFDeriv ℝ m (f z.1)) z.2) z := by
      refine ContDiffAt.fderiv (n := ∞) (f := fun z : E × F => iteratedFDeriv ℝ m (f z.1))
        (g := Prod.snd) ?_ contDiffAt_snd (by simp)
      exact ContDiffAt.comp (g := fun z : E × F => iteratedFDeriv ℝ m (f z.1) z.2)
        (f := fun w : (E × F) × F => (w.1.1, w.2)) (z, z.2) ih
        ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) =>
      F) G).symm.contDiff.contDiffAt.comp z h

/-- Near the point `p`, the maps `f x` are smooth and depend continuously on the parameter `x`, with
all their derivatives. -/
def JetContinuousAt (f : X → V → W) (x : X) (p : V) : Prop :=
  ∀ n : ℕ, (∀ᶠ z : X × V in 𝓝 (x, p), ContDiffAt ℝ n (f z.1) z.2) ∧
    ContinuousAt (fun z : X × V => iteratedFDeriv ℝ n (f z.1) z.2) (x, p)

namespace JetContinuousAt

variable {f g : X → V → W} {x : X} {p : V}

/-- The values depend continuously on the parameter and the point. -/
theorem continuousAt (h : JetContinuousAt f x p) :
    ContinuousAt (fun z : X × V => f z.1 z.2) (x, p) :=
  (continuousMultilinearCurryFin0 ℝ V W).continuous.continuousAt.comp (h 0).2

/-- The differentials depend continuously on the parameter and the point. -/
theorem continuousAt_fderiv (h : JetContinuousAt f x p) :
    ContinuousAt (fun z : X × V => fderiv ℝ (f z.1) z.2) (x, p) := by
  have h1 := (continuousMultilinearCurryFin1 ℝ V W).continuous.continuousAt.comp (h 1).2
  refine h1.congr (Eventually.of_forall fun z => ?_)
  ext v
  simp [iteratedFDeriv_one_apply]

/-- Composition of two families. -/
theorem comp {h : X → W → Z} (hh : JetContinuousAt h x (f x p)) (hf : JetContinuousAt f x p) :
    JetContinuousAt (fun x => h x ∘ f x) x p := fun n => by
  have hc : ContinuousAt (fun z : X × V => (z.1, f z.1 z.2)) (x, p) :=
    continuousAt_fst.prodMk hf.continuousAt
  have hd := (hf n).1.and (hc.eventually (hh n).1)
  refine ⟨hd.mono fun z hz => hz.2.comp z.2 hz.1, ContinuousAt.congr ?_
    (hd.mono fun z hz => (iteratedFDeriv_comp (f := f z.1) hz.2 hz.1 le_rfl).symm)⟩
  refine tendsto_finsetSum _ fun c _ => ?_
  have h1 : ContinuousAt (fun z : X × V => c.compAlongOrderedFinpartitionL ℝ V W Z
      (iteratedFDeriv ℝ c.length (h z.1) (f z.1 z.2))) (x, p) :=
    (c.compAlongOrderedFinpartitionL ℝ V W Z).continuous.continuousAt.comp
      (ContinuousAt.comp (f := fun z : X × V => (z.1, f z.1 z.2))
        (g := fun w : X × W => iteratedFDeriv ℝ c.length (h w.1) w.2) (hh _).2 hc)
  have h2 : ContinuousAt (fun z : X × V => fun i => iteratedFDeriv ℝ (c.partSize i) (f z.1) z.2)
      (x, p) := continuousAt_pi.2 fun i => (hf _).2
  exact h1.eval h2

/-- Another parameter. -/
theorem comp_left {Y : Type*} [TopologicalSpace Y] {u : Y → X} {y : Y}
    (h : JetContinuousAt f (u y) p) (hu : ContinuousAt u y) :
    JetContinuousAt (fun y => f (u y)) y p := fun n =>
  have hc : ContinuousAt (fun z : Y × V => (u z.1, z.2)) (y, p) :=
    (hu.comp continuousAt_fst).prodMk continuousAt_snd
  ⟨hc.eventually (h n).1, ContinuousAt.comp (f := fun z : Y × V => (u z.1, z.2))
    (g := fun z : X × V => iteratedFDeriv ℝ n (f z.1) z.2) (h n).2 hc⟩

/-- Linear combinations of two families. -/
theorem smul_add_smul (hf : JetContinuousAt f x p) (hg : JetContinuousAt g x p) {a b : X → ℝ}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) :
    JetContinuousAt (fun x => a x • f x + b x • g x) x p := fun n => by
  have hd := (hf n).1.and (hg n).1
  refine ⟨hd.mono fun z hz => (hz.1.const_smul _).add (hz.2.const_smul _), ContinuousAt.congr ?_
    (hd.mono fun z hz => ?_ : (fun z : X × V => a z.1 • iteratedFDeriv ℝ n (f z.1) z.2 +
      b z.1 • iteratedFDeriv ℝ n (g z.1) z.2) =ᶠ[𝓝 (x, p)] _)⟩
  · exact ((ha.comp continuousAt_fst).smul (hf n).2).add ((hb.comp continuousAt_fst).smul (hg n).2)
  · exact ((iteratedFDeriv_add_apply (hz.1.const_smul _) (hz.2.const_smul _)).trans (congrArg₂ _
      (iteratedFDeriv_const_smul_apply hz.1) (iteratedFDeriv_const_smul_apply hz.2))).symm

/-- Families that agree near the point. -/
theorem congr (h : JetContinuousAt f x p)
    (he : ∀ᶠ z : X × V in 𝓝 (x, p), f z.1 z.2 = g z.1 z.2) : JetContinuousAt g x p := fun n => by
  have he' : ∀ᶠ z : X × V in 𝓝 (x, p), f z.1 =ᶠ[𝓝 z.2] g z.1 :=
    he.eventually_nhds.mono fun z hz =>
      ((Continuous.prodMk_right z.1).tendsto z.2).eventually hz
  exact ⟨((h n).1.and he').mono fun z hz => hz.1.congr_of_eventuallyEq hz.2.symm,
    (h n).2.congr (he'.mono fun z hz => (EventuallyEq.iteratedFDeriv ℝ hz n).eq_of_nhds)⟩

/-- Smooth families of maps between vector spaces. -/
theorem of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → V → W} {x : E}
    {p : V} (hf : ContDiffAt ℝ ∞ (fun z : E × V => f z.1 z.2) (x, p)) : JetContinuousAt f x p :=
  fun n => ⟨((hf.of_le (mod_cast le_top)).eventually (by simp)).mono fun z hz =>
    ContDiffAt.comp (g := fun z : E × V => f z.1 z.2) z.2 hz
      (contDiffAt_const.prodMk contDiffAt_id), (contDiffAt_iteratedFDeriv hf n).continuousAt⟩

end JetContinuousAt

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The maps `σ x` from the plane to a surface are smooth and depend continuously on the parameter
`x`, with all their derivatives. -/
def ContinuousJets (σ : X → ℝ × ℝ → M) : Prop :=
  Continuous (fun z : X × (ℝ × ℝ) => σ z.1 z.2) ∧ ∀ c ∈ atlas (ℝ × ℝ) M, ∀ x p,
    σ x p ∈ c.source → JetContinuousAt (fun x => c ∘ σ x) x p

namespace ContinuousJets

variable {σ : X → ℝ × ℝ → M}

/-- It is enough to look at one chart around each point. -/
theorem of_charts [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
    (h : ∀ x p, ContinuousAt (fun z : X × (ℝ × ℝ) => σ z.1 z.2) (x, p) ∧
      ∃ c ∈ atlas (ℝ × ℝ) M, σ x p ∈ c.source ∧ JetContinuousAt (fun x => c ∘ σ x) x p) :
    ContinuousJets σ := by
  refine ⟨continuous_iff_continuousAt.2 fun z => (h z.1 z.2).1, fun c' hc' x p hp' => ?_⟩
  obtain ⟨hσ, c, hc, hp, hj⟩ := h x p
  have h1 : ContDiffAt ℝ ∞ (c' ∘ c.symm) (c (σ x p)) := by
    have h2 := (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)
      (IsManifold.subset_maximalAtlas hc') ((c.left_inv hp).symm ▸ hp' :
        c.symm (c (σ x p)) ∈ c'.source)).comp _ (contMDiffAt_symm_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas hc) (c.map_source hp))
    exact h2.contDiffAt
  have h2 : JetContinuousAt (fun _ : ℝ => c' ∘ c.symm) 0 (c (σ x p)) :=
    .of_contDiffAt (ContDiffAt.comp (g := c' ∘ c.symm) (f := Prod.snd) _ h1 contDiffAt_snd)
  refine ((h2.comp_left (u := fun _ : X => (0 : ℝ)) continuousAt_const).comp hj).congr ?_
  filter_upwards [hσ.eventually (c.open_source.mem_nhds hp)] with z hz
  exact congrArg c' (c.left_inv hz)

/-- Smooth families. -/
theorem of_contMDiff [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ : E → ℝ × ℝ → M} (hσ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun z : E × (ℝ × ℝ) => σ z.1 z.2) : ContinuousJets σ := by
  refine ⟨hσ.continuous, fun c hc x p hp => .of_contDiffAt ?_⟩
  have h := (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)
    (IsManifold.subset_maximalAtlas hc) hp).comp (x, p) (hσ (x, p))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffAt

/-- Another parameter. -/
theorem comp_left (h : ContinuousJets σ) {Y : Type*} [TopologicalSpace Y] {u : Y → X}
    (hu : Continuous u) : ContinuousJets fun y => σ (u y) :=
  ⟨h.1.comp ((hu.comp continuous_fst).prodMk continuous_snd), fun c hc y p hp =>
    (h.2 c hc (u y) p hp).comp_left hu.continuousAt⟩

/-- One smooth map. -/
theorem const [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g) : ContinuousJets fun _ : X => g :=
  (of_contMDiff (σ := fun _ : ℝ => g) (hg.comp contMDiff_snd)).comp_left (u := fun _ : X => 0)
    continuous_const

/-- Composition with a family of maps of the plane. -/
theorem comp (h : ContinuousJets σ) {s : X → ℝ × ℝ → ℝ × ℝ} (hs : ∀ x p, JetContinuousAt s x p) :
    ContinuousJets fun x => σ x ∘ s x :=
  ⟨h.1.comp (continuous_fst.prodMk (continuous_iff_continuousAt.2 fun z =>
    (hs z.1 z.2).continuousAt)), fun c hc x p hp => (h.2 c hc x (s x p) hp).comp (hs x p)⟩

/-- The members that are near a map `g` on a compact set `K`, with their derivatives up to the order
`n`, are those with parameters in an open set. -/
theorem isOpen_setOf_norm_sub_lt (h : ContinuousJets σ) {g : ℝ × ℝ → M}
    (hg : ContinuousJets fun _ : X => g) {c : OpenPartialHomeomorph M (ℝ × ℝ)}
    (hc : c ∈ atlas (ℝ × ℝ) M) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hgK : MapsTo g K c.source)
    (n : ℕ) (ε : ℝ) : IsOpen {x | MapsTo (σ x) K c.source ∧ ∀ p ∈ K, ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m (c ∘ σ x) p - iteratedFDeriv ℝ m (c ∘ g) p‖ < ε} := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨hx, hd⟩ => ?_
  let P : X → ℝ × ℝ → Prop := fun x p => σ x p ∈ c.source ∧ ∀ m ∈ Iic n,
    ‖iteratedFDeriv ℝ m (c ∘ σ x) p - iteratedFDeriv ℝ m (c ∘ g) p‖ < ε
  have key : ∀ p ∈ K, ∀ᶠ z : X × (ℝ × ℝ) in 𝓝 (x, p), P z.1 z.2 := fun p hp =>
    (h.1.continuousAt.eventually (c.open_source.mem_nhds (hx hp))).and
      ((eventually_all_finite (finite_Iic n)).2 fun m hm => ((h.2 c hc x p (hx hp) m).2.sub
        (hg.2 c hc x p (hgK hp) m).2).norm.eventually_lt continuousAt_const (hd p hp m hm))
  exact (hK.eventually_forall_of_forall_eventually key).mono fun x' h =>
    ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩

end ContinuousJets

end Surface

end FurtherNotions.SmoothFamilies
