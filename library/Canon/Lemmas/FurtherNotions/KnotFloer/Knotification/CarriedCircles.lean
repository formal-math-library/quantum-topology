/-
Circles carried to another surface.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.Stab.CrossFunction
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# Circles carried to another surface

A partial diffeomorphism between the surfaces of two diagrams may carry the circles of one to those
of the other.  Then the two diagrams have the same generators, and functions on the regions that
agree near the circles have the same corners and the same point measures.

## Main definitions

* `FurtherNotions.KnotFloer.IsCarriedFamily f γ γ'`: the curves `γ'` are the images of the curves `γ`.
* `FurtherNotions.KnotFloer.IsCarried f`: the circles of a diagram are the images of those of another
  one under the partial diffeomorphism `f`.
* `FurtherNotions.KnotFloer.IsImage f x x'`: the generator `x'` is the image of `x`.

## Main results

* `FurtherNotions.KnotFloer.IsCarried.exists_equiv`: the generators correspond.
* `FurtherNotions.KnotFloer.IsCarried.hasCorners`: functions on the regions keep their corners.
* `FurtherNotions.KnotFloer.IsCarried.pointMeasure_eq`: they keep their point measures.
-/

open Set Metric Filter Function Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

open FloerAnalysis

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {f : OpenPartialHomeomorph S S'}
  {n m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S'}

/-- The curves `γ'` are the images under `f` of the curves `γ` in its source, in any order and any
parametrisation. -/
structure IsCarriedFamily (f : OpenPartialHomeomorph S S') (γ : Fin n → Circle → S)
    (γ' : Fin m → Circle → S') : Prop where
  mem_source : ∀ i u, γ i u ∈ f.source
  range_eq : (range fun j => range (γ' j)) = range fun i => range (f ∘ γ i)

/-- The curves are the images of their images. -/
theorem IsCarriedFamily.symm (h : IsCarriedFamily f γ γ') : IsCarriedFamily f.symm γ' γ where
  mem_source j u := by
    obtain ⟨i, hi⟩ := h.range_eq.le (mem_range_self j)
    obtain ⟨v, hv⟩ := hi.ge (mem_range_self u)
    exact hv ▸ f.map_source (h.mem_source i v)
  range_eq := by
    have key : ∀ i j, range (f ∘ γ i) = range (γ' j) → range (γ i) = range (f.symm ∘ γ' j) := by
      intro i j hij
      rw [range_comp f.symm, ← hij, ← range_comp]
      exact congrArg range (funext fun u => (f.left_inv (h.mem_source i u)).symm)
    ext s
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := h.range_eq.ge (mem_range_self i)
      exact ⟨j, (key i j hj.symm).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := h.range_eq.le (mem_range_self j)
      exact ⟨i, key i j hi⟩

/-- The points of the images are the images of the points. -/
theorem IsCarriedFamily.circleSet_eq (h : IsCarriedFamily f γ γ') :
    circleSet γ' = f '' circleSet γ := by
  rw [circleSet, circleSet, ← sUnion_range, h.range_eq, sUnion_range, image_iUnion]
  exact iUnion_congr fun i => range_comp _ _

/-- The points of the curves lie in the source. -/
theorem IsCarriedFamily.subset_source (h : IsCarriedFamily f γ γ') : circleSet γ ⊆ f.source :=
  iUnion_subset fun i => range_subset_iff.2 (h.mem_source i)

/-- A point of the source lies on a curve exactly when its image does. -/
theorem IsCarriedFamily.mem_iff (h : IsCarriedFamily f γ γ') {x : S} (hx : x ∈ f.source) :
    x ∈ circleSet γ ↔ f x ∈ circleSet γ' := by
  rw [h.circleSet_eq]
  refine ⟨mem_image_of_mem f, ?_⟩
  rintro ⟨y, hy, e⟩
  exact f.injOn (h.subset_source hy) hx e ▸ hy

omit [TopologicalSpace S] in
/-- Disjoint curves are distinct. -/
private theorem injective_range (h : Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i'))) :
    Injective fun i => range (γ i) := fun i i' he => by_contra fun hne =>
  (range_nonempty _).ne_empty (disjoint_self.1 (by simpa only [he] using h hne))

/-- Disjoint curves and their images correspond. -/
theorem IsCarriedFamily.exists_equiv (h : IsCarriedFamily f γ γ')
    (hγ : Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i')))
    (hγ' : Pairwise fun j j' => Disjoint (range (γ' j)) (range (γ' j'))) :
    ∃ σ : Fin n ≃ Fin m, ∀ i, range (γ' (σ i)) = f '' range (γ i) := by
  choose σ hσ using fun i => h.range_eq.ge (mem_range_self i)
  have hσ' : ∀ i, range (γ' (σ i)) = f '' range (γ i) := fun i => (hσ i).trans (range_comp _ _)
  refine ⟨Equiv.ofBijective σ ⟨fun i i' he => injective_range hγ ?_, fun j => ?_⟩, hσ'⟩
  · have h1 := (hσ' i).symm.trans ((congrArg (fun j => range (γ' j)) he).trans (hσ' i'))
    exact (f.injOn.image_eq_image_iff (range_subset_iff.2 (h.mem_source i))
      (range_subset_iff.2 (h.mem_source i'))).1 h1
  · obtain ⟨i, hi⟩ := h.range_eq.le (mem_range_self j)
    exact ⟨i, injective_range hγ' ((hσ i).trans hi)⟩

/-- A tuple on disjoint curves is carried to one on their images. -/
theorem IsCarriedFamily.exists_mem_torus (h : IsCarriedFamily f γ γ')
    (hγ : Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i')))
    (hγ' : Pairwise fun j j' => Disjoint (range (γ' j)) (range (γ' j')))
    {x : SymmetricProductSpace S n} (hx : x ∈ torus (range ∘ γ)) :
    ∃ x' ∈ torus (range ∘ γ'),
      SymmetricProductSpace.points x' = (SymmetricProductSpace.points x).map f := by
  obtain ⟨σ, hσ⟩ := h.exists_equiv hγ hγ'
  obtain ⟨P, hP, rfl⟩ := hx
  refine ⟨_, ⟨fun j => f (P (σ.symm j)), fun j => ?_, rfl⟩, ?_⟩
  · have h1 := (hσ (σ.symm j)).ge (mem_image_of_mem f (hP (σ.symm j)))
    rwa [σ.apply_symm_apply] at h1
  · rw [SymmetricProductSpace.points_mk, SymmetricProductSpace.points_mk, ← Fin.univ_val_map,
      ← Fin.univ_val_map, Multiset.map_map, ← Finset.map_univ_equiv σ, Finset.map_val,
      Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => by simp

/-- A straightening chart with a small domain is carried to one by a smooth partial homeomorphism
that preserves orientation. -/
theorem isStraightening_symm_trans {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    {f : OpenPartialHomeomorph S S'} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source)
    (hfs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target)
    (ho : IsOrientationPreservingOn f f.source) {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening ⊤ p Ψ) (hs : Ψ.source ⊆ f.source)
    (hc : Ψ.source ⊆ f ⁻¹' (chartAt ℂ (f p)).source) :
    IsStraightening ⊤ (f p) (f.symm ≫ₕ Ψ) := by
  have hm : MapsTo Ψ.symm (ball 0 1) Ψ.source := fun z hz => Ψ.map_target (hΨ.target_eq ▸ hz)
  have hS : (f.symm ≫ₕ Ψ).source = f.target ∩ f.symm ⁻¹' Ψ.source := rfl
  have hsrc : f.target ∩ f.symm ⁻¹' Ψ.source ⊆ (chartAt ℂ (f p)).source := fun y hy =>
    f.right_inv hy.1 ▸ hc hy.2
  have hsymm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ.symm (ball 0 1) :=
    hΨ.target_eq ▸ hΨ.contMDiffOn_symm
  have hp := hΨ.mem_source
  refine ⟨?_, ?_, ?_, hsrc, ?_, ?_, fun w hw => ?_⟩
  · rw [OpenPartialHomeomorph.trans_target, hΨ.target_eq]
    exact inter_eq_left.2 fun z hz => hs (hm hz)
  · rw [hS]
    exact ⟨f.map_source (hs hp), by rwa [mem_preimage, f.left_inv (hs hp)]⟩
  · exact (congrArg Ψ (f.left_inv (hs hΨ.mem_source))).trans hΨ.map_self
  · exact contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := f p)).comp
      (hf.comp hsymm fun z hz => hs (hm hz)) fun z hz => hc (hm hz))
  · refine contMDiffOn_iff_contDiffOn.1 ((hΨ.contMDiffOn.comp (hfs.mono inter_subset_left)
      fun y hy => hy.2).comp
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := f p)).mono ?_) ?_)
    · exact (image_mono hsrc).trans (chartAt ℂ (f p)).image_source_subset
    · rintro _ ⟨y, hy, rfl⟩
      rwa [mem_preimage, (chartAt ℂ (f p)).left_inv (hsrc hy)]
  · have hw' : w ∈ Ψ.target := hΨ.target_eq ▸ hw
    have hz := hm hw
    have hΨd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm w :=
      (hΨ.contMDiffOn_symm.contMDiffAt (Ψ.open_target.mem_nhds hw')).mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Ψ.symm w) :=
      (hf.contMDiffAt (f.open_source.mem_nhds (hs hz))).mdifferentiableAt (by simp)
    have h1 := det_mfderiv_pos_of_leftInverse (g := Ψ.symm) (f := Ψ) (x := Ψ.symm w)
      (by rwa [Ψ.right_inv hw']) ((hΨ.contMDiffOn.contMDiffAt
        (Ψ.open_source.mem_nhds hz)).mdifferentiableAt (by simp))
      (eventually_of_mem (Ψ.open_source.mem_nhds hz) fun y hy => Ψ.left_inv hy)
      (hΨ.det_mfderiv_pos hz)
    rw [Ψ.right_inv hw'] at h1
    rw [← mfderiv_eq_fderiv]
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (f p) ∘ (f ∘ Ψ.symm)) w : ℂ →L[ℝ] ℂ).det
    rw [det_mfderiv_comp (f := f ∘ Ψ.symm) (x := w)
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (hc hz)) (hfd.comp w hΨd),
      det_mfderiv_comp hfd hΨd]
    exact mul_pos (det_mfderiv_chartAt_pos (hc hz)) (mul_pos (ho _ (hs hz)) h1)

variable {D E : PointedDiagram} {f : OpenPartialHomeomorph D.Surface E.Surface}

/-- The partial homeomorphism `f` is smooth both ways, preserves orientation and carries the circles
of `D` to those of `E`. -/
structure IsCarried (f : OpenPartialHomeomorph D.Surface E.Surface) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target
  isOrientationPreservingOn : IsOrientationPreservingOn f f.source
  lower : IsCarriedFamily f D.lower E.lower
  upper : IsCarriedFamily f D.upper E.upper

/-- The map `f` carries the points of the generator `x` to those of `x'`. -/
def IsImage (f : D.Surface → E.Surface) (x : D.Generator) (x' : E.Generator) : Prop :=
  SymmetricProductSpace.points (x' : SymmetricProductSpace E.Surface E.d) =
    (SymmetricProductSpace.points (x : SymmetricProductSpace D.Surface D.d)).map f

namespace IsCarried

/-- The inverse carries the circles back. -/
theorem symm (h : IsCarried f) : IsCarried f.symm where
  contMDiffOn := h.contMDiffOn_symm
  contMDiffOn_symm := h.contMDiffOn
  isOrientationPreservingOn y hy := by
    have hx := f.map_target hy
    have hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm (f (f.symm y)) := by
      rw [f.right_inv hy]
      exact (h.contMDiffOn_symm.contMDiffAt (f.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    have h1 := det_mfderiv_pos_of_leftInverse hg
      ((h.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
      (eventually_of_mem (f.open_source.mem_nhds hx) fun z hz => f.left_inv hz)
      (h.isOrientationPreservingOn _ hx)
    rwa [f.right_inv hy] at h1
  lower := h.lower.symm
  upper := h.upper.symm

/-- Each generator is carried to a generator. -/
theorem exists_isImage (h : IsCarried f) (x : D.Generator) :
    ∃ x' : E.Generator, IsImage f x x' := by
  obtain ⟨x', hx', he⟩ := h.lower.exists_mem_torus D.lower_disjoint E.lower_disjoint x.2.1
  obtain ⟨y', hy', he'⟩ := h.upper.exists_mem_torus D.upper_disjoint E.upper_disjoint x.2.2
  exact ⟨⟨x', hx', SymmetricProductSpace.ext (he'.trans he.symm) ▸ hy'⟩, he⟩

/-- The points of a generator lie in the source. -/
theorem mem_source (h : IsCarried f) {x : D.Generator} {p : D.Surface}
    (hp : p ∈ SymmetricProductSpace.points (x : SymmetricProductSpace D.Surface D.d)) :
    p ∈ f.source := by
  exact h.lower.subset_source ((BP.isCrossing_iff D).1 (D.isCrossing_of_mem_points x hp)).1

/-- The inverse carries the image of a generator back to it. -/
theorem isImage_symm (h : IsCarried f) {x : D.Generator} {x' : E.Generator} (hx : IsImage f x x') :
    IsImage f.symm x' x := by
  rw [IsImage, hx, Multiset.map_map]
  exact ((Multiset.map_congr rfl fun p hp => f.left_inv (h.mem_source hp)).trans
    (Multiset.map_id' _)).symm

/-- **The generators stay.** -/
theorem exists_equiv (h : IsCarried f) :
    ∃ e : D.Generator ≃ E.Generator, ∀ x, IsImage f x (e x) := by
  choose e he using h.exists_isImage
  refine ⟨Equiv.ofBijective e ⟨fun x y hxy => ?_, fun y => ?_⟩, he⟩
  · have h1 := h.isImage_symm (he x)
    exact Subtype.ext (SymmetricProductSpace.ext (h1.trans (hxy ▸ h.isImage_symm (he y)).symm))
  · obtain ⟨x, hx⟩ := h.symm.exists_isImage y
    exact ⟨x, Subtype.ext (SymmetricProductSpace.ext ((he x).trans (h.symm.isImage_symm hx).symm))⟩

/-- At a common point of the circles there is a positive chart in which the circles are the axes,
and it is carried to such a chart at the image. -/
theorem exists_isStraightening (h : IsCarried f) {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) :
    ∃ Ψ : OpenPartialHomeomorph D.Surface ℂ, Ψ.source ⊆ f.source ∧ IsStraightening ⊤ p Ψ ∧
      IsStraightening ⊤ (f p) (f.symm ≫ₕ Ψ) ∧
      (∀ z ∈ Ψ.source, (z ∈ circleSet D.lower ↔ (Ψ z).im = 0) ∧
        (z ∈ circleSet D.upper ↔ (Ψ z).re = 0)) ∧
      ∀ z ∈ (f.symm ≫ₕ Ψ).source, (z ∈ circleSet E.lower ↔ ((f.symm ≫ₕ Ψ) z).im = 0) ∧
        (z ∈ circleSet E.upper ↔ ((f.symm ≫ₕ Ψ) z).re = 0) := by
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp.1
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨j, v, hjv⟩ := mem_iUnion.1 hp.2
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
  have hs := h.lower.mem_source i (Circle.exp θ)
  obtain ⟨-, -, Ψ, -, -, -, -, hΨ, hsub, -, -, hax⟩ := exists_straightening_crossing
    (n := ⊤) (by simp) D.isCurveFamily_lower D.isCurveFamily_upper D.crosses D.contMDiff_lower
    D.contMDiff_upper hjv.symm (Filter.inter_mem (f.open_source.mem_nhds hs)
      ((f.continuousAt hs).preimage_mem_nhds
        ((chartAt ℂ _).open_source.mem_nhds (mem_chart_source ℂ _))))
  refine ⟨Ψ, fun z hz => (hsub hz).1, hΨ, isStraightening_symm_trans h.contMDiffOn
    h.contMDiffOn_symm h.isOrientationPreservingOn hΨ (fun z hz => (hsub hz).1)
    fun z hz => (hsub hz).2, hax, fun z hz => ?_⟩
  have hz' : z ∈ f.target ∧ f.symm z ∈ Ψ.source := hz
  have h1 := hax _ hz'.2
  have h2 := h.symm.lower.mem_iff hz'.1
  have h3 := h.symm.upper.mem_iff hz'.1
  exact ⟨h2.trans h1.1, h3.trans h1.2⟩

/-- The values in the quarters of a carried chart. -/
private theorem quadrantPoint_carried {Ψ : OpenPartialHomeomorph D.Surface ℂ}
    (ht : Ψ.target = ball 0 1) (hs : Ψ.source ⊆ f.source) {g : D.Surface → ℤ} {g' : E.Surface → ℤ}
    (hgg' : ∀ x ∈ f.source, g' (f x) = g x) (j : ZMod 4) :
    g' (quadrantPoint (CornerChart.onUniv (f.symm ≫ₕ Ψ)) j) =
      g (quadrantPoint (CornerChart.onUniv Ψ) j) :=
  hgg' _ (hs (Ψ.map_target (ht ▸ Manifold3.sector_subset_ball j (CornerChart.middle_mem_sector j))))

/-- **The corners stay**: a function that agrees with one on the regions near the circles has the
corners of the images. -/
theorem hasCorners (h : IsCarried f) {g : D.Surface → ℤ} {g' : E.Surface → ℤ}
    (hg : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x, g y = g x)
    (hgg' : ∀ x ∈ f.source, g' (f x) = g x) {x y : D.Generator} {x' y' : E.Generator}
    (hx : IsImage f x x') (hy : IsImage f y y')
    (hK : DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper) g x.1 y.1) :
    DomainBoundary.HasCorners (circleSet E.lower) (circleSet E.upper) g' x'.1 y'.1 := by
  classical
  intro p' hp'
  have hp't := h.symm.lower.subset_source hp'.1
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ f.source, f p = p' := ⟨_, f.map_target hp't, f.right_inv hp't⟩
  have hpm : p ∈ circleSet D.lower ∩ circleSet D.upper :=
    ⟨(h.lower.mem_iff hp).2 hp'.1, (h.upper.mem_iff hp).2 hp'.2⟩
  obtain ⟨Ψ, hs, hΨ, hΨ', hax, hax'⟩ := h.exists_isStraightening hpm
  refine ⟨f.symm ≫ₕ Ψ, ?_, hax', ?_⟩
  · exact ⟨hΨ'.1, hΨ'.2, hΨ'.3, hΨ'.4, hΨ'.5.of_le (by simp), hΨ'.6.of_le (by simp), hΨ'.7⟩
  · have h1 := hK.alternatingSum_eq (BP.eq_on_regions hg) hpm (by simp) hΨ hax
    have hc : ∀ (z : D.Generator) (z' : E.Generator), IsImage f z z' →
        (SymmetricProductSpace.points z'.1).count (f p) =
          (SymmetricProductSpace.points z.1).count p := fun z z' hz => by
      rw [hz, Multiset.count_map, Multiset.count_eq_card_filter_eq]
      exact congrArg _ (Multiset.filter_congr fun a ha =>
        ⟨fun e => f.injOn hp (h.mem_source ha) e, congrArg f⟩)
    rw [hc x x' hx, hc y y' hy, ← h1]
    simp only [CornerChart.alternatingSum, quadrantPoint_carried hΨ.target_eq hs hgg']

/-- **The point measures stay**, for functions on the regions that agree near the circles. -/
theorem pointMeasure_eq (h : IsCarried f) {g : D.Surface → ℤ} {g' : E.Surface → ℤ}
    (hg : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x, g y = g x)
    (hg' : ∀ x ∉ circleSet E.lower ∪ circleSet E.upper, ∀ᶠ y in 𝓝 x, g' y = g' x)
    (hgg' : ∀ x ∈ f.source, g' (f x) = g x) {x : D.Generator} {x' : E.Generator}
    (hx : IsImage f x x') :
    pointMeasure (range ∘ E.lower) (range ∘ E.upper) g' x'.1 =
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) g x.1 := by
  rw [pointMeasure, hx, Multiset.map_map, pointMeasure]
  refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
  have hpm := (BP.isCrossing_iff D).1 (D.isCrossing_of_mem_points x hp)
  obtain ⟨Ψ, hs, hΨ, hΨ', hax, hax'⟩ := h.exists_isStraightening hpm
  rw [comp_apply, BP.pointMeasureAt_eq_of_chart (a := range ∘ E.lower) (b := range ∘ E.upper)
      (BP.eq_on_regions hg') (CornerChart.isCrossingChart_onUniv hΨ'.target_eq hΨ'.mem_source
        hΨ'.map_self hax'),
    BP.pointMeasureAt_eq_of_chart (a := range ∘ D.lower) (b := range ∘ D.upper)
      (BP.eq_on_regions hg) (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source
        hΨ.map_self hax)]
  simp only [quadrantPoint_carried hΨ.target_eq hs hgg']

end IsCarried

end FurtherNotions.KnotFloer
