/-
The gradings of a diagram with a tube.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeDomain

/-!
# The gradings of a diagram with a tube

The circles of a pointed diagram stay when a tube joins a basepoint and a further point.  So the
generators stay, and a domain on the surface with the tube is a domain on the old surface with equal
multiplicities at the two ends of the tube.  Its Maslov index falls by twice this number, so the
differences of the gradings stay.

## Main definitions

* `FurtherNotions.KnotFloer.IsBigraded D z M A`: the functions `M` and `A` are a Maslov grading and an
  Alexander grading for the basepoints and the further points `z`.

## Main results

* `FurtherNotions.KnotFloer.IsTube.isBigraded`: the diagram with a tube has the same gradings.
* `FurtherNotions.KnotFloer.IsTubedChain.exists_isBigraded`: the same for any number of tubes.
-/

open Set Metric Filter Function Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

open FloerAnalysis

/-- Any two generators of the diagram `D` are joined by a class, and the functions `M` and `A` are a
Maslov grading and an Alexander grading for the basepoints and the further points `z`. -/
structure IsBigraded (D : PointedDiagram) (z : Set D.Surface) (M A : D.Generator → ℤ) : Prop where
  joined : ∀ x y : D.Generator, Nonempty (WhitneyClass (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y)
  eq_sub : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y) (μ : ℤ)
      (P : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ P →
    M x - M y = μ - 2 * ∑ i, P (D.w i) ∧ A x - A y = (∑ᶠ p ∈ z, P p) - ∑ i, P (D.w i)

variable {D E : PointedDiagram} {f : OpenPartialHomeomorph D.Surface E.Surface}
  {b : Bool → ℂ → D.Surface} {ν : ℝ × Circle → E.Surface} {z : Set D.Surface}

/-- Generators joined by a class stay so when a tube joins a basepoint and a further point: a
periodic domain makes the multiplicities at the two ends equal. -/
private theorem IsTube.nonempty_whitneyClass (hf : IsTube f b ν) (h : IsCarried f) {m : Fin D.k}
    (hm : D.w m = b true 0) (hws : range D.w \ {b true 0} ⊆ f.source)
    (hEw : range E.w = f '' (range D.w \ {b true 0})) {x y : D.Generator} {x' y' : E.Generator}
    (hx : IsImage f x x') (hy : IsImage f y y')
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
    Nonempty (WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x'.1 y'.1) := by
  obtain ⟨P, hP⟩ := exists_isDomain φ
  have hC := hf.notMem_component h hm hws hEw
  have hmC := (D.w_mem_lowerComponent_iff m m).2 rfl
  have hχ := eventually_indicator_component D (D.w m)
  set C := connectedComponentIn (circleSet D.lower)ᶜ (D.w m)
  set n := P (b false 0) - P (b true 0) with hn
  have hQ : ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ q in 𝓝 p,
      P q + n * C.indicator (fun _ => 1) q = P p + n * C.indicator (fun _ => 1) p := fun p hp => by
    filter_upwards [BP.eventually_domain_eq D hP p hp, hχ p fun h => hp (Or.inl h)] with q h1 h2
    rw [h1, h2]
  obtain ⟨Q, hQf, -, hQ'⟩ := exists_carried f ((BP.PairData.isClosed_circleSet D).1.union
    (BP.PairData.isClosed_circleSet D).2) (union_subset h.lower.subset_source h.upper.subset_source)
    hQ (c := P (b false 0)) (hf.eq_of_notMem_source fun c => by
      cases c
      · rw [indicator_of_notMem hC, mul_zero, add_zero]
      · rw [indicator_of_mem (hm ▸ hmC : b true 0 ∈ C), mul_one, hn, add_sub_cancel])
  rw [image_union, ← h.lower.circleSet_eq, ← h.upper.circleSet_eq] at hQ'
  obtain ⟨φ', -⟩ := Link.exists_class_of_hasCorners x' y' hQ'
    (h.hasCorners hQ hQf hx hy fun q hq => by
      obtain ⟨Ψ, hΨ, hax, halt⟩ := hP.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper
        D.crosses q hq
      refine ⟨Ψ, hΨ, hax, ?_⟩
      have h0 := DomainBoundary.alternatingSum_eq_zero (O := ∅) (g := C.indicator fun _ => 1)
        (isPeriodicDomain_of_forall_lower_component (fun x _ y hy =>
          indicator_connectedComponentIn_eq (by rwa [compl_eq_univ_sdiff])) (by simp)) hq
        (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)
      simp only [CornerChart.alternatingSum] at halt h0 ⊢
      rw [← halt]
      linear_combination n * h0)
  exact ⟨φ'⟩

/-- A domain on a surface with a tube is one on the old surface with one multiplicity at the two
ends of the tube. -/
private theorem IsTube.exists_isDomain (hf : IsTube f b ν) (h : IsCarried f) (hk : 2 ≤ D.k)
    {x y : D.Generator} {x' y' : E.Generator} (hx : IsImage f x x') (hy : IsImage f y y')
    {φ' : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x'.1 y'.1}
    {P' : E.Surface → ℤ} (hP' : IsDomain (range ∘ E.lower) (range ∘ E.upper) φ' P') :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (P : D.Surface → ℤ) (c : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ P ∧
      (∀ p ∈ f.source, P' (f p) = P p) ∧ (∀ p ∉ f.source, P p = c) ∧ ∀ p ∉ f.target, P' p = c := by
  have hg' := BP.eventually_domain_eq E hP'
  obtain ⟨P, c, hg, hPP, hc, hc'⟩ := hf.exists_pull h hg'
  obtain ⟨φ, ε, hφ, hε⟩ := Link.exists_class_of_hasCorners x y hg
    (h.symm.hasCorners hg' (fun q hq => by rw [← hPP _ (f.map_target hq), f.right_inv hq])
      (h.isImage_symm hx) (h.isImage_symm hy)
      (hP'.hasCorners E.isCurveFamily_lower E.isCurveFamily_upper E.crosses))
  obtain rfl := hε (by
    have := D.d_add_one
    omega)
  exact ⟨φ, P, c, hφ.congr fun p _ => sub_zero (P p), hPP, hc, hc'⟩

/-- The sum over the images of all points but one of a finite set. -/
private theorem finsum_image_sdiff {X Y : Type*} {f : X → Y} {W : Set X} (hW : W.Finite) {a : X}
    (ha : a ∈ W) (hf : InjOn f (W \ {a})) {g : X → ℤ} {g' : Y → ℤ}
    (h : ∀ x ∈ W \ {a}, g' (f x) = g x) :
    ∑ᶠ y ∈ f '' (W \ {a}), g' y = (∑ᶠ x ∈ W, g x) - g a := by
  have h1 := finsum_mem_insert g (a := a) (s := W \ {a}) (fun h => h.2 rfl)
    (hW.subset sdiff_subset)
  rw [insert_sdiff_singleton, insert_eq_of_mem ha] at h1
  rw [finsum_mem_image hf, finsum_mem_congr rfl h, h1, add_sub_cancel_left]

/-- The sum over the basepoints. -/
private theorem finsum_range_w (D : PointedDiagram) (P : D.Surface → ℤ) :
    ∑ᶠ p ∈ range D.w, P p = ∑ i, P (D.w i) := by
  rw [finsum_mem_range D.w_injective, finsum_eq_sum_of_fintype]

/-- **The gradings stay** when a tube joins a basepoint and a further point. -/
theorem IsTube.isBigraded (hf : IsTube f b ν) (h : IsCarried f) (hw : b true 0 ∈ range D.w)
    (hz : b false 0 ∈ z) (hzfin : z.Finite) (hwz : Disjoint (range D.w) z)
    (hEw : range E.w = f '' (range D.w \ {b true 0})) {e : D.Generator ≃ E.Generator}
    (he : ∀ x, IsImage f x (e x)) {M A : D.Generator → ℤ} (hM : IsBigraded D z M A) :
    IsBigraded E (f '' (z \ {b false 0})) (M ∘ e.symm) (A ∘ e.symm) := by
  obtain ⟨hws, hzs⟩ := hf.sdiff_subset_source hw hz hwz
  have hfeet : ∀ c, b c 0 ∉ f.source := fun c => by
    rw [hf.source_eq]
    exact fun hn => hn ⟨c, rfl⟩
  have hk := k_add_one_of_range_eq hw hws hEw
  have hgen : E.genus = D.genus + 1 := by
    obtain ⟨σ, -⟩ := h.lower.exists_equiv D.lower_disjoint E.lower_disjoint
    have := Fin.equiv_iff_eq.1 ⟨σ⟩
    have := D.d_add_one
    have := E.d_add_one
    omega
  have he' : ∀ x', IsImage f (e.symm x') x' := fun x' => by simpa using he (e.symm x')
  refine ⟨fun x' y' => ?_, fun x' y' φ' μ' P' hμ' hP' => ?_⟩
  · obtain ⟨m, hm⟩ := hw
    exact hf.nonempty_whitneyClass h hm hws hEw (he' x') (he' y')
      (hM.joined (e.symm x') (e.symm y')).some
  · obtain ⟨φ, P, c, hP, hPP, hc, hc'⟩ := hf.exists_isDomain h
      (by have := DomainDetermines.one_le_k E; omega) (he' x') (he' y') hP'
    obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses φ).exists
    have hidx := h.isMaslovIndex_eq (he' x') (he' y') hμ hμ' hP hP' hPP hc hc'
    obtain ⟨h1, h2⟩ := hM.eq_sub _ _ φ μ P hμ hP
    rw [← finsum_range_w, hEw, finsum_image_sdiff (finite_range _) hw (f.injOn.mono hws)
        fun x hx => hPP x (hws hx), finsum_range_w, finsum_image_sdiff hzfin hz (f.injOn.mono hzs)
        fun x hx => hPP x (hzs hx), hc _ (hfeet true), hc _ (hfeet false), comp_apply, comp_apply,
      comp_apply, comp_apply, h1, h2]
    rw [hgen] at hidx
    push_cast at hidx
    constructor <;> linarith

/-- **The gradings stay** in a diagram with a tube. -/
theorem IsTubed.exists_isBigraded {y : Set E.Surface} (h : IsTubed D z E y) (hz : z.Finite)
    (hwz : Disjoint (range D.w) z) :
    ∃ e : D.Generator ≃ E.Generator, ∀ M A,
      IsBigraded D z M A → IsBigraded E y (M ∘ e.symm) (A ∘ e.symm) := by
  obtain ⟨f, b, ν, hf, hw, hb, hoff, hlo, hup, hEw, rfl⟩ := h
  have hc : IsCarried f := hf.isCarried (fun c hn => disjoint_left.1 (hoff c)
    ⟨0, mem_ball_self one_pos, rfl⟩ (Or.inl hn)) hlo hup
  obtain ⟨e, he⟩ := hc.exists_equiv
  exact ⟨e, fun M A => hf.isBigraded hc hw hb hz hwz hEw he⟩

/-- **The gradings stay** in a diagram with any number of tubes. -/
theorem IsTubedChain.exists_isBigraded {P Q : (D : PointedDiagram) × Set D.Surface}
    (h : IsTubedChain P Q) (hz : P.2.Finite) (hwz : Disjoint (range P.1.w) P.2) :
    (Q.2.Finite ∧ Disjoint (range Q.1.w) Q.2) ∧ ∃ e : P.1.Generator ≃ Q.1.Generator, ∀ M A,
      IsBigraded P.1 P.2 M A → IsBigraded Q.1 Q.2 (M ∘ e.symm) (A ∘ e.symm) := by
  induction h with
  | refl => exact ⟨⟨hz, hwz⟩, Equiv.refl _, fun M A hM => hM⟩
  | tail _ h ih =>
    obtain ⟨⟨hz', hwz'⟩, e, he⟩ := ih
    obtain ⟨e', he'⟩ := h.exists_isBigraded hz' hwz'
    exact ⟨h.finite_and_disjoint hz' hwz', e.trans e', fun M A hM => he' _ _ (he M A hM)⟩

end FurtherNotions.KnotFloer
