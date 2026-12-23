/-
Periodic domains of a diagram with a tube.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeDomain

/-!
# Periodic domains of a diagram with a tube

Let the periodic domains of a diagram that vanish at the basepoints vanish at the further points
too.  When a tube joins a basepoint and a further point, a periodic domain that vanishes at the
other basepoints has the value zero at the ends of the tube: less a multiple of the component of
the basepoint without the lower circles it vanishes at all basepoints, and the further point is not
in this component.  So the diagram with the tube has the same property, and it is admissible if the
old diagram was.

## Main definitions

* `FurtherNotions.KnotFloer.VanishAt D z`: the periodic domains that vanish at the basepoints vanish at
  the further points `z`.

## Main results

* `FurtherNotions.KnotFloer.IsTubedChain.isAdmissible`: diagrams with tubes are admissible and have this
  property.
-/

open Set Metric Function Manifold3

namespace FurtherNotions.KnotFloer

open FloerAnalysis

/-- The periodic domains of `D` that vanish at the basepoints vanish at the points `z`. -/
def VanishAt (D : PointedDiagram) (z : Set D.Surface) : Prop :=
  ∀ φ, IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) (range D.w) φ →
    ∀ p ∈ z, φ p = 0

variable {D E : PointedDiagram} {f : OpenPartialHomeomorph D.Surface E.Surface}
  {b : Bool → ℂ → D.Surface} {ν : ℝ × Circle → E.Surface} {z : Set D.Surface}

/-- A periodic domain on a surface with a tube that vanishes at the basepoints is one on the old
surface, and vanishes at the ends of the tube. -/
theorem IsTube.exists_isPeriodicDomain_w (hf : IsTube f b ν) (h : IsCarried f)
    (hw : b true 0 ∈ range D.w) (hz : b false 0 ∈ z) (hws : range D.w \ {b true 0} ⊆ f.source)
    (hEw : range E.w = f '' (range D.w \ {b true 0})) (hv : VanishAt D z) {g' : E.Surface → ℤ}
    (hg' : IsPeriodicDomain univ (circleSet E.lower) (circleSet E.upper) (range E.w) g') :
    ∃ g : D.Surface → ℤ,
      IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) (range D.w) g ∧
      (∀ x ∈ f.source, g' (f x) = g x) ∧ (∀ x ∉ f.source, g x = 0) ∧ ∀ y ∉ f.target, g' y = 0 := by
  obtain ⟨g, c, hg, hgg', hc, hc'⟩ := hf.exists_isPeriodicDomain h hg'
  have hg0 : ∀ p ∈ range D.w, p ≠ b true 0 → g p = 0 := fun p hp hpb =>
    hg.2.1 p ⟨hws ⟨hp, hpb⟩, hEw ▸ mem_image_of_mem f ⟨hp, hpb⟩⟩
  have hfeet : ∀ c, b c 0 ∉ f.source := fun c => by
    rw [hf.source_eq]
    exact fun hn => hn ⟨c, rfl⟩
  obtain ⟨m, hm⟩ := hw
  have hC := hf.notMem_component h hm hws hEw
  set C := connectedComponentIn (circleSet D.lower)ᶜ (D.w m)
  have h1 : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) ∅
      fun p => g p + -c * C.indicator (fun _ => 1) p :=
    SpinAdmissible.isPeriodicDomain_add ⟨hg.1, by simp, hg.2.2⟩
      (isPeriodicDomain_of_forall_lower_component (fun x _ y hy => congrArg (-c * ·)
        (indicator_connectedComponentIn_eq (by rwa [compl_eq_univ_sdiff]))) (by simp))
  have hc0 : c = 0 := by
    have h2 := hv _ ⟨h1.1, ?_, h1.2.2⟩ _ hz
    · simpa [indicator_of_notMem hC, hc _ (hfeet false)] using h2
    · rintro _ ⟨j, rfl⟩
      by_cases hj : j = m
      · rw [hj, indicator_of_mem ((D.w_mem_lowerComponent_iff m m).2 rfl), hm, hc _ (hfeet true)]
        ring
      · rw [indicator_of_notMem fun hn => hj ((D.w_mem_lowerComponent_iff m j).1 hn),
          hg0 _ ⟨j, rfl⟩ fun e => hj (D.w_injective (e.trans hm.symm))]
        ring
  subst hc0
  refine ⟨g, ⟨hg.1, fun p hp => ?_, hg.2.2⟩, hgg', hc, hc'⟩
  by_cases hpb : p = b true 0
  · exact hpb ▸ hc _ (hfeet true)
  · exact hg0 p hp hpb

/-- **Admissibility and the further points** of a diagram with a tube. -/
theorem IsTubed.isAdmissible {y : Set E.Surface} (h : IsTubed D z E y) (hz : z.Finite)
    (hwz : Disjoint (range D.w) z) (hA : D.IsAdmissible) (hv : VanishAt D z) :
    E.IsAdmissible ∧ VanishAt E y ∧ (z.ncard = D.k → y.ncard = E.k) := by
  obtain ⟨f, b, ν, hf, hw, hb, hoff, hlo, hup, hEw, rfl⟩ := h
  obtain ⟨hws, hzs⟩ := hf.sdiff_subset_source hw hb hwz
  have hc : IsCarried f := hf.isCarried (fun c hn => disjoint_left.1 (hoff c)
    ⟨0, mem_ball_self one_pos, rfl⟩ (Or.inl hn)) hlo hup
  refine ⟨fun φ hφ h0 p hp => ?_, fun φ hφ => ?_, fun hn => ?_⟩
  · obtain ⟨g, hg, hgg, hg0, hφ0⟩ := hf.exists_isPeriodicDomain_w hc hw hb hws hEw hv hφ
    by_cases hpt : p ∈ f.target
    · have hoff' : ∀ x ∈ f.source, x ∈ univ \ (circleSet D.lower ∪ circleSet D.upper) →
          f x ∈ univ \ (circleSet E.lower ∪ circleSet E.upper) := fun x hx hx' =>
        ⟨mem_univ _, fun hn => hx'.2 (hn.imp (hc.lower.mem_iff hx).2 (hc.upper.mem_iff hx).2)⟩
      rw [← f.right_inv hpt, hgg _ (f.map_target hpt)]
      refine hA g hg (fun x hx => ?_) _ ⟨mem_univ _, fun hn => hp.2 (hn.imp
        (hc.symm.lower.mem_iff hpt).2 (hc.symm.upper.mem_iff hpt).2)⟩
      by_cases hxs : x ∈ f.source
      · exact hgg x hxs ▸ h0 _ (hoff' x hxs hx)
      · exact (hg0 x hxs).ge
    · exact hφ0 p hpt
  · obtain ⟨g, hg, hgg, -, -⟩ := hf.exists_isPeriodicDomain_w hc hw hb hws hEw hv hφ
    rintro _ ⟨p, hp, rfl⟩
    exact (hgg p (hzs hp)).trans (hv g hg p hp.1)
  · have h1 := k_add_one_of_range_eq hw hws hEw
    have h2 := ncard_sdiff_singleton_add_one hb hz
    rw [(f.injOn.mono hzs).ncard_image]
    omega

/-- **Admissibility and the further points** of a diagram with any number of tubes. -/
theorem IsTubedChain.isAdmissible {P Q : (D : PointedDiagram) × Set D.Surface}
    (h : IsTubedChain P Q) (hz : P.2.Finite) (hwz : Disjoint (range P.1.w) P.2)
    (hA : P.1.IsAdmissible) (hv : VanishAt P.1 P.2) :
    (Q.2.Finite ∧ Disjoint (range Q.1.w) Q.2) ∧ Q.1.IsAdmissible ∧ VanishAt Q.1 Q.2 ∧
      (P.2.ncard = P.1.k → Q.2.ncard = Q.1.k) := by
  induction h with
  | refl => exact ⟨⟨hz, hwz⟩, hA, hv, id⟩
  | tail _ h ih =>
    obtain ⟨⟨hz', hwz'⟩, hA', hv', hn⟩ := ih
    obtain ⟨hA'', hv'', hn'⟩ := h.isAdmissible hz' hwz' hA' hv'
    exact ⟨h.finite_and_disjoint hz' hwz', hA'', hv'', hn' ∘ hn⟩

end FurtherNotions.KnotFloer
