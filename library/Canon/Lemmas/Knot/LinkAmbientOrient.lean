/-
Two families of embedded circles whose unions are ambient isotopic are ambient isotopic as
oriented links, once the circles of one family are suitably directed.
-/
import Canon.Knot.Ambient
import Canon.Knot.Basic
import Canon.Knot.TameLink
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.LinkAmbient
import Canon.Lemmas.Topology.CircleOrderIso
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# From ambient isotopy of the images to ambient isotopy of oriented links

* `Circle.exists_orderIso_flip_of_range_eq`: two closed curves of period `2π` without double
  points and with the same image differ by an increasing change of parameter that commutes with
  the translation by `2π`, possibly after the direction of one of them is reversed.
* `Knot.exists_flip_orientedLinkAmbientIsotopic`: let `L` and `K` be two families of `l` pairwise
  disjoint closed curves of period `2π` without double points in a Hausdorff space.  If the unions
  of the curves are ambient isotopic, then `K`, with the directions of some of its curves
  reversed, is ambient isotopic to `L` as an oriented link.
* `Knot.ambientIsotopic_iUnion_range_iff_exists_flip`: for two such families, ambient isotopy of
  the unions of the curves is ambient isotopy of oriented links up to reversal of some curves.
* `Knot.exists_reorient_orientedLinkAmbientIsotopic`: the case where `K` is a smooth link with
  `l` components in a Hausdorff manifold.
-/

open scoped Manifold

namespace Circle

variable {X : Type*} [TopologicalSpace X]

/-- A continuous curve of period `2π` is a continuous map of the unit circle read through
`Circle.exp`. -/
theorem exists_continuousMap_comp_exp {f : ℝ → X} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    ∃ c : C(Circle, X), ∀ t, c (Circle.exp t) = f t := by
  have hfac : Function.FactorsThrough (⟨f, hf⟩ : C(ℝ, X)) Circle.exp := by
    intro a b hab
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hab
    exact (hp.int_mul m) b
  exact ⟨Manifold.isQuotientMap_circleExp.lift ⟨f, hf⟩ hfac, fun t =>
    congrArg (fun k : C(ℝ, X) => k t)
      (Manifold.isQuotientMap_circleExp.lift_comp ⟨f, hf⟩ hfac)⟩

/-- Two closed curves `a`, `b` of period `2π` in a Hausdorff space, both without double points
and with the same image, differ by a change of parameter: there is an increasing bijection `θ` of
the line that commutes with the translation by `2π` such that `a t = b (θ t)` for all `t`, or
such that `a t = b (-θ t)` for all `t`. -/
theorem exists_orderIso_flip_of_range_eq [T2Space X] {a b : ℝ → X} (ha : Continuous a)
    (hb : Continuous b) (hap : Function.Periodic a (2 * Real.pi))
    (hbp : Function.Periodic b (2 * Real.pi))
    (hai : ∀ s t, a s = a t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hbi : ∀ s t, b s = b t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hr : Set.range a = Set.range b) :
    ∃ (ε : Bool) (θ : ℝ ≃o ℝ), (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
      ∀ t, a t = b (Knot.Link.flip ε (θ t)) := by
  obtain ⟨ca, hca⟩ := exists_continuousMap_comp_exp ha hap
  obtain ⟨cb, hcb⟩ := exists_continuousMap_comp_exp hb hbp
  -- the two maps of the circle are injective
  have inj : ∀ {f : ℝ → X} {c : C(Circle, X)}, (∀ t, c (Circle.exp t) = f t) →
      (∀ s t, f s = f t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) → Function.Injective c := by
    intro f c hc hf z w hzw
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    rw [hc, hc] at hzw
    obtain ⟨k, hk⟩ := hf s t hzw
    exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  have hcai : Function.Injective ca := inj hca hai
  have hcbi : Function.Injective cb := inj hcb hbi
  -- and they have the same image
  have hrange : ∀ z, ∃ w, cb w = ca z := by
    intro z
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, ht⟩ : a s ∈ Set.range b := hr ▸ Set.mem_range_self s
    exact ⟨Circle.exp t, by rw [hcb, hca, ht]⟩
  have hrange' : ∀ w, ∃ z, ca z = cb w := by
    intro w
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    obtain ⟨s, hs⟩ : b t ∈ Set.range a := hr ▸ Set.mem_range_self t
    exact ⟨Circle.exp s, by rw [hcb, hca, hs]⟩
  -- the homeomorphism of the circle that compares them
  choose u hu using hrange
  choose v hv using hrange'
  have huv : ∀ w, u (v w) = w := fun w => hcbi (by rw [hu, hv])
  have hvu : ∀ z, v (u z) = z := fun z => hcai (by rw [hv, hu])
  have hemb : Topology.IsClosedEmbedding cb := cb.continuous.isClosedEmbedding hcbi
  have hucont : Continuous u := by
    rw [hemb.isInducing.continuous_iff]
    have e : (cb : Circle → X) ∘ u = ca := funext hu
    rw [e]
    exact ca.continuous
  let s : Circle ≃ₜ Circle := hucont.homeoOfEquivCompactToT2 (f := ⟨u, v, hvu, huv⟩)
  have hs : ∀ z, cb (s z) = ca z := hu
  rcases Circle.degree_homeomorph s with h1 | h1
  · obtain ⟨θ, hθ, hsθ⟩ :=
      Circle.exists_orderIso_of_homotopic_id s (Circle.homotopic_id_of_degree_eq_one h1)
    refine ⟨false, θ, hθ, fun t => ?_⟩
    rw [Knot.Link.flip_false, ← hcb, ← hsθ, hs, hca]
  · -- the comparison reverses the direction: follow it by the inversion of the circle
    let s' : Circle ≃ₜ Circle := s.trans (Homeomorph.inv Circle)
    have e : (s' : C(Circle, Circle)) =
        (⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ : C(Circle, Circle)).comp
          (s : C(Circle, Circle)) := by
      ext z
      simp [s']
    have h1' : Circle.degree (s' : C(Circle, Circle)) = 1 := by
      rw [e, Circle.degree_comp, Circle.degree_zpow, h1]
      norm_num
    obtain ⟨θ, hθ, hsθ⟩ :=
      Circle.exists_orderIso_of_homotopic_id s' (Circle.homotopic_id_of_degree_eq_one h1')
    refine ⟨true, θ, hθ, fun t => ?_⟩
    have h2 : s (Circle.exp t) = Circle.exp (-θ t) := by
      have h3 : (s (Circle.exp t))⁻¹ = Circle.exp (θ t) := hsθ t
      rw [Circle.exp_neg, ← h3, inv_inv]
    rw [Knot.Link.flip_true, ← hcb, ← h2, hs, hca]

end Circle

namespace Knot

variable {M : Type*} [TopologicalSpace M] [T2Space M] {l : ℕ}

/-- Let `L` and `K` be two families of `l` continuous closed curves of period `2π` in a Hausdorff
space, each family pairwise disjoint and without double points.  If the union of the curves of
`L` is ambient isotopic to the union of the curves of `K`, then the family `K`, with the
directions of some of its curves reversed, is ambient isotopic to `L` as an oriented link. -/
theorem exists_flip_orientedLinkAmbientIsotopic {L K : Fin l → ℝ → M}
    (hc : ∀ i, Continuous (L i)) (hp : ∀ i, Function.Periodic (L i) (2 * Real.pi))
    (hi : ∀ i j s t, L i s = L j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hKc : ∀ i, Continuous (K i)) (hKp : ∀ i, Function.Periodic (K i) (2 * Real.pi))
    (hKi : ∀ i j s t, K i s = K j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (h : AmbientIsotopic (⋃ i, Set.range (L i)) (⋃ i, Set.range (K i))) :
    ∃ ε : Fin l → Bool, OrientedLinkAmbientIsotopic (fun i t => K i (Link.flip (ε i) t)) L := by
  obtain ⟨F, hF, hF0, hF1⟩ := h
  set φ : M ≃ₜ M := F 1
  have hiso : (Homeomorph.refl M).IsotopicB φ := by
    refine Homeomorph.isotopic_iff.2 ⟨⟨fun p => F p.1 p.2, hF⟩, fun x => ?_, fun x => ?_,
      fun t => (F t).isHomeomorph⟩
    · simp [hF0]
    · rfl
  -- the image of a closed curve of period `2π` is compact and connected
  have hrange : ∀ {f : ℝ → M}, Continuous f → Function.Periodic f (2 * Real.pi) →
      IsConnected (Set.range f) ∧ IsClosed (Set.range f) := by
    intro f hf hfp
    refine ⟨isConnected_range hf, ?_⟩
    have e : Set.range f = f '' Set.Icc 0 (0 + 2 * Real.pi) :=
      (hfp.image_Icc (by positivity) 0).symm
    rw [e]
    exact (isCompact_Icc.image hf).isClosed
  have hdisj : ∀ {f : Fin l → ℝ → M},
      (∀ i j s t, f i s = f j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      Pairwise (Function.onFun Disjoint fun i => Set.range (f i)) := by
    intro f hf i j hij
    refine Set.disjoint_left.2 ?_
    rintro x ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (hf j i t s ht).1.symm
  -- the homeomorphism matches the components
  obtain ⟨σ, hσ⟩ := exists_equiv_image_eq_of_image_iUnion
    (fun i => (hrange (hc i) (hp i)).1) (fun i => (hrange (hc i) (hp i)).2) (hdisj hi)
    (fun i => (hrange (hKc i) (hKp i)).1) (fun i => (hrange (hKc i) (hKp i)).2) (hdisj hKi)
    φ hF1
  -- and on each component the two parametrisations differ by a change of parameter
  have key : ∀ i, ∃ (ε : Bool) (θ : ℝ ≃o ℝ),
      (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
        ∀ t, φ (L i t) = K (σ i) (Link.flip ε (θ t)) := by
    intro i
    refine Circle.exists_orderIso_flip_of_range_eq (φ.continuous.comp (hc i)) (hKc (σ i))
      (fun t => congrArg φ (hp i t)) (hKp (σ i))
      (fun s t hst => (hi i i s t (φ.injective hst)).2) (fun s t hst => (hKi _ _ s t hst).2) ?_
    rw [← hσ i]
    exact Set.range_comp φ (L i)
  choose ε θ hθ hφL using key
  refine ⟨fun j => ε (σ.symm j),
    OrientedLinkAmbientIsotopic.symm ⟨φ, σ, θ, hiso, hθ, fun i t => ?_⟩⟩
  rw [hφL i t]
  simp

/-- For two families `γ`, `γ'` of `l` continuous closed curves of period `2π` in a Hausdorff
space, each family pairwise disjoint and without double points: the unions of the curves are
ambient isotopic as subsets if and only if `γ`, with the directions of some of its curves
reversed, is ambient isotopic to `γ'` as an oriented link. -/
theorem ambientIsotopic_iUnion_range_iff_exists_flip {γ γ' : Fin l → ℝ → M}
    (hc : ∀ i, Continuous (γ i)) (hp : ∀ i, Function.Periodic (γ i) (2 * Real.pi))
    (hi : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hc' : ∀ i, Continuous (γ' i)) (hp' : ∀ i, Function.Periodic (γ' i) (2 * Real.pi))
    (hi' : ∀ i j s t, γ' i s = γ' j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    AmbientIsotopic (⋃ i, Set.range (γ i)) (⋃ i, Set.range (γ' i)) ↔
      ∃ ε : Fin l → Bool,
        OrientedLinkAmbientIsotopic (fun i t => γ i (Link.flip (ε i) t)) γ' := by
  constructor
  · intro h
    exact exists_flip_orientedLinkAmbientIsotopic hc' hp' hi' hc hp hi (AmbientIsotopic.symm h)
  · rintro ⟨ε, h⟩
    have e : ∀ i, Set.range (fun t => γ i (Link.flip (ε i) t)) = Set.range (γ i) := by
      intro i
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨Link.flip (ε i) t, by simp only [Link.flip_flip]⟩
    have h' := h.ambientIsotopic
    simp only [e] at h'
    exact h'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- Let `L` be a family of `l` continuous closed curves of period `2π` in a Hausdorff manifold,
pairwise disjoint and without double points, and let `K` be a smooth link with `l` components.
If the union of the curves is ambient isotopic to the image of `K`, then the link `K`, with the
directions of some of its components reversed, is ambient isotopic to `L` as an oriented link. -/
theorem exists_reorient_orientedLinkAmbientIsotopic {L : Fin l → ℝ → M}
    (hc : ∀ i, Continuous (L i)) (hp : ∀ i, Function.Periodic (L i) (2 * Real.pi))
    (hi : ∀ i j s t, L i s = L j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (K : Link I M l) (h : AmbientIsotopic (⋃ i, Set.range (L i)) K.carrier) :
    ∃ ε : Fin l → Bool, OrientedLinkAmbientIsotopic (K.reorient ε).toFun L :=
  exists_flip_orientedLinkAmbientIsotopic hc hp hi (fun i => (K.contMDiff i).continuous)
    K.periodic (fun _ _ _ _ hst => K.injective hst) h

end Knot
