/-
Angles which are multiples of a full turn, spread over the components of a surface.
-/
import Canon.Lemmas.Lasagna.Twist.Field
import Canon.Lemmas.Lasagna.UnitBall.Straight
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Instances.Int

/-!
# Full turns along a surface

A field equal to the framing has code `1`.  Whole numbers given on the components of a link are
the values of a smooth function which is a whole number on each component of a surface through
the link, if no component of the surface meets two components of the link.

## Main results

* `Lasagna.Surface.IsCode.eq_one`: the code of the framing.
* `Lasagna.exists_int_of_continuousOn`: continuous functions with values in `2πℤ`.
* `Lasagna.Surface.exists_turns`: the smooth function.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Where the field is the framing, its code is `1`. -/
theorem Surface.IsCode.eq_one {S : Surface (𝓡 4) E4} {n m v : E4 → E4} {g : E4 → ℂ}
    (hg : S.IsCode n m v g) (hm : S.IsPartner n m)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames)
    (hv : v q.1.proj = n q.1.proj) : g q.1.proj = 1 := by
  obtain ⟨a, b, e⟩ := hg q hq
  by_contra h
  have hxy : (g q.1.proj).re - 1 ≠ 0 ∨ (g q.1.proj).im ≠ 0 := by
    by_contra! h'
    exact h (Complex.ext (sub_eq_zero.1 h'.1) h'.2)
  refine hm.notMem_span hq (a := a) (b := b) hxy ?_
  have : a • fibreVec q.1 + b • fibreVec q.2 + ((g q.1.proj).re - 1) • n q.1.proj +
      (g q.1.proj).im • m q.1.proj = v q.1.proj - n q.1.proj := by
    rw [e, sub_smul, one_smul]
    abel
  rw [this, hv, sub_self]
  exact Submodule.zero_mem _

/-- A continuous function with values in the whole multiples of `2π` is given by a function into
the whole numbers which is constant on preconnected sets. -/
theorem exists_int_of_continuousOn {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ}
    (hf : ContinuousOn f S) (hval : ∀ x ∈ S, ∃ j : ℤ, (j : ℝ) * (2 * Real.pi) = f x) :
    ∃ k : X → ℤ, (∀ x ∈ S, f x = k x * (2 * Real.pi)) ∧
      ∀ t ⊆ S, IsPreconnected t → ∀ x ∈ t, ∀ y ∈ t, k x = k y := by
  classical
  choose! k hk using hval
  refine ⟨k, fun x hx => (hk x hx).symm, fun t ht hp x hx y hy => ?_⟩
  have hc : ContinuousOn (fun x => (k x : ℝ)) S :=
    (hf.div_const (2 * Real.pi)).congr fun x hx => by
      show (k x : ℝ) = f x / (2 * Real.pi)
      rw [← hk x hx, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  have hck : ContinuousOn k S := Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff.2 hc
  exact hp.constant (hck.mono ht) hx hy

/-- **Full turns along a surface.**  Whole numbers on the points of a link, constant on its
components, extend to a smooth function which is a whole multiple of `2π` at each point of a
surface, if the surface contains a product of the link with `[r, 1]` and no component of the
surface meets two components of the link. -/
theorem Surface.exists_turns (S : Surface (𝓡 4) E4) (T : SphereLink) {r : ℝ}
    (hcone : T.cone r ⊆ S.carrier)
    (hcomp : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier,
      (q : E4) ∈ connectedComponentIn S.carrier (p : E4) →
        q ∈ connectedComponentIn T.carrier p)
    (k : sphere (0 : E4) 1 → ℤ)
    (hk : ∀ p ∈ T.carrier, ∀ q ∈ connectedComponentIn T.carrier p, k q = k p) :
    ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ∈ S.carrier, ∃ j : ℤ, f x = j * (2 * Real.pi)) ∧
      ∀ p ∈ T.carrier, ∀ t ∈ Icc r 1, f (t • (p : E4)) = k p * (2 * Real.pi) := by
  classical
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hinj, -, -, -, -, hcar, -⟩ := S.exists_parametrization'
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) X
  have : LocallyConnectedSpace S.carrier :=
    (((hi.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr hcar.symm)).symm.locallyConnectedSpace
  let G : Set E4 → ℤ := fun s => if h : ∃ p ∈ T.carrier, ((p : sphere (0 : E4) 1) : E4) ∈ s
    then k h.choose else 0
  let K : E4 → ℤ := fun x => G (connectedComponentIn S.carrier x)
  -- the function is constant near each point of the surface
  have hloc : ∀ x ∈ S.carrier, ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ S.carrier, K y = K x := fun x hx => by
    obtain ⟨U, hU, hUC⟩ := isOpen_induced_iff.1
      (isOpen_connectedComponent (x := (⟨x, hx⟩ : S.carrier)))
    refine ⟨U, hU.mem_nhds ?_, fun y hy => congrArg G (connectedComponentIn_eq ?_).symm⟩
    · exact (Set.ext_iff.1 hUC ⟨x, hx⟩).2 mem_connectedComponent
    · rw [connectedComponentIn_eq_image hx]
      exact ⟨⟨y, hy.2⟩, (Set.ext_iff.1 hUC ⟨y, hy.2⟩).1 hy.1, rfl⟩
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    (t := fun x => {w : ℝ | x ∈ S.carrier → w = K x * (2 * Real.pi)}) 𝓘(ℝ, E4)
    (fun x w hw w' hw' a b _ _ hab hx => by
      rw [hw hx, hw' hx, ← add_smul, hab, one_smul])
    fun x => by
      by_cases hx : x ∈ S.carrier
      · obtain ⟨U, hU, hUK⟩ := hloc x hx
        exact ⟨K x * (2 * Real.pi), Filter.eventually_of_mem hU fun y hy hyS => by
          rw [hUK y ⟨hy, hyS⟩]⟩
      · have hcl : IsClosed S.carrier := hcar ▸ (isCompact_range hi.continuous).isClosed
        exact ⟨0, Filter.eventually_of_mem (hcl.isOpen_compl.mem_nhds hx) fun y hy hyS =>
          absurd hyS hy⟩
  refine ⟨f, f.contMDiff.contDiff, fun x hx => ⟨K x, hf x hx⟩, fun p hp t ht => ?_⟩
  have hmem : t • (p : E4) ∈ S.carrier := hcone ⟨p, hp, t, ht, rfl⟩
  have hp1 : (p : E4) ∈ S.carrier :=
    hcone ⟨p, hp, 1, ⟨ht.1.trans ht.2, le_rfl⟩, (one_smul ℝ _).symm⟩
  have hseg : (p : E4) ∈ connectedComponentIn S.carrier (t • (p : E4)) := by
    refine (isPreconnected_Icc.image (fun s : ℝ => s • (p : E4))
      (by fun_prop : Continuous fun s : ℝ => s • (p : E4)).continuousOn).subset_connectedComponentIn
      ⟨t, ht, rfl⟩ ?_ ⟨1, ⟨ht.1.trans ht.2, le_rfl⟩, one_smul ℝ _⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hcone ⟨p, hp, s, hs, rfl⟩
  rw [hf _ hmem]
  congr 2
  have hex : ∃ q ∈ T.carrier, ((q : sphere (0 : E4) 1) : E4) ∈
      connectedComponentIn S.carrier (t • (p : E4)) := ⟨p, hp, hseg⟩
  show G _ = k p
  simp only [G, dif_pos hex]
  obtain ⟨hq, hqm⟩ := hex.choose_spec
  exact hk p hp _ (hcomp p hp _ hq ((connectedComponentIn_eq hseg).subset hqm))

end Lasagna

end
