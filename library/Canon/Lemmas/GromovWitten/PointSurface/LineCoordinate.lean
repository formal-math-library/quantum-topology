/-
A function with zeros at the nodes of a nodal Riemann surface.
-/
import Canon.Lemmas.GromovWitten.PointSurface.Interpolation
import Canon.Lemmas.GromovWitten.PointSurface.RegularFunctions

/-!
# Functions with zeros at the nodes

A nodal Riemann surface has a meromorphic function with zeros at the nodes that has a pole and a
zero on each component.

## Main results

* `GromovWitten.nonempty_lineCoordinate`
-/

open Filter Set StableMappingClass.Moduli
open scoped Manifold Topology

namespace GromovWitten

variable {n : ℕ} {N : NodalCurve n}

/-- A function with zeros at the nodes that has a pole and a zero on the component of a point. -/
theorem exists_component_function (x : N.carrier) : ∃ F : N.carrier → ℂ,
    RiemannSurface.MeromorphicOn F univ ∧
      (∀ y ∈ connectedComponent x, RiemannSurface.order F y ≠ ⊤) ∧
      (∀ y, 0 ≤ RiemannSurface.order F y → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y) ∧
      (∀ y ∈ N.branchSet, 0 < RiemannSurface.order F y) ∧
      (∃ y ∈ connectedComponent x, RiemannSurface.order F y < 0) ∧
      ∃ y ∈ connectedComponent x, 0 < RiemannSurface.order F y := by
  have hb : N.branchSet.Finite := finite_range _
  obtain ⟨p, hp, hpb⟩ := exists_mem_connectedComponent_notMem hb x
  obtain ⟨z, hz, hzp⟩ := exists_mem_connectedComponent_notMem (finite_singleton p) x
  obtain ⟨F, hF, hFp, hFT, -, hFd⟩ := exists_meromorphicOn_order_eq (hb.insert z) (x := p)
    (by rintro (h | h); exacts [hzp h.symm, hpb h]) (-1) 1
  have h1 : (0 : WithTop ℤ) < (1 : ℕ) := by norm_num
  refine ⟨F, hF, fun y hy htop => ?_, hFd, fun y hy => h1.trans_le (hFT y (.inr hy)),
    ⟨p, hp, hFp ▸ WithTop.coe_lt_coe.2 neg_one_lt_zero⟩, z, hz, h1.trans_le (hFT z (.inl rfl))⟩
  have h := order_eq_top_of_mem_connectedComponent hF htop
    (connectedComponent_eq hy ▸ hp : p ∈ connectedComponent y)
  exact WithTop.top_ne_coe (h.symm.trans hFp)

/-- **A nodal Riemann surface has a meromorphic function with zeros at the nodes** that has a pole
and a zero on each component. -/
theorem nonempty_lineCoordinate (N : NodalCurve n) : Nonempty (LineCoordinate N) := by
  have := ChartedSpace.locallyConnectedSpace ℂ N.carrier
  choose F hF hFt hFd hFb hFp hFz using exists_component_function (N := N)
  -- one function for each component
  let c (x : N.carrier) : N.carrier := Quotient.out (x : ConnectedComponents N.carrier)
  have hcx (x) : x ∈ connectedComponent (c x) :=
    ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq (x : ConnectedComponents N.carrier)).symm
  have hcc {x y} (h : y ∈ connectedComponent x) : c y = c x :=
    congrArg Quotient.out (ConnectedComponents.coe_eq_coe'.2 h)
  let f (x : N.carrier) : ℂ := F (c x) x
  have hf (x) : f =ᶠ[𝓝 x] F (c x) := by
    filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] with y hy
    exact congrArg (F · y) (hcc hy)
  have hfo (x) : RiemannSurface.order f x = RiemannSurface.order (F (c x)) x :=
    order_congr_nhds (hf x)
  have hft (x) : RiemannSurface.order f x ≠ ⊤ := hfo x ▸ hFt _ x (hcx x)
  have hfm : RiemannSurface.MeromorphicOn f univ := fun x _ =>
    meromorphicAt_congr (hf x) (hF (c x) x trivial)
  have hfd {x} (h : 0 ≤ RiemannSurface.order f x) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x :=
    (hFd _ x (hfo x ▸ h)).congr_of_eventuallyEq (hf x)
  have hcomp {x y} {P : WithTop ℤ → Prop} (h : y ∈ connectedComponent (c x) ∧
      P (RiemannSurface.order (F (c x)) y)) :
      y ∈ connectedComponent x ∧ P (RiemannSurface.order f y) := by
    have hy : y ∈ connectedComponent x := connectedComponent_eq (hcx x) ▸ h.1
    exact ⟨hy, by rw [hfo, hcc hy]; exact h.2⟩
  -- the inverse
  obtain ⟨g, hg, hgm, hgd⟩ := RiemannSurface.MeromorphicOn.exists_eventuallyEq
    (f := f⁻¹) fun x hx => (hfm x hx).inv
  have hgo (x) : RiemannSurface.order g x = RiemannSurface.order f⁻¹ x :=
    RiemannSurface.order_congr hg x
  have hgf {x} {k : ℤ} (h : (k : WithTop ℤ) = RiemannSurface.order f x) :
      RiemannSurface.order g x = (-k : ℤ) :=
    (hgo x).trans (meromorphicOrderAt_inv.trans (congrArg _ h.symm))
  refine ⟨{ coord := ![f, g]
            meromorphicOn := Fin.forall_fin_two.2 ⟨hfm, hgm⟩
            mdifferentiableAt := fun {i x} => ?_
            order_add := fun x => ?_
            mul_eq_one := fun {x} h => ?_
            order_pos := fun {x} hx => hfo x ▸ hFb _ x hx
            exists_order_neg := Fin.forall_fin_two.2 ⟨fun x => (hFp (c x)).imp fun y => hcomp,
              fun x => (hFz (c x)).imp fun y h => (hcomp (P := (0 < ·)) h).imp_right fun h => ?_⟩ }⟩
  · fin_cases i
    exacts [hfd, fun h => hgd x (hgo x ▸ h)]
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (hft x)
    exact (congrArg₂ (· + ·) hk.symm (hgf hk)).trans (congrArg WithTop.some (add_neg_cancel k))
  · have h0 : ∀ᶠ y in codiscrete N.carrier, f y ≠ 0 := mem_codiscrete.2 fun x => by
      rw [disjoint_principal_right, compl_compl]
      filter_upwards [eventually_nhdsWithin_iff.2 (eventually_order_eq_zero hfm (hft x))]
        with y hy h0
      exact ((hfm.order_pos_iff (hfd hy.ge)).2 h0).ne' hy
    refine RiemannSurface.eq_of_eventuallyEq_codiscrete (F := fun y => f y * g y) (G := fun _ => 1)
      ?_ ((hfd (h 0)).mul (hgd x (hgo x ▸ h 1))) mdifferentiableAt_const
    filter_upwards [h0, hg] with y hy h
    exact (congrArg (f y * ·) h).trans (mul_inv_cancel₀ hy)
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (hft y)
    change RiemannSurface.order g y < 0
    rw [hgf hk]
    rw [← hk] at h
    norm_cast at h ⊢
    omega

end GromovWitten
