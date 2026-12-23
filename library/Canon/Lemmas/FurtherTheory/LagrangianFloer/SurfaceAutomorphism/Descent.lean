/-
Local homeomorphisms that permute the orbits of a covering action.
-/
import Canon.Lemmas.Covering.LiftConjugation
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy

/-!
# Homeomorphisms of a compact quotient from local homeomorphisms of a covering

Let a group `G` act on a simply connected space `X` with compact quotient `Q`, such that `X → Q` is
a covering.  A local homeomorphism of `X` that carries the action of `G` to its composite with an
automorphism of `G` descends to a homeomorphism of `Q`.  If points of `Q` can be moved to each other
by homeomorphisms that are homotopic to the identity, then the homeomorphism can be chosen to fix a
base point, and it acts on the fundamental group by the automorphism, up to conjugation.

## Main results

* `FurtherTheory.LagrangianFloer.exists_homeomorph_of_semiequivariant`: the homeomorphism.
* `FurtherTheory.LagrangianFloer.exists_homeomorph_map_eq_conj_of_semiequivariant`: its action on
  the fundamental group.
-/

open FundamentalGroup Function Set Topology unitInterval

namespace FurtherTheory.LagrangianFloer

variable {X Q G : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [Group G] [MulAction G X]
  [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] {q : X → Q}

/-- A local homeomorphism of a simply connected covering that respects the action of the group of
the covering up to an automorphism descends to a homeomorphism of the compact base. -/
theorem exists_homeomorph_of_semiequivariant (hq : IsQuotientCoveringMap q G) {E : X → X}
    (hE : IsLocalHomeomorph E) (α : MulAut G) (h : ∀ (c : G) x, E (c • x) = α c • E x) :
    ∃ f : Q ≃ₜ Q, ∀ x, f (q x) = q (E x) := by
  have hqc := hq.isCoveringMap.continuous
  have hfac : FactorsThrough (q ∘ E) q := fun x y hxy => by
    obtain ⟨c, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 hxy
    exact (congrArg q (h c y)).trans (hq.map_smul _)
  let k : C(X, Q) := ⟨q ∘ E, hqc.comp hE.continuous⟩
  let f : C(Q, Q) := hq.toIsQuotientMap.lift (f := ⟨q, hqc⟩) k hfac
  have hf : f ∘ q = q ∘ E := congrArg DFunLike.coe (hq.toIsQuotientMap.lift_comp k hfac)
  -- the map of the base is a covering
  have hcov : IsCoveringMap f := isLocalHomeomorph_iff_isCoveringMap.1 <| by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ, ← hq.surjective.range_eq, ← image_univ]
    refine .of_comp_right ?_ hq.isCoveringMap.isLocalHomeomorph.isLocalHomeomorphOn
    rw [hf]
    exact (hq.isCoveringMap.isLocalHomeomorph.comp hE).isLocalHomeomorphOn
  have hinj : Injective f := by
    intro a b hab
    obtain ⟨x, rfl⟩ := hq.surjective a
    obtain ⟨y, rfl⟩ := hq.surjective b
    obtain ⟨c, hc⟩ := hq.apply_eq_iff_mem_orbit.1
      ((congrFun hf x).symm.trans (hab.trans (congrFun hf y)))
    replace hc : E (α.symm c • y) = E x := (h _ y).trans (by rw [α.apply_symm_apply]; exact hc)
    -- a path whose image is a loop; the loop is trivial, so the path closes up in the base
    let p : Path x (α.symm c • y) := PathConnectedSpace.somePath _ _
    let l : Path (E x) (E x) := (p.map hE.continuous).cast rfl hc.symm
    have h₀ : q (E x) = f (q x) := (congrFun hf x).symm
    have h₁ := hcov.liftPath_apply_one_eq_of_homotopicRel
      ((SimplyConnectedSpace.paths_homotopic l (.refl _)).map ⟨q, hqc⟩) (q x)
      ((l.map hqc).source.trans h₀) h₀
    have h₂ := (hcov.eq_liftPath_iff' (γ := (l.map hqc : C(I, Q))) (e := q x)
      ((l.map hqc).source.trans h₀) (Γ := (p.map hqc : C(I, Q)))).2
      ⟨funext fun t => congrFun hf (p t), (p.map hqc).source⟩
    calc q x = (p.map hqc : C(I, Q)) 1 :=
          ((congrArg (fun r : C(I, Q) => r 1) h₂).trans (h₁.trans
            (congrArg (fun r : C(I, Q) => r 1) (hcov.liftPath_const h₀)))).symm
      _ = q (α.symm c • y) := (p.map hqc).target
      _ = q y := hq.map_smul _
  have := hq.surjective.connectedSpace hqc
  have hsurj : Surjective f := range_eq_univ.1 (IsClopen.eq_univ
    ⟨(isCompact_range f.continuous).isClosed, hcov.isOpenMap.isOpen_range⟩ (range_nonempty f))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) f.continuous,
    congrFun hf⟩

/-- A local homeomorphism of a simply connected covering that respects the action of the group of
the covering up to an automorphism of the fundamental group gives a homeomorphism of the base that
fixes a base point and induces the automorphism up to conjugation, if all points can be moved to the
base point by homeomorphisms that are homotopic to the identity. -/
theorem exists_homeomorph_map_eq_conj_of_semiequivariant (hq : IsQuotientCoveringMap q G) {x : Q}
    (e : q ⁻¹' {x})
    (hx : ∀ y : Q, ∃ k : Q ≃ₜ Q, (k : C(Q, Q)).Homotopic (ContinuousMap.id Q) ∧ k y = x)
    (φ : MulAut (FundamentalGroup Q x)) {E : X → X} (hE : IsLocalHomeomorph E)
    (h : ∀ b z, E (hq.deckEquiv e b • z) = hq.deckEquiv e (φ b) • E z) :
    ∃ (f : Q ≃ₜ Q) (hf : f x = x) (b : FundamentalGroup Q x),
      ∀ a, mapOfEq (f : C(Q, Q)) hf a = MulAut.conj b (φ a) := by
  let d := hq.deckEquiv e
  let α : MulAut G := MulAut.congr d φ
  have hα (c : G) (z : X) : E (c • z) = α c • E z := by
    obtain ⟨b, rfl⟩ := d.surjective c
    exact (h b z).trans (by simp [α, d])
  obtain ⟨f, hf⟩ := exists_homeomorph_of_semiequivariant hq hE α hα
  obtain ⟨k, ⟨K⟩, hk⟩ := hx (f x)
  -- the homotopy from `f` to `k ∘ f` gives a path back to the base point
  let H : ContinuousMap.Homotopy (f : C(Q, Q)) (f.trans k : C(Q, Q)) :=
    K.symm.compContinuousMap (f : C(Q, Q))
  have hH (y : Q) (hy : (f.trans k : C(Q, Q)) x = y) (a : FundamentalGroup Q x) :
      mapOfEq (f.trans k : C(Q, Q)) hy a = fundamentalGroupMulEquivOfPath
        ((H.evalAt x).cast rfl hy.symm) (map (f : C(Q, Q)) x a) := by
    subst hy
    rw [mapOfEq_rfl_apply]
    exact map_eq_mulEquivOfPath_evalAt H x a
  obtain ⟨δ, hδ⟩ := hq.exists_deckEquiv_map (ψ := (f : C(Q, Q))) hE.continuous
    (fun z => (hf z).symm) (θ := α.toMonoidHom) hα e ((H.evalAt x).cast rfl hk.symm)
  refine ⟨f.trans k, hk, d.symm δ, fun a => d.injective ?_⟩
  rw [hH x hk a, MulAut.conj_apply, map_mul, map_mul, map_inv, d.apply_symm_apply]
  exact (hδ a).trans (congrArg (fun c => δ * d (φ c) * δ⁻¹) (d.symm_apply_apply a))

end FurtherTheory.LagrangianFloer
