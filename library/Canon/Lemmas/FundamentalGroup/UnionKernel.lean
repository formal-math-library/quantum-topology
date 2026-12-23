/-
Homomorphisms of the group of an open set which extend over a second one.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.CocycleOfLoops
import Canon.Lemmas.FundamentalGroup.CocycleSeg
import Canon.Lemmas.FundamentalGroup.CocycleUnion
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.KillsLoop

/-!
# The kernel of the inclusion in a union

A homomorphism of the group of an open path connected set `U` which kills all loops of the
overlap with an open set `O` vanishes on the loops of `U` which are null-homotopic in `U ∪ O`:
it extends as a cocycle which is trivial on `O`.

## Main results

* `VanKampen.IsCocycleOn.eq_one_of_homotopic_refl_union`: the statement for cocycles.
* `FundamentalGroup.map_eq_one_of_map_inclusion_union`: the statement for homomorphisms.
* `FundamentalGroup.KillsLoop.comp_circleMap`: a killed loop is killed in all its powers.
-/

open Set unitInterval CategoryTheory

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H]

/-- **A cocycle trivial on the loops of the overlap vanishes on loops null in the union.** -/
theorem IsCocycleOn.eq_one_of_homotopic_refl_union {U O : Set X} (hU : IsOpen U) (hO : IsOpen O)
    {Φ : ∀ a b : X, Path a b → H} (hΦ : IsCocycleOn U Φ)
    (hloop : ∀ {a : X} (p : Path a a), (∀ t, p t ∈ U ∩ O) → Φ _ _ p = 1)
    {a : X} (l : Path a a) (hl : ∀ t, l t ∈ U)
    (hnull : (l.subtypeMk fun t => (subset_union_left (hl t) : l t ∈ U ∪ O)).Homotopic
      (Path.refl _)) :
    Φ _ _ l = 1 := by
  obtain ⟨u, hu⟩ := (hΦ.mono inter_subset_left).exists_potential_of_loops hloop
  obtain ⟨Ψ, hΨ, hΨU, -⟩ := exists_isCocycleOn_union_of_eq hU hO
    (hΦ.gauge fun x => (u x)⁻¹) (Φ' := fun _ _ _ => (1 : H))
    ⟨fun _ _ _ _ => (one_mul 1).symm, fun _ _ _ _ _ => rfl⟩ fun {x y} p hpU hpO => by
      simp [hu p fun t => ⟨hpU t, hpO t⟩]
  have ha : a ∈ U := by simpa using hl 0
  have h := hΨ.2 l (Path.refl a) (fun t => Or.inl (hl t)) (fun _ => Or.inl ha) hnull
  rw [hΨ.refl (Or.inl ha), hΨU l hl, inv_inv, mul_inv_eq_one, mul_eq_left] at h
  exact h

end VanKampen

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- A homomorphism which kills a loop kills its composites with maps of the circle. -/
theorem KillsLoop.comp_circleMap {x₀ : X} {φ : FundamentalGroup X x₀ →* G} {γ : C(Circle, X)}
    (h : KillsLoop φ γ) (c : C(Circle, Circle)) : KillsLoop φ (γ.comp c) := by
  intro g hg
  obtain ⟨q⟩ := hg.joined
  obtain ⟨r⟩ : Joined (γ (c 1)) (γ 1) := ⟨(PathConnectedSpace.somePath (c 1) 1).map γ.continuous⟩
  set ψ := φ.comp ((fundamentalGroupMulEquivOfPath (q.trans r).symm).toMonoidHom.comp
    (map γ 1))
  obtain ⟨b, hb⟩ := exists_representsLoop (1 : Circle) c
  set e : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle) with he
  have he1 : Circle.fundamentalGroupEquiv 1 e = Multiplicative.ofAdd 1 :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff _ ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
      (fun _ => rfl) 1).2 (by simp)
  have hψe : ψ e = 1 := h _ ((representsLoop_mulEquivOfPath_iff _).2
    ((representsLoop_circleClass (ContinuousMap.id Circle)).map γ))
  have hψ : ψ b = 1 := by
    have hb' : b = e ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv 1 b) := by
      apply (Circle.fundamentalGroupEquiv (1 : Circle)).injective
      rw [map_zpow, he1, ← ofAdd_zsmul, zsmul_one, Int.cast_eq, ofAdd_toAdd]
    rw [hb', map_zpow, hψe, one_zpow]
  exact (KillsLoop.of_representsLoop
    ((representsLoop_mulEquivOfPath_iff _).2 (hb.map γ)) hψ) g hg

/-- **The kernel of the inclusion in a union.**  A homomorphism of the group of an open path
connected set which kills the loops of its overlap with a second open set vanishes on what dies
in the union. -/
theorem map_eq_one_of_map_inclusion_union {U O : Set X} (hU : IsOpen U) (hO : IsOpen O)
    (hUc : IsPathConnected U) {y : ↥U} (φ : FundamentalGroup ↥U y →* G)
    (hover : ∀ γ : C(Circle, ↥U), (∀ z, (γ z : X) ∈ O) → KillsLoop φ γ)
    {g : FundamentalGroup ↥U y}
    (hg : map (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ O)) y g = 1) : φ g = 1 := by
  classical
  have := isPathConnected_iff_pathConnectedSpace.1 hUc
  let F : Path (y : X) y → G := fun q => if hq : ∀ t, q t ∈ U then
    (φ (fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq))))⁻¹ else 1
  have hF : ∀ (q : Path (y : X) y) (hq : ∀ t, q t ∈ U),
      F q = (φ (fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq))))⁻¹ := fun q hq => dif_pos hq
  obtain ⟨Φ, hΦ, hΦF⟩ := VanKampen.exists_isCocycleOn_of_loops y.2
    (fun x hx => hUc.joinedIn _ y.2 _ hx) F (fun q r hq hr => by
      rw [hF _ (Path.trans_mem hq hr), hF q hq, hF r hr, Path.subtypeMk_trans q r hq hr,
        ← mul_inv_rev, ← map_mul]
      rfl)
    (fun q r hq hr h => by
      rw [hF q hq, hF r hr, show Path.Homotopic.Quotient.mk (q.subtypeMk hq) =
        Path.Homotopic.Quotient.mk (r.subtypeMk hr) from Quotient.sound h])
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (toPath g)
  set l : Path (y : X) y := p.map continuous_subtype_val
  have hl : ∀ t, l t ∈ U := fun t => (p t).2
  have hgl : fromPath (Path.Homotopic.Quotient.mk (l.subtypeMk hl)) = g := by
    rw [show l.subtypeMk hl = p from Path.ext (funext fun t => Subtype.ext rfl), hp]
  suffices hone : Φ _ _ l = 1 by
    rw [hΦF l hl, hF l hl, inv_eq_one, hgl] at hone
    exact hone
  refine hΦ.eq_one_of_homotopic_refl_union hU hO ?_ l hl ?_
  · intro a q hq
    have hq' : ∀ t, q t ∈ U := fun t => (hq t).1
    let a' : ↥U := ⟨a, by simpa using hq' 0⟩
    let c := PathConnectedSpace.somePath y a'
    set c₀ : Path (y : X) a := c.map continuous_subtype_val
    have hc₀ : ∀ t, c₀ t ∈ U := fun t => (c t).2
    obtain ⟨γ, hγ⟩ := exists_circleMap (q.subtypeMk hq')
    have hkill := hover γ fun z => by
      obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      rw [hγ]
      exact (hq t).2
    set lq : Path (y : X) y := c₀.trans (q.trans c₀.symm) with hlqdef
    have hlq : ∀ t, lq t ∈ U :=
      Path.trans_mem hc₀ (Path.trans_mem hq' (Path.symm_mem hc₀))
    have hval : Φ _ _ lq = 1 := by
      rw [hΦF lq hlq, hF lq hlq, inv_eq_one]
      refine hkill _ ((representsLoop_mulEquivOfPath_iff c).1 ?_)
      convert representsLoop_fromPath (q.subtypeMk hq') γ hγ using 1
      have he : lq.subtypeMk hlq = c.trans ((q.subtypeMk hq').trans c.symm) :=
        Path.ext (funext fun t => Subtype.ext (by
          simp only [lq, c₀, Path.trans_apply, Path.coe_subtypeMk_apply, Path.symm_apply,
            Path.map_coe, Function.comp_apply]
          split_ifs <;> rfl))
      rw [he, fundamentalGroupMulEquivOfPath_eq_comp]
      let P : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk a' :=
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk c)
      let Q : FundamentalGroupoid.mk a' ⟶ FundamentalGroupoid.mk a' :=
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq'))
      show Groupoid.inv P ≫ (P ≫ Q ≫ Groupoid.inv P) ≫ P = Q
      simp
    rw [hlqdef, hΦ.1 _ _ hc₀ (Path.trans_mem hq' (Path.symm_mem hc₀)),
      hΦ.1 _ _ hq' (Path.symm_mem hc₀), ← mul_assoc] at hval
    have hsymm : Φ _ _ c₀ * Φ _ _ c₀.symm = 1 := by
      rw [← hΦ.1 _ _ hc₀ (Path.symm_mem hc₀), hΦF _ (Path.trans_mem hc₀ (Path.symm_mem hc₀)),
        hF _ (Path.trans_mem hc₀ (Path.symm_mem hc₀)), inv_eq_one, show
          (c₀.trans c₀.symm).subtypeMk (Path.trans_mem hc₀ (Path.symm_mem hc₀)) =
            c.trans c.symm from Path.ext (funext fun t => Subtype.ext (by
              simp only [c₀, Path.trans_apply, Path.coe_subtypeMk_apply, Path.symm_apply,
                Path.map_coe, Function.comp_apply]
              split_ifs <;> rfl)),
        show Path.Homotopic.Quotient.mk (c.trans c.symm) =
            Path.Homotopic.Quotient.mk (Path.refl y) from
          Quotient.sound ⟨(Path.Homotopy.reflTransSymm c).symm⟩]
      exact map_one φ
    rw [eq_inv_of_mul_eq_one_right hsymm, mul_inv_eq_one, mul_eq_left] at hval
    exact hval
  · rw [← hgl] at hg
    have h := Quotient.exact (show Path.Homotopic.Quotient.mk ((l.subtypeMk hl).map
      (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ O)).continuous) =
        Path.Homotopic.Quotient.mk (Path.refl _) from hg)
    exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) h

end FundamentalGroup
