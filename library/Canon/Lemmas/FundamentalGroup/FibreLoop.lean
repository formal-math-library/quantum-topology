/-
Loops killed by a map with local transports are loops of a fibre.
-/
import Canon.Lemmas.Topology.HomotopyLiftLocal
import Canon.Lemmas.FundamentalGroup.ConjLoop

/-!
# Exactness at the total space

Let `π : P → B` be a continuous map with local transports, for instance a locally trivial map
(see `ContinuousMap.exists_lift_homotopy_of_forall_local`).  An element of the fundamental group
of `P` at `p₀` whose image in the fundamental group of `B` is trivial is the class of a loop in
the fibre of `π` through `p₀`: a homotopy that contracts the projected loop lifts, and the three
other sides of the lifted square lie in the fibre.

## Main statement

* `FundamentalGroup.exists_path_fiber_of_map_eq_one`: the statement above.
-/

open Set unitInterval

namespace FundamentalGroup

variable {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]

/-- **Exactness at the total space.**  Let `π : P → B` be a continuous map such that every
point of `B` has an open neighbourhood `U` with a transport `T`: for `q` over `U` and `b` in
`U` the point `T q b` lies over `b` and depends continuously on `(q, b)`, and `T q (π q) = q`.
Then every element of the fundamental group of `P` at `p₀` that `π` sends to the trivial
element is the class of a loop at `p₀` in the fibre of `π` through `p₀`. -/
theorem exists_path_fiber_of_map_eq_one (π : C(P, B))
    (hπ : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ T : P → B → P,
      ContinuousOn (fun z : P × B => T z.1 z.2) {z | π z.1 ∈ U ∧ z.2 ∈ U} ∧
      (∀ q b', π q ∈ U → b' ∈ U → π (T q b') = b') ∧ ∀ q, π q ∈ U → T q (π q) = q)
    (p₀ : P) (g : FundamentalGroup P p₀) (hg : FundamentalGroup.map π p₀ g = 1) :
    ∃ ℓ : Path p₀ p₀, (∀ t, π (ℓ t) = π p₀) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) = g := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  have hg' : Path.Homotopic.Quotient.mk (γ.map π.continuous) =
      Path.Homotopic.Quotient.mk (Path.refl (π p₀)) := hg
  obtain ⟨Hm⟩ := Path.Homotopic.Quotient.eq.1 hg'
  let h : C(I × I, B) := (Hm : C(I × I, B)).comp ⟨Prod.swap, continuous_swap⟩
  have hh : ∀ s t, h (s, t) = Hm (t, s) := fun s t => rfl
  obtain ⟨H, hH0, hH⟩ := ContinuousMap.exists_lift_homotopy_of_forall_local hπ h
    (γ : C(I, P)) (fun s => by
      rw [hh, Hm.apply_zero]
      rfl)
  have hleft : ∀ t, π (H (0, t)) = π p₀ := fun t => by
    rw [hH, hh]
    exact Hm.source t
  have hright : ∀ t, π (H (1, t)) = π p₀ := fun t => by
    rw [hH, hh]
    exact Hm.target t
  have htop : ∀ s, π (H (s, 1)) = π p₀ := fun s => by
    rw [hH, hh, Hm.apply_one]
    rfl
  let a : Path p₀ (H (0, 1)) :=
    { toFun := fun t => H (0, t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := (hH0 0).trans γ.source
      target' := rfl }
  let top : Path (H (0, 1)) (H (1, 1)) :=
    { toFun := fun s => H (s, 1)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := rfl
      target' := rfl }
  let c : Path p₀ (H (1, 1)) :=
    { toFun := fun t => H (1, t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := (hH0 1).trans γ.target
      target' := rfl }
  have hsq : (γ.trans c).Homotopic (a.trans top) :=
    Path.Homotopic.of_square H γ c a top (fun s => (hH0 s).symm) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
  refine ⟨(a.trans top).trans c.symm, fun t => ?_, ?_⟩
  · simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact hleft _
    · exact htop _
    · exact hright _
  · have h1 : ((a.trans top).trans c.symm).Homotopic ((γ.trans c).trans c.symm) :=
      hsq.symm.hcomp (Path.Homotopic.refl _)
    have h2 : ((γ.trans c).trans c.symm).Homotopic (γ.trans (c.trans c.symm)) :=
      ⟨Path.Homotopy.transAssoc γ c c.symm⟩
    have h3 : (γ.trans (c.trans c.symm)).Homotopic (γ.trans (Path.refl p₀)) :=
      (Path.Homotopic.refl γ).hcomp ⟨(Path.Homotopy.reflTransSymm c).symm⟩
    have h4 : (γ.trans (Path.refl p₀)).Homotopic γ := ⟨Path.Homotopy.transRefl γ⟩
    exact Path.Homotopic.Quotient.eq.2 (h1.trans (h2.trans (h3.trans h4)))

end FundamentalGroup
