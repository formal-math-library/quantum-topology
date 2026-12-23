/-
Cocycles on the paths inside a subset and path transports on the subspace.
-/
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.FundamentalGroup.CocycleUnion

/-!
# Cocycles inside a subset and path transports on the subspace

A cocycle on the paths of a space `X` inside a subset `s` (`VanKampen.IsCocycleOn`) and a path
transport on the subspace `s` are the same thing, seen from `X` and from `s`.

* `VanKampen.IsCocycleOn.toPathTransport`: the path transport on `s` of a cocycle inside `s`;
  its value on a path of `s` is the value of the cocycle on the image of the path in `X`.
* `PathTransport.toCocycle`: the function on the paths of `X` of a path transport `τ` on `s`; on
  a path inside `s` it is the value of `τ` on the path, taken as a path of `s`, and it is `1` on
  the other paths.  It is a cocycle inside `s` (`PathTransport.isCocycleOn_toCocycle`), and the
  two constructions are inverse to each other on the paths inside `s`.
* `VanKampen.IsCocycleOn.comap_inclusion_toPathTransport` and
  `PathTransport.comap_inclusion_eq_iff`: restriction to a smaller subset, on both sides.
-/

open Set

universe u v

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] {s : Set X}

namespace VanKampen

/-- The path transport on the subspace `s` of a cocycle on the paths inside `s`: the value on a
path of `s` is the value of the cocycle on its image in the space. -/
def IsCocycleOn.toPathTransport {Φ : ∀ a b : X, Path a b → G} (h : IsCocycleOn s Φ) :
    PathTransport ↥s G where
  toFun q := Φ _ _ (q.map continuous_subtype_val)
  map_trans γ γ' := by
    rw [Path.map_trans]
    exact h.1 _ _ (fun t => (γ t).2) (fun t => (γ' t).2)
  map_homotopic {x y γ γ'} hγ :=
    h.2 _ _ (fun t => (γ t).2) (fun t => (γ' t).2)
      (Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) hγ)

/-- The value of the path transport of a cocycle on a path of the subspace. -/
theorem IsCocycleOn.toPathTransport_toFun {Φ : ∀ a b : X, Path a b → G} (h : IsCocycleOn s Φ)
    {x y : ↥s} (q : Path x y) :
    h.toPathTransport.toFun q = Φ _ _ (q.map continuous_subtype_val) :=
  rfl

/-- The value of the path transport of a cocycle on a path inside the subset, taken as a path of
the subspace, is the value of the cocycle. -/
theorem IsCocycleOn.toPathTransport_subtypeMk {Φ : ∀ a b : X, Path a b → G}
    (h : IsCocycleOn s Φ) {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ s) :
    h.toPathTransport.toFun (p.subtypeMk hp) = Φ _ _ p :=
  congr_of_forall_eq Φ _ _ fun _ => rfl

/-- The restriction to the subspace `s` of the path transport on a larger subspace `t` of a
cocycle inside `t` is the path transport of the cocycle, taken inside `s`. -/
theorem IsCocycleOn.comap_inclusion_toPathTransport {t : Set X} {Φ : ∀ a b : X, Path a b → G}
    (h : IsCocycleOn t Φ) (hst : s ⊆ t) :
    h.toPathTransport.comap ⟨inclusion hst, continuous_inclusion hst⟩ =
      (h.mono hst).toPathTransport :=
  PathTransport.ext' fun _ => congr_of_forall_eq Φ _ _ fun _ => rfl

end VanKampen

namespace PathTransport

open Classical in
/-- The function on the paths of the space of a path transport on the subspace `s`: the value
of the transport on the paths inside `s`, and `1` on the other paths. -/
noncomputable def toCocycle (τ : PathTransport ↥s G) (a b : X) (p : Path a b) : G :=
  if hp : ∀ t, p t ∈ s then τ.toFun (p.subtypeMk hp) else 1

/-- On a path inside `s` the function of a path transport on `s` is the value of the
transport. -/
theorem toCocycle_of_forall_mem (τ : PathTransport ↥s G) {a b : X} (p : Path a b)
    (hp : ∀ t, p t ∈ s) : τ.toCocycle a b p = τ.toFun (p.subtypeMk hp) :=
  dif_pos hp

/-- On the image of a path of the subspace the function of a path transport is the value of the
transport. -/
theorem toCocycle_map (τ : PathTransport ↥s G) {x y : ↥s} (q : Path x y) :
    τ.toCocycle _ _ (q.map continuous_subtype_val) = τ.toFun q := by
  rw [toCocycle_of_forall_mem τ _ fun t => (q t).2]
  exact τ.toFun_congr _ _ fun _ => rfl

/-- The function of a path transport on the subspace `s` is a cocycle on the paths inside `s`. -/
theorem isCocycleOn_toCocycle (τ : PathTransport ↥s G) :
    VanKampen.IsCocycleOn s τ.toCocycle := by
  refine ⟨fun {a b c} p q hp hq => ?_, fun {a b} p q hp hq hpq => ?_⟩
  · have hpq : ∀ t, p.trans q t ∈ s := by
      intro t
      rw [Path.trans_apply]
      split_ifs
      · exact hp _
      · exact hq _
    rw [toCocycle_of_forall_mem τ _ hpq, toCocycle_of_forall_mem τ _ hp,
      toCocycle_of_forall_mem τ _ hq, ← τ.map_trans]
    refine τ.toFun_congr _ _ fun t => Subtype.ext ?_
    simp only [Path.coe_subtypeMk_apply, Path.trans_apply]
    split_ifs <;> rfl
  · rw [toCocycle_of_forall_mem τ _ hp, toCocycle_of_forall_mem τ _ hq]
    exact τ.map_homotopic hpq

/-- A path transport on the subspace is the path transport of its function on the paths of the
space. -/
theorem toPathTransport_toCocycle (τ : PathTransport ↥s G) :
    τ.isCocycleOn_toCocycle.toPathTransport = τ :=
  ext' fun q => τ.toCocycle_map q

/-- Every path transport on the subspace `s` is the path transport of a cocycle on the paths
inside `s`. -/
theorem exists_isCocycleOn_eq (τ : PathTransport ↥s G) :
    ∃ (Φ : ∀ a b : X, Path a b → G) (h : VanKampen.IsCocycleOn s Φ), h.toPathTransport = τ :=
  ⟨_, τ.isCocycleOn_toCocycle, τ.toPathTransport_toCocycle⟩

/-- A path transport on a subspace `t` restricts to a given path transport on a smaller
subspace `s` exactly when the two take the same value on every path inside `s`. -/
theorem comap_inclusion_eq_iff {t : Set X} (hst : s ⊆ t) (ρ : PathTransport ↥t G)
    (τ : PathTransport ↥s G) :
    ρ.comap ⟨inclusion hst, continuous_inclusion hst⟩ = τ ↔
      ∀ {a b : X} (p : Path a b) (hp : ∀ x, p x ∈ s),
        ρ.toFun (p.subtypeMk fun x => hst (hp x)) = τ.toFun (p.subtypeMk hp) := by
  constructor
  · rintro rfl a b p hp
    exact ρ.toFun_congr _ _ fun _ => rfl
  · intro h
    refine ext' fun {x y} q => ?_
    have := h (q.map continuous_subtype_val) fun x => (q x).2
    rw [τ.toFun_congr ((q.map continuous_subtype_val).subtypeMk fun x => (q x).2) q
      fun _ => rfl] at this
    rw [← this]
    exact ρ.toFun_congr _ _ fun _ => rfl

end PathTransport
