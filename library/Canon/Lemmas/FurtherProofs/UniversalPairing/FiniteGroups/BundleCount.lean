/-
The flat bundles on a manifold with given restriction to the boundary, counted by extensions of
the holonomies of the boundary components.
-/
import Canon.Lemmas.FiniteGauge.HolonomyCountComponents
import Canon.Lemmas.FiniteGauge.RelativeHolonomyCount
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Completion
import Canon.Lemmas.FurtherProofs.UniversalPairing.Peripheral

/-!
# Flat bundles with a given restriction to several components

Let a space `S` with several components be embedded in a path-connected space `M`.  The flat
bundles on `M` with a given restriction to `S` are counted by the extensions of the holonomies of
the components to the fundamental group of `M`, along the peripheral homomorphisms of arcs from a
base point to the components.

## Main results

* `UniversalPairing.holonomyHom_peripheral`: holonomies along peripheral homomorphisms.
* `UniversalPairing.card_extensions_eq`: the count.
-/

open Function Set FiniteGauge

noncomputable section

namespace UniversalPairing

variable {M S : Type} [TopologicalSpace M] [TopologicalSpace S] {G : Type*} [Group G]

/-- The holonomy of a path transport along a peripheral homomorphism. -/
theorem holonomyHom_peripheral (ρ : PathTransport M G) (f : C(S, M)) {a : M} {s : S}
    (g : Path a (f s)) (c : FundamentalGroup S s) :
    ρ.holonomyHom a (peripheral f g c) =
      ρ.toFun g * (ρ.comap f).holonomyHom s c * (ρ.toFun g)⁻¹ := by
  induction c using Quotient.inductionOn with
  | _ p =>
    change (ρ.toFun (g.trans ((p.map f.continuous).trans g.symm)))⁻¹ =
      ρ.toFun g * (ρ.toFun (p.map f.continuous))⁻¹ * (ρ.toFun g)⁻¹
    rw [ρ.map_trans, ρ.map_trans, PathTransport.toFun_symm]
    group

section Count

variable (f : C(S, M)) {a : M} {s : ConnectedComponents S → S} (g : ∀ c, Path a (f (s c)))
  (τ : PathTransport S G)

/-- The extension of the holonomies of a path transport given by a path transport that restricts
to it and a change of the gauge at the base point. -/
def toExtension (ρ : {ρ : PathTransport M G | ρ.comap f = τ}) (u : G) :
    Extensions (fun c => peripheral f (g c)) fun c => τ.holonomyHom (s c) :=
  ⟨((MulAut.conj u⁻¹).toMonoidHom.comp (ρ.1.holonomyHom a), fun c => u⁻¹ * ρ.1.toFun (g c)),
    fun c l => by
      have h : ρ.1.comap f = τ := ρ.2
      change u⁻¹ * ρ.1.holonomyHom a (peripheral f (g c) l) * u⁻¹⁻¹ = _
      rw [holonomyHom_peripheral, h]
      group⟩

/-- Gauge equivalent path transports give the same extension after a change at the base point. -/
theorem toExtension_gauge (ρ ρ' : {ρ : PathTransport M G | ρ.comap f = τ}) {k : M → G}
    (hk : ∀ x ∈ range f, k x = 1) (h : ρ'.1 = ρ.1.gauge k) (u : G) :
    toExtension f g τ ρ' u = toExtension f g τ ρ (k a * u) := by
  refine Subtype.ext (Prod.ext (MonoidHom.ext fun l => ?_) (funext fun c => ?_))
  · change u⁻¹ * ρ'.1.holonomyHom a l * u⁻¹⁻¹ = (k a * u)⁻¹ * ρ.1.holonomyHom a l * (k a * u)⁻¹⁻¹
    rw [h, PathTransport.holonomyHom_gauge]
    group
  · change u⁻¹ * ρ'.1.toFun (g c) = (k a * u)⁻¹ * ρ.1.toFun (g c)
    rw [h, PathTransport.gauge_toFun, hk _ ⟨_, rfl⟩]
    group

variable [PathConnectedSpace M] [LocallyPathConnectedSpace S]

/-- Every extension is given by a path transport. -/
theorem exists_toExtension_eq (hs : ∀ c, ConnectedComponents.mk (s c) = c) (hf : Injective f)
    (e : Extensions (fun c => peripheral f (g c)) fun c => τ.holonomyHom (s c)) :
    ∃ ρ u, toExtension f g τ ρ u = e := by
  classical
  obtain ⟨ρ₀, hρ₀⟩ := PathTransport.exists_holonomyHom_eq a e.1.1
  obtain ⟨k₀, hk₀, h₀⟩ := PathTransport.exists_eq_gauge_of_forall_holonomyHom_conj
    (ρ₀.comap f) τ s hs (fun c => (ρ₀.toFun (g c))⁻¹ * e.1.2 c) fun c l => by
      have h := e.2 c l
      rw [← hρ₀, holonomyHom_peripheral] at h
      have h' : (ρ₀.comap f).holonomyHom (s c) l =
        (ρ₀.toFun (g c))⁻¹ * (e.1.2 c * τ.holonomyHom (s c) l * (e.1.2 c)⁻¹) * ρ₀.toFun (g c) := by
        rw [← h]
        group
      rw [h']
      group
  let k : M → G := Function.extend f k₀ 1
  have hk : ∀ y, k (f y) = k₀ y := fun y => hf.extend_apply _ _ y
  have hmem : (ρ₀.gauge k).comap f = τ := by
    rw [PathTransport.comap_gauge, h₀]
    exact congrArg _ (funext hk)
  refine ⟨⟨ρ₀.gauge k, hmem⟩, (k a)⁻¹, Subtype.ext (Prod.ext (MonoidHom.ext fun l => ?_)
    (funext fun c => ?_))⟩
  · change (k a)⁻¹⁻¹ * (ρ₀.gauge k).holonomyHom a l * (k a)⁻¹⁻¹⁻¹ = e.1.1 l
    rw [PathTransport.holonomyHom_gauge, hρ₀]
    group
  · change (k a)⁻¹⁻¹ * (ρ₀.gauge k).toFun (g c) = e.1.2 c
    rw [PathTransport.gauge_toFun, hk, hk₀]
    group

/-- Path transports that give the same extension are gauge equivalent. -/
theorem exists_gauge_of_toExtension_eq (hs : ∀ c, ConnectedComponents.mk (s c) = c)
    {ρ ρ' : {ρ : PathTransport M G | ρ.comap f = τ}} {u u' : G}
    (h : toExtension f g τ ρ u = toExtension f g τ ρ' u') :
    ∃ k : M → G, (∀ x ∈ range f, k x = 1) ∧ ρ'.1 = ρ.1.gauge k ∧ k a = u * u'⁻¹ := by
  have h1 : ∀ l, u⁻¹ * ρ.1.holonomyHom a l * u⁻¹⁻¹ = u'⁻¹ * ρ'.1.holonomyHom a l * u'⁻¹⁻¹ :=
    fun l => DFunLike.congr_fun (congrArg (fun e => e.1.1) h) l
  have h2 : ∀ c, u⁻¹ * ρ.1.toFun (g c) = u'⁻¹ * ρ'.1.toFun (g c) :=
    fun c => congrFun (congrArg (fun e => e.1.2) h) c
  obtain ⟨k, hk, e⟩ := PathTransport.exists_eq_gauge_of_forall_loop
    (ρ.1.gauge fun _ => u * u'⁻¹) ρ'.1 a fun p => by
      have h' := h1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      rw [PathTransport.holonomyHom_mk, PathTransport.holonomyHom_mk] at h'
      have e : ρ'.1.toFun p = u' * (u'⁻¹ * (ρ'.1.toFun p)⁻¹ * u'⁻¹⁻¹)⁻¹ * u'⁻¹ := by group
      rw [PathTransport.gauge_toFun, e, ← h']
      group
  rw [PathTransport.gauge_gauge] at e
  refine ⟨_, ?_, e, by rw [hk, mul_one]⟩
  have hs' : ∀ c, u * u'⁻¹ * k (f (s c)) = 1 := fun c => by
    have h' := h2 c
    rw [e, PathTransport.gauge_toFun, hk] at h'
    exact mul_left_cancel (a := u⁻¹ * ρ.1.toFun (g c))
      (Eq.trans (by group) (h'.symm.trans (mul_one _).symm))
  rintro _ ⟨y, rfl⟩
  obtain ⟨q⟩ := PathTransport.nonempty_path_of_connectedComponents_mk_eq s hs _ y rfl
  have hq : ρ'.1.toFun (q.map f.continuous) = ρ.1.toFun (q.map f.continuous) :=
    congrArg (fun σ : PathTransport S G => σ.toFun q)
      ((show ρ'.1.comap f = τ from ρ'.2).trans (show ρ.1.comap f = τ from ρ.2).symm)
  rw [e, PathTransport.gauge_toFun, hs', inv_one, one_mul] at hq
  exact mul_left_cancel (hq.trans (mul_one _).symm)

/-- The extensions correspond to the gauge classes of path transports with a given restriction and
the changes of the gauge at the base point. -/
theorem bijective_toExtension_out [Nonempty S] (hs : ∀ c, ConnectedComponents.mk (s c) = c)
    (hf : Injective f) :
    Bijective fun p :
        Quotient (gaugeSetoid (range f) {ρ : PathTransport M G | ρ.comap f = τ}) × G =>
      toExtension f g τ p.1.out p.2 := by
  refine ⟨fun p p' h => ?_, fun e => ?_⟩
  · obtain ⟨k, hk, e, hu⟩ := exists_gauge_of_toExtension_eq f g τ hs h
    have h1 : p.1 = p'.1 := by
      rw [← Quotient.out_eq p.1, ← Quotient.out_eq p'.1]
      exact Quotient.sound ⟨k, hk, e⟩
    have h2 : k a = 1 := eq_one_of_gauge_eq_self p.1.out.1 k (f (Classical.arbitrary S))
      (hk _ ⟨_, rfl⟩) (by rw [← e, h1]) a
    exact Prod.ext h1 (mul_inv_eq_one.1 (hu ▸ h2))
  · obtain ⟨ρ, u, rfl⟩ := exists_toExtension_eq f g τ hs hf e
    obtain ⟨k, hk, h⟩ : (gaugeSetoid (range f) {ρ : PathTransport M G | ρ.comap f = τ}).r
        (Quotient.mk _ ρ).out ρ := Quotient.exact (Quotient.out_eq _)
    exact ⟨(Quotient.mk _ ρ, k a * u), (toExtension_gauge f g τ _ _ hk h u).symm⟩

/-- **The flat bundles with a given restriction and the extensions of its holonomies.**  Let a space
`S` be embedded in a path-connected space `M`.  The path transports on `M` with given restriction
`τ` to `S`, up to gauge transformations which are `1` on `S`, are as many as the extensions of the
holonomies of `τ` on the components of `S` to the fundamental group of `M`, divided by the order of
the group. -/
theorem card_extensions_eq [Nonempty S] (hs : ∀ c, ConnectedComponents.mk (s c) = c)
    (hf : Injective f) :
    Nat.card (Extensions (fun c => peripheral f (g c)) fun c => τ.holonomyHom (s c)) =
      Nat.card (Quotient (gaugeSetoid (range f) {ρ : PathTransport M G | ρ.comap f = τ})) *
        Nat.card G := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective _ (bijective_toExtension_out f g τ hs hf))).symm

end Count

end UniversalPairing
