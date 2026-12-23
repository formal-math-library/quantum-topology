/-
A two-handle attached to an end of a four-manifold.
-/
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Handle

/-!
# Attaching a handle

An end of a four-manifold `X` is a cylinder `ℝ × Y` in `X` which leaves every compact set for large
times.  A handle, the product of two planes, is attached to `X` along a solid torus in `Y`, for all
times at once.  So `X` remains a part of the new manifold, and only one plane is new.

## Main definitions

* `FurtherProofs.InstantonKnot.IsTube`: open solid tori in a 3-manifold.
* `FurtherProofs.InstantonKnot.IsExit`: ends of a four-manifold.
* `FurtherProofs.InstantonKnot.Attached`: the manifold with the handle.
* `FurtherProofs.InstantonKnot.Attached.old`, `FurtherProofs.InstantonKnot.Attached.handle`: the
  given manifold and the handle in it.

## Main results

* `FurtherProofs.InstantonKnot.Attached.handle_eq_old`: the gluing.
* `FurtherProofs.InstantonKnot.Attached.exists_old_or_handle`: the new points.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- A tube in a 3-manifold: an open solid torus. -/
structure IsTube (τ : Circle × ℂ → Y) : Prop where
  injective : Function.Injective τ
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ

theorem IsTube.comp {τ : Circle × ℂ → Y} (h : IsTube τ) (Φ : Diffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ))
    ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) (Circle × ℂ) ∞) : IsTube (τ ∘ Φ) where
  injective := h.injective.comp Φ.injective
  isLocalDiffeomorph q := (Φ.isLocalDiffeomorph q).comp _ _ (h.isLocalDiffeomorph _)

/-- An end of a four-manifold: a cylinder which leaves every compact set for large times. -/
structure IsExit (κ : ℝ × Y → X) : Prop where
  injective : Function.Injective κ
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ κ
  tendsto : Tendsto κ (comap Prod.fst atTop) (cocompact X)

variable {κ : ℝ × Y → X} {τ : Circle × ℂ → Y} {d : ℝ}

theorem IsExit.exists_notMem (hκ : IsExit κ) {K : Set X} (hK : IsCompact K) :
    ∃ c, ∀ p : ℝ × Y, c < p.1 → κ p ∉ K := by
  obtain ⟨c, hc⟩ := eventually_atTop.1
    (eventually_comap.1 (hκ.tendsto.eventually hK.compl_mem_cocompact))
  exact ⟨c, fun p hp => hc p.1 hp.le p rfl⟩

/-- The filter `F` is that of the other ends. -/
structure IsRest (F : Filter X) (κ : ℝ × Y → X) : Prop where
  sup_eq : F ⊔ map κ (comap Prod.fst atTop) = cocompact X
  disjoint : Disjoint F (map κ (comap Prod.fst atTop))

theorem isLocalDiffeomorph_tube (hκ : IsExit κ) (hτ : IsTube τ) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞ fun q => κ (Prod.map id τ q) :=
  fun q => ((((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph).prodMap
    hτ.isLocalDiffeomorph) q).comp _ _ (hκ.isLocalDiffeomorph _)

/-- The map by which a handle is attached. -/
def attachMap (κ : ℝ × Y → X) (τ : Circle × ℂ → Y) (hd : 0 < d) (p : EuclideanSpace ℝ (Fin 4)) :
    X :=
  κ (Prod.map id τ (incoming hd (Kirby.toR4.symm p)))

/-- The part of the handle that is attached. -/
def attachDomain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨{p | (Kirby.toR4.symm p).2 ≠ 0}, isOpen_ne.preimage (by fun_prop)⟩

section Domain

variable (hκ : IsExit κ) (hτ : IsTube τ) (hd : 0 < d) {p : EuclideanSpace ℝ (Fin 4)}

theorem mem_source_incoming (hp : p ∈ attachDomain) :
    Kirby.toR4.symm p ∈ (incoming hd).source := by
  rw [incoming_source]
  exact hp

include hκ hτ

theorem isLocalDiffeomorphAt_attachMap (hp : p ∈ attachDomain) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (attachMap κ τ hd) p := by
  have h1 := (incoming hd).isLocalDiffeomorphAt _ _ _ (mem_source_incoming hd hp)
  exact ((Kirby.toR4.symm.toDiffeomorph.isLocalDiffeomorph p).comp _ _ h1).comp _ _
    (isLocalDiffeomorph_tube hκ hτ _)

theorem injOn_attachMap : InjOn (attachMap κ τ hd) attachDomain := fun _ hp _ hp' h =>
  Kirby.toR4.symm.injective ((incoming hd).injOn (mem_source_incoming hd hp)
    (mem_source_incoming hd hp') (Function.injective_id.prodMap hτ.injective (hκ.injective h)))

end Domain

/-- The gluing data. -/
def attaching (hκ : IsExit κ) (hτ : IsTube τ) (hd : 0 < d) :
    OpenGluing (EuclideanSpace ℝ (Fin 4)) X :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt _ _ (injOn_attachMap hκ hτ hd)
    fun _ h => isLocalDiffeomorphAt_attachMap hκ hτ hd h).choose

theorem attaching_spec (hκ : IsExit κ) (hτ : IsTube τ) (hd : 0 < d) :
    (attaching hκ hτ hd).U = attachDomain ∧
      ((attaching hκ hτ hd).V : Set X) = attachMap κ τ hd '' attachDomain ∧
      (attaching hκ hτ hd).σ = attachMap κ τ hd ∧ (attaching hκ hτ hd).IsSmooth (𝓡 4) ∞ :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt _ _ (injOn_attachMap hκ hτ hd)
    fun _ h => isLocalDiffeomorphAt_attachMap hκ hτ hd h).choose_spec

/-- **The manifold with the handle.** -/
abbrev Attached (hκ : IsExit κ) (hτ : IsTube τ) (hd : 0 < d) : Type := (attaching hκ hτ hd).Space

namespace Attached

variable (hκ : IsExit κ) (hτ : IsTube τ) (hd : 0 < d)

/-- The given manifold. -/
def old : X → Attached hκ hτ hd := (attaching hκ hτ hd).inr

/-- The handle. -/
def handle (p : ℂ × ℂ) : Attached hκ hτ hd := (attaching hκ hτ hd).inl (Kirby.toR4 p)

theorem injective_old : Function.Injective (old hκ hτ hd) := (attaching hκ hτ hd).inr_injective

theorem injective_handle : Function.Injective (handle hκ hτ hd) :=
  (attaching hκ hτ hd).inl_injective.comp Kirby.toR4.injective

theorem isOpenEmbedding_old : IsOpenEmbedding (old hκ hτ hd) :=
  (attaching hκ hτ hd).isOpenEmbedding_inr

theorem isOpenEmbedding_handle : IsOpenEmbedding (handle hκ hτ hd) :=
  (attaching hκ hτ hd).isOpenEmbedding_inl.comp Kirby.toR4.toHomeomorph.isOpenEmbedding

theorem handle_eq_old_iff {p : ℂ × ℂ} {x : X} : handle hκ hτ hd p = old hκ hτ hd x ↔
    p.2 ≠ 0 ∧ κ (Prod.map id τ (incoming hd p)) = x := by
  obtain ⟨hU, -, hσ, -⟩ := attaching_spec hκ hτ hd
  rw [handle, old, OpenGluing.inl_eq_inr_iff, hU, hσ, attachMap,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem handle_eq_old {p : ℂ × ℂ} (hp : p.2 ≠ 0) :
    handle hκ hτ hd p = old hκ hτ hd (κ (Prod.map id τ (incoming hd p))) :=
  (handle_eq_old_iff hκ hτ hd).2 ⟨hp, rfl⟩

/-- The new points are those of one plane. -/
theorem exists_old_or_handle (x : Attached hκ hτ hd) :
    (∃ y, old hκ hτ hd y = x) ∨ ∃ z, handle hκ hτ hd (z, 0) = x := by
  obtain ⟨p | y, rfl⟩ := (attaching hκ hτ hd).surjective_proj x
  · obtain ⟨⟨z, u⟩, rfl⟩ := Kirby.toR4.surjective p
    by_cases hu : u = 0
    · exact Or.inr ⟨z, by rw [← hu]; rfl⟩
    · exact Or.inl ⟨_, (handle_eq_old hκ hτ hd hu).symm⟩
  · exact Or.inl ⟨y, rfl⟩

instance [SecondCountableTopology X] : SecondCountableTopology (Attached hκ hτ hd) :=
  (attaching hκ hτ hd).secondCountableTopology

instance [T2Space X] : T2Space (Attached hκ hτ hd) := by
  obtain ⟨hU, -, hσ, -⟩ := attaching_spec hκ hτ hd
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) X
  refine (attaching hκ hτ hd).t2Space fun p y hp _ => ?_
  obtain ⟨K, hK, hyK⟩ := exists_compact_mem_nhds y
  obtain ⟨c, hc⟩ := hκ.exists_notMem hK
  refine ⟨{q | ‖(Kirby.toR4.symm q).2‖ < Real.exp (-(Real.log 2 + c / d))}, interior K,
    isOpen_lt (by fun_prop) continuous_const, isOpen_interior, ?_, mem_interior_iff_mem_nhds.2 hyK,
    fun q hq hqU h => hc _ ?_ (interior_subset (hσ ▸ h))⟩
  · have h : (Kirby.toR4.symm p).2 = 0 := not_not.1 fun h => hp (hU ▸ h)
    rw [mem_ofPred_eq, h, norm_zero]
    exact Real.exp_pos _
  · have h1 := norm_pos_iff.2 (hU ▸ hqU : q ∈ attachDomain)
    have h2 := (Real.log_lt_iff_lt_exp h1).2 hq
    exact ((div_lt_iff₀' hd).1 (by linarith)).trans_le (le_incoming_fst hd _)

/-- A compact set consists of a compact part of the given manifold and a compact part of the
handle. -/
theorem exists_isCompact [T2Space X] {K : Set (Attached hκ hτ hd)} (hK : IsCompact K) :
    ∃ A B, IsCompact A ∧ IsCompact B ∧ K = old hκ hτ hd '' A ∪ handle hκ hτ hd '' B := by
  have ho := isOpenEmbedding_old hκ hτ hd
  have hh := isOpenEmbedding_handle hκ hτ hd
  obtain ⟨A, B, hA, hB, hA', hB', rfl⟩ := hK.binary_compact_cover ho.isOpen_range hh.isOpen_range
    fun x _ => (exists_old_or_handle hκ hτ hd x).imp id fun ⟨z, hz⟩ => ⟨_, hz⟩
  exact ⟨_, _, (ho.toIsInducing.isCompact_preimage_iff hA').2 hA,
    (hh.toIsInducing.isCompact_preimage_iff hB').2 hB,
    by rw [image_preimage_eq_of_subset hA', image_preimage_eq_of_subset hB']⟩

variable [IsManifold (𝓡 4) ∞ X]

instance : IsManifold (𝓡 4) ∞ (Attached hκ hτ hd) :=
  OpenGluing.isManifold (attaching_spec hκ hτ hd).2.2.2

theorem isLocalDiffeomorph_old : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (old hκ hτ hd) :=
  OpenGluing.isLocalDiffeomorphAt_inr (attaching_spec hκ hτ hd).2.2.2

theorem isLocalDiffeomorph_handle : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (handle hκ hτ hd) :=
  fun p => (Kirby.toR4.toDiffeomorph.isLocalDiffeomorph p).comp _ _
    (OpenGluing.isLocalDiffeomorphAt_inl (attaching_spec hκ hτ hd).2.2.2 _)

end Attached

end FurtherProofs.InstantonKnot
