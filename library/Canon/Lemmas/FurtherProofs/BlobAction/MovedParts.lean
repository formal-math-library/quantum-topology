/-
Functors on regions are homotopy colimits of their values at small moved regions.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Deformation
import Canon.Lemmas.FurtherProofs.PLFragmentation.Regions

/-!
# Small moved regions

Let `L` be a functor on a preorder of regions of a compact space `X`.  If `L` is the homotopy
colimit of its values at small regions, and small regions can be enlarged near each point, then the
same is true for regions that are moved by piecewise linear families of homeomorphisms of `X`.

## Main definitions

* `FurtherProofs.BlobAction.Enlarges`: small regions can be enlarged near each point.

## Main results

* `FurtherProofs.BlobAction.contractsBelow_movedRegion`.
* `FurtherProofs.BlobAction.exists_homotopy_movedRegion`: on the whole space, the homotopy colimit
  over moved regions is equivalent to the one over regions.
-/

noncomputable section

universe u w

namespace FurtherProofs.BlobAction

open Finsupp OrderChains PLFamily Set Topology

theorem eqvGen_comp {F P Q : Type*} [Preorder F] [Preorder P] [Preorder Q] (t : P →o Q)
    {f g : F →o P} (h : Relation.EqvGen (· ≤ ·) f g) :
    Relation.EqvGen (· ≤ ·) (t.comp f) (t.comp g) := by
  induction h with
  | rel f g h => exact .rel _ _ fun a => t.monotone (h a)
  | refl f => exact .refl _
  | symm f g _ ih => exact .symm _ _ ih
  | trans f g h _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

variable {X V J K : Type} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Fintype J] [DecidableEq J] [Preorder K]
  {O : K →o Set X} {ι : X → V} {j₀ : J} {A : Set X}

/-- The regions that are moved like `b`. -/
def movedLike (b : MovedRegion O ι j₀ A) : K →o MovedRegion O ι j₀ A :=
  ⟨fun v => ⟨v, b.family, b.apply_vertex, b.apply_of_mem⟩, fun _ _ h => ⟨h, fun _ _ _ => rfl⟩⟩

/-- The parts of `v₀` that lie in `S'` can be enlarged within `S` and `v₀`, monotonically, so that
they contain a neighbourhood of a given point of `v₀`. -/
def Enlarges (O : K →o Set X) (A : Set X) (v₀ : K) (S' S : Set K) : Prop :=
  ∀ (F : Type) [Finite F] [Preorder F] (r : F →o K), (∀ a, r a ∈ S' ∧ r a ≤ v₀) → ∀ p : X,
    ∃ D ∈ 𝓝 p, ∃ e : F →o K, ∀ a, r a ≤ e a ∧ e a ∈ S ∧ e a ≤ v₀ ∧ D ⊆ O (e a) ∪ ((O v₀)ᶜ ∪ A)

/-- Finitely many moved parts of `b` are joined to a single one. -/
theorem exists_eqvGen_const (hι : IsEmbedding ι) (b : MovedRegion O ι j₀ A) {S S' : Set K}
    (hS : S' ⊆ S) (hH : Enlarges O A b.region S' S) {w₀ : K} (hw : w₀ ∈ S) (hwb : w₀ ≤ b.region)
    (s : Finset (MovedRegion O ι j₀ A))
    (hs : ∀ a ∈ s, a ∈ MovedRegion.regionHom O ι j₀ A ⁻¹' S' ∧ a ≤ b ∧
      w₀ ≤ MovedRegion.regionHom O ι j₀ A a) :
    ∃ j : {a // a ∈ s} →o {a // a ∈ MovedRegion.regionHom O ι j₀ A ⁻¹' S ∧ a ≤ b ∧
      w₀ ≤ MovedRegion.regionHom O ι j₀ A a}, (∀ a, (j a : MovedRegion O ι j₀ A) = a) ∧
        ∃ r, Relation.EqvGen (· ≤ ·) j (OrderHom.const _ r) := by
  let K' := {v : K // v ∈ S ∧ v ≤ b.region ∧ w₀ ≤ v}
  let O' : K' →o Set X := O.comp (OrderHom.Subtype.val _)
  let A' : Set X := (O b.region)ᶜ ∪ A
  have hb : ∀ x ∈ A, ∀ q, b.family.1.symm (q, x) = (q, x) := fun x hx q =>
    b.family.1.symm_apply_eq.2 (b.apply_of_mem x hx q).symm
  let φ : {a // a ∈ s} →o MovedRegion O' ι j₀ A' :=
    ⟨fun a => ⟨⟨a.1.region, hS (hs a a.2).1, (hs a a.2).2.1.1, (hs a a.2).2.2⟩,
      b.family⁻¹ * a.1.family, fun x => by
        change b.family.1.symm (a.1.family.1 _) = _
        rw [a.1.apply_vertex]
        exact b.family.1.symm_apply_eq.2 (b.apply_vertex x).symm, fun x hx q => by
        change b.family.1.symm (a.1.family.1 _) = _
        rcases hx with hx | hx
        · rw [(hs a a.2).2.1.2 q x hx, Homeomorph.symm_apply_apply]
        · rw [a.1.apply_of_mem x hx, hb x hx]⟩, fun a a' h => ⟨h.1, fun q x hx =>
          congrArg b.family.1.symm (h.2 q x hx)⟩⟩
  let t : MovedRegion O' ι j₀ A' →o {a // a ∈ MovedRegion.regionHom O ι j₀ A ⁻¹' S ∧ a ≤ b ∧
      w₀ ≤ MovedRegion.regionHom O ι j₀ A a} :=
    ⟨fun a => ⟨⟨a.region.1, b.family * a.family, fun x => by
        change b.family.1 (a.family.1 _) = _
        rw [a.apply_vertex, b.apply_vertex], fun x hx q => by
        change b.family.1 (a.family.1 _) = _
        rw [a.apply_of_mem x (Or.inr hx), b.apply_of_mem x hx]⟩, a.region.2.1,
        ⟨a.region.2.2.1, fun q x hx => congrArg b.family.1 (a.apply_of_mem x (Or.inl hx) q)⟩,
        a.region.2.2.2⟩, fun a a' h => ⟨h.1, fun q x hx => congrArg b.family.1 (h.2 q x hx)⟩⟩
  have key := MovedRegion.eqvGen_rest hι φ fun p => by
    obtain ⟨D, hD, e, he⟩ := hH {a // a ∈ s} ((MovedRegion.regionHom O ι j₀ A).comp
      (OrderHom.Subtype.val _)) (fun a => ⟨(hs a a.2).1, (hs a a.2).2.1.1⟩) p
    exact ⟨D, hD, ⟨fun a => ⟨e a, (he a).2.1, (he a).2.2.1, (hs a a.2).2.2.trans (he a).1⟩,
      fun a a' h => e.monotone h⟩, fun a => ⟨(he a).1, (he a).2.2.2⟩⟩
  refine ⟨t.comp φ, fun a => ?_, ⟨movedLike b w₀, hw, ⟨hwb, fun _ _ _ => rfl⟩, le_rfl⟩, ?_⟩
  · refine MovedRegion.ext rfl ?_
    exact mul_inv_cancel_left b.family a.1.family
  · refine (eqvGen_comp t key).trans _ _ _ (.symm _ _ (.rel _ _ fun a => ?_))
    exact ⟨(hs a a.2).2.2, fun q x _ => rfl⟩

section Small

variable {k : Type u} [CommRing k] (L : Coefficients.{u, 0, w} k K) (hι : IsEmbedding ι)
  {𝒮 : Set (Set K)} (hH : ∀ v, ∀ S ∈ 𝒮, ∃ S' ∈ 𝒮, S' ⊆ S ∧ Enlarges O A v S' S)
include hι hH

/-- The chains of some smaller parts are deformed to parts that are moved like `b`. -/
theorem exists_homotopy_movedLike {S : Set K} (hS : S ∈ 𝒮) (b : MovedRegion O ι j₀ A) (m : ℕ) :
    ∃ S' ∈ 𝒮, S' ⊆ S ∧ ∃ θ : (List (MovedRegion O ι j₀ A) →₀ ℤ) →ₗ[ℤ]
      List (MovedRegion O ι j₀ A) →₀ ℤ, ∀ j ≤ m, ∀ w₀, ∀ l ∈ listsOver
        (MovedRegion.regionHom O ι j₀ A) (MovedRegion.regionHom O ι j₀ A ⁻¹' S') w₀ b j,
      θ (single l 1) ∈ supported ℤ ℤ (listsOver (MovedRegion.regionHom O ι j₀ A)
        (MovedRegion.regionHom O ι j₀ A ⁻¹' S) w₀ b (j + 1)) ∧
      boundary (θ (single l 1)) + θ (boundary (single l 1)) =
        single l 1 - map ((movedLike b).comp (MovedRegion.regionHom O ι j₀ A)) (single l 1) := by
  obtain ⟨T, ⟨S', hS', rfl⟩, hS'S, θ, hθ⟩ := OrderChains.exists_homotopy
    (π := MovedRegion.regionHom O ι j₀ A) (V := b)
    ((movedLike b).comp (MovedRegion.regionHom O ι j₀ A)) (fun _ => rfl)
    ⟨le_rfl, fun _ _ _ => rfl⟩ (𝒮 := (MovedRegion.regionHom O ι j₀ A ⁻¹' ·) '' 𝒮)
    (by rintro _ ⟨S, -, rfl⟩ a ha; exact ha) (by
      rintro _ ⟨S, hS, rfl⟩
      obtain ⟨S', hS', hS'S, hE⟩ := hH b.region S hS
      exact ⟨_, ⟨S', hS', rfl⟩, preimage_mono hS'S, fun a ha hab m z hz hdz =>
        exists_filling (exists_eqvGen_const hι b hS'S hE (hS'S ha) hab.1) hz hdz⟩) m ⟨S, hS, rfl⟩
  exact ⟨S', hS', fun v hv => hS'S (a := (movedLike b) v) hv, θ, hθ⟩

variable {U : Set K} (hU : ∀ S ∈ 𝒮, S ⊆ U)
  (hL : ∀ S ∈ 𝒮, ∀ v ∈ U, ContractsBelow (L.resolution S) v ⊤) {S : Set K} (hS : S ∈ 𝒮)
  (b : MovedRegion O ι j₀ A)
include hU hL hS

/-- **Small moved parts.**  Let `𝒮` be a family of meanings of "small" for which the values of `L`
on `U` are homotopy colimits of the values at small parts, and assume that small parts can be
enlarged near each point.  Then the same holds for moved parts. -/
theorem contractsBelow_movedRegion (hb : b.region ∈ U) :
    ContractsBelow ((L.comp (MovedRegion.regionHom O ι j₀ A)).resolution
      (MovedRegion.regionHom O ι j₀ A ⁻¹' S)) b ⊤ := by
  refine contractsBelow_top fun m => ?_
  induction m generalizing S b with
  | zero => exact ⟨fun _ => 0, fun h => absurd h (lt_irrefl _), fun n hn => absurd hn (by simp)⟩
  | succ m ih =>
    obtain ⟨S', hS', hS'S, θ, hθ⟩ := exists_homotopy_movedLike hι hH hS b m
    exact contractsBelow_succ_of_homotopy (σ := movedLike b) (fun _ => rfl)
      ⟨le_rfl, fun _ _ _ => rfl⟩ (S₀ := S) (fun v hv => hv) (hL S hS b.region hb)
      (preimage_mono hS'S) (fun a ha => hS'S ha) hθ fun q _ hq => ih hS' q (hU S hS hq)

/-- **Families of homeomorphisms do not matter.**  Under the same assumptions on `U`, for every
moved region `b` the resolution of the pullback of `L` at `b` is homotopy equivalent to the one of
`L`. -/
theorem exists_homotopy_movedRegion :
    ∃ h : ∀ n, (L.comp (MovedRegion.regionHom O ι j₀ A)).chains
        (MovedRegion.regionHom O ι j₀ A ⁻¹' S) n b →ₗ[k]
      (L.comp (MovedRegion.regionHom O ι j₀ A)).chains
        (MovedRegion.regionHom O ι j₀ A ⁻¹' S) (n + 1) b,
      (∀ x, (L.comp (MovedRegion.regionHom O ι j₀ A)).dChains _ 0 b (h 0 x) = x -
        mapChains L _ _ _ _ b b ((movedLike b).comp (MovedRegion.regionHom O ι j₀ A)) 0 x) ∧
      ∀ n x, (L.comp (MovedRegion.regionHom O ι j₀ A)).dChains _ (n + 1) b (h (n + 1) x) +
        h n ((L.comp (MovedRegion.regionHom O ι j₀ A)).dChains _ n b x) = x -
        mapChains L _ _ _ _ b b ((movedLike b).comp (MovedRegion.regionHom O ι j₀ A)) (n + 1) x :=
  exists_homotopy_mapChains (σ := movedLike b) (fun _ => rfl) ⟨le_rfl, fun _ _ _ => rfl⟩
    (S₀ := S) (fun v hv => hv) (fun a ha => ha) fun m => by
      obtain ⟨S', hS', hS'S, θ, hθ⟩ := exists_homotopy_movedLike hι hH hS b m
      exact ⟨_, preimage_mono hS'S, ⟨θ, hθ⟩, fun q _ hq =>
        (contractsBelow_movedRegion L hι hH hU hL hS' q (hU S hS hq)).mono le_top⟩

end Small

end FurtherProofs.BlobAction

end
