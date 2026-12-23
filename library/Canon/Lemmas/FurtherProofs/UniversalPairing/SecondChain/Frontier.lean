/-
The exchange of a part of a union, and the subgroups that belong to a subspace of this part.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.BundleCount
import Canon.Lemmas.FurtherProofs.UniversalPairing.PieceArcs
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Exchange

/-!
# Exchange of a part with a frontier

A map to a space gives subgroups of the fundamental group: the images of the fundamental group along
all arcs.  Let a part `O` of a union be exchanged for a part `O'` that looks the same from the
surface where it is glued on, and let the subgroups of two subspaces of `O` and `O'` correspond at
the points of the surface.  Then these subspaces have the same subgroups in the fundamental groups
of the unions.

## Main definitions

* `UniversalPairing.arcSubgroups`: the subgroups that belong to a map.
* `UniversalPairing.ArcEquiv.groupEquiv`: the isomorphism of the fundamental groups at a point.

## Main results

* `UniversalPairing.IsFlatUnion.exists_exchange_arcs`: the exchange with its values on the part `O`.
* `UniversalPairing.IsFlatUnion.map_mem_arcSubgroups_iff`: the subgroups of the unions.
-/

open CategoryTheory Function

noncomputable section

namespace UniversalPairing

/-- **The subgroups that belong to a map**: the images of the fundamental group along all arcs. -/
def arcSubgroups {E P : Type*} [TopologicalSpace E] [TopologicalSpace P] (e : C(E, P)) (c : P) :
    Set (Subgroup (FundamentalGroup P c)) :=
  {D | ∃ (z : E) (γ : Path c (e z)), D = (peripheral e γ).range}

variable {S O O' B C C' E E' : Type} [TopologicalSpace S] [TopologicalSpace O] [TopologicalSpace O']
  [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace C'] [TopologicalSpace E]
  [TopologicalSpace E'] {σ : C(S, O)} {σ' : C(S, O')} {τ : C(S, B)} {i : C(O, C)} {j : C(B, C)}
  {i' : C(O', C')} {j' : C(B, C')} {b : B}

/-- The isomorphism of the fundamental groups of two parts at a point of the surface. -/
def ArcEquiv.groupEquiv (φ : ArcEquiv σ σ') (s : S) :
    FundamentalGroup O (σ s) ≃* FundamentalGroup O' (σ' s) where
  toEquiv := φ.toEquiv s s
  map_mul' x y := φ.map_comp y x

namespace IsFlatUnion

/-- The path in the union from a point of `B` to a point of the surface, as a point of `O`. -/
def seamPath (h : IsFlatUnion σ τ i j) {s : S} (β : Path b (τ s)) : Path (j b) (i (σ s)) :=
  (β.map j.continuous).cast rfl (DFunLike.congr_fun h.seam s)

/-- **The exchange with its values on the part `O`.** -/
theorem exists_exchange_arcs (φ : ArcEquiv σ σ') (h : IsFlatUnion σ τ i j)
    (h' : IsFlatUnion σ' τ i' j') (hσ : Injective σ) (hσ' : Injective σ')
    (hO : ∀ o, ∃ s, Joined (σ s) o) (hO' : ∀ o, ∃ s, Joined (σ' s) o) [PathConnectedSpace C]
    [PathConnectedSpace C'] (b : B) :
    ∃ ξ : FundamentalGroup C (j b) ≃* FundamentalGroup C' (j' b),
      (∀ l, ξ (FundamentalGroup.map j b l) = FundamentalGroup.map j' b l) ∧
      (∀ {G : Type} [Group G] (ρ : PathTransport C G) (ρ' : PathTransport C' G),
        ρ.comap j = ρ'.comap j' → φ.SameMark (ρ.comap i) (ρ'.comap i') →
          ∀ c, ρ.holonomyHom (j b) c = ρ'.holonomyHom (j' b) (ξ c)) ∧
      ∀ {s} (β : Path b (τ s)) d, ξ (peripheral i (h.seamPath β) d) =
        peripheral i' (h'.seamPath β) (φ.groupEquiv s d) := by
  obtain ⟨ξ, hξ, H⟩ := exists_exchange φ h h' hσ hσ' hO hO' b
  refine ⟨ξ, hξ, H, fun {s} β d => ?_⟩
  obtain ⟨θ', hθ'⟩ := PathTransport.exists_holonomyHom_eq (j' b) (MonoidHom.id _)
  obtain ⟨μ, hμ⟩ := φ.exists_sameMark hσ hO (θ'.comap i')
  obtain ⟨θ, ⟨hθi, hθj⟩, -⟩ := h.existsUnique μ (θ'.comap j') (by
    rw [hμ.comap_eq, ← PathTransport.comap_comp, ← PathTransport.comap_comp, h'.seam])
  have hmark : φ.SameMark (θ.comap i) (θ'.comap i') := by rwa [hθi]
  have h1 := H θ θ' hθj hmark (peripheral i (h.seamPath β) d)
  rw [hθ'] at h1
  refine h1.symm.trans (Eq.trans ?_ (DFunLike.congr_fun hθ' _))
  have hval : ∀ {P : Type} [TopologicalSpace P] (ρ : PathTransport P (FundamentalGroup C' (j' b)))
      (x : P) (c : FundamentalGroup P x), ρ.holonomyHom x c = (arrowValue ρ c)⁻¹ := fun ρ x c => by
    induction c using Quotient.inductionOn with
    | _ γ => rfl
  have hpath : θ.toFun (h.seamPath β) = θ'.toFun (h'.seamPath β) := by
    have h1 : θ.toFun (h.seamPath β) = (θ.comap j).toFun β := θ.toFun_congr _ _ fun _ => rfl
    have h2 : θ'.toFun (h'.seamPath β) = (θ'.comap j').toFun β := θ'.toFun_congr _ _ fun _ => rfl
    rw [h1, h2, hθj]
  refine (holonomyHom_peripheral θ i _ d).trans
    (Eq.trans ?_ (holonomyHom_peripheral θ' i' _ (φ.groupEquiv s d)).symm)
  rw [hpath, hval, hval, hmark s s d]
  rfl

variable {e : C(E, O)} {e' : C(E', O')} {φ : ArcEquiv σ σ'}

/-- The subgroups of a subspace of `O` go to those of a subspace of `O'`, if this holds at the
points of the surface. -/
theorem map_mem_arcSubgroups (h : IsFlatUnion σ τ i j) (h' : IsFlatUnion σ' τ i' j')
    (hO : ∀ o, ∃ s, Joined (σ s) o) [PathConnectedSpace B]
    {ξ : FundamentalGroup C (j b) ≃* FundamentalGroup C' (j' b)}
    (hξ : ∀ {s} (β : Path b (τ s)) d, ξ (peripheral i (h.seamPath β) d) =
      peripheral i' (h'.seamPath β) (φ.groupEquiv s d))
    (he : ∀ s, ∀ D ∈ arcSubgroups e (σ s),
      D.map (φ.groupEquiv s).toMonoidHom ∈ arcSubgroups e' (σ' s))
    {D : Subgroup (FundamentalGroup C (j b))} (hD : D ∈ arcSubgroups (i.comp e) (j b)) :
    D.map ξ.toMonoidHom ∈ arcSubgroups (i'.comp e') (j' b) := by
  obtain ⟨z, γ, rfl⟩ := hD
  obtain ⟨s, ⟨δ⟩⟩ := hO (e z)
  obtain ⟨β⟩ := PathConnectedSpace.joined b (τ s)
  obtain ⟨z', δ', hδ'⟩ := he s _ ⟨z, δ, rfl⟩
  let k : FundamentalGroup C (j b) := FundamentalGroup.fromPath
    (.mk (((h.seamPath β).trans (δ.map i.continuous)).trans γ.symm))
  obtain ⟨γ', hγ'⟩ := exists_peripheral_eq_conj (i'.comp e') (s := z')
    ((h'.seamPath β).trans (δ'.map i'.continuous)) (ξ k)
  have key : ∀ c c', φ.groupEquiv s (peripheral e δ c) = peripheral e' δ' c' →
      ξ (peripheral (i.comp e) (s := z) γ c) = peripheral (i'.comp e') (s := z') γ' c' := by
    intro c c' hc
    rw [peripheral_eq_conj (i.comp e) (s := z) ((h.seamPath β).trans (δ.map i.continuous)) γ, hγ',
      ← peripheral_peripheral, ← peripheral_peripheral, map_mul, map_mul, map_inv, hξ, hc]
  refine ⟨z', γ', Subgroup.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    obtain ⟨c', hc⟩ := hδ'.le ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c', (key c c' hc.symm).symm⟩
  · rintro ⟨c', rfl⟩
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hδ'.ge ⟨c', rfl⟩
    exact ⟨_, ⟨c, rfl⟩, key c c' hc⟩

/-- **The subgroups of a subspace of `O` in the union** are those of a subspace of `O'`, if this
holds at the points of the surface. -/
theorem map_mem_arcSubgroups_iff (h : IsFlatUnion σ τ i j) (h' : IsFlatUnion σ' τ i' j')
    (hO : ∀ o, ∃ s, Joined (σ s) o) (hO' : ∀ o, ∃ s, Joined (σ' s) o) [PathConnectedSpace B]
    {ξ : FundamentalGroup C (j b) ≃* FundamentalGroup C' (j' b)}
    (hξ : ∀ {s} (β : Path b (τ s)) d, ξ (peripheral i (h.seamPath β) d) =
      peripheral i' (h'.seamPath β) (φ.groupEquiv s d))
    (he : ∀ s D, D.map (φ.groupEquiv s).toMonoidHom ∈ arcSubgroups e' (σ' s) ↔
      D ∈ arcSubgroups e (σ s)) {D : Subgroup (FundamentalGroup C (j b))} :
    D.map ξ.toMonoidHom ∈ arcSubgroups (i'.comp e') (j' b) ↔ D ∈ arcSubgroups (i.comp e) (j b) := by
  have hmap : ∀ {G H : Type} [Group G] [Group H] (f : G ≃* H) (D : Subgroup G),
      (D.map f.toMonoidHom).map f.symm.toMonoidHom = D := fun f D => by
    rw [Subgroup.map_map, show f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id _ from
      MonoidHom.ext f.symm_apply_apply, Subgroup.map_id]
  refine ⟨fun hD => ?_, map_mem_arcSubgroups h h' hO hξ fun s D => (he s D).2⟩
  have h1 := map_mem_arcSubgroups (φ := φ.symm) (ξ := ξ.symm) (e := e') (e' := e) h' h hO'
    (fun {s} β d => ξ.symm_apply_eq.2 ?_) (fun s D hD => ?_) hD
  · rwa [hmap] at h1
  · rw [hξ]
    exact congrArg (peripheral i' (h'.seamPath β)) ((φ.groupEquiv s).apply_symm_apply d).symm
  · refine (he s _).1 ?_
    rwa [show D = _ from (hmap (φ.groupEquiv s).symm D).symm] at hD

end IsFlatUnion

end UniversalPairing
