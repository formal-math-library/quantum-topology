/-
The skeins of the radical act by zero on the space of a surface with banded points.
-/
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.PuncturedSurface
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.OperatorMap
import Canon.Lemmas.FurtherNotions.PointAction.ThinPlanes

/-!
# The radical acts by zero

The skeins of the thickened surface without the intervals of banded points act on the space of the
surface with these points.  A skein which lies in the radical as a skein of the thickened surface
without the centres acts by zero.

## Main results

* `FurtherNotions.PointAction.radical_le_ker_markedMap`: the radical acts by zero.
-/

open scoped Manifold ContDiff
open BordismB Function FurtherNotions.ColouredCylinder Set Skein TopologicalSpace WRT

noncomputable section

namespace FurtherNotions.PointAction

variable {S : ExtendedSurface} [ConnectedSpace S.surface.carrier] {P : BandedPoints S} {p : ℕ}
  (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p) (hP : (markedPoints P).Nonempty)
include hP

include hp hA in
/-- A skein of the thickened surface without the intervals which lies in the radical of the
thickened surface without their centres has the value zero in every closed 3-manifold, with every
framed link off it. -/
theorem value_eq_zero_of_mem_radical {x : SkeinModule (offOrientation P) ℂ A}
    (hx : offEquiv P A x ∈ QuantumRep.radical (markedOrientation P) A) {E E' : ExtendedSurface}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] {Z : ExtendedBordismB E E'}
    {Φ : SkeinModule Z.toBordismB.orientation ℂ A →ₗ[ℂ] ℂ}
    (hΦ : ∀ K, IsExtendedValue p A Z K (Φ (SkeinModule.mk Z.toBordismB.orientation ℂ A K)))
    {κ : QuantumRep.punctured (intervalSet P) × ℝ → Z.toBordismB.carrier}
    (hκ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ κ) (hκi : Injective κ)
    (hκo : (offOrientation P).Preserves Z.toBordismB.orientation κ)
    {J : FramedLink (𝓡∂ (2 + 1)) Z.toBordismB.carrier}
    (hd : Disjoint (range κ) (J : Set Z.toBordismB.carrier)) :
    Φ (SkeinModule.unionRight (offOrientation P) Z.toBordismB.orientation ℂ A κ J x) = 0 := by
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (SkeinModule.span_range_mk (offOrientation P) ℂ A ▸ Submodule.mem_top :
      x ∈ Submodule.span ℂ (range (SkeinModule.mk (offOrientation P) ℂ A)))
  -- the embedding of the surface without the centres
  let v : QuantumRep.punctured (intervalSet P) × ℝ → S.surface.carrier := fun q => q.1
  have hv : Continuous v := continuous_subtype_val.comp continuous_fst
  have hoff : ∀ {y}, y ∈ QuantumRep.punctured (intervalSet P) ↔ y ∉ intervalSet P := fun {y} => by
    rw [QuantumRep.mem_punctured, (isClosed_intervalSet P).closure_eq]
  have hoffM : ∀ x : QuantumRep.punctured (markedPoints P),
      (x : S.surface.carrier) ∉ markedPoints P := fun x h => x.2 (subset_closure h)
  obtain ⟨s, hsd, hso, hsi, hsI, hsK⟩ := exists_fill_intervals P
    (K := ⋃ L ∈ a.support, v '' (L : Set (QuantumRep.punctured (intervalSet P) × ℝ)))
    (a.support.finite_toSet.isCompact_biUnion fun L _ => L.isCompact_coe.image hv).isClosed (by
      rw [disjoint_left]
      intro y hy
      obtain ⟨L, -, q, -, rfl⟩ := mem_iUnion₂.1 hy
      exact hoff.1 q.1.2)
  let s' : QuantumRep.punctured (markedPoints P) → QuantumRep.punctured (intervalSet P) :=
    fun x => ⟨s x, hoff.2 (hsI x (hoffM x))⟩
  have hs' : ContMDiff (𝓡 2) (𝓡 2) ∞ s' := (ContMDiff.subtypeVal_comp_iff _ s').1 fun x =>
    (hsd x (hoffM x)).contMDiffAt.comp x (contMDiff_subtype_val x)
  have hso' : (S.surface.orientation.restrictOpens
      (QuantumRep.punctured (markedPoints P))).Preserves
        (S.surface.orientation.restrictOpens (QuantumRep.punctured (intervalSet P))) s' :=
    Manifold.Orientation.preserves_restrictOpens_of_comp (j := s) (fun _ => rfl)
      (fun x => (hs' x).mdifferentiableAt (by simp))
      (fun x hx => (hsd x (hoffM ⟨x, hx⟩)).mdifferentiableAt (by simp))
      fun x hx => hso x (hoffM ⟨x, hx⟩)
  have hsi' : Injective s' := fun x y h =>
    Subtype.ext (hsi (hoffM x) (hoffM y) (congrArg Subtype.val h))
  have hc := hκ.comp (contMDiff_prodMap_id hs')
  have hci := hκi.comp (hsi'.prodMap (injective_id (α := ℝ)))
  have hco : (markedOrientation P).Preserves Z.toBordismB.orientation (κ ∘ Prod.map s' id) :=
    fun q => (hκo _).comp (preserves_prodMap_id_of_contMDiff hs' hso' q)
    (hκ.mdifferentiable (by simp) _) ((contMDiff_prodMap_id hs').mdifferentiable (by simp) q)
  have hdc : Disjoint (range (κ ∘ Prod.map s' id)) (J : Set Z.toBordismB.carrier) :=
    hd.mono_left (range_comp_subset_range _ _)
  refine Eq.trans (congrArg Φ ?_) (value_punctured_eq_zero S.surface (finite_markedPoints P) hP hp
    hA hx hΦ hc hci hco hdc)
  obtain ⟨hi, hii, hio⟩ := offInclusion_embedding P
  rw [Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [map_smul, map_smul, map_smul, show offEquiv P A (SkeinModule.mk _ ℂ A L) =
    SkeinModule.mk _ ℂ A (L.map (offInclusion P)) from SkeinModule.map_mk hi hii hio L,
    SkeinModule.unionRight_mk hκ hκi hκo hd, SkeinModule.unionRight_mk hc hci hco hdc]
  refine congrArg _ (congrArg _ (FramedLink.ext ?_))
  rw [FramedLink.coe_map_union hκ hκi hκo L hd, FramedLink.coe_map_union hc hci hco _ hdc,
    FramedLink.coe_map hi hii hio, image_image]
  refine congrArg (· ∪ _) (image_congr fun q hq => congrArg κ (Prod.ext (Subtype.ext ?_) rfl))
  exact (hsK q.1 (mem_biUnion hL (mem_image_of_mem v hq))).symm

/-- A skein of the thickened surface without the intervals acts by zero if it lies in the radical of
the thickened surface without their centres. -/
theorem pointMap_eq_zero_of_mem_radical {x : SkeinModule (offOrientation P) ℂ A}
    (hx : offEquiv P A x ∈ QuantumRep.radical (markedOrientation P) A) :
    pointMap hp hA P x = 0 :=
  pointMap_eq_zero_of_value hp hA fun _ _ _ _ _ _ hΦ _ hκ hκi hκo _ hd =>
    value_eq_zero_of_mem_radical hp hA hP hx hΦ hκ hκi hκo hd

/-- **The radical acts by zero** on the space of a connected surface with banded points. -/
theorem radical_le_ker_markedMap :
    QuantumRep.radical (markedOrientation P) A ≤ LinearMap.ker (markedMap P hp hA) := fun y hy => by
  obtain ⟨x, rfl⟩ := (offEquiv P A).surjective y
  rw [LinearMap.mem_ker, markedMap_offEquiv]
  exact pointMap_eq_zero_of_mem_radical hp hA hP hy

end FurtherNotions.PointAction
