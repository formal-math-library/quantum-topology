import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.CoverLift

/-!
# Double covers of open parts of a closed four-manifold

A map from an open part of a closed four-manifold to the circle has a double cover of square roots.
We consider such a cover as an open part of another closed four-manifold, and lift maps which only
move points of a compact set of the open part.

## Main definitions

* `HandleCalculus.Gompf.RootCover`: the double covers.
* `HandleCalculus.Gompf.RootCover.liftSet`: the part of the cover over a set.
* `HandleCalculus.Gompf.RootCover.root`, `HandleCalculus.Gompf.RootCover.deck`: the square root on
  the cover, and the deck transformation.
* `HandleCalculus.Gompf.RootCover.Lift`: a map of the closed manifold that lifts a given one.

## Main results

* `HandleCalculus.Gompf.RootCover.nonempty_lift`: existence of lifts.
* `HandleCalculus.Gompf.RootCover.Lift.preimage_liftSet`: preimages under a lift.
-/

open Set Topology
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Gompf

/-- A **double cover** of an open set of `M` by the square roots of a map to the circle, as an open
part of `Z`. -/
structure RootCover (M Z : ClosedFour) where
  /-- The open set. -/
  base : Set M.carrier
  isOpen_base : IsOpen base
  /-- The map to the circle. -/
  value : M.carrier → Circle
  continuousOn_value : ContinuousOn value base
  /-- The cover as a part of `Z`. -/
  incl : {q : M.carrier × Circle // q.1 ∈ base ∧ q.2 ^ 2 = value q.1} → Z.carrier
  isOpenEmbedding_incl : IsOpenEmbedding incl
  /-- The projection of the cover, as a map of `Z`. -/
  proj : C(Z.carrier, M.carrier)
  proj_incl : ∀ q, proj (incl q) = q.1.1
  isLocalDiffeomorphAt_proj : ∀ q, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ proj (incl q)
  preservesAt_proj : ∀ q, Z.orientation.PreservesAt M.orientation proj (incl q)

namespace RootCover

variable {M Z : ClosedFour} (c : RootCover M Z) {A : Set M.carrier}

/-- The part of the cover over a set. -/
def liftSet (A : Set M.carrier) : Set Z.carrier := c.incl '' {q | q.1.1 ∈ A}

/-- The points of the cover over a set. -/
theorem incl_mem_liftSet {q : {q : M.carrier × Circle // q.1 ∈ c.base ∧ q.2 ^ 2 = c.value q.1}} :
    c.incl q ∈ c.liftSet A ↔ q.1.1 ∈ A :=
  c.isOpenEmbedding_incl.injective.mem_set_image

/-- The part over an open set is open. -/
theorem isOpen_liftSet (hA : IsOpen A) : IsOpen (c.liftSet A) :=
  c.isOpenEmbedding_incl.isOpenMap _ (hA.preimage (continuous_fst.comp continuous_subtype_val))

variable (A)

/-- The coordinates of the points of the cover over a set: the point of `M` and the root. -/
def coords : C(c.liftSet A, {q : M.carrier × Circle // q.1 ∈ c.base ∧ q.2 ^ 2 = c.value q.1}) :=
  (c.isOpenEmbedding_incl.isEmbedding.toHomeomorph.symm : C(range c.incl, _)).comp
    ⟨inclusion (image_subset_range _ _), continuous_inclusion _⟩

theorem incl_coords (z : c.liftSet A) : c.incl (c.coords A z) = z :=
  congrArg Subtype.val (c.isOpenEmbedding_incl.isEmbedding.toHomeomorph.apply_symm_apply _)

/-- The square root of the map to the circle on the cover. -/
def root : C(c.liftSet A, Circle) := ⟨fun z => (c.coords A z).1.2, by fun_prop⟩

theorem proj_eq (z : c.liftSet A) : c.proj z = (c.coords A z).1.1 := by
  conv_lhs => rw [← c.incl_coords A z]
  exact c.proj_incl _

theorem proj_mem (z : c.liftSet A) : c.proj z ∈ A := by
  rw [proj_eq]
  exact c.incl_mem_liftSet.1 ((c.incl_coords A z).symm ▸ z.2)

theorem proj_mem_base (z : c.liftSet A) : c.proj z ∈ c.base :=
  (c.proj_eq A z).symm ▸ (c.coords A z).2.1

theorem root_sq (z : c.liftSet A) : c.root A z ^ 2 = c.value (c.proj z) :=
  (c.coords A z).2.2.trans (congrArg _ (c.proj_eq A z).symm)

/-- The deck transformation, which exchanges the two roots. -/
def deck : C(c.liftSet A, c.liftSet A) where
  toFun z := ⟨c.incl ⟨((c.coords A z).1.1, -(c.coords A z).1.2), (c.coords A z).2.1, by
    rw [neg_sq, (c.coords A z).2.2]⟩, c.incl_mem_liftSet.2 (c.proj_eq A z ▸ c.proj_mem A z)⟩
  continuous_toFun := (c.isOpenEmbedding_incl.continuous.comp (by fun_prop)).subtype_mk _

theorem proj_deck (z : c.liftSet A) : c.proj (c.deck A z) = c.proj z :=
  (c.proj_incl _).trans (c.proj_eq A z).symm

theorem root_deck (z : c.liftSet A) : c.root A (c.deck A z) = -c.root A z := by
  have h : c.coords A (c.deck A z) = ⟨((c.coords A z).1.1, -(c.coords A z).1.2), _⟩ :=
    c.isOpenEmbedding_incl.injective (c.incl_coords A _)
  exact congrArg (fun q => q.1.2) h

variable {A}

/-- A map of `Z` that lifts the map `f` of `M` on the cover, with a homotopy from the identity which
moves only points over a compact set. -/
structure Lift (f : M.carrier → M.carrier) where
  /-- The lifted map. -/
  map : C(Z.carrier, Z.carrier)
  /-- The change of the root. -/
  factor : M.carrier → Circle
  continuousOn_factor : ContinuousOn factor c.base
  map_incl : ∀ q, ∃ h, map (c.incl q) = c.incl ⟨(f q.1.1, factor q.1.1 * q.1.2), h⟩
  map_eq : ∀ z ∉ range c.incl, map z = z
  /-- A compact set that contains the points which are moved. -/
  support : Set M.carrier
  isCompact_support : IsCompact support
  support_subset : support ⊆ c.base
  exists_homotopy : ∃ F : C(I × Z.carrier, Z.carrier), (∀ z, F (0, z) = z) ∧
    (∀ z, F (1, z) = map z) ∧ (∀ t, ∀ z ∉ c.liftSet support, F (t, z) = z) ∧
    ∀ t, ∀ z ∈ c.liftSet support, F (t, z) ∈ c.liftSet support

variable {c}

/-- **Existence of lifts**, for the end of a homotopy from the identity that moves only points of a
compact part of the base, within this part. -/
theorem nonempty_lift {K : Set M.carrier} (hK : IsCompact K) (hKO : K ⊆ c.base)
    {H : C(I × M.carrier, M.carrier)} (hH0 : ∀ x, H (0, x) = x)
    (hHK : ∀ t, ∀ x ∉ K, H (t, x) = x) (hH : ∀ t, ∀ x ∈ K, H (t, x) ∈ K) :
    ∃ L : c.Lift fun x => H (1, x), L.support = K := by
  obtain ⟨F, ρ, hF0, hFK, -, -, hρ, hF⟩ := exists_coverLift c.continuousOn_value
    c.isOpenEmbedding_incl hK hKO hH0 hHK hH
  refine ⟨⟨F.curry 1, fun x => ρ (1, x),
    hρ.comp (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩, fun q => hF 1 q,
    fun z hz => hFK 1 z fun h => hz (image_subset_range _ _ h), K, hK, hKO,
    F, hF0, fun _ => rfl, hFK, ?_⟩, rfl⟩
  rintro t _ ⟨q, hq, rfl⟩
  obtain ⟨h, e⟩ := hF t q
  rw [e]
  exact c.incl_mem_liftSet.2 (hH t _ hq)

namespace Lift

variable {f : M.carrier → M.carrier} (L : c.Lift f)

/-- A lift is homotopic to the identity. -/
theorem homotopic_id : L.map.Homotopic (.id _) := by
  obtain ⟨F, h0, h1, -⟩ := L.exists_homotopy
  exact .symm ⟨⟨F, h0, h1⟩⟩

/-- The preimage of the part of the cover over a set. -/
theorem preimage_liftSet (A : Set M.carrier) : L.map ⁻¹' c.liftSet A = c.liftSet (f ⁻¹' A) := by
  ext z
  by_cases hz : z ∈ range c.incl
  · obtain ⟨q, rfl⟩ := hz
    obtain ⟨h, e⟩ := L.map_incl q
    rw [mem_preimage, e, incl_mem_liftSet, incl_mem_liftSet]
    rfl
  · rw [mem_preimage, L.map_eq z hz]
    exact iff_of_false (fun h => hz (image_subset_range _ _ h))
      fun h => hz (image_subset_range _ _ h)

end Lift

end RootCover

end HandleCalculus.Gompf
