/-
Cohomology with compact supports as the reduced cohomology of the one-point compactification.
-/
import Canon.Lemmas.FurtherTheory.CompactSupportWeights.Basic
import Canon.Lemmas.RelativeCohomology.CofibreSequence
import Canon.Lemmas.SingularCohomology.SphereFactor
import Canon.Lemmas.StatementNotions.CompactSupport.PointLimit

/-!
# Compact supports and the one-point compactification

Let `M` be a Hausdorff space whose one-point compactification `M⁺` contracts at infinity.  The
homomorphism `H_c^i(M; ℚ) → H^i(M⁺; ℚ)` is injective, and its image consists of the classes that
vanish at the point at infinity.  So the cohomology with compact supports is the reduced
cohomology of `M⁺`.

## Main results

* `FurtherNotions.WeightFiltration.compactSupportToOnePoint_injective`.
* `FurtherNotions.WeightFiltration.range_compactSupportToOnePoint`.
-/

open AlgebraicTopology FurtherTheory Set StatementNotions TopologicalSpace

namespace FurtherNotions.WeightFiltration

/-- A class relative to a neighbourhood of a point at which the space contracts that is zero
absolutely is zero relative to a smaller neighbourhood. -/
theorem exists_map_id_eq_zero_of_contractsAt {Y : Type} [TopologicalSpace Y] {y : Y}
    (hy : ContractsAt y) {W : Set Y} (hW : IsOpen W) (hyW : y ∈ W) (i : ℕ)
    (d : relativeCohomology ℚ Y ℚ W i) (hd : relativeCohomology.forget ℚ Y ℚ W i d = 0) :
    ∃ W' : Set Y, IsOpen W' ∧ y ∈ W' ∧ ∃ h : MapsTo (ContinuousMap.id Y) W' W,
      relativeCohomology.map ℚ ℚ i (ContinuousMap.id Y) h d = 0 := by
  have hid : MapsTo (ContinuousMap.id Y) (∅ : Set Y) W := mapsTo_empty _ _
  have h0 : relativeCohomology.map ℚ ℚ i (ContinuousMap.id Y) hid d = 0 :=
    (relativeCohomology.forget_empty_bijective ℚ ℚ rfl i).1
      ((relativeCohomology.forget_map_id ℚ ℚ i hid d).trans (hd.trans (map_zero _).symm))
  cases i with
  | zero =>
    obtain rfl : d = 0 :=
      relativeCohomology.map_id_zero_injective ℚ ℚ hid (h0.trans (map_zero _).symm)
    exact ⟨W, hW, hyW, mapsTo_id W, map_zero _⟩
  | succ m =>
    obtain ⟨b, rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℚ ℚ m hid d h0
    obtain ⟨W', hW', hyW', hsub, H, hH0, hH1, -⟩ := hy W hW hyW
    let p : C(Y, ↥W) := .const Y ⟨y, hyW⟩
    have hp : MapsTo p (∅ : Set Y) (Subtype.val ⁻¹' ∅) := mapsTo_empty _ _
    have hι : MapsTo ((ContinuousMap.id Y).restrict W') (Subtype.val ⁻¹' (∅ : Set Y)) ∅ :=
      fun _ hx => hx
    have hpι : MapsTo (p.comp ((ContinuousMap.id Y).restrict W')) (Subtype.val ⁻¹' (∅ : Set Y))
      (Subtype.val ⁻¹' ∅) := fun _ hx => hx.elim
    have hT : MapsTo (⟨inclusion hsub, continuous_inclusion hsub⟩ : C(↥W', ↥W))
      (Subtype.val ⁻¹' (∅ : Set Y)) (Subtype.val ⁻¹' ∅) := fun _ hx => hx
    refine ⟨W', hW', hyW', hsub, ?_⟩
    rw [relativeCohomology.map_connecting ℚ ℚ (ContinuousMap.id Y) hsub
      ⟨inclusion hsub, continuous_inclusion hsub⟩ (fun _ => rfl) hT m b,
      relativeCohomology.map_eq_of_homotopy ℚ ℚ m hT hpι H (fun x => Subtype.ext (hH0 x))
        (fun x => Subtype.ext (hH1 x)) fun _ _ hx => hx.elim,
      ← relativeCohomology.map_map ℚ ℚ m p _ hp hι b hpι]
    exact relativeCohomology.connecting_map_restrict ℚ ℚ m hι _

variable {M : Type} [TopologicalSpace M]

/-- The open neighbourhoods of infinity are the complements of the compact sets. -/
theorem exists_compacts_of_infty_mem {W : Set (OnePoint M)} (hW : IsOpen W)
    (h : (OnePoint.infty : OnePoint M) ∈ W) :
    ∃ L : Compacts M, (OnePoint.some '' (L : Set M))ᶜ = W := by
  refine ⟨⟨(OnePoint.some ⁻¹' W)ᶜ, (OnePoint.isOpen_def.1 hW).1 h⟩, ?_⟩
  ext x
  induction x using OnePoint.rec with
  | infty => exact iff_of_true OnePoint.infty_notMem_image_coe h
  | coe x =>
    show (x : OnePoint M) ∉ OnePoint.some '' (OnePoint.some ⁻¹' W)ᶜ ↔ _
    rw [OnePoint.coe_injective.mem_set_image]
    exact not_not

variable [T2Space M]

/-- Every class with compact supports comes from a class of the one-point compactification that
is relative to the complement of a compact set. -/
theorem exists_ι_map_coe_eq (i : ℕ) (z : compactSupportCohomology ℚ M ℚ i) :
    ∃ (K : Compacts M) (d : relativeCohomology ℚ (OnePoint M) ℚ (OnePoint.some '' (K : Set M))ᶜ i),
      compactSupportCohomology.ι ℚ ℚ i K (relativeCohomology.map ℚ ℚ i OnePointExcision.coe
        (OnePointExcision.mapsTo_coe (K : Set M)) d) = z := by
  classical
  obtain ⟨K, c, rfl⟩ := Module.DirectLimit.exists_of z
  obtain ⟨d, rfl⟩ := (OnePointExcision.bijective_map_coe ℚ ℚ i K).2 c
  exact ⟨K, d, rfl⟩

/-- Where the one-point compactification contracts at infinity, the cohomology with compact
supports embeds into its cohomology. -/
theorem compactSupportToOnePoint_injective (h : ContractsAt (OnePoint.infty : OnePoint M))
    (i : ℕ) : Function.Injective (compactSupportToOnePoint M i) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨K, d, rfl⟩ := exists_ι_map_coe_eq i z
  rw [compactSupportToOnePoint_ι, onePointClass_map_coe] at hz
  obtain ⟨W, hW, hmem, hsub, hd⟩ := exists_map_id_eq_zero_of_contractsAt h
    (OnePoint.isClosed_image_coe.2 ⟨K.isCompact.isClosed, K.isCompact⟩).isOpen_compl
    OnePoint.infty_notMem_image_coe i d hz
  obtain ⟨L, rfl⟩ := exists_compacts_of_infty_mem hW hmem
  have hKL : K ≤ L := fun x hx => by_contra fun hL =>
    hsub (x := (x : OnePoint M)) (fun ⟨_, hy, he⟩ => hL (OnePoint.coe_injective he ▸ hy))
      (mem_image_of_mem _ hx)
  have key : relativeCohomology.complRestrict ℚ ℚ i (SetLike.coe_subset_coe.2 hKL)
        (relativeCohomology.map ℚ ℚ i OnePointExcision.coe
          (OnePointExcision.mapsTo_coe (K : Set M)) d) =
      relativeCohomology.map ℚ ℚ i OnePointExcision.coe
        (OnePointExcision.mapsTo_coe (L : Set M))
        (relativeCohomology.map ℚ ℚ i (ContinuousMap.id _) hsub d) := by
    induction d using Submodule.Quotient.induction_on with
    | _ φ => rfl
  rw [hd, map_zero] at key
  exact (Module.DirectLimit.of_f (hij := hKL)).symm.trans
    ((congrArg (compactSupportCohomology.ι ℚ ℚ i L) key).trans (map_zero _))

/-- Where the one-point compactification contracts at infinity, the classes that come from
compact supports are those that vanish at the point at infinity. -/
theorem range_compactSupportToOnePoint (h : ContractsAt (OnePoint.infty : OnePoint M)) (i : ℕ) :
    LinearMap.range (compactSupportToOnePoint M i) = LinearMap.ker
      (singularCohomologyB.map ℚ ℚ i (ContinuousMap.const Unit (OnePoint.infty : OnePoint M))) := by
  ext d
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨K, e, rfl⟩ := exists_ι_map_coe_eq i z
    rw [compactSupportToOnePoint_ι, onePointClass_map_coe]
    have h0 := congrArg (singularCohomologyB.map ℚ ℚ i (ContinuousMap.const Unit
      (⟨OnePoint.infty, OnePoint.infty_notMem_image_coe⟩ : ↥(OnePoint.some '' (K : Set M))ᶜ)))
      (relativeCohomology.map_restrict_forget ℚ ℚ _ i e)
    rwa [singularCohomologyB.map_map, map_zero] at h0
  · intro hd
    obtain ⟨W, hW, hmem, -, H, h0, h1, -⟩ := h univ isOpen_univ trivial
    obtain ⟨L, rfl⟩ := exists_compacts_of_infty_mem hW hmem
    refine exists_compactSupportToOnePoint_eq i L d ?_
    have hH : ((ContinuousMap.id (OnePoint M)).restrict (OnePoint.some '' (L : Set M))ᶜ).Homotopic
        ((ContinuousMap.const Unit (OnePoint.infty : OnePoint M)).comp (.const _ ())) :=
      ⟨⟨⟨fun q => (H q : OnePoint M), by fun_prop⟩, h0, h1⟩⟩
    rw [singularCohomologyB.map_apply_eq_of_homotopic i hH, ← singularCohomologyB.map_map,
      LinearMap.mem_ker.1 hd, map_zero]

end FurtherNotions.WeightFiltration
