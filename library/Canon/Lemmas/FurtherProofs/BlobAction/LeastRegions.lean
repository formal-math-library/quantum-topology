import Canon.Lemmas.FurtherProofs.BlobAction.RegionChains

/-!
# The least region of a diagram

A field that splits along a configuration of blobs determines a least region that contains both: the
outermost blobs, and the field outside them.  So the blob complex is the homotopy colimit of the
chains of the regions.

## Main definitions

* `PLBlob.Region.least h`: the least region.
* `FurtherProofs.BlobAction.regionsIn C`: the regions whose fields have boundary values in `C`.

## Main results

* `FurtherProofs.BlobAction.contractsBelow_regionChains`: the resolution of the chains of the
  regions is contractible.
-/

noncomputable section

namespace PLBlob

namespace Region

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)} {Q : Finset (Blob X)}
  {x : S.Field X}

open scoped Classical in
/-- The outermost blobs of a configuration, with a field that splits along it. -/
def outermost (h : S.IsCut Q x) : Region S X where
  blobs := Q.filter fun b => Maximal (· ∈ Q) b
  isAntichain _ ha _ hb hab hle := hab <| (Finset.mem_filter.1 ha).2.eq_of_le
    (Finset.mem_filter.1 hb).1 hle
  field := x
  isCut := h.mono (Finset.filter_subset _ _)

theorem isInside_outermost (h : S.IsCut Q x) : (outermost h).IsInside Q x := by
  classical
  refine ⟨fun b hb => ?_, h.mono (Finset.union_subset subset_rfl (Finset.filter_subset _ _)), .refl⟩
  obtain ⟨d, hbd, hd⟩ := Q.exists_le_maximal hb
  exact ⟨d, Finset.mem_filter.2 ⟨hd.1, hd⟩, hbd⟩

theorem outermost_le_iff (h : S.IsCut Q x) {v : Region S X} :
    outermost h ≤ v ↔ v.IsInside Q x := by
  classical
  exact ⟨fun h' => (isInside_outermost h).trans h', fun h' => h'.mono (Finset.filter_subset _ _)⟩

/-- **The least region** that contains a field that splits along a configuration. -/
def least (h : S.IsCut Q x) : Region S X :=
  ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) (outermost h))

theorem least_le_iff (h : S.IsCut Q x) {v : Region S X} : least h ≤ v ↔ v.IsInside Q x := by
  have h' : AntisymmRel (· ≤ ·) (least h) (outermost h) := Quotient.exact
    (toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (toAntisymmetrization _ (outermost h)))
  rw [← outermost_le_iff h]
  exact ⟨h'.2.trans, h'.1.trans⟩

theorem bd_least (h : S.IsCut Q x) : S.bd (least h).field = S.bd x :=
  ((least_le_iff h).1 le_rfl).bd_eq.symm

/-- The least region does not change with the field on an innermost blob. -/
theorem least_replace (h : S.IsCut Q x) {t : Blob X} (ht : Minimal (· ∈ Q) t) (e : S.Field t.ball) :
    least (h.replace ht e) = least h := by
  refine congrArg _ (Quotient.sound (show AntisymmRel (· ≤ ·) _ _ from ⟨?_, ?_⟩))
  · exact (outermost_le_iff _).2 ((isInside_outermost h).replace ht e)
  · refine (outermost_le_iff _).2 ?_
    have := (isInside_outermost (h.replace ht e)).replace ht (S.restrict t x)
    rwa [h.replace_replace ht rfl, h.replace_restrict_self ht] at this

end Region

end PLBlob

namespace FurtherProofs.BlobAction

open Opposite PLBlob PLBlob.LocalRelations Set

universe w

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]

section

variable {U : LocalRelations S K} {C : Set (S.Field X.boundary)} {Q : Finset (Blob X)}

theorem config_hom_ext {A : Type*} [AddCommGroup A] [Module K A]
    {f g : (U.labels C).obj (op Q) →ₗ[K] A}
    (h : ∀ x v, U.IsDiagram C Q x v → f (config U C Q x v) = g (config U C Q x v)) : f = g :=
  labels_hom_ext h

/-- The labelled diagrams decompose according to their least regions. -/
theorem exists_decomposition {ι : Type*} (r : {v : Region S X // S.bd v.field ∈ C} → ι)
    (Q : Finset (Blob X)) : ∃ τ : (U.labels C).obj (op Q) →ₗ[K] ι →₀ (U.labels C).obj (op Q),
      ∀ x v (h : U.IsDiagram C Q x v), τ (config U C Q x v) =
        .single (r ⟨.least h.1.1, (Region.bd_least _).symm ▸ h.1.2⟩) (config U C Q x v) := by
  classical
  let f (x : S.Field X) (v : ∀ b : Blob X, S.Field b.ball →₀ K) :
      ι →₀ (U.labels C).obj (op Q) :=
    if h : S.IsCut Q x ∧ S.bd x ∈ C then
      .single (r ⟨.least h.1, (Region.bd_least _).symm ▸ h.2⟩) (config U C Q x v) else 0
  have hf {x} (h : S.IsCut Q x ∧ S.bd x ∈ C) (v) : f x v =
      .single (r ⟨.least h.1, (Region.bd_least _).symm ▸ h.2⟩) (config U C Q x v) := dif_pos h
  have : U.IsMultilinear C Q f := fun x v hx => by
    refine ⟨fun v' h => ?_, fun t ht => ⟨fun e => ?_, ?_⟩⟩
    · rw [hf hx.1, hf hx.1, config_congr h]
    · have h' : S.bd (S.replace t e x) ∈ C := (S.bd_replace t e x).symm ▸ hx.1.2
      rw [hf hx.1, hf ⟨hx.1.1.replace ht e, h'⟩]
      refine congrArg₂ Finsupp.single (congrArg r (Subtype.ext (Region.least_replace _ ht e)))
        (diagram_replace hx ht e)
    · obtain ⟨g, hg⟩ := exists_linearMap hx ht
      exact ⟨Finsupp.lsingle (r _) ∘ₗ g, fun u => (congrArg _ (hg u)).trans (hf hx.1 _).symm⟩
  obtain ⟨τ, hτ⟩ := this.exists_lift
  exact ⟨τ, fun x v h => (hτ x v h).trans (hf h.1 v)⟩

/-- The regions whose fields have boundary values in `C`. -/
def regionsIn (C : Set (S.Field X.boundary)) : Set (WithTop (Region S X)) :=
  (↑) '' {v : Region S X | S.bd v.field ∈ C}

end

variable (U : LocalRelations S K) (C : Set (S.Field X.boundary))

/-- **The blob complex is the homotopy colimit of the chains of the regions.** -/
theorem contractsBelow_regionChains (p : WithTop (Region S X)) :
    ContractsBelow ((regionChains U C).resolution (regionsIn C)) p ⊤ := by
  choose τ hτ using exists_decomposition (U := U) (C := C)
    fun v => (⟨v.1, mem_image_of_mem _ v.2⟩ : regionsIn C)
  refine (tupleSection labelsBelow_mono res_mem_labelsBelow (S := regionsIn C) (τ := τ)
    (fun _ Q y _ q => ?_) (fun p Q y hy q hq => ?_) fun _ Q y _ => ?_).contractsBelow p
  · obtain ⟨_, v, hv, rfl⟩ := q
    have : (labelsIn U C v Q).mkQ ∘ₗ Finsupp.lapply ⟨v, mem_image_of_mem _ hv⟩ ∘ₗ τ Q = 0 :=
      config_hom_ext fun x w h => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hτ Q x w h]
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        rw [Finsupp.lapply_apply]
        rcases eq_or_ne (Region.least h.1.1) v with rfl | h'
        · rw [Finsupp.single_eq_same]
          exact config_mem_labelsIn ((Region.least_le_iff h.1.1).1 le_rfl) w
        · rw [Finsupp.single_eq_of_ne fun e => h' (WithTop.coe_injective
            (congrArg Subtype.val e)).symm]
          exact zero_mem _
    exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun this y)
  · induction p using WithTop.recTopCoe with
    | top => exact le_top
    | coe v =>
      by_contra h'
      refine hq (labelsIn_induction (N := LinearMap.ker (Finsupp.lapply q ∘ₗ τ Q))
        (fun x w hx h => ?_) hy)
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hτ Q x w h, Finsupp.lapply_apply,
        Finsupp.single_eq_of_ne]
      rintro rfl
      exact h' (WithTop.coe_le_coe.2 ((Region.least_le_iff h.1.1).2 hx))
  · refine LinearMap.congr_fun (f := Finsupp.lsum K (fun _ => .id) ∘ₗ τ Q) (g := .id)
      (config_hom_ext fun x w h => ?_) y
    rw [LinearMap.comp_apply, hτ Q x w h, Finsupp.lsum_single]

end FurtherProofs.BlobAction
