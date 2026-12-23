/-
Chains of surfaces with intervals in place of incoming circles.
-/
import Canon.ChainFactorization.OpenClosedCategory
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.OpenCircles.Annuli

/-!
# Intervals in place of incoming circles

Let `γ` have an interval from `b` to `b` in place of each circle of `α`.  The chains of surfaces
that start at `α` are those of the surfaces that start at `γ` and whose new intervals are alone on
their boundary circles.

## Main definitions

* `FurtherNotions.CircleCap.IsOpening`: isomorphisms of this kind.
* `FurtherNotions.CircleCap.annuli`: annuli between the intervals and the circles.

## Main results

* `FurtherNotions.CircleCap.isOpening_annuli`: gluing annuli to the circles is one.
-/

universe w u

namespace FurtherNotions.CircleCap

open ChainFactorization List
open ChainFactorization.CellList (boundaryChain glueChain relabelling)

/-- A function that takes relations to equations respects them. -/
theorem respectsRelations_of_eq {K : Type w} [CommRing K] {L : Type u} {d : ℤ}
    {α β : OpenClosedBoundary L} {M : Type*} [AddCommGroup M] [Module K M] {f : CellList α β → M}
    (h : ∀ l c l', l.IsNodal → CellRelation d l c l' → f l = (c : K) • f l') :
    RespectsRelations K d f := by
  refine fun l c l' hl h' => ⟨fun _ _ => h l c l' hl h', fun hn => ?_⟩
  obtain rfl : c = 0 := by_contra fun hc => hn ⟨h'.isNodal hl hc, h'.degree_eq hc⟩
  rw [h l 0 l' hl h', Int.cast_zero, zero_smul]

variable {K : Type w} [Field K] {L : Type u} {d : ℤ} {α β γ : OpenClosedBoundary L}

section Respects

variable {b : L} {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.numOpen} [IsEmpty (Fin γ.numClosed)]
  (h₁ : ∀ k, γ.src (e (.inl k)) = b ∧ γ.tgt (e (.inl k)) = b)
  (h₂ : ∀ k, γ.src (e (.inr k)) = α.src k ∧ γ.tgt (e (.inr k)) = α.tgt k)

include h₁ h₂

/-- The chain of a surface with intervals in place of incoming circles respects the relations. -/
theorem respectsRelations_openCircles :
    RespectsRelations K d fun l : CellList α β => chainClass K d (openCircles b e l) :=
  respectsRelations_of_eq fun _ _ _ hl h =>
    chainClass_eq_of_relation K d (isNodal_openCircles h₁ h₂ hl) (relation_openCircles h)

open scoped Classical in
/-- The chain of a surface with incoming circles in place of intervals respects the relations. -/
theorem respectsRelations_closeCircles : RespectsRelations K d fun l : CellList γ β =>
    if HasEntries l (Set.range fun k => e (.inl k)) then chainClass K d (closeCircles e l)
    else 0 := by
  refine respectsRelations_of_eq fun l c m hl h => ?_
  have h₀ (x : SurfaceChains K d α β) : ((0 : ℤ) : K) • x = 0 := by
    rw [Int.cast_zero]
    exact zero_smul K x
  by_cases hE : HasEntries l (Set.range fun k => e (.inl k))
  · have hl' := isNodal_closeCircles h₁ hl hE h₂
    rw [← openCircles_closeCircles h₁ hl hE] at h
    obtain ⟨m, rfl, hm⟩ := exists_relation_of_openCircles hl' h
    rw [if_pos hE, chainClass_eq_of_relation K d hl' hm]
    obtain rfl | hc := eq_or_ne c 0
    · rw [h₀, h₀]
    · have hm' := hm.isNodal hl' hc
      rw [if_pos (hasEntries_openCircles hm'), closeCircles_openCircles hm']
  · obtain rfl | hc := eq_or_ne c 0
    · rw [if_neg hE, h₀]
    · rw [if_neg hE, if_neg fun h' => hE (((isInvariant_hasEntries _).relation_iff hl h hc).1 h'),
        smul_zero]

end Respects

/-- The maps `T` are isomorphisms from the chains of surfaces that start at `α` to those of the
surfaces that start at `γ` and whose intervals in `I` are alone on their boundary circles.  They
respect gluing along open boundaries. -/
structure IsOpening [CharZero K] (I : Set (Fin γ.numOpen))
    (T : ∀ β, SurfaceChains K d α β →ₗ[K] SurfaceChains K d γ β) : Prop where
  injective β : Function.Injective (T β)
  boundary_eq β x : boundaryChain K d γ β (T β x) = T β (boundaryChain K d α β x)
  mem {β m x} : x ∈ chainsOfDegree K d α β m → T β x ∈ chainsOfDegree K d γ β m
  range_eq β : LinearMap.range (T β) = LinearMap.range (entriesProj I)
  glue {β δ} : β.numClosed = 0 → ∀ x y,
    T δ (glueChain K d α β δ x y) = glueChain K d γ β δ (T β x) y

section Annuli

variable [CharZero K]

/-- A strip for each interval and an annulus over an interval for each circle. -/
noncomputable def annuli (K : Type w) [Field K] [CharZero K] (d : ℤ) (b : L)
    (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.numOpen) : SurfaceChains K d γ α :=
  chainClass K d (openCircles b e (relabelling α α (Equiv.refl _) (Equiv.refl _)))

theorem annuli_mem (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.numOpen) (b : L) :
    annuli K d b e ∈ chainsOfDegree K d γ α 0 := by
  have h := chainClass_mem (K := K) (d := d)
    (openCircles b e (relabelling α α (Equiv.refl _) (Equiv.refl _)) : CellList γ α)
  rwa [degree_openCircles, CellList.degree_relabelling] at h

variable (hγ : γ.numClosed = 0) (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.numOpen)
  (b : L) (h₁ : ∀ k, γ.src (e (.inl k)) = b ∧ γ.tgt (e (.inl k)) = b)
  (h₂ : ∀ k, γ.src (e (.inr k)) = α.src k ∧ γ.tgt (e (.inr k)) = α.tgt k)

include hγ h₁ h₂

theorem boundaryChain_annuli : boundaryChain K d γ α (annuli K d b e) = 0 := by
  have : IsEmpty (Fin γ.numClosed) := hγ ▸ inferInstance
  have h : CellList.boundaryTerms d (relabelling α α (Equiv.refl _) (Equiv.refl _)) = [] :=
    CellList.boundaryTerms_relabelling (BoundaryIso.refl α) d
  rw [annuli, boundaryChain_chainClass (isNodal_openCircles h₁ h₂ (isNodal_relabelling_refl α)),
    CellList.boundarySum, boundaryTerms_openCircles, h]
  rfl

/-- Gluing annuli over intervals to the incoming circles of a surface. -/
theorem glueChain_annuli {l : CellList α β} (hl : l.IsNodal) :
    glueChain K d γ α β (annuli K d b e) (chainClass K d l) =
      chainClass K d (openCircles b e l) := by
  have : IsEmpty (Fin γ.numClosed) := hγ ▸ inferInstance
  have hid := isNodal_relabelling_refl α
  obtain ⟨F, hF, h₃, h₄⟩ := exists_glueTerms_openCircles h₁ h₂ hl d
  have h₅ : chainClass K d F = chainClass K d l := by
    have h := surfaceId_comp (chainClass K d l)
    rw [surfaceId, glueChain_chainClass hid hl, CellList.glueSum, h₃] at h
    simpa [signedSum] using h
  have h₆ := congrArg (liftChains _ (respectsRelations_openCircles (d := d) (β := β) h₁ h₂)) h₅
  rw [liftChains_chainClass _ hF, liftChains_chainClass _ hl] at h₆
  rw [annuli, glueChain_chainClass (isNodal_openCircles h₁ h₂ hid) hl, CellList.glueSum, h₄, ← h₆]
  simp [signedSum]

/-- **Gluing annuli over intervals to the incoming circles** turns the surfaces into those with an
interval in place of each circle that is alone on its boundary circle. -/
theorem isOpening_annuli : IsOpening (Set.range fun k => e (.inl k)) fun β =>
    glueChain K d γ α β (annuli K d b e) := by
  have : IsEmpty (Fin γ.numClosed) := hγ ▸ inferInstance
  let S (β) : SurfaceChains K d γ β →ₗ[K] SurfaceChains K d α β :=
    liftChains _ (respectsRelations_closeCircles h₁ h₂)
  have hS {β} {l : CellList γ β} (hl : l.IsNodal) : S β (chainClass K d l) = _ :=
    liftChains_chainClass _ hl
  have hST β : S β ∘ₗ glueChain K d γ α β (annuli K d b e) = LinearMap.id :=
    surfaceChains_ext fun l hl => by
      rw [LinearMap.comp_apply, glueChain_annuli hγ e b h₁ h₂ hl, hS (isNodal_openCircles h₁ h₂ hl),
        if_pos (hasEntries_openCircles hl), closeCircles_openCircles hl, LinearMap.id_apply]
  have hTS β : glueChain K d γ α β (annuli K d b e) ∘ₗ S β =
      entriesProj (Set.range fun k => e (.inl k)) :=
    surfaceChains_ext fun l hl => by
      rw [LinearMap.comp_apply, hS hl]
      by_cases h : HasEntries l (Set.range fun k => e (.inl k))
      · rw [if_pos h, glueChain_annuli hγ e b h₁ h₂ (isNodal_closeCircles h₁ hl h h₂),
          openCircles_closeCircles h₁ hl h]
        exact ((isInvariant_hasEntries _).proj_chainClass hl h).symm
      · rw [if_neg h, map_zero]
        exact ((isInvariant_hasEntries _).proj_chainClass_of_not hl h).symm
  have hST' β (x) : S β (glueChain K d γ α β (annuli K d b e) x) = x :=
    LinearMap.congr_fun (hST β) x
  refine ⟨fun β => Function.LeftInverse.injective (hST' β), fun β x => ?_,
    fun {β m x} hx => ?_, fun β => ?_, fun _ x y => (glueChain_assoc _ x y).symm⟩
  · refine LinearMap.congr_fun (f := boundaryChain K d γ β ∘ₗ glueChain K d γ α β (annuli K d b e))
      (g := glueChain K d γ α β (annuli K d b e) ∘ₗ boundaryChain K d α β)
      (surfaceChains_ext fun l _ => ?_) x
    rw [LinearMap.comp_apply, boundaryChain_glueChain _ (chainClass_mem l),
      boundaryChain_annuli hγ e b h₁ h₂, map_zero, LinearMap.zero_apply]
    exact add_eq_left.2 (smul_zero (M := K) (A := SurfaceChains K d γ β) _)
  · have := glueChain_mem (annuli_mem e b) hx
    rwa [zero_add] at this
  · rw [← hTS]
    refine le_antisymm ?_ (LinearMap.range_comp_le_range _ _)
    rintro _ ⟨x, rfl⟩
    exact ⟨glueChain K d γ α β (annuli K d b e) x, congrArg _ (hST' β x)⟩

/-- **Surfaces with incoming circles** correspond to surfaces with an interval in place of each
circle that is alone on its boundary circle. -/
theorem exists_isOpening : ∃ T : ∀ β, SurfaceChains K d α β →ₗ[K] SurfaceChains K d γ β,
    IsOpening (Set.range fun k => e (.inl k)) T :=
  ⟨_, isOpening_annuli hγ e b h₁ h₂⟩

end Annuli

/-- Without circles nothing has to be done. -/
theorem isOpening_id [CharZero K] :
    IsOpening (K := K) (d := d) (∅ : Set (Fin α.numOpen)) fun _ => LinearMap.id := by
  refine ⟨fun _ => Function.injective_id, fun _ _ => rfl, fun hx => hx, fun β => ?_,
    fun _ _ _ => rfl⟩
  refine congrArg LinearMap.range (surfaceChains_ext fun l hl => ?_)
  exact ((isInvariant_hasEntries _).proj_chainClass hl fun _ h => h.elim).symm

end FurtherNotions.CircleCap
