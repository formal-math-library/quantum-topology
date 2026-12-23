/-
Gluings of oriented bordisms of any dimension in the two parts of the library.
-/
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.Lemmas.Links.Proofs.Bordism.Model

/-!
# Gluings of bordisms in the two parts of the library

A gluing of two bordisms, in the sense of the recognition principle `BordismB.IsGluing`, is
equivalent to the composite `Canon.Bordism.comp` of the same two bordisms over the other model.

## Main results

* `Published.Links.Bordism.isEquivalent_comp_toOther`: the comparison with the composite.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB

noncomputable section

namespace Published.Links.Bordism

variable {m : ℕ}

/-- A point of a bordism as a point of the same bordism over the other model. -/
def point {M N : ClosedOrientedManifold m} (W : BordismB M N) : W.carrier ≃ (toOther W).carrier :=
  (toOtherDiffeomorph W).toEquiv

/-- Off the outgoing boundary, in the two ways of writing it. -/
theorem notMem_outSeam_iff {M N : ClosedOrientedManifold m} (W : BordismB M N) (w : W.carrier) :
    w ∉ W.outCollar '' {p | p.1.1 0 = 0} ↔
      point W w ∉ range fun y => (toOther W).outCollar (y, 0) := by
  rw [IsGluing.mem_outSeam_iff]
  simp only [mem_range, comp_apply, Prod.swap, halfLineMk_zero]
  exact not_congr (exists_congr fun y => ⟨fun h => congrArg _ h.symm,
    fun h => ((point W).injective h).symm⟩)

/-- Off the incoming boundary, in the two ways of writing it. -/
theorem notMem_inSeam_iff {M N : ClosedOrientedManifold m} (W : BordismB M N) (w : W.carrier) :
    w ∉ W.inCollar '' {p | p.1.1 0 = 0} ↔
      point W w ∉ range fun y => (toOther W).inCollar (y, 0) := by
  rw [IsGluing.mem_inSeam_iff]
  simp only [mem_range, comp_apply, Prod.swap, halfLineMk_zero]
  exact not_congr (exists_congr fun y => ⟨fun h => congrArg _ h.symm,
    fun h => ((point W).injective h).symm⟩)

variable {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The map from the composite over the other model to a gluing. -/
def desc (h : IsGluing W₁ W₂ X j₁ j₂) :
    ((toOther W₁).gluing (toOther W₂)).Space → (toOther X).carrier :=
  ((toOther W₁).gluing (toOther W₂)).desc (fun w => point X (j₁ ((point W₁).symm w)))
    (fun w => point X (j₂ ((point W₂).symm w)))
    fun y => congrArg _ ((h.eq_iff _ _).2 ⟨y, by rw [halfLineMk_zero]; rfl,
      by rw [halfLineMk_zero]; rfl⟩)

variable (h : IsGluing W₁ W₂ X j₁ j₂)
include h

/-- On the first piece the comparison map is `j₁`. -/
theorem desc_inl (w : W₁.carrier) :
    desc h (((toOther W₁).gluing (toOther W₂)).inl (point W₁ w)) = point X (j₁ w) :=
  rfl

/-- On the second piece the comparison map is `j₂`. -/
theorem desc_inr (w : W₂.carrier) :
    desc h (((toOther W₁).gluing (toOther W₂)).inr (point W₂ w)) = point X (j₂ w) :=
  rfl

/-- The comparison map is bijective. -/
theorem bijective_desc : Bijective (desc h) := by
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · obtain (⟨a, rfl⟩ | ⟨a, rfl⟩) := ((toOther W₁).gluing (toOther W₂)).exists_inl_or_inr a <;>
      obtain (⟨b, rfl⟩ | ⟨b, rfl⟩) := ((toOther W₁).gluing (toOther W₂)).exists_inl_or_inr b <;>
      replace hab := (point X).injective hab
    · exact congrArg _ ((point W₁).symm.injective (h.injective_left hab))
    · obtain ⟨y, ha, hb⟩ := (h.eq_iff _ _).1 hab
      rw [halfLineMk_zero] at ha hb
      refine ((toOther W₁).gluing (toOther W₂)).inl_eq_inr_iff.2 ⟨y, ?_, ?_⟩
      exacts [(Equiv.symm_apply_eq _).1 ha, (Equiv.symm_apply_eq _).1 hb]
    · obtain ⟨y, hb, ha⟩ := (h.eq_iff _ _).1 hab.symm
      rw [halfLineMk_zero] at ha hb
      refine (((toOther W₁).gluing (toOther W₂)).inl_eq_inr_iff.2 ⟨y, ?_, ?_⟩).symm
      exacts [(Equiv.symm_apply_eq _).1 hb, (Equiv.symm_apply_eq _).1 ha]
    · exact congrArg _ ((point W₂).symm.injective (h.injective_right hab))
  · obtain ⟨x, rfl⟩ := (point X).surjective x
    obtain (⟨w, rfl⟩ | ⟨w, rfl⟩) := h.exists_eq x
    exacts [⟨_, desc_inl h w⟩, ⟨_, desc_inr h w⟩]

/-- The comparison map carries the seam to the bicollar. -/
theorem desc_seam (q : N.carrier × ℝ) :
    desc h (((toOther W₁).gluing (toOther W₂)).seam q) =
      point X (bicollar W₁ W₂ j₁ j₂ q.swap) := by
  unfold Canon.Manifold.CollarGluing.seam bicollar
  simp only [Prod.fst_swap, Prod.snd_swap, halfLineMk_eq]
  split_ifs <;> rfl

/-- The comparison map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_desc :
    IsLocalDiffeomorph (Canon.collarModel m) (Canon.collarModel m) ∞ (desc h) := by
  have eX := (toOtherDiffeomorph X).isLocalDiffeomorph
  set G := (toOther W₁).gluing (toOther W₂)
  have hseam : ∀ y, IsLocalDiffeomorphAt (Canon.collarModel m) (Canon.collarModel m) ∞
      (desc h) (G.seam (y, 0)) := fun y => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (G.isLocalDiffeomorph_seam (y, 0)) ?_
    rw [show desc h ∘ G.seam = point X ∘ bicollar W₁ W₂ j₁ j₂ ∘ Prod.swap from
      funext (desc_seam h)]
    exact (((Diffeomorph.prodComm (𝓡 m) 𝓘(ℝ) N.carrier ℝ ∞).isLocalDiffeomorph _).comp _ _
      (h.isLocalDiffeomorphAt_bicollar y)).comp _ _ (eX _)
  intro p
  obtain (⟨w, rfl⟩ | ⟨w, rfl⟩) := G.exists_inl_or_inr p
  · by_cases hw : w ∈ G.away₁
    · obtain ⟨w, rfl⟩ := (point W₁).surjective w
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (G.isLocalDiffeomorphAt_inl hw) ?_
      exact ((toOtherDiffeomorph W₁).symm.isLocalDiffeomorph _).comp _ _
        ((h.isLocalDiffeomorphAt_left w ((notMem_outSeam_iff W₁ w).2 hw)).comp _ _ (eX _))
    · obtain ⟨y, rfl⟩ := not_not.1 hw
      simpa [G.inl_collar₁] using hseam y
  · by_cases hw : w ∈ G.away₂
    · obtain ⟨w, rfl⟩ := (point W₂).surjective w
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (G.isLocalDiffeomorphAt_inr hw) ?_
      exact ((toOtherDiffeomorph W₂).symm.isLocalDiffeomorph _).comp _ _
        ((h.isLocalDiffeomorphAt_right w ((notMem_inSeam_iff W₂ w).2 hw)).comp _ _ (eX _))
    · obtain ⟨y, rfl⟩ := not_not.1 hw
      simpa [G.inr_collar₂] using hseam y

omit h in
/-- A map of bordisms that preserves orientations does so over the other model. -/
theorem preservesOrientationAt_point {A B : ClosedOrientedManifold m} {W : BordismB A B}
    {C D : ClosedOrientedManifold m} {Z : BordismB C D} {f : W.carrier → Z.carrier} {w : W.carrier}
    (hd : MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) f w)
    (hf : W.orientation.PreservesAt Z.orientation f w) :
    Canon.PreservesOrientationAt (toOther W).orientation (toOther Z).orientation
      (point Z ∘ f ∘ (point W).symm) (point W w) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine (Manifold.Orientation.preservesAt_iff_other
    (Manifold.Orientation.ofOther (toOther W).orientation)
    (Manifold.Orientation.ofOther (toOther Z).orientation) _ _).1 ?_
  exact Manifold.Orientation.PreservesAt.comp (o' := signed m W.orientation)
    (g := fun y => point Z (f y)) (f := (point W).symm)
    ((preserves_toOtherDiffeomorph Z (f w)).comp ((preservesAt_signed_iff m).2 hf)
      ((toOtherDiffeomorph Z).mdifferentiable hn _) hd)
    (preserves_toOtherDiffeomorph_symm W (point W w))
    (((toOtherDiffeomorph Z).mdifferentiable hn _).comp w hd)
    ((toOtherDiffeomorph W).symm.mdifferentiable hn _)

/-- The comparison map preserves the orientations. -/
theorem isOrientationPreserving_desc :
    Canon.IsOrientationPreserving ((toOther W₁).comp (toOther W₂)).orientation
      (toOther X).orientation (desc h) := by
  refine ((toOther W₁).gluing (toOther W₂)).isOrientationPreserving_of_away
    (hc₁ := (toOther W₁).isOrientationPreserving_gluing₁ (toOther W₂))
    (hc₂ := (toOther W₁).isOrientationReversing_gluing₂ (toOther W₂))
    (isLocalDiffeomorph_desc h) (fun w hw => ?_) (fun w hw => ?_)
  · obtain ⟨w, rfl⟩ := (point W₁).surjective w
    have hw' := (notMem_outSeam_iff W₁ w).2 hw
    exact preservesOrientationAt_point
      ((h.isLocalDiffeomorphAt_left w hw').mdifferentiableAt (by simp)) (h.preservesAt_left w hw')
  · obtain ⟨w, rfl⟩ := (point W₂).surjective w
    have hw' := (notMem_inSeam_iff W₂ w).2 hw
    exact preservesOrientationAt_point
      ((h.isLocalDiffeomorphAt_right w hw').mdifferentiableAt (by simp))
      (h.preservesAt_right w hw')

/-- **Gluings in the two parts of the library.**  A gluing of two bordisms is, over the other model, equivalent
to their composite. -/
theorem isEquivalent_comp_toOther :
    ((toOther W₁).comp (toOther W₂)).IsEquivalent (toOther X) := by
  refine ⟨(isLocalDiffeomorph_desc h).diffeomorphOfBijective (bijective_desc h),
    isOrientationPreserving_desc h, forall_eventually_zero_iff.2 ?_,
    forall_eventually_zero_iff.2 ?_⟩
  · obtain ⟨ε, hε, he⟩ := h.exists_inCollar
    exact ⟨ε, hε, fun p hp => congrArg (point X) (he p hp)⟩
  · obtain ⟨ε, hε, he⟩ := h.exists_outCollar
    exact ⟨ε, hε, fun p hp => congrArg (point X) (he p hp)⟩

end Published.Links.Bordism
