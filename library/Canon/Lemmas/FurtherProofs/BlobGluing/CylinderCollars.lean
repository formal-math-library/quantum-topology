/-
A cylinder with a collar on one end is a longer cylinder.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.CollarCovers

/-!
# Collars on the ends of a cylinder

A cylinder with a collar on one of its ends is covered by the cylinder and an adjacent one, as a
longer cylinder is.  So the two are homeomorphic.

## Main results

* `PLTopology.IsCover.exists_homeo_comp_eq`: manifolds covered in the same way are homeomorphic.
* `PLBlob.exists_homeo_collar_end`, `PLBlob.exists_homeo_collar_start`: the two ends.
-/

open Set PLBlob PLTopology

noncomputable section

namespace PLTopology

/-- Manifolds that are covered by the same two pieces, with the same seam, are homeomorphic. -/
theorem IsCover.exists_homeo_comp_eq {k : ℕ} {M M' X W : Manifold (k + 1)} {N : Manifold k}
    {a : M → X} {b : M' → X} {c : N → M.boundary} {c' : N → M'.boundary} (h : IsCover a b c c')
    {a' : M → W} {b' : M' → W} (h' : IsCover a' b' c c') :
    ∃ e : X.Homeo W, e ∘ a = a' ∧ e ∘ b = b' := by
  obtain ⟨u, hu, hua, hub⟩ := h.exists_desc h'.isPL_left h'.isPL_right h'.apply_eq
  have hinj : Function.Injective u := fun x y hxy => by
    rcases h.mem_or_mem x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases h.mem_or_mem y with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> simp only [hua, hub] at hxy
    · exact congrArg a (h'.injective_left hxy)
    · exact (h.eq_iff x y).2 ((h'.eq_iff x y).1 hxy)
    · exact ((h.eq_iff y x).2 ((h'.eq_iff y x).1 hxy.symm)).symm
    · exact congrArg b (h'.injective_right hxy)
  have hsurj : Function.Surjective u := fun w => by
    rcases h'.mem_or_mem w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [⟨a x, hua x⟩, ⟨b x, hub x⟩]
  obtain ⟨e, rfl⟩ := exists_homeo_of_bijective hu ⟨hinj, hsurj⟩
  exact ⟨e, funext hua, funext hub⟩

end PLTopology

namespace PLBlob

open OneBall

/-- A manifold and a cylinder cover the manifold with a collar at the left. -/
theorem BoundaryPart.exists_isCover_base_left {k : ℕ} {M : Manifold (k + 1)} {Y : Manifold k}
    (p : BoundaryPart M Y) (J : OneBall) : ∃ e, (Y.cylinder J).incl ∘ e = Y.cylinderEnd J ∧
      IsCover (p.base J (.inr rfl)) (p.collarCylinder J (.inr rfl)) p.incl e := by
  have := exists_isCover (N := Y) (c := M.incl ∘ p.incl) (c' := Y.cylinderEnd J)
    (p.isPL_base J (.inr rfl)) (p.isPL_collarCylinder J (.inr rfl)) (p.base_injective J _)
    (p.collarCylinder_injective J _) (fun q => ?_) (M.isPL_incl.comp p.isPL_incl)
    (Y.isPL_cylinderEnd J) (M.incl_injective.comp p.incl_injective) (Y.cylinderEnd_injective J)
    (fun y => ⟨_, rfl⟩) (fun y => Y.mem_range_cylinder_incl.2 (.inr (.inl ⟨y, rfl⟩)))
    fun x q => ⟨fun h => ?_, ?_⟩
  · obtain ⟨e, e', he, he', h⟩ := this
    obtain rfl : e = p.incl := M.incl_injective.comp_left he
    exact ⟨e', he', h⟩
  · refine q.2.imp (fun h => ⟨⟨Fin.tail q.1, h.2⟩, Subtype.ext (cons_tail_eq h.1)⟩) fun h => ?_
    obtain ⟨r, hr, -⟩ := p.exists_collarCylinder_eq h.2
    exact ⟨r, hr⟩
  · have h' := congrArg Subtype.val h
    exact ⟨Y.cylinderProj J q, Subtype.ext (congrArg (fun z => Fin.tail z) h'),
      Manifold.cylinder_ext (Subtype.ext (congrFun h' (0 : Fin (M.ambientDim + 1))).symm) rfl⟩
  · rintro ⟨y, rfl, rfl⟩
    rfl

variable {k : ℕ} {Y : Manifold k} {a b c : ℝ} (hab : a < b) (hbc : b < c)

/-- A cylinder with a collar on the second end is a longer cylinder. -/
theorem exists_homeo_collar_end {p : BoundaryPart (Y.cylinder (.mk hab)) Y}
    (hp : Manifold.incl _ ∘ p.incl = Y.cylinderEnd (.mk hab)) :
    ∃ e : (p.collar (.mk hbc) b (.inl rfl)).Homeo (Y.cylinder (.mk (hab.trans hbc))),
      e ∘ p.base (.mk hbc) (.inl rfl) = Y.cylinderIncl (subset_left hab hbc) ∧
        e ∘ p.collarCylinder (.mk hbc) (.inl rfl) = Y.cylinderIncl (subset_right hab hbc) := by
  obtain ⟨i, hi, h⟩ := p.exists_isCover_base (.mk hbc)
  obtain ⟨j, i', hj, hi', h'⟩ := Y.exists_isCover_cylinder hab hbc
  obtain rfl : j = p.incl := (Manifold.incl_injective _).comp_left (hj.trans hp.symm)
  obtain rfl : i' = i := (Manifold.incl_injective _).comp_left (hi'.trans hi.symm)
  exact h.exists_homeo_comp_eq h'

/-- A cylinder with a collar on the first end is a longer cylinder. -/
theorem exists_homeo_collar_start {p : BoundaryPart (Y.cylinder (.mk hbc)) Y}
    (hp : Manifold.incl _ ∘ p.incl = Y.cylinderStart (.mk hbc)) :
    ∃ e : (p.collar (.mk hab) b (.inr rfl)).Homeo (Y.cylinder (.mk (hab.trans hbc))),
      e ∘ p.base (.mk hab) (.inr rfl) = Y.cylinderIncl (subset_right hab hbc) ∧
        e ∘ p.collarCylinder (.mk hab) (.inr rfl) = Y.cylinderIncl (subset_left hab hbc) := by
  obtain ⟨i, hi, h⟩ := p.exists_isCover_base_left (.mk hab)
  obtain ⟨i', j, hi', hj, h'⟩ := Y.exists_isCover_cylinder hab hbc
  obtain rfl : j = p.incl := (Manifold.incl_injective _).comp_left (hj.trans hp.symm)
  obtain rfl : i' = i := (Manifold.incl_injective _).comp_left (hi'.trans hi.symm)
  exact h.exists_homeo_comp_eq h'.symm

end PLBlob
