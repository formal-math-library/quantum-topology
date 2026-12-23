/-
Covers of manifolds with collars by a manifold and a cylinder.
-/
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Corners
import Canon.Lemmas.StatementNotions.PLCollar.Examples
import Canon.Lemmas.StatementNotions.PLTopology.Covers

/-!
# Covers of manifolds with collars

A manifold with a collar on a part of the boundary is covered by the manifold and a cylinder.  A
manifold with a collar on the whole boundary is covered by the manifold with a collar on a part of
the boundary, and the cylinder on the rest of the boundary.

## Main definitions

* `PLBlob.BoundaryPart.base`, `PLBlob.BoundaryPart.toWhole`, `PLBlob.BoundaryPart.restCylinder`: the
  embeddings.

## Main results

* `PLTopology.IsCover.exists_assoc`: covers by three pieces.
* `PLBlob.BoundaryPart.exists_isCover_base`, `PLBlob.BoundaryPart.exists_isCover_toWhole`.
-/

open Set PLTopology

noncomputable section

namespace PLTopology

open PLBlob

/-- Three pieces: if `V₂` is covered by `V` and `E`, and `Z` by `V₂` and `S`, where `S` meets `V₂`
in `V`, then `Z` is covered by `V ∪ S` and `E`. -/
theorem IsCover.exists_assoc {k : ℕ} {V E V₂ S Q Z : Manifold (k + 1)} {A B : Manifold k}
    {i₁ : V → V₂} {j₁ : E → V₂} {a : A → V.boundary} {a' : A → E.boundary}
    (h₁ : IsCover i₁ j₁ a a') {i₂ : V₂ → Z} {j₂ : S → Z} {b₂ : B → V₂.boundary}
    {b' : B → S.boundary} (h₂ : IsCover i₂ j₂ b₂ b') {i₃ : V → Q} {j₃ : S → Q}
    {b : B → V.boundary} (h₃ : IsCover i₃ j₃ b b') (hb : ∀ y, V₂.incl (b₂ y) = i₁ (V.incl (b y)))
    (ha : ∀ y, i₃ (V.incl (a y)) ∈ range Q.incl) :
    ∃ (κ : Q → Z) (e : A → Q.boundary), κ ∘ i₃ = i₂ ∘ i₁ ∧ κ ∘ j₃ = j₂ ∧
      Q.incl ∘ e = i₃ ∘ V.incl ∘ a ∧ IsCover κ (i₂ ∘ j₁) e a' := by
  obtain ⟨κ, hκ, hκi, hκj⟩ := h₃.exists_desc (h₂.isPL_left.comp h₁.isPL_left) h₂.isPL_right
    fun y => (congrArg i₂ (hb y)).symm.trans (h₂.apply_eq y)
  have hVS {v : V} {s : S} (h : i₂ (i₁ v) = j₂ s) : ∃ y, v = V.incl (b y) ∧ s = S.incl (b' y) := by
    obtain ⟨y, hy, rfl⟩ := (h₂.eq_iff _ _).1 h
    exact ⟨y, h₁.injective_left (hy.trans (hb y)), rfl⟩
  have hinj : Function.Injective κ := fun q q' h => by
    rcases h₃.mem_or_mem q with ⟨v, rfl⟩ | ⟨s, rfl⟩ <;>
      rcases h₃.mem_or_mem q' with ⟨v', rfl⟩ | ⟨s', rfl⟩ <;> simp only [hκi, hκj] at h
    · exact congrArg i₃ (h₁.injective_left (h₂.injective_left h))
    · exact (h₃.eq_iff _ _).2 (hVS h)
    · exact ((h₃.eq_iff _ _).2 (hVS h.symm)).symm
    · exact congrArg j₃ (h₂.injective_right h)
  have := exists_isCover (N := A) (c := i₃ ∘ V.incl ∘ a) (c' := E.incl ∘ a') hκ
    (h₂.isPL_left.comp h₁.isPL_right) hinj
    (h₂.injective_left.comp h₁.injective_right) (fun z => ?_)
    (h₃.isPL_left.comp (V.isPL_incl.comp h₁.isPL_seam_left)) (E.isPL_incl.comp h₁.isPL_seam_right)
    (h₃.injective_left.comp (V.incl_injective.comp h₁.seam_left_injective))
    (E.incl_injective.comp h₁.seam_right_injective) ha (fun y => ⟨_, rfl⟩) fun q x =>
      ⟨fun h => ?_, ?_⟩
  · obtain ⟨e, e', he, he', h⟩ := this
    obtain rfl : e' = a' := E.incl_injective.comp_left he'
    exact ⟨κ, e, funext hκi, funext hκj, he, h⟩
  · rcases h₂.mem_or_mem z with ⟨v, rfl⟩ | ⟨s, rfl⟩
    · exact (h₁.mem_or_mem v).imp (fun ⟨x, hx⟩ => ⟨i₃ x, (hκi x).trans (congrArg i₂ hx)⟩)
        fun ⟨x, hx⟩ => ⟨x, congrArg i₂ hx⟩
    · exact .inl ⟨j₃ s, hκj s⟩
  · rcases h₃.mem_or_mem q with ⟨v, rfl⟩ | ⟨s, rfl⟩
    · obtain ⟨p, rfl, rfl⟩ := (h₁.eq_iff _ _).1 (h₂.injective_left ((hκi v).symm.trans h))
      exact ⟨p, rfl, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := (h₂.eq_iff _ _).1 (h.symm.trans (hκj s))
      obtain ⟨p, hp, rfl⟩ := (h₁.eq_iff _ _).1 ((hb y).symm.trans hy.symm)
      exact ⟨p, (h₃.apply_eq y).symm.trans (congrArg i₃ hp), rfl⟩
  · rintro ⟨p, rfl, rfl⟩
    exact (hκi _).trans (congrArg i₂ (h₁.apply_eq p))

end PLTopology

namespace PLBlob

variable {k : ℕ} {M : Manifold (k + 1)} {Y : Manifold k}

namespace BoundaryPart

variable (p : BoundaryPart M Y) (J : OneBall)

/-- The inclusion of a manifold in the manifold with a collar. -/
def base {m : ℝ} (hm : m = J.1.fst ∨ m = J.1.snd) (x : M) : p.collar J m hm :=
  ⟨Fin.cons m x.1, .inl ⟨rfl, x.2⟩⟩

theorem isPL_base {m : ℝ} (hm : m = J.1.fst ∨ m = J.1.snd) : IsPL (p.base J hm) :=
  isPL_cons (isPL_const (⟨m, trivial⟩ : (univ : Set ℝ))) isPL_id fun _ => rfl

theorem base_injective {m : ℝ} (hm : m = J.1.fst ∨ m = J.1.snd) :
    Function.Injective (p.base J hm) := fun _ _ h =>
  Subtype.ext (congrArg (fun q : p.collar J m hm => Fin.tail q.1) h)

/-- A manifold and a cylinder cover the manifold with a collar. -/
theorem exists_isCover_base : ∃ e, (Y.cylinder J).incl ∘ e = Y.cylinderStart J ∧
    IsCover (p.base J (.inl rfl)) (p.collarCylinder J (.inl rfl)) p.incl e := by
  have := exists_isCover (N := Y) (c := M.incl ∘ p.incl)
    (c' := Y.cylinderStart J) (p.isPL_base J (.inl rfl)) (p.isPL_collarCylinder J (.inl rfl))
    (p.base_injective J _) (p.collarCylinder_injective J _) (fun q => ?_)
    (M.isPL_incl.comp p.isPL_incl) (Y.isPL_cylinderStart J)
    (M.incl_injective.comp p.incl_injective) (Y.cylinderStart_injective J) (fun y => ⟨_, rfl⟩)
    (fun y => Y.mem_range_cylinder_incl.2 (.inl ⟨y, rfl⟩)) fun x q => ⟨fun h => ?_, ?_⟩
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

/-- The manifold with a collar on a part of the boundary, in the manifold with a collar on the whole
boundary. -/
def toWhole (q : p.collar J J.1.fst (.inl rfl)) : (whole M).collar J J.1.fst (.inl rfl) :=
  ⟨q.1, q.2.imp_right fun h => ⟨h.1, _, h.2.choose_spec⟩⟩

/-- The cylinder on the rest of the boundary, in the manifold with a collar on the whole
boundary. -/
def restCylinder (q : p.rest.cylinder J) : (whole M).collar J J.1.fst (.inl rfl) :=
  ⟨Fin.cons (p.rest.cylinderHeight J q).1 (M.incl (p.restIncl (p.rest.cylinderProj J q))).1,
    .inr ⟨q.2.1, _, rfl⟩⟩

/-- The rest of the boundary meets the part in its own boundary. -/
theorem restIncl_mem_range_iff {x : p.rest} :
    p.restIncl x ∈ range p.incl ↔ x ∈ range p.rest.bdryIncl := by
  have hY : ∀ x ∈ p.partSet, IsLocallyCube k p.partSet x := by
    rw [partSet, ← image_eq_range]
    exact fun x => isLocallyCube_image p.isPL_incl p.incl_injective
  have h := inter_eq_rimSet_closure (fun x hx => exists_sameGerm_boundarySet
      (M.isLocallyCube x (boundarySet_subset _ hx)) hx) M.boundary.isCompact.isClosed
    (range_subset_iff.2 fun y => (p.incl y).2) (isCompact_range (continuous_subtype_val.comp
      (M.isPL_incl.comp p.isPL_incl).continuous)).isClosed hY
    (fun x => isLocallyCube_image p.isPL_restIncl p.restIncl_injective) p.image_range_restIncl
  have h' := (Set.ext_iff.1 h _).trans ((mem_rimSet_image p.isPL_restIncl p.restIncl_injective
    (x := x)).trans p.rest.mem_bdry_carrier.symm)
  refine ⟨fun ⟨y, hy⟩ => ?_, ?_⟩
  · exact ⟨⟨x.1, h'.1 ⟨⟨y, congrArg Subtype.val hy⟩, _, ⟨x, rfl⟩, rfl⟩⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨y, hy⟩ := (h'.2 z.2).1
    exact ⟨y, Subtype.ext hy⟩

variable {R : Manifold k} {ρ : R → p.rest.cylinder J} (hρ : IsPL ρ) (hρi : Function.Injective ρ)
  (hρr : range ρ = range (p.rest.cylinderStart J) ∪ range (p.rest.cylinderSide J))
include hρ hρi hρr

/-- The manifold with a collar on a part of the boundary, and the cylinder on the rest of it, cover
the manifold with a collar on the whole boundary.  They meet in one end and the side of the
cylinder. -/
theorem exists_isCover_toWhole : ∃ e e', (p.rest.cylinder J).incl ∘ e' = ρ ∧
    IsCover (p.toWhole J) (p.restCylinder J) e e' := by
  obtain ⟨ι, -, -, hι⟩ := p.exists_corner
  have hi : Function.Injective (p.toWhole J) := fun _ _ h =>
    Subtype.ext (congrArg (fun q : (whole M).collar J J.1.fst (.inl rfl) => q.1) h)
  have hj : Function.Injective (p.restCylinder J) := fun q r h => by
    have h' := congrArg (fun q : (whole M).collar J J.1.fst (.inl rfl) => q.1) h
    exact Manifold.cylinder_ext (Subtype.ext (congrFun h' (0 : Fin (M.ambientDim + 1))))
      (p.restIncl_injective (M.incl_injective (Subtype.ext (congrArg (fun z => Fin.tail z) h' :))))
  have hc (y : R) : ∃ v : p.collar J J.1.fst (.inl rfl), p.toWhole J v = p.restCylinder J (ρ y) ∧
      v ∈ range (Manifold.incl _) := by
    rcases hρr.subset ⟨y, rfl⟩ with ⟨x, hx⟩ | ⟨q, hq⟩
    · exact ⟨p.collarRest J _ x, hx ▸ rfl, p.mem_range_collar_right_incl.2 (.inl ⟨x, rfl⟩)⟩
    · obtain ⟨x, hx⟩ := p.restIncl_mem_range_iff.2 ⟨p.rest.bdry.cylinderProj J q, rfl⟩
      obtain ⟨z, -, rfl⟩ := (hι _ _).1 hx.symm
      refine ⟨p.collarCylinder J _ (Y.cylinderSide J (Y.bdry.slice (p.rest.bdry.cylinderHeight J q)
        z)), hq ▸ Subtype.ext ?_, p.mem_range_collar_right_incl.2 (.inr (.inr ⟨_, rfl⟩))⟩
      exact congrArg (fun b => (Fin.cons (p.rest.bdry.cylinderHeight J q).1 (M.incl b).1 :
        Fin (M.ambientDim + 1) → ℝ)) hx
  choose c hc hc' using hc
  have hcρ : p.toWhole J ∘ c = p.restCylinder J ∘ ρ := funext hc
  have hjPL : IsPL (p.restCylinder J) := isPL_cons (p.rest.isPL_cylinderHeight J)
    ((M.isPL_incl.comp p.isPL_restIncl).comp (p.rest.isPL_cylinderProj J)) fun _ => rfl
  have := exists_isCover (N := R) (c := c) (c' := ρ) (a := p.toWhole J) (b := p.restCylinder J)
    (isPL_inclusion (P := (p.collar J J.1.fst (.inl rfl)).carrier)
      (Q := ((whole M).collar J J.1.fst (.inl rfl)).carrier) fun q hq => (p.toWhole J ⟨q, hq⟩).2)
    hjPL hi hj (fun w => ?_)
    ((isPL_iff_val fun _ => rfl).1 (show IsPL (p.toWhole J ∘ c) from hcρ ▸ hjPL.comp hρ)) hρ
    (hcρ ▸ hj.comp hρi : Function.Injective (p.toWhole J ∘ c)).of_comp hρi hc'
    (fun y => (p.rest).mem_range_cylinder_incl.2 ((hρr.subset ⟨y, rfl⟩).imp_right .inr))
    fun v q => ⟨fun h => ?_, ?_⟩
  · obtain ⟨e, e', -, he', h⟩ := this
    exact ⟨e, e', he', h⟩
  · rcases w.2 with h | ⟨h, b, hb⟩
    · exact .inl ⟨⟨w.1, .inl h⟩, rfl⟩
    · by_cases hb' : b ∈ range p.incl
      · obtain ⟨y, rfl⟩ := hb'
        exact .inl ⟨⟨w.1, .inr ⟨h, y, hb⟩⟩, rfl⟩
      · obtain ⟨x, rfl⟩ := p.range_restIncl.superset (subset_closure hb')
        exact .inr ⟨p.rest.slice ⟨_, h⟩ x,
          Subtype.ext ((congrArg _ hb).trans (Fin.cons_self_tail w.1))⟩
  · have h' := congrArg Subtype.val h
    obtain ⟨y, rfl⟩ : q ∈ range ρ := by
      rw [hρr]
      rcases v.2 with hv | ⟨-, y, hy⟩
      · exact .inl ⟨p.rest.cylinderProj J q, Manifold.cylinder_ext (Subtype.ext
          (hv.1.symm.trans (congrFun h' (0 : Fin (M.ambientDim + 1))))) rfl⟩
      · obtain ⟨z, hz⟩ := (p.restIncl_mem_range_iff (x := p.rest.cylinderProj J q)).1
          ⟨y, M.incl_injective (Subtype.ext (hy.trans (congrArg (fun z => Fin.tail z) h' :)))⟩
        exact .inr ⟨p.rest.bdry.slice (p.rest.cylinderHeight J q) z, Manifold.cylinder_ext rfl hz⟩
    exact ⟨y, hi (h.trans (hc y).symm), rfl⟩
  · rintro ⟨y, rfl, rfl⟩
    exact hc y

end BoundaryPart

end PLBlob

end
