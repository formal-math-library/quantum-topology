import Canon.Lemmas.FurtherProofs.BlobGluing.CylinderCollars
import Canon.Lemmas.FurtherProofs.BlobGluing.RestPart
import Canon.Lemmas.FurtherProofs.BlobGluing.StretchedUnion
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.FlippedCollar

/-!
# Stretched unions and collars on the rest of the boundary

Let `W` be the union of `M` and `M'` along a part of their boundaries.  With a cylinder in between,
this is `W` with a collar on the rest of the boundary of `M`, for both consist of `M'` and of `M`
with a collar.

## Main results

* `PLBlob.GluedAlong.exists_homeo_stretch`
-/

open Set PLTopology

noncomputable section

namespace PLBlob

variable {k : ℕ} {M M' W : Manifold (k + 1)} {Y : Manifold k}

namespace GluedAlong

variable (G : GluedAlong M M' Y W)

/-- The manifold `M` with a collar on the rest of its boundary, in the union with a collar. -/
def flipIncl (q : G.left.flip.collar .unit 0 (.inl rfl)) : G.restPart.collar .unit 0 (.inl rfl) :=
  ⟨Fin.cons (G.left.flip.collarHeight q).1 (G.inl (BoundaryPart.collarProj q)).1,
    q.2.imp (fun h => ⟨h.1, (G.inl _).2⟩) fun h => ⟨h.1, h.2.choose,
      (congrArg Subtype.val (G.incl_restPart _)).trans
        (congrArg (fun x => (G.inl x).1) (Subtype.ext h.2.choose_spec))⟩⟩

theorem flipIncl_collarCylinder (q : G.left.rest.cylinder .unit) :
    G.flipIncl (G.left.flip.collarCylinder .unit (.inl rfl) q) =
      G.restPart.collarCylinder .unit (.inl rfl) q :=
  BoundaryPart.collar_ext rfl (G.incl_restPart (G.left.rest.cylinderProj .unit q)).symm

/-- The manifold `M'`, in the union with a cylinder in between. -/
def rightBase (x : M') : G.stretch := ⟨Fin.cons 1 (G.inr x).1, .inr ⟨rfl, _, ⟨x, rfl⟩, rfl⟩⟩

/-- The union with a collar is covered by `M` with a collar and `M'`. -/
theorem exists_isCover_flip :
    ∃ e, Manifold.incl _ ∘ e = G.left.flip.base .unit (.inl rfl) ∘ M.incl ∘ G.left.incl ∧
      IsCover G.flipIncl (G.restPart.base .unit (.inl rfl) ∘ G.inr) e G.right.incl := by
  have hinj : Function.Injective G.flipIncl := fun _ _ hqr =>
    let ⟨h1, h2⟩ := cons_eq_cons_iff.1 (congrArg Subtype.val hqr)
    BoundaryPart.collar_ext h1 (G.inl_injective h2)
  have := exists_isCover (a := G.flipIncl)
    (b := G.restPart.base .unit (.inl rfl) ∘ G.inr)
    (c := G.left.flip.base .unit (.inl rfl) ∘ M.incl ∘ G.left.incl)
    (c' := M'.incl ∘ G.right.incl)
    (isPL_cons BoundaryPart.isPL_collarHeight (G.isPL_inl.comp BoundaryPart.isPL_collarProj)
      fun _ => rfl) ((G.restPart.isPL_base .unit _).comp G.isPL_inr) hinj
    ((G.restPart.base_injective .unit _).comp G.inr_injective) (fun q => ?_)
    ((G.left.flip.isPL_base .unit _).comp (M.isPL_incl.comp G.left.isPL_incl))
    (M'.isPL_incl.comp G.right.isPL_incl)
    ((G.left.flip.base_injective .unit _).comp (M.incl_injective.comp G.left.incl_injective))
    (M'.incl_injective.comp G.right.incl_injective) G.left.base_flip_mem_range_incl
    (fun y => ⟨_, rfl⟩)
    fun x y => ⟨fun hxy => ?_, ?_⟩
  · obtain ⟨e, e', he, he', h⟩ := this
    obtain rfl : e' = G.right.incl := M'.incl_injective.comp_left he'
    exact ⟨e, he, h⟩
  · obtain ⟨h0, hq⟩ | ⟨ht, y, hy⟩ := q.2
    · exact (G.mem_or_mem ⟨_, hq⟩).imp
        (fun ⟨x, hx⟩ => ⟨⟨Fin.cons 0 x.1, .inl ⟨rfl, x.2⟩⟩, BoundaryPart.collar_ext h0.symm hx⟩)
        fun ⟨x, hx⟩ => ⟨x, BoundaryPart.collar_ext h0.symm hx⟩
    · refine .inl ⟨G.left.flip.collarCylinder .unit (.inl rfl) (Manifold.slice _ ⟨_, ht⟩ y), ?_⟩
      exact (G.flipIncl_collarCylinder _).trans (BoundaryPart.collar_ext rfl (Subtype.ext hy))
  · obtain ⟨h1, h2⟩ := cons_eq_cons_iff.1 (congrArg Subtype.val hxy)
    obtain ⟨p, hp, hp'⟩ := (G.inl_eq_inr_iff _ _).1 h2
    exact ⟨p, BoundaryPart.collar_ext h1 hp, hp'⟩
  · rintro ⟨p, rfl, rfl⟩
    exact BoundaryPart.collar_ext rfl (G.isCover.apply_eq p)

/-- The union with a cylinder in between is covered by `M` with a collar and `M'`. -/
theorem exists_isCover_stretch_flip
    {f : (G.left.flip.collar .unit 0 (.inl rfl)).Homeo (G.left.collar .unit 0 (.inl rfl))}
    (hf : ∀ y, f (G.left.flip.base .unit (.inl rfl) (M.incl (G.left.incl y))) =
      G.left.collarCylinder .unit (.inl rfl) (Y.cylinderEnd .unit y)) :
    ∃ e, Manifold.incl _ ∘ e = G.left.flip.base .unit (.inl rfl) ∘ M.incl ∘ G.left.incl ∧
      IsCover (G.leftIncl (J := .unit) rfl le_rfl ∘ f) G.rightBase e G.right.incl := by
  have := exists_isCover (a := G.leftIncl (J := .unit) rfl le_rfl ∘ f)
    (b := G.rightBase) (c := G.left.flip.base .unit (.inl rfl) ∘ M.incl ∘ G.left.incl)
    (c' := M'.incl ∘ G.right.incl) ((G.isPL_leftIncl _ _).comp f.isPL_toFun)
    (isPL_cons (isPL_const (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)) G.isPL_inr
      fun _ => rfl)
    ((G.leftIncl_injective _ _).comp f.injective) (fun x y h => G.inr_injective
      (cons_eq_cons_iff.1 (congrArg Subtype.val h)).2) (fun q => ?_)
    ((G.left.flip.isPL_base .unit _).comp (M.isPL_incl.comp G.left.isPL_incl))
    (M'.isPL_incl.comp G.right.isPL_incl)
    ((G.left.flip.base_injective .unit _).comp (M.incl_injective.comp G.left.incl_injective))
    (M'.incl_injective.comp G.right.incl_injective) G.left.base_flip_mem_range_incl
    (fun y => ⟨_, rfl⟩)
    fun x y => ⟨fun hxy => ?_, ?_⟩
  · obtain ⟨e, e', he, he', h⟩ := this
    obtain rfl : e' = G.right.incl := M'.incl_injective.comp_left he'
    exact ⟨e, he, h⟩
  · obtain (⟨h0, _, ⟨x, rfl⟩, hx⟩ | ⟨hs, _, ⟨y, rfl⟩, hy⟩) | ⟨h1, _, ⟨x, rfl⟩, hx⟩ := q.2
    · obtain ⟨z, hz⟩ := f.surjective ⟨Fin.cons 0 x.1, .inl ⟨rfl, x.2⟩⟩
      exact .inl ⟨z, (congrArg _ hz).trans (Subtype.ext ((congrArg _ hx).trans (cons_tail_eq h0)))⟩
    · obtain ⟨z, hz⟩ := f.surjective
        (G.left.collarCylinder .unit (.inl rfl) ⟨Fin.cons (G.height q).1 y.1, hs, y.2⟩)
      exact .inl ⟨z, (congrArg _ hz).trans
        (Subtype.ext ((congrArg _ hy).trans (Fin.cons_self_tail q.1)))⟩
    · exact .inr ⟨x, Subtype.ext ((congrArg _ hx).trans (cons_tail_eq h1))⟩
  · obtain ⟨h1, h2⟩ := cons_eq_cons_iff.1 (congrArg Subtype.val hxy)
    obtain ⟨p, hp, hp'⟩ := (G.inl_eq_inr_iff _ _).1 h2
    exact ⟨p, f.injective ((BoundaryPart.collar_ext h1 hp).trans (hf p).symm), hp'⟩
  · rintro ⟨p, rfl, rfl⟩
    exact (congrArg _ (hf p)).trans (Subtype.ext (cons_eq_cons_iff.2 ⟨rfl, G.isCover.apply_eq p⟩))

end GluedAlong

/-- **The union with a collar on the rest of the boundary of `M` is homeomorphic to the union with a
cylinder in between.** -/
theorem GluedAlong.exists_homeo_stretch (G : GluedAlong M M' Y W) :
    ∃ e : (G.restPart.collar .unit 0 (.inl rfl)).Homeo G.stretch,
      (∀ x, e (G.restPart.collarCylinder .unit (.inl rfl) (G.left.rest.cylinderEnd .unit x)) =
        G.leftRest x) ∧
      (∀ x, e (G.restPart.base .unit (.inl rfl) (G.inr (M'.incl (G.right.restIncl x)))) =
        G.rightRest x) ∧
      ∀ ι : Y.bdry → G.left.rest, (∀ y, G.left.restIncl (ι y) = G.left.incl (Y.bdryIncl y)) →
        ∀ s t : OneBall.unit.carrier, s.1 + t.1 = 1 → ∀ y,
          e (G.restPart.collarCylinder .unit (.inl rfl) (Manifold.slice _ s (ι y))) =
            G.side (Manifold.slice _ t y) := by
  obtain ⟨f, hf, hf', hf''⟩ := G.left.exists_homeo_flip
  obtain ⟨i, hi, h⟩ := G.exists_isCover_flip
  obtain ⟨i', hi', h'⟩ := G.exists_isCover_stretch_flip hf'
  obtain rfl : i = i' := (Manifold.incl_injective _).comp_left (hi.trans hi'.symm)
  obtain ⟨e, he, he'⟩ := h.exists_homeo_comp_eq h'
  have hcyl (q : G.left.rest.cylinder .unit) : e (G.restPart.collarCylinder .unit (.inl rfl) q) =
      G.leftIncl (J := .unit) rfl le_rfl (f (G.left.flip.collarCylinder .unit (.inl rfl) q)) :=
    (congrArg e (G.flipIncl_collarCylinder q)).symm.trans (congrFun he _)
  refine ⟨e, fun x => ?_, fun x => ?_, fun ι hι s t hst y => ?_⟩
  · exact (hcyl _).trans (congrArg _ (hf x))
  · exact congrFun he' _
  · exact (hcyl _).trans (congrArg _ (hf'' ι hι s t hst y))

end PLBlob
