import Canon.Lemmas.OpenClosedTFT.Marked.Classification
import Canon.Lemmas.OpenClosedTFT.Marked.DatumCylinder
import Canon.Lemmas.OpenClosedTFT.Marked.PieceMaps

/-!
# Open-closed cobordisms as marked surfaces

Some proofs read an open-closed cobordism, whose two ends are cut into circles and intervals, as a
marked surface `OpenClosedTFT.MarkedSurface`, and describe it by a combinatorial datum
`OpenClosedTFT.SurfaceDatum`.  Their free boundary `OpenClosedTFT.MarkedSurface.free` is the
official free boundary of the cobordism, and their datum `OpenClosedTFT.SurfaceDatum.cylinderDatum`
describes the official cylinders.

## Main results

* `Published3.Links.MarkedSurface.free_eq`: the free boundary of the marked surface of a cobordism
  is that of the cobordism.
* `Published3.Links.MarkedSurface.exists_bordism`: every marked surface is the marked surface of a
  cobordism to the empty curve.
* `Published3.Links.MarkedSurface.hasDatum_cylinderDatum_iff`: the marked surfaces with the datum of
  a cylinder are those of the official cylinder with its outgoing end relabelled.
-/

open Set Function OpenClosedTFT OpenClosedTFT.MarkedSurface
open scoped Manifold ContDiff

namespace Published3.Links.MarkedSurface

variable {X Y : CompactOrientedCurve} {γ α γ' α' : Type}

/-- **Free boundary.** The free boundary of the marked surface of an open-closed cobordism, whose
ends are cut into circles and intervals, is the official free boundary of the cobordism. -/
theorem free_eq (W : OpenClosedBordism X Y) (P : CurvePieces X.orientation γ α)
    (Q : CurvePieces (-Y.orientation) γ' α') : (ofBordism W P Q).free = W.freeBoundary :=
  free_ofBordism W P Q

/-- The collars of a marked surface, put together to a collar of a curve that is cut into the same
pieces. -/
theorem exists_collar (M : MarkedSurface γ α) (P : CurvePieces X.orientation γ α) :
    ∃ f : EuclideanHalfSpace 1 × X.carrier → M.carrier,
      (∀ c, f ∘ Prod.map id (P.circle c) = M.circleCollar c) ∧
        ∀ a, f ∘ Prod.map id (P.interval a) = M.intervalCollar a := by
  have h : ∀ x : X.carrier, ∃ f : EuclideanHalfSpace 1 → M.carrier,
      (∀ c z, P.circle c z = x → ∀ p, f p = M.circleCollar c (p, z)) ∧
        ∀ a s, P.interval a s = x → ∀ p, f p = M.intervalCollar a (p, s) := by
    intro x
    rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
    · refine ⟨fun p => M.circleCollar c (p, z), fun c' z' h p => ?_, fun a s h => ?_⟩
      · obtain rfl : c' = c := by
          by_contra hne
          exact Set.disjoint_left.1 (P.disjoint_circle hne) ⟨z', h⟩ ⟨z, rfl⟩
        rw [P.injective_circle c' h]
      · exact (Set.disjoint_left.1 (P.disjoint_circle_interval c a) ⟨z, rfl⟩ ⟨s, h⟩).elim
    · refine ⟨fun p => M.intervalCollar a (p, s), fun c z h => ?_, fun a' s' h p => ?_⟩
      · exact (Set.disjoint_left.1 (P.disjoint_circle_interval c a) ⟨z, h⟩ ⟨s, rfl⟩).elim
      · obtain rfl : a' = a := by
          by_contra hne
          exact Set.disjoint_left.1 (P.disjoint_interval hne) ⟨s', h⟩ ⟨s, rfl⟩
        rw [P.injective_interval a' h]
  choose f hc hi using h
  exact ⟨fun p => f p.2 p.1, fun c => funext fun p => hc _ c p.2 rfl p.1,
    fun a => funext fun p => hi _ a p.2 rfl p.1⟩

/-- **Marked surfaces.** Every marked surface is the marked surface of an open-closed cobordism from
a curve, cut into the same pieces, to the empty curve. Its free boundary is the official free
boundary of the cobordism. -/
theorem exists_bordism (M : MarkedSurface γ α) (P : CurvePieces X.orientation γ α) :
    ∃ (W : OpenClosedBordism X CompactOrientedCurve.empty)
      (ψ : W.carrier ≃ₘ^∞⟮Manifold.quarterPlane, Manifold.quarterPlane⟯ M.carrier),
      W.orientation.Preserves M.orientation ψ ∧
        (∀ c z, ψ (W.inEnd (P.circle c z)) = M.circleEnd c z) ∧
        (∀ a s, ψ (W.inEnd (P.interval a s)) = M.intervalEnd a s) ∧
        ψ '' W.freeBoundary = M.free := by
  obtain ⟨f, hfc, hfi⟩ := exists_collar M P
  have hid := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
  have hf : IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ f := by
    rintro ⟨p, x⟩
    rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
    · exact Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map id (P.circle c))
        (w := (p, z)) (IsLocalDiffeomorph.prodMap hid (P.isLocalDiffeomorph_circle c) (p, z))
        (hfc c ▸ M.isLocalDiffeomorph_circleCollar c (p, z))
    · exact Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map id (P.interval a))
        (w := (p, s)) (IsLocalDiffeomorph.prodMap hid (P.isLocalDiffeomorph_interval a) (p, s))
        (hfi a ▸ M.isLocalDiffeomorph_intervalCollar a (p, s))
  have hc' : ∀ c p z, f (p, P.circle c z) = M.circleCollar c (p, z) := fun c p z =>
    congrFun (hfc c) (p, z)
  have hi' : ∀ a p s, f (p, P.interval a s) = M.intervalCollar a (p, s) := fun a p s =>
    congrFun (hfi a) (p, s)
  have hinj : Injective f := by
    rintro ⟨p, x⟩ ⟨q, y⟩ h
    rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩ <;>
      rcases P.cover y with ⟨c', z', rfl⟩ | ⟨a', s', rfl⟩ <;> simp only [hc', hi'] at h
    · obtain rfl : c = c' := by
        by_contra hne
        exact Set.disjoint_left.1 (M.disjoint_circle hne) ⟨_, h⟩ ⟨_, rfl⟩
      cases M.injective_circleCollar c h
      rfl
    · exact (Set.disjoint_left.1 (M.disjoint_circle_interval c a') ⟨_, h⟩ ⟨_, rfl⟩).elim
    · exact (Set.disjoint_left.1 (M.disjoint_circle_interval c' a) ⟨_, rfl⟩ ⟨_, h⟩).elim
    · obtain rfl : a = a' := by
        by_contra hne
        exact Set.disjoint_left.1 (M.disjoint_interval hne) ⟨_, h⟩ ⟨_, rfl⟩
      cases M.injective_intervalCollar a h
      rfl
  have hpres : (BordismB.halfLine.prod X.orientation).Preserves M.orientation f := by
    have key : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 1) N]
        [IsManifold (𝓡∂ 1) ∞ N] {o : Manifold.Orientation (𝓡∂ 1) N} {g : N → X.carrier},
        IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ g → o.Preserves X.orientation g →
        (BordismB.halfLine.prod o).Preserves M.orientation (f ∘ Prod.map id g) →
        ∀ p z, (BordismB.halfLine.prod X.orientation).PreservesAt M.orientation f (p, g z) :=
      fun {N} _ _ _ o g hg ho h p z => Manifold.Orientation.PreservesAt.of_comp_right
        (j := Prod.map id g) (w := (p, z))
        (Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _) ho
          mdifferentiable_id (hg.mdifferentiable (by simp)) (p, z)) (h (p, z))
        ((hf _).mdifferentiableAt (by simp))
        ((mdifferentiable_id.prodMap (hg.mdifferentiable (by simp))) (p, z))
    rintro ⟨p, x⟩
    rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
    · exact key (P.isLocalDiffeomorph_circle c) (P.preserves_circle c)
        (hfc c ▸ M.preserves_circleCollar c) p z
    · exact key (P.isLocalDiffeomorph_interval a) (P.preserves_interval a)
        (hfi a ▸ M.preserves_intervalCollar a) p s
  let W : OpenClosedBordism X CompactOrientedCurve.empty :=
    { carrier := M.carrier
      orientation := M.orientation
      inEnd := fun x => f (Manifold.halfLineMk 0, x)
      outEnd := isEmptyElim
      exists_collars := ⟨f, fun p => isEmptyElim p.2, ⟨hf, hinj, hpres, fun _ => rfl⟩,
        ⟨fun p => isEmptyElim p.2, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2,
          fun y => isEmptyElim y⟩, Set.disjoint_left.2 fun _ _ ⟨p, _⟩ => isEmptyElim p.2⟩
      corner_mem := by
        intro w hw
        obtain ⟨a, p, hp, rfl⟩ := M.corner_mem w hw
        refine Or.inl ⟨P.interval a p.2, (P.mem_boundary_iff _).2 ⟨a, ?_⟩, ?_⟩
        · exact hp.imp (fun h => congrArg _ (Subtype.ext (congrArg Complex.re h).symm))
            fun h => congrArg _ (Subtype.ext (congrArg Complex.re h).symm)
        · rw [hi', ← exists_eq_bottom_of_mem_stripCorners hp] }
  refine ⟨W, Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _,
    fun c z => hc' c _ z, fun a s => hi' a _ s, (image_id _).trans ?_⟩
  refine congrArg (Manifold.quarterPlane.boundary M.carrier \ ·) (Set.ext fun w => ?_)
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨y, -⟩)
    · rcases (P.mem_interior_iff x).1 hx with ⟨c, z, rfl⟩ | ⟨a, s, hs, rfl⟩
      · exact Or.inl (mem_iUnion.2 ⟨c, z, (hc' c _ z).symm⟩)
      · exact Or.inr (mem_iUnion.2 ⟨a, s, hs, (hi' a _ s).symm⟩)
    · exact isEmptyElim y
  · rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · obtain ⟨z, rfl⟩ := hi
      exact Or.inl ⟨P.circle i z, (P.mem_interior_iff _).2 (Or.inl ⟨i, z, rfl⟩), hc' i _ z⟩
    · obtain ⟨s, hs, rfl⟩ := hi
      exact Or.inl ⟨P.interval i s, (P.mem_interior_iff _).2 (Or.inr ⟨i, s, hs, rfl⟩), hi' i _ s⟩

/-- **Cylinders.** A marked surface has the datum of the cylinder whose outgoing pieces are
reindexed by `ec` and `ea` exactly when it is equivalent to the marked surface of the official
cylinder over a curve, whose outgoing end is relabelled by a diffeomorphism that carries the pieces
along `ec` and `ea`. -/
theorem hasDatum_cylinderDatum_iff [Finite γ] [Finite α] {P : CurvePieces X.orientation γ α}
    {Q : CurvePieces Y.orientation γ' α'} {φ : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier}
    (hφ : X.orientation.Preserves Y.orientation φ) {ec : γ ≃ γ'} {ea : α ≃ α'}
    (h : P.Carries Q φ ec ea) (M : MarkedSurface (γ ⊕ γ') (α ⊕ α')) :
    M.HasDatum (SurfaceDatum.cylinderDatum ec ea) ↔
      (ofBordism ((OpenClosedBordism.cylinder X).relabelOut φ hφ) P Q.reverse).Equiv M := by
  have : Finite γ' := Finite.of_equiv γ ec
  have : Finite α' := Finite.of_equiv α ea
  have key : (ofBordism ((OpenClosedBordism.cylinder X).relabelOut φ hφ) P Q.reverse).HasDatum
      (SurfaceDatum.cylinderDatum ec ea) :=
    ((hasDatum_cylinder P).relabelOut hφ h.reverse).of_iso
      { compEquiv := Equiv.refl _
        circ_eq := fun c => by rcases c with c | c <;> rfl
        intv_eq := fun a => by rcases a with a | a <;> rfl
        succ_eq := Equiv.ext fun a => by
          rcases a with a | a <;>
            simp [SurfaceDatum.relabel, SurfaceDatum.cylinderDatum, Equiv.permCongr_apply]
        windows_eq := fun _ => rfl
        genus_eq := fun _ => rfl }
  exact ⟨key.equiv, key.of_equiv⟩

end Published3.Links.MarkedSurface
