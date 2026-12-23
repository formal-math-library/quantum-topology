/-
Flat pieces under one surface have one shape.
-/
import Canon.Lemmas.FloerLinks.FlatMap.FlatUnique
import Canon.FoamCategories.Lasagna.MovieMap

/-!
# Levels of flat pieces

Two sets of levels that two families of homeomorphisms of the plane carry to the same levels, and
in the same way on the rim and in the two planes, are homeomorphic fixing those.  So two flat
pieces under one surface between the same drawn links have one shape, hence one map.

## Main results

* `FloerLinks.FlatMap.isRelHomeomorph_levels`: sets with the same moved levels.
* `FloerLinks.FlatMap.isCompact_support_of_isFlatMap`: flat pieces are compact.
* `FloerLinks.FlatMap.image_movedPoint_subset`: the levels of a flat piece are those of its surface.
* `FloerLinks.FlatMap.toFun_eq_of_levels`: **flat pieces under one surface have one map**.
-/

noncomputable section

open GlFoam FoamCat Set

namespace FloerLinks.FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {H H' : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {S S' : Set Trace.Space} {U Z : Set (ℝ × ℝ)}

/-- A point of space moved in its plane by the homeomorphism of its time. -/
def movedPoint (H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (x : Trace.Space) : Trace.Space :=
  (H x.2 x.1, x.2)

/-- The point that the second family carries to where the first carries `x`. -/
def transferPoint (H H' : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (x : Trace.Space) : Trace.Space :=
  ((H' x.2).symm (H x.2 x.1), x.2)

/-- The transferred point is moved to where the first family moves the point. -/
theorem movedPoint_transferPoint (x : Trace.Space) :
    movedPoint H' (transferPoint H H' x) = movedPoint H x := by
  simp [movedPoint, transferPoint]

/-- Transferring back undoes transferring. -/
theorem transferPoint_transferPoint (x : Trace.Space) :
    transferPoint H' H (transferPoint H H' x) = x := by
  simp [transferPoint]

/-- Only the transferred point is moved there. -/
theorem eq_transferPoint {x y : Trace.Space} (h : movedPoint H' y = movedPoint H x) :
    y = transferPoint H H' x := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  refine Prod.ext ?_ h₂
  rw [transferPoint, ← h₁, h₂, Homeomorph.symm_apply_apply]

/-- **Sets with the same moved levels** are homeomorphic, fixing the points of the rim and the
planes, if the families agree there. -/
theorem isRelHomeomorph_levels (hS : IsCompact S) (hS' : IsCompact S')
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hH' : Continuous fun p : ℝ × (ℝ × ℝ) => H' p.1 p.2)
    (hlev : movedPoint H '' S = movedPoint H' '' S')
    (hfix : ∀ x ∈ (S ∪ S') ∩ pieceRim Z, H x.2 x.1 = H' x.2 x.1) :
    IsRelHomeomorph (pieceRim Z) S S' (transferPoint H H') (transferPoint H' H) := by
  have maps : ∀ {G G' : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {A A' : Set Trace.Space},
      movedPoint G '' A = movedPoint G' '' A' → MapsTo (transferPoint G G') A A' := by
    intro G G' A A' h x hx
    obtain ⟨y, hy, e⟩ := h.subset ⟨x, hx, rfl⟩
    exact eq_transferPoint e ▸ hy
  have cont : ∀ {G G' : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {A A' : Set Trace.Space}, IsCompact A →
      IsCompact A' → (Continuous fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) →
      (Continuous fun p : ℝ × (ℝ × ℝ) => G' p.1 p.2) →
      movedPoint G '' A = movedPoint G' '' A' → ContinuousOn (transferPoint G G') A := by
    intro G G' A A' hA hA' hG hG' h
    have cm : ∀ {K : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}, (Continuous fun p : ℝ × (ℝ × ℝ) => K p.1 p.2) →
        Continuous (movedPoint K) := fun hK =>
      (hK.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨movedPoint G ⁻¹' (movedPoint G' '' (C ∩ A')),
      (((hA'.inter_left hC).image (cm hG')).isClosed).preimage (cm hG), ?_⟩
    ext x
    refine ⟨fun ⟨hC', hx⟩ => ⟨⟨_, ⟨hC', maps h hx⟩, movedPoint_transferPoint x⟩, hx⟩,
      fun ⟨⟨y, hy, e⟩, hx⟩ => ⟨?_, hx⟩⟩
    rw [mem_preimage, ← eq_transferPoint e]
    exact hy.1
  have fixes : ∀ {G G' : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {x : Trace.Space}, G x.2 x.1 = G' x.2 x.1 →
      transferPoint G G' x = id x := fun h => by simp [transferPoint, h]
  exact ⟨cont hS hS' hH hH' hlev, cont hS' hS hH' hH hlev.symm, maps hlev, maps hlev.symm,
    fun x _ => transferPoint_transferPoint x, fun x _ => transferPoint_transferPoint x,
    fun x hx => fixes (hfix x ⟨Or.inl hx.1, hx.2⟩),
    fun x hx => fixes (hfix x ⟨Or.inr hx.1, hx.2⟩).symm⟩

variable {D D' : DrawnDiagram} {N : ℕ} {d : ℤ} {T T' : LocalTerm N}

/-- **Flat pieces are compact** and lie over the disc in the slab. -/
theorem isCompact_support_of_isFlatMap {F : GradedChainMap N D D' d} (hF : IsFlatMap U T F) :
    IsCompact T.support ∧ T.support ⊆ U ×ˢ Icc (0 : ℝ) 1 := by
  obtain ⟨m, hA, hm, hm', -, -, -, hFc⟩ := hF
  obtain ⟨hU, hUc, -, hDu, hD'u, hfit, -⟩ := id hA
  obtain ⟨W, hW, -⟩ := (hFc (fun _ => 0) _).2
    (TangleMaps.sameOuter_middleState (D' := D') hDu hD'u hfit.1 (fun _ => 0)
      (Fin.elim0 : Fin 0 → Fin 2))
  have hsub : T.support ⊆ U ×ˢ Icc (0 : ℝ) 1 := fun x hx => by
    obtain ⟨q, hq, hx'⟩ := mem_iUnion₂.1 hx
    rw [hW.1] at hq
    obtain ⟨t, r, -, e, -⟩ := hq
    refine ⟨fst_mem_of_mem_support hU.convex hW hx,
      convexHull_min (t := Prod.snd ⁻¹' Icc (0 : ℝ) 1) (range_subset_iff.2 fun i => ?_)
        ((convex_Icc 0 1).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ)) hx'⟩
    rw [e]
    exact W.mem_slab _ (Finset.mem_image.2 ⟨(t, _), Finset.mem_univ _, rfl⟩)
  exact ⟨(hUc.prod isCompact_Icc).of_isClosed_subset (isClosed_support_of_isRealizedBy hW) hsub,
    hsub⟩

/-- A homeomorphism that agrees with another off the interior of a set maps that set into its
image under the other. -/
theorem apply_mem_image {g h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hgh : EqOn g h (interior U)ᶜ) {q : ℝ × ℝ}
    (hq : q ∈ U) : g q ∈ h '' U := by
  refine ⟨h.symm (g q), by_contra fun hn => hn ?_, h.apply_symm_apply _⟩
  have e := hgh (x := h.symm (g q)) fun hi => hn (interior_subset hi)
  rw [h.apply_symm_apply] at e
  rwa [g.injective e]

/-- A point that is moved onto the projection of a drawn link is a point of its diagram. -/
theorem mem_diagramSupport_of_mem {A : DrawnLink} {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hg : EqOn g A.chart (diagramSupport A.diagram)) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ A.link.carrier) {q : ℝ × ℝ} (hq : g q = planeProj x) :
    q ∈ diagramSupport A.diagram := by
  obtain ⟨-, -, comp, u, hu, -, hcover, -⟩ := A.draws
  obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨e, s, hs, he⟩ := hcover i θ
  have hp : AffineMap.lineMap (A.diagram.tail e) (A.diagram.head e) s ∈ diagramSupport A.diagram :=
    mem_iUnion.2 ⟨e, segment_eq_image_lineMap ℝ (A.diagram.tail e) (A.diagram.head e) ▸
      mem_image_of_mem _ hs⟩
  rw [he, (hu e).2.2 s hs, ← hg hp] at hq
  exact g.injective hq ▸ hp

variable {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link} {z₀ z₁ : ℝ}

/-- **The levels of a flat piece are those of its surface**: they are moved into the levels of
any other flat piece under the same surface. -/
theorem image_movedPoint_subset (hsub : T.support ⊆ U ×ˢ Icc (0 : ℝ) 1)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) X.chart (interior U)ᶜ)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support))
    (hin' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₁ ∧ ∃ q ∈ U, H' t q = planeProj x ∧ (q, t) ∈ T'.support)) :
    movedPoint H '' T.support ⊆ movedPoint H' '' T'.support := by
  rintro _ ⟨⟨q, t⟩, hx, rfl⟩
  obtain ⟨hq, ht⟩ := hsub hx
  set p := H t q with hp
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![p.1, p.2, z₀]
  have hxp : planeProj x = p := rfl
  have himg : planeProj x ∈ X.chart '' U := hxp ▸ apply_mem_image (hout t ht) hq
  obtain ⟨-, q', -, hq', hmem⟩ :=
    (hin' t ht x himg).1 ((hin t ht x himg).2 ⟨rfl, q, hq, hxp.symm, hx⟩)
  exact ⟨(q', t), hmem, Prod.ext (hq'.trans hxp) rfl⟩

/-- A point of a flat piece in the planes is a point of the diagram there. -/
theorem mem_ends_of_mem (hsub : T.support ⊆ U ×ˢ Icc (0 : ℝ) 1)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) X.chart (interior U)ᶜ)
    (h0 : EqOn (H 0) X.chart (diagramSupport X.diagram))
    (h1 : EqOn (H 1) Y.chart (diagramSupport Y.diagram))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support))
    {q : ℝ × ℝ} {t : ℝ} (hx : (q, t) ∈ T.support) :
    (t = 0 → q ∈ diagramSupport X.diagram) ∧ (t = 1 → q ∈ diagramSupport Y.diagram) := by
  obtain ⟨hq, ht⟩ := hsub hx
  set p := H t q with hp
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![p.1, p.2, z₀]
  have hxp : planeProj x = p := rfl
  have hE := (hin t ht x (hxp ▸ apply_mem_image (hout t ht) hq)).2 ⟨rfl, q, hq, hxp.symm, hx⟩
  constructor <;> rintro rfl
  · obtain ⟨ε, hε, h⟩ := E.bottom'
    exact mem_diagramSupport_of_mem h0 (((h 0 hε).1 x).1 hE) hxp.symm
  · obtain ⟨ε, hε, h⟩ := E.top'
    exact mem_diagramSupport_of_mem h1 (((h 1 (by linarith)).1 x).1 hE) hxp.symm

/-- **Flat pieces under one surface have one map**, degree by degree. -/
theorem toFun_eq_of_levels {d' : ℤ} {F : GradedChainMap N X.diagram Y.diagram d}
    {G : GradedChainMap N X.diagram Y.diagram d'} (hF : IsFlatMap U T F) (hG : IsFlatMap U T' G)
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hH' : Continuous fun p : ℝ × (ℝ × ℝ) => H' p.1 p.2)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) X.chart (interior U)ᶜ)
    (hout' : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H' t) X.chart (interior U)ᶜ)
    (h0 : EqOn (H 0) X.chart (diagramSupport X.diagram))
    (h0' : EqOn (H' 0) X.chart (diagramSupport X.diagram))
    (h1 : EqOn (H 1) Y.chart (diagramSupport Y.diagram))
    (h1' : EqOn (H' 1) Y.chart (diagramSupport Y.diagram))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support))
    (hin' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₁ ∧ ∃ q ∈ U, H' t q = planeProj x ∧ (q, t) ∈ T'.support))
    (i : ℤ) : F.toFun i = G.toFun i := by
  obtain ⟨hS, hsub⟩ := isCompact_support_of_isFlatMap hF
  obtain ⟨hS', hsub'⟩ := isCompact_support_of_isFlatMap hG
  refine toFun_eq_of_relHomeomorph hF hG (isRelHomeomorph_levels hS hS' hH hH'
    (Subset.antisymm (image_movedPoint_subset hsub hout hin hin') (image_movedPoint_subset hsub' hout' hin' hin)) ?_) i
  rintro ⟨q, t⟩ ⟨hx, hrim⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := hx.elim (fun h => (hsub h).2) fun h => (hsub' h).2
  have he : (t = 0 → q ∈ diagramSupport X.diagram) ∧ (t = 1 → q ∈ diagramSupport Y.diagram) :=
    hx.elim (fun h => mem_ends_of_mem hsub hout h0 h1 hin h)
      fun h => mem_ends_of_mem hsub' hout' h0' h1' hin' h
  rcases hrim with hr | hr | hr
  · exact (hout t ht (rimPoints_subset hr)).trans (hout' t ht (rimPoints_subset hr)).symm
  · obtain rfl : t = 0 := hr
    exact (h0 (he.1 rfl)).trans (h0' (he.1 rfl)).symm
  · obtain rfl : t = 1 := hr
    exact (h1 (he.2 rfl)).trans (h1' (he.2 rfl)).symm

end FloerLinks.FlatMap

end
