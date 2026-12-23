/-
Foams between resolutions moved by affine maps.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FloerLinks.Moved.Complex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Moved foams and pieces

An oriented affine map applied at every height takes a foam between two resolutions to a foam
between the moved resolutions whose map corresponds, and a piece in a disc to a piece in the moved
disc.

* `FloerLinks.OrientedAffine.foam`: the moved foam.
* `FloerLinks.OrientedAffine.foamMap_foam`: its map.
* `FloerLinks.OrientedAffine.term`: the moved piece.
* `FloerLinks.OrientedAffine.isRealizedBy_term`: it is realised by the moved foam.
-/

open GlFoam GlFoam.Triangulation FoamCat

noncomputable section

namespace FloerLinks

namespace OrientedAffine

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (A : OrientedAffine) {N : ℕ} {D D' : DrawnDiagram}

/-- The map applied at every height. -/
def space : ((ℝ × ℝ) × ℝ) ≃ᵃ[ℝ] ((ℝ × ℝ) × ℝ) := A.map.prodCongr (AffineEquiv.refl ℝ ℝ)

/-- It is the map of the plane at every height. -/
theorem coe_space : ⇑A.space = planeMap A.perm := rfl

/-- The map as a homeomorphism of the plane. -/
def planeHomeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (AffineEquiv.toContinuousAffineEquiv A.map).toHomeomorph

/-- The homeomorphism is the map. -/
theorem coe_planeHomeo : ⇑A.planeHomeo = A.map := rfl

/-- The map applied at every height keeps hulls. -/
theorem image_space_convexHull (s : Set ((ℝ × ℝ) × ℝ)) :
    planeMap A.perm '' convexHull ℝ s = convexHull ℝ (planeMap A.perm '' s) :=
  A.space.toAffineMap.image_convexHull s

/-- Determinants in space are multiplied by the factor. -/
theorem det3_sub (p q r s t u : (ℝ × ℝ) × ℝ) :
    det3 (planeMap A.perm p - planeMap A.perm q) (planeMap A.perm r - planeMap A.perm s)
        (planeMap A.perm t - planeMap A.perm u) =
      A.scale * det3 (p - q) (r - s) (t - u) := by
  have h : ∀ a b c : (ℝ × ℝ) × ℝ,
      det3 a b c = c.2 * det2 a.1 b.1 - b.2 * det2 a.1 c.1 + a.2 * det2 b.1 c.1 := fun a b c => by
    simp only [det3, det2]; ring
  simp only [h, planeMap_apply, Prod.fst_sub, Prod.snd_sub]
  show _ * det2 (A.map _ - A.map _) (A.map _ - A.map _) -
      _ * det2 (A.map _ - A.map _) (A.map _ - A.map _) +
      _ * det2 (A.map _ - A.map _) (A.map _ - A.map _) = _
  rw [A.det2_map_diff, A.det2_map_diff, A.det2_map_diff]
  ring

/-- **The moved foam.** -/
def foam {Γ Γ' Δ Δ' : PlaneWeb} (hΓ : PlaneWeb.IsRenaming A.perm Γ Δ)
    (hΓ' : PlaneWeb.IsRenaming A.perm Γ' Δ') (W : FoamBetween Γ Γ') : FoamBetween Δ Δ' where
  toDecoratedFoam := W.toDecoratedFoam.mapVertices (planeMap A.perm).injective
  mem_slab := (W.toSlab.rename hΓ hΓ').mem_slab
  lower_collar := (W.toSlab.rename hΓ hΓ').lower_collar
  upper_collar := (W.toSlab.rename hΓ hΓ').upper_collar
  boundary_mem_planes := (W.toSlab.rename hΓ hΓ').boundary_mem_planes
  embedded := by
    obtain ⟨-, h₂, h₃, h₄⟩ := W.embedded
    refine ⟨Function.injective_id.injOn, fun t => ?_, fun t t' => ?_, fun s hs => ?_⟩
    · exact (h₂ t).map' A.space.toAffineMap A.space.injective
    · have hr : ∀ t, Set.range (id ∘ fun k => planeMap A.perm (W.vertex t k)) =
          planeMap A.perm '' Set.range (id ∘ W.vertex t) := fun t => by
        rw [← Set.range_comp]; rfl
      suffices key : ∀ t t' : Fin W.numTriangles,
          convexHull ℝ (Set.range (id ∘ fun k => planeMap A.perm (W.vertex t k))) ∩
            convexHull ℝ (Set.range (id ∘ fun k => planeMap A.perm (W.vertex t' k))) ⊆
          convexHull ℝ (id '' (Set.range (fun k => planeMap A.perm (W.vertex t k)) ∩
            Set.range fun k => planeMap A.perm (W.vertex t' k))) from key t t'
      intro t t'
      rw [hr, hr, ← A.image_space_convexHull, ← A.image_space_convexHull,
        ← Set.image_inter (planeMap A.perm).injective]
      refine (Set.image_mono (h₃ t t')).trans ?_
      rw [A.image_space_convexHull, Set.image_id, Set.image_id,
        Set.image_inter (planeMap A.perm).injective, ← Set.range_comp, ← Set.range_comp]
      rfl
    · have hs' := (W.toDecoratedFoam.isThick_mapVertices (planeMap A.perm).injective s).1 hs
      exact (rightHandOrder_of_scale A.scale_pos (A.det3_sub _ _ _ _ _ _)
        (A.det3_sub _ _ _ _ _ _) (A.det3_sub _ _ _ _ _ _)).2 (h₄ s hs')

/-- The map of the moved foam corresponds to the map of the foam. -/
theorem foamMap_foam {r : D.State} {r' : D'.State}
    (W : FoamBetween (D.resolution r) (D'.resolution r'))
    (x : StateSpace N ℤ (D.resolution r)) :
    StateSpace.foamMap N ℤ (A.foam (A.isRenaming_resolution D r) (A.isRenaming_resolution D' r') W)
        (A.stateSpaceEquiv N D r x) =
      A.stateSpaceEquiv N D' r' (StateSpace.foamMap N ℤ W x) :=
  LinearMap.congr_fun (foamMap_comp_renameEquiv
    (DrawnDiagram.isDualWeb_resolution D N r) (DrawnDiagram.isDualWeb_resolution D' N r')
    (DrawnDiagram.isDualWeb_resolution (A.diagram D) N _)
    (DrawnDiagram.isDualWeb_resolution (A.diagram D') N _)
    (A.isRenaming_resolution D r) (A.isRenaming_resolution D' r') W (A.foam _ _ W)
    (isRenamed_mapVertices _)) x

variable {Γ Γ' Δ Δ' : PlaneWeb} (hΓ : PlaneWeb.IsRenaming A.perm Γ Δ)
  (hΓ' : PlaneWeb.IsRenaming A.perm Γ' Δ')

/-- The support of a web is moved with it. -/
theorem image_webSupport (h : PlaneWeb.IsRenaming A.perm Γ Δ) :
    A.map '' webSupport Γ = webSupport Δ := by
  simp only [webSupport, Set.image_iUnion, A.image_segment]
  refine subset_antisymm (Set.iUnion_subset fun e => ?_) (Set.iUnion_subset fun e' => ?_)
  · obtain ⟨e', ht, hh, -⟩ := h.exists_image e
    exact Set.subset_iUnion_of_subset e' (by rw [ht, hh]; rfl)
  · obtain ⟨e, ht, hh, -⟩ := h.exists_preimage e'
    exact Set.subset_iUnion_of_subset e (by rw [ht, hh]; rfl)

/-- A product set is moved factor by factor. -/
theorem image_prod (s : Set (ℝ × ℝ)) (t : Set ℝ) :
    planeMap A.perm '' (s ×ˢ t) = (A.map '' s) ×ˢ t := by
  ext ⟨p, h⟩
  constructor
  · rintro ⟨⟨q, h'⟩, ⟨hq, ht⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact ⟨⟨q, hq, rfl⟩, ht⟩
  · rintro ⟨⟨q, hq, e⟩, ht⟩
    exact ⟨(q, h), ⟨hq, ht⟩, Prod.ext e rfl⟩

/-- The vertices of a triangle of the moved foam. -/
theorem range_vertex_foam (W : FoamBetween Γ Γ')
    (t : Fin W.numTriangles) :
    Set.range ((A.foam hΓ hΓ' W).vertex t) = planeMap A.perm '' Set.range (W.vertex t) :=
  (Set.range_comp (planeMap A.perm) (W.vertex t))

/-- The support of the moved foam. -/
theorem foamSupport_foam (W : FoamBetween Γ Γ') :
    foamSupport (A.foam hΓ hΓ' W) = planeMap A.perm '' foamSupport W := by
  simp only [foamSupport, Set.image_iUnion, A.image_space_convexHull]
  exact Set.iUnion_congr fun t => congrArg (convexHull ℝ) (A.range_vertex_foam hΓ hΓ' W t)

/-- The moved piece: its triangles and dots are moved. -/
def term (T : LocalTerm N) : LocalTerm N :=
  (T.coeff, (fun p => (fun i => planeMap A.perm (p.1 i), p.2)) '' T.pieces,
    T.dots.map fun d => (planeMap A.perm d.1, d.2))

/-- The coefficient stays. -/
theorem coeff_term (T : LocalTerm N) : (A.term T).coeff = T.coeff := rfl

/-- The points of the moved piece. -/
theorem support_term (T : LocalTerm N) :
    (A.term T).support = planeMap A.perm '' T.support := by
  simp only [LocalTerm.support, Set.image_iUnion, A.image_space_convexHull]
  show ⋃ p ∈ (fun p => ((fun i => planeMap A.perm (p.1 i), p.2) :
      (Fin 3 → (ℝ × ℝ) × ℝ) × ℕ)) '' T.pieces, convexHull ℝ (Set.range p.1) = _
  rw [Set.biUnion_image]
  exact Set.iUnion₂_congr fun p _ => congrArg (convexHull ℝ) (Set.range_comp (planeMap A.perm) p.1)

/-- The dots of the moved piece decorate the moved foam. -/
theorem hasDots_foam (W : FoamBetween Γ Γ')
    (dots : List (((ℝ × ℝ) × ℝ) × ℕ)) (h : HasDots W dots) :
    HasDots (A.foam hΓ hΓ' W) (dots.map fun d => (planeMap A.perm d.1, d.2)) := by
  classical
  obtain ⟨site, h₁, h₂⟩ := h
  have hinj := (planeMap A.perm).injective
  let F : Facet W.vertex → Facet (A.foam hΓ hΓ' W).vertex :=
    Quot.map id fun t t' ht => (W.toDecoratedFoam.regularAdj_mapVertices hinj t t').2 ht
  have hFu : ∀ f, W.toDecoratedFoam.unmapFacet hinj (F f) = f := by
    intro f; induction f using Quot.ind with | _ t => rfl
  have huF : ∀ f, F (W.toDecoratedFoam.unmapFacet hinj f) = f := by
    intro f; induction f using Quot.ind with | _ t => rfl
  refine ⟨fun k => F (site (k.cast (List.length_map _))), fun k => ?_, fun f => ?_⟩
  · obtain ⟨hk, hk'⟩ := h₁ (k.cast (List.length_map _))
    have he : (dots.map fun d => (planeMap A.perm d.1, d.2))[k].1 =
        planeMap A.perm (dots[k.cast (List.length_map _)]).1 :=
      congrArg Prod.fst (List.getElem_map (fun d : ((ℝ × ℝ) × ℝ) × ℕ => (planeMap A.perm d.1, d.2)))
    refine ⟨?_, fun t ht => ?_⟩
    · rw [he, A.foamSupport_foam hΓ hΓ']
      exact Set.mem_image_of_mem _ hk
    · refine congrArg F (hk' t (hinj.mem_set_image.1 ?_))
      rw [A.image_space_convexHull]
      exact (congrArg (fun s => _ ∈ convexHull ℝ s) (A.range_vertex_foam hΓ hΓ' W t)).mp (he ▸ ht)
  · show ((W.decoration (W.toDecoratedFoam.unmapFacet hinj f)).1 :
        MvPolynomial (Fin (W.thickness (W.toDecoratedFoam.unmapFacet hinj f))) ℤ) =
      ∏ k ∈ Finset.univ.filter _, MvPolynomial.esymm _ ℤ _
    rw [h₂]
    refine Finset.prod_bij (fun k _ => k.cast (List.length_map _).symm) (fun k hk => ?_)
      (fun a _ b _ e => Fin.cast_injective _ e) (fun k hk => ⟨k.cast (List.length_map _), ?_, rfl⟩)
      (fun k _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact (congrArg F hk).trans (huF f)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [← hk, hFu]
    · simp
      rfl

/-- **The moved piece is realised by the moved foam.** -/
theorem isRealizedBy_term {U : Set (ℝ × ℝ)} {T : LocalTerm N}
    {W : FoamBetween Γ Γ'} (h : T.IsRealizedBy U W) :
    (A.term T).IsRealizedBy (A.map '' U) (A.foam hΓ hΓ' W) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have hint : interior (A.map '' U) = A.map '' interior U := by
    rw [← A.coe_planeHomeo, A.planeHomeo.image_interior]
  have hmem : ∀ {S : Set (ℝ × ℝ)} {v : (ℝ × ℝ) × ℝ},
      (planeMap A.perm v).1 ∈ A.map '' S ↔ v.1 ∈ S :=
    A.map.injective.mem_set_image
  refine ⟨?_, fun t ht => ?_, ?_, fun d hd => ?_, A.hasDots_foam hΓ hΓ' W T.dots h₅⟩
  · show (fun p => ((fun i => planeMap A.perm (p.1 i), p.2) :
      (Fin 3 → (ℝ × ℝ) × ℝ) × ℕ)) '' T.pieces = _
    rw [h₁]
    ext p
    constructor
    · rintro ⟨q, ⟨t, s, hin, hq, hth⟩, rfl⟩
      exact ⟨t, s, fun i => hmem.2 (hin i), funext fun i => by
        show planeMap A.perm (q.1 i) = _
        rw [hq]; rfl, hth⟩
    · rintro ⟨t, s, hin, hp, hth⟩
      refine ⟨(fun i => W.vertex t (i + s), p.2), ⟨t, s, fun i => hmem.1 (hin i), rfl, hth⟩, ?_⟩
      exact Prod.ext hp.symm rfl
  · obtain ⟨i, hi⟩ := ht
    refine (congrArg (convexHull ℝ) (A.range_vertex_foam hΓ hΓ' W t)).trans_subset ?_
    have := Set.image_mono (f := planeMap A.perm) (h₂ t ⟨i, fun h => hi (hmem.2 h)⟩)
    rw [A.image_space_convexHull, A.image_prod,
      Set.image_sdiff A.map.injective, A.image_webSupport hΓ, ← hint] at this
    exact this
  · rw [A.foamSupport_foam hΓ hΓ', ← A.image_webSupport hΓ, ← Set.image_sdiff A.map.injective,
      ← A.image_prod]
    exact Set.image_mono h₃
  · replace hd : d ∈ T.dots.map fun d => (planeMap A.perm d.1, d.2) := hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    rw [hint]
    exact hmem.2 (h₄ e he)

/-- Pieces of discs go to pieces of discs. -/
theorem isDiscs_term {T : LocalTerm N} {through : Prop} (h : T.IsDiscs through) :
    (A.term T).IsDiscs through := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  let Φ : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ := A.planeHomeo.prodCongr (Homeomorph.refl ℝ)
  have hΦ : ⇑Φ = planeMap A.perm := funext fun v => Prod.ext (congrFun A.coe_planeHomeo v.1) rfl
  refine ⟨h₁, show T.dots.map _ = [] by rw [h₂]; rfl, fun x hx => ?_⟩
  rw [support_term, ← hΦ] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨⟨e⟩, h₄⟩ := h₃ y hy
  rw [← Φ.image_connectedComponentIn hy]
  refine ⟨⟨(Φ.image _).symm.trans e⟩, fun ht h hh => ?_⟩
  obtain ⟨z, hz, hzh⟩ := h₄ ht h hh
  exact ⟨Φ z, Set.mem_image_of_mem _ hz, hzh⟩

end OrientedAffine

end FloerLinks

end
