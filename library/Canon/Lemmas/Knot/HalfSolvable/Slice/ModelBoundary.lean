/-
The boundary of the glued four-manifold as the zero surgery.
-/
import Canon.Lemmas.ChainFactorization.Gluing.GluedManifold
import Canon.Lemmas.Knot.HalfSolvable.Slice.Boundary
import Canon.Lemmas.Knot.HalfSolvable.Slice.SeamRim

/-!
# The boundary of `B⁴ ∪ (H × S¹)`

The rest of the band in the sphere is the sphere without the open band, and that of the cut
surface times the arc is the union of the capping disc times the circle and of the surface times
the outer arc.  Glued along their edge they are the zero surgery.

## Main results

* `Knot.HalfSolvable.exists_boundaryEmbedding`: the zero surgery embedded onto the boundary, with
  a circle over a point of the capping disc.
-/

open Set Metric Topology BlobComplex
open scoped Manifold

noncomputable section

/-- The rest of a part of the boundary consists of the points that are not interior points of the
part. -/
theorem BlobComplex.BoundaryPart.mem_range_restIncl_iff {k : ℕ} {M : BlobComplex.Manifold (k + 1)}
    {Y : BlobComplex.Manifold k} (p : BoundaryPart M Y) (x : M.boundary) :
    x ∈ range p.restIncl ↔ ∀ y, p.incl y = x → y ∈ Y.rim := by
  refine ⟨fun hx y hy => (p.incl_mem_range_restIncl_iff y).1 (hy ▸ hx), fun h => ?_⟩
  rcases p.mem_range_or x with ⟨y, rfl⟩ | hx
  exacts [(p.incl_mem_range_restIncl_iff y).2 (h y rfl), hx]

namespace Knot.HalfSolvable

open CappedTube (Sphere₃)
open SliceBoundary (Iv Disc arcPoint)
open Surface (StandardCut.carrier)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {g : ℕ}

/-- **The zero surgery is the boundary of the glued space**: some embedding has the images of the
two rests as its range, and over some point of the solid it has the whole circle. -/
theorem exists_boundaryEmbedding (β : C(StandardCut.carrier g × ℝ, T.exterior))
    (hβ : IsOpenEmbedding β)
    (r : TopManifold.boundary 2 (StandardCut.carrier g) ≃ₜ Circle)
    (hrim : ∀ z s, β (z.1, s) = T.framingTorus (r z, arcPoint s))
    (htor : ∀ q, β q ∈ range T.framingTorus →
      q.1 ∈ TopManifold.boundary 2 (StandardCut.carrier g))
    (p : BoundaryPart ballPiece (seamPiece g)) (hp : p.incl = ballSeam β)
    (p' : BoundaryPart (solidPiece g) (seamPiece g)) (hp' : p'.incl = solidSeam g) :
    ∃ i : C(T.ZeroSurgerySpace, p.GlueSpace p'), IsEmbedding i ∧
      range i = p.restsImage p' ∧
      ∃ h : Manifold3.smoothHandlebody g, ∃ v : C(Circle, T.ZeroSurgerySpace),
        ∀ θ, i (v θ) = GluedSpace.inr p.inclVal p'.inclVal (h, θ) := by
  have : CompactSpace (StandardCut.carrier g) :=
    (Surface.StandardCut.isOfType_carrier g).compactSpace
  let rim : C(Circle, StandardCut.carrier g) :=
    ⟨fun z => (r.symm z).1, continuous_subtype_val.comp r.symm.continuous⟩
  have hrimset : range rim = TopManifold.boundary 2 (StandardCut.carrier g) := by
    rw [show ⇑rim = Subtype.val ∘ r.symm from rfl, r.symm.surjective.range_comp, Subtype.range_coe]
  obtain ⟨δ, hδ, hδr, hδz⟩ := exists_capDisc r.symm
  let βI : C(StandardCut.carrier g × Iv, T.exterior) :=
    ⟨fun q => β (q.1, q.2), β.continuous.comp (by fun_prop)⟩
  let ι : C(StandardCut.carrier g, Surface.standard g) :=
    ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let iArc : C(Iv, Circle) :=
    ⟨fun s => arcPoint s, SliceBoundary.continuous_arcPoint.comp continuous_subtype_val⟩
  have ha := p.isClosedEmbedding_inclVal
  have hb := p'.isClosedEmbedding_inclVal
  have mem₁ : ∀ y : Sphere₃, y ∈ SliceBoundary.cutSphere T rim βI ↔
      sphereToBoundary y ∈ range p.restIncl := fun y => by
    rw [p.mem_range_restIncl_iff, hp]
    constructor
    · intro hy q hq
      by_contra hq'
      rw [mem_rim_seamPiece, not_or, ← hrimset] at hq'
      refine hy ⟨q, ⟨hq'.1, ?_, ?_⟩, sphereToBoundary.injective hq⟩
      · exact lt_of_le_of_ne q.2.2.1 fun h => hq'.2 (Or.inl h.symm)
      · exact lt_of_le_of_ne q.2.2.2 fun h => hq'.2 (Or.inr h)
    · rintro h ⟨q, ⟨hq₁, hq₂, hq₃⟩, rfl⟩
      rcases mem_rim_seamPiece.1 (h q rfl) with h' | h' | h'
      · exact hq₁ (hrimset.symm.subset h')
      · exact hq₂.ne' h'
      · exact hq₃.ne h'
  have hδι : ∀ (x : StandardCut.carrier g), ι x ∈ range δ ↔
      x ∈ TopManifold.boundary 2 (StandardCut.carrier g) := fun x => by
    rw [hδr, mem_boundary_cutCarrier]
    exact ⟨fun h => le_antisymm x.2.2 h, fun h => h.ge⟩
  have mem₂ : ∀ q : Surface.standard g × Circle, q ∈ SliceBoundary.cutSide δ outerArc ↔
      surfaceToBoundary g q ∈ range p'.restIncl := fun q => by
    rw [p'.mem_range_restIncl_iff, hp']
    constructor
    · intro hq y hy
      obtain rfl := (surfaceToBoundary g).injective hy
      rw [mem_rim_seamPiece]
      rcases hq with hq | ⟨t, ht⟩
      · exact Or.inl ((hδι y.1).1 hq)
      · obtain ⟨hst, hend⟩ := (arcPoint_eq_outerArc_iff y.2 t).1 ht.symm
        exact Or.inr hend
    · intro h
      by_cases hδq : q.1 ∈ range δ
      · exact Or.inl hδq
      rcases exists_outerArc_or_arcPoint q.2 with ⟨s, hs⟩ | ⟨t, ht⟩
      · have hle : (q.1 : EuclideanSpace ℝ (Fin 3)) 0 ≤ Surface.StandardCut.level g := by
          by_contra hc
          rw [hδr] at hδq
          exact hδq (not_le.1 hc).le
        rcases mem_rim_seamPiece.1 (h (⟨q.1, q.1.2, hle⟩, s)
          (congrArg (surfaceToBoundary g) (Prod.ext rfl hs))) with h' | h'
        · exact absurd ((hδι ⟨q.1, q.1.2, hle⟩).2 h') hδq
        · exact Or.inr ⟨s, (outerArc_of_end h').trans hs⟩
      · exact Or.inr ⟨t, ht⟩
  let f₁ : C(SliceBoundary.cutSphere T rim βI, ↥(p.restsImage p')) :=
    ⟨fun y => ⟨GluedSpace.inl p.inclVal p'.inclVal (sphereToBoundary y.1).1, Or.inl (by
        obtain ⟨a, ha⟩ := (mem₁ y.1).1 y.2
        exact ⟨a, by simp [ha]⟩)⟩,
      ((GluedSpace.isClosedEmbedding_inl ha hb).continuous.comp (continuous_subtype_val.comp
        (sphereToBoundary.continuous.comp continuous_subtype_val))).subtype_mk _⟩
  let f₂ : C(SliceBoundary.cutSide δ outerArc, ↥(p.restsImage p')) :=
    ⟨fun q => ⟨GluedSpace.inr p.inclVal p'.inclVal (surfaceToBoundary g q.1).1, Or.inr (by
        obtain ⟨a, ha⟩ := (mem₂ q.1).1 q.2
        exact ⟨a, by simp [ha]⟩)⟩,
      ((GluedSpace.isClosedEmbedding_inr ha hb).continuous.comp (continuous_subtype_val.comp
        ((surfaceToBoundary g).continuous.comp continuous_subtype_val))).subtype_mk _⟩
  have D : SliceBoundary.GluingData f₁ f₂ ι iArc := {
    hrim := fun z s => by
      show β ((r.symm z).1, (s : ℝ)) = _
      rw [hrim, r.apply_symm_apply]
    htor := fun q hq => hrimset.symm.subset (htor (q.1, (q.2 : ℝ)) hq)
    hβ := fun q q' h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hβ.injective h)
      exact Prod.ext h₁ (Subtype.ext h₂)
    hι := fun x y h => Subtype.ext
      (congrArg (fun a : Surface.standard g => (a : EuclideanSpace ℝ (Fin 3))) h)
    hδ := hδ
    hιδ := fun x u => by
      constructor
      · intro h
        let z : Circle := r ⟨x, (hδι x).1 ⟨u, h.symm⟩⟩
        have hz : (rim z : StandardCut.carrier g) = x :=
          congrArg Subtype.val (r.symm_apply_apply _)
        refine ⟨z, hz.symm, hδ (h.symm.trans (Subtype.ext ?_))⟩
        rw [hδz]
        exact congrArg (fun a : StandardCut.carrier g => (a : EuclideanSpace ℝ (Fin 3))) hz.symm
      · rintro ⟨z, rfl, rfl⟩
        exact Subtype.ext (hδz z).symm
    hcovS := eq_univ_of_forall fun q => by
      by_cases hq : (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ Surface.StandardCut.level g
      · exact Or.inl ⟨⟨q, q.2, hq⟩, rfl⟩
      · exact Or.inr (hδr.symm.subset (not_le.1 hq).le)
    hi := fun s t h => Subtype.ext (SliceBoundary.arcPoint_injective h)
    hj := outerArc_injective
    hcovC := eq_univ_of_forall fun z => (exists_outerArc_or_arcPoint z).imp id id
    hij := fun s t => arcPoint_eq_outerArc_iff s t
    hf₁ := fun y y' h => Subtype.ext (sphereToBoundary.injective (Subtype.ext
      (GluedSpace.inl_injective ha.injective hb.injective (congrArg Subtype.val h))))
    hf₂ := fun q q' h => Subtype.ext ((surfaceToBoundary g).injective (Subtype.ext
      (GluedSpace.inr_injective ha.injective hb.injective (congrArg Subtype.val h))))
    hcov := eq_univ_of_forall fun x => by
      rcases x.2 with ⟨a, ha'⟩ | ⟨a, ha'⟩
      · obtain ⟨y, hy⟩ := sphereToBoundary.surjective (p.restIncl a)
        exact Or.inl ⟨⟨y, (mem₁ y).2 ⟨a, hy.symm⟩⟩, Subtype.ext (by
          show GluedSpace.inl _ _ (sphereToBoundary y).1 = _
          rw [hy, ← ha'])⟩
      · obtain ⟨q, hq⟩ := (surfaceToBoundary g).surjective (p'.restIncl a)
        exact Or.inr ⟨⟨q, (mem₂ q).2 ⟨a, hq.symm⟩⟩, Subtype.ext (by
          show GluedSpace.inr _ _ (surfaceToBoundary g q).1 = _
          rw [hq, ← ha'])⟩
    hedge := fun y q => by
      constructor
      · intro h
        obtain ⟨z, hz, hz'⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1
          (congrArg Subtype.val h)
        have hy : sphereToBoundary y.1 = p.incl z := Subtype.ext hz
        have hr : z ∈ (seamPiece g).rim :=
          (p.incl_mem_range_restIncl_iff z).1 (hy ▸ (mem₁ y.1).1 y.2)
        refine ⟨z.1, z.2, (mem_rim_seamPiece.1 hr).imp (fun h => hrimset.symm.subset h) id, ?_, ?_⟩
        · rw [hp] at hy
          exact sphereToBoundary.injective hy
        · have hq : surfaceToBoundary g q.1 = solidSeam g z := hp' ▸ (Subtype.ext hz' :)
          exact (surfaceToBoundary g).injective hq
      · rintro ⟨x, s, -, hy, hq⟩
        refine Subtype.ext ((GluedSpace.inl_eq_inr_iff ha.injective hb.injective).2
          ⟨(x, s), ?_, ?_⟩)
        · show (sphereToBoundary y.1).1 = (p.incl (x, s)).1
          rw [hp, hy]
          rfl
        · show (surfaceToBoundary g q.1).1 = (p'.incl (x, s)).1
          rw [hp', hq]
          rfl }
  have hopen : IsOpen (SliceBoundary.openBand T βI) := by
    have : SliceBoundary.openBand T βI = β '' (univ ×ˢ Ioo (-1) 1) := by
      ext w
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(q.1, q.2), ⟨mem_univ _, hq⟩, rfl⟩
      · rintro ⟨q, ⟨-, hq⟩, rfl⟩
        exact ⟨(q.1, ⟨q.2, hq.1.le, hq.2.le⟩), hq, rfl⟩
    rw [this]
    exact hβ.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have : CompactSpace (solidPiece g) := (solidPiece g).compactSpace
  have : CompactSpace ballPiece := ballPiece.compactSpace
  have : T2Space (p.GlueSpace p') := GluedSpace.t2Space ha hb
  obtain ⟨e⟩ := SliceBoundary.nonempty_homeomorph_zeroSurgerySpace D hopen
  let d : Disc := ⟨0, mem_closedBall_self zero_le_one⟩
  let v : C(Circle, T.ZeroSurgerySpace) :=
    ⟨fun θ => e (f₂ ⟨(δ d, θ), Or.inl (mem_range_self d)⟩), e.continuous.comp
      (f₂.continuous.comp (Continuous.subtype_mk (by fun_prop) _))⟩
  refine ⟨⟨Subtype.val ∘ e.symm, continuous_subtype_val.comp e.symm.continuous⟩,
    IsEmbedding.subtypeVal.comp e.symm.isEmbedding, ?_,
    ⟨(δ d).1, Surface.StandardSolid.standard_subset_solid g (δ d).2⟩, v, fun θ => ?_⟩
  · exact (e.symm.surjective.range_comp _).trans Subtype.range_coe
  · show (e.symm (e _) : p.GlueSpace p') = _
    rw [e.symm_apply_apply]
    rfl

end Knot.HalfSolvable

end
