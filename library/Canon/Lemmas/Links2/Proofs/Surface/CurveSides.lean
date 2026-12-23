/-
The two sides of a separating curve: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links2.Proofs.CollapseMap.AnnularBand
import Canon.Lemmas.Manifold.Orientation.HomeomorphPullback
import Canon.Lemmas.Manifold.OrientationAtlas
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSideHomology
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPart
import Canon.Published2.CurveSides
import Canon.Surface.Torus

/-!
# The two sides of a separating curve

In the proofs `Canon.SimpleClosedCurve.AreSides` describes the two sides of a smooth curve with the
help of a smooth band around it.  The official `Published2.CurveSides.AreSides` is about subsets of
a topological space, and asks for any collar of the curve.  A topological collar is an orientable
surface, so that a smooth curve in it is the core of a smooth band.

## Main results

* `Published2.Links.CurveSides.areSides_iff`: the two notions agree, for a given band.
* `Published2.Links.CurveSides.exists_areSides_iff`: they agree for some band.
-/

open Function Set Topology Canon
open scoped Manifold ContDiff

namespace Published2.Links.CurveSides

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- A smooth closed curve in an open annulus, which need not be smoothly embedded, is the core of a
smooth band. -/
theorem exists_band (γ : SimpleClosedCurve (𝓡 2) M) {f : Circle × ℝ → M} (hf : IsOpenEmbedding f)
    (hγ : γ.range ⊆ range f) :
    ∃ e : ℝ × ℝ → M, IsAnnularBand (𝓡 2) e ∧ ∀ t, e (t, 0) = γ t := by
  let W : TopologicalSpace.Opens M := ⟨range f, hf.isOpen_range⟩
  have hW : Manifold.IsOrientableB (𝓡 2) W := by
    let h : W ≃ₜ Circle × ℝ := hf.isEmbedding.toHomeomorph.symm
    obtain ⟨_, _, o, -⟩ := Homeomorph.exists_orientation_pullback (Surface.circleOrientation.prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) (Module.finBasis ℝ ℝ).orientation)) h
    exact Manifold.isOrientable_of_isOrientable (I₁ := (𝓡 1).prod 𝓘(ℝ, ℝ)) (by simp) (by simp) ⟨o⟩
  obtain ⟨o⟩ := hW
  obtain ⟨γ', hγ'⟩ := γ.exists_of_forall_mem (U := W) fun t => hγ ⟨t, rfl⟩
  obtain ⟨e, he, hcore, -⟩ := γ'.exists_band_subset o.toOther isOpen_univ (subset_univ _)
  refine ⟨fun q => e q, ⟨contMDiff_subtype_val.comp he.contMDiff,
    fun x s => congrArg Subtype.val (he.periodic x s),
    fun p q h => he.injective_mod p q (Subtype.ext h), fun q => ?_⟩,
    fun t => (congrArg Subtype.val (hcore t)).trans (hγ' t)⟩
  have h := mfderiv_comp q ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (he.contMDiff.mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at h
  have h' : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => (e q : M)) q : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => (L : ℝ × ℝ → _)) h
  exact h' ▸ he.bijective_mfderiv q

omit [T2Space M] [IsManifold (𝓡 2) ∞ M] in
/-- **The two sides of a curve, with their band.**  Let `e` be a smooth band around a smooth simple
closed curve in a surface.  The subsets `U` and `V` are the sides of the curve in the sense of the
proofs, on the positive and the negative side of `e`, if and only if they are its two sides in the
official sense and `U` contains a point on the positive side of `e`. -/
theorem areSides_iff (γ : SimpleClosedCurve (𝓡 2) M) {e : ℝ × ℝ → M} (he : IsAnnularBand (𝓡 2) e)
    (hcore : ∀ t, e (t, 0) = γ t) (U V : Set M) :
    γ.AreSides e U V ↔ Published2.CurveSides.AreSides γ.range U V ∧ e (0, 1) ∈ U := by
  constructor
  · intro h
    refine ⟨⟨h.isOpen_left, h.isOpen_right, h.isConnected_left, h.isConnected_right, h.disjoint,
      h.union_eq, CollapseMap.onAnnulus e, CollapseMap.isOpenEmbedding_onAnnulus he, ?_, ?_, ?_⟩,
      h.pos_subset ⟨_, ⟨trivial, mem_Ioi.2 one_pos⟩, rfl⟩⟩
    · ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨q, rfl⟩ := CollapseMap.isOpenQuotientMap_annulus.surjective p
        have hq : (q.1, 0) = q := Prod.ext rfl (Eq.symm hp)
        exact ⟨q.1, (hcore q.1).symm.trans ((congrArg e hq).trans
          (CollapseMap.onAnnulus_exp he q).symm)⟩
      · rintro ⟨t, rfl⟩
        exact ⟨_, rfl, (CollapseMap.onAnnulus_exp he (t, 0)).trans (hcore t)⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, rfl⟩ := CollapseMap.isOpenQuotientMap_annulus.surjective p
      exact h.pos_subset ⟨q, ⟨trivial, hp⟩, (CollapseMap.onAnnulus_exp he q).symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, rfl⟩ := CollapseMap.isOpenQuotientMap_annulus.surjective p
      exact h.neg_subset ⟨q, ⟨trivial, hp⟩, (CollapseMap.onAnnulus_exp he q).symm⟩
  · rintro ⟨h, h1U⟩
    obtain ⟨f, hf, hfγ, -, hfV⟩ := h.exists_collar
    have hpos := he.image_prod_subset_compl hcore (self_notMem_Ioi (a := (0 : ℝ)))
    have hneg := he.image_prod_subset_compl hcore (self_notMem_Iio (a := (0 : ℝ)))
    rw [← h.union_eq] at hpos hneg
    have hposU : e '' (univ ×ˢ Ioi 0) ⊆ U :=
      ((he.isConnected_image_prod isConnected_Ioi).isPreconnected.subset_or_subset
        h.isOpen_left h.isOpen_right h.disjoint hpos).resolve_right fun h2 =>
          disjoint_left.1 h.disjoint h1U (h2 ⟨_, ⟨trivial, mem_Ioi.2 one_pos⟩, rfl⟩)
    refine ⟨he, hcore, h.isOpen_left, h.isOpen_right, h.isConnected_left, h.isConnected_right,
      h.disjoint, h.union_eq, hposU,
      ((he.isConnected_image_prod isConnected_Iio).isPreconnected.subset_or_subset
        h.isOpen_left h.isOpen_right h.disjoint hneg).resolve_left fun h2 => ?_⟩
    -- the lower half of the collar comes close to the curve, so the band meets `V`
    obtain ⟨⟨z, _⟩, rfl, hz⟩ := hfγ.ge ⟨0, rfl⟩
    have hopen : IsOpen {s : ℝ | f (z, s) ∈ range e} :=
      he.isLocalDiffeomorph.isOpenMap.isOpen_range.preimage (hf.continuous.comp (by fun_prop))
    obtain ⟨s, ⟨q, hq⟩, hs⟩ := mem_closure_iff.1 (by simp : (0 : ℝ) ∈ closure (Iio 0)) _ hopen
      ⟨(0, 0), (hcore 0).trans hz.symm⟩
    have hV : f (z, s) ∈ V := hfV ⟨(z, s), hs, rfl⟩
    rcases lt_trichotomy q.2 0 with hq2 | hq2 | hq2
    · exact disjoint_left.1 h.disjoint (h2 ⟨q, ⟨trivial, hq2⟩, hq⟩) hV
    · have hq0 : (q.1, 0) = q := Prod.ext rfl hq2.symm
      have hc : f (z, s) ∈ γ.rangeᶜ := h.union_eq ▸ .inr hV
      exact hc ⟨q.1, (hcore q.1).symm.trans ((congrArg e hq0).trans hq)⟩
    · exact disjoint_left.1 h.disjoint (hposU ⟨q, ⟨trivial, hq2⟩, hq⟩) hV

/-- **The two sides of a curve.**  For every smooth simple closed curve in a surface and all subsets
`U` and `V`, these are the two sides of the curve in the official sense if and only if they are its
sides in the sense of the proofs, for some smooth band around the curve. -/
theorem exists_areSides_iff (γ : SimpleClosedCurve (𝓡 2) M) (U V : Set M) :
    (∃ e, γ.AreSides e U V) ↔ Published2.CurveSides.AreSides γ.range U V := by
  refine ⟨fun ⟨e, h⟩ => ((areSides_iff γ h.isAnnularBand h.core U V).1 h).1, fun h => ?_⟩
  obtain ⟨f, hf, hfγ, hfU, hfV⟩ := h.exists_collar
  obtain ⟨e, he, hcore⟩ := exists_band γ hf (hfγ ▸ image_subset_range f _)
  have h1 : e (0, 1) ∈ U ∪ V := h.union_eq ▸
    he.image_prod_subset_compl hcore (self_notMem_Ioi (a := (0 : ℝ)))
      ⟨_, ⟨trivial, mem_Ioi.2 one_pos⟩, rfl⟩
  rcases h1 with h1 | h1
  · exact ⟨e, (areSides_iff γ he hcore U V).2 ⟨h, h1⟩⟩
  · refine ⟨_, SimpleClosedCurve.AreSides.symm ((areSides_iff γ he hcore V U).2 ⟨?_, h1⟩)⟩
    refine ⟨h.isOpen_right, h.isOpen_left, h.isConnected_right, h.isConnected_left,
      h.disjoint.symm, (union_comm V U).trans h.union_eq, fun p => f (p.1, -p.2), ?_, ?_, ?_, ?_⟩
    · exact hf.comp ((Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
    · rw [← hfγ]
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1, -p.2), neg_eq_zero.2 hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1, -p.2), neg_eq_zero.2 hp, by simp⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hfV ⟨(p.1, -p.2), (neg_lt_zero.2 hp : -p.2 < 0), rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hfU ⟨(p.1, -p.2), (neg_pos.2 hp : 0 < -p.2), rfl⟩

end Published2.Links.CurveSides
