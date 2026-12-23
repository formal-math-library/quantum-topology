/-
An ideal triangulation whose tetrahedra fill a knot complement triangulates an exterior of the knot.
-/
import Canon.Lemmas.FurtherTheory.IdealExterior.Proofs.Filling
import Canon.Lemmas.FurtherTheory.IdealExterior.WholeMap
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.TorusHomeomorph

/-!
# Ideal triangulations of knot complements and of knot exteriors

Let tetrahedra be glued with one vertex, whose link is a torus, and let the glued space without the
vertex be embedded in the 3-sphere as the complement of a smooth knot.  Then the tetrahedra with
their corners cut off are glued to the exterior of a tube of the knot, by a map that agrees with
the embedding away from the corners.

## Main results

* `FurtherTheory.IdealExterior.exists_homeomorph_exterior_of_isTorusCusped`
-/

noncomputable section

open Set Metric Topology Function Canon
open SpineCalculus SpineCalculus.Peripheral TuraevViro
open scoped Manifold unitInterval

namespace FurtherTheory.IdealExterior

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The greatest coordinate of a truncated point, in the space of the whole tetrahedra. -/
theorem rootHeight_wholeMap (z : GluedSpace T.side T.perm T.ideal) :
    (pairedGluing T).rootHeight univ (wholeMap T z) = level T (T.homeo z) := by
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
  refine Eq.trans ?_ (level_tetMap T t x).symm
  show (pairedGluing T).pieceHeight univ ⟨t, x.1, x.2.1⟩ = maxCoord x.1
  rw [TetrahedralGluing.pieceHeight]
  exact Finset.sup'_congr _ rfl fun a _ => if_pos (mem_univ _)

variable {K : Knot.Link (𝓡 3) SphereThree 1}

/-- **Truncated tetrahedra glue to an exterior of a knot** when the whole ones, without the single
vertex, glue to its complement. -/
theorem exists_homeomorph_exterior_of_isTorusCusped (hT : T.IsTorusCusped) (c : T.Cusp)
    (hc : ∀ h, h = c) {v : (pairedGluing T).space} (hv : ∀ t a, (pairedGluing T).vertex t a = v)
    {Φ : {z : (pairedGluing T).space // z ≠ v} → SphereThree} (hΦ : IsOpenEmbedding Φ)
    (hr : range Φ = K.carrierᶜ) :
    ∃ (T₀ : Knot.Tube K) (h : M ≃ₜ T₀.exterior),
      ∀ t (x : TuraevViro.truncatedTetrahedron (T.ideal t)), (∀ a, x.1 a ≤ 1 / 2) →
        ∀ hz : (Quot.mk _ ⟨t, x.1, x.2.1⟩ : (pairedGluing T).space) ≠ v,
          (h (T.homeo (Quot.mk _ ⟨t, x⟩)) : SphereThree) = Φ ⟨_, hz⟩ := by
  have hI := hT.1.1
  have := T.compactSpace
  have := t2Space T
  have := (pairedGluing T).t2Space_space
  -- the truncation surface and its collar
  set Y := T.truncationSurface with hY
  have hYl : ∀ y, y ∈ Yᶜ ↔ level T y < 2 / 3 := fun y => by
    rw [mem_compl_iff, mem_truncationSurface_iff hI]
    exact ⟨fun h => lt_of_le_of_ne (level_le hI y) h, fun h => h.ne⟩
  have hYc : CompactSpace Y := by
    refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
    rw [show Y = {y | level T y = 2 / 3} from ext fun y => mem_truncationSurface_iff hI]
    exact isClosed_eq (continuous_level T) continuous_const
  let k : C(Y × I, M) :=
    ⟨fun p => collar hI (p.1, ⟨p.2 / 12, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩),
      by fun_prop⟩
  have hkl : ∀ p, level T (k p) = 2 / 3 - p.2 / 12 := fun p => level_collar hI _
  have hk : IsClosedEmbedding k := k.continuous.isClosedEmbedding fun p q h => by
    have h' := (isOpenEmbedding_collar hI).injective h
    have h2 : (p.2 : ℝ) / 12 = q.2 / 12 := congrArg (fun r => (r.2 : ℝ)) h'
    exact Prod.ext (congrArg Prod.fst h' :) (Subtype.ext (by linarith))
  have hk0 : ∀ q, k (q, 0) = q := fun q => by
    refine Eq.trans ?_ (collar_zero hI q)
    exact congrArg (fun s => collar hI (q, s)) (Subtype.ext (by simp))
  have hop : IsOpen (k '' {p | (p.2 : ℝ) < 1}) := by
    rw [show k '' {p | (p.2 : ℝ) < 1} = {y | 7 / 12 < level T y} from ?_]
    · exact isOpen_lt continuous_const (continuous_level T)
    refine Subset.antisymm ?_ fun y (hy : 7 / 12 < level T y) => ?_
    · rintro _ ⟨p, hp, rfl⟩
      show 7 / 12 < level T (k p)
      rw [hkl]
      linarith [show (p.2 : ℝ) < 1 from hp]
    · obtain ⟨q, rfl⟩ := (range_collar hI).ge (show 1 / 2 < level T y by linarith)
      rw [level_collar] at hy
      refine ⟨(q.1, ⟨12 * q.2, by linarith [q.2.2.1], by linarith⟩), by
        show 12 * (q.2 : ℝ) < 1
        linarith, congrArg (collar hI) (Prod.ext rfl (Subtype.ext ?_))⟩
      show 12 * (q.2 : ℝ) / 12 = q.2
      ring
  obtain ⟨θ⟩ := nonempty_homeomorph_cuspTorus hT c
  have hYt : T.cuspTorus c = Y := by
    rw [hY, ← iUnion_cuspTorus hI]
    exact Subset.antisymm (subset_iUnion _ c) (iUnion_subset fun h => (hc h ▸ le_rfl))
  -- the inside of the truncated tetrahedra, as the whole ones without their vertex
  let w : M → (pairedGluing T).space := fun y => wholeMap T (T.homeo.symm y)
  have hwh : ∀ y, (pairedGluing T).rootHeight univ (w y) = level T y := fun y => by
    rw [rootHeight_wholeMap, T.homeo.apply_symm_apply]
  have hw : IsClosedEmbedding w := ((continuous_wholeMap T).comp
    T.homeo.symm.continuous).isClosedEmbedding ((injective_wholeMap T).comp T.homeo.symm.injective)
  have hlow : IsOpen {z | (pairedGluing T).rootHeight univ z < 2 / 3} :=
    isOpen_lt ((pairedGluing T).continuous_rootHeight univ) continuous_const
  obtain ⟨e, he⟩ := (pairedGluing T).exists_homeomorph_offRoots univ
  have hne : ∀ z, (pairedGluing T).rootHeight univ z < 1 ↔ z ≠ v := fun z => by
    rw [TetrahedralGluing.rootHeight_lt_one_iff]
    obtain ⟨⟨t, a⟩, -⟩ := Quot.exists_rep c
    exact ⟨fun h => hv t a ▸ h (t, a) (mem_univ _), fun h d _ e => h (e.trans (hv _ _))⟩
  let β : ↥Yᶜ → {z : (pairedGluing T).space // (pairedGluing T).rootHeight univ z < 2 / 3} :=
    fun y => ⟨w y, (hwh y).trans_lt ((hYl y).1 y.2)⟩
  have hβs : Surjective β := fun z => by
    obtain ⟨y, hy⟩ := exists_wholeMap_eq z.2.le
    have hy' : w (T.homeo y) = z := (congrArg (wholeMap T) (T.homeo.symm_apply_apply y)).trans hy
    exact ⟨⟨T.homeo y, (hYl _).2 (by rw [← hwh, hy']; exact z.2)⟩, Subtype.ext hy'⟩
  have hβ : IsOpenEmbedding β := by
    refine (IsOpenEmbedding.of_comp_iff β hlow.isOpenEmbedding_subtypeVal).1
      ⟨hw.isEmbedding.comp .subtypeVal, ?_⟩
    rw [hβs.range_comp, Subtype.range_coe]
    exact hlow
  let Φ₁ : ↥Yᶜ → SphereThree := Φ ∘ Homeomorph.setCongr (Set.ext hne) ∘ e ∘ β
  have hΦ₁ : IsOpenEmbedding Φ₁ := hΦ.comp ((Homeomorph.isOpenEmbedding _).comp
    (e.isOpenEmbedding.comp hβ))
  have hr₁ : range Φ₁ = K.carrierᶜ := by
    rw [← hr]
    exact ((Homeomorph.surjective _).comp (e.surjective.comp hβs)).range_comp Φ
  -- the filling
  let Φ' : M → SphereThree := extend Subtype.val Φ₁ fun _ => ⟨EuclideanSpace.single 0 1, by simp⟩
  have hΦ' : ∀ y : ↥Yᶜ, Φ' y = Φ₁ y := fun y => Subtype.val_injective.extend_apply _ _ y
  obtain ⟨T₀, h, hh⟩ := exists_homeomorph_exterior (K := K) (Φ := Φ') hk hk0 hop
    (θ.symm.trans (Homeomorph.setCongr hYt)) ((funext hΦ' : _ = Φ₁) ▸ hΦ₁) (by
      rw [← hr₁, ← funext hΦ', image_eq_range])
  refine ⟨T₀, h, fun t x hx hz => ?_⟩
  have hl : level T (T.homeo (Quot.mk _ ⟨t, x⟩)) ≤ 1 / 2 := by
    rw [show T.homeo (Quot.mk _ ⟨t, x⟩) = tetMap T t x from rfl, level_tetMap]
    exact Finset.sup'_le _ _ fun a _ => hx a
  have hy : T.homeo (Quot.mk _ ⟨t, x⟩) ∈ Yᶜ := (hYl _).2 (by linarith)
  rw [hh _ fun ⟨p, hp⟩ => by rw [← hp, hkl] at hl; linarith [p.2.2.2], hΦ' ⟨_, hy⟩]
  refine congrArg Φ (Subtype.ext ?_)
  refine (he _ ((hwh _).trans_le hl)).trans ?_
  exact congrArg (wholeMap T) (T.homeo.symm_apply_apply _)

end FurtherTheory.IdealExterior

end
