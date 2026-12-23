/-
The signature of an oriented combinatorial 4-manifold: the proofs and the official notion.
-/
import Canon.Lemmas.Links2.Proofs.Triangulation.OrderAverage
import Canon.Lemmas.Links2.Proofs.Triangulation.OrderedOriented
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SignatureTransfer

/-!
# The signature of an oriented combinatorial 4-manifold

The proofs evaluate the cup square of a cocycle on the increasing listings of the 4-simplices.  The
official intersection form takes the mean over all listings.  For a closed oriented manifold the
first value does not depend on the order of the vertices, so it is the mean over all orders, which
is the official value.

## Main statement

* `Published2.Links.Triangulation.signature_eq`
-/

open Geometry Geometry.SimplicialComplex Equiv Canon.CupOrder

noncomputable section

namespace Published2.Links.Triangulation

universe u

variable {V : Type u}

/-- The points of the standard realisation that belong to a tuple of vertices. -/
def points {k : ℕ} (g : Fin k → V) (i : Fin k) : V →₀ ℝ := Finsupp.single (g i) 1

/-- Different tuples of vertices belong to different tuples of points. -/
theorem points_injective {k : ℕ} : Function.Injective (points : (Fin k → V) → Fin k → V →₀ ℝ) :=
  fun _ _ h => funext fun i => single_one_injective (congrFun h i)

/-- A triple of points that belong to vertices. -/
theorem points_triple (a b c : V) :
    points ![a, b, c] = ![Finsupp.single a 1, Finsupp.single b 1, Finsupp.single c (1 : ℝ)] :=
  funext fun i => by fin_cases i <;> rfl

variable [DecidableEq V]

/-- The listings of the simplices of a standard realisation, in terms of the vertices. -/
theorem isOrderedFace_points (K : Canon.OrderedSimplicialComplex V) {k : ℕ} (g : Fin (k + 1) → V) :
    (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsOrderedFace (points g) ↔
      Function.Injective g ∧ Finset.univ.image g ∈ K.faces := by
  rw [isOrderedFace_iff]
  constructor
  · rintro ⟨t, π, h⟩
    obtain rfl : g = t.1 ∘ π := points_injective h
    refine ⟨t.injective.comp π.injective, ?_⟩
    rw [← Finset.image_image, Finset.image_univ_equiv]
    exact t.2.2
  · rintro ⟨hg, hf⟩
    obtain ⟨t, π, rfl⟩ := exists_simplex_comp K hg hf
    exact ⟨t, π, rfl⟩

/-- Every listing of a simplex of a standard realisation belongs to a tuple of vertices. -/
theorem exists_points_eq {K : Canon.OrderedSimplicialComplex V} {k : ℕ}
    {v : Fin (k + 1) → V →₀ ℝ}
    (hv : (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsOrderedFace v) :
    ∃ g, points g = v := by
  obtain ⟨t, π, rfl⟩ := (isOrderedFace_iff v).1 hv
  exact ⟨t.1 ∘ π, rfl⟩

variable [Fintype V] (M : Canon.OrientedCombinatorialFourManifold V)

/-- The standard realisation of a closed 4-manifold has no boundary. -/
theorem notMem_boundary (t : Finset (V →₀ ℝ)) :
    t ∉ ((onFinsupp (𝕜 := ℝ) M.toPreAbstractSimplicialComplex).boundary 4).faces := by
  rintro ⟨-, u, hu, -, hcard, w, -, huniq⟩
  obtain ⟨c, hc, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hu
  rw [Finset.card_image_of_injective _ single_one_injective] at hcard
  obtain ⟨τ, rfl⟩ := Canon.OrderedSimplicialComplex.exists_simplex
    (K := M.toOrderedSimplicialComplex) (n := 3) hc hcard
  obtain ⟨p, ⟨hp, hp1⟩, -⟩ := M.existsUnique_coface τ 1
  obtain ⟨q, ⟨hq, hq1⟩, -⟩ := M.existsUnique_coface τ (-1)
  have hw (r : M.Simplex 4 × Fin 5) (hr : r.1.face r.2 = τ) :
      r.1.vertices.image (fun x => Finsupp.single x (1 : ℝ)) = w := by
    refine huniq _
      ⟨(image_single_mem_faces_onFinsupp _ _).2 r.1.2.2, Finset.image_subset_image ?_, ?_⟩
    · rw [← hr, Canon.OrderedSimplicialComplex.Simplex.vertices_face]
      exact Finset.erase_subset _ _
    · rw [Finset.card_image_of_injective _ single_one_injective, r.1.card_vertices]
  obtain ⟨t, i⟩ := p
  obtain ⟨t', j⟩ := q
  obtain rfl : t = t' := Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
    (Finset.image_injective single_one_injective ((hw _ hp).trans (hw _ hq).symm))
  obtain rfl : i = j := by
    have h := congrArg Canon.OrderedSimplicialComplex.Simplex.vertices (hp.trans hq.symm)
    rw [Canon.OrderedSimplicialComplex.Simplex.vertices_face,
      Canon.OrderedSimplicialComplex.Simplex.vertices_face] at h
    exact t.injective ((Finset.erase_inj _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))).1 h)
  exact absurd (hp1.symm.trans hq1) (by decide)

/-- The sign of a listing of vertices is the same in both notions. -/
theorem officialOrientation_points (g : Fin 5 → V) :
    ((officialOrientation M).toFun (points g) : ℝ) = M.orientationFunction g := by
  by_cases h : Function.Injective g ∧ Finset.univ.image g ∈ M.faces
  · obtain ⟨s, π, rfl⟩ := exists_simplex_comp M.toOrderedSimplicialComplex h.1 h.2
    rw [Canon.OrientedCombinatorialFourManifold.orientationFunction, altExt_comp, altExt_simplex]
    exact (congrArg Int.cast (listingSign_listing M.sign s π)).trans (Int.cast_mul _ _)
  · rw [M.orientationFunction_eq_zero g h, (officialOrientation M).toFun_eq_zero _
      (mt (isOrderedFace_points M.toOrderedSimplicialComplex g).1 h), Int.cast_zero]

/-- The official relative cocycles as cocycles on the increasing triangles. -/
def toCocycle :
    (onFinsupp (𝕜 := ℝ) M.toPreAbstractSimplicialComplex).relativeTwoCocycles →ₗ[ℝ]
      LinearMap.ker (M.simplicialCoboundary ℝ 2) where
  toFun φ := ⟨fun s => φ.1 (points s.1), funext fun s => φ.2.2.2.2 (points s.1)
    ((isOrderedFace_points M.toOrderedSimplicialComplex s.1).2 ⟨s.injective, s.2.2⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- All cocycles on the increasing triangles arise. -/
theorem toCocycle_surjective : Function.Surjective (toCocycle M) := by
  intro w
  let φ : (Fin 3 → V →₀ ℝ) → ℝ := Function.extend points (M.alternated w.1) 0
  have h (g : Fin 3 → V) : φ (points g) = M.alternated w.1 g := points_injective.extend_apply _ _ g
  have h' (v : Fin 3 → V →₀ ℝ) (hv : ¬ ∃ g, points g = v) : φ v = 0 :=
    Function.extend_apply' _ _ v hv
  refine ⟨⟨φ, fun v hv => ?_, fun v hv => (notMem_boundary M _ hv.2).elim, fun v π => ?_,
    fun u hu => ?_⟩, Subtype.ext (funext fun s => ?_)⟩
  · by_cases hg : ∃ g, points g = v
    · obtain ⟨g, rfl⟩ := hg
      rw [h]
      exact altExt_eq_zero _ _ g (mt (isOrderedFace_points M.toOrderedSimplicialComplex g).2 hv)
    · exact h' v hg
  · by_cases hg : ∃ g, points g = v
    · obtain ⟨g, rfl⟩ := hg
      rw [h]
      exact (h (g ∘ π)).trans (altExt_comp _ _ g π)
    · rw [h' v hg, mul_zero]
      refine h' _ fun ⟨g, hgv⟩ => hg ⟨g ∘ π.symm, ?_⟩
      exact (congrArg (· ∘ ⇑π.symm) hgv).trans (funext fun i => congrArg v (π.apply_symm_apply i))
  · obtain ⟨g, rfl⟩ := exists_points_eq (K := M.toOrderedSimplicialComplex) hu
    obtain ⟨hg, hf⟩ := (isOrderedFace_points M.toOrderedSimplicialComplex g).1 hu
    refine Eq.trans ?_ (M.delta_alternated_eq_zero w.2 g hg hf)
    exact Finset.sum_congr rfl fun i _ => congrArg _ (h (g ∘ i.succAbove))
  · exact (h s.1).trans (altExt_simplex _ _ s)

/-- The two intersection forms agree. -/
theorem cupForm_comp_toCocycle :
    (M.cupForm M.sign).comp (toCocycle M) = (officialOrientation M).intersectionForm := by
  classical
  refine QuadraticMap.ext fun φ => ?_
  have hK : (onFinsupp (𝕜 := ℝ) M.toPreAbstractSimplicialComplex).faces.Finite :=
    (Set.toFinite M.faces).image _
  set Z : (Fin 3 → V) → ℝ := fun g => φ.1 (points g) with hZ
  have hZM : M.alternated (toCocycle M φ).1 = Z :=
    eq_altExt _ (fun g π => φ.2.2.2.1 (points g) π) fun g hg =>
      φ.2.1 _ (mt (isOrderedFace_points M.toOrderedSimplicialComplex g).1 hg)
  obtain ⟨e, he⟩ := M.cupPairing_eq_rankedSum (toCocycle M φ).1
  have hR (e' : Fin (Fintype.card V) ≃ V) :
      rankedSum e' M.orientationFunction Z = rankedSum e M.orientationFunction Z := by
    rw [← hZM]
    exact rankedSum_eq (altExt_comp _ _)
      (fun g hg => M.orientationFunction_eq_zero g fun h => hg h.1)
      M.sum_orientationFunction_cons (altExt_comp _ _)
      (M.delta_alternated_face_eq_zero (toCocycle M φ).2) e e'
  let F (g : Fin 5 → V) : ℝ :=
    M.orientationFunction g * (Z ![g 0, g 1, g 2] * Z ![g 2, g 3, g 4])
  have hF := factorial_mul_sum_strictMono (V := V) rfl (F := F) fun g hg =>
    mul_eq_zero_of_left (M.orientationFunction_eq_zero g fun h => hg h.1) _
  have hcup : SimplicialCochain.cupSum hK (officialOrientation M).toFun φ.1 φ.1 = ∑ g, F g := by
    rw [← Finset.sum_filter_of_ne
      (p := fun g => Function.Injective g ∧ Finset.univ.image g ∈ M.faces)
      fun g _ hg => by_contra fun h =>
        hg (mul_eq_zero_of_left (M.orientationFunction_eq_zero g h) _)]
    refine (Finset.sum_of_injOn points points_injective.injOn (fun g hg => ?_) (fun v hv h => ?_)
      fun g _ => ?_).symm
    · exact SimplicialCochain.mem_listings.2
        ((isOrderedFace_points M.toOrderedSimplicialComplex g).2 (Finset.mem_filter.1 hg).2)
    · have hv := SimplicialCochain.mem_listings.1 hv
      obtain ⟨g, rfl⟩ := exists_points_eq (K := M.toOrderedSimplicialComplex) hv
      exact (h ⟨g, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (isOrderedFace_points M.toOrderedSimplicialComplex g).1 hv⟩), rfl⟩).elim
    · rw [officialOrientation_points]
      simp only [hZ, points_triple]
      rfl
  rw [SimplicialCochain.intersectionForm_eq_cupSum hK, hcup]
  change M.cupPairing M.sign (toCocycle M φ).1 (toCocycle M φ).1 = _
  rw [he, hZM]
  have hF' := hF.symm.trans (congrArg _ (Finset.sum_congr rfl fun e' _ => hR e'))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv e, Fintype.card_fin, nsmul_eq_mul,
    mul_left_comm] at hF'
  have h := mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hF'
  rw [h, show ((Nat.factorial 5 : ℕ) : ℝ) = 120 by norm_num [Nat.factorial],
    inv_mul_cancel_left₀ (by norm_num)]

/-- **The signature of a combinatorial 4-manifold.**  The signature that the proofs compute for an
oriented combinatorial 4-manifold is the official signature of its standard realisation. -/
theorem signature_eq : M.signature = (officialOrientation M).signature := by
  have hK : (onFinsupp (𝕜 := ℝ) M.toPreAbstractSimplicialComplex).faces.Finite :=
    (Set.toFinite M.faces).image _
  have := SimplicialCochain.finiteDimensional_relativeTwoCocycles hK
  have hneg : -(M.cupForm M.sign).comp (toCocycle M) = (-(M.cupForm M.sign)).comp (toCocycle M) :=
    QuadraticMap.ext fun _ => rfl
  rw [Orientation.signature, ← cupForm_comp_toCocycle, sigNeg, hneg,
    Canon.Test.Signature.sigPos_comp_surjective _ _ (toCocycle_surjective M),
    Canon.Test.Signature.sigPos_comp_surjective _ _ (toCocycle_surjective M)]
  rfl

end Published2.Links.Triangulation
