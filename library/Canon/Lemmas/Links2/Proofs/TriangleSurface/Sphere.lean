import Canon.Lemmas.Links2.PiecewiseLinear.FiniteRealisation
import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.ClosedSurface

/-!
# Spheres of triangles

The proofs recognise a sphere among the finite sets of triangles by counting: it is a closed
connected surface of Euler characteristic two. These sets are exactly the ones that generate
combinatorial spheres. The same statement for discs is
`Published2.Links.TriangleSurface.isDisc_iff`.

## Main results

* `Published2.Links.TriangleSurface.sphere_iff`: the closed connected surfaces of Euler
  characteristic two.
-/

open Set Geometry Geometry.SimplicialComplex Canon.TriangleSurface
open Published2.SimplicialComplex HandleCalculus Canon.Ends PreAbstractSimplicialComplex

namespace Published2.Links.TriangleSurface

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

/-- A finite set of simplices generates a finite complex. -/
theorem finite_faces_generatedBy (T : Finset (Finset α)) :
    (generatedBy (T : Set (Finset α))).faces.Finite :=
  (T.biUnion Finset.powerset).finite_toSet.subset fun s hs => by
    obtain ⟨-, t, ht, hst⟩ := hs
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_powerset.2 hst⟩)

/-- The complex that a set of triangles generates has a realisation in a space of finite dimension,
in which the triangles meet in common faces and cover the polyhedron. -/
theorem exists_realised (h3 : ∀ t ∈ T, t.card = 3) :
    ∃ (n : ℕ) (φ : α → Fin n → ℝ) (K : SimplicialComplex ℝ (Fin n → ℝ)) (hK : K.faces.Finite),
      Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) (generatedBy (T : Set (Finset α)))) K) ∧
      (∀ t ∈ T, AffineIndependent ℝ fun x : t => φ x) ∧
      (∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (φ '' s) ∩ convexHull ℝ (φ '' t) ⊆
        convexHull ℝ (φ '' ↑(s ∩ t))) ∧
      K.space = ⋃ t ∈ T, convexHull ℝ (φ '' t) ∧
      InjOn φ (vertices T) ∧ Canon.topFaces hK 2 = T.image (Finset.image φ) := by
  have hP := finite_faces_generatedBy T
  obtain ⟨n, φ, K, hφ, hK⟩ := exists_realisation hP
  have hface : ∀ t ∈ T, t ∈ (generatedBy (T : Set (Finset α))).faces := fun t ht =>
    ⟨Finset.card_pos.1 (by rw [h3 t ht]; norm_num), t, ht, subset_rfl⟩
  have hinj : ∀ t ∈ T, (t : Set α) ⊆ {i | {i} ∈ (generatedBy (T : Set (Finset α))).faces} :=
    fun t ht i hi => ⟨Finset.singleton_nonempty i, t, ht, Finset.singleton_subset_iff.2 hi⟩
  have hKt : ∀ t ∈ T, t.image φ ∈ K.faces := fun t ht => hK ▸ ⟨t, hface t ht, rfl⟩
  have hcard : ∀ t ∈ T, (t.image φ).card = 3 := fun t ht =>
    (Finset.card_image_of_injOn (hφ.mono (hinj t ht))).trans (h3 t ht)
  refine ⟨n, φ, K, hK ▸ hP.image _, nonempty_plEquiv_of_image hP φ K hφ hK, fun t ht => ?_,
    fun s hs t ht => ?_, ?_, hφ.mono fun x hx => ?_, Finset.ext fun s => ?_⟩
  · let e : t ↪ (t.image φ : Finset (Fin n → ℝ)) :=
      ⟨fun x => ⟨φ x, Finset.mem_image_of_mem φ x.2⟩, fun x y h =>
        Subtype.ext (hφ (hinj t ht x.2) (hinj t ht y.2) (congrArg Subtype.val h))⟩
    exact (K.indep (hKt t ht)).comp_embedding e
  · have := K.inter_subset_convexHull (hKt s hs) (hKt t ht)
    rwa [Finset.coe_image, Finset.coe_image, ← (hφ.mono (union_subset (hinj s hs)
      (hinj t ht))).image_inter subset_union_left subset_union_right, ← Finset.coe_inter] at this
  · refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun t ht => ?_)
    · obtain ⟨u, hu, hxu⟩ := mem_space_iff.1 hx
      rw [hK] at hu
      obtain ⟨s, ⟨-, t, ht, hst⟩, rfl⟩ := hu
      refine mem_biUnion ht (convexHull_mono ?_ hxu)
      rw [Finset.coe_image]
      exact image_mono (Finset.coe_subset.2 hst)
    · rw [← Finset.coe_image]
      exact K.convexHull_subset_space (hKt t ht)
  · obtain ⟨t, ht, hxt⟩ := mem_vertices.1 (Finset.mem_coe.1 hx)
    exact hinj t ht hxt
  · rw [Canon.mem_topFaces, hK, Finset.mem_image]
    constructor
    · rintro ⟨⟨r, ⟨-, t, ht, hrt⟩, rfl⟩, hc⟩
      exact ⟨t, ht, (Finset.eq_of_subset_of_card_le (Finset.image_subset_image hrt)
        ((hcard t ht).trans_le hc.ge)).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, hface t ht, rfl⟩, hcard t ht⟩

/-- The proper faces of a tetrahedron have Euler characteristic two. -/
theorem sum_properFaceComplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) (h4 : s.card = 4)
    (hfin : (properFaceComplex s hs).faces.Finite) :
    ∑ t ∈ hfin.toFinset, (-1 : ℤ) ^ (t.card - 1) = 2 := by
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  have hset : hfin.toFinset = (s.powerset.erase ∅).erase s := by
    ext t
    rw [Finite.mem_toFinset, Finset.mem_erase, Finset.mem_erase, Finset.mem_powerset]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1.ne_empty, h2⟩,
      fun ⟨h3, h1, h2⟩ => ⟨Finset.nonempty_iff_ne_empty.2 h1, h2, h3⟩⟩
  have hsign : ∑ t ∈ hfin.toFinset, (-1 : ℤ) ^ (t.card - 1) =
      -∑ t ∈ hfin.toFinset, (-1 : ℤ) ^ t.card := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (Finset.card_pos.2 (hfin.mem_toFinset.1 ht).1).ne'
    simp [hk, pow_succ]
  rw [hsign, hset, Finset.sum_erase_eq_sub (Finset.mem_erase.2 ⟨hne.ne_empty,
    Finset.mem_powerset_self s⟩), Finset.sum_erase_eq_sub (Finset.empty_mem_powerset s),
    Finset.sum_powerset_neg_one_pow_card_of_nonempty hne, h4]
  norm_num

/-- **Spheres.** A finite set `T` of finite sets is a closed connected surface of Euler
characteristic two exactly when its members have three elements each and the complex that they
generate is piecewise linearly homeomorphic to the boundary of a tetrahedron. -/
theorem sphere_iff : (IsSurface T ∧ IsConnected T ∧ boundary T = ∅ ∧ eulerChar T = 2) ↔
    (∀ t ∈ T, t.card = 3) ∧
      (onFinsupp (𝕜 := ℝ) (generatedBy (T : Set (Finset α)))).IsCombinatorialSphere 2 := by
  constructor
  · rintro ⟨hT, hc, hb, hχ⟩
    obtain ⟨n, φ, K, hfin, ⟨e⟩, hind, hint, hsp, -⟩ := exists_realised hT.card_eq
    obtain ⟨j, hj⟩ := exists_bijOn_plSphere_of_realised hT hb hc hχ hind hint
    obtain ⟨f⟩ := isCombinatorialSphere_of_plSphere hfin (hsp.symm ▸ hj)
    exact ⟨hT.card_eq, ⟨e.trans f⟩⟩
  · rintro ⟨h3, ⟨f⟩⟩
    obtain ⟨n, φ, K, hfin, ⟨e⟩, hind, hint, hsp, hφ, htop⟩ := exists_realised h3
    have hK : K.IsCombinatorialSphere 2 := ⟨e.symm.trans f⟩
    obtain ⟨ψ, hψ⟩ := exists_bijOn_plSphere hfin hK
    obtain ⟨-, hS, hb⟩ := (PiecewiseLinear.isCombinatorialManifold_two_iff hfin).1 ⟨hfin,
      fun v hv => by
        obtain ⟨χ, hχ⟩ := exists_link_sphere_of_plSphere hfin hψ hv
        exact isCombinatorialSphere_of_plSphere (finite_link hfin _) hχ⟩
    rw [htop] at hS hb
    have hT := (isSurface_image_iff hφ).1 hS
    rw [boundary_image hφ, Finset.image_eq_empty] at hb
    refine ⟨hT, (isConnected_iff_of_realised hT hint).2 ?_, hb, ?_⟩
    · rw [← hsp, ← hψ.bijOn.image_eq, Canon.plSphere_eq_sphere]
      exact (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one).image ψ
        (Canon.plSphere_eq_sphere 2 ▸ hψ.isPiecewiseAffineOn.1)
    · obtain ⟨g, hg⟩ := (isCombinatorialSphere_iff hfin).1 hK
      refine ((hasPLEulerChar_of_realised h3 hind hint).unique
        (hsp ▸ Canon.hasPLEulerChar_space hfin)).trans ?_
      rw [Canon.euler_sum_eq_of_image_space_eq hfin finite_properFaceComplex
        hg.isPiecewiseAffineOn hg.bijOn.injOn hg.bijOn.image_eq,
        sum_properFaceComplex _ (card_verts 3)]

end Published2.Links.TriangleSurface
