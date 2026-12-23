/-
Subdivisions in which given polyhedra are subcomplexes.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Stellar
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut

/-!
# Adapted subdivisions

* `HandleCalculus.exists_adapted_subdivision`: a finite complex has a subdivision, made by
  subdividing edges, in which the parts in given finitely many finite complexes are subcomplexes
  that refine these.
* `HandleCalculus.exists_common_triangulation`: finitely many finite complexes have a
  triangulation of their union in which they are refined by subcomplexes.
-/

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The subcomplex of the faces with a given property that passes to faces. -/
def restrictFaces (K : SimplicialComplex ℝ E) (p : Finset E → Prop)
    (hp : ∀ s t : Finset E, t ⊆ s → p s → p t) : SimplicialComplex ℝ E where
  faces := {s ∈ K.faces | p s}
  isRelLowerSet_faces := fun s hs => ⟨K.nonempty_of_mem_faces hs.1,
    fun t ht hne => ⟨K.down_closed hs.1 ht hne, hp s t ht hs.2⟩⟩
  indep := fun hs => K.indep hs.1
  inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1

/-- A set of vertices of a face of a complex whose hull contains the centre of the face is the
whole face. -/
theorem eq_of_centre_mem {σ s : Finset E} (hσ : AffineIndependent ℝ ((↑) : σ → E))
    (hne : σ.Nonempty) (hs : s ⊆ σ)
    (h : ∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v ∈ convexHull ℝ (s : Set E)) : s = σ := by
  classical
  obtain ⟨w, -, hw1, hwx⟩ := Finset.mem_convexHull'.1 h
  have hcard : (0 : ℝ) < σ.card := by exact_mod_cast hne.card_pos
  have key := eq_of_sum_smul_eq hσ (w := fun _ => (σ.card : ℝ)⁻¹)
    (w' := fun v => if v ∈ s then w v else 0)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne', Finset.sum_ite_mem,
      Finset.inter_eq_right.2 hs, hw1])
    (by simp only [ite_smul, zero_smul]
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hs, hwx])
  refine hs.antisymm fun v hv => ?_
  by_contra hvs
  have := key v hv
  rw [if_neg hvs] at this
  exact (inv_pos.2 hcard).ne' this

/-- The centre of a nonempty finite set lies in its convex hull. -/
theorem centre_mem_convexHull {σ : Finset E} (hne : σ.Nonempty) :
    ∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v ∈ convexHull ℝ (σ : Set E) :=
  (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hne.card_pos.ne')])
    fun v hv => subset_convexHull ℝ _ hv

/-- The value of a sum of affine functionals is the sum of the values. -/
theorem affineMap_sum_apply {ι : Type*} (s : Finset ι) (f : ι → E →ᵃ[ℝ] ℝ) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Finitely many affine functionals cut the simplices of finitely many finite complexes out of a
finite-dimensional subspace that contains their vertices. -/
theorem exists_functionals_cut (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (U : Set (Finset E))
    (hW : ∀ u ∈ U, (u : Set E) ⊆ W)
    (hind : ∀ u ∈ U, AffineIndependent ℝ ((↑) : u → E)) :
    ∃ L : Finset E → Set (E →ᵃ[ℝ] ℝ), (∀ u ∈ U, (L u).Finite) ∧
      ∀ u ∈ U, ∀ x ∈ W, x ∈ convexHull ℝ (u : Set E) ↔ ∀ ℓ ∈ L u, 0 ≤ ℓ x := by
  classical
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  let B := Module.finBasis ℝ W
  let coord : Fin (Module.finrank ℝ W) → E →ₗ[ℝ] ℝ := fun j => (B.coord j).comp π
  have hsep : ∀ x ∈ W, (∀ j, coord j x = 0) → x = 0 := by
    intro x hx h
    have hπx : π x = (⟨x, hx⟩ : W) := congrArg (fun l : W →ₗ[ℝ] W => l ⟨x, hx⟩) hπ
    have : (⟨x, hx⟩ : W) = 0 := B.ext_elem fun j => by
      have := h j
      simp only [coord, LinearMap.comp_apply, Module.Basis.coord_apply, hπx] at this
      simpa using this
    exact congrArg Subtype.val this
  have hex : ∀ u, ∃ c : E → E →ᵃ[ℝ] ℝ, u ∈ U → ∀ w : E → ℝ, (∑ v ∈ u, w v = 1) →
      ∀ v ∈ u, c v (∑ z ∈ u, w z • z) = w v := by
    intro u
    by_cases hu : u ∈ U
    · let S : SimplicialComplex ℝ E := SimplicialComplex.ofErase {t | t ⊆ u}
        (fun _ ht => (hind u hu).mono (Finset.coe_subset.2 ht))
        (fun _ _ h ht => Finset.Subset.trans h ht)
        (fun _ h₁ _ h₂ => (AffineIndependent.convexHull_inter (s := u) (hind u hu) h₁ h₂).ge)
      rcases u.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => AffineMap.const ℝ E 0, fun _ w _ v hv => absurd hv (Finset.notMem_empty v)⟩
      obtain ⟨c, hc⟩ := exists_affineMap_weights S (u := u)
        ⟨show u ⊆ u from subset_rfl, hne.ne_empty⟩
      refine ⟨fun v => (Finsupp.lapply v).toAffineMap.comp c, fun _ => ?_⟩
      have hv1 : ∀ v ∈ u, c v = Finsupp.single v 1 := fun v hv => by
        have := hc (Finsupp.single v 1)
          (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv)))
        rwa [weightedSum_single, one_smul] at this
      intro w hw v hv
      rw [affineMap_apply_sum_smul _ _ _ hw, Finset.sum_eq_single v]
      · simp [hv1 v hv]
      · intro z hz hzv
        simp [hv1 z hz, Finsupp.single_eq_of_ne (Ne.symm hzv)]
      · exact fun h => absurd hv h
    · exact ⟨fun _ => AffineMap.const ℝ E 0, fun h => absurd h hu⟩
  choose c hc using hex
  let R : Finset E → Fin (Module.finrank ℝ W) → E →ᵃ[ℝ] ℝ := fun u j =>
    (coord j).toAffineMap - ∑ v ∈ u, (coord j v) • c u v
  let one : Finset E → E →ᵃ[ℝ] ℝ := fun u => AffineMap.const ℝ E 1 - ∑ v ∈ u, c u v
  refine ⟨fun u => c u '' (u : Set E) ∪ range (R u) ∪ range (fun j => -R u j) ∪ {one u, -one u},
    fun u _ => (((u.finite_toSet.image _).union (finite_range _)).union (finite_range _)).union
      (toFinite _), fun u hu x hx => ?_⟩
  have hRx : ∀ j, R u j x = coord j (x - ∑ v ∈ u, c u v x • v) := fun j => by
    simp [R, affineMap_sum_apply, mul_comm]
  constructor
  · intro h
    obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 h
    have e := hc u hu w hw1
    have hsum : ∑ v ∈ u, c u v (∑ z ∈ u, w z • z) • v = ∑ z ∈ u, w z • z :=
      Finset.sum_congr rfl fun v hv => by rw [e v hv]
    rintro ℓ (((⟨v, hv, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | rfl | rfl)
    · exact (e v hv).symm ▸ hw0 v hv
    · rw [hRx, hsum, sub_self, map_zero]
    · simp [hRx, hsum]
    · simp [one, affineMap_sum_apply, Finset.sum_congr rfl e, hw1]
    · simp [one, affineMap_sum_apply, Finset.sum_congr rfl e, hw1]
  · intro h
    have h1 : one u x = 0 := le_antisymm
      (neg_nonneg.1 (h (-one u) (Or.inr (Or.inr rfl)))) (h _ (Or.inr (Or.inl rfl)))
    have h2 : x - ∑ v ∈ u, c u v x • v = 0 :=
      hsep _ (W.sub_mem hx (W.sum_mem fun v hv => W.smul_mem _ (hW u hu hv))) fun j => by
        rw [← hRx]
        exact le_antisymm (neg_nonneg.1 (h (-R u j) (Or.inl (Or.inr ⟨j, rfl⟩))))
          (h _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
    refine Finset.mem_convexHull'.2 ⟨fun v => c u v x,
      fun v hv => h _ (Or.inl (Or.inl (Or.inl ⟨v, hv, rfl⟩))), ?_, (sub_eq_zero.1 h2).symm⟩
    simp [one, affineMap_sum_apply, sub_eq_zero] at h1
    exact h1.symm

/-- The span of the vertices of finitely many finite complexes contains their polyhedra. -/
theorem space_subset_span (K : SimplicialComplex ℝ E) {V : Set E} (hV : K.vertices ⊆ V) :
    K.space ⊆ Submodule.span ℝ V := fun x hx => by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  refine convexHull_min (fun v hv => Submodule.subset_span (hV ?_)) (Submodule.convex _) hxs
  rw [vertices_eq]
  exact mem_biUnion hs hv

variable [DecidableEq E]

/-- **Adapted subdivisions.** A finite complex `S` has a subdivision, which keeps every property
that survives subdivision of edges, with subcomplexes `A i` refining given finite complexes `T i`,
whose polyhedra are the parts of that of `S` in theirs and which contain every face there. -/
theorem exists_adapted_subdivision {ι : Type*} [Finite ι] (Q : SimplicialComplex ℝ E → Prop)
    (hQ : ∀ K, Q K → ∀ (a b : E) (θ : ℝ) (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1),
      Q (K.splitEdge hab h0 h1))
    (S : SimplicialComplex ℝ E) (hS : S.faces.Finite) (hQS : Q S)
    (T : ι → SimplicialComplex ℝ E) (hT : ∀ i, (T i).faces.Finite) :
    ∃ (S' : SimplicialComplex ℝ E) (A : ι → SimplicialComplex ℝ E),
      Q S' ∧ S'.faces.Finite ∧ S'.space = S.space ∧
      (∀ σ ∈ S'.faces, ∃ s ∈ S.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
      ∀ i, (A i).faces ⊆ S'.faces ∧ (A i).space = S.space ∩ (T i).space ∧
        (∀ σ ∈ (A i).faces, ∃ u ∈ (T i).faces,
          convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (u : Set E)) ∧
        ∀ σ ∈ S'.faces, convexHull ℝ (σ : Set E) ⊆ (T i).space → σ ∈ (A i).faces := by
  classical
  let V : Set E := S.vertices ∪ ⋃ i, (T i).vertices
  have hVfin : V.Finite := by
    refine (Set.Finite.union ?_ (finite_iUnion fun i => ?_)) <;> rw [vertices_eq]
    · exact hS.biUnion fun c _ => c.finite_toSet
    · exact (hT i).biUnion fun c _ => c.finite_toSet
  have : FiniteDimensional ℝ (Submodule.span ℝ V) := .span_of_finite ℝ hVfin
  obtain ⟨L, hLfin, hL⟩ := exists_functionals_cut (Submodule.span ℝ V)
    (⋃ i, (T i).faces)
    (fun u hu v hv => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      refine Submodule.subset_span (Or.inr (mem_iUnion.2 ⟨i, ?_⟩))
      rw [vertices_eq]
      exact mem_biUnion hi hv)
    (fun u hu => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      exact (T i).indep hi)
  obtain ⟨S', hQ', hS', hsp, href, hsign⟩ := exists_sign_subdivision_of_invariant Q hQ S hS hQS
    ((finite_iUnion hT).biUnion hLfin)
  let A : ι → SimplicialComplex ℝ E := fun i => restrictFaces S'
    (fun σ => ∃ u ∈ (T i).faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (u : Set E))
    fun s t hts ⟨u, hu, hsu⟩ => ⟨u, hu, (convexHull_mono (Finset.coe_subset.2 hts)).trans hsu⟩
  -- a point of a face and of `T i` lies in a part of the face that lies in `T i`
  have key : ∀ i, ∀ σ ∈ S'.faces, ∀ x ∈ convexHull ℝ (σ : Set E), x ∈ (T i).space →
      ∃ s ⊆ σ, x ∈ convexHull ℝ (s : Set E) ∧ s ∈ (A i).faces := by
    intro i σ hσ x hx hxT
    obtain ⟨u, hu, hxu⟩ := mem_space_iff.1 hxT
    have huU : u ∈ ⋃ i, (T i).faces := mem_iUnion.2 ⟨i, hu⟩
    have hinW : ∀ y ∈ convexHull ℝ (σ : Set E), y ∈ Submodule.span ℝ V := fun y hy =>
      space_subset_span S subset_union_left (hsp ▸ S'.convexHull_subset_space hσ hy)
    have hpos := (hL u huU x (hinW x hx)).1 hxu
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
    have hfilter : (σ.filter fun v => w v ≠ 0).Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := w) (by
        rw [Finset.sum_filter_ne_zero, hw1]
        exact one_ne_zero)
    refine ⟨σ.filter fun v => w v ≠ 0, Finset.filter_subset _ _, ?_,
      S'.down_closed hσ (Finset.filter_subset _ _) hfilter, u, hu,
      convexHull_min ?_ (convex_convexHull ℝ _)⟩
    · refine Finset.mem_convexHull'.2 ⟨w, fun v hv => hw0 v (Finset.mem_filter.1 hv).1, ?_, ?_⟩
      · rw [Finset.sum_filter_ne_zero, hw1]
      · rw [← hwx]
        exact Finset.sum_filter_of_ne fun v _ h hw => h (by rw [hw, zero_smul])
    intro v hv
    obtain ⟨hvσ, hwv⟩ := Finset.mem_filter.1 hv
    refine (hL u huU v (hinW v (subset_convexHull ℝ _ hvσ))).2 fun ℓ hℓ => ?_
    rcases hsign σ hσ ℓ (mem_biUnion huU hℓ) with h | h
    · exact h v (subset_convexHull ℝ _ hvσ)
    · have e : ℓ x = ∑ z ∈ σ, w z * ℓ z := by rw [← hwx, affineMap_apply_sum_smul ℓ σ w hw1]
      have hnp : ∀ z ∈ σ, w z * ℓ z ≤ 0 := fun z hz =>
        mul_nonpos_of_nonneg_of_nonpos (hw0 z hz) (h z (subset_convexHull ℝ _ hz))
      have h0 : w v * ℓ v = 0 := (Finset.sum_eq_zero_iff_of_nonpos hnp).1
        (le_antisymm (Finset.sum_nonpos hnp) (e ▸ hpos ℓ hℓ)) v hvσ
      exact ((mul_eq_zero.1 h0).resolve_left hwv).ge
  refine ⟨S', A, hQ', hS', hsp, href, fun i => ⟨fun σ h => h.1, ?_, fun σ h => h.2, ?_⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨σ, ⟨hσ, u, hu, hσu⟩, hxσ⟩ := mem_space_iff.1 hx
      exact ⟨hsp ▸ S'.convexHull_subset_space hσ hxσ, (T i).convexHull_subset_space hu (hσu hxσ)⟩
    · rintro ⟨hx, hxT⟩
      rw [← hsp] at hx
      obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.1 hx
      obtain ⟨s, -, hxs, hs⟩ := key i σ hσ x hxσ hxT
      exact mem_space_iff.2 ⟨s, hs, hxs⟩
  · intro σ hσ hsub
    have hne := S'.nonempty_of_mem_faces hσ
    have hc := centre_mem_convexHull hne
    obtain ⟨s, hs, hxs, hsA⟩ := key i σ hσ _ hc (hsub hc)
    exact eq_of_centre_mem (S'.indep hσ) hne hs hxs ▸ hsA

omit [DecidableEq E] in
/-- **Common triangulations.** Finitely many finite complexes are refined by subcomplexes, with
the same polyhedra, of one triangulation of the union of their polyhedra. -/
theorem exists_common_triangulation {ι : Type*} [Finite ι] (T : ι → SimplicialComplex ℝ E)
    (hT : ∀ i, (T i).faces.Finite) :
    ∃ (M : SimplicialComplex ℝ E) (A : ι → SimplicialComplex ℝ E),
      M.faces.Finite ∧ M.space = ⋃ i, (T i).space ∧
      ∀ i, (A i).faces ⊆ M.faces ∧ (A i).space = (T i).space ∧
        (∀ σ ∈ (A i).faces, ∃ u ∈ (T i).faces,
          convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (u : Set E)) ∧
        ∀ σ ∈ M.faces, convexHull ℝ (σ : Set E) ⊆ (T i).space → σ ∈ (A i).faces := by
  classical
  let V : Set E := ⋃ i, (T i).vertices
  have hVfin : V.Finite := finite_iUnion fun i => by
    rw [vertices_eq]
    exact (hT i).biUnion fun c _ => c.finite_toSet
  have : FiniteDimensional ℝ (Submodule.span ℝ V) := .span_of_finite ℝ hVfin
  let B := Module.finBasis ℝ (Submodule.span ℝ V)
  let Φ : (Fin (Module.finrank ℝ (Submodule.span ℝ V)) → ℝ) →ₗ[ℝ] E :=
    (Submodule.span ℝ V).subtype ∘ₗ B.equivFun.symm.toLinearMap
  have hΦ : Function.Injective Φ :=
    Subtype.val_injective.comp B.equivFun.symm.injective
  let g : E → Fin (Module.finrank ℝ (Submodule.span ℝ V)) → ℝ := fun v =>
    if h : v ∈ Submodule.span ℝ V then B.equivFun ⟨v, h⟩ else 0
  obtain ⟨R, hR⟩ := (hVfin.image fun v => ‖g v‖).bddAbove
  obtain ⟨K, hKfin, hK⟩ := exists_simplex_superset_box (Module.finrank ℝ (Submodule.span ℝ V)) R
  let S := K.imageOfInjOn Φ hΦ.injOn
  have hsub : ∀ i, (T i).space ⊆ S.space := fun i => by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_space_iff.1 hx
    rw [space_imageOfInjOn]
    refine image_mono hK (convexHull_min ?_ ((convex_Icc _ _).linear_image Φ) hxu)
    intro v hv
    have hvV : v ∈ V := by
      refine mem_iUnion.2 ⟨i, ?_⟩
      rw [vertices_eq]
      exact mem_biUnion hu hv
    refine ⟨g v, ?_, ?_⟩
    · have hb : ∀ j, |g v j| ≤ |R| := fun j =>
        ((norm_le_pi_norm (g v) j).trans (hR ⟨v, hvV, rfl⟩)).trans (le_abs_self R)
      exact ⟨fun j => (abs_le.1 (hb j)).1, fun j => (abs_le.1 (hb j)).2⟩
    · have hsp : v ∈ Submodule.span ℝ V := Submodule.subset_span hvV
      simp only [g, Φ, dif_pos hsp, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, Submodule.subtype_apply]
  obtain ⟨S', A, -, hS', -, -, hA⟩ := exists_adapted_subdivision (fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) S (finite_faces_imageOfInjOn _ _ _ hKfin) trivial T hT
  let M : SimplicialComplex ℝ E := restrictFaces S' (fun s => ∃ i, ∃ u ∈ (T i).faces,
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (u : Set E))
    fun s t hts ⟨i, u, hu, hsu⟩ => ⟨i, u, hu, (convexHull_mono (Finset.coe_subset.2 hts)).trans hsu⟩
  refine ⟨M, A, hS'.subset fun s h => h.1, ?_, fun i => ⟨fun s hs =>
    ⟨(hA i).1 hs, i, (hA i).2.2.1 s hs⟩, ?_, (hA i).2.2.1, fun s hs => (hA i).2.2.2 s hs.1⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨s, ⟨-, i, u, hu, hsu⟩, hxs⟩ := mem_space_iff.1 hx
      exact mem_iUnion.2 ⟨i, (T i).convexHull_subset_space hu (hsu hxs)⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have : x ∈ (A i).space := by
        rw [(hA i).2.1]
        exact ⟨hsub i hi, hi⟩
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 this
      exact mem_space_iff.2 ⟨s, ⟨(hA i).1 hs, i, (hA i).2.2.1 s hs⟩, hxs⟩
  · rw [(hA i).2.1, inter_eq_right.2 (hsub i)]

end HandleCalculus
