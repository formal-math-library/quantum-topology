/-
Trails of polyhedra under collapses.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Calculus
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Trails

A polyhedron of dimension at most `d` inside one that collapses onto `Q` leaves a trail of
dimension at most `d + 1`: the start collapses onto `Q` together with a polyhedron that contains
it and has at most this dimension.  Dimensions are measured by the numbers of vertices of the
faces of a triangulation.

* `HandleCalculus.card_le_of_convexHull_subset`: no simplex has more vertices than a set whose
  hull holds it.
* `HandleCalculus.exists_union_triangulation_card_le`: unions keep the bound.
* `HandleCalculus.exists_trail_step`: the trail of one elementary collapse.
* `HandleCalculus.exists_trail`: trails.
-/

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A simplex inside the convex hull of a finite set has at most as many vertices. -/
theorem card_le_of_convexHull_subset {s u : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (h : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (u : Set E)) : s.card ≤ u.card :=
  hs.card_le_card_of_subset_affineSpan
    (((subset_convexHull ℝ _).trans h).trans (convexHull_subset_affineSpan _))

/-- Two finite complexes with a bound on the numbers of vertices of their faces have a
triangulation of their union with the same bound. -/
theorem exists_union_triangulation_card_le {T₁ T₂ : SimplicialComplex ℝ E} {n : ℕ}
    (hT₁ : T₁.faces.Finite) (hT₂ : T₂.faces.Finite)
    (h₁ : ∀ s ∈ T₁.faces, s.card ≤ n) (h₂ : ∀ s ∈ T₂.faces, s.card ≤ n) :
    ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = T₁.space ∪ T₂.space ∧
      ∀ s ∈ T.faces, s.card ≤ n := by
  classical
  obtain ⟨M, A, hM, hMsp, hA⟩ := exists_common_triangulation
    (fun b : Bool => if b then T₁ else T₂) fun b => by cases b <;> simpa
  refine ⟨M, hM, ?_, fun s hs => ?_⟩
  · rw [hMsp, Set.union_eq_iUnion]
    exact iUnion_congr fun b => by cases b <;> rfl
  have hne := M.nonempty_of_mem_faces hs
  have hc := centre_mem_convexHull hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hMsp ▸ M.convexHull_subset_space hs hc)
  rw [← (hA i).2.1] at hi
  obtain ⟨a, ha, hxa⟩ := mem_space_iff.1 hi
  have hx := M.inter_subset_convexHull hs ((hA i).1 ha) ⟨hc, hxa⟩
  rw [← Finset.coe_inter] at hx
  have hsub : s ⊆ a := fun z hz => Finset.inter_subset_right
    ((eq_of_centre_mem (M.indep hs) hne Finset.inter_subset_left hx).symm ▸ hz)
  obtain ⟨u, hu, hau⟩ := (hA i).2.2.1 a ha
  have hsu : s.card ≤ u.card := card_le_of_convexHull_subset (M.indep hs)
    ((convexHull_mono (Finset.coe_subset.2 hsub)).trans hau)
  cases i
  · exact hsu.trans (h₂ u (by simpa using hu))
  · exact hsu.trans (h₁ u (by simpa using hu))

/-- The complex of the faces of a simplex. -/
theorem exists_simplexComplex {u : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E))
    (hne : u.Nonempty) : ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧
      T.space = convexHull ℝ (u : Set E) ∧ ∀ s ∈ T.faces, s ⊆ u := by
  classical
  let T : SimplicialComplex ℝ E := SimplicialComplex.ofErase {t | t ⊆ u}
    (fun _ ht => hu.mono (Finset.coe_subset.2 ht)) (fun _ _ h ht => Finset.Subset.trans h ht)
    (fun _ h₁ _ h₂ => (AffineIndependent.convexHull_inter (s := u) hu h₁ h₂).ge)
  refine ⟨T, u.powerset.finite_toSet.subset fun t ht => Finset.mem_powerset.2 ht.1, ?_,
    fun s hs => hs.1⟩
  refine Set.Subset.antisymm (fun x hx => ?_)
    (T.convexHull_subset_space ⟨show u ⊆ u from subset_rfl, hne.ne_empty⟩)
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  exact convexHull_mono (Finset.coe_subset.2 hs.1) hxs

/-- The hulls of finitely many small finite sets in a polyhedron make a subcomplex, with small
faces, of a subdivision of a triangulation of it. -/
theorem exists_subcomplex_hulls (Hc : SimplicialComplex ℝ E) (hHc : Hc.faces.Finite)
    (U : Finset (Finset E)) {n : ℕ} (hcard : ∀ u ∈ U, u.card ≤ n)
    (hsub : ∀ u ∈ U, convexHull ℝ (u : Set E) ⊆ Hc.space) :
    ∃ R K : SimplicialComplex ℝ E, R.faces.Finite ∧ R.space = Hc.space ∧ K.faces ⊆ R.faces ∧
      K.space = ⋃ u ∈ U, convexHull ℝ (u : Set E) ∧ ∀ s ∈ K.faces, s.card ≤ n := by
  classical
  let W : Finset (Finset E) := U.biUnion fun u =>
    u.powerset.filter fun w => w.Nonempty ∧ AffineIndependent ℝ ((↑) : w → E)
  have hW : ∀ w ∈ W, ∃ u ∈ U, w ⊆ u ∧ w.Nonempty ∧ AffineIndependent ℝ ((↑) : w → E) := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.1 hw
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hwu
    exact ⟨u, hu, Finset.mem_powerset.1 h1, h2⟩
  have hex : ∀ w : W, ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧
      T.space = convexHull ℝ ((w : Finset E) : Set E) ∧ ∀ s ∈ T.faces, s ⊆ (w : Finset E) :=
    fun w => by
      obtain ⟨-, -, -, hne, hi⟩ := hW w w.2
      exact exists_simplexComplex hi hne
  choose T hT hTsp hTsub using hex
  obtain ⟨R, A, -, hR, hRsp, -, hA⟩ := exists_adapted_subdivision (fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) Hc hHc trivial T hT
  refine ⟨R, restrictFaces R (fun s => ∃ w : W, ∃ a ∈ (A w).faces, s ⊆ a)
    fun s t hts ⟨w, a, ha, hsa⟩ => ⟨w, a, ha, hts.trans hsa⟩,
    hR, hRsp, fun s hs => hs.1, ?_, fun s ⟨hsR, w, a, ha, hsa⟩ => ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨s, ⟨hsR, w, a, ha, hsa⟩, hxs⟩ := mem_space_iff.1 hx
      have hs := (A w).down_closed ha hsa (R.nonempty_of_mem_faces hsR)
      have hxw := ((hA w).2.1.le ((A w).convexHull_subset_space hs hxs)).2
      rw [hTsp] at hxw
      obtain ⟨u, hu, hwu, -⟩ := hW w w.2
      exact mem_biUnion hu (convexHull_mono (Finset.coe_subset.2 hwu) hxw)
    · intro hx
      obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hx
      have hxH := hsub u hu hxu
      rw [convexHull_eq_union] at hxu
      simp only [mem_iUnion] at hxu
      obtain ⟨w, hwu, hi, hxw⟩ := hxu
      have hwW : w ∈ W := Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.coe_subset.1 hwu),
          Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hxw⟩), hi⟩⟩
      have hxA : x ∈ (A ⟨w, hwW⟩).space := by
        rw [(hA _).2.1, hTsp]
        exact ⟨hxH, hxw⟩
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hxA
      exact mem_space_iff.2 ⟨s, ⟨(hA _).1 hs, _, s, hs, subset_rfl⟩, hxs⟩
  · obtain ⟨z, hz, hsz⟩ :=
      (hA w).2.2.1 s ((A w).down_closed ha hsa (R.nonempty_of_mem_faces hsR))
    obtain ⟨u, hu, hwu, -⟩ := hW w w.2
    exact (card_le_of_convexHull_subset (R.indep hsR) hsz).trans
      ((Finset.card_le_card ((hTsub w z hz).trans hwu)).trans (hcard u hu))

/-- The trail of a polyhedron of dimension at most `d` under one elementary collapse. -/
theorem exists_trail_step {S L TY : SimplicialComplex ℝ E} (h : IsElementaryCollapse S L)
    (hS : S.faces.Finite) (hTY : TY.faces.Finite) {d : ℕ} (hd : ∀ s ∈ TY.faces, s.card ≤ d + 1)
    (hsub : TY.space ⊆ S.space) :
    ∃ TK TC : SimplicialComplex ℝ E, TK.faces.Finite ∧ TC.faces.Finite ∧
      (∀ s ∈ TK.faces, s.card ≤ d + 1) ∧ (∀ s ∈ TC.faces, s.card ≤ d + 2) ∧
      TK.space ⊆ L.space ∧ TC.space ⊆ S.space ∧ L.space ∩ TC.space ⊆ TK.space ∧
      TY.space ⊆ L.space ∪ TC.space ∧
      PolyhedronCollapses S.space (L.space ∪ TC.space) := by
  classical
  obtain ⟨σ, dir, ℓ, F, hσ, hLS, hF, hSsp, htr, hℓ, hsweep, hbase⟩ := exists_horn h
  obtain ⟨Tσ, hTσ, hTσsp, -⟩ := exists_simplexComplex (S.indep hσ) (S.nonempty_of_mem_faces hσ)
  let Hc : SimplicialComplex ℝ E := restrictFaces L
    (fun s => convexHull ℝ (s : Set E) ⊆ convexHull ℝ (σ : Set E))
    fun _ _ hts hs => (convexHull_mono (Finset.coe_subset.2 hts)).trans hs
  have hHc : Hc.space = L.space ∩ convexHull ℝ (σ : Set E) :=
    space_restrictFaces_convexHull hσ hLS fun s hs => ⟨s, hs, subset_rfl⟩
  have hL : L.faces.Finite := hS.subset hLS
  -- the part of the polyhedron in `σ`, subdivided so that the heights are affine
  obtain ⟨Y₀, A, -, hY₀, -, href₀, hA⟩ := exists_adapted_subdivision (fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) TY hTY trivial (fun _ : Unit => Tσ) fun _ => hTσ
  obtain ⟨Y, -, hY, hYsp, href₁, hsign⟩ := exists_sign_subdivision_of_invariant (fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) (A ()) (hY₀.subset (hA ()).1) trivial
    (L := (fun fg : _ × _ => fg.1 - fg.2) '' ((F : Set (E →ᵃ[ℝ] ℝ)) ×ˢ (F : Set (E →ᵃ[ℝ] ℝ))))
    ((F.finite_toSet.prod F.finite_toSet).image _)
  have hYsp' : Y.space = TY.space ∩ convexHull ℝ (σ : Set E) := by
    rw [hYsp, (hA ()).2.1, hTσsp]
  have hYcard : ∀ y ∈ Y.faces, y.card ≤ d + 1 := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := href₁ y hy
    obtain ⟨t, ht, hat⟩ := href₀ a ((hA ()).1 ha)
    exact (card_le_of_convexHull_subset (Y.indep hy) (hya.trans hat)).trans (hd t ht)
  have hmin : ∀ y ∈ Y.faces, ∃ f ∈ F, ∀ g ∈ F, ∀ x ∈ convexHull ℝ (y : Set E), f x ≤ g x := by
    intro y hy
    obtain ⟨f, hf, hmin⟩ := F.exists_min_image (fun f => ∑ v ∈ y, f v) hF
    refine ⟨f, hf, fun g hg => ?_⟩
    rcases hsign y hy (g - f) ⟨(g, f), ⟨hg, hf⟩, rfl⟩ with h | h
    · exact fun x hx => sub_nonneg.1 (h x hx)
    · have hle : ∀ v ∈ y, g v - f v ≤ 0 := fun v hv => h v (subset_convexHull ℝ _ hv)
      have hs : ∑ v ∈ y, (g v - f v) = 0 := le_antisymm (Finset.sum_nonpos hle)
        (by rw [Finset.sum_sub_distrib]; linarith [hmin g hg])
      have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).1 hs
      refine fun x hx => sub_nonneg.1 ?_
      exact convexHull_min (s := (y : Set E)) (fun v hv => (hz v hv).ge)
        ((convex_Ici (0 : ℝ)).affine_preimage (g - f)) hx
  choose! f hfF hfmin using hmin
  let proj : (E →ᵃ[ℝ] ℝ) → E →ᵃ[ℝ] E := fun g =>
    AffineMap.id ℝ E - (LinearMap.toSpanSingleton ℝ E dir).toAffineMap.comp g
  have hproj : ∀ g x, proj g x = x + -g x • dir := fun g x => by
    simp [proj, sub_eq_add_neg]
  have hprojmem : ∀ y ∈ Y.faces, ∀ x ∈ convexHull ℝ (y : Set E),
      proj (f y) x ∈ L.space ∩ convexHull ℝ (σ : Set E) := fun y hy x hx => by
    rw [hproj]
    exact hbase x (hYsp'.le (Y.convexHull_subset_space hy hx)).2 _ (hfF y hy)
      fun g hg => hfmin y hy g hg x hx
  let U : Finset (Finset E) := hY.toFinset.image fun y => y.image (proj (f y))
  obtain ⟨R, K, hR, hRsp, hKR, hKsp, hKcard⟩ := exists_subcomplex_hulls Hc
    (hL.subset fun _ h => h.1)
    U (n := d + 1) (by
      intro u hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hu
      exact Finset.card_image_le.trans (hYcard y (hY.mem_toFinset.1 hy)))
    (by
      intro u hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hu
      rw [Finset.coe_image, ← AffineMap.image_convexHull, hHc]
      exact image_subset_iff.2 (hprojmem y (hY.mem_toFinset.1 hy)))
  have hRH : R.space = L.space ∩ convexHull ℝ (σ : Set E) := hRsp.trans hHc
  have hKL : K.space ⊆ L.space ∩ convexHull ℝ (σ : Set E) := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact hRH ▸ R.convexHull_subset_space (hKR hs) hxs
  obtain ⟨A', B, hA', hA'sp, hBsp, hlow, -, hBf, -, hcol⟩ := exists_staircase R K hR hKR dir
    (fun _ => 0) ℓ (fun _ _ => ⟨AffineMap.const ℝ E 0, fun _ _ => rfl⟩)
    (fun _ _ => ⟨ℓ, fun _ _ => rfl⟩)
    (fun z hz => hℓ z (hRH ▸ vertices_subset_space hz)) (hRH ▸ htr)
  let column : Set E → Set E := fun c => {z | ∃ x ∈ c, ∃ t ∈ Icc 0 (ℓ x), z = x + t • dir}
  let TC : SimplicialComplex ℝ E := restrictFaces B
    (fun s => ∃ c ∈ K.faces, convexHull ℝ (s : Set E) ⊆ column (convexHull ℝ (c : Set E)))
    fun _ _ hts ⟨c, hc, h⟩ => ⟨c, hc, (convexHull_mono (Finset.coe_subset.2 hts)).trans h⟩
  have hBfin : B.faces.Finite := finite_of_reflTransGen hcol hA'
  have hTCsp : TC.space = column K.space := by
    ext z
    constructor
    · intro hz
      obtain ⟨s, ⟨-, c, hc, hsc⟩, hzs⟩ := mem_space_iff.1 hz
      obtain ⟨x, hx, t, ht, rfl⟩ := hsc hzs
      exact ⟨x, K.convexHull_subset_space hc hx, t, ht, rfl⟩
    · rintro ⟨x, hx, t, ht, rfl⟩
      have hzB : x + t • dir ∈ B.space := by
        rw [hBsp]
        exact ⟨x, hRH ▸ hKL hx, t, ht, Or.inr hx, rfl⟩
      obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 hzB
      rcases hBf s hs with ⟨c, hc, he⟩ | hcase
      · have hse : s = c := Finset.coe_injective (by simpa using he)
        subst hse
        obtain rfl : t = 0 := htr x (hKL hx) _ (hRH ▸ R.convexHull_subset_space hc hzs) t rfl
        obtain ⟨k, hk, hxk⟩ := mem_space_iff.1 hx
        obtain ⟨u, hu, hue⟩ := hlow k (hKR hk)
        have huk : u = k := Finset.coe_injective (by simpa using hue)
        subst huk
        refine mem_space_iff.2 ⟨u, ⟨hu, u, hk, fun w hw => ⟨w, hw, 0, ⟨le_rfl, hℓ w
          (hKL (K.convexHull_subset_space hk hw))⟩, by simp⟩⟩, by simpa using hxk⟩
      · exact mem_space_iff.2 ⟨s, ⟨hs, hcase⟩, hzs⟩
  have hcolsub : column K.space ⊆ convexHull ℝ (σ : Set E) := by
    rintro z ⟨x, hx, t, ht, rfl⟩
    rw [← hsweep]
    exact ⟨x, hKL hx, t, ht, rfl⟩
  refine ⟨K, TC, hR.subset hKR, hBfin.subset fun _ h => h.1, hKcard, fun s hs => ?_,
    hKL.trans inter_subset_left, ?_, ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨hsB, c, hc, hsc⟩ := hs
    obtain ⟨c₀, hc₀⟩ := K.nonempty_of_mem_faces hc
    refine ((B.indep hsB).card_le_card_of_subset_affineSpan
      (t := insert (c₀ + dir) c) ?_).trans
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hKcard c hc)))
    intro v hv
    obtain ⟨x, hx, t, -, rfl⟩ := hsc (subset_convexHull ℝ _ hv)
    have hsubc : (c : Set E) ⊆ ((insert (c₀ + dir) c : Finset E) : Set E) :=
      Finset.coe_subset.2 (Finset.subset_insert _ _)
    have hxs : x ∈ affineSpan ℝ ((insert (c₀ + dir) c : Finset E) : Set E) :=
      affineSpan_mono ℝ hsubc (convexHull_subset_affineSpan _ hx)
    have hdir : dir ∈ (affineSpan ℝ ((insert (c₀ + dir) c : Finset E) : Set E)).direction := by
      have := AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (Finset.mem_coe.2 (Finset.mem_insert_self (c₀ + dir) c)))
        (subset_affineSpan ℝ _ (hsubc hc₀))
      simpa using this
    have := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hdir) hxs
    rw [vadd_eq_add] at this
    rw [add_comm x]
    exact this
  · rw [hTCsp, hSsp]
    exact hcolsub.trans subset_union_right
  · rw [hTCsp]
    rintro z ⟨hzL, hzC⟩
    have hzσ := hcolsub hzC
    obtain ⟨x, hx, t, -, rfl⟩ := hzC
    obtain rfl : t = 0 := htr x (hKL hx) _ ⟨hzL, hzσ⟩ t rfl
    simpa using hx
  · rcases (hSsp ▸ hsub hy : y ∈ L.space ∪ convexHull ℝ (σ : Set E)) with hyL | hyσ
    · exact Or.inl hyL
    · refine Or.inr ?_
      obtain ⟨u, hu, hyu⟩ := mem_space_iff.1 (hYsp'.symm ▸ ⟨hy, hyσ⟩ : y ∈ Y.space)
      have hP : proj (f u) y ∈ K.space := by
        rw [hKsp]
        refine mem_biUnion (Finset.mem_image_of_mem _ (hY.mem_toFinset.2 hu)) ?_
        rw [Finset.coe_image, ← AffineMap.image_convexHull]
        exact mem_image_of_mem _ hyu
      rw [← hsweep] at hyσ
      obtain ⟨x, hx, t, ht, hyx⟩ := hyσ
      have hz : t + -f u y = 0 := htr x hx _ (hprojmem u hu y hyu) _ (by
        rw [hproj, hyx, add_smul, add_assoc])
      rw [hTCsp]
      refine ⟨x, ?_, t, ht, hyx⟩
      convert hP using 1
      rw [hproj, show -f u y = -t by linarith, hyx, neg_smul, add_neg_cancel_right]
  · have h1 : PolyhedronCollapses (convexHull ℝ (σ : Set E))
        (L.space ∩ convexHull ℝ (σ : Set E) ∪ TC.space) := by
      refine ⟨A', B, hA', by rw [hA'sp, hRH, hsweep], ?_, hcol⟩
      rw [hBsp, hTCsp, hRH]
      ext z
      constructor
      · rintro ⟨x, hx, t, ht, rfl | hK, rfl⟩
        · exact Or.inl (by simpa using hx)
        · exact Or.inr ⟨x, hK, t, ht, rfl⟩
      · rintro (hz | ⟨x, hx, t, ht, rfl⟩)
        · exact ⟨z, hz, 0, ⟨le_rfl, hℓ z hz⟩, Or.inl rfl, by simp⟩
        · exact ⟨x, hKL hx, t, ht, Or.inr hx, rfl⟩
    have h2 := polyhedronCollapses_union h1 L hL fun z hz => Or.inl ⟨hz.2, hz.1⟩
    convert h2 using 1
    · rw [hSsp, union_comm]
    · ext z
      simp only [mem_union, mem_inter_iff]
      tauto

/-- **Trails.** If `P` collapses onto `Q`, a polyhedron of dimension at most `d` in `P` lies in
one of dimension at most `d + 1` such that `P` collapses onto its union with `Q`. -/
theorem exists_trail {P Q : Set E} (h : PolyhedronCollapses P Q) (TY : SimplicialComplex ℝ E)
    (hTY : TY.faces.Finite) {d : ℕ} (hd : ∀ s ∈ TY.faces, s.card ≤ d + 1) (hsub : TY.space ⊆ P) :
    ∃ TZ : SimplicialComplex ℝ E, TZ.faces.Finite ∧ (∀ s ∈ TZ.faces, s.card ≤ d + 2) ∧
      TY.space ⊆ TZ.space ∧ TZ.space ⊆ P ∧ PolyhedronCollapses P (Q ∪ TZ.space) := by
  classical
  obtain ⟨S, L, hS, rfl, rfl, hcol⟩ := h
  induction hcol using Relation.ReflTransGen.head_induction_on generalizing TY with
  | refl =>
    refine ⟨TY, hTY, fun s hs => (hd s hs).trans (Nat.le_succ _), subset_rfl, hsub, ?_⟩
    rw [union_eq_self_of_subset_right hsub]
    exact polyhedronCollapses_refl L hS
  | @head S S₁ hstep hrest ih =>
    obtain ⟨TK, TC, hTK, hTC, hKd, hCd, hKS₁, hCS, hCK, hYsub, hc⟩ :=
      exists_trail_step hstep hS hTY hd hsub
    have hS₁ : S₁.faces.Finite := finite_of_reflTransGen (Relation.ReflTransGen.single hstep) hS
    obtain ⟨Y₀, A, -, hY₀, -, href, hA⟩ := exists_adapted_subdivision (fun _ => True)
      (fun _ _ _ _ _ _ _ _ => trivial) TY hTY trivial (fun _ : Unit => S₁) fun _ => hS₁
    obtain ⟨TY₁, hTY₁, hY₁sp, hY₁d⟩ := exists_union_triangulation_card_le (n := d + 1)
      (hY₀.subset (hA ()).1) hTK (fun s hs => by
        obtain ⟨t, ht, hst⟩ := href s ((hA ()).1 hs)
        exact (card_le_of_convexHull_subset ((A ()).indep hs) hst).trans (hd t ht)) hKd
    obtain ⟨TZ₁, hTZ₁, hZ₁d, hY₁Z₁, hZ₁S₁, hc₁⟩ := ih TY₁ hTY₁ hY₁d hS₁ (by
      rw [hY₁sp, (hA ()).2.1]
      exact union_subset inter_subset_right hKS₁)
    have hKZ : TK.space ⊆ TZ₁.space := (subset_union_right.trans hY₁sp.ge).trans hY₁Z₁
    obtain ⟨TZ, hTZ, hZsp, hZd⟩ := exists_union_triangulation_card_le (n := d + 2) hTZ₁ hTC hZ₁d hCd
    refine ⟨TZ, hTZ, hZd, fun y hy => ?_, ?_, polyhedronCollapses_trans hc ?_⟩
    · rw [hZsp]
      rcases hYsub hy with h | h
      · exact Or.inl (hY₁Z₁ (hY₁sp ▸ Or.inl ((hA ()).2.1 ▸ ⟨hy, h⟩)))
      · exact Or.inr h
    · rw [hZsp]
      exact union_subset (hZ₁S₁.trans
        (space_subset_of_reflTransGen_collapse (Relation.ReflTransGen.single hstep))) hCS
    · rw [hZsp, ← union_assoc]
      exact polyhedronCollapses_union hc₁ TC hTC fun z hz => Or.inr (hKZ (hCK hz))

end HandleCalculus
