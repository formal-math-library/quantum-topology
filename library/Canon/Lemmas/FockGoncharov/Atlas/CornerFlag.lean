/-
The flags of a framed local system at the corners of the triangles.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.Lemmas.FockGoncharov.Atlas.EdgeSystem
import Canon.Lemmas.FockGoncharov.ConstantSystem
import Canon.Lemmas.Surface.IdealRealization.VertexLimit

/-!
# Flags at corners

The flag at a corner is unique, moves with the transport and is shared by two glued triangles.  In
a compact surface every point near a puncture lies close to a corner that tends to the puncture,
so an isomorphism of framed local systems is tested on the flags at the corners.

## Main statements

* `FockGoncharov.IsCornerFlag.unique`, `FockGoncharov.IsCornerFlag.eq_of_isMate`.
* `FockGoncharov.exists_isCornerFlag`: every corner has a flag.
* `FockGoncharov.eventually_exists_corner`: the points near a puncture are close to corners.
* `FockGoncharov.isIsomorphism_of_faces`: the test of an isomorphism on the faces.
-/

open Surface Filter Topology CategoryTheory
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {L L' : FramedLocalSystem K m P}

/-- The transport along a path is that of its class. -/
theorem transport_eq_classTransport {X G : Type*} [TopologicalSpace X] [Group G]
    (ρ : CategoryTheory.Functor (FundamentalGroupoid X) (CategoryTheory.SingleObj G)) {x y : X}
    (γ : Path x y) : transport ρ γ = classTransport ρ (Path.Homotopic.Quotient.mk γ) :=
  rfl

/-- The transport inside a face between points with other names. -/
theorem classTransport_pathIn (f : F) {y z : idealTriangle} {p q : ↥((P : Set M)ᶜ)}
    (hp : p = T.faceMap f y) (hq : q = T.faceMap f z) :
    classTransport L.localSystem (T.pathIn f y z hp hq) =
      classTransport L.localSystem (T.faceClass f y z) := by
  subst hp hq
  rfl

/-- The flag at a corner in the form of the transport of classes. -/
theorem isCornerFlag_iff {f : F} {i : Fin 3} {y : idealTriangle} {G : Flag K m} :
    IsCornerFlag T L f i y G ↔ ∃ p : P, Tendsto (fun z => (T.faceMap f z : M))
        (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 (p : M)) ∧
      ∀ᶠ z in comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)),
        G = classTransport L.localSystem (T.faceClass f z y) • L.flag p (T.faceMap f z) :=
  Iff.rfl

/-- The flags at the corners seen from another point of the face. -/
theorem IsCornerFlag.move {f : F} {i : Fin 3} {y : idealTriangle} {G : Flag K m}
    (h : IsCornerFlag T L f i y G) (y' : idealTriangle) :
    IsCornerFlag T L f i y' (classTransport L.localSystem (T.faceClass f y y') • G) := by
  obtain ⟨p, hp, hG⟩ := isCornerFlag_iff.1 h
  refine isCornerFlag_iff.2 ⟨p, hp, hG.mono fun z hz => ?_⟩
  rw [hz, smul_smul, ← classTransport_trans, T.faceClass_trans]

/-- There is one flag at a corner. -/
theorem IsCornerFlag.unique [T2Space M] {f : F} {i : Fin 3} {y : idealTriangle}
    {G G' : Flag K m} (h : IsCornerFlag T L f i y G) (h' : IsCornerFlag T L f i y G') :
    G = G' := by
  have := neBot_corner i
  obtain ⟨p, hp, hG⟩ := h
  obtain ⟨p', hp', hG'⟩ := h'
  obtain rfl : p = p' := Subtype.ext (tendsto_nhds_unique hp hp')
  obtain ⟨z, hz, hz'⟩ := (hG.and hG').exists
  exact hz.trans hz'.symm

/-- Close to a corner there are points of the two sides at it. -/
theorem exists_sidePoints_tendsto (k l : Fin 3) :
    ∃ u v : ℝ → idealTriangle,
      Tendsto u (𝓝[>] 0) (comap Subtype.val (𝓝 (Pi.single k 1 : Fin 3 → ℝ))) ∧
      Tendsto v (𝓝[>] 0) (comap Subtype.val (𝓝 (Pi.single (l + 1) 1 : Fin 3 → ℝ))) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (u t : Fin 3 → ℝ) = sideAt k t ∧
        (v t : Fin 3 → ℝ) = sideAt l (1 - t) := by
  classical
  let u : ℝ → idealTriangle := fun t =>
    if h : 0 < t ∧ t < 1 then ⟨sideAt k t, sideAt_mem k h.1 h.2⟩ else triangleMid k
  let v : ℝ → idealTriangle := fun t =>
    if h : 0 < t ∧ t < 1 then
      ⟨sideAt l (1 - t), sideAt_mem l (by linarith [h.2]) (by linarith [h.1])⟩
    else triangleMid l
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 := Ioo_mem_nhdsGT one_pos
  have hval : ∀ᶠ t in 𝓝[>] (0 : ℝ), (u t : Fin 3 → ℝ) = sideAt k t ∧
      (v t : Fin 3 → ℝ) = sideAt l (1 - t) := hev.mono fun t ht => by simp [u, v, ht]
  have hcont : ∀ j : Fin 3, Continuous fun t : ℝ => sideAt j t := fun j =>
    continuous_pi fun i => by unfold sideAt; split_ifs <;> fun_prop
  refine ⟨u, v, tendsto_comap_iff.2 ?_, tendsto_comap_iff.2 ?_, hval⟩
  · refine Tendsto.congr' (hval.mono fun t ht => ht.1.symm) ?_
    have h0 : sideAt k (0 : ℝ) = Pi.single k 1 :=
      fin3_ext_cyclic k (by simp) (by simp [Pi.single_eq_of_ne, show k + 1 ≠ k by
        fin_cases k <;> decide]) (by simp [Pi.single_eq_of_ne, show k + 2 ≠ k by
        fin_cases k <;> decide])
    exact h0 ▸ ((hcont k).tendsto 0).mono_left nhdsWithin_le_nhds
  · refine Tendsto.congr' (hval.mono fun t ht => ht.2.symm) ?_
    have h0 : sideAt l (1 - (0 : ℝ)) = Pi.single (l + 1) 1 :=
      fin3_ext_cyclic l (by simp [Pi.single_eq_of_ne, show l ≠ l + 1 by fin_cases l <;> decide])
        (by simp) (by simp [Pi.single_eq_of_ne, show l + 2 ≠ l + 1 by fin_cases l <;> decide])
    exact h0 ▸ (((hcont l).comp (continuous_const.sub continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds

/-- The flags at the common corners of two glued sides are the same. -/
theorem IsCornerFlag.eq_of_isMate [T2Space M] {f g : F} {k l : Fin 3}
    (hm : T.IsMate (f, k) (g, l)) {G G' : Flag K m}
    (h : IsCornerFlag T L f k (triangleMid k) G)
    (h' : IsCornerFlag T L g (l + 1) (triangleMid l) G') : G = G' := by
  obtain ⟨u, v, hu, hv, huv⟩ := exists_sidePoints_tendsto k l
  obtain ⟨p, hp, hG⟩ := h
  obtain ⟨p', hp', hG'⟩ := h'
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), T.faceMap f (u t) = T.faceMap g (v t) := huv.mono fun t ht =>
    T.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k, l, hm.1, hm.2, by simp [ht.1], by simp [ht.2],
      by simp [ht.1, ht.2], by simp [ht.1, ht.2]⟩)
  obtain rfl : p = p' := Subtype.ext (tendsto_nhds_unique ((hp.comp hu).congr'
    (heq.mono fun t ht => congrArg Subtype.val ht)) (hp'.comp hv))
  obtain ⟨t, ⟨ht, he⟩, hz, hz'⟩ :=
    ((huv.and heq).and ((hu.eventually hG).and (hv.eventually hG'))).exists
  rw [hz, hz', ← he, transport_eq_classTransport, transport_eq_classTransport]
  congr 1
  have h1 := T.pathIn_mate hm (x := u t) (x' := v t) (by simp [ht.1]) (by simp [ht.2])
    (p := T.faceMap f (u t)) (q := T.sideMid (f, k)) rfl he rfl (T.sideMid_eq hm.1 hm.2)
  have h2 := congrArg (classTransport L.localSystem) h1
  exact ((classTransport_pathIn _ _ _).symm.trans h2).trans (classTransport_pathIn _ _ _)

/-- The points near a puncture lie close to the corners that tend to it. -/
theorem eventually_exists_corner [CompactSpace M] [T2Space M]
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) (p : P)
    {s : F → Fin 3 → Set idealTriangle}
    (hs : ∀ f i, s f i ∈ comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) :
    ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), ∃ f i, ∃ x ∈ s f i, T.faceMap f x = z ∧
      Tendsto (fun y => (T.faceMap f y : M))
        (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 (p : M)) := by
  have := T.finite_faces
  have hP : ((P : Set M)).Finite := P.finite_toSet
  let j : IdealRealization T.side → M := fun z => (T.toHomeomorph z).1
  have hj : IsOpenEmbedding j :=
    (hP.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal).comp T.toHomeomorph.isOpenEmbedding
  have hr : Set.range j = (P : Set M)ᶜ := by
    show Set.range (Subtype.val ∘ T.toHomeomorph) = _
    rw [Set.range_comp, T.toHomeomorph.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  have hconv : ∀ q : F × Fin 3, Tendsto (fun y => (T.faceMap q.1 y : M))
      (comap Subtype.val (𝓝 (Pi.single q.2 1 : Fin 3 → ℝ)))
      (𝓝 (IdealRealization.cornerLimit hP hj hr q)) := fun q => by
    refine (IdealRealization.tendsto_cornerLimit hP hj hr q).mono_left ?_
    refine (Tendsto.le_comap ?_)
    have : Tendsto (fun v : Fin 3 → ℝ => v q.2) (𝓝 (Pi.single q.2 1)) (𝓝 1) := by
      simpa using (continuous_apply q.2).tendsto (Pi.single q.2 (1 : ℝ) : Fin 3 → ℝ)
    exact this.comp tendsto_comap
  -- a neighbourhood of `p` for each corner
  have hsep : ∀ q : F × Fin 3, ∃ ε > 0, ∃ W ∈ 𝓝 (p : M), ∀ x : idealTriangle,
      1 - ε < (x : Fin 3 → ℝ) q.2 → x ∈ s q.1 q.2 ∧
        ((T.faceMap q.1 x : M) ∈ W → IdealRealization.cornerLimit hP hj hr q = p) := by
    intro q
    obtain ⟨V, hV, hVs⟩ := mem_comap.1 (hs q.1 q.2)
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    have hsmall : ∀ x : idealTriangle, 1 - δ / 2 < (x : Fin 3 → ℝ) q.2 → x ∈ s q.1 q.2 :=
      fun x hx => hVs (hδV (by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ]
        intro i
        have h0 := idealTriangle_nonneg x.2
        have hsum := idealTriangle_sum x.2 q.2
        rw [Real.dist_eq]
        rcases eq_or_eq_add_one_or_eq_add_two q.2 i with rfl | rfl | rfl
        · rw [Pi.single_eq_same, abs_lt]
          constructor <;> linarith [h0 (q.2 + 1), h0 (q.2 + 2)]
        · rw [Pi.single_eq_of_ne (show q.2 + 1 ≠ q.2 by
              generalize q.2 = i; fin_cases i <;> decide), sub_zero, abs_lt]
          constructor <;> linarith [h0 (q.2 + 1), h0 (q.2 + 2)]
        · rw [Pi.single_eq_of_ne (show q.2 + 2 ≠ q.2 by
              generalize q.2 = i; fin_cases i <;> decide), sub_zero, abs_lt]
          constructor <;> linarith [h0 (q.2 + 1), h0 (q.2 + 2)]))
    by_cases hq : IdealRealization.cornerLimit hP hj hr q = p
    · exact ⟨δ / 2, by linarith, Set.univ, univ_mem, fun x hx => ⟨hsmall x hx, fun _ => hq⟩⟩
    obtain ⟨U, W, hU, hW, hcU, hpW, hUW⟩ := t2_separation hq
    obtain ⟨ε, hε, hεU⟩ := IdealRealization.exists_pos_forall_mem_of_mem_nhds hP hj hr q
      (hU.mem_nhds hcU)
    refine ⟨min (δ / 2) ε, lt_min (by linarith) hε, W, hW.mem_nhds hpW, fun x hx => ⟨?_, ?_⟩⟩
    · exact hsmall x (by linarith [min_le_left (δ / 2) ε])
    · exact fun hxW => absurd hxW (Set.disjoint_left.1 hUW
        (hεU x (by linarith [min_le_right (δ / 2) ε])))
  choose ε hε W hW hεW using hsep
  -- the compact rest of the triangles
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, ∀ q, δ ≤ ε q := by
    obtain ⟨q₀, hq₀⟩ | h := em (∃ q₀ : F × Fin 3, ∀ q, ε q₀ ≤ ε q)
    · exact ⟨ε q₀, hε q₀, hq₀⟩
    · rcases isEmpty_or_nonempty (F × Fin 3) with he | he
      · exact ⟨1, one_pos, fun q => he.elim q⟩
      · exact absurd (Finite.exists_min ε) h
  have hC : IsCompact (⋃ f : F, (fun x => (T.faceMap f x : M)) ''
      {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - δ}) :=
    isCompact_iUnion fun f => (IdealRealization.isCompact_truncated hδ).image
      (continuous_subtype_val.comp (T.continuous_faceMap f))
  have hpC : (p : M) ∉ ⋃ f : F, (fun x => (T.faceMap f x : M)) ''
      {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - δ} := by
    intro h
    obtain ⟨f, x, -, hx⟩ := Set.mem_iUnion.1 h
    exact (T.faceMap f x).2 (by simpa only [hx] using Finset.mem_coe.2 p.2)
  refine mem_comap.2 ⟨_, inter_mem (iInter_mem.2 hW) (hC.isClosed.isOpen_compl.mem_nhds hpC),
    fun z hz => ?_⟩
  obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
  have hx : ¬ ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - δ := fun hx =>
    hz.2 (Set.mem_iUnion.2 ⟨f, x, hx, rfl⟩)
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨h1, h2⟩ := hεW (f, i) x (by linarith [hδε (f, i)])
  exact ⟨f, i, x, h1, rfl, h2 (Set.mem_iInter.1 hz.1 (f, i)) ▸ hconv (f, i)⟩

/-- Every corner of a face tends to a puncture.  Each neighbourhood of the puncture has a point of
the face from which every framing that is flat on the neighbourhood gives the flag at the corner. -/
theorem exists_cornerPoint [CompactSpace M] [T2Space M]
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) (f : F) (i : Fin 3) :
    ∃ p : P, ∀ U ∈ 𝓝 (p : M), ∃ z₀ : idealTriangle, (T.faceMap f z₀ : M) ∈ U ∧
      ∀ {K : Type v} [Field K] {m : ℕ} (L : FramedLocalSystem K m P),
        (∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), (∀ t, (γ t : M) ∈ U) →
          L.flag p y = transport L.localSystem γ • L.flag p x) → ∀ y,
        IsCornerFlag T L f i y
          (classTransport L.localSystem (T.faceClass f z₀ y) • L.flag p (T.faceMap f z₀)) := by
  have hP : ((P : Set M)).Finite := P.finite_toSet
  have hj : IsOpenEmbedding (fun z => (T.toHomeomorph z : M)) :=
    (hP.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal).comp T.toHomeomorph.isOpenEmbedding
  have hr : Set.range (fun z => (T.toHomeomorph z : M)) = (P : Set M)ᶜ := by
    show Set.range (Subtype.val ∘ T.toHomeomorph) = _
    rw [Set.range_comp, T.toHomeomorph.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  obtain ⟨p, hp, hpt⟩ := IdealRealization.exists_tendsto_mk_of_isOpenEmbedding hP hj hr f i
  refine ⟨⟨p, hp⟩, fun U hU => ?_⟩
  obtain ⟨ε, hε, hεU⟩ := IdealRealization.exists_pos_forall_mem_of_mem_nhds hP hj hr (f, i)
    (show U ∈ 𝓝 (IdealRealization.cornerLimit hP hj hr (f, i)) by
      have := neBot_comap_apply_idealTriangle i
      rwa [tendsto_nhds_unique (IdealRealization.tendsto_cornerLimit hP hj hr (f, i)) hpt])
  set S := {z : idealTriangle | 1 - ε < (z : Fin 3 → ℝ) i}
  have hS : S ∈ comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)) :=
    preimage_mem_comap ((isOpen_lt continuous_const (continuous_apply i)).mem_nhds
      (show 1 - ε < (Pi.single i 1 : Fin 3 → ℝ) i by
        rw [Pi.single_eq_same]
        linarith))
  obtain ⟨z₀, hz₀⟩ := (neBot_corner i).nonempty_of_mem hS
  refine ⟨z₀, hεU z₀ hz₀, fun L hflat y => isCornerFlag_iff.2
    ⟨⟨p, hp⟩, hpt.mono_left (Tendsto.le_comap ?_), ?_⟩⟩
  · simpa [Function.comp_def] using
      ((continuous_apply i).tendsto (Pi.single i (1 : ℝ) : Fin 3 → ℝ)).comp tendsto_comap
  · filter_upwards [hS] with z hz
    have hmem : ∀ t, (((trianglePath z₀ z).map (T.faceC f).continuous) t : M) ∈ U := fun t => by
      refine hεU (trianglePath z₀ z t) ?_
      show 1 - ε < ((1 - (t : ℝ)) • (z₀ : Fin 3 → ℝ) + (t : ℝ) • (z : Fin 3 → ℝ)) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases t.2.1.eq_or_lt with h | h
      · rw [← h]; linarith [show 1 - ε < (z₀ : Fin 3 → ℝ) i from hz₀]
      · nlinarith [show 1 - ε < (z₀ : Fin 3 → ℝ) i from hz₀,
          show 1 - ε < (z : Fin 3 → ℝ) i from hz, t.2.2]
    have e := hflat _ _ _ hmem
    rw [transport_eq_classTransport] at e
    erw [e, smul_smul, ← classTransport_trans]
    congr 2
    exact (T.faceClass_trans f z₀ z y).symm

/-- Every corner has a flag: the framing is flat near the puncture to which it tends. -/
theorem exists_isCornerFlag [CompactSpace M] [T2Space M]
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) (L : FramedLocalSystem K m P) (f : F)
    (i : Fin 3) (y : idealTriangle) : ∃ G, IsCornerFlag T L f i y G := by
  obtain ⟨p, hp⟩ := exists_cornerPoint.{u, v} T f i
  obtain ⟨U, hU, hflat⟩ := L.flag_flat p
  obtain ⟨z₀, -, h⟩ := hp U hU
  exact ⟨_, h L hflat y⟩

/-- **The test of an isomorphism on the faces.** -/
theorem isIsomorphism_of_faces [CompactSpace M] [T2Space M]
    (η : ↥((P : Set M)ᶜ) → PGL(m, K))
    (htr : ∀ f x y, classTransport L'.localSystem (T.faceClass f x y) =
      η (T.faceMap f y) * classTransport L.localSystem (T.faceClass f x y) *
        (η (T.faceMap f x))⁻¹)
    (hflag : ∀ f i, ∃ G, IsCornerFlag T L f i triangleCentre G ∧
      IsCornerFlag T L' f i triangleCentre (η (T.faceMap f triangleCentre) • G)) :
    L.IsIsomorphism L' η := by
  let ρ : CategoryTheory.Functor (FundamentalGroupoid ↥((P : Set M)ᶜ))
      (CategoryTheory.SingleObj PGL(m, K)) :=
    { obj := fun _ => CategoryTheory.SingleObj.star _
      map := fun {x y} φ => (η y.as * L.localSystem.map φ * (η x.as)⁻¹ : PGL(m, K))
      map_id := fun x => by
        show η x.as * L.localSystem.map (𝟙 x) * (η x.as)⁻¹ = (1 : PGL(m, K))
        rw [CategoryTheory.Functor.map_id]
        show η x.as * 1 * (η x.as)⁻¹ = _
        group
      map_comp := fun {x y z} φ ψ => by
        show η z.as * L.localSystem.map (φ ≫ ψ) * (η x.as)⁻¹ =
          (η z.as * L.localSystem.map ψ * (η y.as)⁻¹) *
            (η y.as * L.localSystem.map φ * (η x.as)⁻¹)
        rw [CategoryTheory.Functor.map_comp]
        let b : PGL(m, K) := L.localSystem.map ψ
        let a : PGL(m, K) := L.localSystem.map φ
        show η z.as * (b * a) * (η x.as)⁻¹ = η z.as * b * (η y.as)⁻¹ * (η y.as * a * (η x.as)⁻¹)
        group }
  refine ⟨fun x y γ => ?_, fun p => ?_⟩
  · rw [transport_eq_classTransport, transport_eq_classTransport]
    exact Surface.IdealTriangulation.functor_ext (ρ' := ρ) htr (Path.Homotopic.Quotient.mk γ)
  · choose G hG hG' using hflag
    choose q hq hGq using fun f i => isCornerFlag_iff.1 (hG f i)
    choose q' hq' hGq' using fun f i => isCornerFlag_iff.1 (hG' f i)
    refine (eventually_exists_corner T p (s := fun f i => {x | _ ∧ _})
      fun f i => inter_mem (hGq f i) (hGq' f i)).mono ?_
    rintro z ⟨f, i, x, ⟨h1, h2⟩, rfl, hp⟩
    have := neBot_corner i
    rw [show q f i = p from Subtype.ext (tendsto_nhds_unique (hq f i) hp)] at h1
    rw [show q' f i = p from Subtype.ext (tendsto_nhds_unique (hq' f i) hp), h1] at h2
    simp only [Set.mem_ofPred_eq, htr] at h2
    simp only [mul_assoc, ← smul_smul] at h2
    have h3 := smul_left_cancel _ (smul_left_cancel _ h2)
    rw [eq_inv_smul_iff] at h3
    exact h3.symm

/-- An isomorphism carries the flags at the corners to those at the corners. -/
theorem IsCornerFlag.map {η : ↥((P : Set M)ᶜ) → PGL(m, K)} (hη : L.IsIsomorphism L' η) {f : F}
    {i : Fin 3} {y : idealTriangle} {G : Flag K m} (h : IsCornerFlag T L f i y G) :
    IsCornerFlag T L' f i y (η (T.faceMap f y) • G) := by
  obtain ⟨p, hp, hG⟩ := h
  have ht : Tendsto (T.faceMap f) (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)))
      (comap Subtype.val (𝓝 (p : M))) := tendsto_comap_iff.2 hp
  refine ⟨p, hp, (hG.and (ht.eventually (hη.2 p))).mono fun z hz => ?_⟩
  rw [hz.1, hz.2, hη.1, smul_smul, smul_smul]
  congr 1
  exact (inv_mul_cancel_right _ _).symm

end FockGoncharov
