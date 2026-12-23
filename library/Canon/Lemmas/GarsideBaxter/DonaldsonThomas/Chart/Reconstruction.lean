import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Spec

/-!
# Framed local systems from flags at the faces and crossings of the glued sides

A surface with boundary intervals: flags at the centres of the faces and one element of `PGL_m` for
each glued side, carrying the flags at its ends across, give a framed local system, and two systems
are isomorphic exactly through changes of coordinates of the faces that carry flags to flags and
crossings to crossings.  Hence every vector of non-zero inner coordinates occurs, for systems that
are isomorphic exactly when their coordinates agree.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_system_of_crossings`: existence.
* `GarsideBaxter.DonaldsonThomas.exists_isIsomorphism_of_crossings`: the criterion of isomorphism.
* `GarsideBaxter.DonaldsonThomas.centreCrossing_of_isIsomorphism`: its converse.
* `GarsideBaxter.DonaldsonThomas.exists_hasInnerCoordinates`,
  `GarsideBaxter.DonaldsonThomas.isIsomorphic_of_hasInnerCoordinates`,
  `GarsideBaxter.DonaldsonThomas.hasInnerCoordinates_of_isIsomorphic`,
  `GarsideBaxter.DonaldsonThomas.isIsomorphic_iff_eq_of_hasInnerCoordinates`: the chart.
-/

open Cluster Surface FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {L L' : FramedLocalSystem K m P}

/-- **Flags at the faces and crossings of the glued sides are realised.** The boundary sides are
free. -/
theorem exists_system_of_crossings [CompactSpace M] [T2Space M] {G : F → Fin 3 → Flag K m}
    {A : F × Fin 3 → PGL(m, K)} (hA : ∀ q q', T.IsMate q q' → A q' = (A q)⁻¹)
    (hG : IsGluedFlags T A G) :
    ∃ L : FramedLocalSystem K m P, (∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) ∧
      ∀ q q', T.IsMate q q' → centreCrossing T L q q' = A q := by
  classical
  choose f k hfk using T.side_surjective
  let σ : E → F × Fin 3 := fun e => (f e, k e)
  have hσ : ∀ e, T.side (σ e).1 (σ e).2 = e := hfk
  let η := T.edgeGauge σ (fun e => A (σ e)) 1 fun _ _ => 1
  have hη : T.IsGauge A η := fun {f g k l x y} hq hx hy hxy => by
    refine (IdealTriangulation.isGauge_edgeGauge hσ IdealTriangulation.isGauge_one hq hx hy
      hxy).trans ?_
    congr 1
    rcases IdealTriangulation.eq_or_eq_of_isMate hσ hq with h | h
    · rw [IdealTriangulation.edgeCrossing_of_eq h, ← h]
    · have hne : (f, k) ≠ σ (T.side f k) := fun h' => hq.1 (by
        rw [h', show T.side f k = T.side g l from hq.2]; exact h.symm)
      rw [IdealTriangulation.edgeCrossing_of_ne hne, show T.side f k = T.side g l from hq.2, ← h,
        hA _ _ hq, inv_inv]
  have hc : ∀ f, η f triangleCentre = 1 := fun f =>
    IdealTriangulation.edgeGauge_of_pos fun i => by norm_num [triangleCentre]
  refine ⟨gluedSystem hη hG hσ, fun f i => ?_, fun q q' hq => ?_⟩
  · simpa [hc] using isCornerFlag_gluedSystem hη hG hσ f i triangleCentre
  · rw [centreCrossing, classTransport_gluedSystem, classTransport_gluedSystem, hc, hc, inv_one,
      one_mul, mul_one, hη hq (sideAt_add_two _ _) (sideAt_add_two _ _) (T.sideMid_eq hq.1 hq.2),
      mul_inv_cancel_right]

/-- **The criterion of isomorphism**: changes of coordinates `B` of the faces that carry the flags
at the centres and the crossings of the glued sides give an isomorphism with those values at the
centres. -/
theorem exists_isIsomorphism_of_crossings [CompactSpace M] [T2Space M]
    {G : F → Fin 3 → Flag K m} (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
    {B : F → PGL(m, K)} (hG' : ∀ f i, IsCornerFlag T L' f i triangleCentre (B f • G f i))
    (hB : ∀ q q', T.IsMate q q' →
      centreCrossing T L' q q' * B q.1 = B q'.1 * centreCrossing T L q q') :
    ∃ η, L.IsIsomorphism L' η ∧ ∀ f, η (T.faceMap f triangleCentre) = B f := by
  let move : F → idealTriangle → PGL(m, K) := fun f y =>
    classTransport L'.localSystem (T.faceClass f triangleCentre y) * B f *
      classTransport L.localSystem (T.faceClass f y triangleCentre)
  have hglue : ∀ (f g : F) (x y : idealTriangle), T.faceMap f x = T.faceMap g y →
      move f x = move g y := fun f g x y h => by
    rcases T.faceMap_eq_faceMap_iff.1 h with ⟨rfl, rfl⟩ | ⟨k, l, hne, hs, hk, hl, -, -⟩
    · rfl
    have e := hB (f, k) (g, l) ⟨hne, hs⟩
    rw [← centreCrossing_eq ⟨hne, hs⟩ hk hl h, ← centreCrossing_eq ⟨hne, hs⟩ hk hl h, mul_assoc,
      classTransport_faceClass_symm (L := L') g y triangleCentre, inv_mul_eq_iff_eq_mul] at e
    show _ * B f * _ = _
    rw [e, classTransport_faceClass_symm (L := L) f x triangleCentre]
    simp only [move, mul_assoc, mul_inv_cancel, mul_one]
  choose face pt hpt using T.exists_faceMap_eq
  have hval : ∀ f y, move (face (T.faceMap f y)) (pt (T.faceMap f y)) = move f y :=
    fun f y => hglue _ _ _ _ (hpt _)
  have hc : ∀ f, move f triangleCentre = B f := fun f => by
    simp [move, T.faceClass_self, classTransport_refl]
  refine ⟨fun z => move (face z) (pt z),
    isIsomorphism_of_faces _ (fun f x y => ?_) fun f i => ⟨G f i, hG f i, ?_⟩, fun f => ?_⟩
  · simp only [hval, move]
    rw [← T.faceClass_trans f x triangleCentre y, classTransport_trans, classTransport_trans,
      classTransport_faceClass_symm (L := L') f x triangleCentre,
      classTransport_faceClass_symm (L := L) f triangleCentre y]
    group
  · simp only [hval, hc]
    exact hG' f i
  · simp only [hval, hc]

/-- An isomorphism carries the crossings to the crossings. -/
theorem centreCrossing_of_isIsomorphism {η : ↥((P : Set M)ᶜ) → PGL(m, K)}
    (hη : L.IsIsomorphism L' η) {q q' : F × Fin 3} (hq : T.IsMate q q') :
    centreCrossing T L' q q' * η (T.faceMap q.1 triangleCentre) =
      η (T.faceMap q'.1 triangleCentre) * centreCrossing T L q q' := by
  have h : ∀ f x y, classTransport L'.localSystem (T.faceClass f x y) =
      η (T.faceMap f y) * classTransport L.localSystem (T.faceClass f x y) *
        (η (T.faceMap f x))⁻¹ := fun f x y => hη.1 _ _ _
  have hmid : T.faceMap q.1 (triangleMid q.2) = T.faceMap q'.1 (triangleMid q'.2) :=
    T.sideMid_eq hq.1 hq.2
  simp only [centreCrossing, h, hmid]
  group

variable [CompactSpace M] [T2Space M] {x : Cluster.InnerVertex T.side m → K}

variable (T) in
/-- **Every vector of non-zero inner coordinates occurs.** -/
theorem exists_hasInnerCoordinates (hm : 0 < m) (hx : ∀ i, x i ≠ 0) :
    ∃ L : FramedLocalSystem K m P, HasInnerCoordinates T L x := by
  choose G hgen hG using fun f =>
    exists_vertexCoordinate_eq (faceValues T x f) (faceValues_ne_zero hx f)
  let A : F × Fin 3 → PGL(m, K) := fun q => by
    classical
    exact if h : ∃ q', T.IsMate q q' then
      crossingElement (sideTriple G q) (sideTriple G h.choose) (sideValues T x q) else 1
  have hA : ∀ q q', T.IsMate q q' →
      A q = crossingElement (sideTriple G q) (sideTriple G q') (sideValues T x q) :=
    fun q q' hq => by
    have h : ∃ q', T.IsMate q q' := ⟨q', hq⟩
    simp only [A, dif_pos h, ← hq.unique h.choose_spec]
  have hne : ∀ q a, 0 < a → a < m → sideValues T x q a ≠ 0 :=
    fun q a _ _ => sideValues_ne_zero hx q a
  obtain ⟨L, hL, hcross⟩ := exists_system_of_crossings (T := T) (G := G) (A := A)
    (fun q q' hq => by
      rw [hA q q' hq, hA q' q hq.symm, ← crossingElement_reverse _ _ (hne q)]
      congr 1
      exact funext (sideValues_of_isMate x hq))
    (fun {f g k l} hq => by
      obtain ⟨h0, h1, -⟩ := crossingElement_spec ((hgen f).rotate k) ((hgen g).rotate l) hm
        (hne (f, k))
      simp only [add_zero] at h0 h1
      rw [hA _ _ hq]
      exact ⟨h0, h1⟩)
  exact ⟨L, (hasInnerCoordinates_iff hm hx hL).2 ⟨fun f => ⟨hgen f, fun w => (hG f w).symm⟩,
    fun q q' hq => (hcross q q' hq).trans (hA q q' hq)⟩⟩

/-- **Systems with the same coordinates are isomorphic.** -/
theorem isIsomorphic_of_hasInnerCoordinates (hm : 0 < m) (h : HasInnerCoordinates T L x)
    (h' : HasInnerCoordinates T L' x) : L.IsIsomorphic L' := by
  have hx := HasInnerCoordinates.ne_zero h
  obtain ⟨G, hG⟩ := exists_centreFlags T L
  obtain ⟨G', hG'⟩ := exists_centreFlags T L'
  obtain ⟨hv, he⟩ := (hasInnerCoordinates_iff hm hx hG).1 h
  obtain ⟨hv', he'⟩ := (hasInnerCoordinates_iff hm hx hG').1 h'
  choose B hB using fun f => exists_smul_eq_of_vertexCoordinate_eq (hv f).1 (hv' f).1
    fun a => ((hv f).2 a).symm.trans ((hv' f).2 a)
  have hside : ∀ q : F × Fin 3, sideTriple G' q = fun i => B q.1 • sideTriple G q i :=
    fun q => funext fun i => (hB q.1 _).symm
  obtain ⟨η, hη, -⟩ := exists_isIsomorphism_of_crossings hG (B := B)
    (fun f i => by rw [hB f i]; exact hG' f i)
    fun q q' hq => by
      rw [he' q q' hq, he q q' hq, hside q, hside q',
        crossingElement_smul ((hv _).1.rotate _) ((hv _).1.rotate _) hm, inv_mul_cancel_right]
  exact ⟨η, hη⟩

/-- **Isomorphic systems have the same coordinates.** -/
theorem hasInnerCoordinates_of_isIsomorphic (hm : 0 < m) (h : HasInnerCoordinates T L x)
    (hL : L.IsIsomorphic L') : HasInnerCoordinates T L' x := by
  obtain ⟨η, hη⟩ := hL
  have hx := HasInnerCoordinates.ne_zero h
  obtain ⟨G, hG⟩ := exists_centreFlags T L
  obtain ⟨hv, he⟩ := (hasInnerCoordinates_iff hm hx hG).1 h
  refine (hasInnerCoordinates_iff hm hx (G := fun f i => η (T.faceMap f triangleCentre) • G f i)
    fun f i => (hG f i).map hη).2 ⟨fun f => ⟨isGenericTriple_smul (hv f).1 _, fun w => ?_⟩,
    fun q q' hq => ?_⟩
  · rw [vertexCoordinate_smul, (hv f).2]
  · rw [eq_mul_inv_of_mul_eq (centreCrossing_of_isIsomorphism hη hq), he q q' hq]
    exact (crossingElement_smul ((hv _).1.rotate _) ((hv _).1.rotate _) hm _ _ _).symm

omit [CompactSpace M] in
/-- **A system has at most one vector of coordinates.** -/
theorem eq_of_hasInnerCoordinates {x' : Cluster.InnerVertex T.side m → K}
    (h : HasInnerCoordinates T L x) (h' : HasInnerCoordinates T L x') : x = x' := by
  funext v
  obtain ⟨⟨f, p⟩, hp⟩ := Quot.exists_rep v.1
  by_cases hk : ∃ k : Fin 3, Cluster.faceWeight p (k + 2) = 0
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨⟨g, l⟩, hne, hs⟩ := v.2 (f, p) hp k hk
    obtain ⟨G, a0, a1, a2, a3, hG⟩ := h.2 f g k l hs.symm fun e => hne e.symm
    obtain ⟨G', b0, b1, b2, b3, hG'⟩ := h'.2 f g k l hs.symm fun e => hne e.symm
    rw [hG v p hp.symm hk, hG' v p hp.symm hk, show G = G' from funext fun i => by
      fin_cases i
      exacts [IsCornerFlag.unique a0 b0, IsCornerFlag.unique a1 b1,
        IsCornerFlag.unique a2 b2, IsCornerFlag.unique a3 b3]]
  · have hk' : ∀ i, Cluster.faceWeight p i ≠ 0 := fun i e =>
      hk ⟨i + 1, by rwa [(by decide : ∀ j : Fin 3, j + 1 + 2 = j) i]⟩
    obtain ⟨G, hG, -, hv⟩ := h.1 f
    obtain ⟨G', hG', -, hv'⟩ := h'.1 f
    rw [hv v p hp.symm hk', hv' v p hp.symm hk',
      funext fun i => IsCornerFlag.unique (hG i) (hG' i)]

/-- **The chart is one-to-one on classes.** -/
theorem isIsomorphic_iff_eq_of_hasInnerCoordinates {y : Cluster.InnerVertex T.side m → K}
    (hm : 0 < m) (h : HasInnerCoordinates T L x) (h' : HasInnerCoordinates T L' y) :
    L.IsIsomorphic L' ↔ y = x :=
  ⟨fun e => eq_of_hasInnerCoordinates h' (hasInnerCoordinates_of_isIsomorphic hm h e),
    fun e => isIsomorphic_of_hasInnerCoordinates hm h (e ▸ h')⟩

end GarsideBaxter.DonaldsonThomas
