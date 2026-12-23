import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Surface.IdealRealization.SimplyConnected
import Canon.Lemmas.FareySet.FlipLift
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.FareySet.SurfaceLift
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Spec
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.CuspFlag

/-!
# The chart of a lifted triangulation

Let an ideal triangulation of a punctured surface be lifted to a Farey set and give every cusp its
flag at one point of the cover.  The inner coordinates of a framed local system are then the
vertex functions of the three flags at each lifted face and the edge functions of the four flags at
each lifted square; the triangulation enters only through the corner map.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_cuspFlags`: the flags of all cusps at a point.
* `GarsideBaxter.DonaldsonThomas.exists_adjacent_corners`: glued sides lift to adjacent corners.
* `GarsideBaxter.DonaldsonThomas.hasInnerCoordinates_iff_cuspFlags`: the chart on the flags of the
  cusps.
-/

open Cluster Surface FockGoncharov Filter Topology FareySet FareySet.IdealTriangulation
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]
  [T2Space M] {P : Finset M} {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
  {p : X → ↥((P : Set M)ᶜ)} {C : Type*} [CircularOrder C] {G : Type*} [Group G] [MulAction G C]
  [MulAction G X] {cusp : C → Filter X} {ι ι' : Type*} {n : ℕ}
  {U : FareySet.IdealTriangulation G p cusp ι'}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι} {label : Sym2 C → Option ι}
  {π : C × C × C → Fin n × Fin 3} {L : FramedLocalSystem K m P}

omit [CompactSpace M] [T2Space M] in
/-- The cusps of a Farey set are ends of the cover over the punctures. -/
theorem isCuspEnd_cusp (U : FareySet.IdealTriangulation G p cusp ι') (c : C) :
    IsCuspEnd p (cusp c) :=
  ⟨U.cusp_neBot c, U.tendsto_cusp c, U.exists_isPreconnected_cusp c⟩

omit [CompactSpace M] [T2Space M] in
/-- The cover of a triangulated surface is locally path-connected. -/
theorem locallyPathConnectedSpace_cover (U : FareySet.IdealTriangulation G p cusp ι')
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι) : LocallyPathConnectedSpace X :=
  have : LocallyPathConnectedSpace (IdealRealization T.side) :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot (SideGlued T.side)))
  have : LocallyPathConnectedSpace ↥((P : Set M)ᶜ) :=
    T.toHomeomorph.isQuotientMap.locallyPathConnectedSpace
  U.isQuotientCoveringMap.isCoveringMap.locallyPathConnectedSpace

variable {hp : Continuous p} {e : X} {Φ : C → Flag K m}

/-- All cusps have flags at a point. -/
theorem exists_cuspFlags (U : FareySet.IdealTriangulation G p cusp ι')
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι) (L : FramedLocalSystem K m P)
    (hp : Continuous p) (e : X) : ∃ Φ : C → Flag K m, ∀ c, IsCuspFlag L hp (cusp c) e (Φ c) := by
  have := locallyPathConnectedSpace_cover U T
  choose Φ hΦ using fun c => exists_isCuspFlag L hp (isCuspEnd_cusp U c) e
  exact ⟨Φ, hΦ⟩

variable {Gc : Fin n → Fin 3 → Flag K m}

/-- The flags at the centre of a lifted face are those of its cusps, carried to a lift of the
centre. -/
theorem sideTriple_eq_smul (U : FareySet.IdealTriangulation G p cusp ι')
    (hΦ : ∀ c, IsCuspFlag L hp (cusp c) e (Φ c))
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (Gc f i)) {v a b : C} {q : Fin n × Fin 3}
    {l : idealTriangle → X} (hl : Continuous l) (hpl : ∀ z, p (l z) = T.faceMap q.1 z)
    (hv : Tendsto l (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) q.2) (𝓝 1)) (cusp v))
    (ha : Tendsto l (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (q.2 + 1)) (𝓝 1)) (cusp a))
    (hb : Tendsto l (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (q.2 + 2)) (𝓝 1)) (cusp b))
    (i : Fin 3) :
    sideTriple Gc q i =
      liftTransport L hp e (l triangleCentre) • ![Φ v, Φ a, Φ b] i := by
  have := locallyPathConnectedSpace_cover U T
  have key : ∀ (j : Fin 3) (c : C),
      Tendsto l (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 1)) (cusp c) →
        Gc q.1 j = liftTransport L hp e (l triangleCentre) • Φ c := fun j c hc =>
    (hG q.1 j).unique ((isCornerFlag_iff_isCuspFlag (isCuspEnd_cusp U c) hl hpl hc _).2
      ((hΦ c).move _))
  fin_cases i
  · simpa [sideTriple] using key _ v hv
  · simpa [sideTriple] using key _ a ha
  · simpa [sideTriple] using key _ b hb

/-- The flags of the quadrilateral of two adjacent lifted faces. -/
theorem sideQuad_eq_smul (U : FareySet.IdealTriangulation G p cusp ι')
    (hΦ : ∀ c, IsCuspFlag L hp (cusp c) e (Φ c))
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (Gc f i))
    (hπ : IsCornerMap G label T.side π) (hlift : HasFaceLifts p cusp label T π) {v a b c : C}
    (h : IsCorner label v a b) (h' : IsCorner label a v c) :
    T.IsMate (π (v, a, b)) (π (a, v, c)) ∧
      ∃ A : PGL(m, K), ∀ i, sideQuad (T := T) L Gc (π (v, a, b)) (π (a, v, c)) i =
        A • ![Φ v, Φ c, Φ a, Φ b] i := by
  have hva : v ≠ a := h.ne_fst_snd
  have hmate : T.IsMate (π (v, a, b)) (π (a, v, c)) := by
    refine ⟨fun heq => ?_, ?_⟩
    · obtain ⟨g, hg⟩ := (hπ.eq_iff _ _ _ _ _ _ h h').1 heq
      simp only [Prod.smul_mk, Prod.mk.injEq] at hg
      have h2 : g ^ 2 = 1 := U.eq_one_of_smul_eq _ v a hva (by rw [sq, mul_smul, hg.1, hg.2.1])
        (by rw [sq, mul_smul, hg.2.1, hg.1])
      have h1 := hg.1
      rw [U.eq_one_of_pow_eq_one g 2 two_ne_zero h2, one_smul] at h1
      exact hva h1
    · have h1 := hπ.label_eq v a b h
      have h2 := hπ.label_eq a v c h'
      rw [Sym2.eq_swap, h2] at h1
      exact (Option.some.inj h1).symm
  refine ⟨hmate, ?_⟩
  obtain ⟨l, hl, hpl, hlv, hla, hlb⟩ := hlift v a b h
  obtain ⟨l', hl', hpl', hla', hlv', hlc'⟩ := hlift a v c h'
  set q := π (v, a, b)
  set q' := π (a, v, c)
  obtain ⟨e1, e2, e3⟩ : (triangleMid q.2 : Fin 3 → ℝ) q.2 = 1 / 2 ∧
      (triangleMid q.2 : Fin 3 → ℝ) (q.2 + 1) = 1 / 2 ∧
      (triangleMid q.2 : Fin 3 → ℝ) (q.2 + 2) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [triangleMid]
  obtain ⟨d1, d2, d3⟩ : (triangleMid q'.2 : Fin 3 → ℝ) q'.2 = 1 / 2 ∧
      (triangleMid q'.2 : Fin 3 → ℝ) (q'.2 + 1) = 1 / 2 ∧
      (triangleMid q'.2 : Fin 3 → ℝ) (q'.2 + 2) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [triangleMid]
  have hmid : l (triangleMid q.2) = l' (triangleMid q'.2) :=
    lift_eq_of_glued U.isQuotientCoveringMap U.disjoint_cusp U.map_smul_cusp U.eq_one_of_smul_eq
      hl hl' (fun x y hx hy h1 h2 => by
        rw [hpl, hpl']
        exact T.faceMap_eq_faceMap_iff.2 (Or.inr ⟨_, _, hmate.1, hmate.2, hx, hy, h1, h2⟩))
      hva hlv hla hla' hlv' _ _ e3 d3 (d1.trans e2.symm) (d2.trans e1.symm)
  have hcc : centreCrossing T L q q' =
      liftTransport L hp (l triangleCentre) (l' triangleCentre) := by
    rw [centreCrossing, classTransport_faceClass_eq_liftTransport (hp := hp) hl' hpl',
      classTransport_faceClass_eq_liftTransport (hp := hp) hl hpl, ← hmid, ← liftTransport_trans]
  refine ⟨liftTransport L hp e (l triangleCentre), fun i => ?_⟩
  have hS := sideTriple_eq_smul U hΦ hG hl hpl hlv hla hlb
  fin_cases i
  · exact hS 0
  · show (centreCrossing T L q q')⁻¹ • sideTriple Gc q' 2 =
      liftTransport L hp e (l triangleCentre) • Φ c
    rw [hcc, sideTriple_eq_smul U hΦ hG hl' hpl' hla' hlv' hlc' 2, inv_smul_eq_iff, smul_smul,
      ← liftTransport_trans]
    rfl
  · exact hS 1
  · exact hS 2

omit [CompactSpace M] [T2Space M] in
/-- Two glued sides lift to two adjacent corners. -/
theorem exists_adjacent_corners (hπ : IsCornerMap G label T.side π)
    (hsmul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (hex : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
      ∃ g : G, Sym2.map (fun x => g • x) s = t)
    (hcross : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (hbtw : ∀ (g : G) (a b c : C), btw a b c → btw (g • a) (g • b) (g • c))
    {q q' : Fin n × Fin 3} (hq : T.IsMate q q') :
    ∃ v a b c, IsCorner label v a b ∧ IsCorner label a v c ∧ π (v, a, b) = q ∧
      π (a, v, c) = q' := by
  obtain ⟨v, a, b, h, rfl⟩ := hπ.surj q
  obtain ⟨a', v', c', h', rfl⟩ := hπ.surj q'
  have hlab : label s(a', v') = label s(v, a) := by
    rw [hπ.label_eq _ _ _ h, hπ.label_eq _ _ _ h', hq.2]
  obtain ⟨g, hg⟩ := hex _ _ _ (hlab.trans (hπ.label_eq _ _ _ h)) (hπ.label_eq _ _ _ h)
  have hs : sbtw (g • a') (g • v') (g • c') := by
    rw [sbtw_iff_not_btw]
    intro hb
    have h1 := hbtw g⁻¹ _ _ _ hb
    simp only [inv_smul_smul] at h1
    exact (sbtw_iff_not_btw.1 h'.1) h1
  have hgc : IsCorner label (g • a') (g • v') (g • c') := by
    refine ⟨hs, ?_, ?_, ?_⟩ <;>
      [have e := hsmul g s(a', v'); have e := hsmul g s(v', c'); have e := hsmul g s(c', a')] <;>
      rw [Sym2.map_mk] at e <;> rw [e]
    exacts [h'.2.1, h'.2.2.1, h'.2.2.2]
  have hπg : π (g • a', g • v', g • c') = π (a', v', c') :=
    (hπ.eq_iff _ _ _ _ _ _ hgc h').2 ⟨g⁻¹, by simp⟩
  rw [Sym2.map_mk, Sym2.eq_iff] at hg
  rcases hg with ⟨hga, hgv⟩ | ⟨hga, hgv⟩
  · rw [hga, hgv] at hgc hπg
    exact absurd (by rw [← hπg, IsCorner.unique hcross h hgc]) hq.1
  · rw [hga, hgv] at hgc hπg
    exact ⟨v, a, b, g • c', h, hgc, rfl, hπg⟩

/-- **The chart on the flags of the cusps**: `x` are the coordinates of `L` exactly when the
flags of every lifted face are generic with the vertex functions `x` and those of every lifted
square have the edge functions `x`. -/
theorem hasInnerCoordinates_iff_cuspFlags (U : FareySet.IdealTriangulation G p cusp ι')
    (hπ : IsCornerMap G label T.side π) (hlift : HasFaceLifts p cusp label T π)
    (hadj : ∀ q q', T.IsMate q q' → ∃ v a b c, IsCorner label v a b ∧ IsCorner label a v c ∧
      π (v, a, b) = q ∧ π (a, v, c) = q')
    (hΦ : ∀ c, IsCuspFlag L hp (cusp c) e (Φ c)) (x : InnerVertex T.side m → K) :
    HasInnerCoordinates T L x ↔
      (∀ v a b, IsCorner label v a b → IsGenericTriple ![Φ v, Φ a, Φ b] ∧
        ∀ w, faceValues T x (π (v, a, b)).1 w =
          vertexCoordinate ![Φ v, Φ a, Φ b] fun i => w.1 ((π (v, a, b)).2 + i)) ∧
        ∀ v a b c, IsCorner label v a b → IsCorner label a v c → ∀ t, 0 < t → t < m →
          sideValues T x (π (v, a, b)) t = edgeCoordinate ![Φ v, Φ c, Φ a, Φ b] t := by
  obtain ⟨Gc, hG⟩ := exists_centreFlags T L
  have htriple : ∀ v a b, IsCorner label v a b → ∃ A : PGL(m, K),
      ∀ i, sideTriple Gc (π (v, a, b)) i = A • ![Φ v, Φ a, Φ b] i := fun v a b h =>
    let ⟨_, hl, hpl, hv, ha, hb⟩ := hlift v a b h
    ⟨_, sideTriple_eq_smul U hΦ hG hl hpl hv ha hb⟩
  have hquad : ∀ v a b c, IsCorner label v a b → IsCorner label a v c → ∀ t,
      edgeCoordinate (sideQuad (T := T) L Gc (π (v, a, b)) (π (a, v, c))) t =
        edgeCoordinate ![Φ v, Φ c, Φ a, Φ b] t := fun v a b c h h' t => by
    obtain ⟨A, hA⟩ := (sideQuad_eq_smul U hΦ hG hπ hlift h h').2
    rw [funext hA, edgeCoordinate_smul]
  have hgen : ∀ v a b, IsCorner label v a b →
      (IsGenericTriple (Gc (π (v, a, b)).1) ↔ IsGenericTriple ![Φ v, Φ a, Φ b]) := by
    intro v a b h
    obtain ⟨A, hA⟩ := htriple v a b h
    constructor
    · intro hgen
      simpa [hA] using isGenericTriple_smul (hgen.rotate (π (v, a, b)).2) A⁻¹
    · intro hgen
      have h1 : IsGenericTriple (sideTriple Gc (π (v, a, b))) :=
        funext hA ▸ isGenericTriple_smul hgen A
      simpa [sideTriple] using h1.rotate (-(π (v, a, b)).2)
  have hvert : ∀ v a b, IsCorner label v a b → ∀ w : TripleIndex m,
      vertexCoordinate (Gc (π (v, a, b)).1) w.1 =
        vertexCoordinate ![Φ v, Φ a, Φ b] fun i => w.1 ((π (v, a, b)).2 + i) := by
    intro v a b h w
    obtain ⟨A, hA⟩ := htriple v a b h
    set k := (π (v, a, b)).2
    have hw := Finset.mem_filter.1 w.2
    have hsum : w.1 k + w.1 (k + 1) + w.1 (k + 2) = m := by
      have h3 := Finset.Nat.mem_antidiagonalTuple.1 hw.1
      rw [Fin.sum_univ_three] at h3
      generalize k = j
      fin_cases j <;> simp <;> omega
    rw [← vertexCoordinate_smul A ![Φ v, Φ a, Φ b], ← funext hA, vertexCoordinate_rotate _ k
      (by simpa using hsum) fun i => hw.2 _]
    simp [add_sub_cancel]
  rw [hasInnerCoordinates_iff_edgeCoordinate hG]
  constructor
  · rintro ⟨hv, he⟩
    refine ⟨fun v a b h => ⟨(hgen v a b h).1 (hv _).1,
      fun w => ((hv _).2 w).trans (hvert v a b h w)⟩, fun v a b c h h' t ht htm => ?_⟩
    rw [he _ _ (sideQuad_eq_smul U hΦ hG hπ hlift h h').1 t ht htm, hquad v a b c h h']
  · rintro ⟨hv, he⟩
    refine ⟨fun f => ?_, fun q q' hq t ht htm => ?_⟩
    · obtain ⟨v, a, b, h, hf⟩ := hπ.surj (f, 0)
      obtain rfl : (π (v, a, b)).1 = f := congrArg Prod.fst hf
      exact ⟨(hgen v a b h).2 (hv v a b h).1,
        fun w => ((hv v a b h).2 w).trans (hvert v a b h w).symm⟩
    · obtain ⟨v, a, b, c, h, h', rfl, rfl⟩ := hadj q q' hq
      rw [he v a b c h h' t ht htm, hquad v a b c h h']

end GarsideBaxter.DonaldsonThomas
