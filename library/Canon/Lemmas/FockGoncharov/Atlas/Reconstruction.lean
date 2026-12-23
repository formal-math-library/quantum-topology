/-
Framed local systems from their coordinates.
-/
import Canon.Lemmas.FockGoncharov.Atlas.EdgeClass
import Canon.Lemmas.FockGoncharov.Atlas.EdgeCrossing
import Canon.Lemmas.FockGoncharov.Atlas.SideTriple
import Canon.Lemmas.Surface.IdealTriangulationCount
import Canon.Lemmas.Surface.PuncturedType

/-!
# The reconstruction of a framed local system from its coordinates

The vertex functions give the triples of flags of the triangles up to `PGL_m`, and then the edge
functions give the elements that carry the flags across the sides.  So the chart is a bijection
from the isomorphism classes of generic framed local systems onto the torus, and these have no
automorphisms.

## Main statements

* `FockGoncharov.exists_hasCoordinates`: every point of the torus occurs.
* `FockGoncharov.hasCoordinates_ne_zero`, `FockGoncharov.isIsomorphic_iff_of_hasCoordinates`,
  `FockGoncharov.eq_one_of_hasCoordinates`: generic systems.
-/

open Surface Filter Topology
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}
  {L L' : FramedLocalSystem K m P}

/-- Every side is glued, as the surface has no boundary. -/
theorem exists_isMate {g : ℕ} (hM : Surface.IsOfType M g 0 0)
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) (q : F × Fin 3) :
    ∃ q', T.IsMate q q' := by
  have h := T.not_isBoundarySide_of_isOfType (hM.compl_finset_of_closed P) q.1 q.2
  by_contra hq
  refine h fun r hr => ?_
  by_contra hne
  exact hq ⟨r, fun e => hne e.symm, hr.symm⟩

/-- A path in a face and its reverse have inverse transports. -/
theorem classTransport_faceClass_symm (f : F) (x y : idealTriangle) :
    classTransport L.localSystem (T.faceClass f x y) =
      (classTransport L.localSystem (T.faceClass f y x))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← classTransport_trans, T.faceClass_trans, T.faceClass_self, classTransport_refl]

variable (T L) in
/-- The transport from the centre of a face through a side to the centre of the glued face. -/
def centreCrossing (q q' : F × Fin 3) : PGL(m, K) :=
  classTransport L.localSystem (T.faceClass q'.1 (triangleMid q'.2) triangleCentre) *
    classTransport L.localSystem (T.faceClass q.1 triangleCentre (triangleMid q.2))

/-- The transport through any point of a side is the same. -/
theorem centreCrossing_eq {f g : F} {k l : Fin 3} (hm : T.IsMate (f, k) (g, l))
    {x y : idealTriangle} (hx : (x : Fin 3 → ℝ) (k + 2) = 0) (hy : (y : Fin 3 → ℝ) (l + 2) = 0)
    (h : T.faceMap f x = T.faceMap g y) :
    classTransport L.localSystem (T.faceClass g y triangleCentre) *
      classTransport L.localSystem (T.faceClass f triangleCentre x) =
        centreCrossing T L (f, k) (g, l) := by
  have h1 := T.pathIn_mate hm (x := x) (x' := y) hx hy
    (p := T.faceMap f x) (q := T.sideMid (f, k)) rfl h rfl (T.sideMid_eq hm.1 hm.2)
  have h2 := congrArg (classTransport L.localSystem) h1
  replace h2 := ((classTransport_pathIn (L := L) (T := T) f rfl rfl).symm.trans h2).trans
    (classTransport_pathIn (L := L) (T := T) g h (T.sideMid_eq hm.1 hm.2))
  rw [centreCrossing, ← T.faceClass_trans g y (triangleMid l) triangleCentre,
    classTransport_trans, ← h2, mul_assoc, ← classTransport_trans, T.faceClass_trans]

theorem centreCrossing_inv (q q' : F × Fin 3) :
    centreCrossing T L q' q = (centreCrossing T L q q')⁻¹ := by
  rw [centreCrossing, centreCrossing, mul_inv_rev,
    classTransport_faceClass_symm q.1 (triangleMid q.2),
    classTransport_faceClass_symm q'.1 triangleCentre]

/-- The crossing carries the flags at the ends of a side to those of the glued side. -/
theorem centreCrossing_smul [T2Space M] {G : F → Fin 3 → Flag K m}
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) {f g : F} {k l : Fin 3}
    (hm : T.IsMate (f, k) (g, l)) : centreCrossing T L (f, k) (g, l) • G f k = G g (l + 1) := by
  have h := ((hG f k).move (triangleMid k)).eq_of_isMate hm ((hG g (l + 1)).move (triangleMid l))
  rw [centreCrossing, mul_smul, h, smul_smul, ← classTransport_trans, T.faceClass_trans,
    T.faceClass_self, classTransport_refl, one_smul]

/-- The crossing carries the flag at the end of a side to that at the start of the glued one. -/
theorem centreCrossing_smul_add_one [T2Space M] {G : F → Fin 3 → Flag K m}
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) {f g : F} {k l : Fin 3}
    (hm : T.IsMate (f, k) (g, l)) : centreCrossing T L (f, k) (g, l) • G f (k + 1) = G g l := by
  rw [centreCrossing_inv (g, l) (f, k), inv_smul_eq_iff]
  exact (centreCrossing_smul hG hm.symm).symm

/-- The coordinates in terms of the flags at the centres and the crossings. -/
theorem hasCoordinates_spec [T2Space M] (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
    {x : ChartIndex F E m → K} (h : HasCoordinates T σ L x) {G : F → Fin 3 → Flag K m}
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) :
    (∀ f, IsGenericTriple (G f) ∧ ∀ a, x (.inl (f, a)) = vertexCoordinate (G f) a) ∧
      ∀ e q', T.IsMate (σ e) q' → ∀ a : Finset.Ioo 0 m, x (.inr (e, a)) =
        edgeCoordinate ![sideTriple G (σ e) 0,
          (centreCrossing T L (σ e) q')⁻¹ • sideTriple G q' 2, sideTriple G (σ e) 1,
          sideTriple G (σ e) 2] a := by
  refine ⟨fun f => ?_, fun e q' hq' a => ?_⟩
  · obtain ⟨G', hG', hgen, hx⟩ := h.1 f
    obtain rfl : G' = G f := funext fun i => (hG' i).unique (hG f i)
    exact ⟨hgen, hx⟩
  obtain ⟨-, g, l, hgl, hne, H, h0, h1, h2, h3, hx⟩ := h.2 e
  obtain rfl : q' = (g, l) := hq'.unique ⟨Ne.symm hne, (hσ e).trans hgl.symm⟩
  obtain ⟨f, k, hfk⟩ : ∃ f k, σ e = (f, k) := ⟨_, _, rfl⟩
  rw [hfk] at h0 h2 h3 hq' ⊢
  set t := classTransport L.localSystem (T.faceClass f triangleCentre (triangleMid k))
  have e0 := h0.unique ((hG f k).move (triangleMid k))
  have e1 := h1.unique ((hG g (l + 2)).move (triangleMid l))
  have e2 := h2.unique ((hG f (k + 1)).move (triangleMid k))
  have e3 := h3.unique ((hG f (k + 2)).move (triangleMid k))
  rw [hx a]
  refine Eq.trans ?_ (edgeCoordinate_smul t _ _)
  congr 1
  funext i
  fin_cases i
  · simp [sideTriple, e0, t]
  · show H 1 = t • (centreCrossing T L (f, k) (g, l))⁻¹ • G g (l + 2)
    rw [e1, centreCrossing, classTransport_faceClass_symm g triangleCentre (triangleMid l),
      smul_smul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  · simp [sideTriple, e2, t]
  · simp [sideTriple, e3, t]

/-- The flags at the centres of the triangles of a system with coordinates. -/
theorem exists_centreFlags {x : ChartIndex F E m → K} (h : HasCoordinates T σ L x) :
    ∃ G : F → Fin 3 → Flag K m, ∀ f i, IsCornerFlag T L f i triangleCentre (G f i) :=
  ⟨fun f => (h.1 f).choose, fun f => (h.1 f).choose_spec.1⟩

/-- **The coordinates are not zero.** -/
theorem hasCoordinates_ne_zero [T2Space M] (hm : 0 < m) (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
    (hmate : ∀ q, ∃ q', T.IsMate q q') {x : ChartIndex F E m → K} (h : HasCoordinates T σ L x)
    (i : ChartIndex F E m) : x i ≠ 0 := by
  obtain ⟨G, hG⟩ := exists_centreFlags h
  obtain ⟨hv, he⟩ := hasCoordinates_spec hσ h hG
  rcases i with ⟨f, w⟩ | ⟨e, a⟩
  · obtain ⟨w, hw⟩ := w
    obtain ⟨hsum, hpos⟩ := Finset.mem_filter.1 hw
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hsum
    choose g hg using fun i => QuotientGroup.mk_surjective (G f i)
    have hgen := (hv f).1
    rw [(hv f).2 ⟨w, hw⟩, ← funext hg, vertexCoordinate_eq_frameVertexRatio g w hsum hpos]
    rw [← funext hg] at hgen
    have h0 := hpos 0
    have h1 := hpos 1
    have h2 := hpos 2
    have := frameVertexRatio_ne_zero ((isGenericFrames_iff g).2 hgen) (w 0 - 1) (w 1 - 1) (w 2 - 1)
      (by omega)
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega),
      Nat.sub_add_cancel (by omega)] at this
  · obtain ⟨q', hq'⟩ := hmate (σ e)
    have ha := Finset.mem_Ioo.1 a.2
    rw [he e q' hq' a]
    refine (projFrame_crossing ((hv _).1.rotate _)
      (isGenericTriple_smul ((hv q'.1).1.rotate q'.2) (centreCrossing T L (σ e) q')⁻¹) hm
      ?_ ?_).1 _ ha.1 ha.2
    · rw [inv_smul_eq_iff, add_zero]
      exact (centreCrossing_smul_add_one hG hq').symm
    · rw [inv_smul_eq_iff, add_zero]
      exact (centreCrossing_smul hG hq').symm

/-- The crossing of the chosen side is the gluing element of the edge functions. -/
theorem centreCrossing_eq_crossingElement [T2Space M] (hm : 0 < m)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) {x : ChartIndex F E m → K}
    (h : HasCoordinates T σ L x) {G : F → Fin 3 → Flag K m}
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) {e : E} {q' : F × Fin 3}
    (hq' : T.IsMate (σ e) q') {ξ : ℕ → K}
    (hξ : ∀ a (ha : a ∈ Finset.Ioo 0 m), ξ a = x (.inr (e, ⟨a, ha⟩))) :
    centreCrossing T L (σ e) q' =
      crossingElement (sideTriple G (σ e)) (sideTriple G q') ξ := by
  obtain ⟨hv, he⟩ := hasCoordinates_spec hσ h hG
  refine (eq_crossingElement (S := sideTriple G (σ e)) (S' := sideTriple G q')
    ((hv _).1.rotate _) ((hv _).1.rotate _) hm
    (A := centreCrossing T L (σ e) q') ?_ ?_).trans ?_
  · simp only [sideTriple, add_zero]
    exact centreCrossing_smul hG hq'
  · simp only [sideTriple, add_zero]
    exact centreCrossing_smul_add_one hG hq'
  · simp only [crossingElement]
    rw [crossClass_congr fun a ha ham => ?_]
    rw [hξ a (Finset.mem_Ioo.2 ⟨ha, ham⟩), he e q' hq' ⟨a, _⟩]

/-- Gluing commutes with changes of coordinates. -/
theorem crossingElement_smul {S S' : Fin 3 → Flag K m} (hS : IsGenericTriple S)
    (hS' : IsGenericTriple S') (hm : 0 < m) (b b' : PGL(m, K)) (ξ : ℕ → K) :
    crossingElement (fun i => b • S i) (fun i => b' • S' i) ξ =
      b' * crossingElement S S' ξ * b⁻¹ := by
  simp only [crossingElement]
  rw [← projFrame_smul hS b hm, ← projFrame_smul hS' b' hm]
  group

/-- **Systems with the same coordinates are isomorphic.** -/
theorem isIsomorphic_of_hasCoordinates [CompactSpace M] [T2Space M] (hm : 0 < m)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) {x : ChartIndex F E m → K}
    (h : HasCoordinates T σ L x) (h' : HasCoordinates T σ L' x) : L.IsIsomorphic L' := by
  classical
  obtain ⟨G, hG⟩ := exists_centreFlags h
  obtain ⟨G', hG'⟩ := exists_centreFlags h'
  obtain ⟨hv, -⟩ := hasCoordinates_spec hσ h hG
  obtain ⟨hv', -⟩ := hasCoordinates_spec hσ h' hG'
  choose B hB using fun f => exists_smul_eq_of_vertexCoordinate_eq (hv f).1 (hv' f).1
    fun a => ((hv f).2 a).symm.trans ((hv' f).2 a)
  -- the crossings differ by the changes of coordinates of the faces
  have hcross : ∀ q q', T.IsMate q q' →
      centreCrossing T L' q q' * B q.1 = B q'.1 * centreCrossing T L q q' := by
    have main : ∀ e q', T.IsMate (σ e) q' → centreCrossing T L' (σ e) q' * B (σ e).1 =
        B q'.1 * centreCrossing T L (σ e) q' := by
      intro e q' hq'
      let ξ : ℕ → K := fun a =>
        if ha : a ∈ Finset.Ioo 0 m then x (.inr (e, ⟨a, ha⟩)) else 1
      have hξ : ∀ a (ha : a ∈ Finset.Ioo 0 m), ξ a = x (.inr (e, ⟨a, ha⟩)) :=
        fun a ha => dif_pos ha
      have e1 : ∀ q : F × Fin 3, sideTriple G' q = fun i => B q.1 • sideTriple G q i :=
        fun q => funext fun i => (hB q.1 _).symm
      rw [centreCrossing_eq_crossingElement hm hσ h hG hq' hξ,
        centreCrossing_eq_crossingElement hm hσ h' hG' hq' hξ, e1, e1,
        crossingElement_smul ((hv _).1.rotate _) ((hv _).1.rotate _) hm, inv_mul_cancel_right]
    intro q q' hq
    rcases T.side_le_two (σ (T.side q.1 q.2)) q q' (hσ _) hq.2 with h1 | h1 | h1
    · have h2 := main (T.side q.1 q.2) q'
      rw [h1] at h2
      exact h2 hq
    · exact absurd h1 hq.1
    · have h2 := main (T.side q.1 q.2) q
      rw [h1] at h2
      have h3 := h2 hq.symm
      rw [centreCrossing_inv q q', centreCrossing_inv q q'] at h3
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq] at h3
      exact h3.symm
  -- the change of trivialisation
  let val : ∀ (f : F), idealTriangle → PGL(m, K) := fun f y =>
    classTransport L'.localSystem (T.faceClass f triangleCentre y) * B f *
      classTransport L.localSystem (T.faceClass f y triangleCentre)
  choose face pt hpt using T.exists_faceMap_eq
  have hval : ∀ f y, val (face (T.faceMap f y)) (pt (T.faceMap f y)) = val f y := by
    intro f y
    set g := face (T.faceMap f y)
    set z := pt (T.faceMap f y)
    have hz : T.faceMap g z = T.faceMap f y := hpt _
    rcases T.faceMap_eq_faceMap_iff.1 hz with ⟨hgf, hzy⟩ | ⟨k, l, hne, hs, hk, hl, -, -⟩
    · rw [hgf, hzy]
    have hm' : T.IsMate (g, k) (f, l) := ⟨hne, hs⟩
    have e1 := hcross _ _ hm'
    rw [← centreCrossing_eq hm' hk hl hz, ← centreCrossing_eq hm' hk hl hz] at e1
    simp only [val, classTransport_faceClass_symm g z triangleCentre,
      classTransport_faceClass_symm f triangleCentre y]
    simp only at e1
    calc classTransport L'.localSystem (T.faceClass g triangleCentre z) * B g *
          (classTransport L.localSystem (T.faceClass g triangleCentre z))⁻¹
        = (classTransport L'.localSystem (T.faceClass f y triangleCentre))⁻¹ *
          (classTransport L'.localSystem (T.faceClass f y triangleCentre) *
            classTransport L'.localSystem (T.faceClass g triangleCentre z) * B g) *
          (classTransport L.localSystem (T.faceClass g triangleCentre z))⁻¹ := by group
      _ = _ := by rw [e1]; group
  refine ⟨fun z => val (face z) (pt z),
    isIsomorphism_of_faces (T := T) _ (fun f y z => ?_) fun f i => ?_⟩
  · simp only [hval, val]
    rw [← T.faceClass_trans f y triangleCentre z, classTransport_trans, classTransport_trans,
      classTransport_faceClass_symm (L := L') f y triangleCentre,
      classTransport_faceClass_symm (L := L) f triangleCentre z]
    group
  · refine ⟨G f i, hG f i, ?_⟩
    simp only [hval, val, T.faceClass_self, classTransport_refl, one_mul, mul_one, hB]
    exact hG' f i

/-- **Isomorphic systems have the same coordinates, and only they.** -/
theorem isIsomorphic_iff_of_hasCoordinates [CompactSpace M] [T2Space M] (hm : 0 < m)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) {x x' : ChartIndex F E m → K}
    (h : HasCoordinates T σ L x) (h' : HasCoordinates T σ L' x') :
    L.IsIsomorphic L' ↔ x = x' := by
  refine ⟨fun ⟨η, hη⟩ => ?_, fun hx => isIsomorphic_of_hasCoordinates hm hσ h (hx ▸ h')⟩
  funext i
  rcases i with ⟨f, a⟩ | ⟨e, a⟩
  · obtain ⟨G, hG, -, hx⟩ := h.1 f
    obtain ⟨G', hG', -, hx'⟩ := h'.1 f
    rw [hx, hx', show G' = fun i => η (T.faceMap f triangleCentre) • G i from
      funext fun i => (hG' i).unique ((hG i).map hη), vertexCoordinate_smul]
  · obtain ⟨-, g, l, hgl, hne, H, h0, h1, h2, h3, hx⟩ := h.2 e
    obtain ⟨-, g', l', hgl', hne', H', h0', h1', h2', h3', hx'⟩ := h'.2 e
    have hm1 : T.IsMate (σ e) (g, l) := ⟨Ne.symm hne, (hσ e).trans hgl.symm⟩
    obtain ⟨rfl, rfl⟩ : g = g' ∧ l = l' :=
      Prod.ext_iff.1 (hm1.unique ⟨Ne.symm hne', (hσ e).trans hgl'.symm⟩)
    have hp : T.faceMap g (triangleMid l) = T.faceMap (σ e).1 (triangleMid (σ e).2) :=
      (T.sideMid_eq hm1.1 hm1.2).symm
    rw [hx, hx', show H' = fun i => η (T.faceMap (σ e).1 (triangleMid (σ e).2)) • H i from ?_,
      edgeCoordinate_smul]
    funext i
    fin_cases i
    · exact h0'.unique (h0.map hη)
    · have e1 := h1'.unique (h1.map hη)
      rw [hp] at e1
      exact e1
    · exact h2'.unique (h2.map hη)
    · exact h3'.unique (h3.map hη)

/-- **A generic system has no automorphisms.** -/
theorem eq_one_of_hasCoordinates [T2Space M] (hm : 0 < m) {x : ChartIndex F E m → K}
    (h : HasCoordinates T σ L x) {η : ↥((P : Set M)ᶜ) → PGL(m, K)} (hη : L.IsIsomorphism L η) :
    η = 1 := by
  funext z
  obtain ⟨f, y, rfl⟩ := T.exists_faceMap_eq z
  obtain ⟨G, hG, hgen, -⟩ := h.1 f
  have hc : η (T.faceMap f triangleCentre) = 1 := by
    have e := projFrame_smul hgen (η (T.faceMap f triangleCentre)) hm
    rw [show (fun i => η (T.faceMap f triangleCentre) • G i) = G from
      funext fun i => ((hG i).map hη).unique (hG i)] at e
    exact mul_eq_left.1 e
  have e := hη.1 _ _ ((trianglePath triangleCentre y).map (T.faceC f).continuous)
  erw [hc] at e
  rw [inv_one, mul_one] at e
  exact mul_eq_right.1 e.symm

open Classical in
/-- The edge values of a point of the torus, one outside their range. -/
def edgeValues (x : ChartIndex F E m → K) (e : E) (a : ℕ) : K :=
  if ha : a ∈ Finset.Ioo 0 m then x (.inr (e, ⟨a, ha⟩)) else 1

theorem edgeValues_ne_zero {x : ChartIndex F E m → K} (hx : ∀ i, x i ≠ 0) (e : E) (a : ℕ) :
    edgeValues x e a ≠ 0 := by
  rw [edgeValues]
  split_ifs
  exacts [hx _, one_ne_zero]

/-- **Every point of the torus occurs on given triples of flags**, with the transport of the gauge
of the gluing elements and a framing that is flat near the corners. -/
theorem exists_hasCoordinates_of_flags [CompactSpace M] [T2Space M] (hm : 0 < m)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) {mate : F × Fin 3 → F × Fin 3}
    (hmate : ∀ q, T.IsMate q (mate q)) {x : ChartIndex F E m → K} (hx : ∀ i, x i ≠ 0)
    {G : F → Fin 3 → Flag K m} (hgen : ∀ f, IsGenericTriple (G f))
    (hG : ∀ f a, vertexCoordinate (G f) (Subtype.val a) = x (.inl (f, a))) :
    ∃ L : FramedLocalSystem K m P, HasCoordinates T σ L x ∧ (∀ f y z,
      classTransport L.localSystem (T.faceClass f y z) =
        (T.edgeGauge σ (fun e => crossingElement (sideTriple G (σ e))
            (sideTriple G (mate (σ e))) (edgeValues x e)) 1 (fun _ _ => 1) f z)⁻¹ *
          T.edgeGauge σ (fun e => crossingElement (sideTriple G (σ e))
            (sideTriple G (mate (σ e))) (edgeValues x e)) 1 (fun _ _ => 1) f y) ∧
      (∀ p z, L.flag p z =
        vertexFlag T (T.edgeGauge σ (fun e => crossingElement (sideTriple G (σ e))
          (sideTriple G (mate (σ e))) (edgeValues x e)) 1 fun _ _ => 1) G z) ∧
      ∀ (p : P) (a b : ↥((P : Set M)ᶜ)) (γ : Path a b), (∀ t, γ t ∈ cornerRegion T) →
        L.flag p b = transport L.localSystem γ • L.flag p a := by
  classical
  let ξ : E → ℕ → K := edgeValues x
  have hξ : ∀ e a, 0 < a → a < m → ξ e a ≠ 0 := fun e a _ _ => edgeValues_ne_zero hx e a
  let J : E → PGL(m, K) := fun e =>
    crossingElement (sideTriple G (σ e)) (sideTriple G (mate (σ e))) (ξ e)
  have hJ := fun e => crossingElement_spec ((hgen (σ e).1).rotate (σ e).2)
    ((hgen (mate (σ e)).1).rotate (mate (σ e)).2) hm (hξ e)
  have hGlue : IsGluedFlags T (T.edgeCrossing σ J) G :=
    isGluedFlags_edgeCrossing hσ fun e g l hq => by
      have hs := hJ e
      simp only [J, ← hq.unique (hmate (σ e)), add_zero] at hs ⊢
      exact ⟨hs.1, hs.2.1⟩
  have hη : T.IsGauge (T.edgeCrossing σ J) (T.edgeGauge σ J 1 fun _ _ => 1) :=
    IdealTriangulation.isGauge_edgeGauge hσ IdealTriangulation.isGauge_one
  have hc : ∀ f, T.edgeGauge σ J 1 (fun _ _ => 1) f triangleCentre = 1 := fun f =>
    IdealTriangulation.edgeGauge_of_pos fun i => by norm_num [triangleCentre]
  have hcorner := isCornerFlag_gluedSystem hη hGlue hσ
  refine ⟨gluedSystem hη hGlue hσ, ⟨fun f => ⟨G f, fun i => ?_, hgen f, fun a => (hG f a).symm⟩,
    fun e => ?_⟩, classTransport_gluedSystem hη hGlue hσ, fun _ _ => rfl,
    fun _ _ _ γ hγ => vertexFlag_flat hη hGlue hσ γ hγ⟩
  · simpa [hc] using hcorner f i triangleCentre
  obtain ⟨g, l, hgl⟩ : ∃ g l, mate (σ e) = (g, l) := ⟨_, _, rfl⟩
  have hm1 : T.IsMate (σ e) (g, l) := hgl ▸ hmate (σ e)
  have hbase : σ e = σ (T.side (σ e).1 (σ e).2) := by rw [hσ]
  have hne : (g, l) ≠ σ (T.side g l) := fun h => hm1.1 (by
    rw [h, ← hm1.2, hσ])
  have h1 : T.edgeGauge σ J 1 (fun _ _ => 1) (σ e).1 (triangleMid (σ e).2) = 1 :=
    IdealTriangulation.edgeGauge_of_eq (sideAt_add_two _ _) hbase
  have h2 : T.edgeGauge σ J 1 (fun _ _ => 1) g (triangleMid l) = J e := by
    rw [IdealTriangulation.edgeGauge_of_ne (sideAt_add_two _ _) hne, ← hm1.2, hσ]
    simp
  refine ⟨hσ e, g, l, hm1.2.symm.trans (hσ e), fun h => hm1.1 h.symm,
    ![sideTriple G (σ e) 0, (J e)⁻¹ • sideTriple G (g, l) 2, sideTriple G (σ e) 1,
      sideTriple G (σ e) 2], ?_, ?_, ?_, ?_, fun a => ?_⟩
  · simpa [sideTriple, h1] using hcorner (σ e).1 (σ e).2 (triangleMid (σ e).2)
  · simpa [sideTriple, h2] using hcorner g (l + 2) (triangleMid l)
  · simpa [sideTriple, h1] using hcorner (σ e).1 ((σ e).2 + 1) (triangleMid (σ e).2)
  · simpa [sideTriple, h1] using hcorner (σ e).1 ((σ e).2 + 2) (triangleMid (σ e).2)
  · have ha := Finset.mem_Ioo.1 a.2
    have := (hJ e).2.2 a ha.1 ha.2
    rw [hgl] at this
    simp only [J, ξ, edgeValues, dif_pos a.2, hgl, sideTriple] at this ⊢
    exact this.symm

/-- **Every point of the torus occurs.** -/
theorem exists_hasCoordinates [CompactSpace M] [T2Space M] (hm : 0 < m)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (hmate : ∀ q, ∃ q', T.IsMate q q')
    {x : ChartIndex F E m → K} (hx : ∀ i, x i ≠ 0) :
    ∃ L : FramedLocalSystem K m P, HasCoordinates T σ L x := by
  choose mate hmate using hmate
  choose G hgen hG using fun f =>
    exists_vertexCoordinate_eq (fun a => x (.inl (f, a))) fun a => hx _
  obtain ⟨L, hL, -⟩ := exists_hasCoordinates_of_flags hm hσ hmate hx hgen hG
  exact ⟨L, hL⟩

end FockGoncharov
