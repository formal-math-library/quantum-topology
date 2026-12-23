/-
A realisation of a piece between two product foams.
-/
import Canon.Lemmas.FloerLinks.FlatMap.ProductPiece
import Canon.Lemmas.FloerLinks.Reidemeister.StackedPieces
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Frame

/-!
# Realisations with collars of fixed heights

Between two product foams a realisation of a piece keeps its map, its collars have fixed heights
and next to each the middles of the segments, and what it has in the disc depends only on the piece
and on the segments of the two webs there.

## Main definitions

* `FloerLinks.TangleMaps.sandwichFoam`, `FloerLinks.TangleMaps.sandwichTerm`: foam and piece.

## Main results

* `FloerLinks.TangleMaps.isRealizedBy_sandwich`: the foam realises the piece.
* `FloerLinks.TangleMaps.wallFrame_sandwich`, `FloerLinks.TangleMaps.sandwich_middle`: its
  collars.
* `FloerLinks.TangleMaps.sandwichTerm_congr`: the piece depends only on the segments inside.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set

namespace FloerLinks.TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Γ Γ' Γ'' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- What a product foam has in the set, as a piece without dots. -/
def productTerm (N : ℕ) (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) : LocalTerm N :=
  (1, localPieces U (productFoam Γ), [])

/-- The piece between those of two product foams. -/
def sandwichTerm (U : Set (ℝ × ℝ)) (Γ Γ' : PlaneWeb) (T : LocalTerm N) : LocalTerm N :=
  stackTerm (productTerm N U Γ) (stackTerm T (productTerm N U Γ'))

/-- A foam between two product foams. -/
def sandwichFoam (W : FoamBetween Γ Γ') : FoamBetween Γ Γ' :=
  (productFoam Γ).stack (W.stack (productFoam Γ'))

/-- The coefficient is kept. -/
theorem sandwichTerm_coeff (T : LocalTerm N) :
    (sandwichTerm U Γ Γ' T).coeff = T.coeff := by
  show (1 : SymPoly N ℤ) * (T.coeff * 1) = T.coeff
  rw [one_mul, mul_one]

/-- **It depends only on the segments inside.** -/
theorem sandwichTerm_congr (hΓ : IsClearOutside U Γ) (hΔ : IsClearOutside U Δ)
    (hΓ' : IsClearOutside U Γ') (hΔ' : IsClearOutside U Δ')
    (h : innerSegments U Γ = innerSegments U Δ) (h' : innerSegments U Γ' = innerSegments U Δ')
    (T : LocalTerm N) : sandwichTerm U Γ Γ' T = sandwichTerm U Δ Δ' T := by
  simp only [sandwichTerm, productTerm, localPieces_productFoam_congr hΓ hΔ h,
    localPieces_productFoam_congr hΓ' hΔ' h']

/-- **A realised piece under a foam that is walls outside.**  The upper web may have points on the
rim that the lower has not. -/
theorem isRealizedBy_stack_walls (hU : Convex ℝ U) {T : LocalTerm N} {W : FoamBetween Γ Γ'}
    {G : FoamBetween Γ' Γ''} (hT : T.IsRealizedBy U W) (hTd : HasInnerDots T)
    (hG : IsWallsOutside U G) (hone : IsUndecorated G)
    (hsame : outerSegments U Γ = outerSegments U Γ') :
    (stackTerm T ((1, localPieces U G, []) : LocalTerm N)).IsRealizedBy U (W.stack G) := by
  obtain ⟨hTp, hTw, hTc, hTi, hTdots⟩ := hT
  have hW' : LocalTerm.IsRealizedBy ((T.coeff, localPieces univ W, T.dots) : LocalTerm N) univ W :=
    ⟨rfl, fun t ht => absurd trivial ht.choose_spec, fun x hx => absurd trivial hx.1.2,
      fun d _ => by simp, hTdots⟩
  have hG' : LocalTerm.IsRealizedBy ((1, localPieces univ G, []) : LocalTerm N) univ G :=
    isRealizedBy_of_localPieces _ rfl rfl
      ⟨fun t ht => absurd trivial ht.choose_spec, fun x hx => absurd trivial hx.1.2⟩ hone
  have hd := isRealizedBy_stack hW' hG' hTd (fun _ h => absurd h (by simp [LocalTerm.dots]))
    (by simp) (by simp)
  have hull : ∀ (f : Space →ᵃ[ℝ] Space) (v : Fin 3 → Space),
      convexHull ℝ (range fun k => f (v k)) = f '' convexHull ℝ (range v) := fun f v => by
    rw [AffineMap.image_convexHull, ← range_comp]; rfl
  refine ⟨?_, fun t ht => ?_, fun x hx => ?_, fun d hdd => ?_, hd.2.2.2.2⟩
  · show _ = localPieces U (W.stack G)
    rw [localPieces_stack]
    exact congrArg (fun A => _ '' A ∪ _) hTp
  · change Fin (W.numTriangles + G.numTriangles) at t
    change ∃ i, (W.stackVertex G t i).1 ∉ U at ht
    show convexHull ℝ (range (W.stackVertex G t)) ⊆ _
    induction t using Fin.addCases with
    | left u =>
      rw [W.stackVertex_castAdd G u] at ht ⊢
      simp only [← lowerHalfMap_apply]
      rw [hull]
      rintro _ ⟨y, hy, rfl⟩
      rw [lowerHalfMap_apply]
      obtain ⟨h₁, h₂⟩ := hTw u ht hy
      exact ⟨h₁, by show 0 ≤ y.2 / 2; linarith [h₂.1], by show y.2 / 2 ≤ 1; linarith [h₂.2]⟩
    | right u =>
      rw [W.stackVertex_natAdd G u] at ht ⊢
      simp only [← upperHalfMap_apply]
      rw [hull]
      rintro _ ⟨y, hy, rfl⟩
      rw [upperHalfMap_apply]
      obtain ⟨⟨h₁, h₁'⟩, h₂⟩ := hG.subset_walls u ht hy
      rw [← hsame] at h₁
      obtain ⟨_, ⟨e, -, rfl⟩, he⟩ := mem_iUnion₂.1 h₁
      exact ⟨⟨mem_iUnion.2 ⟨e, he⟩, h₁'⟩, by show 0 ≤ (y.2 + 1) / 2; linarith [h₂.1],
        by show (y.2 + 1) / 2 ≤ 1; linarith [h₂.2]⟩
  · obtain ⟨hx₁, hz⟩ := hx
    by_cases hlow : x.2 ≤ 1 / 2
    · obtain ⟨u, hu⟩ := mem_iUnion.1 (hTc (show (x.1, 2 * x.2) ∈ _ from
        ⟨hx₁, by show 0 ≤ 2 * x.2; linarith [hz.1], by show 2 * x.2 ≤ 1; linarith⟩))
      refine mem_iUnion.2 ⟨Fin.castAdd G.numTriangles u, ?_⟩
      show x ∈ convexHull ℝ (range (W.stackVertex G _))
      rw [W.stackVertex_castAdd G u]
      simp only [← lowerHalfMap_apply]
      rw [hull]
      exact ⟨_, hu, by simp [lowerHalfMap_apply, lowerHalf]⟩
    · obtain ⟨u, hu⟩ := mem_iUnion.1 (hG.walls_subset (show (x.1, 2 * x.2 - 1) ∈ _ from
        ⟨mem_support_sdiff hU hsame hx₁, by show 0 ≤ 2 * x.2 - 1; linarith,
          by show 2 * x.2 - 1 ≤ 1; linarith [hz.2]⟩))
      refine mem_iUnion.2 ⟨Fin.natAdd W.numTriangles u, ?_⟩
      show x ∈ convexHull ℝ (range (W.stackVertex G _))
      rw [W.stackVertex_natAdd G u]
      simp only [← upperHalfMap_apply]
      rw [hull]
      exact ⟨_, hu, by simp [upperHalfMap_apply, upperHalf]⟩
  · rcases List.mem_append.1 hdd with h | h <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    · exact hTi a ha
    · simp [LocalTerm.dots] at ha

/-- A product foam is its piece and walls. -/
theorem isRealizedBy_productTerm (hU : Convex ℝ U) (hΓ : IsClearOutside U Γ) :
    (productTerm N U Γ).IsRealizedBy U (productFoam Γ) :=
  isRealizedBy_of_localPieces _ rfl rfl (isWallsOutside_productFoam hU hΓ)
    (isUndecorated_productFoam Γ)

/-- **The sandwich realises the piece between those of the product foams.** -/
theorem isRealizedBy_sandwich (hU : Convex ℝ U) (hΓ : IsClearOutside U Γ)
    (hΓ' : IsClearOutside U Γ') (hsame : outerSegments U Γ = outerSegments U Γ')
    {T : LocalTerm N} {W : FoamBetween Γ Γ'} (hT : T.IsRealizedBy U W) (hTd : HasInnerDots T) :
    (sandwichTerm U Γ Γ' T).IsRealizedBy U (sandwichFoam W) := by
  have hprod : ∀ Δ, HasInnerDots (productTerm N U Δ) := fun Δ d hd => by
    simp [productTerm, LocalTerm.dots] at hd
  exact isRealizedBy_stack (isRealizedBy_productTerm hU hΓ)
    (isRealizedBy_stack_walls hU hT hTd (isWallsOutside_productFoam hU hΓ')
      (isUndecorated_productFoam Γ') hsame)
    (hprod Γ) (hTd.stackTerm (hprod Γ')) subset_rfl sdiff_subset

/-- **The map is kept.** -/
theorem foamMap_sandwich (W : FoamBetween Γ Γ') :
    StateSpace.foamMap N ℤ (sandwichFoam W) = StateSpace.foamMap N ℤ W := by
  rw [sandwichFoam, foamMap_stack, foamMap_stack, foamMap_productFoam, foamMap_productFoam,
    LinearMap.id_comp, LinearMap.comp_id]

/-- A stack has the collar below of its lower foam, squeezed. -/
theorem hasLowerCollar_stack (F : FoamBetween Γ Γ') (G : FoamBetween Γ' Γ'') {ε : ℝ}
    (h : F.toFoam.HasLowerCollar Γ ε) : (F.stack G).toFoam.HasLowerCollar Γ (ε / 2) := by
  obtain ⟨fan, hfan, hfan'⟩ := h
  refine ⟨fun x => Fin.castAdd G.numTriangles (fan x), fun e j => ?_, fun t k hk => ?_⟩
  · obtain ⟨ht, r, hr⟩ := hfan e j
    refine ⟨(stackLabel_left F G _).trans ht, r, fun k => ?_⟩
    show F.stackVertex G _ _ = _
    rw [F.stackVertex_castAdd]
    simp only [hr]
    have h := collarFan_map (fun x => x / 2) (fun x y => by ring) (Γ.head e)
      (Γ.tail e) 0 ε j k
    simpa [lowerHalf] using h
  · change Fin (F.numTriangles + G.numTriangles) at t
    change (F.stackVertex G t k).2 = 0 at hk
    induction t using Fin.addCases with
    | left t =>
      obtain ⟨x, rfl⟩ := hfan' t k (by simpa [F.stackVertex_castAdd, lowerHalf] using hk)
      exact ⟨x, rfl⟩
    | right t =>
      have h := G.height_mem t k
      simp only [F.stackVertex_natAdd, upperHalf, mem_Icc] at h hk
      linarith [h.1]

/-- A stack has the collar above of its upper foam, squeezed. -/
theorem hasUpperCollar_stack (F : FoamBetween Γ Γ') (G : FoamBetween Γ' Γ'') {ε : ℝ}
    (h : G.toFoam.HasUpperCollar Γ'' ε) : (F.stack G).toFoam.HasUpperCollar Γ'' (ε / 2) := by
  obtain ⟨fan, hfan, hfan'⟩ := h
  refine ⟨fun x => Fin.natAdd F.numTriangles (fan x), fun e j => ?_, fun t k hk => ?_⟩
  · obtain ⟨ht, r, hr⟩ := hfan e j
    refine ⟨(stackLabel_right F G _).trans ht, r, fun k => ?_⟩
    show F.stackVertex G _ _ = _
    rw [F.stackVertex_natAdd]
    simp only [hr]
    have h := collarFan_map (fun x => (x + 1) / 2) (fun x y => by ring) (Γ''.tail e)
      (Γ''.head e) 1 (1 - ε) j k
    simp only [show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
      show ((1 : ℝ) - ε + 1) / 2 = 1 - ε / 2 by ring] at h
    exact h
  · change Fin (F.numTriangles + G.numTriangles) at t
    change (F.stackVertex G t k).2 = 1 at hk
    induction t using Fin.addCases with
    | right t =>
      obtain ⟨x, rfl⟩ := hfan' t k (by
        simp only [F.stackVertex_natAdd, upperHalf] at hk; linarith)
      exact ⟨x, rfl⟩
    | left t =>
      have h := F.height_mem t k
      simp only [F.stackVertex_castAdd, lowerHalf, mem_Icc] at h hk
      linarith [h.2]

/-- The straight product foam has collars of height a third. -/
theorem collars_downFoam (Γ : PlaneWeb) :
    (IsSubdivision.refl Γ).downFoam.toFoam.HasLowerCollar Γ (1 / 3) ∧
      (IsSubdivision.refl Γ).downFoam.toFoam.HasUpperCollar Γ (1 / 3) := by
  refine ⟨⟨subdivisionLowerFan Γ Γ, fun e j => ⟨by
      show subdivisionLabel Γ Γ (subdivisionCell Γ Γ _) = _
      simp [subdivisionLabel], 0, fun k => by
      show subdivisionVertex Γ Γ id false (subdivisionLowerFan Γ Γ (e, j)) (k + 0) = _
      rw [subdivisionLowerFan, subdivisionVertex_lower, add_zero]
      norm_num [fanStart, fanFinish, subdivisionLevel]⟩,
    fun t k hk => (exists_fan_of_level (rev := false) (l := 0) (k := k) (hk.trans
      (by norm_num [subdivisionLevel]))).1 rfl⟩,
    ⟨subdivisionUpperFan Γ Γ, fun e j => ⟨by
      show subdivisionLabel Γ Γ (subdivisionCell Γ Γ _) = _
      simp [subdivisionLabel], 0, fun k => by
      show subdivisionVertex Γ Γ id false (subdivisionUpperFan Γ Γ (e, j)) (k + 0) = _
      rw [subdivisionUpperFan, subdivisionVertex_upper, add_zero]
      norm_num [fanStart, fanFinish, subdivisionLevel]⟩,
    fun t k hk => (exists_fan_of_level (rev := false) (l := 3) (k := k) (hk.trans
      (by norm_num [subdivisionLevel]))).2 rfl⟩⟩

/-- A triangle of a product foam over both ends of a segment reaches over its middle. -/
theorem productFoam_middle {t : Fin (productFoam Γ).numTriangles} {e : Fin Γ.numEdges}
    (ha : ∃ i, ((productFoam Γ).vertex t i).1 = Γ.tail e)
    (hb : ∃ i, ((productFoam Γ).vertex t i).1 = Γ.head e) :
    ∃ k, ((productFoam Γ).vertex t k).1 = Γ.segmentMiddle e := by
  obtain ⟨u, hu⟩ : ∃ u : SubdivisionCell Γ Γ, ∀ k, ((productFoam Γ).vertex t k).1 =
      ((IsSubdivision.refl Γ).downFoam.vertex (subdivisionCell Γ Γ u) k).1 := by
    set T := (IsSubdivision.refl Γ).downFoam
    change Fin (T.numTriangles + T.numTriangles) at t
    induction t using Fin.addCases with
    | left v =>
      obtain ⟨u, hu⟩ := (subdivisionCell Γ Γ).surjective v
      have key : ∀ k, (T.stackVertex T (Fin.castAdd T.numTriangles v) k).1 = (T.vertex v k).1 :=
        fun k => (congrArg Prod.fst (congrFun (T.stackVertex_castAdd T v) k)).trans rfl
      exact ⟨u, fun k => (key k).trans (by rw [hu])⟩
    | right v =>
      obtain ⟨u, hu⟩ := (subdivisionCell Γ Γ).surjective v
      have key : ∀ k, (T.stackVertex T (Fin.natAdd T.numTriangles v) k).1 = (T.vertex v k).1 :=
        fun k => (congrArg Prod.fst (congrFun (T.stackVertex_natAdd T v) k)).trans rfl
      exact ⟨u, fun k => (key k).trans (by rw [hu])⟩
  obtain ⟨hseg, hmid, -⟩ := downFoam_vertex_cases u
  obtain rfl : cellEdge u = e := by
    by_contra hne
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    have h₁ : Γ.tail e ∈ segment ℝ (Γ.tail (cellEdge u)) (Γ.head (cellEdge u)) :=
      hi ▸ (hu i).symm ▸ hseg i
    have h₂ : Γ.head e ∈ segment ℝ (Γ.tail (cellEdge u)) (Γ.head (cellEdge u)) :=
      hj ▸ (hu j).symm ▸ hseg j
    have hends : (Γ.tail e = Γ.tail (cellEdge u) ∨ Γ.tail e = Γ.head (cellEdge u)) ∧
        (Γ.head e = Γ.tail (cellEdge u) ∨ Γ.head e = Γ.head (cellEdge u)) :=
      ⟨(Γ.meet e (cellEdge u) (Ne.symm hne) ⟨left_mem_segment ℝ _ _, h₁⟩).2,
        (Γ.meet e (cellEdge u) (Ne.symm hne) ⟨right_mem_segment ℝ _ _, h₂⟩).2⟩
    rcases hends with ⟨p | p, q | q⟩
    · exact Γ.tail_ne_head e (p.trans q.symm)
    · exact hne (Γ.eq_of_ends (by rw [← p, ← q]))
    · exact hne (Γ.eq_of_ends (by rw [← p, ← q]; exact Sym2.eq_swap))
    · exact Γ.tail_ne_head e (p.trans q.symm)
  exact ⟨2, by rw [hu, hmid]; simp [PlaneWeb.segmentMiddle]⟩

/-- **Next to each collar over a segment that leaves the set is the middle of the segment.** -/
theorem sandwich_middle (W : FoamBetween Γ Γ') (hsame : outerSegments U Γ = outerSegments U Γ')
    {e : Fin Γ.numEdges} (he : Γ.tail e ∉ U ∨ Γ.head e ∉ U) {z : ℝ}
    (hz : z = 1 / 12 ∨ z = 1 - 1 / 24) {t : Fin (sandwichFoam W).numTriangles}
    (ha : (Γ.tail e, z) ∈ range ((sandwichFoam W).vertex t))
    (hb : (Γ.head e, z) ∈ range ((sandwichFoam W).vertex t)) :
    ∃ k, ((sandwichFoam W).vertex t k).1 = Γ.segmentMiddle e := by
  set P := productFoam Γ
  set Q := productFoam Γ'
  change Fin (P.numTriangles + (W.stack Q).numTriangles) at t
  change ∃ k, (P.stackVertex (W.stack Q) t k).1 = _
  change _ ∈ range (P.stackVertex (W.stack Q) t) at ha hb
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  induction t using Fin.addCases with
  | left u =>
    rw [P.stackVertex_castAdd] at hi hj
    obtain ⟨k, hk⟩ := productFoam_middle (t := u) ⟨i, congrArg Prod.fst hi⟩
      ⟨j, congrArg Prod.fst hj⟩
    exact ⟨k, by rw [P.stackVertex_castAdd]; exact hk⟩
  | right u =>
    rw [P.stackVertex_natAdd] at hi hj
    change Fin (W.numTriangles + Q.numTriangles) at u
    induction u using Fin.addCases with
    | left v =>
      exfalso
      have hv : ((W.stack Q).vertex (Fin.castAdd Q.numTriangles v) i).2 =
          (W.vertex v i).2 / 2 := congrArg Prod.snd (congrFun (W.stackVertex_castAdd Q v) i)
      have h₂ : (((W.stack Q).vertex (Fin.castAdd Q.numTriangles v) i).2 + 1) / 2 = z :=
        congrArg Prod.snd hi
      obtain ⟨h0, h1⟩ := W.height_mem v i
      rcases hz with rfl | rfl <;> linarith
    | right v =>
      have hv : ∀ k, ((W.stack Q).vertex (Fin.natAdd W.numTriangles v) k).1 = (Q.vertex v k).1 :=
        fun k => (congrArg Prod.fst (congrFun (W.stackVertex_natAdd Q v) k)).trans rfl
      obtain ⟨e', -, he'⟩ : (Γ.tail e, Γ.head e) ∈ outerSegments U Γ' :=
        hsame ▸ ⟨e, he, rfl⟩
      obtain ⟨t₁, t₂⟩ := Prod.mk.inj he'
      obtain ⟨k, hk⟩ := productFoam_middle (t := v) (e := e')
        ⟨i, (hv i).symm.trans ((congrArg Prod.fst hi).trans t₁)⟩
        ⟨j, (hv j).symm.trans ((congrArg Prod.fst hj).trans t₂)⟩
      refine ⟨k, (congrArg Prod.fst (congrFun (P.stackVertex_natAdd (W.stack Q) _) k)).trans
        ((hv k).trans (hk.trans ?_))⟩
      rw [PlaneWeb.segmentMiddle, PlaneWeb.segmentMiddle, t₁, t₂]

/-- **The sandwich is framed**: its collars have the heights a twelfth and a twenty-fourth. -/
theorem wallFrame_sandwich (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hΓ : OneLine.IsArcEnd U Γ) (hΓ' : OneLine.IsArcEnd U Γ')
    (hsame : outerSegments U Γ = outerSegments U Γ') {T : LocalTerm N} {W : FoamBetween Γ Γ'}
    (hT : T.IsRealizedBy U (sandwichFoam W)) :
    WallFrame U (sandwichFoam W) (1 / 12) (1 / 24) where
  strict := hU
  walls := ⟨hU.convex, hUc, hT.2.1, hT.2.2.1⟩
  rim := hΓ
  rimTop := hΓ'
  outer := hsame
  pos := by norm_num
  posTop := by norm_num
  room := by norm_num
  lower := by
    have h := hasLowerCollar_stack _ (W.stack (productFoam Γ'))
      (hasLowerCollar_stack _ (IsSubdivision.refl Γ).downFoam (collars_downFoam Γ).1)
    rw [show (1 : ℝ) / 3 / 2 / 2 = 1 / 12 by norm_num] at h
    exact h
  upper := by
    have h := hasUpperCollar_stack (productFoam Γ) _ (hasUpperCollar_stack W (productFoam Γ')
      (hasUpperCollar_stack (IsSubdivision.refl Γ').downFoam _ (collars_downFoam Γ').2))
    rw [show (1 : ℝ) / 3 / 2 / 2 / 2 = 1 / 24 by norm_num] at h
    exact h

end FloerLinks.TangleMaps

end
