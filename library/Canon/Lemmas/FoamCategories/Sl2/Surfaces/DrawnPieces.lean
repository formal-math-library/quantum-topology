/-
The surfaces of composites of sl2 foams as pieces in a disc.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Sandwich
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.DottedWalls
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Exchange
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.LadderDiscs

/-!
# The surfaces of composites as pieces in a disc

The surface of a composite of elementary foams is made of membranes and dots in the ladder.  So in a
disc round the ladder it is a piece of foam, outside it is walls, and the piece is the same whatever
the webs are outside.

* `FoamCat.Sl2.IsMembrane.exists_copy`: a membrane in another surrounding.
* `FoamCat.Sl2.IsCopy`: a continuation that is a piece in the disc.
* `FoamCat.Sl2.Draws.exists_piece`: the surface of a composite is a piece.
-/

open GlFoam GlFoam.Brick GlFoam.FoamBetween FloerLinks FloerLinks.TangleMaps
open PresentedBicategory
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m L a : ℕ} {ℓ : Labels m} {U : Set (ℝ × ℝ)} {H₀ H H' G₀ G : ℤ × ℤ →₀ ℤ} {r : Step m}
  {k : ℕ} {Q R : LocalTerm 2} {T : Continuation G₀ G}

/-- The centre of a brick with its corners in a convex set. -/
theorem hexCentre_mem (hU : Convex ℝ U) {p : ℤ × ℤ} (hp : ∀ k, hexPoint p k ∈ U) :
    hexCentre p ∈ U := by
  have h := hU (hp 2) (hp 5) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  refine Prod.ext ?_ ?_ <;> simp [hexCentre, hexPoint, hexCorner, point] <;> ring

/-- **Membranes.**  What a membrane has in the disc depends only on the ladder. -/
theorem IsMembrane.exists_copy {S : FoamBetween (web H) (web H')} (hS : IsMembrane S)
    (hU : IsLadderDisc m L a U) (r : Step m) (hk : k + 1 < L)
    (hbrick : ∀ p d, H' = H + single p d → p = (((r.2 : ℕ) : ℤ) + 1, (k : ℤ) + 1)) :
    ∃ d : ℤ, H' = H + single (((r.2 : ℕ) : ℤ) + 1, (k : ℤ) + 1) d ∧
      ∀ {G : ℤ × ℤ →₀ ℤ}, SameRows m L a H G →
        ∃ S' : FoamBetween (web G) (web (G + single (((r.2 : ℕ) : ℤ) + 1, (k : ℤ) + 1) d)),
          IsMembrane S' ∧ localPieces U S' = localPieces U S ∧ IsWallsOutside U S' ∧
            IsUndecorated S' := by
  have hr := r.2.2
  have hp : ∀ i, hexPoint (((r.2 : ℕ) : ℤ) + 1, (k : ℤ) + 1) i ∈ U := fun i => by
    fin_cases i <;> apply hU.point_mem <;> omega
  have key : ∀ {d : ℤ} {n : ℕ} {P : Fin 6 → ℝ × ℝ} (h : IsPolygonStep (web H)
      (web (H + single (((r.2 : ℕ) : ℤ) + 1, (k : ℤ) + 1) d)) n P
        (hexCentre (((r.2 : ℕ) : ℤ) + 1, (k : ℤ) + 1))) {G : ℤ × ℤ →₀ ℤ}
      (h' : IsPolygonStep (web G) (web (G + single (((r.2 : ℕ) : ℤ) + 1, (k : ℤ) + 1) d)) n P
        (hexCentre (((r.2 : ℕ) : ℤ) + 1, (k : ℤ) + 1))), (∀ i, P i ∈ U) → SameRows m L a H G →
        localPieces U (FoamBetween.polygonStep h' 1) = localPieces U (FoamBetween.polygonStep h 1) ∧
          IsWallsOutside U (FoamBetween.polygonStep h' 1) ∧
          IsUndecorated (FoamBetween.polygonStep h' 1) := by
    intro d n P h G h' hP hG
    have hG' := hG.add_single r hk d
    have clear := hG.straight'.isClearOutside hU
    have clear' := hG'.straight'.isClearOutside hU
    exact ⟨(isPolygonShaped_polygonStep h' 1).localPieces_congr (isPolygonShaped_polygonStep h 1)
        hU.strictConvex.convex clear clear' (hG.straight.isClearOutside hU)
        (hG'.straight.isClearOutside hU) (hG.innerSegments_eq hU).symm
        (hG'.innerSegments_eq hU).symm,
      (isPolygonShaped_polygonStep h' 1).isWallsOutside hU.strictConvex.convex hP
        (hexCentre_mem hU.strictConvex.convex hp) clear clear'
        (outerSegments_eq hU (agreeOutside_single G r hk d)), isUndecorated_polygonStep h'⟩
  cases hS with
  | @raise p n hn =>
    obtain rfl := hbrick p n rfl
    exact ⟨n, rfl, fun hG => ⟨brickRaise _ _ hn 1, .raise _ _ hn,
      key (isPolygonStep_raise H _ hn) (isPolygonStep_raise _ _ hn) hp hG⟩⟩
  | @lower p n hn =>
    obtain rfl := hbrick p _ rfl
    exact ⟨-n, rfl, fun hG => ⟨brickLower _ _ hn 1, .lower _ _ hn,
      key (isPolygonStep_lower H _ hn) (isPolygonStep_lower _ _ hn) (fun _ => hp _) hG⟩⟩

/-- The continuation from `G₀` to `G` is the piece `Q` in the disc, where `G` comes from `G₀` like
`H` from `H₀`. -/
structure IsCopy (m L a : ℕ) (U : Set (ℝ × ℝ)) (H₀ H : ℤ × ℤ →₀ ℤ) (Q : LocalTerm 2)
    (T : Continuation G₀ G) : Prop where
  /-- The heights change alike. -/
  heights : G + H₀ = G₀ + H
  /-- The ladders are the same. -/
  same : SameRows m L a H G
  /-- The webs do not change outside. -/
  support : webSupport (web G) \ interior U = webSupport (web G₀) \ interior U
  /-- Some foam is the piece and acts like the continuation. -/
  exists_foam : ∃ D : FoamBetween (web G₀) (web G), Q.IsRealizedBy U D ∧
    ∀ A : FoamBetween PlaneWeb.empty (web G₀), colourVector 2 (T _ A) = colourVector 2 (A.stack D)

namespace IsCopy

/-- The continuation that does nothing. -/
theorem refl (hU : IsLadderDisc m L a U) (h : SameRows m L a H₀ G₀) :
    IsCopy m L a U H₀ H₀ (productTerm 2 U (web H₀)) fun _ (X : FoamBetween _ (web G₀)) => X where
  heights := rfl
  same := h
  support := rfl
  exists_foam := by
    have clear := h.straight'.isClearOutside hU
    refine ⟨productFoam (web G₀), ?_, fun A => (colourVector_stack_productFoam
      (hasIntegralSplitting_web 2 G₀).isDualWeb.isFillable A).symm⟩
    rw [productTerm, localPieces_productFoam_congr (h.straight.isClearOutside hU) clear
      (h.innerSegments_eq hU)]
    exact isRealizedBy_productTerm hU.strictConvex.convex clear

/-- One more foam that is a piece in the disc. -/
theorem stack (h : IsCopy m L a U H₀ H Q T) (hQ : HasInnerDots Q) (hR : HasInnerDots R)
    {G' : ℤ × ℤ →₀ ℤ} {E : FoamBetween (web G) (web G')} (hE : R.IsRealizedBy U E)
    {T' : Continuation G₀ G'} (hH : G' + H = G + H') (hsame : SameRows m L a H' G')
    (hsupp : webSupport (web G') \ interior U = webSupport (web G) \ interior U)
    (hT' : ∀ A : FoamBetween PlaneWeb.empty (web G₀),
      colourVector 2 (T' _ A) = colourVector 2 ((T _ A).stack E)) :
    IsCopy m L a U H₀ H' (stackTerm Q R) T' := by
  obtain ⟨D, hD, hT⟩ := h.exists_foam
  have dual : ∀ H, IsDualWeb 2 (web H) := fun H => (hasIntegralSplitting_web 2 H).isDualWeb
  refine ⟨?_, hsame, hsupp.trans h.support, D.stack E,
    isRealizedBy_stack hD hE hQ hR h.support.le fun x hx => ?_, fun A => ?_⟩
  · refine add_right_cancel (b := H) ?_
    calc G' + H₀ + H = G' + H + H₀ := by abel
      _ = G + H₀ + H' := by rw [hH]; abel
      _ = _ := by rw [h.heights]; abel
  · exact ((Set.ext_iff.1 h.support x).2 ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩).1
  · have hm : colourMatrix 2 (D.stack E) = colourMatrix 2 D * colourMatrix 2 E := by
      rw [← SlabFoam.colourMatrix_toSlab _ (dual G₀).isFillable (dual G').isFillable,
        SlabFoam.toSlab_stack, SlabFoam.colourMatrix_stack _ _ (dual G).isFillable,
        SlabFoam.colourMatrix_toSlab _ (dual G₀).isFillable (dual G).isFillable,
        SlabFoam.colourMatrix_toSlab _ (dual G).isFillable (dual G').isFillable]
    rw [hT', colourVector_stack, hT, colourVector_stack, colourVector_stack, hm,
      Matrix.vecMul_vecMul]

/-- A dot on a segment in the disc. -/
theorem dot (hU : IsLadderDisc m L a U) (h : IsCopy m L a U H₀ H Q T) (hQ : HasInnerDots Q)
    {e : Fin (web H).numEdges} (hj : jump G (segmentOf H e) = jump H (segmentOf H e))
    (he : (web H).tail e ∈ U ∧ (web H).head e ∈ U) :
    ∃ e' : Fin (web G).numEdges, segmentOf G e' = segmentOf H e ∧
      IsCopy m L a U H₀ H (stackTerm Q (dotTerm 2 U (web H) e)) fun Γ X =>
        (T Γ X).withTopDot e' := by
  obtain ⟨e', h₀, h₁, h₂, -⟩ := exists_segment_eq hj
  obtain ⟨ht, hh⟩ := he
  have clear := h.same.straight'.isClearOutside hU
  refine ⟨e', h₀, h.stack hQ (hasInnerDots_dotTerm hU.strictConvex ht hh)
    (E := dottedProduct (web G) e') ?_ rfl h.same rfl fun A =>
      (colourVector_stack_dottedProduct (hasIntegralSplitting_web 2 G).isDualWeb _).symm⟩
  rw [← dotTerm_congr (h.same.straight.isClearOutside hU) clear (h.same.innerSegments_eq hU) h₁ h₂]
  exact isRealizedBy_dotTerm hU.strictConvex clear (h₁ ▸ ht) (h₂ ▸ hh)

end IsCopy

/-- A membrane in the ladder continues a piece. -/
theorem IsMembrane.exists_step {S : FoamBetween (web H) (web H')} (hS : IsMembrane S)
    (hU : IsLadderDisc m L a U) (r : Step m) (hk : k + 1 < L)
    (hbrick : ∀ p d, H' = H + single p d → p = (((r.2 : ℕ) : ℤ) + 1, (k : ℤ) + 1)) :
    AgreeOutside m L H H' ∧ ∃ R : LocalTerm 2, R.dots = [] ∧
      ∀ {Q : LocalTerm 2} {H₀ G₀ G : ℤ × ℤ →₀ ℤ} {T : Continuation G₀ G}, HasInnerDots Q →
        IsCopy m L a U H₀ H Q T → ∃ (G' : ℤ × ℤ →₀ ℤ) (S' : FoamBetween (web G) (web G')),
          IsMembrane S' ∧ IsCopy m L a U H₀ H' (stackTerm Q R) fun Γ X => (T Γ X).stack S' := by
  obtain ⟨d, rfl, hcopy⟩ := hS.exists_copy hU r hk hbrick
  refine ⟨agreeOutside_single H r hk d, (1, localPieces U S, []), rfl,
    fun {Q H₀ G₀ G T} hQ h => ?_⟩
  obtain ⟨S', hS', hpieces, hwall, hone⟩ := hcopy h.same
  exact ⟨_, S', hS', h.stack hQ (fun d hd => by simp [LocalTerm.dots] at hd)
    (isRealizedBy_of_localPieces (1, localPieces U S, []) rfl hpieces.symm hwall hone) (by abel)
    (h.same.add_single r hk d) (webSupport_sdiff_eq hU (agreeOutside_single G r hk d)) fun _ => rfl⟩

/-- The brick of a membrane that moves a rung between two rows, or makes or removes it. -/
theorem Shows.eq_brick_of_or {w w' : Rows m} {x₁ x₂ y₁ y₂ : Option (Rung m)} {p : ℤ × ℤ} {d : ℤ}
    (hH : Shows ℓ (w ++ [x₁, x₂] ++ w') H) (hH' : Shows ℓ (w ++ [y₁, y₂] ++ w') H')
    (hd : H' = H + single p d) {r : Rung m}
    (h : x₂ = none ∧ y₂ = some r ∨ x₂ = some r ∧ y₂ = none) :
    p = (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hH.eq_brick hH' hd (by simp)).1
  · exact (hH'.eq_brick hH (d := -d) (by rw [hd, Finsupp.single_neg]; abel) (by simp)).1

/-- The rows of an elementary foam between two rows. -/
theorem IsTwoRow.exists_eq {lo hi : List (Rung m)} {P : Piece m lo hi} {p q : Rows m}
    (h : IsTwoRow P p q) : ∃ x₁ x₂ y₁ y₂ r, p = [x₁, x₂] ∧ q = [y₁, y₂] ∧
      (x₂ = none ∧ y₂ = some r ∨ x₂ = some r ∧ y₂ = none) := by
  cases h
  all_goals
    exact ⟨_, _, _, _, _, rfl, rfl, by first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩⟩

/-- The surface of a composite is the same piece in a disc round the ladder, whatever the webs are
outside. -/
theorem Draws.exists_copy {p q : Rows m} {d n} {T : Continuation H₀ H} (h : Draws ℓ p q d n T)
    (hU : IsLadderDisc m p.length a U) :
    q.length = p.length ∧ AgreeOutside m p.length H₀ H ∧
      ∃ Q : LocalTerm 2, HasInnerDots Q ∧ ∀ G₀, SameRows m p.length a H₀ G₀ →
        ∃ (G : ℤ × ℤ →₀ ℤ) (T' : Continuation G₀ G), IsCopy m p.length a U H₀ H Q T' ∧
          Draws ℓ p q d n T' := by
  have inner : ∀ {Q R : LocalTerm 2}, HasInnerDots Q → R.dots = [] → HasInnerDots (stackTerm Q R) :=
    fun hQ hR => hQ.stackTerm fun d hd => by simp [hR] at hd
  induction h with
  | refl h =>
    exact ⟨rfl, fun _ _ _ => rfl, productTerm 2 U (web H₀),
      fun d hd => by simp [productTerm, LocalTerm.dots] at hd, fun G₀ hG =>
        ⟨G₀, _, IsCopy.refl hU hG, .refl (hG.shows le_rfl h)⟩⟩
  | @up w w' d n H H' T S r h hS h' ih =>
    obtain ⟨hl, ha, Q, hQ, hcopy⟩ := ih
    have hl' : (w ++ [some r, none] ++ w').length = p.length := by simpa using hl
    obtain ⟨ha', R, hR, step⟩ := hS.exists_step hU r.step (k := w.length) (by simp at hl; omega)
      fun _ _ hd => h.shows.eq_brick_of_or h' hd (Or.inr ⟨rfl, rfl⟩)
    refine ⟨hl', fun i j hij => (ha' i j hij).trans (ha i j hij), _, inner hQ hR,
      fun G₀ hG => ?_⟩
    obtain ⟨G, T', hT', hD⟩ := hcopy G₀ hG
    obtain ⟨G', S', hS', hcopy'⟩ := step hQ hT'
    exact ⟨G', _, hcopy', hD.up r hS' (hcopy'.same.shows hl'.le h')⟩
  | @down w w' d n H H' T S r h hS h' ih =>
    obtain ⟨hl, ha, Q, hQ, hcopy⟩ := ih
    have hl' : (w ++ [none, some r] ++ w').length = p.length := by simpa using hl
    obtain ⟨ha', R, hR, step⟩ := hS.exists_step hU r.step (k := w.length) (by simp at hl; omega)
      fun _ _ hd => h.shows.eq_brick_of_or h' hd (Or.inl ⟨rfl, rfl⟩)
    refine ⟨hl', fun i j hij => (ha' i j hij).trans (ha i j hij), _, inner hQ hR,
      fun G₀ hG => ?_⟩
    obtain ⟨G, T', hT', hD⟩ := hcopy G₀ hG
    obtain ⟨G', S', hS', hcopy'⟩ := step hQ hT'
    exact ⟨G', _, hcopy', hD.down r hS' (hcopy'.same.shows hl'.le h')⟩
  | @move w w' d n s t H H' T S x hx hr h hS h' ih =>
    obtain ⟨hl, ha, Q, hQ, hcopy⟩ := ih
    obtain ⟨x₁, x₂, y₁, y₂, r, rfl, rfl, hxy⟩ := hx.exists_eq
    have hl' : (w ++ [y₁, y₂] ++ w').length = p.length := by simpa using hl
    obtain ⟨ha', R, hR, step⟩ := hS.exists_step hU r.step (k := w.length) (by simp at hl; omega)
      fun _ _ hd => h.shows.eq_brick_of_or h' hd hxy
    refine ⟨hl', fun i j hij => (ha' i j hij).trans (ha i j hij), _, inner hQ hR,
      fun G₀ hG => ?_⟩
    obtain ⟨G, T', hT', hD⟩ := hcopy G₀ hG
    obtain ⟨G', S', hS', hcopy'⟩ := step hQ hT'
    exact ⟨G', _, hcopy', hD.move x hx hr hS' (hcopy'.same.shows hl'.le h')⟩
  | @exchange w w' d n a b H H' H'' T S S' x hx hr h hS hS' hb h' ih =>
    obtain ⟨hl, ha, Q, hQ, hcopy⟩ := ih
    have hl' : (w ++ [some (Rung.single b), some (Rung.single a)] ++ w').length = p.length := by
      simpa using hl
    have hab : a.2 ≠ b.2 := by
      have := x.2.2.2
      rw [hx] at this
      exact this
    obtain ⟨_, _, _, -, -, -, h₁, -⟩ := hS.exists_matrix
    obtain ⟨_, _, _, -, -, -, h₂, -⟩ := hS'.exists_matrix
    obtain ⟨ha₁, R₁, hR₁, step₁⟩ := hS.exists_step hU b (k := w.length)
      (by simp at hl; omega) fun _ _ hd => (exchange_bricks hab h.shows hb h' hd h₂).1.1
    obtain ⟨ha₂, R₂, hR₂, step₂⟩ := hS'.exists_step hU a (k := w.length)
      (by simp at hl; omega) fun _ _ hd => (exchange_bricks hab h.shows hb h' h₁ hd).2.1
    refine ⟨hl', fun i j hij => (ha₂ i j hij).trans ((ha₁ i j hij).trans (ha i j hij)), _,
      inner (inner hQ hR₁) hR₂, fun G₀ hG => ?_⟩
    obtain ⟨G, T', hT', hD⟩ := hcopy G₀ hG
    obtain ⟨G', V, hV, hcopy'⟩ := step₁ hQ hT'
    obtain ⟨G'', V', hV', hcopy''⟩ := step₂ (inner hQ hR₁) hcopy'
    refine ⟨G'', _, hcopy'', hD.exchange x hx hr hV hV' (fun i hi => ?_)
      (hcopy''.same.shows hl'.le h')⟩
    have hlen : (w.length : ℤ) + 2 ≤ p.length := by
      have := hl
      simp at this
      omega
    have e₁ := hcopy'.same.sub_eq i (w.length + 1) (by omega) (by omega) (by omega) (by omega)
    have e₂ := hcopy'.same.sub_eq i (w.length + 2) (by omega) (by omega) (by omega) (by omega)
    have e₃ := hb i hi
    omega
  | @dot w w' d n j H T x hx hr h e he ih =>
    obtain ⟨hl, ha, Q, hQ, hcopy⟩ := ih
    have hw : (w.length : ℤ) ≤ p.length := by
      simp only [List.length_append] at hl
      omega
    have hs : (web H).tail e ∈ U ∧ (web H).head e ∈ U := by
      rcases tail_head_eq H e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂, he] <;>
        exact ⟨hU.point_mem (by omega) (by omega) (by omega) (by omega),
          hU.point_mem (by omega) (by omega) (by omega) (by omega)⟩
    refine ⟨hl, ha, stackTerm Q (dotTerm 2 U (web H) e), hQ.stackTerm
      (hasInnerDots_dotTerm hU.strictConvex hs.1 hs.2), fun G₀ hG => ?_⟩
    obtain ⟨G, T', hT', hD⟩ := hcopy G₀ hG
    have e₁ := hT'.same.sub_eq j w.length (by omega) (by omega) (by omega) hw
    have e₂ := hT'.same.sub_eq (j + 1) w.length (by omega) (by omega) (by omega) hw
    obtain ⟨e', he', hcopy'⟩ := hT'.dot hU hQ (e := e) (by
      rw [he]
      simp only [jump, leftBrick, rightBrick, add_sub_cancel_right]
      omega) hs
    exact ⟨G, _, hcopy', hD.dot x hx hr e' (he'.trans he)⟩
  | @rungDot w w' d n b H T x hx hr h e he ih =>
    obtain ⟨hl, ha, Q, hQ, hcopy⟩ := ih
    have hw : (w.length : ℤ) + 1 ≤ p.length := by
      simp only [List.length_append, List.length_cons] at hl
      omega
    have hb := b.2.2
    have hs : (web H).tail e ∈ U ∧ (web H).head e ∈ U := by
      rcases tail_head_eq H e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂, he] <;>
        exact ⟨hU.point_mem (by omega) (by omega) (by omega) (by omega),
          hU.point_mem (by omega) (by omega) (by omega) (by omega)⟩
    refine ⟨hl, ha, stackTerm Q (dotTerm 2 U (web H) e), hQ.stackTerm
      (hasInnerDots_dotTerm hU.strictConvex hs.1 hs.2), fun G₀ hG => ?_⟩
    obtain ⟨G, T', hT', hD⟩ := hcopy G₀ hG
    have e₁ := hT'.same.sub_eq (b.2 + 1) (w.length + 1) (by omega) (by omega) (by omega) hw
    have e₂ := hT'.same.sub_eq (b.2 + 1) w.length (by omega) (by omega) (by omega) (by omega)
    obtain ⟨e', he', hcopy'⟩ := hT'.dot hU hQ (e := e) (by
      rw [he]
      simp only [jump, leftBrick, rightBrick, add_sub_cancel_right]
      omega) hs
    exact ⟨G, _, hcopy', hD.rungDot x hx hr e' (he'.trans he)⟩
  | @param w w' d n H T x hx hr h ih =>
    obtain ⟨hl, ha, Q, hQ, hcopy⟩ := ih
    refine ⟨hl, ha, Q, hQ, fun G₀ hG => ?_⟩
    obtain ⟨G, T', hT', hD⟩ := hcopy G₀ hG
    exact ⟨G, T', hT', hD.param x hx hr⟩

/-- **The surfaces of composites are pieces.**  In a disc round the ladder the surface of a
composite of elementary foams is one and the same piece in all surroundings. -/
theorem Draws.exists_piece {p q : Rows m} (hU : IsLadderDisc m p.length a U)
    (hpq : p.length = q.length) (hH : IsSurrounding ℓ p q a H₀ H)
    {d : List (Layer (Rung m) (Gen m))} {n : SymPoly 2 ℤ} {T : Continuation H₀ H}
    (h : Draws ℓ p q d n T) :
    ∃ Q : LocalTerm 2, ∀ G₀ G : ℤ × ℤ →₀ ℤ, IsSurrounding ℓ p q a G₀ G →
      ∃ (T' : Continuation G₀ G) (D : FoamBetween (web G₀) (web G)), Draws ℓ p q d n T' ∧
        Q.IsRealizedBy U D ∧ ∀ A : FoamBetween PlaneWeb.empty (web G₀),
          colourVector 2 (T' _ A) = colourVector 2 (A.stack D) := by
  obtain ⟨-, hagree, Q, -, hcopy⟩ := h.exists_copy hU
  refine ⟨Q, fun G₀ G hG => ?_⟩
  obtain ⟨G', T', hT', hD⟩ := hcopy G₀ (hH.sameRows hpq hG).1
  obtain rfl := hG.showsTop.unique hD.shows fun i j hij => by
    rw [← hpq] at hij
    have h₁ := DFunLike.congr_fun hT'.heights (i, j)
    simp only [Finsupp.add_apply] at h₁
    have h₂ := hagree i j hij
    have h₃ := hG.agree i j hij
    omega
  obtain ⟨D, hQ, hA⟩ := hT'.exists_foam
  exact ⟨T', D, hD, hQ, hA⟩

end FoamCat.Sl2
