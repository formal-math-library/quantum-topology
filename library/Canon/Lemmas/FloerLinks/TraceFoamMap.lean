/-
Foams between webs that are one up to triangulation induce one map of state spaces.
-/
import Canon.Lemmas.FloerLinks.TraceEvaluation
import Canon.LinkPoly.FoamEvaluation.FoamMap
import Canon.FoamCategories.Lasagna.MoveFoams

/-!
# The map of a foam depends on its points

Stacks of foams that are one up to triangulation are one up to triangulation again: the two halves
share no inner points, and the facets glued into a facet of the one stack have the points of those
glued into the corresponding facet of the other.  As the evaluations agree, so do the pairings and
hence the maps of state spaces.

## Main results

* `FloerLinks.Trace.SameFoam.stack`: stacking keeps foams one up to triangulation.
* `FloerLinks.Trace.foamMap_eq_of_sameFoam`: such foams have one map of state spaces.
* `FloerLinks.Trace.foamMap_eq_of_foamSupport_eq`: for foams with equal points the turns,
  thicknesses and decorations at common inner points decide the map.
-/

open GlFoam GlFoam.Triangulation Set

namespace FloerLinks.Trace

variable {T : ℕ} {V : Fin T → Fin 3 → Space}

/-- The points of triangles under an affine map. -/
theorem hull_map (f : Space →ᵃ[ℝ] Space) (t : Fin T) :
    convexHull ℝ (range fun k => f (V t k)) = f '' convexHull ℝ (range (V t)) := by
  rw [f.image_convexHull, ← range_comp]
  rfl

/-- The inside of a triangle under an affine map. -/
theorem inner_map (f : Space →ᵃ[ℝ] Space) {T' : ℕ} {V' : Fin T' → Fin 3 → Space} {t : Fin T}
    {t' : Fin T'} (hV : V' t' = fun k => f (V t k)) : inner V' t' = f '' inner V t := by
  have e : ∀ w : Fin 3 → ℝ, ∑ k, w k = 1 → f (comb V t w) = comb V' t' w := fun w hw => by
    have h := Finset.univ.map_affineCombination (V t) w hw f
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
      Finset.affineCombination_eq_linear_combination _ _ _ hw] at h
    rw [comb, comb, hV]
    exact h
  ext x
  constructor
  · rintro ⟨w, h₀, hw, rfl⟩
    exact ⟨_, ⟨w, h₀, hw, rfl⟩, e w hw⟩
  · rintro ⟨_, ⟨w, h₀, hw, rfl⟩, rfl⟩
    exact ⟨w, h₀, hw, (e w hw).symm⟩

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb}

/-- Every triangle of a foam between webs has a vertex below the top plane. -/
theorem exists_vertex_lt_one (A : FoamBetween Γ₀ Γ₁) (t : Fin A.numTriangles) :
    ∃ k, (A.vertex t k).2 < 1 := by
  by_contra hno
  push Not at hno
  have h1 : ∀ k, (A.vertex t k).2 = 1 := fun k => le_antisymm (A.height_mem t k).2 (hno k)
  rcases A.exists_segment_upper t with hn | ⟨e, he⟩
  · exact hn 0 (h1 0)
  have inj := (IsSpatial.of_isEmbedded A.embedded).vertex_injective t
  have ne : ∀ i j : Fin 3, i ≠ j → (A.vertex t i).1 ≠ (A.vertex t j).1 := fun i j hij e =>
    hij (inj (Prod.ext e ((h1 i).trans (h1 j).symm)))
  rcases he 0 (h1 0) with a | a <;> rcases he 1 (h1 1) with b | b <;>
    rcases he 2 (h1 2) with d | d <;>
    first
      | exact ne 0 1 (by decide) (a.trans b.symm)
      | exact ne 0 2 (by decide) (a.trans d.symm)
      | exact ne 1 2 (by decide) (b.trans d.symm)

/-- Inner points of a foam between webs lie below the top plane. -/
theorem inner_height_lt_one (A : FoamBetween Γ₀ Γ₁) {t : Fin A.numTriangles} {x : Space}
    (hx : x ∈ inner A.vertex t) : x.2 < 1 := by
  obtain ⟨w, hw₀, hw, rfl⟩ := hx
  obtain ⟨k, hk⟩ := exists_vertex_lt_one A t
  calc (comb A.vertex t w).2 = ∑ i, w i * (A.vertex t i).2 := by simp [comb, Prod.snd_sum]
    _ < ∑ i, w i * 1 := Finset.sum_lt_sum
        (fun i _ => mul_le_mul_of_nonneg_left (A.height_mem t i).2 (hw₀ i).le)
        ⟨k, Finset.mem_univ _, mul_lt_mul_of_pos_left hk (hw₀ k)⟩
    _ = 1 := by simpa using hw

/-- Inner points of a foam between webs lie on or above the bottom plane. -/
theorem inner_height_nonneg (A : FoamBetween Γ₀ Γ₁) {t : Fin A.numTriangles} {x : Space}
    (hx : x ∈ inner A.vertex t) : 0 ≤ x.2 := by
  obtain ⟨w, hw₀, -, rfl⟩ := hx
  simpa [comb, Prod.snd_sum] using
    Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i).le (A.height_mem t i).1

/-- The points of a stack. -/
theorem polyhedron_stack (A : FoamBetween Γ₀ Γ₁) (B : FoamBetween Γ₁ Γ₂) :
    polyhedron (A.stack B).vertex =
      lowerHalfMap '' polyhedron A.vertex ∪ upperHalfMap '' polyhedron B.vertex := by
  show polyhedron (A.stackVertex B) = _
  simp only [polyhedron, image_iUnion]
  refine Subset.antisymm (iUnion_subset fun t => ?_) (union_subset ?_ ?_)
  · induction t using Fin.addCases with
    | left t =>
      refine subset_union_of_subset_left (subset_iUnion_of_subset t ?_) _
      rw [← hull_map, A.stackVertex_castAdd]
      simp only [lowerHalfMap_apply, subset_rfl]
    | right t =>
      refine subset_union_of_subset_right (subset_iUnion_of_subset t ?_) _
      rw [← hull_map, A.stackVertex_natAdd]
      simp only [upperHalfMap_apply, subset_rfl]
  · refine iUnion_subset fun t => subset_iUnion_of_subset (Fin.castAdd _ t) ?_
    rw [← hull_map, A.stackVertex_castAdd]
    simp only [lowerHalfMap_apply, subset_rfl]
  · refine iUnion_subset fun t => subset_iUnion_of_subset (Fin.natAdd _ t) ?_
    rw [← hull_map, A.stackVertex_natAdd]
    simp only [upperHalfMap_apply, subset_rfl]

theorem inner_stack_castAdd (A : FoamBetween Γ₀ Γ₁) (B : FoamBetween Γ₁ Γ₂)
    (t : Fin A.numTriangles) :
    inner (A.stack B).vertex (Fin.castAdd B.numTriangles t) = lowerHalfMap '' inner A.vertex t :=
  inner_map _ (by simp only [lowerHalfMap_apply]; exact A.stackVertex_castAdd B t)

theorem inner_stack_natAdd (A : FoamBetween Γ₀ Γ₁) (B : FoamBetween Γ₁ Γ₂)
    (t : Fin B.numTriangles) :
    inner (A.stack B).vertex (Fin.natAdd A.numTriangles t) = upperHalfMap '' inner B.vertex t :=
  inner_map _ (by simp only [upperHalfMap_apply]; exact A.stackVertex_natAdd B t)

/-- The two halves of stacks share no inner points. -/
theorem not_meets_halves (A A' : FoamBetween Γ₀ Γ₁) (B B' : FoamBetween Γ₁ Γ₂)
    (t : Fin A.numTriangles) (u : Fin B'.numTriangles) :
    ¬ Meets (A.stack B).vertex (A'.stack B').vertex (Fin.castAdd B.numTriangles t)
      (Fin.natAdd A'.numTriangles u) := by
  rintro ⟨x, hx, hx'⟩
  rw [inner_stack_castAdd] at hx
  rw [inner_stack_natAdd] at hx'
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨z, hz, e⟩ := hx'
  have e₂ := congrArg Prod.snd e
  simp only [lowerHalfMap_apply, upperHalfMap_apply, lowerHalf, upperHalf] at e₂
  linarith [inner_height_lt_one A hy, inner_height_nonneg B' hz]

namespace SameFoam

/-- A foam in space is one with itself. -/
theorem refl {F : DecoratedFoam Space} (hF : F.toFoam.IsEmbedded id) : SameFoam F F := by
  have key : ∀ {t t'}, Meets F.vertex F.vertex t t' → t = t' := fun ⟨x, hx, hx'⟩ =>
    ((IsSpatial.of_isEmbedded hF).inner_inj hx (inner_subset_hull _ hx')).symm
  exact ⟨hF, hF, rfl, fun m => key m ▸ fun _ => Iff.rfl,
    fun m => key m ▸ ⟨rfl, by simp [Fin.cast_refl]⟩⟩

variable {A A' : FoamBetween Γ₀ Γ₁} {B B' : FoamBetween Γ₁ Γ₂}

theorem eq_castDecoration {F F' : DecoratedFoam Space} (h : SameFoam F F') (f : Facet F.vertex)
    (e : F.thickness f = F'.thickness (h.facetEquiv f)) :
    F'.decoration (h.facetEquiv f) = castDecoration e (F.decoration f) := by
  induction f using Quot.ind with
  | _ t =>
    obtain ⟨t', m⟩ := h.samePolyhedron.exists_meets t
    have gen : ∀ g, g = F'.toFoam.facet t' →
        ∀ e : F.thickness (F.toFoam.facet t) = F'.thickness g,
          F'.decoration g = castDecoration e (F.decoration (F.toFoam.facet t)) := by
      rintro g rfl e
      obtain ⟨_, he⟩ := h.facet m
      refine Subtype.ext (he.trans ?_)
      have cast : ∀ (a b : ℕ) (e : a = b) (p : MvPolynomial.symmetricSubalgebra (Fin a) ℤ),
          MvPolynomial.rename (Fin.cast e) p.1 = (castDecoration e p).1 := by
        rintro a _ rfl p
        simp [castDecoration]
      exact cast _ _ _ _
    exact gen _ (h.facetEquiv_facet m) e

theorem castDecoration_trans {a b c : ℕ} (e : a = b) (e' : b = c)
    (p : MvPolynomial.symmetricSubalgebra (Fin a) ℤ) :
    castDecoration e' (castDecoration e p) = castDecoration (e.trans e') p := by
  subst e; subst e'; rfl

/-- A product over a fibre, moved along a bijection of the bases and of the total spaces. -/
theorem finprod_fibre_eq {X X' Y Y' : Type} [Finite X] (σ : X ≃ X') (τ : Y ≃ Y') {q : X → Y}
    {q' : X' → Y'} (hq : ∀ x, τ (q x) = q' (σ x)) (y : Y) {lX : X → ℕ} {lX' : X' → ℕ} {a b : ℕ}
    (e : a = b) (hX : ∀ x, lX x = lX' (σ x))
    (p : ∀ x, MvPolynomial.symmetricSubalgebra (Fin (lX x)) ℤ)
    (p' : ∀ x, MvPolynomial.symmetricSubalgebra (Fin (lX' x)) ℤ)
    (hp : ∀ x, p' (σ x) = castDecoration (hX x) (p x))
    (ha : ∀ x, q x = y → lX x = a) (hb : ∀ x, q' x = τ y → lX' x = b) :
    (∏ᶠ (x : X') (h : q' x = τ y), castDecoration (hb x h) (p' x)) =
      castDecoration e (∏ᶠ (x : X) (h : q x = y), castDecoration (ha x h) (p x)) := by
  classical
  subst e
  have := Fintype.ofFinite X
  have : Finite X' := Finite.of_equiv X σ
  show _ = ∏ᶠ (x : X) (h : q x = y), castDecoration (ha x h) (p x)
  refine (finprod_comp σ σ.bijective (g := fun x => ∏ᶠ h : q' x = τ y,
    castDecoration (hb x h) (p' x))).symm.trans (finprod_congr fun x => ?_)
  rw [finprod_eq_dif, finprod_eq_dif]
  have iff : q x = y ↔ q' (σ x) = τ y := by rw [← hq, τ.apply_eq_iff_eq]
  by_cases hx : q x = y
  · rw [dif_pos hx, dif_pos (iff.1 hx), hp, castDecoration_trans]
  · rw [dif_neg hx, dif_neg (mt iff.2 hx)]

/-- **Stacking.**  Stacks of foams that are one up to triangulation are one up to triangulation. -/
theorem stack (hA : SameFoam A.toDecoratedFoam A'.toDecoratedFoam)
    (hB : SameFoam B.toDecoratedFoam B'.toDecoratedFoam) :
    SameFoam (A.stack B).toDecoratedFoam (A'.stack B').toDecoratedFoam := by
  classical
  have hP : polyhedron (A.stack B).vertex = polyhedron (A'.stack B').vertex := by
    rw [polyhedron_stack, polyhedron_stack, hA.eq, hB.eq]
  have S : SamePolyhedron (A.stack B).toFoam (A'.stack B').toFoam :=
    ⟨.of_isEmbedded (A.stack B).embedded, .of_isEmbedded (A'.stack B').embedded, hP⟩
  have low : ∀ {t t'}, Meets A.vertex A'.vertex t t' → Meets (A.stack B).vertex
      (A'.stack B').vertex (Fin.castAdd B.numTriangles t) (Fin.castAdd B'.numTriangles t') :=
    fun ⟨x, hx, hx'⟩ => ⟨lowerHalfMap x, (inner_stack_castAdd A B _).symm ▸ mem_image_of_mem _ hx,
      (inner_stack_castAdd A' B' _).symm ▸ mem_image_of_mem _ hx'⟩
  have up : ∀ {t t'}, Meets B.vertex B'.vertex t t' → Meets (A.stack B).vertex
      (A'.stack B').vertex (Fin.natAdd A.numTriangles t) (Fin.natAdd A'.numTriangles t') :=
    fun ⟨x, hx, hx'⟩ => ⟨upperHalfMap x, (inner_stack_natAdd A B _).symm ▸ mem_image_of_mem _ hx,
      (inner_stack_natAdd A' B' _).symm ▸ mem_image_of_mem _ hx'⟩
  have hlow : ∀ f, S.facetEquiv (A.lowerPart B f) = A'.lowerPart B' (hA.facetEquiv f) := fun f => by
    induction f using Quot.ind with
    | _ t =>
      obtain ⟨t', m⟩ := hA.samePolyhedron.exists_meets t
      exact (S.facetEquiv_facet (low m)).trans
        (congrArg (A'.lowerPart B') (hA.facetEquiv_facet m)).symm
  have hup : ∀ f, S.facetEquiv (A.upperPart B f) = A'.upperPart B' (hB.facetEquiv f) := fun f => by
    induction f using Quot.ind with
    | _ t =>
      obtain ⟨t', m⟩ := hB.samePolyhedron.exists_meets t
      exact (S.facetEquiv_facet (up m)).trans
        (congrArg (A'.upperPart B') (hB.facetEquiv_facet m)).symm
  have thick : ∀ t t', Meets (A.stack B).vertex (A'.stack B').vertex t t' →
      SameTurn (A.stack B).vertex (A'.stack B').vertex t t' ∧
        A.stackLabel B t = A'.stackLabel B' t' := by
    intro t t' m
    induction t using Fin.addCases with
    | left t =>
      induction t' using Fin.addCases with
      | left t' =>
        have m₀ : Meets A.vertex A'.vertex t t' := by
          obtain ⟨x, hx, hx'⟩ := m
          rw [inner_stack_castAdd] at hx hx'
          obtain ⟨y, hy, rfl⟩ := hx
          obtain ⟨z, hz, e⟩ := hx'
          rw [lowerHalfMap_apply, lowerHalfMap_apply] at e
          exact ⟨y, hy, lowerHalf_injective e ▸ hz⟩
        have scale : ∀ (C : FoamBetween Γ₀ Γ₁) (D : FoamBetween Γ₁ Γ₂) u w,
            turnOf (C.stack D).vertex (Fin.castAdd D.numTriangles u) w =
              turnOf C.vertex u (w.1, 2 * w.2) / 2 := by
          intro C D u w
          show det3 _ _ _ = _
          simp only [show (C.stack D).vertex = C.stackVertex D from rfl, C.stackVertex_castAdd]
          simp only [turnOf, det3, lowerHalf, Prod.fst_sub, Prod.snd_sub]
          ring
        refine ⟨fun w => ?_, ?_⟩
        · rw [scale, scale, div_pos_iff_of_pos_right two_pos,
            div_pos_iff_of_pos_right two_pos]
          exact hA.turn m₀ _
        · simp only [FoamBetween.stackLabel, Fin.append_left]
          exact (hA.facet m₀).1
      | right t' => exact absurd m (not_meets_halves A A' B B' t t')
    | right t =>
      induction t' using Fin.addCases with
      | left t' => exact absurd m.symm (not_meets_halves A' A B' B t' t)
      | right t' =>
        have m₀ : Meets B.vertex B'.vertex t t' := by
          obtain ⟨x, hx, hx'⟩ := m
          rw [inner_stack_natAdd] at hx hx'
          obtain ⟨y, hy, rfl⟩ := hx
          obtain ⟨z, hz, e⟩ := hx'
          rw [upperHalfMap_apply, upperHalfMap_apply] at e
          exact ⟨y, hy, upperHalf_injective e ▸ hz⟩
        have scale : ∀ (C : FoamBetween Γ₀ Γ₁) (D : FoamBetween Γ₁ Γ₂) u w,
            turnOf (C.stack D).vertex (Fin.natAdd C.numTriangles u) w =
              turnOf D.vertex u (w.1, 2 * w.2) / 2 := by
          intro C D u w
          show det3 _ _ _ = _
          simp only [show (C.stack D).vertex = C.stackVertex D from rfl, C.stackVertex_natAdd]
          simp only [turnOf, det3, upperHalf, Prod.fst_sub, Prod.snd_sub]
          ring
        refine ⟨fun w => ?_, ?_⟩
        · rw [scale, scale, div_pos_iff_of_pos_right two_pos,
            div_pos_iff_of_pos_right two_pos]
          exact hB.turn m₀ _
        · simp only [FoamBetween.stackLabel, Fin.append_right]
          exact (hB.facet m₀).1
  refine ⟨(A.stack B).embedded, (A'.stack B').embedded, hP, fun m => (thick _ _ m).1,
    fun {t t'} m => ?_⟩
  have e : A.stackThickness B ((A.stack B).toFoam.facet t) =
      A'.stackThickness B' ((A'.stack B').toFoam.facet t') := (thick _ _ m).2
  refine ⟨e, ?_⟩
  have cast : ∀ (a b : ℕ) (e : a = b) (p : MvPolynomial.symmetricSubalgebra (Fin a) ℤ),
      MvPolynomial.rename (Fin.cast e) p.1 = (castDecoration e p).1 := by
    rintro a _ rfl p
    simp [castDecoration]
  refine Eq.trans (congrArg Subtype.val ?_) (cast _ _ e _).symm
  show A'.stackDecoration B' _ = castDecoration e (A.stackDecoration B _)
  have gen : ∀ g, S.facetEquiv ((A.stack B).toFoam.facet t) = g →
      ∀ e : A.stackThickness B ((A.stack B).toFoam.facet t) = A'.stackThickness B' g,
        A'.stackDecoration B' g =
          castDecoration e (A.stackDecoration B ((A.stack B).toFoam.facet t)) := by
    rintro g rfl e
    have mul : ∀ (a b : ℕ) (e : a = b) (p q : MvPolynomial.symmetricSubalgebra (Fin a) ℤ),
        castDecoration e (p * q) = castDecoration e p * castDecoration e q := by
      rintro a _ rfl p q; rfl
    unfold FoamBetween.stackDecoration
    rw [mul]
    exact congrArg₂ (· * ·)
      (finprod_fibre_eq hA.facetEquiv S.facetEquiv hlow _ e
        (fun f => (hA.thickness_facetEquiv f).symm) _ _
        (fun f => eq_castDecoration hA f _) _ _)
      (finprod_fibre_eq hB.facetEquiv S.facetEquiv hup _ e
        (fun f => (hB.thickness_facetEquiv f).symm) _ _
        (fun f => eq_castDecoration hB f _) _ _)
  exact gen _ (S.facetEquiv_facet m) e

end SameFoam

variable {N : ℕ} {k : Type} [CommRing k]

/-- Closed foams that are one up to triangulation have one polynomial value. -/
theorem SameFoam.polynomialValue_eq {F F' : DecoratedFoam Space} (h : SameFoam F F')
    (hF : F.toFoam.IsClosed) (hF' : F'.toFoam.IsClosed) :
    F.polynomialValue N k = F'.polynomialValue N k := by
  have e : F.integralValue N = F'.integralValue N :=
    F.integralValue_eq N hF _ ((F'.algebraMap_integralValue N hF').trans (h.evaluation_eq N).symm)
  exact Subtype.ext (congrArg (MvPolynomial.map (Int.castRingHom k)) (congrArg Subtype.val e))

set_option maxSynthPendingDepth 3 in
/-- **The map of a foam.**  Foams between webs that are one up to triangulation have one map of
state spaces. -/
theorem foamMap_eq_of_sameFoam {W W' : FoamBetween Γ₀ Γ₁}
    (h : SameFoam W.toDecoratedFoam W'.toDecoratedFoam) :
    StateSpace.foamMap N k W = StateSpace.foamMap N k W' := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun F a => ?_)
  show Submodule.Quotient.mk (Finsupp.lmapDomain (SymPoly N k) (SymPoly N k) (fun F => F.stack W)
      (Finsupp.single F a)) =
    Submodule.Quotient.mk (Finsupp.lmapDomain (SymPoly N k) (SymPoly N k) (fun F => F.stack W')
      (Finsupp.single F a))
  rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero]
  refine Finsupp.lhom_ext fun G b => ?_
  simp [foamPairing, ((SameFoam.refl F.embedded).stack h).stack (SameFoam.refl G.embedded)
    |>.polynomialValue_eq (N := N) (k := k) ((F.stack W).isClosed_stack G)
      ((F.stack W').isClosed_stack G)]

/-- For foams with equal points the turns, thicknesses and decorations at common inner points
decide the map. -/
theorem foamMap_eq_of_foamSupport_eq {W W' : FoamBetween Γ₀ Γ₁}
    (hsupp : FoamCat.foamSupport W = FoamCat.foamSupport W')
    (turn : ∀ {t t'}, Meets W.vertex W'.vertex t t' → SameTurn W.vertex W'.vertex t t')
    (facet : ∀ {t t'}, Meets W.vertex W'.vertex t t' →
      ∃ e : W.thickness (W.toFoam.facet t) = W'.thickness (W'.toFoam.facet t'),
        (W'.decoration (W'.toFoam.facet t') : MvPolynomial (Fin (W'.thickness _)) ℤ) =
          MvPolynomial.rename (Fin.cast e) (W.decoration (W.toFoam.facet t)).1) :
    StateSpace.foamMap N k W = StateSpace.foamMap N k W' :=
  foamMap_eq_of_sameFoam ⟨W.embedded, W'.embedded, hsupp, turn, facet⟩

end FloerLinks.Trace
