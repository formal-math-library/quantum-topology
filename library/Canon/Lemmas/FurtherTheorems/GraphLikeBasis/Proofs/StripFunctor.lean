/-
The Temperley-Lieb category acts in the strip over a banded point.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CylinderAbsorption
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DrawnRelations
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.MiddleLines
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ReflectNegligible

/-!
# The maps of the Temperley-Lieb category at a banded point

A morphism from `m` to `n` points of the Temperley-Lieb category is drawn in the strip over one
banded point of a surface, from above to below, with straight lines at the other points.  It gives a
linear map from the 3-manifolds with tangles that end in `m` strands at this point to those with `n`
strands.  Composites give composites, and negligible endomorphisms give zero.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.stripMap`

## Main results

* `FurtherTheorems.GraphLikeBasis.drawnMap_eq`: the map of a drawing with circles.
* `FurtherTheorems.GraphLikeBasis.stripMap_id`, `FurtherTheorems.GraphLikeBasis.stripMap_comp`
* `FurtherTheorems.GraphLikeBasis.stripMap_eq_zero`: negligible endomorphisms.
-/

noncomputable section

open BordismB CategoryTheory Function Set GilmerMasbaum FurtherNotions.PointAction
open Canon (PlanarMatching TLCat)
open Canon.TL (basis diagram IsNegligible)
open WRT (BandedPoints PointFilling)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {B : BandedPoints S} (i : Fin B.count) (c : Fin B.count → ℕ)
  {m n k q : ℕ} {T : Set (ℝ × ℝ)}

/-- The drawings with `T` at the point `i` and straight lines at the other points. -/
def stripDrawings (T : Set (ℝ × ℝ)) : Fin B.count → Set (ℝ × ℝ) :=
  update (fun l => strandLines (c l) (Icc (-2) 9)) i T

/-- A drawing at the point `i` and straight lines at the others are drawings. -/
theorem IsDrawing.exists_stripDrawings {D : PlanarMatching m n} (h : IsDrawing D q T) (l) :
    ∃ (D' : PlanarMatching (update c i m l) (update c i n l)) (q' : ℕ),
      IsDrawing D' q' (stripDrawings i c T l) := by
  unfold stripDrawings
  rcases eq_or_ne l i with rfl | hl
  · rw [update_self, update_self, update_self]
    exact ⟨D, q, h⟩
  · rw [update_of_ne hl, update_of_ne hl, update_of_ne hl]
    exact ⟨_, 0, isDrawing_strandLines (c l)⟩

/-- The drawings lie at the levels from `-2` to `9`. -/
theorem IsDrawing.level_mem {D : PlanarMatching m n} (h : IsDrawing D q T) (l) :
    ∀ z ∈ stripDrawings i c T l, z.2 ∈ Icc (-2 : ℝ) 9 := fun z hz => by
  obtain ⟨D', q', h'⟩ := h.exists_stripDrawings i c l
  exact tangle_level_mem h'.isPlanarTangle hz

/-- A drawing at the point `i` with straight lines at the others makes a tangle. -/
theorem IsDrawing.exists_isDrawnTangle {D : PlanarMatching m n} (h : IsDrawing D q T) :
    ∃ V, IsDrawnTangle B (update c i m) (update c i n) (stripDrawings i c T) V := by
  choose D' q' h' using h.exists_stripDrawings i c
  exact FurtherTheorems.GraphLikeBasis.exists_isDrawnTangle B h'

variable {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {δ : ℂ}

/-- **The linear maps of the morphisms of the Temperley-Lieb category**, drawn in the strip over the
banded point `i` from above to below. -/
def stripMap (m n : ℕ) : (TLCat.of δ m ⟶ TLCat.of δ n) →ₗ[ℂ]
    RawSpace p A (B.recolour (update c i m)) →ₗ[ℂ] RawSpace p A (B.recolour (update c i n)) :=
  (basis δ m n).constr ℂ fun D => drawnMap hp hA
    ((exists_isDrawing D.reflect).choose_spec.exists_isDrawnTangle i c).choose_spec

variable (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0)
include hδ hδ0

/-- The map of a diagram is that of each of its drawings, up to the loop values. -/
theorem drawnMap_eq {D : PlanarMatching m n} (h : IsDrawing D.reflect q T)
    {V : Set (BordismB.cylinder S.surface).carrier}
    (hV : IsDrawnTangle B (update c i n) (update c i m) (stripDrawings i c T) V) :
    drawnMap hp hA hV = δ ^ q • stripMap i c hp hA m n (diagram δ D) := by
  have h' := (exists_isDrawing D.reflect).choose_spec
  have hV' := (h'.exists_isDrawnTangle i c).choose_spec
  have hz := sum_smul_drawnMap_eq_zero hp hA i (B := B) (c := update c i n) (c' := update c i m)
    (Finset.univ : Finset Bool) (fun j => bif j then 1 else -1)
    (T := fun j => stripDrawings i c (bif j then T else (exists_isDrawing D.reflect).choose))
    (V := fun j => bif j then V else (h'.exists_isDrawnTangle i c).choose)
    (by rintro (_ | _); exacts [hV', hV])
    (by rintro (_ | _); exacts [h'.level_mem i c, h.level_mem i c])
    (fun j j' l hl => by simp only [stripDrawings, update_of_ne hl])
    hδ hδ0 (update_self _ _ _) (update_self _ _ _) (D := fun _ => D.reflect)
    (q := fun j => bif j then q else 0)
    (by rintro (_ | _) <;> simp only [stripDrawings, update_self]; exacts [h', h]) (by simp)
  have e : stripMap i c hp hA m n (diagram δ D) = drawnMap hp hA hV' := by
    rw [stripMap, ← basis_apply, Module.Basis.constr_basis]
  simp only [Fintype.sum_bool, cond_true, cond_false, one_mul, pow_zero, inv_one, mul_one,
    neg_smul, one_smul, add_neg_eq_zero] at hz
  rw [e, ← hz, smul_inv_smul₀ (pow_ne_zero _ hδ0)]

omit hδ hδ0 in
/-- The lines of the strands from edge to edge. -/
theorem stripLines_strandLines (n : ℕ) :
    stripLines n n (strandLines n (Icc (-2) 9)) = strandLines n (Icc (-24) 24) := by
  ext z
  constructor
  · rintro ((⟨h, hz⟩ | ⟨h, hz⟩) | ⟨h, hz⟩)
    all_goals exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, hz⟩
  · rintro ⟨h, hz⟩
    rcases le_total z.2 (-2) with h' | h'
    · exact .inl (.inr ⟨⟨h.1, h'⟩, hz⟩)
    rcases le_total z.2 9 with h'' | h''
    exacts [.inl (.inl ⟨⟨h', h''⟩, hz⟩), .inr ⟨⟨h'', h.2⟩, hz⟩]

omit hδ hδ0 in
/-- The straight strands are drawn by straight lines. -/
theorem isDrawnTangle_strands (B : BandedPoints S) (c : Fin B.count → ℕ) :
    IsDrawnTangle B c c (fun l => strandLines (c l) (Icc (-2) 9)) (B.recolour c).strands := by
  choose N M b a hp hset using fun l => exists_straightPicture (c l)
  refine ⟨N, M, b, a, fun l => stripLines_strandLines (c l) ▸ hp l, ?_⟩
  simp only [hset]
  exact (iUnion_straightPictures (B.recolour c) fun _ => stripLevel_spec.1).symm

omit hδ hδ0 in
/-- **The straight strands give the identity.** -/
theorem drawnMap_strands (B : BandedPoints S) (c : Fin B.count → ℕ) :
    drawnMap hp hA (isDrawnTangle_strands B c) = LinearMap.id := by
  refine raw_hom_ext fun F => ?_
  obtain ⟨j₁, j₂, hj, hset⟩ := F.exists_isGluing_cylinder_self
  exact throughMap_rawMk hp hA _ F.2.2.2 hj hset

omit hδ hδ0 in
/-- The straight drawing at the point `i`. -/
theorem stripDrawings_strandLines (n : ℕ) :
    stripDrawings i c (strandLines n (Icc (-2) 9)) =
      fun l => strandLines (update c i n l) (Icc (-2) 9) := funext fun l => by
  unfold stripDrawings
  rcases eq_or_ne l i with rfl | hl
  · rw [update_self, update_self]
  · rw [update_of_ne hl, update_of_ne hl]

/-- **The identity** gives the identity. -/
theorem stripMap_id (n : ℕ) : stripMap i c hp hA n n (𝟙 (TLCat.of δ n)) = LinearMap.id := by
  have h := drawnMap_eq i c hp hA hδ hδ0 (D := PlanarMatching.id n)
    ((reflect_id n).symm ▸ isDrawing_strandLines n)
    (stripDrawings_strandLines i c n ▸ isDrawnTangle_strands B (update c i n))
  rw [pow_zero, one_smul, diagram_id] at h
  exact h.symm.trans (drawnMap_strands hp hA B _)

omit hδ hδ0 in
/-- Straight lines on top of each other. -/
theorem stackDrawing_strandLines (n : ℕ) :
    stackDrawing n (strandLines n (Icc (-2) 9)) (strandLines n (Icc (-2) 9)) =
      strandLines n (Icc (-2) 9) := by
  ext z
  constructor
  · rintro ((⟨w, ⟨h, hz⟩, rfl⟩ | ⟨h, hz⟩) | ⟨w, ⟨h, hz⟩, rfl⟩)
    all_goals exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, hz⟩
  · rintro ⟨h, hz⟩
    rcases le_total z.2 3 with h' | h'
    · exact .inl (.inl ⟨(z.1, -2 + 11 / 5 * (z.2 + 2)), ⟨⟨by linarith [h.1], by linarith⟩, hz⟩,
        Prod.ext rfl (by ring)⟩)
    rcases le_total z.2 4 with h'' | h''
    · exact .inl (.inr ⟨⟨h', h''⟩, hz⟩)
    · exact .inr ⟨(z.1, -2 + 11 / 5 * (z.2 - 4)), ⟨⟨by linarith, by linarith [h.2]⟩, hz⟩,
        Prod.ext rfl (by ring)⟩

/-- **Composites** give composites. -/
theorem stripMap_comp (x : TLCat.of δ m ⟶ TLCat.of δ k) (y : TLCat.of δ k ⟶ TLCat.of δ n) :
    stripMap i c hp hA m n (x ≫ y) = stripMap i c hp hA k n y ∘ₗ stripMap i c hp hA m k x := by
  induction x using hom_induction with
  | zero => simp
  | add f g hf hg => rw [Preadditive.add_comp, map_add, map_add, hf, hg, LinearMap.comp_add]
  | smul r D =>
  rw [Linear.smul_comp, map_smul, map_smul, LinearMap.comp_smul]
  congr 1
  induction y using hom_induction with
  | zero => simp
  | add f g hf hg => rw [Preadditive.comp_add, map_add, map_add, hf, hg, LinearMap.add_comp]
  | smul s E =>
  rw [Linear.comp_smul, map_smul, map_smul, LinearMap.smul_comp]
  congr 1
  obtain ⟨T, hT⟩ := exists_isDrawing D.reflect
  obtain ⟨T', hT'⟩ := exists_isDrawing E.reflect
  obtain ⟨V, hV⟩ := hT.exists_isDrawnTangle i c
  obtain ⟨V', hV'⟩ := hT'.exists_isDrawnTangle i c
  have hs : IsDrawing (D.comp E).reflect (PlanarMatching.loopCount D E) (stackDrawing k T' T) := by
    have := hT'.stack hT
    rwa [← reflect_comp, loopCount_reflect, zero_add, zero_add] at this
  obtain ⟨V'', hV''⟩ := hs.exists_isDrawnTangle i c
  have hst : (fun l => stackDrawing (update c i k l) (stripDrawings i c T' l)
      (stripDrawings i c T l)) = stripDrawings i c (stackDrawing k T' T) := funext fun l => by
    unfold stripDrawings
    rcases eq_or_ne l i with rfl | hl
    · simp only [update_self]
    · simp only [update_of_ne hl, stackDrawing_strandLines]
  have key := throughMap_stack hp hA (hT'.level_mem i c) (hT.level_mem i c) hV' hV (hst ▸ hV'')
  have e₁ := drawnMap_eq i c hp hA hδ hδ0 hT hV
  have e₂ := drawnMap_eq i c hp hA hδ hδ0 hT' hV'
  have e₃ := drawnMap_eq i c hp hA hδ hδ0 hs hV''
  rw [pow_zero, one_smul] at e₁ e₂
  rw [← e₁, ← e₂, diagram_comp, map_smul, ← e₃]
  exact key

/-- **Negligible endomorphisms** give zero. -/
theorem stripMap_eq_zero (hodd : Odd p) {x : TLCat.of δ n ⟶ TLCat.of δ n} (hx : IsNegligible x) :
    stripMap i c hp hA n n x = 0 := by
  have h : ∀ j : Option (PlanarMatching n n), ∃ U,
      IsDrawing (j.getD (PlanarMatching.id n)).reflect 0 U ∧
        (j = none → U = strandLines n (Icc (-2) 9)) := by
    rintro (_ | D)
    · exact ⟨_, (reflect_id n).symm ▸ isDrawing_strandLines n, fun _ => rfl⟩
    · obtain ⟨U, hU⟩ := exists_isDrawing D.reflect
      exact ⟨U, hU, fun h => by simp at h⟩
  choose U hU hU₀ using h
  choose V hV using fun j => (hU j).exists_isDrawnTangle i c
  have hx' : x = ∑ j ∈ Finset.univ.map Embedding.some, (j.elim 0 ((basis δ n n).repr x)) •
      diagram δ (j.getD (PlanarMatching.id n)) := by
    rw [Finset.sum_map]
    exact ((basis δ n n).sum_repr x).symm.trans
      (Finset.sum_congr rfl fun D _ => by rw [basis_apply]; rfl)
  have key := sum_smul_drawnMap_eq_zero_of_isNegligible hp hA i
    (Finset.univ.map Embedding.some) (fun j => j.elim 0 ((basis δ n n).repr x)) hV
    (fun j => (hU j).level_mem i c) (fun j j' l hl => by simp only [stripDrawings, update_of_ne hl])
    hδ hδ0 hodd (update_self _ _ _) (update_self _ _ _) (j₀ := none)
    ((update_self _ _ _).trans (hU₀ _ rfl)) (q := fun _ => 0)
    (fun j => by simp only [stripDrawings, update_self]; exact hU j)
    (isNegligible_sum_reflect (hx' ▸ hx))
  rw [hx', map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) key
  rw [drawnMap_eq i c hp hA hδ hδ0 (hU j) (hV j), map_smul]
  simp

end FurtherTheorems.GraphLikeBasis
