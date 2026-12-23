/-
Isotopic foams between webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CarriedFoams
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexReduce
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackHeights
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading

/-!
# Isotopic foams between webs

Two foams between the same webs are ambiently homeomorphic if a homeomorphism of space that fixes
everything outside the slab carries one to the other.  Isotopic foams are, as an isotopy that fixes
everything outside the slab ends in such a homeomorphism.  Such foams can be replaced by each other
in all stacks, so that they give the same values, however they are closed off, the same classes and
the same maps of state spaces.

## Main definitions

* `GlFoam.FoamBetween.AmbientlyHomeomorphic`

## Main results

* `GlFoam.FoamBetween.AmbientlyHomeomorphic.stack`: stacks of ambiently homeomorphic foams.
* `GlFoam.FoamBetween.AmbientlyHomeomorphic.polynomialValue_eq`: closed foams of this kind have the
  same evaluation.
* `GlFoam.FoamBetween.AmbientlyHomeomorphic.foamClass_eq`,
  `GlFoam.FoamBetween.AmbientlyHomeomorphic.foamMap_eq`: their classes and maps in the state spaces.
-/

open Set Filter Topology

namespace GlFoam

open Triangulation

section Decorations

open MvPolynomial

/-- A recast decoration is the renamed polynomial. -/
private theorem coe_castDecoration {l l' : ℕ} (h : l = l') (p : symmetricSubalgebra (Fin l) ℤ) :
    (castDecoration h p).1 = rename (Fin.cast h) p.1 := by
  subst h
  exact (rename_id_apply p.1).symm

private theorem castDecoration_mul {l l' : ℕ} (h : l = l') (p q : symmetricSubalgebra (Fin l) ℤ) :
    castDecoration h (p * q) = castDecoration h p * castDecoration h q := by
  subst h
  rfl

private theorem castDecoration_finprod {ι : Sort*} {l l' : ℕ} (h : l = l')
    (q : ι → symmetricSubalgebra (Fin l) ℤ) :
    castDecoration h (∏ᶠ i, q i) = ∏ᶠ i, castDecoration h (q i) := by
  subst h
  rfl

/-- The products of the decorations of corresponding parts of corresponding facets agree. -/
private theorem finprod_castDecoration {α β α' β' : Type*} {ρ : β ≃ β'} {σ : α ≃ α'} {p : α → β}
    {p' : α' → β'} (hp : ∀ a, ρ (p a) = p' (σ a)) {l : α → ℕ} {m : β → ℕ} {l' : α' → ℕ}
    {m' : β' → ℕ} (hl : ∀ a, l a = m (p a)) (hl' : ∀ a, l' a = m' (p' a))
    {D : ∀ a, symmetricSubalgebra (Fin (l a)) ℤ} {D' : ∀ a, symmetricSubalgebra (Fin (l' a)) ℤ}
    (h : ∀ a, l a = l' (σ a)) (hD : ∀ a, (D' (σ a)).1 = rename (Fin.cast (h a)) (D a).1) {b : β}
    (hb : m b = m' (ρ b)) :
    ∏ᶠ (a) (h : p' a = ρ b), castDecoration ((hl' a).trans (congrArg _ h)) (D' a) =
      castDecoration hb
        (∏ᶠ (a) (h : p a = b), castDecoration ((hl a).trans (congrArg _ h)) (D a)) := by
  rw [castDecoration_finprod, ← finprod_comp_equiv σ]
  refine finprod_congr fun a => ?_
  rw [castDecoration_finprod]
  refine finprod_congr_Prop ?_ fun h3 => ?_
  · rw [← hp, ρ.injective.eq_iff]
  · refine Subtype.ext ?_
    rw [coe_castDecoration, coe_castDecoration, coe_castDecoration, hD, rename_rename,
      rename_rename]
    rfl

end Decorations

section Squeeze

/-- The squeeze of space that takes the slab to its lower half. -/
private noncomputable def lowerHomeo : Space ≃ₜ Space where
  toFun := lowerHalf
  invFun v := (v.1, 2 * v.2)
  left_inv v := Prod.ext rfl (mul_div_cancel₀ _ two_ne_zero)
  right_inv v := Prod.ext rfl (mul_div_cancel_left₀ _ two_ne_zero)
  continuous_toFun := by unfold lowerHalf; fun_prop
  continuous_invFun := by fun_prop

/-- The squeeze of space that takes the slab to its upper half. -/
private noncomputable def upperHomeo : Space ≃ₜ Space where
  toFun := upperHalf
  invFun v := (v.1, 2 * v.2 - 1)
  left_inv v := Prod.ext rfl (by change 2 * ((v.2 + 1) / 2) - 1 = v.2; ring)
  right_inv v := Prod.ext rfl (by change (2 * v.2 - 1 + 1) / 2 = v.2; ring)
  continuous_toFun := by unfold upperHalf; fun_prop
  continuous_invFun := by fun_prop

/-- The homeomorphism of space fixes everything outside the open slab. -/
def FixesOutside (h : Space ≃ₜ Space) : Prop := ∀ z, z.2 ≤ 0 ∨ 1 ≤ z.2 → h z = z

variable {h h' : Space ≃ₜ Space}

/-- Two homeomorphisms of the slab, one squeezed into the lower half and one into the upper half. -/
private noncomputable def stackHomeo (h h' : Space ≃ₜ Space) : Space ≃ₜ Space :=
  (lowerHomeo.symm.trans (h.trans lowerHomeo)).trans (upperHomeo.symm.trans (h'.trans upperHomeo))

private theorem FixesOutside.height_le (hh : FixesOutside h) {z : Space} (hz : z.2 ≤ 1) :
    (h z).2 ≤ 1 := by
  by_contra! h1
  have h2 := h.injective (hh (h z) (.inr h1.le))
  rw [h2] at h1
  exact h1.not_ge hz

private theorem stackHomeo_lower (hh : FixesOutside h) (hh' : FixesOutside h') {z : Space}
    (hz : z.2 ≤ 1) : stackHomeo h h' (lowerHalf z) = lowerHalf (h z) := by
  have h1 : stackHomeo h h' (lowerHalf z) =
      upperHomeo (h' (upperHomeo.symm (lowerHomeo (h (lowerHomeo.symm (lowerHomeo z)))))) := rfl
  rw [h1, Homeomorph.symm_apply_apply, hh' _ (.inl ?_), Homeomorph.apply_symm_apply]
  · rfl
  · change 2 * ((h z).2 / 2) - 1 ≤ 0
    linarith [hh.height_le hz]

private theorem stackHomeo_upper (hh : FixesOutside h) {z : Space} (hz : 0 ≤ z.2) :
    stackHomeo h h' (upperHalf z) = upperHalf (h' z) := by
  have h1 : stackHomeo h h' (upperHalf z) =
      upperHomeo (h' (upperHomeo.symm (lowerHomeo (h (lowerHomeo.symm (upperHomeo z)))))) := rfl
  rw [h1, hh _ (.inr ?_), Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  · rfl
  · change 1 ≤ 2 * ((z.2 + 1) / 2)
    linarith

private theorem FixesOutside.stack (hh : FixesOutside h) (hh' : FixesOutside h') :
    FixesOutside (stackHomeo h h') := fun z hz => by
  have h1 : stackHomeo h h' z =
      upperHomeo (h' (upperHomeo.symm (lowerHomeo (h (lowerHomeo.symm z))))) := rfl
  have h2 : 2 * z.2 ≤ 0 ∨ 1 ≤ 2 * z.2 := hz.imp (fun h => by linarith) fun h => by linarith
  have h3 : 2 * z.2 - 1 ≤ 0 ∨ 1 ≤ 2 * z.2 - 1 := hz.imp (fun h => by linarith) fun h => by linarith
  rw [h1, hh _ h2, Homeomorph.apply_symm_apply, hh' _ h3, Homeomorph.apply_symm_apply]

private theorem FixesOutside.height_nonneg (hh : FixesOutside h) {z : Space} (hz : 0 ≤ z.2) :
    0 ≤ (h z).2 := by
  by_contra! h1
  have h2 := h.injective (hh (h z) (.inl h1.le))
  rw [h2] at h1
  exact h1.not_ge hz

/-- The inner points of a triangle that is squeezed into the lower half. -/
private theorem mem_openTriangle_lowerHalf {q : Fin 3 → Space} {z : Space} :
    z ∈ openTriangle (fun k => lowerHalf (q k)) ↔ ∃ y ∈ openTriangle q, lowerHalf y = z := by
  have key (y : Fin 3 → ℝ) : ∑ k, y k • lowerHalf (q k) = lowerHalf (∑ k, y k • q k) := by
    simp only [Fin.sum_univ_three, lowerHalf]
    refine Prod.ext rfl ?_
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  constructor
  · rintro ⟨y, h1, h2, rfl⟩
    exact ⟨_, ⟨y, h1, h2, rfl⟩, (key y).symm⟩
  · rintro ⟨_, ⟨y, h1, h2, rfl⟩, rfl⟩
    exact ⟨y, h1, h2, key y⟩

/-- The inner points of a triangle that is squeezed into the upper half. -/
private theorem mem_openTriangle_upperHalf {q : Fin 3 → Space} {z : Space} :
    z ∈ openTriangle (fun k => upperHalf (q k)) ↔ ∃ y ∈ openTriangle q, upperHalf y = z := by
  have key (y : Fin 3 → ℝ) (h : ∑ k, y k = 1) :
      ∑ k, y k • upperHalf (q k) = upperHalf (∑ k, y k • q k) := by
    rw [Fin.sum_univ_three] at h
    simp only [Fin.sum_univ_three, upperHalf]
    refine Prod.ext rfl ?_
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination h / 2
  constructor
  · rintro ⟨y, h1, h2, rfl⟩
    exact ⟨_, ⟨y, h1, h2, rfl⟩, (key y h2).symm⟩
  · rintro ⟨_, ⟨y, h1, h2, rfl⟩, rfl⟩
    exact ⟨y, h1, h2, key y h2⟩

/-- Squeezing keeps the sides of triangles. -/
private theorem eventually_side_squeeze {S H h : Space ≃ₜ Space} {q q' : Fin 3 → Space} {y : Space}
    (hS : ∀ p₀ p a₀ a b₀ b, det3 (S p - S p₀) (S a - S a₀) (S b - S b₀) =
      det3 (p - p₀) (a - a₀) (b - b₀) / 2) (hH : ∀ᶠ w in 𝓝 y, H (S w) = S (h w))
    (hy : ∀ᶠ w in 𝓝 y, 0 < det3 (q 1 - q 0) (q 2 - q 0) (w - y) →
      0 < det3 (q' 1 - q' 0) (q' 2 - q' 0) (h w - h y)) :
    ∀ᶠ v in 𝓝 (S y), 0 < det3 (S (q 1) - S (q 0)) (S (q 2) - S (q 0)) (v - S y) →
      0 < det3 (S (q' 1) - S (q' 0)) (S (q' 2) - S (q' 0)) (H v - H (S y)) := by
  rw [← S.map_nhds_eq, eventually_map]
  filter_upwards [hH, hy] with w h1 h2 h3
  rw [hS] at h3
  rw [h1, hH.self_of_nhds, hS]
  exact half_pos (h2 (by linarith))

end Squeeze

open Foam in
/-- The facets at a common boundary edge correspond. -/
private theorem facet_eq_of_boundary {F G : Foam Space} {h : Space ≃ₜ Space}
    {σ : Facet F.vertex ≃ Facet G.vertex} (e : F.IsCarriedTo G h σ) (hG : G.IsEmbedded id)
    {s : F.Side} {r : G.Side} (hr : ∀ r', edge G.vertex r' = edge G.vertex r → r' = r)
    (hst : tail F.vertex s = tail G.vertex r) (hsh : head F.vertex s = head G.vertex r)
    (hfix : ∀ z ∈ openSegment ℝ (tail G.vertex r) (head G.vertex r), h z = z) :
    σ (F.facet s.1) = G.facet r.1 := by
  obtain ⟨x, hx⟩ := (infinite_openEdge r).nonempty
  have hx' := segment_subset_polyhedron r (openSegment_subset_segment ℝ _ _ hx)
  have hz := placement_mem_openSegment (x := ⟨x, hx'⟩) hx
  have h1 : G.placement id ⟨x, hx'⟩ ∈ F.region (F.facet s.1) := by
    refine Foam.mem_region_iff.2 ⟨s.1, rfl, ?_⟩
    rw [← hst, ← hsh] at hz
    exact segment_subset_convexHull (mem_range_self (f := F.vertex s.1) s.2)
      (mem_range_self (f := F.vertex s.1) (s.2 + 1)) (openSegment_subset_segment ℝ _ _ hz)
  rw [← e.mem_region_iff, hfix _ hz, Foam.mem_region_iff] at h1
  obtain ⟨t, ht, h2⟩ := h1
  obtain ⟨r', rfl, h3⟩ := exists_side_of_openEdge hx' hx ((placement_mem_iff hG _ t).1 h2)
  rw [← ht, hr r' h3]

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {F F' : FoamBetween Γ₀ Γ₁} {G G' : FoamBetween Γ₁ Γ₂}
  {h h' : Space ≃ₜ Space} {σ : Facet F.vertex ≃ Facet F'.vertex}
  {τ : Facet G.vertex ≃ Facet G'.vertex}

/-- A point of a facet of a stack. -/
private theorem mem_region_stack {f : Facet (F.stackVertex G)} {z : Space} :
    z ∈ (F.stack G).toFoam.region f ↔
      (∃ g, F.lowerPart G g = f ∧ ∃ y ∈ F.toFoam.region g, lowerHalf y = z) ∨
        ∃ g, F.upperPart G g = f ∧ ∃ y ∈ G.toFoam.region g, upperHalf y = z := by
  have hl (t) : convexHull ℝ (range (F.stackVertex G (Fin.castAdd _ t))) =
      lowerHalf '' convexHull ℝ (range (F.vertex t)) := by
    rw [stackVertex_castAdd, ← funext lowerHalfMap_apply, lowerHalfMap.image_convexHull,
      ← range_comp]
    simp only [Function.comp_def, lowerHalfMap_apply]
  have hu (t) : convexHull ℝ (range (F.stackVertex G (Fin.natAdd _ t))) =
      upperHalf '' convexHull ℝ (range (G.vertex t)) := by
    rw [stackVertex_natAdd, ← funext upperHalfMap_apply, upperHalfMap.image_convexHull,
      ← range_comp]
    simp only [Function.comp_def, upperHalfMap_apply]
  refine Foam.mem_region_iff.trans ⟨?_, ?_⟩
  · rintro ⟨t, rfl, ht⟩
    change z ∈ convexHull ℝ (range (F.stackVertex G t)) at ht
    induction t using Fin.addCases with
    | left t =>
      rw [hl] at ht
      obtain ⟨y, hy, h⟩ := ht
      exact .inl ⟨F.toFoam.facet t, rfl, y, Foam.mem_region_iff.2 ⟨t, rfl, hy⟩, h⟩
    | right t =>
      rw [hu] at ht
      obtain ⟨y, hy, h⟩ := ht
      exact .inr ⟨G.toFoam.facet t, rfl, y, Foam.mem_region_iff.2 ⟨t, rfl, hy⟩, h⟩
  · rintro (⟨g, rfl, y, hy, rfl⟩ | ⟨g, rfl, y, hy, rfl⟩) <;>
      obtain ⟨t, rfl, ht⟩ := Foam.mem_region_iff.1 hy
    · exact ⟨Fin.castAdd _ t, rfl, (hl t).superset ⟨y, ht, rfl⟩⟩
    · exact ⟨Fin.natAdd _ t, rfl, (hu t).superset ⟨y, ht, rfl⟩⟩

/-- Maps between the facets of two pairs of foams that agree over the web between them give a map
between the facets of the stacks. -/
private theorem exists_stackFacet {σ : Facet F.vertex → Facet F'.vertex}
    {τ : Facet G.vertex → Facet G'.vertex}
    (hσ : ∀ e, σ (F.toFoam.facet (F.topSide e).1) = F'.toFoam.facet (F'.topSide e).1)
    (hτ : ∀ e, τ (G.toFoam.facet (G.bottomSide e).1) = G'.toFoam.facet (G'.bottomSide e).1) :
    ∃ ρ : Facet (F.stackVertex G) → Facet (F'.stackVertex G'),
      (∀ f, ρ (F.lowerPart G f) = F'.lowerPart G' (σ f)) ∧
        ∀ g, ρ (F.upperPart G g) = F'.upperPart G' (τ g) := by
  refine ⟨Quot.lift (Fin.append (fun t => F'.lowerPart G' (σ (F.toFoam.facet t)))
    fun t => F'.upperPart G' (τ (G.toFoam.facet t))) fun _ _ h => F.append_eq_of_regularAdj G
      (fun _ _ h => ?_) (fun _ _ h => ?_) (fun e => ?_) h, fun f => ?_, fun g => ?_⟩
  · exact congrArg (fun f => F'.lowerPart G' (σ f)) (Quot.sound h)
  · exact congrArg (fun g => F'.upperPart G' (τ g)) (Quot.sound h)
  · rw [hσ, hτ]
    exact Quot.sound (F'.regularAdj_middle G' e)
  · induction f using Quot.ind with
    | _ t => exact Fin.append_left _ _ t
  · induction g using Quot.ind with
    | _ t => exact Fin.append_right _ _ t

/-- The facets of two stacks correspond if those of the parts do. -/
private theorem exists_stackFacetEquiv
    (hσ : ∀ e, σ (F.toFoam.facet (F.topSide e).1) = F'.toFoam.facet (F'.topSide e).1)
    (hτ : ∀ e, τ (G.toFoam.facet (G.bottomSide e).1) = G'.toFoam.facet (G'.bottomSide e).1) :
    ∃ ρ : Facet (F.stackVertex G) ≃ Facet (F'.stackVertex G'),
      (∀ f, ρ (F.lowerPart G f) = F'.lowerPart G' (σ f)) ∧
        ∀ g, ρ (F.upperPart G g) = F'.upperPart G' (τ g) := by
  obtain ⟨ρ, h1, h2⟩ := exists_stackFacet hσ hτ
  obtain ⟨ρ', h1', h2'⟩ := exists_stackFacet (F := F') (F' := F) (G := G') (G' := G)
    (σ := σ.symm) (τ := τ.symm) (fun e => by rw [← hσ, σ.symm_apply_apply])
      fun e => by rw [← hτ, τ.symm_apply_apply]
  have key {Γ₀ Γ₁ Γ₂ : PlaneWeb} {F : FoamBetween Γ₀ Γ₁} {G : FoamBetween Γ₁ Γ₂}
      {ρ : Facet (F.stackVertex G) → Facet (F.stackVertex G)}
      (h1 : ∀ f, ρ (F.lowerPart G f) = F.lowerPart G f)
      (h2 : ∀ g, ρ (F.upperPart G g) = F.upperPart G g) (x) : ρ x = x := by
    induction x using Quot.ind with
    | _ t =>
      induction t using Fin.addCases with
      | left t => exact h1 (F.toFoam.facet t)
      | right t => exact h2 (G.toFoam.facet t)
  exact ⟨⟨ρ, ρ', key (ρ := ρ' ∘ ρ) (fun f => by simp [h1, h1']) (fun g => by simp [h2, h2']),
    key (ρ := ρ ∘ ρ') (fun f => by simp [h1, h1']) (fun g => by simp [h2, h2'])⟩, h1, h2⟩

/-- The top side over a segment is the only one there. -/
private theorem eq_topSide {e : Fin Γ₁.numEdges} {r : F.toFoam.Side}
    (h : edge F.vertex r = edge F.vertex (F.topSide e)) : r = F.topSide e := by
  obtain ⟨e', he⟩ : ∃ e', r = F.topSide e' := F.exists_topSide.choose_spec.2.1 r
    (by obtain h | h := Foam.ends_of_edge_eq h <;> simp [h, F.topSide_spec])
    (by obtain h | h := Foam.ends_of_edge_eq h <;> simp [h, F.topSide_spec])
  rw [he] at h ⊢
  have := congrArg (Sym2.map Prod.fst) h
  simp only [edge, F.topSide_spec, Sym2.map_mk] at this
  rw [Γ₁.eq_of_ends this]

/-- The bottom side over a segment is the only one there. -/
private theorem eq_bottomSide {e : Fin Γ₁.numEdges} {r : G.toFoam.Side}
    (h : edge G.vertex r = edge G.vertex (G.bottomSide e)) : r = G.bottomSide e := by
  obtain ⟨e', he⟩ : ∃ e', r = G.bottomSide e' := (exists_bottomSide G).choose_spec.2.1 r
    (by obtain h | h := Foam.ends_of_edge_eq h <;> simp [h, G.bottomSide_spec])
    (by obtain h | h := Foam.ends_of_edge_eq h <;> simp [h, G.bottomSide_spec])
  rw [he] at h ⊢
  have := congrArg (Sym2.map Prod.fst) h
  simp only [edge, G.bottomSide_spec, Sym2.map_mk] at this
  rw [Γ₁.eq_of_ends (Sym2.eq_swap.trans (this.trans Sym2.eq_swap))]

/-- A foam between webs lies in the slab. -/
private theorem height_mem_of_mem_region {f : Facet F.vertex} {z : Space}
    (hz : z ∈ F.toFoam.region f) : z.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨t, -, ht⟩ := Foam.mem_region_iff.1 hz
  refine convexHull_min (t := {z : Space | z.2 ∈ Icc (0 : ℝ) 1}) ?_ ?_ ht
  · rintro _ ⟨k, rfl⟩
    exact F.height_mem t k
  · exact (convex_Icc 0 1).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ)

/-- The inner points of the triangles of a foam lie below the upper plane. -/
private theorem height_lt_one {t : Fin F.numTriangles} {z : Space}
    (hz : z ∈ openTriangle (F.vertex t)) : z.2 < 1 := by
  obtain ⟨y, h1, h2, rfl⟩ := hz
  obtain ⟨k, hk⟩ := F.exists_topSide.choose_spec.2.2 t
  have h3 : (∑ k, y k • F.vertex t k).2 = ∑ k, y k * (F.vertex t k).2 := by
    simp [Prod.snd_sum]
  rw [h3, ← h2]
  exact Finset.sum_lt_sum (fun j _ => mul_le_of_le_one_right (h1 j).le (F.height_mem t j).2)
    ⟨k, Finset.mem_univ k, mul_lt_of_lt_one_right (h1 k) ((F.height_mem t k).2.lt_of_ne hk)⟩

/-- The inner points of the triangles of a foam lie above the lower plane. -/
private theorem height_pos {t : Fin G.numTriangles} {z : Space}
    (hz : z ∈ openTriangle (G.vertex t)) : 0 < z.2 := by
  obtain ⟨y, h1, h2, rfl⟩ := hz
  obtain ⟨k, hk⟩ := (exists_bottomSide G).choose_spec.2.2 t
  have h3 : (∑ k, y k • G.vertex t k).2 = ∑ k, y k * (G.vertex t k).2 := by
    simp [Prod.snd_sum]
  rw [h3]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (h1 j).le (G.height_mem t j).1)
    ⟨k, Finset.mem_univ k, mul_pos (h1 k) ((G.height_mem t k).1.lt_of_ne' hk)⟩

/-- The decorations of corresponding facets of stacks agree. -/
private theorem stackDecoration_eq {ρ : Facet (F.stackVertex G) ≃ Facet (F'.stackVertex G')}
    (h1 : ∀ f, ρ (F.lowerPart G f) = F'.lowerPart G' (σ f))
    (h2 : ∀ g, ρ (F.upperPart G g) = F'.upperPart G' (τ g))
    (hF : ∀ f, F.thickness f = F'.thickness (σ f)) (hG : ∀ g, G.thickness g = G'.thickness (τ g))
    (hF' : ∀ f, (F'.decoration (σ f)).1 = MvPolynomial.rename (Fin.cast (hF f)) (F.decoration f).1)
    (hG' : ∀ g, (G'.decoration (τ g)).1 = MvPolynomial.rename (Fin.cast (hG g)) (G.decoration g).1)
    (f : Facet (F.stackVertex G)) (hf : F.stackThickness G f = F'.stackThickness G' (ρ f)) :
    (F'.stackDecoration G' (ρ f)).1 =
      MvPolynomial.rename (Fin.cast hf) (F.stackDecoration G f).1 := by
  rw [← coe_castDecoration, stackDecoration, stackDecoration, castDecoration_mul]
  exact congrArg Subtype.val (congrArg₂ (· * ·)
    (finprod_castDecoration h1 (F.stackThickness_lowerPart G) (F'.stackThickness_lowerPart G') hF
      hF' hf)
    (finprod_castDecoration h2 (F.stackThickness_upperPart G) (F'.stackThickness_upperPart G') hG
      hG' hf))

/-- Stacks are carried to stacks. -/
private theorem exists_isCarriedTo_stack (hh : FixesOutside h) (hh' : FixesOutside h')
    (e : F.toDecoratedFoam.IsCarriedTo F'.toDecoratedFoam h σ)
    (e' : G.toDecoratedFoam.IsCarriedTo G'.toDecoratedFoam h' τ) :
    ∃ ρ, (F.stack G).toDecoratedFoam.IsCarriedTo (F'.stack G').toDecoratedFoam
      (stackHomeo h h') ρ := by
  have hseg {p q : ℝ × ℝ} {c : ℝ} {z : Space} (hz : z ∈ openSegment ℝ (p, c) (q, c)) : z.2 = c := by
    obtain ⟨a, b, -, -, hab, rfl⟩ := hz
    change a * c + b * c = c
    rw [← add_mul, hab, one_mul]
  obtain ⟨ρ, h1, h2⟩ := exists_stackFacetEquiv (σ := σ) (τ := τ)
    (fun i => facet_eq_of_boundary e.toIsCarriedTo F'.embedded (fun _ => eq_topSide)
      (by rw [(F.topSide_spec i).1, (F'.topSide_spec i).1])
      (by rw [(F.topSide_spec i).2.1, (F'.topSide_spec i).2.1]) fun z hz => hh z (.inr (by
        rw [(F'.topSide_spec i).1, (F'.topSide_spec i).2.1] at hz
        exact (hseg hz).ge)))
    (fun i => facet_eq_of_boundary e'.toIsCarriedTo G'.embedded (fun _ => eq_bottomSide)
      (by rw [(G.bottomSide_spec i).1, (G'.bottomSide_spec i).1])
      (by rw [(G.bottomSide_spec i).2.1, (G'.bottomSide_spec i).2.1]) fun z hz => hh' z (.inl (by
        rw [(G'.bottomSide_spec i).1, (G'.bottomSide_spec i).2.1] at hz
        exact (hseg hz).le)))
  have hρ (f) : F'.stackThickness G' (ρ f) = F.stackThickness G f := by
    induction f using Quot.ind with
    | _ t =>
      induction t using Fin.addCases with
      | left t =>
        have := F'.stackThickness_lowerPart G' (σ (F.toFoam.facet t))
        rw [← h1, e.thickness_eq] at this
        exact this.symm.trans (F.stackThickness_lowerPart G (F.toFoam.facet t))
      | right t =>
        have := F'.stackThickness_upperPart G' (τ (G.toFoam.facet t))
        rw [← h2, e'.thickness_eq] at this
        exact this.symm.trans (F.stackThickness_upperPart G (G.toFoam.facet t))
  refine ⟨ρ, ⟨⟨fun f => ?_, hρ, fun t t' z hz hz' => ?_⟩, fun f => stackDecoration_eq h1 h2
    (fun f => (e.thickness_eq f).symm) (fun g => (e'.thickness_eq g).symm) e.decoration_eq
      e'.decoration_eq f (hρ f).symm⟩⟩
  · ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨g, rfl, y, hy, rfl⟩ | ⟨g, rfl, y, hy, rfl⟩ := mem_region_stack.1 hz
      · rw [stackHomeo_lower hh hh' (height_mem_of_mem_region hy).2]
        exact mem_region_stack.2 (.inl ⟨σ g, (h1 g).symm, _, e.mem_region_iff.2 hy, rfl⟩)
      · rw [stackHomeo_upper hh (height_mem_of_mem_region hy).1]
        exact mem_region_stack.2 (.inr ⟨τ g, (h2 g).symm, _, e'.mem_region_iff.2 hy, rfl⟩)
    · intro hz
      obtain ⟨g, hg, y, hy, rfl⟩ | ⟨g, hg, y, hy, rfl⟩ := mem_region_stack.1 hz
      · obtain ⟨g, rfl⟩ := σ.surjective g
        obtain ⟨y, rfl⟩ := h.surjective y
        have hy' := e.mem_region_iff.1 hy
        exact ⟨lowerHalf y,
          mem_region_stack.2 (.inl ⟨g, ρ.injective ((h1 g).trans hg), y, hy', rfl⟩),
          stackHomeo_lower hh hh' (height_mem_of_mem_region hy').2⟩
      · obtain ⟨g, rfl⟩ := τ.surjective g
        obtain ⟨y, rfl⟩ := h'.surjective y
        have hy' := e'.mem_region_iff.1 hy
        exact ⟨upperHalf y,
          mem_region_stack.2 (.inr ⟨g, ρ.injective ((h2 g).trans hg), y, hy', rfl⟩),
          stackHomeo_upper hh (height_mem_of_mem_region hy').1⟩
  · change z ∈ openTriangle (F.stackVertex G t) at hz
    change _ ∈ openTriangle (F'.stackVertex G' t') at hz'
    change ∀ᶠ y in 𝓝 z, 0 < det3 (F.stackVertex G t 1 - F.stackVertex G t 0)
      (F.stackVertex G t 2 - F.stackVertex G t 0) (y - z) →
        0 < det3 (F'.stackVertex G' t' 1 - F'.stackVertex G' t' 0)
          (F'.stackVertex G' t' 2 - F'.stackVertex G' t' 0) _
    induction t using Fin.addCases with
    | left t =>
      rw [stackVertex_castAdd] at hz ⊢
      obtain ⟨y, hy, rfl⟩ := mem_openTriangle_lowerHalf.1 hz
      have hy1 := height_lt_one hy
      rw [stackHomeo_lower hh hh' hy1.le] at hz'
      induction t' using Fin.addCases with
      | left t' =>
        rw [stackVertex_castAdd] at hz' ⊢
        obtain ⟨y', hy', h3⟩ := mem_openTriangle_lowerHalf.1 hz'
        rw [lowerHalf_injective h3] at hy'
        refine eventually_side_squeeze (S := lowerHomeo) det3_lowerHalf ?_ (e.side t t' y hy hy')
        filter_upwards [continuous_snd.continuousAt.eventually_lt_const hy1] with w hw
        exact stackHomeo_lower hh hh' hw.le
      | right t' =>
        rw [stackVertex_natAdd] at hz'
        obtain ⟨y', hy', h3⟩ := mem_openTriangle_upperHalf.1 hz'
        have h4 : (y'.2 + 1) / 2 = (h y).2 / 2 := congrArg Prod.snd h3
        linarith [height_pos hy', hh.height_le hy1.le]
    | right t =>
      rw [stackVertex_natAdd] at hz ⊢
      obtain ⟨y, hy, rfl⟩ := mem_openTriangle_upperHalf.1 hz
      have hy1 := height_pos hy
      rw [stackHomeo_upper hh hy1.le] at hz'
      induction t' using Fin.addCases with
      | left t' =>
        rw [stackVertex_castAdd] at hz'
        obtain ⟨y', hy', h3⟩ := mem_openTriangle_lowerHalf.1 hz'
        have h4 : y'.2 / 2 = ((h' y).2 + 1) / 2 := congrArg Prod.snd h3
        linarith [height_lt_one hy', hh'.height_nonneg hy1.le]
      | right t' =>
        rw [stackVertex_natAdd] at hz' ⊢
        obtain ⟨y', hy', h3⟩ := mem_openTriangle_upperHalf.1 hz'
        rw [upperHalf_injective h3] at hy'
        refine eventually_side_squeeze (S := upperHomeo) det3_upperHalf ?_ (e'.side t t' y hy hy')
        filter_upwards [continuous_snd.continuousAt.eventually_const_lt hy1] with w hw
        exact stackHomeo_upper hh hw.le
/-- The foams `F` and `F'` between two webs are ambiently homeomorphic: a homeomorphism of space
that fixes everything outside the open slab carries `F` to `F'`.  Isotopic foams are, by the end of
an isotopy that fixes everything outside the slab. -/
def AmbientlyHomeomorphic (F F' : FoamBetween Γ₀ Γ₁) : Prop :=
  ∃ h σ, FixesOutside h ∧ F.toDecoratedFoam.IsCarriedTo F'.toDecoratedFoam h σ

namespace AmbientlyHomeomorphic

/-- A foam is ambiently homeomorphic to itself. -/
theorem refl (F : FoamBetween Γ₀ Γ₁) : F.AmbientlyHomeomorphic F :=
  ⟨_, _, fun _ _ => rfl, .refl F.embedded⟩

/-- **Stacks of ambiently homeomorphic foams** are ambiently homeomorphic. -/
theorem stack (h : F.AmbientlyHomeomorphic F') (h' : G.AmbientlyHomeomorphic G') :
    (F.stack G).AmbientlyHomeomorphic (F'.stack G') := by
  obtain ⟨h, σ, hh, e⟩ := h
  obtain ⟨h', τ, hh', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := exists_isCarriedTo_stack hh hh' e e'
  exact ⟨_, ρ, hh.stack hh', hρ⟩

set_option maxSynthPendingDepth 3

variable (N : ℕ) (k : Type) [CommRing k]

/-- **Ambiently homeomorphic closed foams have the same evaluation.** -/
theorem polynomialValue_eq {F F' : FoamBetween PlaneWeb.empty PlaneWeb.empty}
    (h : F.AmbientlyHomeomorphic F') : F.polynomialValue N k = F'.polynomialValue N k := by
  obtain ⟨h, σ, -, e⟩ := h
  have h1 : F.integralValue N = F'.integralValue N :=
    F.integralValue_eq N F.isClosed_of_empty _
      ((F'.algebraMap_integralValue N F'.isClosed_of_empty).trans
        (e.evaluation_eq F.isClosed_of_empty F'.isClosed_of_empty F.embedded F'.embedded N).symm)
  exact Subtype.ext (congrArg (MvPolynomial.map (Int.castRingHom k)) (congrArg Subtype.val h1))

/-- Ambiently homeomorphic foams have the same class in the state space. -/
theorem foamClass_eq {F F' : FoamBetween PlaneWeb.empty Γ₀} (h : F.AmbientlyHomeomorphic F') :
    StateSpace.foamClass N k F = StateSpace.foamClass N k F' := by
  refine sub_eq_zero.1 (StateSpace.eq_zero_of_pairingWith N k fun G => ?_)
  rw [map_sub, sub_eq_zero, StateSpace.pairingWith_foamClass, StateSpace.pairingWith_foamClass]
  exact (h.stack (refl G)).polynomialValue_eq N k

/-- Ambiently homeomorphic foams give the same map of state spaces. -/
theorem foamMap_eq (h : F.AmbientlyHomeomorphic F') :
    StateSpace.foamMap N k F = StateSpace.foamMap N k F' := by
  let _ : Module (SymPoly N k) (StateSpace N k Γ₁) := Submodule.Quotient.module _
  refine StateSpace.linearMap_ext fun A => ?_
  rw [StateSpace.foamMap_foamClass, StateSpace.foamMap_foamClass]
  exact ((refl A).stack h).foamClass_eq N k

end AmbientlyHomeomorphic

end FoamBetween

end GlFoam
