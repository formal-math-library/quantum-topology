/-
A product foam over a web whose map is the identity.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackRegroup
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdivisionMaps
import Canon.FoamCategories.Lasagna.MoveFoams

/-!
# The product foam over a web

Two straight product foams over a web, stacked, form the trace of the constant isotopy.  The
straight foam carries every colouring to itself with a weight whose square is one, so the map of
the stack is the identity.

## Main results

* `FoamCat.exists_traceFoam_refl`: a trace of the constant isotopy with identity map.
-/

open GlFoam GlFoam.FoamBetween GlFoam.StateSpace Set

namespace FoamCat

set_option maxSynthPendingDepth 3

variable {N : ℕ} {k : Type} [CommRing k]

/-- The map of a stack is the composite of the maps. -/
theorem foamMap_stack {Γ Γ' Γ'' : PlaneWeb} (W : FoamBetween Γ Γ') (W' : FoamBetween Γ' Γ'') :
    foamMap N k (W.stack W') = (foamMap N k W').comp (foamMap N k W) := by
  refine linearMap_ext fun F => ?_
  simp only [LinearMap.comp_apply, foamMap_foamClass]
  have hpv : ∀ G : FoamBetween Γ'' PlaneWeb.empty,
      ((F.stack (W.stack W')).stack G).toDecoratedFoam.polynomialValue N k =
        (((F.stack W).stack W').stack G).toDecoratedFoam.polynomialValue N k := fun G => by
    have e : ((F.stack (W.stack W')).stack G).toDecoratedFoam.integralValue N =
        (((F.stack W).stack W').stack G).toDecoratedFoam.integralValue N :=
      DecoratedFoam.integralValue_eq _ N (FoamBetween.isClosed_stack _ G) _
        ((DecoratedFoam.algebraMap_integralValue _ N (FoamBetween.isClosed_stack _ G)).trans
          (FoamBetween.evaluation_stack_regroup G F W W' N).symm)
    exact Subtype.ext (congrArg (MvPolynomial.map (Int.castRingHom k)) (congrArg Subtype.val e))
  rw [foamClass, foamClass, Submodule.Quotient.eq, LinearMap.mem_ker]
  refine Finsupp.lhom_ext fun G b => ?_
  simp [foamPairing, hpv G]

/-- A foam that carries every colouring to itself, stacked with itself, has the identity as map:
its weights have square one. -/
theorem foamMap_stack_self {Γ : PlaneWeb} {W : FoamBetween Γ Γ}
    (hW : CarriesColourings (N := N) W fun γ => γ) :
    foamMap N k (W.stack W) = LinearMap.id := by
  classical
  rw [foamMap_stack]
  refine linearMap_ext fun F => ?_
  simp only [LinearMap.comp_apply, foamMap_foamClass, LinearMap.id_apply]
  refine foamClass_eq_of_colourVector (funext fun g => ?_)
  rw [colourVector_stack, colourVector_stack, Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct,
    Finset.sum_eq_single g]
  · by_cases hg : IsFillable g
    · obtain ⟨c, rfl⟩ := hW.exists_bottom g hg.isColouring
      have h := hW.colourMatrix_bottom c
      have h2 := transferWeight_sq W c hg
      rw [hW.squareWeight_eq_one, one_mul, hW.top_eq] at h2
      have h3 : transferWeight W c ^ 2 = 1 :=
        mul_right_cancel₀ ((webSquare_ne_zero_iff _).2 hg) (h2.trans (one_mul _).symm)
      rw [Matrix.mul_apply, Finset.sum_eq_single (W.bottomPigments c)
        (fun m _ hm => by rw [hW.colourMatrix_eq_zero hm, zero_mul]) (by simp), h, ← sq, h3,
        mul_one]
    · rw [colourVector_eq_zero F hg, zero_mul]
  · intro γ _ hne
    by_cases hγ : IsFillable γ
    · rw [Matrix.mul_apply, Finset.sum_eq_single γ
        (fun m _ hm => by rw [hW.colourMatrix_eq_zero hm, zero_mul]) (by simp),
        hW.colourMatrix_eq_zero (Ne.symm hne), mul_zero, mul_zero]
    · rw [colourVector_eq_zero F hγ, zero_mul]
  · simp

/-- A combination of three points lies in their hull. -/
theorem smul_add_smul_add_smul_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {A B C : E} (hA : A ∈ s) (hB : B ∈ s) (hC : C ∈ s) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : α + β + γ = 1) :
    α • A + β • B + γ • C ∈ convexHull ℝ s := by
  have := (convex_convexHull ℝ s).sum_mem (t := Finset.univ) (w := ![α, β, γ]) (z := ![A, B, C])
    (fun i _ => by fin_cases i <;> simp [hα, hβ, hγ]) (by simp [Fin.sum_univ_three, h])
    fun i _ => by fin_cases i <;> simp [subset_convexHull ℝ s hA, subset_convexHull ℝ s hB,
      subset_convexHull ℝ s hC]
  simpa [Fin.sum_univ_three] using this

/-- The four triangles of an upright rectangle cover it. -/
theorem prod_subset_iUnion_collarFan (a b : ℝ × ℝ) (z z' : ℝ) :
    segment ℝ a b ×ˢ segment ℝ z z' ⊆
      ⋃ j, convexHull ℝ (range (collarFan a b z z' j)) := by
  rintro x ⟨h1, h2⟩
  rw [segment_eq_image'] at h1 h2
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := h1
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := h2
  have hx : x = wallMap a b z z' (s, u) := by
    rw [wallMap_apply]
    exact Prod.ext hs.symm hu.symm
  simp only [mem_iUnion, range_collarFan, ← AffineMap.image_convexHull, hx]
  have hmem : ∀ j : Fin 4, ∀ (α β γ : ℝ), 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      (s, u) = α • squareCorner j + β • squareCorner (j + 1) + γ • squareCentre →
      ∃ j, wallMap a b z z' (s, u) ∈ wallMap a b z z' ''
        convexHull ℝ (range (quadFan squareCorner squareCentre j)) := fun j α β γ hα hβ hγ h e => by
    refine ⟨j, mem_image_of_mem _ ?_⟩
    rw [e]
    refine smul_add_smul_add_smul_mem_convexHull ?_ ?_ ?_ hα hβ hγ h <;>
      simp [range_quadFan]
  rcases le_total u s with h | h <;> rcases le_total (u + s) 1 with h' | h'
  · refine hmem 0 (1 - s - u) (s - u) (2 * u) (by linarith) (by linarith) (by linarith) (by ring) ?_
    simp [squareCorner, squareCentre]
    constructor <;> ring
  · refine hmem 1 (s - u) (u + s - 1) (2 * (1 - s)) (by linarith) (by linarith) (by linarith)
      (by ring) ?_
    simp [squareCorner, squareCentre]
    constructor <;> ring
  · refine hmem 3 (u - s) (1 - s - u) (2 * s) (by linarith) (by linarith) (by linarith)
      (by ring) ?_
    simp [squareCorner, squareCentre]
    constructor <;> ring
  · refine hmem 2 (s + u - 1) (u - s) (2 * (1 - u)) (by linarith) (by linarith) (by linarith)
      (by ring) ?_
    simp [squareCorner, squareCentre]
    constructor <;> ring

/-- The straight foam of a subdivision that cuts no segment fills the product of the web with the
interval. -/
theorem foamSupport_downFoam_renaming {Γ Γ' : PlaneWeb}
    {parent : Fin Γ'.numEdges → Fin Γ.numEdges} (h : IsSubdivision Γ Γ' parent)
    (hends : ∀ e', Γ'.tail e' = Γ.tail (parent e') ∧ Γ'.head e' = Γ.head (parent e')) :
    foamSupport h.downFoam = webSupport Γ ×ˢ Icc (0 : ℝ) 1 := by
  have hv : ∀ u : SubdivisionCell Γ Γ', h.downFoam.vertex (subdivisionCell Γ Γ' u) =
      ![rimTail Γ Γ' false u, rimHead Γ Γ' false u, fanApex Γ Γ' false (cellFan Γ Γ' parent u)] :=
    subdivisionVertex_cell (parent := parent) (rev := false)
  have hm : ∀ e, (2⁻¹ : ℝ) • Γ.tail e + (2⁻¹ : ℝ) • Γ.head e ∈
      segment ℝ (Γ.tail e) (Γ.head e) := fun e =>
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  refine Subset.antisymm (iUnion_subset fun t => ?_) ?_
  · obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
    rw [hv]
    obtain ⟨e, he⟩ : ∃ e, ∀ j, (![rimTail Γ Γ' false u, rimHead Γ Γ' false u,
        fanApex Γ Γ' false (cellFan Γ Γ' parent u)] j).1 ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
      rcases u with ⟨e, l⟩ | ⟨e', l⟩ | ⟨e, l⟩ | e'
      on_goal 2 => refine ⟨parent e', fun j => ?_⟩
      on_goal 4 => refine ⟨parent e', fun j => ?_⟩
      on_goal 1 => refine ⟨e, fun j => ?_⟩
      on_goal 3 => refine ⟨e, fun j => ?_⟩
      all_goals fin_cases j <;> try (fin_cases l)
      all_goals
        simp [cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish, PlaneWeb.segmentMiddle,
          hends, left_mem_segment, right_mem_segment, hm]
    refine (convexHull_min (t := segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Icc (0 : ℝ) 1) ?_
      ((convex_segment _ _).prod (convex_Icc _ _))).trans
      (prod_mono (subset_iUnion (fun e => segment ℝ (Γ.tail e) (Γ.head e)) e) subset_rfl)
    rintro _ ⟨j, rfl⟩
    refine ⟨he j, subdivision_mem_slab (Γ := Γ) (Γ' := Γ') (parent := parent) (rev := false) _ ?_⟩
    rw [← congrFun (subdivisionVertex_cell (Γ := Γ) (Γ' := Γ') (parent := parent) (rev := false) u) j]
    exact Finset.mem_image.2 ⟨(subdivisionCell Γ Γ' u, j), Finset.mem_univ _, rfl⟩
  · rintro x ⟨hx, hz⟩
    obtain ⟨e, he⟩ := mem_iUnion.1 hx
    obtain ⟨e', rfl, -⟩ := h.exists_first e
    have key : ∀ (a b : ℝ × ℝ) (z z' : ℝ) (w : Fin 4 → SubdivisionCell Γ Γ'),
        segment ℝ a b = segment ℝ (Γ.tail (parent e')) (Γ.head (parent e')) →
        x.2 ∈ segment ℝ z z' →
        (∀ j, range (collarFan a b z z' j) ⊆
          range (h.downFoam.vertex (subdivisionCell Γ Γ' (w j)))) →
        x ∈ foamSupport h.downFoam := fun a b z z' w hab hz' hsub => by
      obtain ⟨j, hj⟩ := mem_iUnion.1
        (prod_subset_iUnion_collarFan a b z z' (show x ∈ segment ℝ a b ×ˢ segment ℝ z z' from
          ⟨hab ▸ he, hz'⟩))
      exact mem_iUnion.2 ⟨_, convexHull_mono (hsub j) hj⟩
    rcases le_total x.2 (1 / 3) with h1 | h1
    · refine key (Γ.head (parent e')) (Γ.tail (parent e')) 0 (1 / 3)
        (fun j => .inl (parent e', j)) (segment_symm ℝ _ _)
        (by rw [segment_eq_Icc (by norm_num)]; exact ⟨hz.1, h1⟩) fun j => ?_
      rintro _ ⟨l, rfl⟩
      rw [hv]
      fin_cases j <;> fin_cases l <;>
        simp [collarFan, rimTail, rimHead, fanApex, cellFan, fanStart, fanFinish,
          PlaneWeb.segmentMiddle, subdivisionLevel, add_comm]
    rcases le_total x.2 (2 / 3) with h2 | h2
    · refine key (Γ.head (parent e')) (Γ.tail (parent e')) (1 / 3) (2 / 3)
        ![.inr (.inr (.inl (parent e', 0))), .inr (.inr (.inl (parent e', 1))),
          .inr (.inr (.inr e')), .inr (.inr (.inl (parent e', 2)))] (segment_symm ℝ _ _)
        (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩) fun j => ?_
      rintro _ ⟨l, rfl⟩
      rw [hv]
      fin_cases j <;> fin_cases l <;>
        simp [collarFan, rimTail, rimHead, fanApex, cellFan, fanStart, fanFinish,
          PlaneWeb.segmentMiddle, subdivisionLevel, add_comm, hends]
    · refine key (Γ.tail (parent e')) (Γ.head (parent e')) 1 (2 / 3)
        (fun j => .inr (.inl (e', j))) rfl
        (by rw [segment_symm, segment_eq_Icc (by norm_num)]; exact ⟨h2, hz.2⟩) fun j => ?_
      rintro _ ⟨l, rfl⟩
      rw [hv]
      fin_cases j <;> fin_cases l <;>
        simp [collarFan, rimTail, rimHead, fanApex, cellFan, fanStart, fanFinish,
          PlaneWeb.segmentMiddle, subdivisionLevel, add_comm, hends]

/-- The straight product foam fills the product of the web with the interval. -/
theorem foamSupport_downFoam_refl (Γ : PlaneWeb) :
    foamSupport (IsSubdivision.refl Γ).downFoam = webSupport Γ ×ˢ Icc (0 : ℝ) 1 :=
  foamSupport_downFoam_renaming _ fun _ => ⟨rfl, rfl⟩

/-- The support of a stack. -/
theorem foamSupport_stack {Γ Γ' Γ'' : PlaneWeb} (W : FoamBetween Γ Γ') (W' : FoamBetween Γ' Γ'') :
    foamSupport (W.stack W') = lowerHalf '' foamSupport W ∪ upperHalf '' foamSupport W' := by
  let lo : (ℝ × ℝ) × ℝ →ᵃ[ℝ] (ℝ × ℝ) × ℝ :=
    ((LinearMap.fst ℝ (ℝ × ℝ) ℝ).prod ((1 / 2 : ℝ) • LinearMap.snd ℝ (ℝ × ℝ) ℝ)).toAffineMap
  let hi : (ℝ × ℝ) × ℝ →ᵃ[ℝ] (ℝ × ℝ) × ℝ :=
    lo + AffineMap.const ℝ ((ℝ × ℝ) × ℝ) (((0, 0), 1 / 2) : (ℝ × ℝ) × ℝ)
  have hlo : (lo : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) = lowerHalf := funext fun v => by
    simp [lo, lowerHalf, div_eq_inv_mul]
  have hhi : (hi : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) = upperHalf := funext fun v => by
    simp [hi, lo, upperHalf, Prod.ext_iff]
    ring
  simp only [foamSupport, image_iUnion, ← hlo, ← hhi, AffineMap.image_convexHull, ← range_comp]
  rw [hlo, hhi]
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro ⟨t, ht⟩
    revert ht
    refine Fin.addCases (fun t ht => ?_) (fun t ht => ?_) t
    · exact Or.inl ⟨t, by simpa [FoamBetween.stack, FoamBetween.stackVertex, Function.comp_def]
        using ht⟩
    · exact Or.inr ⟨t, by simpa [FoamBetween.stack, FoamBetween.stackVertex, Function.comp_def]
        using ht⟩
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact ⟨Fin.castAdd W'.numTriangles t,
        by simpa [FoamBetween.stack, FoamBetween.stackVertex, Function.comp_def] using ht⟩
    · exact ⟨Fin.natAdd W.numTriangles t,
        by simpa [FoamBetween.stack, FoamBetween.stackVertex, Function.comp_def] using ht⟩

/-- Stacks of undecorated foams are undecorated. -/
theorem isUndecorated_stack {Γ Γ' Γ'' : PlaneWeb} {W : FoamBetween Γ Γ'}
    {W' : FoamBetween Γ' Γ''} (hW : IsUndecorated W) (hW' : IsUndecorated W') :
    IsUndecorated (W.stack W') := fun f => by
  have hcast : ∀ {l l' : ℕ} (h : l = l'), castDecoration h 1 = 1 := by
    rintro l _ rfl
    rfl
  show W.stackDecoration W' f = 1
  unfold FoamBetween.stackDecoration
  have h1 : ∀ g, W.decoration g = 1 := hW
  have h2 : ∀ g, W'.decoration g = 1 := hW'
  simp only [h1, h2, hcast, finprod_one, mul_one]

/-- **The identity foam.**  Every web has a trace of the constant isotopy whose map is the
identity. -/
theorem exists_traceFoam_refl (Γ : PlaneWeb) : ∃ W : FoamBetween Γ Γ,
    IsTraceFoam PlaneIsotopy.refl W ∧
      ∀ (N : ℕ) (k : Type) [CommRing k], foamMap N k W = LinearMap.id := by
  set T := (IsSubdivision.refl Γ).downFoam with hT
  refine ⟨T.stack T, ⟨isUndecorated_stack (fun _ => rfl) (fun _ => rfl), ?_⟩, fun N k _ => ?_⟩
  · rw [foamSupport_stack, hT, foamSupport_downFoam_refl]
    ext ⟨x, z⟩
    constructor
    · rintro (⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩ | ⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩) <;>
        simp only [lowerHalf, upperHalf, Prod.ext_iff] at e <;>
        refine ⟨⟨by linarith [e.2, hb.1, hb.2], by linarith [e.2, hb.1, hb.2]⟩, ?_⟩ <;>
        exact ⟨a, ha, Prod.ext e.1.1 e.1.2⟩
    · rintro ⟨⟨h0, h1⟩, y, hy, e⟩
      rcases le_total z (1 / 2) with h | h
      · exact Or.inl ⟨(y, 2 * z), ⟨hy, by linarith, by linarith⟩,
          Prod.ext e (show 2 * z / 2 = z by ring)⟩
      · exact Or.inr ⟨(y, 2 * z - 1), ⟨hy, by linarith, by linarith⟩,
          Prod.ext e (show (2 * z - 1 + 1) / 2 = z by ring)⟩
  · exact foamMap_stack_self (IsSubdivision.refl Γ).carriesColourings_down

end FoamCat
