/-
The sphere of two successive membranes round one quadrilateral.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsFlow
import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeMove

/-!
# The sphere of two successive membranes

In a closed stack through two successive steps round one quadrilateral the two membranes and the
walls over the sides of the middle web make up a sphere.  Where the two membranes have different
pigments it is a component of the bichrome surface of these.

* `GlFoam.sphereFans`, `GlFoam.stepSphere`: the sphere.
* `GlFoam.isKempeClosed_stepSphere`: it is a union of components.
-/

namespace GlFoam

open Triangulation

/-- Where the lower triangles of a stack lie. -/
theorem stack_vertex_lower {Δ₀ Δ₁ Δ₂ : PlaneWeb} (F : FoamBetween Δ₀ Δ₁) (G : FoamBetween Δ₁ Δ₂)
    (t : Fin F.numTriangles) (k : Fin 3) :
    (F.stack G).vertex (Fin.castAdd G.numTriangles t) k = lowerHalf (F.vertex t k) :=
  (F.isTransport_lower G).vertex_eq t k

/-- Where the upper triangles of a stack lie. -/
theorem stack_vertex_upper {Δ₀ Δ₁ Δ₂ : PlaneWeb} (F : FoamBetween Δ₀ Δ₁) (G : FoamBetween Δ₁ Δ₂)
    (t : Fin G.numTriangles) (k : Fin 3) :
    (F.stack G).vertex (Fin.natAdd F.numTriangles t) k = upperHalf (G.vertex t k) :=
  (F.isTransport_upper G).vertex_eq t k

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (h₁ : IsSquareStep Γ₀ Γ₁ P)
  (h₂ : IsSquareStep Γ₁ Γ₂ P) (F : FoamBetween PlaneWeb.empty Γ₀)
  (G : FoamBetween Γ₂ PlaneWeb.empty) {N : ℕ}

/-- A closed foam through two successive steps. -/
noncomputable abbrev twoStepFoam : FoamBetween PlaneWeb.empty PlaneWeb.empty :=
  ((F.stack (FoamBetween.membrane h₁)).stack (FoamBetween.membrane h₂)).stack G

/-- The fans of the two membrane foams as triangles of the closed foam through them. -/
noncomputable def stepTriangle :
    MembraneFanIndex Γ₀ Γ₁ ⊕ MembraneFanIndex Γ₁ Γ₂ → Fin 4 →
      Fin (twoStepFoam h₁ h₂ F G).numTriangles
  | Sum.inl f, j => Fin.castAdd G.numTriangles (Fin.castAdd (membraneSize Γ₁ Γ₂)
      (Fin.natAdd F.numTriangles (membraneFan Γ₀ Γ₁ f j)))
  | Sum.inr f, j => Fin.castAdd G.numTriangles
      (Fin.natAdd (F.numTriangles + membraneSize Γ₀ Γ₁) (membraneFan Γ₁ Γ₂ f j))

/-- The colouring of the first membrane foam. -/
noncomputable def firstStepColouring (c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam) :
    Colouring N (membraneFoam h₁) :=
  F.upperColouring (FoamBetween.membrane h₁)
    ((F.stack (FoamBetween.membrane h₁)).lowerColouring (FoamBetween.membrane h₂)
      (((F.stack (FoamBetween.membrane h₁)).stack (FoamBetween.membrane h₂)).lowerColouring G c))

/-- The colouring of the second membrane foam. -/
noncomputable def secondStepColouring (c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam) :
    Colouring N (membraneFoam h₂) :=
  (F.stack (FoamBetween.membrane h₁)).upperColouring (FoamBetween.membrane h₂)
    (((F.stack (FoamBetween.membrane h₁)).stack (FoamBetween.membrane h₂)).lowerColouring G c)

/-- The two steps agree on the middle web. -/
theorem topPigments_firstStepColouring (c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam) :
    (FoamBetween.membrane h₁).topPigments (firstStepColouring h₁ h₂ F G c) =
      (FoamBetween.membrane h₂).bottomPigments (secondStepColouring h₁ h₂ F G c) :=
  (F.topPigments_stack (FoamBetween.membrane h₁) _).symm.trans
    ((F.stack (FoamBetween.membrane h₁)).topPigments_lowerColouring (FoamBetween.membrane h₂) _)

/-- The pigments of a fan of the first step. -/
theorem pigments_stepTriangle_inl (c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam)
    (f : MembraneFanIndex Γ₀ Γ₁) (j : Fin 4) :
    c.pigments (stepTriangle h₁ h₂ F G (Sum.inl f) j) =
      (firstStepColouring h₁ h₂ F G c).pigments (membraneFan Γ₀ Γ₁ f 0) :=
  (pigments_membraneFan h₁ (firstStepColouring h₁ h₂ F G c) f j :)

/-- The pigments of a fan of the second step. -/
theorem pigments_stepTriangle_inr (c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam)
    (f : MembraneFanIndex Γ₁ Γ₂) (j : Fin 4) :
    c.pigments (stepTriangle h₁ h₂ F G (Sum.inr f) j) =
      (secondStepColouring h₁ h₂ F G c).pigments (membraneFan Γ₁ Γ₂ f 0) :=
  (pigments_membraneFan h₂ (secondStepColouring h₁ h₂ F G c) f j :)

/-- Where a fan of either step lies in the closed foam. -/
theorem vertex_stepTriangle (x : MembraneFanIndex Γ₀ Γ₁ ⊕ MembraneFanIndex Γ₁ Γ₂) (j : Fin 4)
    (l : Fin 3) :
    (twoStepFoam h₁ h₂ F G).vertex (stepTriangle h₁ h₂ F G x j) l = match x with
      | Sum.inl f => lowerHalf (lowerHalf
          (upperHalf (membraneVertex Γ₀ Γ₁ P (membraneFan Γ₀ Γ₁ f j) l)))
      | Sum.inr f => lowerHalf (upperHalf (membraneVertex Γ₁ Γ₂ P (membraneFan Γ₁ Γ₂ f j) l)) := by
  rcases x with f | f
  · exact (stack_vertex_lower ((F.stack (FoamBetween.membrane h₁)).stack (FoamBetween.membrane h₂))
      G (Fin.castAdd _ (Fin.natAdd _ (membraneFan Γ₀ Γ₁ f j))) l).trans (congrArg lowerHalf
        ((stack_vertex_lower (F.stack (FoamBetween.membrane h₁)) (FoamBetween.membrane h₂)
          (Fin.natAdd _ (membraneFan Γ₀ Γ₁ f j)) l).trans (congrArg lowerHalf
            (stack_vertex_upper F (FoamBetween.membrane h₁) (membraneFan Γ₀ Γ₁ f j) l))))
  · exact (stack_vertex_lower ((F.stack (FoamBetween.membrane h₁)).stack (FoamBetween.membrane h₂))
      G (Fin.natAdd _ (membraneFan Γ₁ Γ₂ f j)) l).trans (congrArg lowerHalf
        (stack_vertex_upper (F.stack (FoamBetween.membrane h₁)) (FoamBetween.membrane h₂)
          (membraneFan Γ₁ Γ₂ f j) l))

/-- Every triangle of the closed foam lies in one of the four layers. -/
theorem twoStepFoam_cases (t : Fin (twoStepFoam h₁ h₂ F G).numTriangles) :
    (∃ u, t = Fin.castAdd G.numTriangles (Fin.castAdd (membraneSize Γ₁ Γ₂)
        (Fin.castAdd (membraneSize Γ₀ Γ₁) u))) ∨
      (∃ x j, t = stepTriangle h₁ h₂ F G x j) ∨
        ∃ u, t = Fin.natAdd (F.numTriangles + membraneSize Γ₀ Γ₁ + membraneSize Γ₁ Γ₂) u := by
  induction t using Fin.addCases with
  | right u => exact Or.inr (Or.inr ⟨u, rfl⟩)
  | left u =>
    induction u using Fin.addCases with
    | right u =>
      obtain ⟨f, j, rfl⟩ := membraneFan_surjective u
      exact Or.inr (Or.inl ⟨Sum.inr f, j, rfl⟩)
    | left u =>
      induction u using Fin.addCases with
      | left u => exact Or.inl ⟨u, rfl⟩
      | right u =>
        obtain ⟨f, j, rfl⟩ := membraneFan_surjective u
        exact Or.inr (Or.inl ⟨Sum.inl f, j, rfl⟩)

/-- The fans of the two steps differ. -/
theorem stepTriangle_injective {x y : MembraneFanIndex Γ₀ Γ₁ ⊕ MembraneFanIndex Γ₁ Γ₂}
    {j k : Fin 4} (e : stepTriangle h₁ h₂ F G x j = stepTriangle h₁ h₂ F G y k) :
    x = y ∧ j = k := by
  rcases x with f | f <;> rcases y with g | g
  · obtain ⟨rfl, rfl⟩ := membraneFan_injective (Fin.natAdd_injective _ _
      (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ e)))
    exact ⟨rfl, rfl⟩
  · have hv : F.numTriangles + (membraneFan Γ₀ Γ₁ f j : ℕ) =
        F.numTriangles + membraneSize Γ₀ Γ₁ + (membraneFan Γ₁ Γ₂ g k : ℕ) :=
      congrArg Fin.val (Fin.castAdd_injective _ _ e)
    have := (membraneFan Γ₀ Γ₁ f j).isLt
    omega
  · have hv : F.numTriangles + membraneSize Γ₀ Γ₁ + (membraneFan Γ₁ Γ₂ f j : ℕ) =
        F.numTriangles + (membraneFan Γ₀ Γ₁ g k : ℕ) :=
      congrArg Fin.val (Fin.castAdd_injective _ _ e)
    have := (membraneFan Γ₀ Γ₁ g k).isLt
    omega
  · obtain ⟨rfl, rfl⟩ := membraneFan_injective (Fin.natAdd_injective _ _
      (Fin.castAdd_injective _ _ e))
    exact ⟨rfl, rfl⟩

open Classical in
/-- The segments of a web that are sides of the quadrilateral. -/
noncomputable def sideSegments (Γ : PlaneWeb) (P : Fin 4 → ℝ × ℝ) : Finset (Fin Γ.numEdges) :=
  Finset.univ.filter fun e => IsSide P (Γ.tail e) (Γ.head e)

/-- The fans of the sphere: the membranes and the walls over the sides in the middle. -/
noncomputable def sphereFans (Γ₀ Γ₁ Γ₂ : PlaneWeb) (P : Fin 4 → ℝ × ℝ) :
    Finset (MembraneFanIndex Γ₀ Γ₁ ⊕ MembraneFanIndex Γ₁ Γ₂) :=
  ((∅ : Finset (Fin Γ₀.numEdges)).disjSum ((sideSegments Γ₁ P).disjSum Finset.univ)).disjSum
    ((sideSegments Γ₁ P).disjSum ((∅ : Finset (Fin Γ₂.numEdges)).disjSum Finset.univ))

/-- The sphere of the two membranes and the walls between them. -/
noncomputable def stepSphere : Finset (Fin (twoStepFoam h₁ h₂ F G).numTriangles) :=
  (sphereFans Γ₀ Γ₁ Γ₂ P ×ˢ Finset.univ).image fun x => stepTriangle h₁ h₂ F G x.1 x.2

/-- A fan lies in the sphere as one. -/
theorem stepTriangle_mem_stepSphere {x : MembraneFanIndex Γ₀ Γ₁ ⊕ MembraneFanIndex Γ₁ Γ₂}
    {j : Fin 4} :
    stepTriangle h₁ h₂ F G x j ∈ stepSphere h₁ h₂ F G ↔ x ∈ sphereFans Γ₀ Γ₁ Γ₂ P := by
  simp only [stepSphere, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
    Prod.exists]
  exact ⟨fun ⟨a, b, ha, e⟩ => (stepTriangle_injective h₁ h₂ F G e).1 ▸ ha,
    fun hx => ⟨x, j, hx, rfl⟩⟩

/-- Whether a point of the first step is a point of the sphere. -/
def IsNearFirst (Γ₀ Γ₁ : PlaneWeb) (P : Fin 4 → ℝ × ℝ) (z : (ℝ × ℝ) × ℝ) : Prop :=
  (∃ k, z.1 = P k ∧ (z.2 = 1 / 2 ∨ z.2 = 1)) ∨
    z = fanCentre Γ₀ Γ₁ P (Sum.inr (Sum.inr ())) ∨
      ∃ e ∈ sideSegments Γ₁ P, z = fanCentre Γ₀ Γ₁ P (Sum.inr (Sum.inl e))

/-- Whether a point of the second step is a point of the sphere. -/
def IsNearSecond (Γ₁ Γ₂ : PlaneWeb) (P : Fin 4 → ℝ × ℝ) (z : (ℝ × ℝ) × ℝ) : Prop :=
  (∃ k, z.1 = P k ∧ (z.2 = 0 ∨ z.2 = 1 / 2)) ∨
    z = fanCentre Γ₁ Γ₂ P (Sum.inr (Sum.inr ())) ∨
      ∃ e ∈ sideSegments Γ₁ P, z = fanCentre Γ₁ Γ₂ P (Sum.inl e)

/-- The ends of a side are corners. -/
theorem exists_corner_of_isSide {a b : ℝ × ℝ} (h : IsSide P a b) :
    (∃ k, a = P k) ∧ ∃ k, b = P k := by
  obtain ⟨k, hk⟩ := h
  rcases Sym2.eq_iff.1 hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [⟨⟨k, h₁.symm⟩, ⟨k + 1, h₂.symm⟩⟩, ⟨⟨k + 1, h₂.symm⟩, ⟨k, h₁.symm⟩⟩]

open Classical in
/-- The points of the sphere. -/
theorem exists_near_of_mem_stepSphere {t : Fin (twoStepFoam h₁ h₂ F G).numTriangles}
    (ht : t ∈ stepSphere h₁ h₂ F G) (l : Fin 3) :
    (∃ z, IsNearFirst Γ₀ Γ₁ P z ∧
        (twoStepFoam h₁ h₂ F G).vertex t l = lowerHalf (lowerHalf (upperHalf z))) ∨
      ∃ z, IsNearSecond Γ₁ Γ₂ P z ∧
        (twoStepFoam h₁ h₂ F G).vertex t l = lowerHalf (upperHalf z) := by
  obtain ⟨⟨x, j⟩, hx, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨hx, -⟩ := Finset.mem_product.1 hx
  dsimp only at hx ⊢
  have hends : ∀ e ∈ sideSegments Γ₁ P, (∃ k, Γ₁.tail e = P k) ∧ ∃ k, Γ₁.head e = P k :=
    fun e he => exists_corner_of_isSide (Finset.mem_filter.1 he).2
  rw [vertex_stepTriangle]
  rcases x with f | f
  · refine Or.inl ⟨_, ?_, rfl⟩
    rw [membraneVertex_membraneFan]
    obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    all_goals rcases f with e | e | u
    all_goals simp only [sphereFans, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      Finset.notMem_empty] at hx
    all_goals first
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr ⟨e, hx, rfl⟩)
      | exact Or.inl ⟨_, rfl, Or.inl rfl⟩
      | (obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hends e hx
         obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
         all_goals first
          | exact Or.inl ⟨a, ha, Or.inr rfl⟩
          | exact Or.inl ⟨a, ha, Or.inl rfl⟩
          | exact Or.inl ⟨b, hb, Or.inr rfl⟩
          | exact Or.inl ⟨b, hb, Or.inl rfl⟩)
  · refine Or.inr ⟨_, ?_, rfl⟩
    rw [membraneVertex_membraneFan]
    obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    all_goals rcases f with e | e | u
    all_goals simp only [sphereFans, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      Finset.notMem_empty] at hx
    all_goals first
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr ⟨e, hx, rfl⟩)
      | exact Or.inl ⟨_, rfl, Or.inr rfl⟩
      | (obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hends e hx
         obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
         all_goals first
          | exact Or.inl ⟨a, ha, Or.inr rfl⟩
          | exact Or.inl ⟨a, ha, Or.inl rfl⟩
          | exact Or.inl ⟨b, hb, Or.inr rfl⟩
          | exact Or.inl ⟨b, hb, Or.inl rfl⟩)

/-- The heights of the points of the sphere in the first step. -/
theorem height_of_isNearFirst {z : (ℝ × ℝ) × ℝ} (hz : IsNearFirst Γ₀ Γ₁ P z) :
    1 / 2 ≤ z.2 ∧ z.2 ≤ 1 ∧ (z.2 = 1 → ∃ k, z = (P k, 1)) := by
  revert hz
  rintro (⟨k, h, hz | hz⟩ | rfl | ⟨e, -, rfl⟩)
  · exact ⟨hz ▸ le_rfl, by rw [hz]; norm_num, fun e => absurd (hz.symm.trans e) (by norm_num)⟩
  · exact ⟨by rw [hz]; norm_num, hz ▸ le_rfl, fun _ => ⟨k, Prod.ext h hz⟩⟩
  all_goals norm_num [fanCentre]

/-- The heights of the points of the sphere in the second step. -/
theorem height_of_isNearSecond {z : (ℝ × ℝ) × ℝ} (hz : IsNearSecond Γ₁ Γ₂ P z) :
    0 ≤ z.2 ∧ z.2 ≤ 1 / 2 ∧ (z.2 = 0 → ∃ k, z = (P k, 0)) := by
  revert hz
  rintro (⟨k, h, hz | hz⟩ | rfl | ⟨e, -, rfl⟩)
  · exact ⟨hz ▸ le_rfl, by rw [hz]; norm_num, fun _ => ⟨k, Prod.ext h hz⟩⟩
  · exact ⟨by rw [hz]; norm_num, hz ▸ le_rfl, fun e => absurd (hz.symm.trans e) (by norm_num)⟩
  all_goals norm_num [fanCentre]

/-- A fan with a point over a corner of the quadrilateral stands over a segment there. -/
theorem ends_of_vertex_eq_corner {f : MembraneFanIndex Γ₀ Γ₁} {j : Fin 4} {l : Fin 3} {k : Fin 4}
    {z : (ℝ × ℝ) × ℝ}
    (hz : z.1 = P k ∧ (z.2 = 0 ∨ z.2 = 1 / 2 ∨ z.2 = 1))
    (he : membraneVertex Γ₀ Γ₁ P (membraneFan Γ₀ Γ₁ f j) l = z) :
    match f with
      | Sum.inl e => Γ₀.tail e = P k ∨ Γ₀.head e = P k
      | Sum.inr (Sum.inl e) => Γ₁.tail e = P k ∨ Γ₁.head e = P k
      | Sum.inr (Sum.inr _) => True := by
  subst he
  rw [membraneVertex_membraneFan] at hz
  obtain ⟨h₀, h₁'⟩ := hz
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  all_goals rcases f with e | e | u
  all_goals
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals first
    | trivial
    | exact Or.inl h₀
    | exact Or.inr h₀
    | exfalso
      simp [fanCentre, fanCorner] at h₁' h₀
      norm_num at h₁' 

/-- A point at the centre of a fan is a point of that fan only. -/
theorem fan_eq_of_vertex_eq_centre {Δ Δ' : PlaneWeb} (h : IsSquareStep Δ Δ' P)
    {f i : MembraneFanIndex Δ Δ'} {j : Fin 4} {l : Fin 3}
    (he : membraneVertex Δ Δ' P (membraneFan Δ Δ' f j) l = fanCentre Δ Δ' P i) : f = i := by
  rw [membraneVertex_membraneFan] at he
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  · exact absurd (id he : fanCorner Δ Δ' P f j = _).symm (fanCentre_ne_corner h _ _ _)
  · exact absurd (id he : fanCorner Δ Δ' P f (j + 1) = _).symm (fanCentre_ne_corner h _ _ _)
  · exact fanCentre_injective he

variable {p q : Fin N} (c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam)
  (hp : (firstStepColouring h₁ h₂ F G c).pigments (membraneFan Γ₀ Γ₁ (Sum.inr (Sum.inr ())) 0) =
    {p})
  (hq : (secondStepColouring h₁ h₂ F G c).pigments (membraneFan Γ₁ Γ₂ (Sum.inr (Sum.inr ())) 0) =
    {q})
  (hdir : ∀ a b, ¬ (Γ₀.tail a = Γ₂.head b ∧ Γ₀.head a = Γ₂.tail b))
include hp hq hdir

/-- **The sphere is a union of components** of the bichrome surface of the two pigments of the
membranes. -/
theorem isKempeClosed_stepSphere : c.IsKempeClosed p q (stepSphere h₁ h₂ F G) := by
  classical
  set c₁ := firstStepColouring h₁ h₂ F G c with hc₁
  set c₂ := secondStepColouring h₁ h₂ F G c with hc₂
  have hmid := topPigments_firstStepColouring h₁ h₂ F G c
  obtain ⟨hpq, hflow⟩ := pigmentFlow_two_steps h₁ h₂ c₁ c₂ hmid hp hq hdir
  have hcol₁ := (FoamBetween.membrane h₁).isColouring_topPigments c₁
  have hside : ∀ e ∈ sideSegments Γ₁ P,
      ¬ (p ∈ (FoamBetween.membrane h₁).topPigments c₁ e ↔
        q ∈ (FoamBetween.membrane h₁).topPigments c₁ e) := fun e he => by
    obtain ⟨k, hk⟩ := (Finset.mem_filter.1 he).2
    obtain ⟨e', he', hb⟩ := (Γ₁.pigmentFlow_ne_iff _ p q _ _).1 (hflow k).2.1
    obtain rfl : e' = e := Γ₁.eq_of_ends (he'.trans hk)
    exact hb
  have h₀ : ∀ {k e}, (Γ₀.tail e = P k ∨ Γ₀.head e = P k) →
      (p ∈ c₁.pigments (membraneFan Γ₀ Γ₁ (Sum.inl e) 0) ↔
        q ∈ c₁.pigments (membraneFan Γ₀ Γ₁ (Sum.inl e) 0)) := fun {k e} he => by
    rw [← bottomPigments_membrane]
    refine not_bichrome_of_corner ((FoamBetween.membrane h₁).isColouring_bottomPigments c₁)
      (fun k => (hflow k).1) (fun a b ha hb ha' hb' => Γ₀.eq_of_ends ?_) he
    exact h₁.eq_of_not_side (x := Sum.inl a) (y := Sum.inl b) ha hb ha' hb'
  have h₂' : ∀ {k e}, (Γ₂.tail e = P k ∨ Γ₂.head e = P k) →
      (p ∈ c₂.pigments (membraneFan Γ₁ Γ₂ (Sum.inr (Sum.inl e)) 0) ↔
        q ∈ c₂.pigments (membraneFan Γ₁ Γ₂ (Sum.inr (Sum.inl e)) 0)) := fun {k e} he => by
    rw [← topPigments_membrane]
    refine not_bichrome_of_corner ((FoamBetween.membrane h₂).isColouring_topPigments c₂)
      (fun k => (hflow k).2.2) (fun a b ha hb ha' hb' => Γ₂.eq_of_ends ?_) he
    exact h₂.eq_of_not_side (x := Sum.inr a) (y := Sum.inr b) ha hb ha' hb'
  have hfirst : ∀ f j l z, IsNearFirst Γ₀ Γ₁ P z →
      membraneVertex Γ₀ Γ₁ P (membraneFan Γ₀ Γ₁ f j) l = z →
      ¬ (p ∈ c₁.pigments (membraneFan Γ₀ Γ₁ f 0) ↔ q ∈ c₁.pigments (membraneFan Γ₀ Γ₁ f 0)) →
      Sum.inl f ∈ sphereFans Γ₀ Γ₁ Γ₂ P := by
    intro f j l z hz hv hb
    rcases hz with ⟨k, hk, hh⟩ | rfl | ⟨e, he, rfl⟩
    · have := ends_of_vertex_eq_corner ⟨hk, Or.inr hh⟩ hv
      rcases f with e | e | u
      · exact absurd (h₀ this) hb
      · rw [← topPigments_membrane] at hb
        simpa [sphereFans, sideSegments] using
          isSide_of_bichrome hcol₁ h₁.corner_injective (fun k => (hflow k).2.1) this hb
      · simp [sphereFans]
    · rw [fan_eq_of_vertex_eq_centre h₁ hv]
      simp [sphereFans]
    · rw [fan_eq_of_vertex_eq_centre h₁ hv]
      simpa [sphereFans] using he
  have hsecond : ∀ f j l z, IsNearSecond Γ₁ Γ₂ P z →
      membraneVertex Γ₁ Γ₂ P (membraneFan Γ₁ Γ₂ f j) l = z →
      ¬ (p ∈ c₂.pigments (membraneFan Γ₁ Γ₂ f 0) ↔ q ∈ c₂.pigments (membraneFan Γ₁ Γ₂ f 0)) →
      Sum.inr f ∈ sphereFans Γ₀ Γ₁ Γ₂ P := by
    intro f j l z hz hv hb
    rcases hz with ⟨k, hk, hh⟩ | rfl | ⟨e, he, rfl⟩
    · have := ends_of_vertex_eq_corner ⟨hk, by tauto⟩ hv
      rcases f with e | e | u
      · rw [← bottomPigments_membrane, ← hmid] at hb
        simpa [sphereFans, sideSegments] using
          isSide_of_bichrome hcol₁ h₁.corner_injective (fun k => (hflow k).2.1) this hb
      · exact absurd (h₂' this) hb
      · simp [sphereFans]
    · rw [fan_eq_of_vertex_eq_centre h₂ hv]
      simp [sphereFans]
    · rw [fan_eq_of_vertex_eq_centre h₂ hv]
      simpa [sphereFans] using he
  refine ⟨fun t ht => ?_, fun t ht u hu k l hkl => ?_⟩
  · obtain ⟨⟨x, j⟩, hx, rfl⟩ := Finset.mem_image.1 ht
    replace hx := (Finset.mem_product.1 hx).1
    refine (c.mem_bichrome p q).2 ?_
    rcases x with (e | e | u) | (e | e | u)
    all_goals simp only [sphereFans, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      Finset.notMem_empty] at hx
    all_goals dsimp only
    all_goals simp only [pigments_stepTriangle_inl, pigments_stepTriangle_inr, ← hc₁, ← hc₂]
    · rw [← topPigments_membrane]; exact hside e hx
    · rw [hp]; simp [hpq.symm]
    · rw [← bottomPigments_membrane, ← hmid]; exact hside e hx
    · rw [hq]; simp [hpq]
  · have hu' := (c.mem_bichrome p q).1 hu
    have hnear := exists_near_of_mem_stepSphere h₁ h₂ F G ht l
    rw [← hkl] at hnear
    rcases twoStepFoam_cases h₁ h₂ F G u with ⟨a, rfl⟩ | ⟨x, j, rfl⟩ | ⟨a, rfl⟩
    · exfalso
      have hv := (stack_vertex_lower
          ((F.stack (FoamBetween.membrane h₁)).stack (FoamBetween.membrane h₂)) G
          (Fin.castAdd _ (Fin.castAdd _ a)) k).trans (congrArg lowerHalf
        ((stack_vertex_lower (F.stack (FoamBetween.membrane h₁)) (FoamBetween.membrane h₂)
          (Fin.castAdd _ a) k).trans (congrArg lowerHalf
            (stack_vertex_lower F (FoamBetween.membrane h₁) a k))))
      have ha := (F.height_mem a k).2
      rcases hnear with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ <;> have := congrArg Prod.snd (hv.symm.trans e) <;>
        simp [lowerHalf, upperHalf] at this
      · linarith [(height_of_isNearFirst hz).1]
      · linarith [(height_of_isNearSecond hz).1]
    · rw [stepTriangle_mem_stepSphere]
      rw [vertex_stepTriangle] at hnear
      rcases x with f | f <;> dsimp only at hnear
      · rw [pigments_stepTriangle_inl, ← hc₁] at hu'
        rcases hnear with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
        · exact hfirst f j k z hz (upperHalf_injective (lowerHalf_injective
            (lowerHalf_injective e))) hu'
        · set y := membraneVertex Γ₀ Γ₁ P (membraneFan Γ₀ Γ₁ f j) k with hy
          have e₁ : y.1 = z.1 := (congrArg Prod.fst e :)
          have e₂ := congrArg Prod.snd e
          simp [lowerHalf, upperHalf] at e₂
          obtain ⟨hz₀, -, hz'⟩ := height_of_isNearSecond hz
          have hy₁ : y.2 ≤ 1 := ((membrane_mem_slab (Γ := Γ₀) (Γ' := Γ₁) (P := P)) y
            (Finset.mem_image.2 ⟨(_, k), Finset.mem_univ _, rfl⟩)).2
          obtain ⟨m, rfl⟩ := hz' (by linarith)
          exact hfirst f j k y (Or.inl ⟨m, e₁, Or.inr (by linarith)⟩) hy.symm hu'
      · rw [pigments_stepTriangle_inr, ← hc₂] at hu'
        rcases hnear with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
        · set y := membraneVertex Γ₁ Γ₂ P (membraneFan Γ₁ Γ₂ f j) k with hy
          have e₁ : y.1 = z.1 := (congrArg Prod.fst e :)
          have e₂ := congrArg Prod.snd e
          simp [lowerHalf, upperHalf] at e₂
          obtain ⟨-, hz₁, hz'⟩ := height_of_isNearFirst hz
          have hy₀ : 0 ≤ y.2 := ((membrane_mem_slab (Γ := Γ₁) (Γ' := Γ₂) (P := P)) y
            (Finset.mem_image.2 ⟨(_, k), Finset.mem_univ _, rfl⟩)).1
          obtain ⟨m, rfl⟩ := hz' (by linarith)
          exact hsecond f j k y (Or.inl ⟨m, e₁, Or.inl (by linarith)⟩) hy.symm hu'
        · exact hsecond f j k z hz (upperHalf_injective (lowerHalf_injective e)) hu'
    · exfalso
      have hv := stack_vertex_upper
        ((F.stack (FoamBetween.membrane h₁)).stack (FoamBetween.membrane h₂)) G a k
      have ha := (G.height_mem a k).1
      rcases hnear with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ <;> have := congrArg Prod.snd (hv.symm.trans e) <;>
        simp [lowerHalf, upperHalf] at this
      · linarith [(height_of_isNearFirst hz).2.1]
      · linarith [(height_of_isNearSecond hz).2.1]

end GlFoam
