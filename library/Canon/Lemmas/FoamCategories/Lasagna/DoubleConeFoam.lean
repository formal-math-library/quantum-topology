/-
The double cone over the diamond: a sphere as a foam between empty webs.
-/
import Canon.Lemmas.FoamCategories.Lasagna.BirthMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyWebPart
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralLattice

/-!
# The sphere with diamonds as levels

The boundary of the octahedron with corners over the corners of the diamond at height one half
and over the centre at heights one quarter and three quarters is a foam between empty webs.  Its
level at every time is a scaled diamond, and its degree is `2 - 2 N`, so for `N ≥ 2` it takes the
state space of the empty web to zero.

## Main results

* `FoamCat.exists_doubleCone`: the foam, with its points and degree.
* `FoamCat.foamMap_eq_zero_of_degree_neg`: a homogeneous foam of negative degree between empty
  webs acts as zero.
-/

open GlFoam GlFoam.Triangulation GlFoam.Witness GlFoam.FiniteCheck Set
open FoamCat.RoundCircle (taxi)

namespace FoamCat

namespace DoubleCone

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The corners of the octahedron about the origin. -/
def grid : Fin 6 → ℤ × ℤ × ℤ :=
  ![(1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0), (0, 0, -1), (0, 0, 1)]

/-- The inner product of two corners. -/
def inner (u v : Fin 6) : ℤ :=
  (grid u).1 * (grid v).1 + (grid u).2.1 * (grid v).2.1 + (grid u).2.2 * (grid v).2.2

/-- The vertices in the slab. -/
noncomputable def point (i : Fin 6) : (ℝ × ℝ) × ℝ :=
  (((grid i).1, (grid i).2.1), 1 / 2 + (grid i).2.2 / 4)

/-- The triangles by numbers: four below and four above. -/
def triangle : Fin 8 → Fin 3 → Fin 6 :=
  ![![1, 0, 4], ![2, 1, 4], ![3, 2, 4], ![0, 3, 4], ![0, 1, 5], ![1, 2, 5], ![2, 3, 5], ![3, 0, 5]]

/-- The triangles. -/
noncomputable def vertex (t : Fin 8) (k : Fin 3) : (ℝ × ℝ) × ℝ :=
  point (triangle t k)

/-- The successor of a dart around its end. -/
def succ (d : (Fin 8 × Fin 3) × Bool) : (Fin 8 × Fin 3) × Bool :=
  dartOfIndex (([22, 9, 8, 25, 24, 23, 4, 15, 14, 31, 30, 5, 10, 21, 20, 37, 36, 11, 16, 3, 2, 43, 42, 17,
    34, 45, 44, 1, 0, 35, 40, 27, 26, 7, 6, 41, 46, 33, 32, 13, 12, 47, 28, 39, 38, 19,
    18, 29] : List ℕ).getD (dartIndex d) 0)

/-- The first dart of the region of a dart. -/
def region (d : (Fin 8 × Fin 3) × Bool) : ℕ :=
  ([0, 1, 2, 3, 4, 5, 4, 7, 2, 1, 10, 5, 10, 13, 2, 7, 16, 5, 16, 3, 2, 13, 0, 5, 4, 3, 26, 1,
    0, 29, 10, 1, 26, 7, 4, 29, 16, 7, 26, 13, 10, 29, 0, 13, 26, 3, 16, 29] : List ℕ).getD (dartIndex d) 0

/-- The regions are respected by the turns. -/
theorem region_turns : ∀ a b, dartPoint triangle a = dartPoint triangle b →
    TurnsTo triangle id (otherCorner a) b → region a = region b := by
  decide +kernel

/-- The successor is a turn. -/
theorem succ_turns : ∀ a, dartPoint triangle (succ a) = dartPoint triangle a ∧
    TurnsTo triangle id (otherCorner a) (succ a) := by
  decide +kernel

/-- Each region is one orbit of the successor. -/
theorem region_orbit : ∀ a b, dartPoint triangle a = dartPoint triangle b →
    region a = region b → ∃ j : Fin 5, succ^[j] a = b := by
  decide +kernel

/-- Euler's formula at every vertex. -/
theorem euler : ∀ v, ((Finset.univ.filter fun d => dartPoint triangle d = v).image
      region).card + (Finset.univ.filter fun w => w ∈ neighbours triangle v).card =
    (Finset.univ.filter fun t => ∃ k, triangle t k = v).card + 2 := by
  decide +kernel

/-- The links. -/
theorem links : ∀ v, InteriorCheck triangle 5 v := by
  decide +kernel

/-- The vertices are different. -/
theorem point_injective : Function.Injective point := fun i j h => by
  refine (by decide : Function.Injective grid) ?_
  simp only [point, Prod.mk.injEq, Int.cast_inj, add_right_inj,
    div_left_inj' (show (4 : ℝ) ≠ 0 by norm_num)] at h
  exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)

/-- The foam is the image of its numbered triangulation. -/
theorem isTransport : IsTransport triangle id vertex id id point :=
  ⟨Function.injective_id, point_injective, fun _ _ => rfl, fun _ => rfl⟩

/-- Every side lies along a regular edge. -/
theorem card_sidesAlong (s : Fin 8 × Fin 3) : (sidesAlong vertex s).card = 2 :=
  (isTransport.card_sidesAlong_map (w := tail triangle s) (Sym2.mem_mk_left _ _)
    fun t _ => ⟨t, rfl⟩).trans
    ((by decide +kernel : ∀ s, (sidesAlong triangle s).card = 2) s)

/-- No side is a binding. -/
theorem not_isBinding (s : Fin 8 × Fin 3) : ¬ IsBinding vertex s := by
  rw [IsBinding, card_sidesAlong]
  decide

/-- The undecorated foam. -/
noncomputable def foam : Foam ((ℝ × ℝ) × ℝ) where
  numTriangles := 8
  vertex := vertex
  prev := id
  vertex_injective t := point_injective.comp
    ((by decide +kernel : ∀ t, Function.Injective (triangle t)) t)
  triangle_injective t t' h :=
    (by decide +kernel : ∀ t t', Finset.univ.image (triangle t) =
        Finset.univ.image (triangle t') → t = t') t t' <| by
      refine Finset.image_injective point_injective ?_
      simp only [Finset.image_image]
      exact h
  sides_le s := (card_sidesAlong s).le.trans (by decide)
  regular_opposite s s' hne he _ :=
    congrArg point ((by decide +kernel : ∀ s s', s ≠ s' →
      edge triangle s' = edge triangle s → tail triangle s' = head triangle s) s s' hne
      ((isTransport.edge_map_eq_iff s' s).1 he))
  prev_of_not_binding _ _ := rfl
  prev_of_binding s h := absurd h (not_isBinding s)
  exists_thick s h := absurd h (not_isBinding s)
  thickness _ := 1
  thickness_pos _ := one_pos
  flow s h := absurd h.1 (not_isBinding s)
  link := by
    intro v hv
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact isTransport.link_map (v := triangle t k) (fun t _ => ⟨t, rfl⟩)
      (Or.inl (interiorLink_of_check _ (links _)))
  compatible := by
    intro v hv
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact isTransport.compatible_map (v := triangle t k) (fun t _ => ⟨t, rfl⟩)
      (isCompatibleAt_of_certificate _ _ succ region 5 region_turns succ_turns region_orbit _
        (euler _))

/-- The coordinate of a point along a corner. -/
noncomputable def along (u : Fin 6) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  (grid u).1 * p.1.1 + (grid u).2.1 * p.1.2 + (grid u).2.2 * (4 * p.2 - 2)

/-- The coordinates of a point of a triangle are its weights, and outside the triangle none is
positive. -/
theorem along_mem_hull {t : Fin 8} {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ convexHull ℝ (range (vertex t))) :
    ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • vertex t i = p) ∧
      ∀ u, along u p = ∑ i, w i * inner u (triangle t i) := by
  rw [convexHull_range_eq_exists_affineCombination] at hp
  obtain ⟨S, w, hw, hw1, hp⟩ := hp
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hp
  let v : Fin 3 → ℝ := fun i => if i ∈ S then w i else 0
  have hv : ∀ i, 0 ≤ v i := fun i => by
    by_cases h : i ∈ S <;> simp [v, h, hw i]
  have hsum : ∑ i, v i = 1 := by simp [v, Finset.sum_ite_mem, hw1]
  have hpt : ∑ i, v i • vertex t i = p := by
    simp [v, ite_smul, Finset.sum_ite_mem, hp]
  refine ⟨v, hv, hsum, hpt, fun u => ?_⟩
  rw [← hpt]
  simp only [Fin.sum_univ_three] at hsum ⊢
  simp only [along, vertex, point, inner, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  push_cast
  linear_combination 2 * ((grid u).2.2 : ℝ) * hsum

/-- Of two vertices of one triangle none points along or against the other. -/
theorem inner_triangle : ∀ t i j, inner (triangle t i) (triangle t j) = if i = j then 1 else 0 := by
  decide +kernel

/-- A corner points positively only along itself. -/
theorem inner_le : ∀ u v, u ≠ v → inner u v ≤ 0 := by
  decide +kernel

/-- The weights of a point are its coordinates along the vertices. -/
theorem along_triangle {t : Fin 8} {p : (ℝ × ℝ) × ℝ} {w : Fin 3 → ℝ}
    (h : ∀ u, along u p = ∑ i, w i * inner u (triangle t i)) (i : Fin 3) :
    along (triangle t i) p = w i := by
  simp [h, inner_triangle]

/-- Two triangles meet in the hull of their common vertices. -/
theorem inter_subset (t t' : Fin 8) :
    convexHull ℝ (range (vertex t)) ∩ convexHull ℝ (range (vertex t')) ⊆
      convexHull ℝ (range (vertex t) ∩ range (vertex t')) := by
  rintro p ⟨hp, hp'⟩
  obtain ⟨w, hw, hw1, hpt, hal⟩ := along_mem_hull hp
  obtain ⟨w', hw', -, -, hal'⟩ := along_mem_hull hp'
  have hmem : ∀ i, w i ≠ 0 → vertex t i ∈ range (vertex t') := fun i hi => by
    by_contra hn
    have h1 : along (triangle t i) p ≤ 0 := by
      rw [hal']
      refine Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw' j) ?_
      exact_mod_cast inner_le _ _ fun e => hn ⟨j, congrArg point e.symm⟩
    rw [along_triangle hal] at h1
    exact hi (le_antisymm h1 (hw i))
  rw [← hpt, ← Finset.sum_filter_of_ne (p := fun i => w i ≠ 0)
    fun i _ hi hw0 => hi (by simp [hw0])]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) ?_
    fun i hi => subset_convexHull ℝ _ ⟨⟨i, rfl⟩, hmem i (Finset.mem_filter.1 hi).2⟩
  rw [Finset.sum_filter_ne_zero, hw1]

/-- The triangles are not degenerate. -/
theorem affineIndependent_vertex (t : Fin 8) : AffineIndependent ℝ (vertex t) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs i
  rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three] at hs
  rw [Fin.sum_univ_three] at hw
  simp only [vertex, point, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero] at hs
  obtain ⟨⟨hx, hy⟩, hz⟩ := hs
  have h0 : ∀ u, ∑ j, w j * (inner u (triangle t j) : ℝ) = 0 := fun u => by
    simp only [Fin.sum_univ_three, inner]
    push_cast
    linear_combination ((grid u).1 : ℝ) * hx + ((grid u).2.1 : ℝ) * hy +
      4 * ((grid u).2.2 : ℝ) * hz - 2 * ((grid u).2.2 : ℝ) * hw
  simpa [inner_triangle] using h0 (triangle t i)

/-- The double cone as a foam between empty webs. -/
noncomputable def between : FoamBetween PlaneWeb.empty PlaneWeb.empty where
  toFoam := foam
  decoration _ := 1
  embedded := ⟨Function.injective_id.injOn, affineIndependent_vertex, fun t t' => by
      simp only [Function.id_comp, image_id]
      exact inter_subset t t', fun s hs => absurd hs.1 (not_isBinding s)⟩
  mem_slab v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    show (point (triangle t k)).2 ∈ Icc (0 : ℝ) 1
    generalize triangle t k = i
    fin_cases i <;> norm_num [point, grid]
  lower_collar := ⟨1 / 4, by norm_num, fun x => x.1.elim0, fun e => e.elim0, fun t k h => by
    refine absurd (show (point (triangle t k)).2 = 0 from h) ?_
    generalize triangle t k = i
    fin_cases i <;> norm_num [point, grid]⟩
  upper_collar := ⟨1 / 4, by norm_num, fun x => x.1.elim0, fun e => e.elim0, fun t k h => by
    refine absurd (show (point (triangle t k)).2 = 1 from h) ?_
    generalize triangle t k = i
    fin_cases i <;> norm_num [point, grid]⟩
  boundary_mem_planes s h := absurd ((card_sidesAlong s).symm.trans h) (by decide)

/-- A triangle lies on the taxicab sphere. -/
theorem taxi_add_of_mem_hull (t : Fin 8) {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ convexHull ℝ (range (vertex t))) : taxi p.1 + |4 * p.2 - 2| = 1 := by
  obtain ⟨w, hw, hw1, hpt, -⟩ := along_mem_hull hp
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  rw [Fin.sum_univ_three] at hw1 hpt
  subst hpt
  simp only [taxi, vertex, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  fin_cases t <;> simp [triangle, point, grid, abs_of_nonneg, h0, h1] <;>
    first
      | (rw [abs_of_nonpos (by linarith)]; linarith)
      | (rw [abs_of_nonneg (by linarith)]; linarith)

/-- The points of the double cone. -/
theorem foamSupport_between :
    foamSupport between = {p | taxi p.1 + |4 * p.2 - 2| = 1} := by
  refine Subset.antisymm (iUnion_subset fun t p hp => ?_) fun p hp => ?_
  · exact taxi_add_of_mem_hull (show Fin 8 from t) hp
  · obtain ⟨j, a, b, ha, hb, hab, hx⟩ := exists_side p.1
    have hp' : taxi p.1 + |4 * p.2 - 2| = 1 := hp
    have hcorner : ∀ i : Fin 4, point (i.castLE (by decide)) = (diamondCorner i, 1 / 2) := fun i => by
      fin_cases i <;> simp [point, grid, diamondCorner]
    rcases le_total 0 (4 * p.2 - 2) with hz | hz
    · rw [abs_of_nonneg hz] at hp'
      refine mem_iUnion.2 ⟨(⟨4 + j, by omega⟩ : Fin 8), ?_⟩
      have h := smul_add_smul_add_smul_mem_convexHull
        (s := range (vertex ⟨4 + j, by omega⟩)) ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ ha hb hz (by linarith)
      have e : vertex ⟨4 + j, by omega⟩ 0 = (diamondCorner j, 1 / 2) ∧
          vertex ⟨4 + j, by omega⟩ 1 = (diamondCorner (j + 1), 1 / 2) ∧
          vertex ⟨4 + j, by omega⟩ 2 = ((0, 3 / 4) : (ℝ × ℝ) × ℝ) := by
        rw [← hcorner, ← hcorner]
        fin_cases j <;> exact ⟨rfl, rfl, by simp [vertex, triangle, point, grid]; norm_num⟩
      rw [e.1, e.2.1, e.2.2] at h
      refine Eq.subst (motive := fun x => x ∈ _) (Prod.ext ?_ ?_) h
      · simp [hx]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linarith
    · rw [abs_of_nonpos hz] at hp'
      refine mem_iUnion.2 ⟨(j.castLE (by decide) : Fin 8), ?_⟩
      have h := smul_add_smul_add_smul_mem_convexHull
        (s := range (vertex (j.castLE (by decide)))) ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨2, rfl⟩ ha hb
        (neg_nonneg.2 hz) (by linarith)
      have e : vertex (j.castLE (by decide)) 1 = (diamondCorner j, 1 / 2) ∧
          vertex (j.castLE (by decide)) 0 = (diamondCorner (j + 1), 1 / 2) ∧
          vertex (j.castLE (by decide)) 2 = ((0, 1 / 4) : (ℝ × ℝ) × ℝ) := by
        rw [← hcorner, ← hcorner]
        fin_cases j <;> exact ⟨rfl, rfl, by simp [vertex, triangle, point, grid]; norm_num⟩
      rw [e.1, e.2.1, e.2.2] at h
      refine Eq.subst (motive := fun x => x ∈ _) (Prod.ext ?_ ?_) h
      · simp [hx]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linarith

/-- The Euler characteristic of a sphere is two: the degree is `2 - 2 N`. -/
theorem degree_foam (N : ℕ) : foam.degree N = 2 - 2 * (N : ℤ) := by
  classical
  have hthin : ∀ s, ¬ Triangulation.IsThick vertex id s := fun s h => not_isBinding s h.1
  have htop : ∀ A : Finset (Fin 8), A.Nonempty → foam.topWeight N A = (N : ℤ) - 1 := fun A hA => by
    show ((A.sup fun _ => 1 : ℕ) : ℤ) * ((N : ℤ) - ((A.sup fun _ => 1 : ℕ) : ℤ)) = _
    rw [Finset.sup_const hA]
    simp
  have he : ∀ e ∈ Finset.univ.image (Triangulation.edge vertex),
      foam.edgeWeight N e = (N : ℤ) - 1 := fun e he => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 he
    unfold Foam.edgeWeight
    refine (congrArg₂ (· + ·) (htop _ ?_) ?_).trans (add_zero _)
    · exact ⟨s.1, Finset.mem_image.2
        ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, rfl⟩, rfl⟩⟩
    · exact Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.1 hx).2.2 (hthin x)
  have hv : ∀ v ∈ Triangulation.points vertex, foam.vertexWeight N v = (N : ℤ) - 1 := fun v hv => by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    unfold Foam.vertexWeight
    have hne : (Finset.univ.filter fun t' : Fin 8 => ∃ l, vertex t' l = vertex t k).Nonempty :=
      ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, k, rfl⟩⟩
    refine (congrArg₂ (· + ·) (htop _ hne) ?_).trans (add_zero _)
    rw [Finset.sum_eq_zero, Int.zero_ediv]
    exact fun x hx => absurd (Finset.mem_filter.1 hx).2.2 (hthin x)
  have ht : (∑ t : Fin foam.numTriangles, foam.topWeight N {t}) = 8 * ((N : ℤ) - 1) := by
    refine (Finset.sum_congr rfl fun t _ => htop {t} (Finset.singleton_nonempty t)).trans ?_
    show (∑ _t : Fin 8, ((N : ℤ) - 1)) = _
    simp
    ring
  have hE : (Finset.univ.image (Triangulation.edge vertex)).card = 12 := by
    rw [show Triangulation.edge vertex = Sym2.map point ∘ Triangulation.edge triangle from
      funext fun s => isTransport.edge_map s, ← Finset.image_image,
      Finset.card_image_of_injective _ (Sym2.map.injective point_injective)]
    decide +kernel
  have hV : (Triangulation.points vertex).card = 6 := by
    rw [show Triangulation.points vertex = (Triangulation.points triangle).image point from
      (Finset.image_image (g := point)).symm,
      Finset.card_image_of_injective _ point_injective]
    decide +kernel
  show (∑ e ∈ Finset.univ.image (Triangulation.edge vertex), foam.edgeWeight N e) -
    (∑ t : Fin foam.numTriangles, foam.topWeight N {t}) -
      ∑ v ∈ Triangulation.points vertex, foam.vertexWeight N v = _
  rw [ht, Finset.sum_congr rfl he, Finset.sum_congr rfl hv]
  simp [hE, hV]
  ring

end DoubleCone

/-- The double cone between webs equal to the empty one, with its facts. -/
theorem exists_doubleCone {Γ Γ' : PlaneWeb} (h : Γ = PlaneWeb.empty) (h' : Γ' = PlaneWeb.empty) :
    ∃ W : FoamBetween Γ Γ',
      foamSupport W = {p | taxi p.1 + |4 * p.2 - 2| = 1} ∧ (∀ f, W.thickness f = 1) ∧
      IsUndecorated W ∧ W.toDecoratedFoam.IsHomogeneous ∧
        ∀ N : ℕ, W.toDecoratedFoam.degree N = 2 - 2 * (N : ℤ) := by
  subst h h'
  refine ⟨DoubleCone.between, DoubleCone.foamSupport_between, fun _ => rfl, fun _ => rfl,
    fun _ => ⟨0, MvPolynomial.isHomogeneous_one _ _⟩, fun N => ?_⟩
  refine (congrArg (DoubleCone.foam.degree N + ·)
    (finsum_eq_zero_of_forall_eq_zero fun f => ?_)).trans
    ((add_zero _).trans (DoubleCone.degree_foam N))
  show 2 * (((1 : MvPolynomial (Fin 1) ℤ).totalDegree : ℕ) : ℤ) = 0
  simp

/-- A class of the empty web with zero pairing with the empty foam is zero. -/
theorem eq_zero_of_emptyPairing {N : ℕ} {x : StateSpace N ℤ PlaneWeb.empty}
    (h : StateSpace.emptyPairing N ℤ x = 0) : x = 0 := by
  obtain ⟨v, rfl⟩ := classOfVector_surjective x
  let γ : Fin PlaneWeb.empty.numEdges → Finset (Fin N) := fun e => e.elim0
  have hdot : ∀ G, v.1 ⬝ᵥ FoamBetween.colourCovector N G =
      v.1 γ * FoamBetween.colourCovector N G γ := fun G =>
    Fintype.sum_eq_single γ fun δ hδ => absurd (funext fun e => e.elim0) hδ
  have hone : algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
      (StateSpace.emptyPairing N ℤ (StateSpace.foamClass N ℤ emptyBetween)) = 1 := by
    rw [StateSpace.emptyPairing_empty, map_one]
  rw [StateSpace.emptyPairing_foamClass, algebraMap_polynomialValue_int] at hone
  have h0 := pairingWith_classOfVector v emptyBetween
  have hpair : StateSpace.pairingWith N ℤ emptyBetween (classOfVector N PlaneWeb.empty v) =
      StateSpace.emptyPairing N ℤ (classOfVector N PlaneWeb.empty v) := rfl
  rw [hpair, h, map_zero, hdot] at h0
  have hne : FoamBetween.colourCovector N emptyBetween γ ≠ 0 := fun e => by
    rw [dotProduct, Fintype.sum_eq_single γ fun δ hδ => absurd (funext fun e => e.elim0) hδ,
      e, mul_zero] at hone
    exact zero_ne_one hone
  have hv : v = 0 := Subtype.ext (funext fun δ => by
    rw [show δ = γ from funext fun e => e.elim0]
    exact (mul_eq_zero.1 h0.symm).resolve_right hne)
  rw [hv, map_zero]

/-- A homogeneous foam of negative degree between empty webs acts as zero. -/
theorem foamMap_eq_zero_of_degree_neg {N : ℕ} {Γ Γ' : PlaneWeb} (h : Γ = PlaneWeb.empty)
    (h' : Γ' = PlaneWeb.empty) (W : FoamBetween Γ Γ') (hW : W.toDecoratedFoam.IsHomogeneous)
    (hd : W.toDecoratedFoam.degree N < 0) : StateSpace.foamMap N ℤ W = 0 := by
  subst h h'
  have key : ∀ y ∈ StateSpace.part N ℤ PlaneWeb.empty (W.toDecoratedFoam.degree N), y = 0 :=
    fun y hy => eq_zero_of_emptyPairing (Subtype.ext (MvPolynomial.support_eq_empty.1
      (Finset.eq_empty_iff_forall_notMem.2 fun d hd' => by
        have := StateSpace.two_mul_degree_emptyPairing N ℤ hy d hd'
        omega)))
  refine LinearMap.ext fun x => ?_
  have hx : x = StateSpace.emptyPairing N ℤ x • StateSpace.foamClass N ℤ emptyBetween :=
    sub_eq_zero.1 (eq_zero_of_emptyPairing (by
      rw [map_sub, map_smul, StateSpace.emptyPairing_empty, smul_eq_mul, mul_one, sub_self]))
  rw [hx, map_smul, LinearMap.zero_apply, key (StateSpace.foamMap N ℤ W (StateSpace.foamClass N ℤ emptyBetween)) ?_, smul_zero]
  refine zero_add (W.toDecoratedFoam.degree N) ▸ StateSpace.foamMap_mem_part (N := N) (k := ℤ) W hW ?_
  exact Submodule.subset_span ⟨1, 0, emptyBetween, MvPolynomial.isHomogeneous_one _ _,
    (by rintro ⟨t⟩; exact t.elim0), by
      have : IsEmpty (Triangulation.Facet emptyBetween.vertex) :=
        ⟨by rintro ⟨t⟩; exact t.elim0⟩
      have : IsEmpty (Fin emptyBetween.numTriangles) := ⟨fun t => t.elim0⟩
      simp [DecoratedFoam.degree, Foam.degree, Triangulation.points, finsum_of_isEmpty,
        Finset.univ_eq_empty], one_smul _ _⟩

end FoamCat
