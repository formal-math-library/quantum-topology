/-
The map of the birth of a diamond.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FoamCategories.CrossinglessChains
import Canon.Lemmas.FoamCategories.Lasagna.BirthCup
import Canon.Lemmas.FoamCategories.Lasagna.BirthFoam
import Canon.Lemmas.FoamCategories.Lasagna.DiamondSides
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam
import Canon.Lemmas.FoamCategories.Lasagna.RoundCircle
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegreeDecorated

/-!
# The map of a birth

The birth foam of the diamond has, at each height from one half on, the scaled diamond as its
level.  In a disc round the diamond it gives the map of a flat piece from the empty diagram to
the diamond.

## Main results

* `FoamCat.foamSupport_birthBetween`: the points of the birth foam.
* `FoamCat.degree_birthFoam`: its degree, `1 - N`.
* `FoamCat.exists_flatMap_birth_cup`: the flat map of a birth, of that degree, with the cup's map.
* `FoamCat.exists_flatMap_birth`: the same without the cup.
-/

open GlFoam Set
open FoamCat.RoundCircle (taxi coneLevel)

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The signs of the coordinates on the side `j` of the diamond. -/
def sideSign : Fin 4 → ℤ × ℤ := ![(1, 1), (-1, 1), (-1, -1), (1, -1)]

/-- The side over or below which a triangle of the birth foam lies. -/
def birthSide (t : Fin 20) : Fin 4 :=
  ⟨if (t : ℕ) < 16 then (t : ℕ) / 4 else (t : ℕ) - 16, by split <;> omega⟩

/-- The vertices of each triangle lie over its side, on the wall or on the cone. -/
theorem birth_grid_side : ∀ (t : Fin 20) (k : Fin 3),
    let s := sideSign (birthSide t)
    let g := birthGrid (birthTriangle t k)
    0 ≤ s.1 * g.1 ∧ 0 ≤ s.2 * g.2.1 ∧ 4 ≤ g.2.2 ∧ g.2.2 ≤ 8 ∧
      (((t : ℕ) < 16 ∧ 6 ≤ g.2.2 ∧ s.1 * g.1 + s.2 * g.2.1 = 2) ∨
        (16 ≤ (t : ℕ) ∧ g.2.2 ≤ 6 ∧ s.1 * g.1 + s.2 * g.2.1 = g.2.2 - 4)) := by
  decide +kernel

/-- The signs are units. -/
theorem sideSign_sq (j : Fin 4) :
    ((sideSign j).1 = 1 ∨ (sideSign j).1 = -1) ∧ ((sideSign j).2 = 1 ∨ (sideSign j).2 = -1) := by
  fin_cases j <;> simp [sideSign]

/-- The triangles of the birth foam lie in its levels. -/
theorem convexHull_birthVertex_subset (t : Fin 20) :
    convexHull ℝ (range (birthVertex t)) ⊆
      {p | 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧ taxi p.1 = coneLevel p.2} := by
  set α : ℝ := ((sideSign (birthSide t)).1 : ℝ) with hα
  set β : ℝ := ((sideSign (birthSide t)).2 : ℝ) with hβ
  intro p hp
  have key : ∀ (a b lo hi : ℝ), (∀ k, let g := birthVertex t k
      0 ≤ α * g.1.1 ∧ 0 ≤ β * g.1.2 ∧ α * g.1.1 + β * g.1.2 = a * g.2 + b ∧ lo ≤ g.2 ∧
        g.2 ≤ hi) →
      0 ≤ α * p.1.1 ∧ 0 ≤ β * p.1.2 ∧ α * p.1.1 + β * p.1.2 = a * p.2 + b ∧ lo ≤ p.2 ∧
        p.2 ≤ hi := by
    intro a b lo hi h
    refine convexHull_min (t := {g : (ℝ × ℝ) × ℝ | 0 ≤ α * g.1.1 ∧ 0 ≤ β * g.1.2 ∧
      α * g.1.1 + β * g.1.2 = a * g.2 + b ∧ lo ≤ g.2 ∧ g.2 ≤ hi}) (range_subset_iff.2 h) ?_ hp
    rintro x ⟨x1, x2, x3, x4, x5⟩ y ⟨y1, y2, y3, y4, y5⟩ u v hu hv huv
    obtain rfl : v = 1 - u := by linarith
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg hu x1, mul_nonneg hv y1]
    · nlinarith [mul_nonneg hu x2, mul_nonneg hv y2]
    · linear_combination u * x3 + (1 - u) * y3
    · nlinarith [mul_le_mul_of_nonneg_left x4 hu, mul_le_mul_of_nonneg_left y4 hv]
    · nlinarith [mul_le_mul_of_nonneg_left x5 hu, mul_le_mul_of_nonneg_left y5 hv]
  have htaxi : 0 ≤ α * p.1.1 → 0 ≤ β * p.1.2 → taxi p.1 = α * p.1.1 + β * p.1.2 := by
    intro h1 h2
    rw [← abs_of_nonneg h1, ← abs_of_nonneg h2, abs_mul, abs_mul, hα, hβ]
    obtain ⟨a | a, b | b⟩ := sideSign_sq (birthSide t) <;> simp [taxi, a, b]
  rcases lt_or_ge (t : ℕ) 16 with ht | ht
  · obtain ⟨h1, h2, h3, h4, h5⟩ := key 0 1 (3 / 4) 1 fun k => by
      obtain ⟨g1, g2, -, g4, ⟨-, g5, g6⟩ | ⟨h, -⟩⟩ := birth_grid_side t k
      · simp only [birthVertex, birthPoint, hα, hβ]
        rify at g1 g2 g4 g5 g6
        refine ⟨by nlinarith, by nlinarith, ?_, by linarith, by linarith⟩
        linear_combination g6 / 2
      · omega
    refine ⟨by linarith, h5, ?_⟩
    rw [htaxi h1 h2, h3, coneLevel, min_eq_left (by linarith)]
    ring
  · obtain ⟨h1, h2, h3, h4, h5⟩ := key 4 (-2) (1 / 2) (3 / 4) fun k => by
      obtain ⟨g1, g2, g3, -, ⟨h, -⟩ | ⟨-, g5, g6⟩⟩ := birth_grid_side t k
      · omega
      · simp only [birthVertex, birthPoint, hα, hβ]
        rify at g1 g2 g3 g5 g6
        refine ⟨by nlinarith, by nlinarith, ?_, by linarith, by linarith⟩
        linear_combination g6 / 2
    refine ⟨h4, by linarith, ?_⟩
    rw [htaxi h1 h2, h3, coneLevel, min_eq_right (by linarith)]
    ring

/-- The cone triangle of a side. -/
theorem birthVertex_cone (j : Fin 4) :
    birthVertex ⟨16 + j, by omega⟩ 0 = (diamondCorner j, 3 / 4) ∧
      birthVertex ⟨16 + j, by omega⟩ 1 = (diamondCorner (j + 1), 3 / 4) ∧
      birthVertex ⟨16 + j, by omega⟩ 2 = (0, 1 / 2) := by
  fin_cases j <;>
    simp [birthVertex, birthTriangle, birthPoint, birthGrid, diamondCorner, Prod.ext_iff] <;>
    norm_num

/-- **The points of the birth foam.** -/
theorem foamSupport_birthBetween {Γ : PlaneWeb} (hΓ : IsDiamondWeb Γ) :
    foamSupport (birthBetween hΓ) = {p | 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧ taxi p.1 = coneLevel p.2} := by
  refine Subset.antisymm (iUnion_subset fun t => convexHull_birthVertex_subset t) ?_
  rintro ⟨x, z⟩ ⟨h0, h1, hx⟩
  obtain ⟨j, a, b, ha, hb, hab, rfl⟩ := exists_side x
  rw [hx] at hab
  simp only at h0 h1 hab
  rcases le_total (3 / 4) z with hz | hz
  · rw [coneLevel, min_eq_left (by linarith)] at hab
    obtain ⟨i, hi⟩ := mem_iUnion.1 (prod_subset_iUnion_collarFan (diamondCorner j)
      (diamondCorner (j + 1)) 1 (1 - 1 / 4)
      (show (a • diamondCorner j + b • diamondCorner (j + 1), z) ∈ _ from
        ⟨⟨a, b, ha, hb, hab, rfl⟩, 4 * z - 3, 4 - 4 * z, by linarith, by linarith, by ring, by
          simp only [smul_eq_mul]; ring⟩))
    refine mem_iUnion.2 ⟨⟨4 * j + i, show _ < 20 by omega⟩, ?_⟩
    rw [show range ((birthBetween hΓ).vertex ⟨4 * j + i, show _ < 20 by omega⟩) =
      range (collarFan (diamondCorner j) (diamondCorner (j + 1)) 1 (1 - 1 / 4) i) from
      congrArg range (funext fun k => birthVertex_wall j i k)]
    exact hi
  · rw [coneLevel, min_eq_right (by linarith)] at hab
    obtain ⟨e0, e1, e2⟩ := birthVertex_cone j
    refine mem_iUnion.2 ⟨⟨16 + j, show _ < 20 by omega⟩, ?_⟩
    have h := smul_add_smul_add_smul_mem_convexHull (s := range (birthVertex ⟨16 + j, by omega⟩))
      ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ ha hb (show 0 ≤ 1 - a - b by linarith) (by ring)
    rw [e0, e1, e2] at h
    rw [show ((a • diamondCorner j + b • diamondCorner (j + 1), z) : (ℝ × ℝ) × ℝ) =
      a • (diamondCorner j, (3 : ℝ) / 4) + b • (diamondCorner (j + 1), (3 : ℝ) / 4) +
        (1 - a - b) • ((0 : ℝ × ℝ), (1 : ℝ) / 2) from
      Prod.ext (by simp) (by simp; linarith)]
    exact h

/-- The resolution of the diamond is a web along it. -/
theorem isDiamondWeb_resolution (r : (DrawnCurves.diamond true 1 one_pos).State) :
    IsDiamondWeb ((DrawnCurves.diamond true 1 one_pos).resolution r) := by
  classical
  let D := DrawnCurves.diamond true 1 one_pos
  have hth : ∀ x, D.pieceThickness r x = 1 := by
    rintro (e | ⟨c, -⟩)
    · simp [DrawnDiagram.pieceThickness, DrawnDiagram.IsPlain, D]
    · exact c.elim0
  refine ⟨fun i => ⟨hth _, ?_⟩, fun j => ?_⟩
  · show ∃ j, D.pieceTail (D.pieceAt r i) = _ ∧ D.pieceHead (D.pieceAt r i) = _
    rcases D.pieceAt r i with e | ⟨c, -⟩
    · exact ⟨e, rfl, rfl⟩
    · exact c.elim0
  · obtain ⟨i, hi⟩ : ∃ i, D.pieceAt r i = .inl j := by
      by_contra hn
      have h := D.sum_pieceAt r fun x => if x = .inl j then 1 else 0
      rw [Finset.sum_eq_zero fun i _ => if_neg fun h => hn ⟨i, h⟩] at h
      simp [hth] at h
    refine ⟨i, ?_, ?_⟩
    · show D.pieceTail (D.pieceAt r i) = _
      rw [hi]
      rfl
    · show D.pieceHead (D.pieceAt r i) = _
      rw [hi]
      rfl

/-- The birth foam is a disc: its degree is `1 - N`. -/
theorem degree_birthFoam (N : ℕ) : birthFoam.degree N = 1 - (N : ℤ) := by
  classical
  have hthin : ∀ s, ¬ Triangulation.IsThick birthVertex id s :=
    fun s h => not_isBinding_birth s h.1
  have htop : ∀ A : Finset (Fin 20), A.Nonempty → birthFoam.topWeight N A = (N : ℤ) - 1 :=
    fun A hA => by
      show ((A.sup fun _ => 1 : ℕ) : ℤ) * ((N : ℤ) - ((A.sup fun _ => 1 : ℕ) : ℤ)) = _
      rw [Finset.sup_const hA]
      simp
  have he : ∀ e ∈ Finset.univ.image (Triangulation.edge birthVertex),
      birthFoam.edgeWeight N e = (N : ℤ) - 1 := fun e he => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 he
    unfold Foam.edgeWeight
    refine (congrArg₂ (· + ·) (htop _ ?_) ?_).trans (add_zero _)
    · exact ⟨s.1, Finset.mem_image.2
        ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, rfl⟩, rfl⟩⟩
    · exact Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.1 hx).2.2 (hthin x)
  have hv : ∀ v ∈ Triangulation.points birthVertex,
      birthFoam.vertexWeight N v = (N : ℤ) - 1 := fun v hv => by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    unfold Foam.vertexWeight
    have hne : (Finset.univ.filter fun t' : Fin 20 =>
        ∃ l, birthVertex t' l = birthVertex t k).Nonempty :=
      ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, k, rfl⟩⟩
    refine (congrArg₂ (· + ·) (htop _ hne) ?_).trans (add_zero _)
    rw [Finset.sum_eq_zero, Int.zero_ediv]
    exact fun x hx => absurd (Finset.mem_filter.1 hx).2.2 (hthin x)
  have ht : (∑ t : Fin birthFoam.numTriangles, birthFoam.topWeight N {t}) =
      20 * ((N : ℤ) - 1) := by
    refine (Finset.sum_congr rfl fun t _ =>
      htop {t} (Finset.singleton_nonempty t)).trans ?_
    show (∑ _t : Fin 20, ((N : ℤ) - 1)) = _
    simp
    ring
  have hE : (Finset.univ.image (Triangulation.edge birthVertex)).card = 32 := by
    rw [show Triangulation.edge birthVertex =
        Sym2.map birthPoint ∘ Triangulation.edge birthTriangle from
      funext fun s => isTransport_birth.edge_map s, ← Finset.image_image,
      Finset.card_image_of_injective _ (Sym2.map.injective birthPoint_injective)]
    decide +kernel
  have hV : (Triangulation.points birthVertex).card = 13 := by
    rw [show Triangulation.points birthVertex =
        (Triangulation.points birthTriangle).image birthPoint from
      (Finset.image_image (g := birthPoint)).symm,
      Finset.card_image_of_injective _ birthPoint_injective]
    decide +kernel
  show (∑ e ∈ Finset.univ.image (Triangulation.edge birthVertex), birthFoam.edgeWeight N e) -
    (∑ t : Fin birthFoam.numTriangles, birthFoam.topWeight N {t}) -
      ∑ v ∈ Triangulation.points birthVertex, birthFoam.vertexWeight N v = _
  rw [ht, Finset.sum_congr rfl he, Finset.sum_congr rfl hv]
  simp [hE, hV]
  ring

/-- The birth foam from a web equal to the empty one, with its facts. -/
theorem exists_birthFoam {Γ₀ Γ : PlaneWeb} (h0 : Γ₀ = PlaneWeb.empty) (hΓ : IsDiamondWeb Γ) :
    ∃ W : FoamBetween Γ₀ Γ,
      foamSupport W = {p | 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧ taxi p.1 = coneLevel p.2} ∧
      (∀ f, W.thickness f = 1) ∧ IsUndecorated W ∧ W.toDecoratedFoam.IsHomogeneous ∧
        (∀ N : ℕ, W.toDecoratedFoam.degree N = 1 - (N : ℤ)) ∧
        ∀ (N : ℕ) (hE : IsEmpty (Fin Γ₀.numEdges)), StateSpace.foamMap N ℤ W =
          StateSpace.foamMap N ℤ (FoamBetween.polygonStep (hΓ.isPolygonStep hE)
            (dotPower 0)) := by
  subst h0
  refine ⟨birthBetween hΓ, foamSupport_birthBetween hΓ, fun _ => rfl, fun _ => rfl,
    fun _ => ⟨0, MvPolynomial.isHomogeneous_one _ _⟩, fun N => ?_, fun N _ => ?_⟩
  rotate_left
  · rw [foamMap_birthBetween N hΓ,
      show dotPower 0 = 1 from Subtype.ext (pow_zero _)]
  refine (congrArg (birthFoam.degree N + ·) (finsum_eq_zero_of_forall_eq_zero fun f => ?_)).trans
    ((add_zero _).trans (degree_birthFoam N))
  show 2 * (((1 : MvPolynomial (Fin 1) ℤ).totalDegree : ℕ) : ℤ) = 0
  simp

/-- Without crossings, homogeneous foams between the resolutions give a chain map of their degree
with their maps as components. -/
theorem exists_chainMap_of_foams (N : ℕ) {D D' : DrawnDiagram} (hD : D.numCrossings = 0)
    (hD' : D'.numCrossings = 0) (r₀ : D.State)
    (W : ∀ s, FoamBetween (D.resolution r₀) (D'.resolution s))
    (hhom : ∀ s, (W s).toDecoratedFoam.IsHomogeneous) (s₀ : D'.State) :
    ∃ F : GradedChainMap N D D' ((W s₀).toDecoratedFoam.degree N),
      F.component r₀ s₀ = StateSpace.foamMap N ℤ (W s₀) := by
  classical
  have : IsEmpty (Fin D.numCrossings) := by rw [hD]; infer_instance
  have : IsEmpty (Fin D'.numCrossings) := by rw [hD']; infer_instance
  have hdeg : ∀ s : D'.State, D'.stateDegree s = D.stateDegree r₀ := fun s => by
    simp [DrawnDiagram.stateDegree]
  let G : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i := fun i =>
    LinearMap.pi fun s => (StateSpace.foamMap N ℤ (W s.1)).comp
      (LinearMap.proj
        (φ := fun r : {r : D.State // D.stateDegree r = i} => StateSpace N ℤ (D.resolution r.1))
        ⟨r₀, (hdeg s.1).symm.trans s.2⟩)
  let F : GradedChainMap N D D' ((W s₀).toDecoratedFoam.degree N) :=
    { toFun := G
      comm := fun i i' => by
        rw [Crossingless.differential_of_crossingless N ℤ D' hD',
          Crossingless.differential_of_crossingless N ℤ D hD, LinearMap.zero_comp,
          LinearMap.comp_zero]
      shifts := fun i j x hx s _ => by
        rw [DrawnDiagram.chainPart, Submodule.mem_pi] at hx
        obtain ⟨s, hs⟩ := s
        obtain rfl : s = s₀ := funext fun c => isEmptyElim c
        have h := StateSpace.foamMap_mem_part (N := N) (k := ℤ) (W s) (hhom s)
          (hx ⟨r₀, (hdeg s).symm.trans hs⟩ trivial)
        have e : D.stateShift N r₀ = 0 ∧ D'.stateShift N s = 0 := by
          simp [DrawnDiagram.stateShift]
        simp only [e.1, sub_zero] at h
        simp only [e.2, sub_zero]
        exact h }
  refine ⟨F, LinearMap.ext fun y => ?_⟩
  rw [GradedChainMap.component, dif_pos (hdeg s₀)]
  simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, F, G, LinearMap.pi_apply]
  exact congrArg (StateSpace.foamMap N ℤ (W s₀)) (Pi.single_eq_same _ _)

/-- **The map of a birth.**  In a disc of radius at least two round the centre the birth foam is
a flat piece from the empty diagram to the diamond, with its points, and gives a chain map with
the components of the cup. -/
theorem exists_flatMap_birth_cup (N : ℕ) {R : ℝ} (hR : 2 ≤ R) :
    ∃ (T : LocalTerm N)
      (F : GradedChainMap N Witness.emptyDiagram (DrawnCurves.diamond true 1 one_pos) (1 - (N : ℤ))),
      IsFlatMap (roundDisc 0 R) T F ∧
      T.support = {p | 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧ taxi p.1 = coneLevel p.2} ∧
      ∀ r s (hE : IsEmpty (Fin (Witness.emptyDiagram.resolution r).numEdges)),
        F.component r s = StateSpace.foamMap N ℤ (FoamBetween.polygonStep
          ((isDiamondWeb_resolution s).isPolygonStep hE)
          (dotPower 0)) := by
  classical
  let E := Witness.emptyDiagram
  let D := DrawnCurves.diamond true 1 one_pos
  have hcE : IsEmpty (Fin E.numCrossings) := ⟨fun c => c.elim0⟩
  have hcD : IsEmpty (Fin D.numCrossings) := ⟨fun c => c.elim0⟩
  let r₀ : E.State := fun c => c.elim0
  let s₀ : D.State := fun c => c.elim0
  have hr : ∀ r : E.State, r = r₀ := fun r => funext fun c => c.elim0
  have hs : ∀ s : D.State, s = s₀ := fun s => funext fun c => c.elim0
  choose W hW hth hund hhom hdeg hcup using fun s : D.State =>
    exists_birthFoam (Crossingless.emptyDiagram_resolution r₀) (isDiamondWeb_resolution s)
  have hmem : ∀ s t i, ((W s).vertex t i).1 ∈ interior (roundDisc 0 R) := fun s t i => by
    have h : (W s).vertex t i ∈ foamSupport (W s) :=
      mem_iUnion.2 ⟨t, subset_convexHull ℝ _ ⟨i, rfl⟩⟩
    rw [hW s] at h
    refine lt_mem_interior ?_
    have h1 := RoundCircle.eucl_le_taxi ((W s).vertex t i).1
    rw [h.2.2] at h1
    have h2 := RoundCircle.eucl_sq ((W s).vertex t i).1
    have h3 : coneLevel ((W s).vertex t i).2 ≤ 1 := min_le_left _ _
    have h4 : 0 ≤ RoundCircle.eucl ((W s).vertex t i).1 := Real.sqrt_nonneg _
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    nlinarith
  have hdiam : ∀ e : Fin D.numEdges, InDisc D (roundDisc 0 R) e := fun e => by
    constructor <;>
      · show _ ^ 2 + _ ^ 2 ≤ R ^ 2
        fin_cases e <;> simp [D, DrawnCurves.corner] <;> nlinarith [le_abs_self R]
  obtain ⟨F, hF⟩ : ∃ F : GradedChainMap N E D (1 - (N : ℤ)),
      F.component r₀ s₀ = StateSpace.foamMap N ℤ (W s₀) := by
    rw [← hdeg s₀ N]
    exact exists_chainMap_of_foams N rfl rfl r₀ W hhom s₀
  let P : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ) := {p | ∃ t r,
    (∀ i, ((W s₀).vertex t i).1 ∈ roundDisc 0 R) ∧
    p.1 = (fun i => (W s₀).vertex t (i + r)) ∧
    p.2 = (W s₀).thickness ((W s₀).toFoam.facet t)}
  have hne : (interior (roundDisc 0 R)).Nonempty :=
    ⟨0, lt_mem_interior (by simp only [sub_zero, Prod.fst_zero, Prod.snd_zero]; nlinarith)⟩
  refine ⟨(1, P, []), F, ⟨0, ⟨strictConvex_roundDisc 0 R, isCompact_roundDisc 0 R, hne,
    fun e => e.elim0, fun _ => rfl,
    ⟨Nat.zero_le _, fun e => e.elim0, fun c => c.elim0, fun c => c.elim0⟩,
    ⟨Nat.zero_le _, fun e => .inl (hdiam e), fun c => c.elim0, fun c => c.elim0⟩,
    ?_, fun c => c.elim0⟩, rfl, rfl, rfl, rfl, ?_, fun r s => ?_⟩, ?_, fun r s hE => ?_⟩
  · refine Set.ext fun x => ⟨fun ⟨e, _⟩ => e.elim0, fun ⟨e, he, _⟩ => absurd (hdiam e) he⟩
  · rintro p ⟨t, r, -, -, hp⟩
    rw [hp]
    exact hth s₀ _
  · obtain rfl := hr r
    obtain rfl := hs s
    refine ⟨fun h => absurd (fun c => c.elim0) h, fun _ => ⟨W s₀, ⟨rfl,
      fun t ⟨i, hi⟩ => absurd (interior_subset (hmem s₀ t i)) hi, ?_, by simp [LocalTerm.dots], ?_⟩,
      hF⟩⟩
    · rintro ⟨y, z⟩ ⟨⟨hy, -⟩, -⟩
      rw [Crossingless.emptyDiagram_resolution r₀] at hy
      obtain ⟨e, -⟩ := mem_iUnion.1 hy
      exact e.elim0
    · exact ⟨fun j => j.elim0, fun j => j.elim0, fun f => by
        rw [Finset.prod_eq_one fun j _ => j.elim0, hund s₀ f]; rfl⟩
  · rw [← hW s₀]
    refine Subset.antisymm (iUnion₂_subset ?_) (iUnion_subset fun t => ?_)
    · rintro p ⟨t, r, -, h1, -⟩
      refine (convexHull_mono ?_).trans (subset_iUnion
        (fun t => convexHull ℝ (range ((W s₀).vertex t))) t)
      rw [h1]
      rintro _ ⟨i, rfl⟩
      exact ⟨i + r, rfl⟩
    · intro x hx
      exact mem_iUnion₂.2 ⟨(fun i => (W s₀).vertex t (i + 0),
        (W s₀).thickness ((W s₀).toFoam.facet t)),
        ⟨t, 0, fun i => interior_subset (hmem s₀ t i), rfl, rfl⟩, by simpa using hx⟩
  · obtain rfl := hr r
    obtain rfl := hs s
    rw [hF]
    exact hcup s₀ N hE

/-- In a disc of radius at least two round the centre the birth foam is a flat piece from the
empty diagram to the diamond, with its points. -/
theorem exists_flatMap_birth (N : ℕ) {R : ℝ} (hR : 2 ≤ R) :
    ∃ (T : LocalTerm N)
      (F : GradedChainMap N Witness.emptyDiagram (DrawnCurves.diamond true 1 one_pos) (1 - (N : ℤ))),
      IsFlatMap (roundDisc 0 R) T F ∧
      T.support = {p | 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧ taxi p.1 = coneLevel p.2} :=
  let ⟨T, F, hF, hT, _⟩ := exists_flatMap_birth_cup N hR
  ⟨T, F, hF, hT⟩

end FoamCat
