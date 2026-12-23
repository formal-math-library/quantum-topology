/-
The product on the homology of the unknot.
-/
import Canon.Lemmas.FloerLinks.FlatMap.HomologyMaps
import Canon.Lemmas.FoamCategories.Lasagna.LatticeSteps
import Canon.Lemmas.FoamCategories.Lasagna.ThinSteps

/-!
# The product on the homology of the unknot

A triangle on the left and one on the right become a hexagon when the two sides that face each
other are exchanged for the other two sides of the square between them.  This is a pair of pants,
and it takes two discs with `i` and `j` dots in the triangles to a disc with `i + j` dots in the
hexagon.

## Main definitions

* `Supplements.Unknot.left`, `Supplements.Unknot.both`, `Supplements.Unknot.whole`: the
  diagrams.

## Main results

* `Supplements.Unknot.homologyMap_pants`: **the product.**
-/

open GlFoam GlFoam.Witness FoamCat FloerLinks FloerLinks.RootValue
open Supplements.LatticeStep

namespace Supplements.Unknot

set_option maxSynthPendingDepth 3

/-- The triangle on the left, run counterclockwise. -/
def leftSegments : List ((ℤ × ℤ) × ℤ × ℤ) :=
  [((-4, 0), (-2, -2)), ((-2, -2), (-2, 2)), ((-2, 2), (-4, 0))]

/-- The two triangles. -/
def bothSegments : List ((ℤ × ℤ) × ℤ × ℤ) :=
  leftSegments ++ [((2, -2), (4, 0)), ((4, 0), (2, 2)), ((2, 2), (2, -2))]

/-- The hexagon. -/
def wholeSegments : List ((ℤ × ℤ) × ℤ × ℤ) :=
  [((-4, 0), (-2, -2)), ((-2, -2), (2, -2)), ((2, -2), (4, 0)), ((4, 0), (2, 2)), ((2, 2), (-2, 2)),
    ((-2, 2), (-4, 0))]

theorem isPicture_left : Lattice.IsPicture [] leftSegments := by
  constructor <;> decide +kernel

theorem isPicture_both : Lattice.IsPicture [] bothSegments := by
  constructor <;> decide +kernel

theorem isPicture_whole : Lattice.IsPicture [] wholeSegments := by
  constructor <;> decide +kernel

/-- The corners of the triangle on the left. -/
def leftPolygon : Fin 3 → ℤ × ℤ := ![(-4, 0), (-2, -2), (-2, 2)]

/-- The corners of the triangle on the right. -/
def rightPolygon : Fin 3 → ℤ × ℤ := ![(2, -2), (4, 0), (2, 2)]

/-- The corners of the square between. -/
def square : Fin 4 → ℤ × ℤ := ![(-2, -2), (2, -2), (2, 2), (-2, 2)]

/-- The corners of the hexagon. -/
def hexagon : Fin 6 → ℤ × ℤ := ![(-4, 0), (-2, -2), (2, -2), (4, 0), (2, 2), (-2, 2)]

theorem isStep_left : IsStep [] leftSegments leftPolygon (-3, 0) := by
  constructor <;> decide +kernel

theorem isStep_right : IsStep leftSegments bothSegments rightPolygon (3, 0) := by
  constructor <;> decide +kernel

theorem isStep_square : IsStep bothSegments wholeSegments square (0, 0) := by
  constructor <;> decide +kernel

theorem isStep_hexagon : IsStep [] wholeSegments hexagon (0, 0) := by
  constructor <;> decide +kernel

/-- The diagram of segments without crossings. -/
noncomputable abbrev drawing (L : List ((ℤ × ℤ) × ℤ × ℤ)) (h : Lattice.IsPicture [] L) :
    DrawnDiagram :=
  Lattice.diagram [] L (fun _ => true) h

/-- The circle on the left. -/
noncomputable abbrev left : DrawnDiagram := drawing leftSegments isPicture_left

/-- Two circles next to one another. -/
noncomputable abbrev both : DrawnDiagram := drawing bothSegments isPicture_both

/-- The circle into which they merge. -/
noncomputable abbrev whole : DrawnDiagram := drawing wholeSegments isPicture_whole

/-- Its resolution is drawn by the segments. -/
theorem isDrawnBy_drawing {L : List ((ℤ × ℤ) × ℤ × ℤ)} (h : Lattice.IsPicture [] L)
    (r : (drawing L h).State) : IsDrawnBy ((drawing L h).resolution r) L :=
  Crossingless.exists_edgeEquiv (drawing L h) rfl (fun _ => rfl) r

/-- The resolution of the empty diagram has no segments. -/
theorem isDrawnBy_empty (r : emptyDiagram.State) : IsDrawnBy (emptyDiagram.resolution r) [] := by
  obtain ⟨σ, hσ⟩ := Crossingless.exists_edgeEquiv emptyDiagram rfl (fun e => e.elim0) r
  exact ⟨σ, fun i => (σ i).elim0⟩

/-- The Euler characteristic of the foam of a step: one for the membrane, one more for each side
and one less for each corner that is on the first list. -/
def stepEuler {n : ℕ} [NeZero n] (L : List ((ℤ × ℤ) × ℤ × ℤ)) (P : Fin n → ℤ × ℤ) : ℤ :=
  1 + ((Finset.univ.filter fun j =>
      (L.count (P j, P (j + 1)) : ℤ) - L.count (P (j + 1), P j) ≠ 0).card : ℤ) -
    (Finset.univ.filter fun k => ∃ s ∈ L, s.1 = P k ∨ s.2 = P k).card

variable {N : ℕ}

/-- **The number of a step map** between diagrams without crossings. -/
theorem exists_hasRoot {n : ℕ} [NeZero n] {D D' : DrawnDiagram} {d : ℤ} (u : D.IsUncoloured)
    (u' : D'.IsUncoloured) {L : List ((ℤ × ℤ) × ℤ × ℤ)}
    (h : IsDrawnBy (D.resolution (orientedState D)) L) {P : Fin n → ℤ × ℤ} {C : ℤ × ℤ} {i : ℕ}
    {F : GradedChainMap N D D' d} (hF : IsStepMap P C i F) {j : Fin n}
    (hj : (L.count (P j, P (j + 1)) : ℤ) - L.count (P (j + 1), P j) = 0) :
    ∃ p : ℤ, 2 * p = stepEuler L P +
        (D'.resolution (orientedState D')).circlesOf Finset.univ -
        (D.resolution (orientedState D)).circlesOf Finset.univ ∧
      ∀ a, ThinStep.HasRoot (F.component (orientedState D) (orientedState D')) a
        (algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X a ^ i) * sphereRoot a ^ p) := by
  classical
  obtain ⟨w, hw⟩ := hF (orientedState D) (orientedState D')
  obtain ⟨p, hp, hr⟩ := ThinStep.exists_hasRoot (N := N) u u' w
    ((IsStep.netFlow_side h (P := P) j).trans hj) i
  refine ⟨p, hp.trans ?_, fun a => hw ▸ hr a⟩
  simp only [IsStep.netFlow_side h, stepEuler]
  congr 5
  obtain ⟨σ, hσ⟩ := h
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hσ _).1, (hσ _).2.1,
    intPoint_injective.eq_iff]
  refine ⟨fun ⟨e, he⟩ => ⟨_, List.get_mem L (σ e), he⟩, fun ⟨s, hs, he⟩ => ?_⟩
  obtain ⟨e, rfl⟩ := List.get_of_mem hs
  exact ⟨σ.symm e, by rwa [σ.apply_symm_apply]⟩

/-- A colouring of the hexagon has one pigment. -/
theorem exists_monochrome (r : whole.State) {γ : Fin (whole.resolution r).numEdges → Finset (Fin N)}
    (hγ : (whole.resolution r).IsColouring γ) : ∃ a, γ = monochrome a := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin (whole.resolution r).numEdges ≃ Fin 6, ∀ i,
      (whole.resolution r).tail i = intPoint (wholeSegments.get (σ i)).1 ∧
      (whole.resolution r).head i = intPoint (wholeSegments.get (σ i)).2 ∧
      (whole.resolution r).thickness i = 1 := isDrawnBy_drawing isPicture_whole r
  have next : ∀ e f : Fin 6, (wholeSegments.get f).1 = (wholeSegments.get e).2 → f = e + 1 := by
    decide +kernel
  have step : ∀ e : Fin 6, γ (σ.symm e) ⊆ γ (σ.symm (e + 1)) := fun e b hb => by
    obtain ⟨i, hi, hb'⟩ := (hγ.2.2.2 _ b).1 ⟨_, rfl, hb⟩
    rw [(hσ i).1, (hσ _).2.1, σ.apply_symm_apply] at hi
    rwa [← next e (σ i) (intPoint_injective hi), σ.symm_apply_apply]
  have all : ∀ e : Fin 6, γ (σ.symm e) = γ (σ.symm 0) := by
    have h₀ := step 0
    have h₁ := step 1
    have h₂ := step 2
    have h₃ := step 3
    have h₄ := step 4
    have h₅ := step 5
    intro e
    refine Finset.Subset.antisymm ?_ ?_
    · fin_cases e
      · exact subset_rfl
      · exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
      · exact h₂.trans (h₃.trans (h₄.trans h₅))
      · exact h₃.trans (h₄.trans h₅)
      · exact h₄.trans h₅
      · exact h₅
    · fin_cases e
      · exact subset_rfl
      · exact h₀
      · exact h₀.trans h₁
      · exact h₀.trans (h₁.trans h₂)
      · exact h₀.trans (h₁.trans (h₂.trans h₃))
      · exact h₀.trans (h₁.trans (h₂.trans (h₃.trans h₄)))
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((hγ.1 (σ.symm 0)).trans (hσ _).2.2)
  exact ⟨a, funext fun e => by
    rw [← σ.symm_apply_apply e]
    exact (all (σ e)).trans ha⟩

variable {D D' D'' : DrawnDiagram} {d d' : ℤ}

/-- Without crossings a chain map is its component at the oriented resolutions. -/
theorem toFun_apply (hD : D.numCrossings = 0) (F : GradedChainMap N D D' d) {i : ℤ}
    (h : D.stateDegree (orientedState D) = i) (h' : D'.stateDegree (orientedState D') = i)
    (x : D.Chain N ℤ i) : F.toFun i x ⟨orientedState D', h'⟩ =
      F.component (orientedState D) (orientedState D') (x ⟨orientedState D, h⟩) := by
  subst h
  exact Crossingless.toFun_apply hD F _ x _ h'

/-- Without crossings the component of a composite is the composite of the components. -/
theorem component_compose (hD : D.numCrossings = 0) (hD' : D'.numCrossings = 0)
    (F : GradedChainMap N D D' d) (G : GradedChainMap N D' D'' d') :
    (FoamKom.compose F G).component (orientedState D) (orientedState D'') =
      (G.component (orientedState D') (orientedState D'')).comp
        (F.component (orientedState D) (orientedState D')) := by
  classical
  refine LinearMap.ext fun v => ?_
  have h := stateDegree_orientedState D
  have h' := stateDegree_orientedState D'
  have h'' := stateDegree_orientedState D''
  have hv := toFun_apply hD (FoamKom.compose F G) h h'' (Pi.single ⟨_, h⟩ v)
  rw [Pi.single_eq_same] at hv
  refine hv.symm.trans ((toFun_apply hD' G h' h'' _).trans ?_)
  rw [toFun_apply hD F h h', Pi.single_eq_same, LinearMap.comp_apply]

/-- Without crossings chain maps with one component at the oriented resolutions have one map on
homology. -/
theorem homologyMap_eq_of_component_eq (k : Type) [CommRing k] (hD : D.numCrossings = 0)
    (hD' : D'.numCrossings = 0) {F : GradedChainMap N D D' d} {G : GradedChainMap N D D' d'}
    (h : F.component (orientedState D) (orientedState D') =
      G.component (orientedState D) (orientedState D')) : F.homologyMap k = G.homologyMap k := by
  have : IsEmpty (Fin D.numCrossings) := by rw [hD]; infer_instance
  have : IsEmpty (Fin D'.numCrossings) := by rw [hD']; infer_instance
  refine FlatMap.homologyMap_eq_of_toFun_eq fun i => LinearMap.ext fun x => funext fun ⟨s, hs⟩ => ?_
  obtain rfl : s = orientedState D' := funext fun c => isEmptyElim c
  have hi : D.stateDegree (orientedState D) = i :=
    (stateDegree_orientedState D).trans ((stateDegree_orientedState D').symm.trans hs)
  rw [toFun_apply hD F hi, toFun_apply hD G hi, h]

variable {i j : ℕ} {d₁ d₂ d₃ d : ℤ} {F₁ : GradedChainMap N emptyDiagram left d₁}
  {F₂ : GradedChainMap N left both d₂} {F₃ : GradedChainMap N both whole d₃}
  {F : GradedChainMap N emptyDiagram whole d}

/-- On the classes of foams two dotted discs merge to one. -/
theorem component_comp (h₁ : IsStepMap leftPolygon (-3, 0) i F₁)
    (h₂ : IsStepMap rightPolygon (3, 0) j F₂) (h₃ : IsStepMap square (0, 0) 0 F₃)
    (h : IsStepMap hexagon (0, 0) (i + j) F) :
    (F₃.component (orientedState both) (orientedState whole)).comp
        ((F₂.component (orientedState left) (orientedState both)).comp
          (F₁.component (orientedState emptyDiagram) (orientedState left))) =
      F.component (orientedState emptyDiagram) (orientedState whole) := by
  obtain ⟨p₁, e₁, r₁⟩ := exists_hasRoot (fun e => e.elim0) (fun _ => rfl) (isDrawnBy_empty _) h₁
    (j := 0) (by decide +kernel)
  obtain ⟨p₂, e₂, r₂⟩ := exists_hasRoot (fun _ => rfl) (fun _ => rfl)
    (isDrawnBy_drawing isPicture_left _) h₂ (j := 0) (by decide +kernel)
  obtain ⟨p₃, e₃, r₃⟩ := exists_hasRoot (fun _ => rfl) (fun _ => rfl)
    (isDrawnBy_drawing isPicture_both _) h₃ (j := 0) (by decide +kernel)
  obtain ⟨p, e, r⟩ := exists_hasRoot (fun e => e.elim0) (fun _ => rfl) (isDrawnBy_empty _) h
    (j := 0) (by decide +kernel)
  have hp : p₃ + (p₂ + p₁) = p := by
    rw [show stepEuler [] leftPolygon = 1 by decide +kernel] at e₁
    rw [show stepEuler leftSegments rightPolygon = 1 by decide +kernel] at e₂
    rw [show stepEuler bothSegments square = -1 by decide +kernel] at e₃
    rw [show stepEuler [] hexagon = 1 by decide +kernel] at e
    exact mul_left_cancel₀ two_ne_zero (by linear_combination e₁ + e₂ + e₃ - e)
  refine ThinStep.HasRoot.ext (fun _ => rfl) (fun γ hγ => exists_monochrome _ hγ)
    (fun a => ((r₃ a).comp ((r₂ a).comp (r₁ a)))) fun a => ?_
  convert r a using 1
  rw [← hp, zpow_add₀ (sphereRoot_ne_zero a), zpow_add₀ (sphereRoot_ne_zero a), pow_add, map_mul,
    pow_zero, map_one]
  ring

/-- **The product.** On homology two dotted discs merge to one. -/
theorem homologyMap_pants (k : Type) [CommRing k] (h₁ : IsStepMap leftPolygon (-3, 0) i F₁)
    (h₂ : IsStepMap rightPolygon (3, 0) j F₂) (h₃ : IsStepMap square (0, 0) 0 F₃)
    (h : IsStepMap hexagon (0, 0) (i + j) F) :
    (F₃.homologyMap k).comp ((F₂.homologyMap k).comp (F₁.homologyMap k)) = F.homologyMap k := by
  rw [← FoamKom.homologyMap_compose, ← FoamKom.homologyMap_compose]
  refine homologyMap_eq_of_component_eq k rfl rfl ?_
  rw [component_compose rfl rfl, component_compose rfl rfl, component_comp h₁ h₂ h₃ h]

variable (N)

/-- The disc with dots on the left. -/
theorem exists_disc_left (i : ℕ) : ∃ F : GradedChainMap N emptyDiagram left (2 * i - (N - 1)),
    IsStepMap leftPolygon (-3, 0) i F :=
  isStep_left.exists_isStepMap rfl rfl isDrawnBy_empty (isDrawnBy_drawing isPicture_left) i (j := 0)
    (by decide +kernel) (by simp [legWeight]; ring)

/-- The disc with dots on the right. -/
theorem exists_disc_right (j : ℕ) : ∃ F : GradedChainMap N left both (2 * j - (N - 1)),
    IsStepMap rightPolygon (3, 0) j F :=
  isStep_right.exists_isStepMap rfl rfl (isDrawnBy_drawing isPicture_left)
    (isDrawnBy_drawing isPicture_both) j (j := 0) (by decide +kernel) (by
      have h : ∀ k, (leftSegments.count (rightPolygon (k - 1), rightPolygon k) : ℤ) -
          leftSegments.count (rightPolygon k, rightPolygon (k - 1)) = 0 := by decide +kernel
      have h' : ∀ k, (leftSegments.count (rightPolygon k, rightPolygon (k + 1)) : ℤ) -
          leftSegments.count (rightPolygon (k + 1), rightPolygon k) = 0 := by decide +kernel
      simp only [h, h', legWeight]
      norm_num
      ring)

/-- The pair of pants. -/
theorem exists_pants : ∃ F : GradedChainMap N both whole (N - 1), IsStepMap square (0, 0) 0 F :=
  isStep_square.exists_isStepMap rfl rfl (isDrawnBy_drawing isPicture_both)
    (isDrawnBy_drawing isPicture_whole) 0 (j := 0) (by decide +kernel) (by
      have h : ∀ k,
          ((bothSegments.count (square (k - 1), square k) : ℤ) -
              bothSegments.count (square k, square (k - 1)) = 0 ∧
            (bothSegments.count (square k, square (k + 1)) : ℤ) -
              bothSegments.count (square (k + 1), square k) = -1) ∨
          ((bothSegments.count (square (k - 1), square k) : ℤ) -
              bothSegments.count (square k, square (k - 1)) = -1 ∧
            (bothSegments.count (square k, square (k + 1)) : ℤ) -
              bothSegments.count (square (k + 1), square k) = 0) := by decide +kernel
      have h' : legWeight N 1 0 (-1) = N - 1 ∧ legWeight N 1 (-1) 0 = N - 1 := by
        norm_num [legWeight]
      rw [Finset.sum_congr rfl fun k _ => (h k).elim (fun e => by rw [e.1, e.2, h'.1])
        fun e => by rw [e.1, e.2, h'.2]]
      norm_num
      ring)

/-- The disc with dots in the hexagon. -/
theorem exists_disc (i : ℕ) : ∃ F : GradedChainMap N emptyDiagram whole (2 * i - (N - 1)),
    IsStepMap hexagon (0, 0) i F :=
  isStep_hexagon.exists_isStepMap rfl rfl isDrawnBy_empty (isDrawnBy_drawing isPicture_whole) i
    (j := 0) (by decide +kernel) (by simp [legWeight]; ring)

end Supplements.Unknot
