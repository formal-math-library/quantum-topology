/-
Diagrams of the unknot and of unlinks that differ by one move.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams
import Canon.Lemmas.FloerAnalysis.Diagram.StabilisedSphereDiagram
import Canon.Lemmas.Links2.LinkFloer.Beside
import Canon.Published2.HeegaardStabilisation

/-!
# Diagrams that differ by one move

Two diagrams of the unknot on the torus differ by an isotopy.  With the second basepoints next to
the first ones, small diagrams that differ by a handleslide or by a stabilisation become diagrams of
unlinks.

## Main definitions

* `Published2.LinkFloer.Moves.crossed`: a meridian and a longitude of the torus, as a diagram of the
  unknot, with the longitude at any angle.
* `Published2.LinkFloer.Moves.slideBefore`, `slideAfter`: two diagrams on the sphere whose lower
  circles differ by a handleslide.
* `Published2.LinkFloer.Moves.base`, `stabilised`: a diagram on the sphere and its stabilisation, by
  `isSumMap_stabilised`.
-/

open Set FloerAnalysis Metric
open FloerAnalysis.SphereDiagrams FloerAnalysis.PlaneCircles
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace Published2.LinkFloer.Moves

open GenusOneDiagrams in
/-- The second basepoint is not on the longitude at the angle `3π / 4`. -/
theorem secondPoint_ne_exp_three_quarters : secondPoint.1 ≠ Circle.exp (3 * Real.pi / 4) :=
  secondPoint_ne (by linarith [Real.pi_pos])
    (by rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith [Real.pi_pos])

open GenusOneDiagrams in
/-- The diagram of the unknot on the torus whose upper circle is the longitude at the angle `a`. -/
@[reducible] def crossed (a : ℝ) (ha : Circle.exp a ≠ 1) (ha' : secondPoint.1 ≠ Circle.exp a) :
    LinkDiagram where
  toPointedDiagram := crossDiagram a ha
  z _ := secondPoint
  basepoint_injective := Function.Injective.sumElim (fun m n _ => Subsingleton.elim m n)
    (fun m n _ => Subsingleton.elim m n) fun _ _ h => secondPoint_ne_one (congrArg Prod.fst h).symm
  lower_component_z _ hp := ⟨0, TorusCircles.mem_compl_meridian (p := secondPoint)
    (fun h => exp_pi_ne_one h.symm) (fun h => hp (TorusCircles.mem_meridian.2 h)),
    fun _ _ => Subsingleton.elim _ _⟩
  upper_component_z _ hp := ⟨0, TorusCircles.mem_compl_longitude (p := secondPoint) ha'
    (fun h => hp (TorusCircles.mem_longitude.2 h)), fun _ _ => Subsingleton.elim _ _⟩

/-! ### A handleslide -/

/-- The image in the sphere of a disc of the plane is connected. -/
theorem isPreconnected_image_ball (a : ℂ) (r : ℝ) :
    IsPreconnected (((↑) : ℂ → OnePoint ℂ) '' ball a r) :=
  (convex_ball a r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

/-- A disc that is small with respect to the distance of its centre from two round circles misses
both circles. -/
theorem image_ball_subset {a c₀ c₁ : ℂ} {ρ r₀ r₁ : ℝ} (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    (h : ρ ≤ |‖a - c₀‖ - r₀| ∧ ρ ≤ |‖a - c₁‖ - r₁|) : ((↑) : ℂ → OnePoint ℂ) '' ball a ρ ⊆
      (⋃ i : Fin 2, range (![planeCircle c₀ r₀, planeCircle c₁ r₁] i))ᶜ := by
  rintro _ ⟨ζ, hζ, rfl⟩ hmem
  have key : ∀ (c : ℂ) (r : ℝ), ‖ζ - c‖ = r → |‖a - c‖ - r| < ρ := fun c r hr => by
    rw [← hr]
    refine (abs_norm_sub_norm_le _ _).trans_lt ?_
    rwa [sub_sub_sub_cancel_right, norm_sub_rev, ← mem_ball_iff_norm]
  rcases (coe_mem_iUnion_pair h₀ h₁ ζ).1 hmem with hm | hm
  exacts [absurd h.1 (not_le.2 (key _ _ hm)), absurd h.2 (not_le.2 (key _ _ hm))]

/-- The basepoints `1 / 16`, `17 / 16` and `81 / 16` next to `0`, `1` and `5`. -/
def slideZ (m : Fin 3) : OnePoint ℂ := ((threePoints m + 1 / 16 : ℂ) : OnePoint ℂ)

/-- The basepoint next to a basepoint lies in a small disc about it. -/
theorem slideZ_mem (m : Fin 3) :
    slideZ m ∈ ((↑) : ℂ → OnePoint ℂ) '' ball (threePoints m) (1 / 8) :=
  mem_image_of_mem _ (by rw [mem_ball_iff_norm, add_sub_cancel_left]; norm_num)

/-- The basepoint next to a basepoint is another point. -/
theorem ne_slideZ (m : Fin 3) : (threePoints m : OnePoint ℂ) ≠ slideZ m := fun h => by
  have := OnePoint.coe_injective h
  norm_num at this

/-- A diagram of the unlink with three components, with the lower circles of radius `1 / 4` about
`0` and about `1`. -/
@[reducible] def slideBefore : LinkDiagram :=
  LinkDiagram.beside SphereDiagrams.slideBefore slideZ
    (fun m => ((↑) : ℂ → OnePoint ℂ) '' ball (threePoints m) (1 / 8))
    (fun m => isPreconnected_image_ball _ _)
    (fun m => mem_image_of_mem _ (mem_ball_self (by norm_num)))
    slideZ_mem
    (fun m => image_ball_subset (by norm_num) (by norm_num) (by
      fin_cases m <;> constructor <;> norm_num [threePoints, le_abs]))
    (fun m => image_ball_subset (by norm_num) (by norm_num) (by
      fin_cases m <;> constructor <;> norm_num [threePoints, le_abs]))
    ne_slideZ

/-- The same diagram with the lower circle about `1` slid over the one about `0`. -/
@[reducible] def slideAfter : LinkDiagram :=
  LinkDiagram.beside SphereDiagrams.slideAfter slideZ
    (fun m => ((↑) : ℂ → OnePoint ℂ) '' ball (threePoints m) (1 / 8))
    (fun m => isPreconnected_image_ball _ _)
    (fun m => mem_image_of_mem _ (mem_ball_self (by norm_num)))
    slideZ_mem
    (fun m => image_ball_subset (by norm_num) (by norm_num) (by
      fin_cases m <;> constructor <;> norm_num [threePoints, le_abs]))
    (fun m => image_ball_subset (by norm_num) (by norm_num) (by
      fin_cases m <;> constructor <;> norm_num [threePoints, le_abs]))
    ne_slideZ

/-- The diagram has the upper circles of radius `1 / 8` and `2` about `0` and the basepoints
above. -/
theorem slideBefore_eq : slideBefore.k = 3 ∧
    range (range ∘ slideBefore.upper) = range (range ∘ slideUpper) ∧
    ∀ m : Fin 3, slideBefore.w m = (threePoints m : OnePoint ℂ) ∧ slideBefore.z m = slideZ m :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- The other diagram has the same upper circles and the same basepoints. -/
theorem slideAfter_eq : slideAfter.k = 3 ∧
    range (range ∘ slideAfter.upper) = range (range ∘ slideUpper) ∧
    ∀ m : Fin 3, slideAfter.w m = (threePoints m : OnePoint ℂ) ∧ slideAfter.z m = slideZ m :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-! ### A stabilisation -/

open FloerAnalysis.StabilisedSphere HeegaardFloer

/-- The first basepoints `0` and `4` of the diagram on the sphere. -/
def twoPoints : Fin 2 → ℂ := ![0, 4]

/-- A small disc about a basepoint misses both circles. -/
theorem notMem_circle (m : Fin 2) (b : Bool) {ζ : ℂ} (hζ : ζ ∈ ball (twoPoints m) (1 / 8)) :
    ‖ζ - centre b‖ ≠ 1 := fun h => by
  rw [mem_ball_iff_norm] at hζ
  have h1 := norm_sub_le_norm_sub_add_norm_sub ζ (twoPoints m) (centre b)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (twoPoints m) ζ (centre b)
  rw [norm_sub_rev (twoPoints m) ζ] at h2
  have h3 : ‖twoPoints m - centre b‖ ≤ 1 / 2 ∨ 3 ≤ ‖twoPoints m - centre b‖ := by
    fin_cases m <;> cases b <;> simp [twoPoints, centre] <;> norm_num
  rcases h3 with h3 | h3 <;> linarith

/-- A point next to the basepoint. -/
theorem add_mem_ball (m : Fin 2) : twoPoints m + 1 / 16 ∈ ball (twoPoints m) (1 / 8) := by
  rw [mem_ball_iff_norm, add_sub_cancel_left]
  norm_num

/-- A diagram of the unlink with two components on the sphere. -/
@[reducible] def base : LinkDiagram :=
  LinkDiagram.beside baseDiagram (fun m : Fin 2 => ((twoPoints m + 1 / 16 : ℂ) : OnePoint ℂ))
    (fun m : Fin 2 => ((↑) : ℂ → OnePoint ℂ) '' ball (twoPoints m) (1 / 8))
    (fun _ => isPreconnected_image_ball _ _)
    (fun _ => mem_image_of_mem _ (mem_ball_self (by norm_num)))
    (fun m => mem_image_of_mem _ (add_mem_ball m))
    (fun m => by
      rintro _ ⟨ζ, hζ, rfl⟩ h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact notMem_circle m false hζ ((coe_mem_range_planeCircle one_pos).1 hi))
    (fun m => by
      rintro _ ⟨ζ, hζ, rfl⟩ h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact notMem_circle m true hζ ((coe_mem_range_planeCircle one_pos).1 hi))
    fun m h => by
      have := OnePoint.coe_injective h
      norm_num [twoPoints] at this

/-- The stabilisation of this diagram on the torus. -/
@[reducible] def stabilised : LinkDiagram :=
  LinkDiagram.beside stabilisedDiagram (fun m : Fin 2 => planeMap (twoPoints m + 1 / 16))
    (fun m : Fin 2 => planeMap '' ball (twoPoints m) (1 / 8))
    (fun _ => (convex_ball _ _).isPreconnected.image _ contMDiff_planeMap.continuous.continuousOn)
    (fun m : Fin 2 => by
      have h : torusW m = planeMap (twoPoints m) := by fin_cases m <;> rfl
      exact ⟨_, mem_ball_self (by norm_num), h.symm⟩)
    (fun m => mem_image_of_mem _ (add_mem_ball m))
    (fun m => by
      rintro _ ⟨ζ, hζ, rfl⟩ h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      change Fin 2 at i
      fin_cases i
      · obtain ⟨ξ, hξ, he⟩ := (range_torusCircle _).subset hi
        exact notMem_circle m false hζ (injective_planeMap he ▸ mem_sphere_iff_norm.1 hξ)
      · exact planeMap_notMem _ (Or.inl hi))
    (fun m => by
      rintro _ ⟨ζ, hζ, rfl⟩ h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      change Fin 2 at i
      fin_cases i
      · obtain ⟨ξ, hξ, he⟩ := (range_torusCircle _).subset hi
        exact notMem_circle m true hζ (injective_planeMap he ▸ mem_sphere_iff_norm.1 hξ)
      · exact planeMap_notMem _ (Or.inr hi))
    fun m h => by
      have h' : torusW m = planeMap (twoPoints m) := by fin_cases m <;> rfl
      have := injective_planeMap (h'.symm.trans h)
      norm_num at this

/-- The torus with its two new circles replaces the point `∞` of the sphere, and carries the
basepoints to those with the same numbers. -/
theorem isSumMap_stabilised : HeegaardStabilisation.IsSumMap base.toPointedDiagram (range base.z)
      stabilised.toPointedDiagram (range stabilised.z) OnePoint.infty sumMap ∧
    ∀ m : Fin 2, sumMap (base.w m) = stabilised.w m ∧ sumMap (base.z m) = stabilised.z m := by
  refine ⟨⟨fun h => h.elim infty_notMem_baseDiagram fun ⟨m, hm⟩ => OnePoint.coe_ne_infty _ hm, rfl,
    (range_comp sumMap base.z).symm, image_sumMap_w, contMDiffOn_sumMap, contMDiffOn_sumMap_symm,
    fun _ hx => det_mfderiv_sumMap_pos hx, (1 : Fin 2), (1 : Fin 2),
    ⟨_, range_firstCircle_inter⟩, rfl, range_lower_stabilisedDiagram,
    range_upper_stabilisedDiagram⟩, fun m => ⟨?_, rfl⟩⟩
  fin_cases m <;> rfl

end Published2.LinkFloer.Moves
