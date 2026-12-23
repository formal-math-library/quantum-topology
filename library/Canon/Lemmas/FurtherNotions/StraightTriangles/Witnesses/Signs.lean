/-
The signs of the straight triangles of the torus.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount.Witnesses.StraightTriangles
import Canon.Lemmas.FloerApplications.Signs.Triangle.Twist
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.Naturality.StraightSpinClasses
import Canon.Lemmas.FloerAnalysis.TRI.ComplexStructureFamily
import Canon.Lemmas.FurtherNotions.StraightTriangles.Corners
import Canon.Lemmas.StatementNotions.SignedTriangleMap.DataSystems
import Canon.Lemmas.StatementNotions.SignedTriangleMap.ImmersedTriangle
import Canon.Models.FloerAnalysis.TorusTripleDiagram

/-!
# Signs of straight triangles

Three straight circles of the torus cross pairwise once and have one holomorphic triangle in each
class.  It is an immersion, so every coherent system gives it a sign; and systems exist for all
choices of these signs.  With the basepoint in the hexagon the classes of a given multiplicity are
two or none, so a signed count at a level is the sum of two signs or zero.

## Main definitions and results

* `FurtherNotions.StraightTriangles.HasSigns o e`: the triangles have the signs `e`.
* `FurtherNotions.StraightTriangles.exists_hasSigns`: every system has some.
* `FurtherNotions.StraightTriangles.levelCount_eq`: the counts.
* `FurtherNotions.StraightTriangles.exists_system`: all signs occur.
-/

open scoped Manifold ContDiff Real
open Set Metric Complex HeegaardFloer HeegaardFloer.AngleTorus FloerAnalysis
open FloerAnalysis.TorusTriple FloerAnalysis.ScaledTriangle FloerAnalysis.TriangleModel
open FarFloer.ContactIndependence (TriangleOrientation)
open HeegaardFloer.ClassMaslov (turn)
open FurtherProofs.NeckTriangles (isImmersedChart_proj planeChart)

noncomputable section

namespace FurtherNotions.StraightTriangles

variable {𝒥ab 𝒥bc 𝒥ac :
    Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ curveA)) (torus (range ∘ curveB))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ curveB)) (torus (range ∘ curveC))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ curveA)) (torus (range ∘ curveC))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))}
  {G : Set ↥(torus (range ∘ curveA) ∩ torus (range ∘ curveB))}
  (o : TriangleOrientation oab obc oac (complexStructurePath _) (complexStructurePath _)
    (complexStructurePath _) 𝒦 G)
  (hK : (fun _ => complexStructure _) ∈ 𝒦)

include hK in
/-- **The sign of a straight triangle.** -/
theorem exists_hasTriangleSign {x : ↥(torus (range ∘ curveA) ∩ torus (range ∘ curveB))}
    {y : ↥(torus (range ∘ curveB) ∩ torus (range ∘ curveC))}
    {v : ↥(torus (range ∘ curveA) ∩ torus (range ∘ curveC))}
    {ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB)) (torus (range ∘ curveC))
      x.1 y.1 v.1} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) (fun _ => complexStructure _) ψ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      o.HasTriangleSign (fun _ => complexStructure _) ψ u ε ∧
        o.triangleSign (fun _ => complexStructure _) ψ u = ε := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨v, hv⟩ := v
  obtain rfl := (eq_torusPt_of_mem x).1 hx
  obtain rfl := (eq_torusPt_of_mem y).2.1 hy
  obtain rfl := (eq_torusPt_of_mem v).2.2 hv
  obtain ⟨Δ⟩ := TorusTriple.diagram.nonempty_multiAnalyticData
  obtain ⟨m, L, hL, hUL⟩ := exists_straight_lift hu.1
  have hp := Δ.isNearlySymmetricPathFor_complexStructurePath
  have hmem : ∀ t : ℝ, exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  set W := diskExtension L with hW
  have hWL : ∀ t : ℝ, W (exp (t * I)) = L ⟨_, hmem t⟩ := fun t => dif_pos (hmem t)
  have hA : ∀ t ∈ Icc (-(π / 2)) (π / 2), (W (exp (t * I))).im = 0 := fun t ht => by
    rw [hWL]
    exact hL.1 _ (norm_exp_ofReal_mul_I t) (by
      rw [exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht)
  have hC : ∀ t ∈ Icc (π / 2) π, (W (exp (t * I))).re + (W (exp (t * I))).im = scale m :=
    fun t ht => by
      rw [hWL]
      exact hL.2.2 _ (norm_exp_ofReal_mul_I t) (by
        rw [exp_ofReal_mul_I_re]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2, Real.pi_pos])) (by
        rw [exp_ofReal_mul_I_im]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2)
  have hB : ∀ t ∈ Icc π (3 * π / 2), (W (exp (t * I))).re = 0 := fun t ht => by
    rw [hWL]
    exact hL.2.1 _ (norm_exp_ofReal_mul_I t) (by
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos])
        (by linarith [ht.2])) (by
      rw [exp_ofReal_mul_I_im, ← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2, Real.pi_pos]))
  have hA' : ∀ t ∈ Icc (-(π / 2)) (π / 2), curve 1 (Circle.exp (W (exp (t * I))).re) =
      proj (W (exp (t * I))) := fun t ht => Prod.ext rfl (by
    show (1 : Circle) = Circle.exp _
    rw [hA t ht, Circle.exp_zero])
  have hB' : ∀ t ∈ Icc π (3 * π / 2), curve 0 (Circle.exp (W (exp (t * I))).im) =
      proj (W (exp (t * I))) := fun t ht => Prod.ext (by
    show (1 : Circle) = Circle.exp _
    rw [hB t ht, Circle.exp_zero]) rfl
  have hC' : ∀ t ∈ Icc (π / 2) π, curve 2 (Circle.exp (W (exp (t * I))).re) =
      proj (W (exp (t * I))) := fun t ht => Prod.ext rfl (by
    show Circle.exp π * (Circle.exp _)⁻¹ = Circle.exp _
    rw [mul_inv_eq_iff_eq_mul, ← Circle.exp_add, add_comm, hC t ht, exp_scale])
  refine StatementNotions.exists_hasTriangleSign_of_immersed Δ (i := 1) (j := 0) (l := 2) (by decide)
    (by decide) (by decide) hp hp hp (Δ.isTriangleFamily_complexStructure 1 0 2) o hK hu
    (h := fun _ => proj) (O := fun _ => univ) (χ := fun _ => planeChart)
    (w := fun _ => W) (fun _ => isImmersedChart_proj)
    (fun _ => MultiplicityUnique.continuousOn_diskExtension L) (fun _ _ _ => mem_univ _)
    (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h)
    (fun z => ?_)
    (σa := fun t _ => Circle.exp (W (exp (t * I))).re)
    (σb := fun t _ => Circle.exp (W (exp (t * I))).im)
    (σc := fun t _ => Circle.exp (W (exp (t * I))).re) (La := fun _ _ => 0)
    (Lb := fun _ _ => π / 2) (Lc := fun _ _ => 3 * π / 4)
    (fun t ht _ => hA' t ht) (fun t ht _ => hC' t ht) (fun t ht _ => hB' t ht)
    (fun _ => continuousOn_const) (fun _ => continuousOn_const) (fun _ => continuousOn_const)
    (fun t ht k => ?_) (fun t ht k => ?_) (fun t ht k => ?_)
    (mx := fun _ => 0) (my := fun _ => 0) (mv := fun _ => 0) (fun k => ?_) (fun k => ?_)
    (fun k => ?_) (fun _ => by simp)
  · rw [hUL, hW, diskExtension, dif_pos z.2]
    rfl
  · rw [show chartVelocity _ _ _ = _ from chartVelocity_planeChart 1 (hA' t ht)]
    simp [turn]
  · rw [show chartVelocity _ _ _ = _ from chartVelocity_planeChart 2 (hC' t ht)]
    have h1 : ((2 * (3 * π / 4) : ℝ) : ℂ) * I = (3 * π / 2 : ℝ) * I := by push_cast; ring
    have h2 : ((‖(1 - I : ℂ)‖ : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← ofReal_pow, ← normSq_eq_norm_sq]
      norm_num [normSq_apply]
    show turn (1 - I) = _
    rw [turn, div_pow, h2, h1, ModelDisk.exp_three_pi_div_two_mul_I, sub_sq, I_sq]
    ring
  · rw [show chartVelocity _ _ _ = _ from chartVelocity_planeChart 0 (hB' t ht)]
    have h1 : ((2 * (π / 2) : ℝ) : ℂ) = π := by push_cast; ring
    show turn I = _
    rw [turn, norm_I, ofReal_one, div_one, I_sq, h1, exp_pi_mul_I]
  · constructor <;> simp <;> linarith [Real.pi_pos]
  · constructor <;> simp <;> linarith [Real.pi_pos]
  · constructor <;> simp <;> linarith [Real.pi_pos]

/-- The holomorphic triangle of the `m`-th class has the sign `e m`, for every `m`. -/
def HasSigns (e : ℤ → ℤˣ) : Prop :=
  ∀ m, ∃ u, triangleModuli 𝓘(ℝ, Fin 1 → ℂ) (fun _ => complexStructure _) (scaledClass m) = {u} ∧
    o.HasTriangleSign (x := firstCorner) (y := middleCorner) (v := lastCorner)
      (fun _ => complexStructure _) (scaledClass m) u (e m)

include hK in
/-- **Every straight triangle has a sign.** -/
theorem exists_hasSigns : ∃ e, HasSigns o e := by
  have key : ∀ m, ∃ (ε : ℤˣ) (u : _), triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure _) (scaledClass m) = {u} ∧
      o.HasTriangleSign (x := firstCorner) (y := middleCorner) (v := lastCorner)
        (fun _ => complexStructure _) (scaledClass m) u ε := by
    intro m
    obtain ⟨u, hu⟩ := exists_triangleModuli_eq m
    obtain ⟨ε, hε, hs, -⟩ := exists_hasTriangleSign o hK (x := firstCorner) (y := middleCorner)
      (v := lastCorner) (ψ := scaledClass m) (hu.ge rfl)
    rcases hε with rfl | rfl
    exacts [⟨1, u, hu, hs⟩, ⟨-1, u, hu, hs⟩]
  exact ⟨_, fun m => (key m).choose_spec⟩

/-- **The counts of straight triangles.** -/
theorem levelCount_eq {e : ℤ → ℤˣ} (h : HasSigns o e) (n : ℤ) :
    (∀ m, 2 * n = m * (m + 1) → o.levelCount TorusTriple.basepoint (fun _ => complexStructure _)
      firstCorner middleCorner lastCorner n = e m + e (-1 - m)) ∧
      ((∀ m, 2 * n ≠ m * (m + 1)) → o.levelCount TorusTriple.basepoint
        (fun _ => complexStructure _) firstCorner middleCorner lastCorner n = 0) := by
  choose u hu hs using h
  have hb : Function.Bijective scaledClass :=
    ⟨scaledClass_injective, fun ψ => (exists_eq_scaledClass ψ).imp fun _ h => h.symm⟩
  have hP : ∀ m, ((∀ μ, IsTriangleIndex (range ∘ curveA) (range ∘ curveB) (range ∘ curveC)
      (scaledClass m) μ ↔ μ = 0) ∧ ∀ k, IsTriangleMultiplicity TorusTriple.basepoint
        (scaledClass m) k ↔ k = n) ↔ 2 * n = m * (m + 1) := fun m => by
    simp only [isTriangleIndex_iff, implies_true, true_and,
      isTriangleMultiplicity_basepoint_iff]
    exact ⟨fun h => (h n).2 rfl, fun h k => by omega⟩
  have key : o.levelCount TorusTriple.basepoint
      (fun _ => complexStructure _) firstCorner middleCorner
        lastCorner n = ∑ᶠ m ∈ {m : ℤ | 2 * n = m * (m + 1)}, (e m : ℤ) := by
    rw [finsum_mem_def]
    refine (finsum_eq_of_bijective scaledClass hb fun m => ?_).symm
    rw [hu, finsum_mem_singleton, o.triangleSign_eq (hs m)]
    by_cases hm : 2 * n = m * (m + 1)
    · exact (indicator_of_mem (s := {m : ℤ | 2 * n = m * (m + 1)}) hm _).trans
        (if_pos ((hP m).2 hm)).symm
    · exact (indicator_of_notMem (s := {m : ℤ | 2 * n = m * (m + 1)}) hm _).trans
        (if_neg fun h => hm ((hP m).1 h)).symm
  rw [key]
  refine ⟨fun m hm => ?_, fun hm => ?_⟩
  · rw [show {m : ℤ | 2 * n = m * (m + 1)} = {m, -1 - m} from ?_, finsum_mem_pair (by omega)]
    ext k
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hk => ?_, ?_⟩
    · have : (k - m) * (k + m + 1) = 0 := by linear_combination hm - hk
      rcases mul_eq_zero.1 this with h | h
      exacts [Or.inl (by omega), Or.inr (by omega)]
    · rintro (rfl | rfl)
      exacts [hm, by linear_combination hm]
  · rw [show {m : ℤ | 2 * n = m * (m + 1)} = ∅ from eq_empty_of_forall_notMem hm, finsum_mem_empty]

/-! ### All signs occur -/

section Number

variable {x y v x' y' v' : SymmetricProductSpace AngleTorus 1}

/-- A class has one multiplicity at the point of a region. -/
theorem existsUnique_multiplicity (r : Fin 3) (ψ : TriangleClass (torus (range ∘ curveA))
    (torus (range ∘ curveB)) (torus (range ∘ curveC)) x y v) :
    ∃! n, IsTriangleMultiplicity (regionPoint r) ψ n :=
  have h : ∀ j, regionPoint r ∉ range (curve j) := fun j h =>
    regionSet_subset r (regionPoint_mem r) (mem_iUnion.2 ⟨j, h⟩)
  existsUnique_isTriangleMultiplicity (fun _ => h 1) (fun _ => h 0) (fun _ => h 2) ψ

/-- The number of a class of triangles: by how much it covers the first region more than the
hexagon, less one. -/
def number (ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB))
    (torus (range ∘ curveC)) x y v) : ℤ :=
  (existsUnique_multiplicity 0 ψ).exists.choose - (existsUnique_multiplicity 1 ψ).exists.choose - 1

/-- The number from two multiplicities. -/
theorem number_eq {ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB))
    (torus (range ∘ curveC)) x y v} {n k : ℤ} (hn : IsTriangleMultiplicity (regionPoint 0) ψ n)
    (hk : IsTriangleMultiplicity (regionPoint 1) ψ k) : number ψ = n - k - 1 := by
  rw [number, (existsUnique_multiplicity 0 ψ).unique (Exists.choose_spec _) hn,
    (existsUnique_multiplicity 1 ψ).unique (Exists.choose_spec _) hk]

/-- The `m`-th class has the number `m`. -/
theorem number_scaledClass (m : ℤ) : number (scaledClass m) = m := by
  rw [number_eq (isTriangleMultiplicity_regionCount m (regionPoint_mem 0))
    (isTriangleMultiplicity_regionCount m (regionPoint_mem 1))]
  have h := two_mul_regionCount m
  linarith [h.1, h.2.1]

/-- The number does not change when the multiplicities are raised by a constant. -/
theorem number_eq_number {ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB))
    (torus (range ∘ curveC)) x y v} {ψ' : TriangleClass (torus (range ∘ curveA))
    (torus (range ∘ curveB)) (torus (range ∘ curveC)) x' y' v'} {l : ℤ}
    (h : ∀ r n, IsTriangleMultiplicity (regionPoint r) ψ n →
      IsTriangleMultiplicity (regionPoint r) ψ' (l + n)) : number ψ' = number ψ := by
  obtain ⟨n, hn, -⟩ := existsUnique_multiplicity 0 ψ
  obtain ⟨k, hk, -⟩ := existsUnique_multiplicity 1 ψ
  rw [number_eq hn hk, number_eq (h 0 n hn) (h 1 k hk)]
  ring

/-- The points of the regions are off the circles. -/
theorem regionPoint_notMem (r j : Fin 3) : regionPoint r ∉ range (curve j) := fun h =>
  regionSet_subset r (regionPoint_mem r) (mem_iUnion.2 ⟨j, h⟩)

/-- A class of disks between two of the circles has one multiplicity. -/
theorem exists_multiplicity {j k : Fin 3} (hjk : j ≠ k)
    (φ : WhitneyClass (torus (range ∘ fun _ : Fin 1 => curve j))
      (torus (range ∘ fun _ : Fin 1 => curve k)) x' x) :
    ∃ l, ∀ r, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ fun _ : Fin 1 => curve j)
      (range ∘ fun _ : Fin 1 => curve k) (regionPoint r) φ l := by
  obtain ⟨l, hl⟩ := CLS.exists_hasClassMultiplicity (fun _ => regionPoint_notMem 0 j)
    (fun _ => regionPoint_notMem 0 k) φ
  exact ⟨l, fun r => isClassMultiplicity_congr hjk (regionSet_subset 0 (regionPoint_mem 0))
    (regionSet_subset r (regionPoint_mem r)) hl⟩

/-- The number does not change when a disk is spliced at the first corner. -/
theorem number_spliceFirst (φ : WhitneyClass (torus (range ∘ curveA)) (torus (range ∘ curveB)) x' x)
    (ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB)) (torus (range ∘ curveC))
      x y v) : number (spliceFirst φ ψ) = number ψ := by
  obtain ⟨l, hl⟩ := exists_multiplicity (j := 1) (k := 0) (by decide) φ
  exact number_eq_number fun r n hn => isTriangleMultiplicity_spliceFirst
    (fun _ => regionPoint_notMem r 1) (fun _ => regionPoint_notMem r 0)
    (fun _ => regionPoint_notMem r 2) (hl r) hn

/-- The number does not change when a disk is spliced at the middle corner. -/
theorem number_spliceSecond
    (φ : WhitneyClass (torus (range ∘ curveB)) (torus (range ∘ curveC)) y' y)
    (ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB)) (torus (range ∘ curveC))
      x y v) : number (spliceSecond φ ψ) = number ψ := by
  obtain ⟨l, hl⟩ := exists_multiplicity (j := 0) (k := 2) (by decide) φ
  exact number_eq_number fun r n hn => isTriangleMultiplicity_spliceSecond
    (fun _ => regionPoint_notMem r 1) (fun _ => regionPoint_notMem r 0)
    (fun _ => regionPoint_notMem r 2) (hl r) hn

/-- The number does not change when a disk is spliced at the last corner. -/
theorem number_spliceThird
    (ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB)) (torus (range ∘ curveC))
      x y v) (φ : WhitneyClass (torus (range ∘ curveA)) (torus (range ∘ curveC)) v v') :
    number (spliceThird ψ φ) = number ψ := by
  obtain ⟨l, hl⟩ := exists_multiplicity (j := 1) (k := 2) (by decide) φ
  exact number_eq_number fun r n hn => add_comm n l ▸ isTriangleMultiplicity_spliceThird
    (fun _ => regionPoint_notMem r 1) (fun _ => regionPoint_notMem r 0)
    (fun _ => regionPoint_notMem r 2) hn (hl r)

end Number

/-- The signs of a system can be replaced by any others. -/
theorem exists_twist {e s : ℤ → ℤˣ} (h : HasSigns o s) :
    ∃ o' : TriangleOrientation oab obc oac (complexStructurePath _) (complexStructurePath _)
      (complexStructurePath _) 𝒦 G, HasSigns o' e := by
  have h1 : ∀ {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))}
      {Tα Tβ : Set (SymmetricProductSpace AngleTorus 1)} (o : CoherentOrientation 𝒥 Tα Tβ)
      ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : SymmetricProductSpace AngleTorus 1) y),
      Orientation.HasSignRatio o o φ 1 := fun o x y φ J r _ _ b _ => by simp
  refine ⟨FarFloer.Signs.twistTriangle o (fun _ _ _ ψ => e (number ψ) * s (number ψ)) (h1 oab)
    (h1 obc) (h1 oac) (fun _ _ _ _ φ ψ => ?_) (fun _ _ _ _ φ ψ => ?_) (fun _ _ _ _ ψ φ => ?_),
    fun m => ?_⟩
  · rw [number_spliceFirst, one_mul]
  · rw [number_spliceSecond, one_mul]
  · rw [number_spliceThird, mul_one]
  · obtain ⟨u, hu, hs⟩ := h m
    obtain ⟨hK, hu', r, b, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hs
    refine ⟨u, hu, hK, hu', r, b, h₁, h₂, h₃, h₄, h₅, h₆, ?_⟩
    refine (congrArg (_ * ·) h₇).trans ?_
    beta_reduce
    rw [number_scaledClass, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]

/-- **All signs occur**: there are systems in which the triangles have any given signs. -/
theorem exists_system (G : Set ↥(torus (range ∘ curveA) ∩ torus (range ∘ curveB)))
    (e : ℤ → ℤˣ) :
    ∃ (oab : CoherentOrientation {complexStructurePath _} (torus (range ∘ curveA))
        (torus (range ∘ curveB)))
      (obc : CoherentOrientation {complexStructurePath _} (torus (range ∘ curveB))
        (torus (range ∘ curveC)))
      (oac : CoherentOrientation {complexStructurePath _} (torus (range ∘ curveA))
        (torus (range ∘ curveC)))
      (o : TriangleOrientation oab obc oac (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) {fun _ => complexStructure _} G), HasSigns o e := by
  obtain ⟨Δ⟩ := TorusTriple.diagram.nonempty_multiAnalyticData
  have hp := Δ.isNearlySymmetricPathFor_complexStructurePath
  obtain ⟨oab, obc, oac, h⟩ := StatementNotions.exists_systems_of_data Δ (i := 1) (j := 0) (l := 2)
    (𝒥ab := {complexStructurePath _}) (𝒥bc := {complexStructurePath _})
    (𝒥ac := {complexStructurePath _}) (by decide) (by decide) (by decide)
    (fun J hJ => hJ ▸ StatementNotions.isTamedPath_of_mem Δ (by decide) hp)
    (fun J hJ => hJ ▸ StatementNotions.isTamedPath_of_mem Δ (by decide) hp)
    (fun J hJ => hJ ▸ StatementNotions.isTamedPath_of_mem Δ (by decide) hp)
  obtain ⟨o⟩ := h _ hp _ hp (complexStructurePath _) G fun x _ y _ =>
    Subtype.ext ((eq_torusPt_of_mem x).1 x.2 |>.trans ((eq_torusPt_of_mem y).1 y.2).symm)
  obtain ⟨o⟩ := StatementNotions.nonempty_triangleOrientation_restrict
    (𝒦 := {fun _ => complexStructure _}) (G := G) o subset_rfl subset_rfl subset_rfl
    (fun K hK => ⟨1, hK ▸ Δ.isTriangleFamily_complexStructure 1 0 2⟩) o.degree_eq_zero
  obtain ⟨s, hs⟩ := exists_hasSigns o rfl
  obtain ⟨o', ho'⟩ := exists_twist o (e := e) hs
  exact ⟨_, _, _, o', ho'⟩

end FurtherNotions.StraightTriangles
