import Canon.Lemmas.Geometry.Manifold.PlanarDiagramExamples
import Canon.Lemmas.Geometry.Manifold.SelfCrossingSurface
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Sheet data for a fold surface that crosses itself

The slab `ℝ² × I` is one chart of two crossing folds for the graphic of `SelfCrossingSurface`, and
for every finite set `S` it carries sheet data with the sheets `S` on the left of both planes, one
pair more on the right of one plane and two pairs more on the right of both.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace GenericMap.SelfCrossing

/-! ### The crossing -/

theorem locus_eq : graphic.locus = surface := by
  show (⋃ _ : Unit, surface) ∪ (⋃ a : Empty, a.elim) ∪ ↑(∅ : Finset (Fin 3 → ℝ)) = surface
  rw [iUnion_const, iUnion_of_empty, Finset.coe_empty, union_empty, union_empty]

/-- Two branches of the surface cross exactly on the line `y₀ = y₁ = 0`. -/
theorem crossing_two :
    graphic.crossing 2 = {p | p 0 = 0 ∧ p 1 = 0 ∧ p 2 ∈ Icc (0 : ℝ) 1} := by
  ext p
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨k, hk, e, -⟩ := exists_of_isLocalBranchAt (hg 0)
    obtain ⟨l, hl, e', -⟩ := exists_of_isLocalBranchAt (hg 1)
    have hkl : k ≠ l := fun hkl => h (show (0 : Fin 2) ≠ 1 by decide) (by rw [e, e', hkl])
    obtain ⟨-, -, -, ⟨-, h2⟩, -⟩ := hg 0
    exact ⟨(eq_zero_of_slope hkl hk hl).1, (eq_zero_of_slope hkl hk hl).2, h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun k u => slope k * u.1, fun k => isLocalBranchAt (by simp [h0, h1]) h2,
      fun k l hkl h => hkl ?_⟩
    rw [(hasFDerivAt_fst.const_mul _).fderiv, (hasFDerivAt_fst.const_mul _).fderiv] at h
    exact slope_smul_fst_injective h

/-- No three branches of the surface cross. -/
theorem crossing_three : graphic.crossing 3 = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, hg, h⟩ => not_pairwise (by norm_num) hg h

/-- The smooth part of the surface: what is left without the line of crossing. -/
theorem smoothFold_eq (s : graphic.Sheet) : graphic.smoothFold s = {p ∈ surface | p 1 ≠ 0} := by
  have hc (i : Fin 3) : Continuous fun y : Fin 3 → ℝ => y i := continuous_apply i
  have hcl : IsClosed {p : Fin 3 → ℝ | p 0 = 0 ∧ p 1 = 0 ∧ p 2 ∈ Icc (0 : ℝ) 1} :=
    (isClosed_eq (hc 0) continuous_const).inter
      ((isClosed_eq (hc 1) continuous_const).inter (isClosed_Icc.preimage (hc 2)))
  have ha : (⋃ a, graphic.arc a) = ∅ := iUnion_eq_empty.2 fun a => Empty.elim a
  have hp : (graphic.point : Set (Fin 3 → ℝ)) = ∅ := Finset.coe_empty
  rw [Graphic3D.smoothFold, crossing_two, hcl.closure_eq, ha, hp, union_empty, union_empty]
  ext p
  refine and_congr_right fun hs => ?_
  obtain ⟨⟨k, hk⟩, h2⟩ := hs
  exact not_congr ⟨fun h => h.2.1, fun h => ⟨by rw [hk, h, mul_zero], h, h2⟩⟩

/-- The slab is a chart of two crossing folds. -/
theorem kindIn_slab : graphic.kindIn slab = .folds 2 := by
  classical
  unfold Graphic3D.kindIn
  rw [if_neg, if_neg, if_neg, if_neg, if_pos]
  · exact Or.inl ⟨0, ⟨mem_univ _, by simp⟩, by rw [crossing_two]; simp⟩
  · rw [crossing_three, inter_empty]
    exact not_nonempty_empty
  · rintro (⟨a, -⟩ | ⟨p, -⟩)
    · exact Empty.elim a
    · exact (Finset.notMem_empty _ p.2).elim
  · rintro ⟨-, a, -⟩
    exact Empty.elim a
  · rintro ⟨p, -⟩
    exact (Finset.notMem_empty _ p.2).elim

/-! ### The four regions -/

theorem slab_diff_locus : slab \ graphic.locus = slab \ surface := by
  rw [locus_eq]

theorem continuous_side : Continuous fun q : ↥(slab \ graphic.locus) => side q :=
  continuousOn_iff_continuous_domRestrict.1 (slab_diff_locus ▸ continuousOn_side)

/-- A point of the region on given sides. -/
def base (b : Fin 2 → Bool) : Fin 3 → ℝ :=
  ![if b 0 then 1 else -1, (if b 0 then 1 else -1) + (if b 1 then -1 else 1), 0]

theorem base_mem (b : Fin 2 → Bool) : base b ∈ quarter b := by
  refine ⟨⟨mem_univ _, by simp [base]⟩, mem_iInter.2 fun k => ?_⟩
  fin_cases k <;> cases h0 : b 0 <;> cases h1 : b 1 <;> simp [base, slope, h0, h1]

/-- The regions are named by the sides of the planes on which they lie. -/
def sideEquiv : ConnectedComponents ↥(slab \ graphic.locus) ≃ (Fin 2 → Bool) where
  toFun := continuous_side.connectedComponentsLift
  invFun := fun b => .mk ⟨base b, slab_diff_locus.symm.subset (quarter_subset b (base_mem b))⟩
  left_inv := fun C => by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C
    exact mk_eq_mk_of_mem (convex_quarter (side q)).isPreconnected
      ((quarter_subset _).trans slab_diff_locus.symm.subset) (base_mem _)
      (mem_quarter_side (slab_diff_locus.subset q.2))
  right_inv := fun b => side_eq_of_mem_quarter (base_mem b)

/-- The sides of the region next to a point of a plane, on the side `σ` of it. -/
theorem sideEquiv_of_isSideAt {C : ConnectedComponents ↥(slab \ graphic.locus)} {p : Fin 3 → ℝ}
    {σ : ℤˣ} (hC : IsSideAt C p σ) (k : Fin 2) :
    sideEquiv C k = if p 0 = slope k * p 1 then decide (σ = 1) else side p k := by
  have hσ : ∀ s : ℝ, 0 < s → |((σ : ℤ) : ℝ) * s| = s := fun s hs => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [abs_of_pos hs]
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), p 0 ≠ slope k * p 1 → s < |p 0 - slope k * p 1| := by
    refine eventually_imp_distrib_left.2 fun h => ?_
    exact nhdsWithin_le_nhds (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 h)))
  obtain ⟨s, ⟨⟨h, rfl⟩, hs'⟩, hs⟩ := ((hC.and hsmall).and self_mem_nhdsWithin).exists
  have hs : (0 : ℝ) < s := hs
  show decide (slope k * (p 1 + ((σ : ℤ) : ℝ) * s * Pi.single (M := fun _ => ℝ) 0 1 1) <
    p 0 + ((σ : ℤ) : ℝ) * s * Pi.single (M := fun _ => ℝ) 0 1 0) = _
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_zero, add_zero, mul_one]
  split_ifs with hp
  · rw [← hp]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp [hs]
    · simp [hs.le]
  · have hs' := hs' hp
    rw [← hσ s hs] at hs'
    rw [side, decide_eq_decide]
    have h₁ := abs_le.1 (le_refl |((σ : ℤ) : ℝ) * s|)
    constructor <;> intro h₂ <;> by_contra h₃
    · have h₄ : p 0 - slope k * p 1 < 0 := sub_neg.2 (lt_of_le_of_ne (not_lt.1 h₃) hp)
      rw [abs_of_neg h₄] at hs'
      linarith [h₁.2]
    · rw [abs_of_pos (sub_pos.2 h₂)] at hs'
      linarith [h₁.1]

/-! ### The sheets -/

/-- Sheet data `(S, T₀, T₁)` of two crossing folds, with `Bool` for both pairs. -/
def sheets (S : Type) [Finite S] : FoldsSheetData 2 :=
  { S := S, T := fun _ => Bool, card_T := fun _ => by simp }

/-- The sheet datum of the slab as one chart of two crossing folds. -/
def sheetData (S : Type) [Finite S] :
    SheetData graphic.locus graphic.kindIn (fun _ : Unit => slab) where
  loc := fun _ => .folds (sheets S)
  kind_loc := fun _ => kindIn_slab.symm
  region := fun _ => sideEquiv
  glue := fun _ _ _ => Equiv.refl _
  cocycle := by intros; exact Equiv.ext fun _ => rfl

/-- Which plane a smooth point of the surface lies on, and on which side of the other one. -/
def arc (s : graphic.Sheet) (p : ↥(slab ∩ graphic.smoothFold s)) : Bool × Bool :=
  (decide (p.1 0 = 0), decide (0 < p.1 1))

theorem arc_spec {s : graphic.Sheet} (p : ↥(slab ∩ graphic.smoothFold s)) :
    p.1 1 ≠ 0 ∧ (p.1 0 = 0 ∨ p.1 0 = p.1 1) := by
  have h : p.1 ∈ {p ∈ surface | p 1 ≠ 0} := smoothFold_eq s ▸ p.2.2
  obtain ⟨⟨⟨k, hk⟩, -⟩, h1⟩ := h
  refine ⟨h1, ?_⟩
  fin_cases k
  · exact Or.inl (by simpa [slope] using hk)
  · exact Or.inr (by simpa [slope] using hk)

theorem continuous_arc (s : graphic.Sheet) : Continuous (arc s) := by
  have h (i : Fin 3) : Continuous fun p : ↥(slab ∩ graphic.smoothFold s) => p.1 i :=
    (continuous_apply i).comp continuous_subtype_val
  refine Continuous.prodMk ((continuous_bool_rng true).2 ⟨?_, ?_⟩)
    ((continuous_bool_rng true).2 ⟨?_, ?_⟩)
  · have e : (fun p : ↥(slab ∩ graphic.smoothFold s) => decide (p.1 0 = 0)) ⁻¹' {true} =
        {p | p.1 0 = 0} := by
      ext p
      simp
    rw [e]
    exact isClosed_eq (h 0) continuous_const
  · have e : (fun p : ↥(slab ∩ graphic.smoothFold s) => decide (p.1 0 = 0)) ⁻¹' {true} =
        {p | p.1 0 ≠ p.1 1} := by
      ext p
      obtain ⟨h1, h0⟩ := arc_spec p
      simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
      exact ⟨fun h => h ▸ h1.symm, h0.resolve_right⟩
    rw [e]
    exact isOpen_ne_fun (h 0) (h 1)
  · have e : (fun p : ↥(slab ∩ graphic.smoothFold s) => decide (0 < p.1 1)) ⁻¹' {true} =
        {p | 0 ≤ p.1 1} := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (arc_spec p).1.symm⟩
    rw [e]
    exact isClosed_le continuous_const (h 1)
  · have e : (fun p : ↥(slab ∩ graphic.smoothFold s) => decide (0 < p.1 1)) ⁻¹' {true} =
        {p | 0 < p.1 1} := by
      ext p
      simp
    rw [e]
    exact isOpen_lt continuous_const (h 1)

/-- The wall of each of the four half planes that make up the smooth part. -/
def wall (S : Type) [Finite S] : Bool × Bool → (LocalSheetData.folds (sheets S)).Wall
  | (true, c) => ⟨0, ![false, !c], rfl⟩
  | (false, c) => ⟨1, ![c, false], rfl⟩

/-- The region below a half plane, and the fold that it belongs to. -/
theorem wall_spec (S : Type) [Finite S] {s : graphic.Sheet}
    (p : ↥(slab ∩ graphic.smoothFold s)) (k : Fin 2) :
    ((wall S (arc s p)).1 = k ↔ p.1 0 = slope k * p.1 1) ∧
      (wall S (arc s p)).2.1 k = if p.1 0 = slope k * p.1 1 then false else side p k := by
  obtain ⟨h1, h0⟩ := arc_spec p
  rcases h0 with h0 | h0
  · have e : arc s p = (true, decide (0 < p.1 1)) := by simp [arc, h0]
    rw [e]
    fin_cases k
    · simp [wall, slope, h0]
    · by_cases hpos : 0 < p.1 1
      · simp [wall, slope, side, h0, h1.symm, hpos, hpos.le]
      · simp [wall, slope, side, h0, h1.symm, hpos, lt_of_le_of_ne (not_lt.1 hpos) h1]
  · have e : arc s p = (false, decide (0 < p.1 1)) := by simp [arc, h0, h1]
    rw [e]
    fin_cases k
    · simp [wall, slope, side, h0, h1]
    · simp [wall, slope, h0]

/-- The arcs of the chart: each of the four half planes is the wall between the regions beside
it. -/
def arcData (S : Type) [Finite S] :
    (sheetData S).ArcData graphic.smoothFold graphic.sheetIndex where
  wall := fun _ s C => wall S ((continuous_arc s).connectedComponentsLift C)
  lower_side := fun _ s p hp C hC => by
    funext k
    show sideEquiv C k = (wall S (arc s ⟨p, hp⟩)).2.1 k
    rw [sideEquiv_of_isSideAt hC, (wall_spec S ⟨p, hp⟩ k).2]
    rfl
  upper_side := fun _ s p hp C hC => by
    funext k
    show sideEquiv C k = ((wall S (arc s ⟨p, hp⟩)).2.1 k || decide (k = (wall S (arc s ⟨p, hp⟩)).1))
    rw [sideEquiv_of_isSideAt hC, (wall_spec S ⟨p, hp⟩ k).2]
    have h := (wall_spec S ⟨p, hp⟩ k).1
    by_cases hk : p 0 = slope k * p 1
    · rw [if_pos hk, if_pos hk, h.2 hk]
      simp
      rfl
    · have h' : ¬ k = (wall S (arc s ⟨p, hp⟩)).1 := fun e => hk (h.1 e.symm)
      rw [if_neg hk, if_neg hk, decide_eq_false h', Bool.or_false]
  glue_incl := fun _ _ _ _ _ _ _ _ _ _ _ _ he he' s => congrFun (FoldLine.isInclAt_unique he he') s
  wall_injOn := fun _ x hx => hx.elim

/-! ### The chart -/

/-- The fold `(x₀² + slope k * x₁, x₁, x₂)` over a plane of the surface. -/
def foldK (k : Fin 2) (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0 ^ 2 + slope k * x 1, x 1, x 2]

theorem hasDerivAt_foldK_line (k : Fin 2) (a v : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => foldK k (a + t • v))
      ![2 * (a 0 + s * v 0) * v 0 + slope k * v 1, v 1, v 2] s := by
  have hl (i : Fin 3) : HasDerivAt (fun t : ℝ => a i + t * v i) (v i) s := by
    simpa using HasDerivAt.const_add (a i) (HasDerivAt.mul_const (hasDerivAt_id s) (v i))
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun t : ℝ => (a 0 + t * v 0) ^ 2 + slope k * (a 1 + t * v 1)) _ s
    refine (((hl 0).fun_pow 2).add ((hl 1).const_mul (slope k))).congr_deriv ?_
    simp
  · exact hl 1
  · exact hl 2

theorem fderiv_foldK (k : Fin 2) (a u : Fin 3 → ℝ) :
    fderiv ℝ (foldK k) a u = ![2 * a 0 * u 0 + slope k * u 1, u 1, u 2] := by
  have hd : DifferentiableAt ℝ (foldK k) a := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 0 ^ 2 + slope k * x 1) a
      fun_prop
    · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 1) a
      fun_prop
    · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 2) a
      fun_prop
  have hl : HasDerivAt (fun t : ℝ => a + t • u) u 0 := by
    simpa using HasDerivAt.const_add a (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) u)
  have hF : HasFDerivAt (foldK k) (fderiv ℝ (foldK k) a) ((fun t : ℝ => a + t • u) 0) := by
    simpa using hd.hasFDerivAt
  have h : HasDerivAt (foldK k ∘ fun t : ℝ => a + t • u) (fderiv ℝ (foldK k) a u) 0 :=
    hF.comp_hasDerivAt (0 : ℝ) hl
  rw [h.unique (hasDerivAt_foldK_line k a u 0), zero_mul, add_zero]

theorem surjective_fderiv_foldK_iff (k : Fin 2) (a : Fin 3 → ℝ) :
    Function.Surjective (fderiv ℝ (foldK k) a) ↔ a 0 ≠ 0 := by
  constructor
  · intro h h0
    obtain ⟨u, hu⟩ := h ![1, 0, 0]
    rw [fderiv_foldK] at hu
    have h1 : u 1 = 0 := by simpa using congrFun hu 1
    simpa [h0, h1] using congrFun hu 0
  · intro h0 w
    refine ⟨![(w 0 - slope k * w 1) / (2 * a 0), w 1, w 2], ?_⟩
    rw [fderiv_foldK]
    ext i
    fin_cases i
    · show 2 * a 0 * ((w 0 - slope k * w 1) / (2 * a 0)) + slope k * w 1 = w 0
      field_simp
      ring
    · rfl
    · rfl

theorem isFoldOfIndexAt_foldK_iff (k : Fin 2) (a : Fin 3 → ℝ) (ε : ℤˣ) :
    IsFoldOfIndexAt (foldK k) a ε ↔ a 0 = 0 ∧ ε = 1 := by
  have hline (v : Fin 3 → ℝ) : iteratedDeriv 2 (fun t : ℝ => foldK k (a + t • v)) 0 =
      ![2 * v 0 ^ 2, 0, 0] := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      funext fun s => (hasDerivAt_foldK_line k a v s).deriv]
    have hl : HasDerivAt (fun t : ℝ => a 0 + t * v 0) (v 0) 0 := by
      simpa using HasDerivAt.const_add (a 0) (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) (v 0))
    refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · refine (((hl.const_mul 2).mul_const (v 0)).add_const (slope k * v 1)).congr_deriv ?_
      show 2 * v 0 * v 0 = 2 * v 0 ^ 2
      ring
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  constructor
  · rintro ⟨hns, -, v, hv, hker, c, hc, u, hu⟩
    have h0 : a 0 = 0 := by
      by_contra h
      exact hns ((surjective_fderiv_foldK_iff k a).2 h)
    refine ⟨h0, ?_⟩
    rw [hline, fderiv_foldK] at hu
    have u1 : u 1 = 0 := by simpa using (congrFun hu 1).symm
    have hu0 : 2 * v 0 ^ 2 = c := by simpa [h0, u1] using congrFun hu 0
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rfl
    · have : 0 < -c := by simpa using hc
      nlinarith [sq_nonneg (v 0)]
  · rintro ⟨h0, rfl⟩
    refine ⟨fun h => (surjective_fderiv_foldK_iff k a).1 h h0, fun w => ⟨![0, w 1, w 2], ?_, ?_⟩,
      Pi.single 0 1, ?_, ?_, 2, by simp, 0, ?_⟩
    · rw [fderiv_foldK]
      rfl
    · rw [fderiv_foldK]
      rfl
    · intro h
      simpa using congrFun h 0
    · rw [fderiv_foldK]
      ext i
      fin_cases i <;> simp [h0]
    · rw [hline]
      ext i
      fin_cases i <;> simp

theorem foldK_eq (k : Fin 2) {a : Fin 3 → ℝ} (h : a 0 = 0) :
    foldK k a = ![slope k * a 1, a 1, a 2] := by
  simp [foldK, h]

/-- The fold graphic is its plane, with index `+1`. -/
theorem foldGraphic_foldK (k : Fin 2) (ε : ℤˣ) :
    foldGraphic (foldK k) ε = {z | z 0 = slope k * z 1 ∧ ε = 1} := by
  ext z
  simp only [foldGraphic, mem_image, mem_ofPred_eq, isFoldOfIndexAt_foldK_iff]
  constructor
  · rintro ⟨a, ⟨h0, hε⟩, rfl⟩
    exact ⟨by simp [foldK_eq k h0], hε⟩
  · rintro ⟨hz, hε⟩
    refine ⟨![0, z 1, z 2], ⟨rfl, hε⟩, ?_⟩
    rw [foldK_eq k rfl]
    ext i
    fin_cases i
    exacts [hz.symm, rfl, rfl]

theorem graphic_foldK (k : Fin 2) :
    Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (foldK k) = {z | z 0 = slope k * z 1} := by
  ext z
  simp only [Manifold.graphic, Manifold.criticalSet, mfderiv_eq_fderiv, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h0 : a 0 = 0 := by
      by_contra h
      exact ha ((surjective_fderiv_foldK_iff k a).2 h)
    simp [foldK_eq k h0]
  · intro hz
    refine ⟨![0, z 1, z 2], fun h => (surjective_fderiv_foldK_iff k _).1 h rfl, ?_⟩
    rw [foldK_eq k rfl]
    ext i
    fin_cases i
    exacts [hz.symm, rfl, rfl]

/-- The slab is a normal-coordinate neighbourhood of two crossing folds. -/
theorem isModelNbhd :
    IsModelNbhd graphic.locus (fun ε => ⋃ (s) (_ : graphic.sheetIndex s = ε), graphic.sheet s) slab
      [foldK 0, foldK 1] := by
  refine ⟨0, ⟨mem_univ _, by simp⟩, id,
    { contDiffOn := ⟨univ, univ_mem, contDiffOn_id⟩
      hasFDerivAt := ⟨ContinuousLinearEquiv.refl ℝ _, hasFDerivAt_id _⟩
      comp_two := fun _ _ h => h
      comp_one := fun _ _ h _ => h
      pos := fun i => by rw [fderiv_id]; simp }, rfl, contDiffOn_id, injOn_id _, ?_, fun ε => ?_⟩
  · rw [image_id, image_id, locus_eq]
    ext y
    simp only [surface, List.mem_cons, List.not_mem_nil, or_false, mem_inter_iff, mem_ofPred_eq,
      iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left, mem_union, graphic_foldK,
      Fin.exists_fin_two]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2⟩⟩
  · rw [image_id, image_id]
    ext y
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_inter_iff, mem_ofPred_eq,
      mem_iUnion, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left, mem_union, foldGraphic_foldK]
    constructor
    · rintro ⟨⟨_, hε, hk, -⟩, hy⟩
      exact ⟨(Fin.exists_fin_two.1 hk).imp (⟨·, hε.symm⟩) (⟨·, hε.symm⟩), hy⟩
    · rintro ⟨hk | hk, hy⟩
      exacts [⟨⟨(), hk.2.symm, ⟨0, hk.1⟩, hy.2⟩, hy⟩, ⟨⟨(), hk.2.symm, ⟨1, hk.1⟩, hy.2⟩, hy⟩]

/-- The sheet data of the graphic for the cover of the slab by itself. -/
def sheetData3D (S : Type) [Finite S] : SheetData3D graphic (fun _ : Unit => slab) :=
  { toSheetData := sheetData S
    isOpen := fun _ => ⟨univ, isOpen_univ, (univ_inter _).symm⟩
    iUnion_eq := iUnion_const _
    no_quintuple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    quadruple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    triple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    double := fun i j h => absurd (Subsingleton.elim i j) h
    contractible := fun _ => convex_slab.contractibleSpace ⟨0, mem_univ _, by simp⟩
    model := fun _ => by
      rw [kindIn_slab]
      refine ⟨[foldK 0, foldK 1], Or.inl ⟨1, 1, ?_⟩, isModelNbhd⟩
      congr 2 <;> funext x <;> simp [foldK, foldOver, slope]
    arcs := arcData S
    middle := fun _ _ _ h => by
      rw [kindIn_slab] at h
      exact nomatch h }

end GenericMap.SelfCrossing

end
