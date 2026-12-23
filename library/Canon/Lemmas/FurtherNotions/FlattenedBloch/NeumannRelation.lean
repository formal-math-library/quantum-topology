/-
The lifted five-term relations by a component of the 5-tuples of flattenings.
-/
import Canon.Lemmas.FurtherNotions.FlattenedBloch.Triangle
import Canon.RingTheory.KTheory.FlattenedBloch.Topology

/-!
# The lifted five-term relations as Neumann defines them

Neumann takes the 5-tuples of points of the cover of `ℂ ∖ {0, 1}` whose shapes are `x`, `y`,
`y / x`, ... for some `x ≠ y`. One component of their space has the points with all shapes in the
upper half-plane and all integers zero, and a group of 5-tuples of pairs of integers translates
it. The translates give the lifted five-term relations. They are the 5-tuples whose log-parameters
satisfy the five linear identities of `FlattenedBloch.IsLiftedFiveTerm`.

## Main results

* `FurtherNotions.NeumannRelation.component_eq`: all these points lie in one component.
* `FurtherNotions.NeumannRelation.isLiftedFiveTerm_iff`: the two descriptions agree.
* `FurtherNotions.NeumannRelation.isLiftedFiveTerm_iff_mem_component`: the same with Neumann's
  definition written out.
* `FurtherNotions.NeumannRelation.fiveTermRelations_eq_closure_component`: so do the groups of
  relations, with Neumann's definition written out.
* `FurtherNotions.NeumannRelation.exists_preBlochGroup_equiv`: so do the extended pre-Bloch groups.
-/

namespace FurtherNotions.NeumannRelation

open FurtherTheory.FlattenedBlochGroup FlattenedBloch Complex Set

open scoped Real

/-- The 5-tuples of points of the cover over the five-term locus. -/
def overLocus : Set (Fin 5 → Flattening) :=
  {F | ∃ x y : ℂ, x ≠ y ∧
    ∀ i, (F i).z.1 = ![x, y, y / x, (1 - x⁻¹) / (1 - y⁻¹), (1 - x) / (1 - y)] i}

/-- The points `((x₀; 0, 0), …, (x₄; 0, 0))` over the locus with all `xᵢ` in the upper half-plane. -/
def basePoints : Set (Fin 5 → Flattening) :=
  {F | F ∈ overLocus ∧ ∀ i, 0 < (F i).z.1.im ∧ (F i).p = 0 ∧ (F i).q = 0}

/-- The component of the 5-tuples over the locus that has these points. -/
def component : Set (Fin 5 → Flattening) :=
  {F | ∃ B ∈ basePoints, F ∈ connectedComponentIn overLocus B}

/-- The group of 5-tuples of pairs of integers by which the component is translated. -/
def translations : Set (Fin 5 → ℤ × ℤ) :=
  {v | ∃ p₀ p₁ q₀ q₁ q₂ : ℤ, v = ![(p₀, q₀), (p₁, q₁), (p₁ - p₀, q₂),
    (p₁ - p₀ + q₁ - q₀, q₂ - q₁), (q₁ - q₀, q₂ - q₁ - p₀)]}

/-- The covering transformation of a 5-tuple of pairs of integers. -/
def translate (v : Fin 5 → ℤ × ℤ) (F : Fin 5 → Flattening) : Fin 5 → Flattening :=
  fun i => ⟨(F i).z, (F i).p + (v i).1, (F i).q + (v i).2⟩

theorem mem_overLocus_iff {F : Fin 5 → Flattening} :
    F ∈ overLocus ↔ ∃ u ∈ fivePairs, ∀ i, (F i).z.1 = fiveShapes u.1 u.2 i := by
  constructor
  · rintro ⟨x, y, h, hF⟩
    have h₀ := (F 0).z.2
    have h₁ := (F 1).z.2
    rw [hF] at h₀ h₁
    exact ⟨(x, y), ⟨h₀.1, h₀.2, h₁.1, h₁.2, h⟩, hF⟩
  · rintro ⟨u, h, hF⟩
    exact ⟨u.1, u.2, h.2.2.2.2, hF⟩

theorem continuous_logParam : Continuous fun (F : Fin 5 → Flattening) i => (F i).logParam := by
  have h : Continuous fun F : Flattening => (F.logParam 0, F.logParam 1) := continuous_induced_dom
  refine continuous_pi fun i => continuous_pi fun k => ?_
  have h₀ : Continuous fun F : Fin 5 → Flattening => (F i).logParam 0 :=
    (continuous_fst.comp h).comp (continuous_apply i)
  have h₁ : Continuous fun F : Fin 5 → Flattening => (F i).logParam 1 :=
    (continuous_snd.comp h).comp (continuous_apply i)
  fin_cases k
  exacts [h₀, h₁, h₀.neg.sub h₁]

/-- The points with all shapes in the upper half-plane and vanishing integers are connected. -/
theorem isPreconnected_basePoints : IsPreconnected basePoints := by
  have := FiveTermTriangle.contractibleSpace
  let f : {u : ℂ × ℂ // u ∈ fivePairs ∧ ∀ i, 0 < (fiveShapes u.1 u.2 i).im} → Fin 5 → Flattening :=
    fun u i => ⟨⟨fiveShapes u.1.1 u.1.2 i, (fiveShapes_ne u.2.1 i).1, fun h =>
      (fiveShapes_ne u.2.1 i).2 (sub_eq_zero.2 h.symm)⟩, 0, 0⟩
  have hf : Continuous f := by
    refine continuous_pi fun i => continuous_induced_rng.2 ?_
    have hs : Continuous fun u : {u : ℂ × ℂ // u ∈ fivePairs ∧
        ∀ i, 0 < (fiveShapes u.1 u.2 i).im} => fiveShapes u.1.1 u.1.2 i := by
      have hx := continuous_fst.comp (continuous_subtype_val (p := fun u : ℂ × ℂ =>
        u ∈ fivePairs ∧ ∀ i, 0 < (fiveShapes u.1 u.2 i).im))
      have hy := continuous_snd.comp (continuous_subtype_val (p := fun u : ℂ × ℂ =>
        u ∈ fivePairs ∧ ∀ i, 0 < (fiveShapes u.1 u.2 i).im))
      have ex : ∀ u : {u : ℂ × ℂ // u ∈ fivePairs ∧ ∀ i, 0 < (fiveShapes u.1 u.2 i).im},
          1 - u.1.2 ≠ 0 := fun u => sub_ne_zero.2 (Ne.symm u.2.1.2.2.2.1)
      refine Continuous.congr ?_ fun u => (congrFun (fiveShapes_eq u.2.1).1 i).symm
      fin_cases i
      · exact hx
      · exact hy
      · exact hy.div hx fun u => u.2.1.1
      · exact (hy.mul (continuous_const.sub hx)).div (hx.mul (continuous_const.sub hy)) fun u =>
          mul_ne_zero u.2.1.1 (ex u)
      · exact (continuous_const.sub hx).div (continuous_const.sub hy) ex
    have h₀ := hs.clog fun u => mem_slitPlane_iff.2 (.inr (u.2.2 i).ne')
    have h₁ := (continuous_const (y := (1 : ℂ))).sub hs |>.clog
      fun u => mem_slitPlane_iff.2 (.inr (by simpa using (u.2.2 i).ne'))
    refine (h₀.prodMk h₁.neg).congr fun u => ?_
    simp [f, Flattening.logParam]
  convert isPreconnected_range hf
  ext F
  constructor
  · rintro ⟨hF, h⟩
    obtain ⟨u, hu, hz⟩ := mem_overLocus_iff.1 hF
    refine ⟨⟨u, hu, fun i => hz i ▸ (h i).1⟩, funext fun i => ?_⟩
    obtain ⟨-, hp, hq⟩ := h i
    have := hz i
    rcases hi : F i with ⟨z, p, q⟩
    rw [hi] at hp hq this
    simp only at hp hq this
    simp only [f, hp, hq]
    congr 1
    exact Subtype.ext this.symm
  · rintro ⟨u, rfl⟩
    exact ⟨mem_overLocus_iff.2 ⟨u.1, u.2.1, fun i => rfl⟩, fun i => ⟨u.2.2 i, rfl, rfl⟩⟩

/-- **The component is one component**: that of any of the points. -/
theorem component_eq {B : Fin 5 → Flattening} (hB : B ∈ basePoints) :
    component = connectedComponentIn overLocus B := by
  ext F
  refine ⟨fun ⟨C, hC, hF⟩ => ?_, fun hF => ⟨B, hB, hF⟩⟩
  rwa [connectedComponentIn_eq (isPreconnected_basePoints.subset_connectedComponentIn hB
    (fun G hG => hG.1) hC)]

/-- The points are lifted five-term configurations. -/
theorem isLiftedFiveTerm_of_mem_basePoints {B : Fin 5 → Flattening} (hB : B ∈ basePoints) :
    IsLiftedFiveTerm B := by
  obtain ⟨u, hu, h⟩ := mem_overLocus_iff.1 hB.1
  exact isLiftedFiveTerm_of_im_pos hu h (fun i => (hB.2 i).1) (fun i => (hB.2 i).2.1)
    fun i => (hB.2 i).2.2

/-- So are all points of the component, as the defects of the identities are half periods. -/
theorem isLiftedFiveTerm_of_mem_component {F : Fin 5 → Flattening} (hF : F ∈ component) :
    IsLiftedFiveTerm F := by
  obtain ⟨B, hB, hF⟩ := hF
  have hd := ((isLiftedFiveTerm_iff_defect B).1 (isLiftedFiveTerm_of_mem_basePoints hB)).2
  refine (isLiftedFiveTerm_iff_defect F).2
    ⟨mem_overLocus_iff.1 (connectedComponentIn_subset _ _ hF), funext fun i => ?_⟩
  have hl : ∀ G : connectedComponentIn overLocus B, (fun i => (G.1 i).logParam) ∈ fiveLocus :=
    fun G => ⟨G.1, mem_overLocus_iff.1 (connectedComponentIn_subset _ _ G.2), rfl⟩
  have : PreconnectedSpace (connectedComponentIn overLocus B) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have h := isCoveringMap_exp.const_of_comp
    (g := fun G : connectedComponentIn overLocus B => 2 * defect (fun i => (G.1 i).logParam) i)
    (continuous_const.mul ((continuous_defect i).comp
      (continuous_logParam.comp continuous_subtype_val)))
    (fun G H => Subtype.ext (by
      show exp (2 * defect (fun i => (G.1 i).logParam) i) =
        exp (2 * defect (fun i => (H.1 i).logParam) i)
      rw [exp_two_mul_defect (hl G), exp_two_mul_defect (hl H)]))
    ⟨F, hF⟩ ⟨B, mem_connectedComponentIn hB.1⟩
  simpa [hd] using h

/-- There are such points, for example over `x = (1 + i) / 4` and `y = i`. -/
theorem basePoints_nonempty : basePoints.Nonempty := by
  have hu : ((1 + I) / 4, I) ∈ fivePairs := by
    refine ⟨fun h => ?_, fun h => ?_, I_ne_zero, fun h => ?_, fun h => ?_⟩ <;>
      simpa using congrArg Complex.im h
  refine ⟨fun i => ⟨⟨fiveShapes ((1 + I) / 4) I i, (fiveShapes_ne hu i).1,
    fun h => (fiveShapes_ne hu i).2 (sub_eq_zero.2 h.symm)⟩, 0, 0⟩,
    mem_overLocus_iff.2 ⟨_, hu, fun i => rfl⟩, fun i => ⟨?_, rfl, rfl⟩⟩
  show 0 < (fiveShapes ((1 + I) / 4) I i).im
  fin_cases i <;>
    norm_num [fiveShapes, Complex.div_im, Complex.div_re, Complex.normSq_apply]

/-- Every 5-tuple of shapes of the locus is that of a point of the component. -/
theorem exists_mem_component {F : Fin 5 → Flattening} (hF : F ∈ overLocus) :
    ∃ G ∈ component, ∀ i, (G i).z = (F i).z := by
  obtain ⟨B, hB⟩ := basePoints_nonempty
  obtain ⟨u, hu, hu'⟩ := mem_overLocus_iff.1 hB.1
  obtain ⟨v, hv, hz⟩ := mem_overLocus_iff.1 hF
  obtain ⟨G, hG, γ, hγ⟩ := exists_joinedIn (F := B) hu hu' hv
  choose H hH hw using hγ
  refine ⟨G, ⟨B, hB, ?_⟩, fun i => Subtype.ext ((hG i).trans (hz i).symm)⟩
  have hc : Continuous H := by
    refine continuous_pi fun i => continuous_induced_rng.2 ?_
    have h : Continuous fun t => γ t i := (continuous_apply i).comp γ.continuous
    refine (((continuous_apply 0).comp h).prodMk ((continuous_apply 1).comp h)).congr fun t => ?_
    simp only [Function.comp_apply, hw]
  have h₀ : H 0 = B := funext fun i => logParam_injective (congrFun ((hw 0).symm.trans γ.source) i)
  have h₁ : H 1 = G := funext fun i => logParam_injective (congrFun ((hw 1).symm.trans γ.target) i)
  exact (isPreconnected_range hc).subset_connectedComponentIn ⟨0, h₀⟩
    (range_subset_iff.2 fun t => mem_overLocus_iff.2 (hH t)) ⟨1, h₁⟩

/-- **The lifted five-term configurations are the translates of the component.** -/
theorem isLiftedFiveTerm_iff (F : Fin 5 → Flattening) :
    IsLiftedFiveTerm F ↔ ∃ G ∈ component, ∃ v ∈ translations, F = translate v G := by
  constructor
  · intro hF
    obtain ⟨G, hG, hz⟩ := exists_mem_component
      (mem_overLocus_iff.2 ((isLiftedFiveTerm_iff_defect F).1 hF).1)
    obtain ⟨h₂, h₃, k₃, h₄, k₄⟩ := sub_eq_of_isLiftedFiveTerm hF
      (isLiftedFiveTerm_of_mem_component hG) fun i => (hz i).symm
    refine ⟨G, hG, _, ⟨(F 0).p - (G 0).p, (F 1).p - (G 1).p, (F 0).q - (G 0).q,
      (F 1).q - (G 1).q, (F 2).q - (G 2).q, rfl⟩, funext fun i => ?_⟩
    have e : ∀ (A : Flattening) (z : PreBloch.Shape) (p q : ℤ), A.z = z → A.p = p → A.q = q →
        A = ⟨z, p, q⟩ := by
      rintro _ _ _ _ rfl rfl rfl
      rfl
    fin_cases i
    · exact e (F 0) _ _ _ (hz 0).symm (by simp) (by simp)
    · exact e (F 1) _ _ _ (hz 1).symm (by simp) (by simp)
    · exact e (F 2) _ _ _ (hz 2).symm (by simp; linear_combination h₂) (by simp)
    · exact e (F 3) _ _ _ (hz 3).symm (by simp; linear_combination h₃)
        (by simp; linear_combination k₃)
    · exact e (F 4) _ _ _ (hz 4).symm (by simp; linear_combination h₄)
        (by simp; linear_combination k₄)
  · rintro ⟨G, hG, _, ⟨p₀, p₁, q₀, q₁, q₂, rfl⟩, rfl⟩
    obtain ⟨⟨x, y, hx₀, hx₁, hy₀, hy₁, hxy, h⟩, h₂, h₃, k₃, h₄, k₄⟩ :=
      isLiftedFiveTerm_of_mem_component hG
    simp only [Flattening.logParam, Matrix.cons_val] at h₂ h₃ k₃ h₄ k₄
    refine ⟨⟨x, y, hx₀, hx₁, hy₀, hy₁, hxy, h⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [translate, Flattening.logParam, Matrix.cons_val]; push_cast
    · linear_combination h₂
    · linear_combination h₃
    · linear_combination k₃
    · linear_combination h₄
    · linear_combination k₄

/-- **The lifted five-term configurations are those of Neumann's definition.** In the space of
5-tuples `((x₀; p₀, q₀), …, (x₄; p₄, q₄))` over the five-term locus take the component of a point
with all `xᵢ` in the upper half-plane and all `pᵢ`, `qᵢ` zero, whichever it is.  The configurations
are its translates by the group `V` of 5-tuples of pairs of integers. -/
theorem isLiftedFiveTerm_iff_mem_component {FT : Set (Fin 5 → Flattening)}
    (hFT : FT = {F | ∃ x y : ℂ, x ≠ y ∧
      ∀ i, (F i).z.1 = ![x, y, y / x, (1 - x⁻¹) / (1 - y⁻¹), (1 - x) / (1 - y)] i})
    {B : Fin 5 → Flattening} (hB : B ∈ FT)
    (h : ∀ i, 0 < (B i).z.1.im ∧ (B i).p = 0 ∧ (B i).q = 0) (F : Fin 5 → Flattening) :
    IsLiftedFiveTerm F ↔ ∃ G ∈ connectedComponentIn FT B, ∃ p₀ p₁ q₀ q₁ q₂ : ℤ,
      ∀ i, F i = ⟨(G i).z, (G i).p + ![p₀, p₁, p₁ - p₀, p₁ - p₀ + q₁ - q₀, q₁ - q₀] i,
        (G i).q + ![q₀, q₁, q₂, q₂ - q₁, q₂ - q₁ - p₀] i⟩ := by
  subst hFT
  have hc : component = connectedComponentIn overLocus B := component_eq ⟨hB, h⟩
  rw [isLiftedFiveTerm_iff, hc]
  refine exists_congr fun G => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p₀, p₁, q₀, q₁, q₂, rfl⟩, rfl⟩
    refine ⟨p₀, p₁, q₀, q₁, q₂, fun i => ?_⟩
    fin_cases i <;> rfl
  · rintro ⟨p₀, p₁, q₀, q₁, q₂, hF⟩
    refine ⟨_, ⟨p₀, p₁, q₀, q₁, q₂, rfl⟩, funext fun i => (hF i).trans ?_⟩
    fin_cases i <;> rfl

/-- **The lifted five-term relations are those of Neumann's definition.** In the space of 5-tuples
`((x₀; p₀, q₀), …, (x₄; p₄, q₄))` over the five-term locus take the component of a point with all
`xᵢ` in the upper half-plane and all `pᵢ`, `qᵢ` zero, whichever it is, and translate it by the group
`V` of 5-tuples of pairs of integers.  The sums `∑ (-1)ⁱ (xᵢ; pᵢ, qᵢ)` over the result generate the
relations. -/
theorem fiveTermRelations_eq_closure_component {FT : Set (Fin 5 → Flattening)}
    (hFT : FT = {F | ∃ x y : ℂ, x ≠ y ∧
      ∀ i, (F i).z.1 = ![x, y, y / x, (1 - x⁻¹) / (1 - y⁻¹), (1 - x) / (1 - y)] i})
    {B : Fin 5 → Flattening} (hB : B ∈ FT)
    (h : ∀ i, 0 < (B i).z.1.im ∧ (B i).p = 0 ∧ (B i).q = 0) :
    fiveTermRelations = AddSubgroup.closure
      {r | ∃ G ∈ connectedComponentIn FT B, ∃ p₀ p₁ q₀ q₁ q₂ : ℤ,
        r = ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (⟨(G i).z,
          (G i).p + ![p₀, p₁, p₁ - p₀, p₁ - p₀ + q₁ - q₀, q₁ - q₀] i,
          (G i).q + ![q₀, q₁, q₂, q₂ - q₁, q₂ - q₁ - p₀] i⟩ : Flattening) 1} := by
  subst hFT
  have hc : component = connectedComponentIn overLocus B := component_eq ⟨hB, h⟩
  refine congrArg AddSubgroup.closure (Set.ext fun r => ?_)
  constructor
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨G, hG, _, ⟨p₀, p₁, q₀, q₁, q₂, rfl⟩, rfl⟩ := (isLiftedFiveTerm_iff F).1 hF
    refine ⟨G, hc ▸ hG, p₀, p₁, q₀, q₁, q₂, Finset.sum_congr rfl fun i _ => ?_⟩
    fin_cases i <;> rfl
  · rintro ⟨G, hG, p₀, p₁, q₀, q₁, q₂, rfl⟩
    refine ⟨_, (isLiftedFiveTerm_iff _).2 ⟨G, hc ▸ hG, _, ⟨p₀, p₁, q₀, q₁, q₂, rfl⟩, rfl⟩,
      Finset.sum_congr rfl fun i _ => ?_⟩
    fin_cases i <;> rfl

/-- **The extended pre-Bloch group is Neumann's.** Over the five-term locus take the component of
a point `((x₀; 0, 0), …, (x₄; 0, 0))` with all `xᵢ` in the upper half-plane and translate it by the
group `V` of 5-tuples of pairs of integers.  The group is the free abelian group on the flattenings
modulo the sums `∑ (-1)ⁱ (xᵢ; pᵢ, qᵢ)` over the result and the transfer relations. -/
theorem exists_preBlochGroup_equiv {FT : Set (Fin 5 → Flattening)}
    (hFT : FT = {F | ∃ x y : ℂ, x ≠ y ∧
      ∀ i, (F i).z.1 = ![x, y, y / x, (1 - x⁻¹) / (1 - y⁻¹), (1 - x) / (1 - y)] i})
    {B : Fin 5 → Flattening} (hB : B ∈ FT)
    (h : ∀ i, 0 < (B i).z.1.im ∧ (B i).p = 0 ∧ (B i).q = 0) :
    ∃ e : PreBlochGroup ≃+ (Flattening →₀ ℤ) ⧸ AddSubgroup.closure
      ({r | ∃ G ∈ connectedComponentIn FT B, ∃ p₀ p₁ q₀ q₁ q₂ : ℤ,
        r = ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (⟨(G i).z,
          (G i).p + ![p₀, p₁, p₁ - p₀, p₁ - p₀ + q₁ - q₀, q₁ - q₀] i,
          (G i).q + ![q₀, q₁, q₂, q₂ - q₁, q₂ - q₁ - p₀] i⟩ : Flattening) 1} ∪
      {r | ∃ (z : PreBloch.Shape) (p q p' q' : ℤ), r = Finsupp.single ⟨z, p, q⟩ 1 +
        Finsupp.single ⟨z, p', q'⟩ 1 - Finsupp.single ⟨z, p, q'⟩ 1 - Finsupp.single ⟨z, p', q⟩ 1}),
      ∀ F, e (PreBlochGroup.symbol F) = QuotientAddGroup.mk (Finsupp.single F 1) :=
  ⟨QuotientAddGroup.quotientAddEquivOfEq (by
    rw [AddSubgroup.closure_union, ← fiveTermRelations_eq_closure_component hFT hB h,
      transferRelations]), fun _ => rfl⟩

end FurtherNotions.NeumannRelation
