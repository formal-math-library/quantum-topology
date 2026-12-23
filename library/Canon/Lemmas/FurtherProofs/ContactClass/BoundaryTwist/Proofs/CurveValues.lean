/-
Closed curves on which the cocycles of a set are trivial bound discs in the set.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PointSystems
import Canon.Lemmas.FundamentalGroup.CocycleHom
import Canon.Lemmas.FundamentalGroup.CocycleSeg
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.Topology.DiscCone

/-!
# Values of a cocycle on closed curves

A function on the paths inside a set with values in a group, multiplicative and invariant under
homotopies, has values on the closed curves in the set.  They are `1` on the boundaries of discs,
and conversely a closed curve on which all these functions are `1` bounds a disc in the set.

## Main definitions

* `FurtherProofs.ContactClass.circleValue Φ f`: the value on the closed curve `f`.

## Main results

* `FurtherProofs.ContactClass.exists_cocycle_boundsDiscIn`: detection of discs.
* `FurtherProofs.ContactClass.circleValue_eq_one`: the boundary of a disc.
* `FurtherProofs.ContactClass.circleValue_mul_of_annulus`: the ends of an annulus.
-/

open Set Metric Topology Function FloerAnalysis VanKampen
open scoped Real unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace FurtherProofs.ContactClass

section Values

variable {M : Type*} [TopologicalSpace M] {H : Type*} [Group H] {A : Set M}
  {Φ : ∀ a b : M, Path a b → H}

/-- The value of a function on paths on the closed curve `f`. -/
def circleValue (Φ : ∀ a b : M, Path a b → H) (f : Circle → M) : H :=
  segOn Φ (fun t => f (Circle.exp t)) 0 (2 * π)

/-- A cocycle on the paths inside a path component of a set extends to the paths inside the set. -/
theorem exists_isCocycleOn_of_pathComponentIn {x : M}
    (h : IsCocycleOn (pathComponentIn A x) Φ) :
    ∃ Φ' : ∀ a b : M, Path a b → H, IsCocycleOn A Φ' ∧
      ∀ {a b : M} (p : Path a b), a ∈ pathComponentIn A x → Φ' _ _ p = Φ _ _ p := by
  classical
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
  have hmem : ∀ {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] (f : C(Y, M)) (y₀ : Y),
      (∀ y, f y ∈ A) → f y₀ ∈ pathComponentIn A x → ∀ y, f y ∈ pathComponentIn A x :=
    fun f y₀ hf h0 y => by
      rw [← pathComponentIn_congr h0]
      exact (isPathConnected_range f.continuous).subset_pathComponentIn (mem_range_self y₀)
        (range_subset_iff.2 hf) (mem_range_self y)
  let Φ' : ∀ a b : M, Path a b → H := fun a b p => if a ∈ pathComponentIn A x then Φ a b p else 1
  have hpos : ∀ {a b : M} (p : Path a b), a ∈ pathComponentIn A x → Φ' _ _ p = Φ _ _ p :=
    fun p ha => if_pos ha
  have hneg : ∀ {a b : M} (p : Path a b), a ∉ pathComponentIn A x → Φ' _ _ p = 1 :=
    fun p ha => if_neg ha
  refine ⟨Φ', ⟨fun {a b c} p q hp hq => ?_, fun {a b} p q hp hq hpq => ?_⟩, hpos⟩
  · have hb := hmem p.toContinuousMap
    by_cases ha : a ∈ pathComponentIn A x
    · have hp' := hb 0 hp (by simpa using ha)
      have hb' : b ∈ pathComponentIn A x := by simpa using hp' 1
      rw [hpos _ ha, hpos _ ha, hpos _ hb']
      exact h.1 p q hp' (hmem q.toContinuousMap 0 hq (by simpa using hb'))
    · have hb' : b ∉ pathComponentIn A x := fun h1 => ha (by
        simpa using hb 1 hp (by simpa using h1) 0)
      rw [hneg _ ha, hneg _ ha, hneg _ hb', one_mul]
  · by_cases ha : a ∈ pathComponentIn A x
    · rw [hpos _ ha, hpos _ ha]
      have hp' := hmem p.toContinuousMap 0 hp (by simpa using ha)
      have hq' := hmem q.toContinuousMap 0 hq (by simpa using ha)
      obtain ⟨K⟩ := hpq
      have hK : ∀ y : I × I, (K y : M) ∈ pathComponentIn A x :=
        hmem ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, M)).comp K.toContinuousMap) (0, 0)
          (fun y => (K y).2) (by
            show (K (0, 0) : M) ∈ _
            rw [K.source]
            exact ha)
      refine h.2 p q hp' hq' ⟨⟨⟨⟨fun y => ⟨K y, hK y⟩, by fun_prop⟩, fun t => Subtype.ext ?_,
        fun t => Subtype.ext ?_⟩, fun s t ht => Subtype.ext ?_⟩⟩
      · have h0 : (K (0, t) : M) = p t := congrArg Subtype.val (K.apply_zero t)
        exact h0
      · have h0 : (K (1, t) : M) = q t := congrArg Subtype.val (K.apply_one t)
        exact h0
      · have h0 : (K (s, t) : M) = p t := congrArg Subtype.val (K.prop s t ht)
        exact h0
    · rw [hneg _ ha, hneg _ ha]

/-- The value on a curve that is carried along by a map. -/
theorem circleValue_map {Y : Type*} [TopologicalSpace Y] {j : Y → M} (hj : Continuous j)
    {f : Circle → Y} (hf : Continuous f) :
    circleValue (fun a b (p : Path a b) => Φ (j a) (j b) (p.map hj)) f = circleValue Φ (j ∘ f) := by
  have h1 : Continuous fun t : ℝ => f (Circle.exp t) := by fun_prop
  have h2 : Continuous fun t : ℝ => (j ∘ f) (Circle.exp t) := by fun_prop
  rw [circleValue, circleValue, segOn_eq _ h1.continuousOn, segOn_eq _ h2.continuousOn]
  exact congr_of_forall_eq Φ _ _ fun t => rfl

/-- **Detection of discs.**  For a closed curve in a set there is a cocycle on the paths inside the
set which is trivial on the curve only when the curve bounds a disc in the set. -/
theorem exists_cocycle_boundsDiscIn {M : Type} [TopologicalSpace M] {A : Set M} (f : C(Circle, M))
    (hf : ∀ z, f z ∈ A) :
    ∃ (H : Type) (_ : Group H) (Φ : ∀ a b : M, Path a b → H), IsCocycleOn A Φ ∧
      (circleValue Φ f = 1 → MOV.BoundsDiscIn A f) := by
  set U := pathComponentIn A (f 1)
  have hU : IsPathConnected U := isPathConnected_pathComponentIn (hf 1)
  have h1 : f 1 ∈ U := mem_pathComponentIn_self (hf 1)
  have hfU : ∀ z, f z ∈ U := fun z => (isPathConnected_range f.continuous).subset_pathComponentIn
    (mem_range_self 1) (range_subset_iff.2 hf) (mem_range_self z)
  obtain ⟨Φ, hΦ, hl⟩ := exists_isCocycleOn_of_hom hU h1 (MonoidHom.id _)
  obtain ⟨Φ', hΦ', he⟩ := exists_isCocycleOn_of_pathComponentIn hΦ
  refine ⟨_, _, Φ', hΦ', fun h => ?_⟩
  let f' : C(Circle, ↥U) := ⟨fun z => ⟨f z, hfU z⟩, by fun_prop⟩
  have hv : circleValue Φ' f = (FundamentalGroup.circleClass f')⁻¹ := by
    rw [circleValue, segOn_eq Φ' (by fun_prop), he _ (by simpa using h1),
      congr_of_forall_eq Φ _ (FundamentalGroup.circleLoop f) fun t => by
        show f (Circle.exp (0 + (t : ℝ) * (2 * π - 0))) = f (Circle.exp (2 * π * t))
        congr 2
        ring]
    exact hl _ fun t => hfU _
  obtain ⟨F, hF⟩ := Circle.exists_extension_closedBall_of_nullhomotopic
    ((FundamentalGroup.representsLoop_circleClass f').eq_one_iff_nullhomotopic.1
      (inv_eq_one.1 (hv.symm.trans h)))
  refine ⟨⟨fun z => F z, by fun_prop⟩, range_subset_iff.2 fun z =>
    pathComponentIn_subset (F z).2, fun z u hz => ?_⟩
  rw [show z = Circle.toClosedBall u from Subtype.ext hz]
  exact congrArg Subtype.val (hF u)

/-- **The boundary of a disc** has the value `1`. -/
theorem circleValue_eq_one (hΦ : IsCocycleOn A Φ) {f : Circle → M} (h : MOV.BoundsDiscIn A f) :
    circleValue Φ f = 1 := by
  obtain ⟨F, hF, hFf⟩ := h
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hf : f = F.comp Circle.toClosedBall := funext fun u => (hFf _ u rfl).symm
  have hmem : ∀ z, F z ∈ A := fun z => hF (mem_range_self z)
  rw [circleValue, hf, segOn_eq Φ (by fun_prop),
    congr_of_forall_eq Φ _ ((FundamentalGroup.circleLoop Circle.toClosedBall).map F.continuous)
      fun t => by
        show F (Circle.toClosedBall (Circle.exp (0 + (t : ℝ) * (2 * π - 0)))) =
          F (Circle.toClosedBall (Circle.exp (2 * π * t)))
        congr 3
        ring,
    hΦ.map_eq F hmem _ (Path.refl _)]
  exact hΦ.of_forall_eq_const (hmem _) _ fun _ => rfl

/-- The triangle relation for a map of a whole vector space. -/
theorem segOn_mul_segOn_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hΦ : IsCocycleOn A Φ) {g : E → M} (hg : Continuous g) (hgA : ∀ z, g z ∈ A) {c₁ c₂ c₃ : ℝ → E}
    (h₁ : Continuous c₁) (h₂ : Continuous c₂) (h₃ : Continuous c₃) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h12 : c₁ b₁ = c₂ a₂) (h13 : c₁ a₁ = c₃ a₃) (h23 : c₂ b₂ = c₃ b₃) :
    segOn Φ (fun t => g (c₁ t)) a₁ b₁ * segOn Φ (fun t => g (c₂ t)) a₂ b₂ =
      segOn Φ (fun t => g (c₃ t)) a₃ b₃ :=
  hΦ.segOn_comp_mul_segOn_comp convex_univ hg.continuousOn (fun _ _ => hgA _) h₁.continuousOn
    h₂.continuousOn h₃.continuousOn (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    h12 h13 h23

/-- **The ends of an annulus** have conjugate values. -/
theorem circleValue_mul_of_annulus (hΦ : IsCocycleOn A Φ) {G : Circle × I → M} (hG : Continuous G)
    (hGA : ∀ x, G x ∈ A) :
    circleValue Φ (fun u => G (u, 0)) * segOn Φ (fun t => G (1, projIcc 0 1 zero_le_one t)) 0 1 =
      segOn Φ (fun t => G (1, projIcc 0 1 zero_le_one t)) 0 1 *
        circleValue Φ fun u => G (u, 1) := by
  let g : ℝ × ℝ → M := fun p => G (Circle.exp p.1, projIcc 0 1 zero_le_one p.2)
  have hg : Continuous g := hG.comp (Continuous.prodMk (by fun_prop)
    (continuous_projIcc.comp continuous_snd))
  have h0 : ∀ t : ℝ, G (Circle.exp t, 0) = g (t, 0) := fun t => by simp [g]
  have h1 : ∀ t : ℝ, G (Circle.exp t, 1) = g (t, 1) := fun t => by simp [g]
  have h2 : ∀ t : ℝ, G (1, projIcc 0 1 zero_le_one t) = g (0, t) := fun t => by simp [g]
  have h3 : ∀ t : ℝ, G (1, projIcc 0 1 zero_le_one t) = g (2 * π, t) := fun t => by simp [g]
  have e1 := segOn_mul_segOn_of_continuous hΦ hg (fun _ => hGA _) (c₁ := fun t => (t, 0))
    (c₂ := fun t => (2 * π, t)) (c₃ := fun t => (2 * π * t, t)) (a₁ := 0) (b₁ := 2 * π) (a₂ := 0)
    (b₂ := 1) (a₃ := 0) (b₃ := 1) (by fun_prop) (by fun_prop) (by fun_prop) rfl (by simp) (by simp)
  have e2 := segOn_mul_segOn_of_continuous hΦ hg (fun _ => hGA _) (c₁ := fun t => (0, t))
    (c₂ := fun t => (t, 1)) (c₃ := fun t => (2 * π * t, t)) (a₁ := 0) (b₁ := 1) (a₂ := 0)
    (b₂ := 2 * π) (a₃ := 0) (b₃ := 1) (by fun_prop) (by fun_prop) (by fun_prop) rfl (by simp)
    (by simp)
  simp only [circleValue, h0, h1]
  conv_lhs => rw [funext h3]
  rw [funext h2]
  exact e1.trans e2.symm

/-- The value on a segment of a line run backwards. -/
theorem segOn_symm (hΦ : IsCocycleOn A Φ) {F : ℝ → M} (hF : Continuous F) (hFA : ∀ t, F t ∈ A)
    (a b : ℝ) : segOn Φ F b a = (segOn Φ F a b)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [hΦ.segOn_mul_segOn ordConnected_univ hF.continuousOn (fun _ _ => hFA _) trivial trivial
    trivial, hΦ.segOn_self (hFA a)]

/-- The value on a segment of a periodic line does not change when the segment is moved by
periods. -/
theorem segOn_add_period (hΦ : IsCocycleOn A Φ) {F : ℝ → M} (hF : Continuous F)
    (hFA : ∀ t, F t ∈ A) {c : ℝ} (hp : Periodic F c) (n : ℤ) (a b : ℝ) :
    segOn Φ F (a + n * c) (b + n * c) = segOn Φ F a b := by
  rw [← hΦ.segOn_comp (θ := fun t => t + n * c) ordConnected_univ hF.continuousOn (fun _ _ => hFA _)
    (by fun_prop) (fun _ _ => trivial)]
  exact congrArg (fun f => segOn Φ f a b) (funext fun t => hp.int_mul n t)

/-- **Reparametrised circles.**  A change of the parameter that keeps the point `1` keeps or inverts
the value. -/
theorem circleValue_comp (hΦ : IsCocycleOn A Φ) {f : Circle → M} (hf : Continuous f)
    (hfA : ∀ z, f z ∈ A) {ρ : C(Circle, Circle)} (h1 : ρ 1 = 1)
    (hd : Circle.degree ρ = 1 ∨ Circle.degree ρ = -1) :
    circleValue Φ (f ∘ ρ) = circleValue Φ f ^ Circle.degree ρ := by
  obtain ⟨F, hF⟩ := Circle.exists_lift ρ
  have hP : Continuous fun t => f (Circle.exp t) := by fun_prop
  have hper : Periodic (fun t => f (Circle.exp t)) (2 * π) := fun t => by
    simp only [Circle.periodic_exp t]
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 ((hF 0).trans (by rw [Circle.exp_zero, h1]))
  have hF2 : F (2 * π) = F 0 + Circle.degree ρ * (2 * π) := by
    simpa using Circle.lift_add_two_pi F.continuous hF 0
  have e : circleValue Φ (f ∘ ρ) =
      segOn Φ (fun t => f (Circle.exp t)) 0 (Circle.degree ρ * (2 * π)) := by
    rw [circleValue, show (fun t => (f ∘ ρ) (Circle.exp t)) = fun t => f (Circle.exp (F t)) from
      funext fun t => congrArg f (hF t).symm, hΦ.segOn_comp (θ := F) ordConnected_univ
        hP.continuousOn (fun _ _ => hfA _) F.continuous.continuousOn (fun _ _ => trivial), hF2, hm,
      ← segOn_add_period hΦ hP (fun _ => hfA _) hper m 0, zero_add, add_comm]
  rw [e]
  rcases hd with hd | hd <;> rw [hd]
  · rw [Int.cast_one, one_mul, zpow_one]
    rfl
  · rw [Int.cast_neg, Int.cast_one, neg_one_mul, zpow_neg_one, segOn_symm hΦ hP (fun _ => hfA _),
      ← segOn_add_period hΦ hP (fun _ => hfA _) hper 1]
    simp [circleValue]

end Values

end FurtherProofs.ContactClass

end
