import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.ThetaGraph
import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.TorusForms

/-!
# Forms of diagrams for constant tensors on a complex torus

On the complex torus of dimension two the forms of the diagrams made with a constant symmetric
tensor valued form of type `(0, 1)`, in place of a curvature, define a linear map on the space of
diagrams as well. For `dz̄₁ ⊗ dz₁³ + dz̄₂ ⊗ dz₂³` it is not zero on the theta graph.

* `FurtherTheorems.HyperkahlerWeights.TorusForms.exists_weights`: the linear map.
* `FurtherTheorems.HyperkahlerWeights.TorusForms.exists_weights_cubes`: its value on the theta graph.
-/

open Set Filter Topology
open scoped Manifold ContDiff DirectSum
open Manifold RozanskyWitten FurtherTheorems.HyperkahlerWeights.SemiFlat
open Complex (I)
open DolbeaultCohomology (IsClassOf)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.HyperkahlerWeights.TorusForms

/-- A constant tensor valued form is constant in every chart. -/
theorem slotFormInChart_const {r : ℕ} (φ : Coord 2 →L[ℝ] CovariantTensor (Coord 2) r)
    {a : TwoTorus} {z : Coord 2} (hz : z ∈ (extChartAt 𝓘(ℂ, Coord 2) a).target) :
    slotFormInChart a (fun _ => φ) z = φ := by
  obtain ⟨c, hc⟩ := TwoTorus.chartChange_eventuallyEq (mem_chartOverlap_self hz)
  have hd : ∀ v, chartChangeDeriv a ((extChartAt 𝓘(ℂ, Coord 2) a).symm z) z v = v := fun v => by
    have h1 := DFunLike.congr_fun (fderiv_chartChange (mem_chartOverlap_self hz)) v
    rw [hc.fderiv_eq] at h1
    simpa using h1.symm
  ext u v
  rw [slotFormInChart_apply]
  simp only [hd]

/-- A constant tensor valued form of type `(0, 1)` is closed. -/
theorem isClosedSlot_const {r : ℕ} {φ : Coord 2 →L[ℝ] CovariantTensor (Coord 2) r}
    (hφ : ∀ u, φ (I • u) = -(I • φ u)) : IsClosedSlot fun _ : TwoTorus => φ where
  smooth _ := (contDiffOn_const (c := φ)).congr fun _ hz => slotFormInChart_const φ hz
  map_I _ u := hφ u
  symm x u w := by
    have h : slotFormInChart x (fun _ : TwoTorus => φ) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, Coord 2) x x)]
        fun _ => φ := Filter.eventually_of_mem
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, Coord 2)) x).mem_nhds (mem_extChartAt_target x))
      fun _ hz => slotFormInChart_const φ hz
    rw [h.dbarAt_eq]
    have h0 : dbarAt (fun _ : Coord 2 => φ) (extChartAt 𝓘(ℂ, Coord 2) x x) = 0 := by
      ext v
      simp [dbarAt, conjLinearPart]
    rw [h0]
    rfl

section Diagrams

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X] {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {φ : X → Coord m →L[ℝ] CovariantTensor (Coord m) 3}

/-- The form of a diagram with a permutation of the half-edges at one vertex. -/
theorem orderedField_slotPerm (hφ : IsSymmetricSlot φ) {k : ℕ}
    (D : Jacobi.Diagram (Fin (2 * k)) Empty) (v : Fin (2 * k)) (τ : Equiv.Perm (Fin 3))
    (c : Choices D) (c' : Choices (D.conj (Jacobi.Diagram.slotPerm Empty v τ))) :
    orderedField σ φ c'.edge c'.vertexSlot =
      ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • orderedField σ φ c.edge c.vertexSlot := by
  induction τ using Equiv.Perm.swap_induction_on generalizing D with
  | one =>
    have h : D.IsIsomorphicTo (D.conj (Jacobi.Diagram.slotPerm Empty v 1)) := by
      rw [Jacobi.Diagram.slotPerm_one, Jacobi.Diagram.conj_one]
      exact isIsomorphicTo_refl D
    rw [orderedField_eq_of_iso φ hφ h c c']
    simp
  | swap_mul f x y hxy ih =>
    obtain ⟨d⟩ := nonempty_choices (D.conj (Jacobi.Diagram.slotPerm Empty v f))
    have h : (D.conj (Jacobi.Diagram.slotPerm Empty v (Equiv.swap x y * f))) =
        (D.conj (Jacobi.Diagram.slotPerm Empty v f)).conj
          (Equiv.swap (Sum.inl (v, x)) (Sum.inl (v, y))) := by
      rw [Jacobi.Diagram.slotPerm_mul, Jacobi.Diagram.conj_mul, Jacobi.Diagram.slotPerm_swap]
    revert c'
    rw [h]
    intro c'
    rw [orderedField_swap_slots φ hφ v hxy d c', ih D c d, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hxy]
    simp

/-- The form and the class of a diagram with two vertices are the same multiple of those of the
theta graph. -/
theorem exists_zsmul_theta (hφ : IsSymmetricSlot φ) (D : Jacobi.Diagram (Fin (2 * 1)) Empty)
    (c : Choices D) (t : Choices (k := 1) Jacobi.Diagram.theta) :
    ∃ n : ℤ, Jacobi.Diagram.cls ℂ D = n • Jacobi.Diagram.theta.cls ℂ ∧
      orderedField σ φ c.edge c.vertexSlot = n • orderedField σ φ t.edge t.vertexSlot := by
  by_cases h : ∃ i j, D.pair (Sum.inl (0, i)) = Sum.inl (0, j)
  · obtain ⟨i, j, hij⟩ := h
    refine ⟨0, by rw [Jacobi.Diagram.cls_eq_zero_of_loop D hij, zero_smul], ?_⟩
    have hne : i ≠ j := fun h => D.pair_ne (Sum.inl (0, i)) (by rw [hij, h])
    have hD : D.conj (Equiv.swap (Sum.inl (0, i)) (Sum.inl (0, j))) = D := by
      rw [← hij, Jacobi.Diagram.conj_swap_self_pair]
    obtain ⟨c'⟩ := nonempty_choices (D.conj (Equiv.swap (Sum.inl (0, i)) (Sum.inl (0, j))))
    have h1 := orderedField_swap_slots (σ := σ) φ hφ 0 hne c c'
    rw [orderedField_eq_of_iso φ hφ (by rw [hD]; exact isIsomorphicTo_refl D) c c'] at h1
    refine form_ext fun x v => ?_
    have h2 := congrArg (fun η => formValue η x v) h1
    rw [zero_smul]
    exact self_eq_neg.1 h2
  · push Not at h
    obtain ⟨τ, rfl⟩ := Jacobi.Diagram.exists_eq_theta_conj_slotPerm D h
    exact ⟨((Equiv.Perm.sign τ : ℤˣ) : ℤ),
      Jacobi.Diagram.cls_conj_slotPerm Jacobi.Diagram.theta (1 : Fin 2) τ,
      orderedField_slotPerm (k := 1) hφ Jacobi.Diagram.theta 1 τ t c⟩

end Diagrams

/-- The state sum of the alternating tensor on the diagrams with two vertices, and zero on the other
diagrams. -/
def twoVertexWeight : Jacobi.Space ℂ Empty →ₗ[ℂ] ℂ :=
  Jacobi.Space.lift
    (fun n D => if n = 2 then D.stateSum (Jacobi.epsilon ℂ) (fun e => e.elim) else 0)
    (fun n D e => by rw [Jacobi.Diagram.stateSum_relabel])
    (fun n D v i j hij => by
      rw [Jacobi.Diagram.stateSum_swap_slots _ (Jacobi.epsilon_swap12 ℂ)
        (Jacobi.epsilon_swap23 ℂ) D v hij]
      split_ifs <;> simp)
    fun n D v w hvw h => by
      split_ifs
      · exact Jacobi.Diagram.stateSum_ihx _ (Jacobi.epsilon_jacobi ℂ) D hvw h _
      · simp

theorem twoVertexWeight_of {n : ℕ} (hn : n ≠ 2) (D : Jacobi.Diagram (Fin n) Empty) :
    twoVertexWeight (Jacobi.Space.of ℂ n D) = 0 :=
  (Jacobi.Space.lift_of _ _ _ _ _ D).trans (if_neg hn)

theorem twoVertexWeight_theta : twoVertexWeight (Jacobi.Diagram.theta.cls ℂ) = -6 := by
  rw [Jacobi.Diagram.cls_fin]
  refine (Jacobi.Space.lift_of _ _ _ _ _ _).trans ((if_pos rfl).trans ?_)
  refine (Jacobi.Diagram.stateSum_ringHom (Int.castRingHom ℂ) Jacobi.epsilonInt
    Jacobi.Diagram.theta (fun e => e.elim)).trans ?_
  rw [Jacobi.stateSum_epsilonInt_theta]
  simp

/-- The forms of the diagrams for a constant symmetric tensor valued form of type `(0, 1)` define a
linear map on the space of diagrams. -/
theorem exists_weights {s : Coord 2 [⋀^Fin 2]→L[ℂ] ℂ} (hs : ∀ v, (∀ w, s ![v, w] = 0) → v = 0)
    {φ : Coord 2 →L[ℝ] CovariantTensor (Coord 2) 3} (hφ : ∀ u, φ (I • u) = -(I • φ u))
    (hsym : ∀ u (p : Equiv.Perm (Fin 3)) (v : Fin 3 → Coord 2), φ u (v ∘ p) = φ u v) :
    ∃ W : Jacobi.Space ℂ Empty →ₗ[ℂ] ⨁ k : ℕ, DolbeaultCohomology (Coord 2) TwoTorus (2 * k),
      ∀ (k : ℕ) (D : Jacobi.Diagram (Fin (2 * k)) Empty) (c : Choices D),
        ∃ a, IsClassOf (weightForm (fun _ : TwoTorus => s) (oneTensorForm fun _ => φ) D c) a ∧
          W (Jacobi.Space.of ℂ (2 * k) D) = DirectSum.lof ℂ ℕ _ k a := by
  obtain ⟨W₀, hW₀, h0⟩ := TwoTorus.weightSystem hs
  have hσ := (TwoTorus.isHolomorphicSymplecticForm_const hs).1
  have hrep : IsThetaRepresentative (fun _ : TwoTorus => s) 0 := TwoTorus.thetaForm_zero s ▸
    isThetaRepresentative_thetaForm hσ TwoTorus.isConnectionOneZero_zero
  have hw : ∀ {k : ℕ} {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c : Choices D),
      weightForm (fun _ : TwoTorus => s) (oneTensorForm fun _ => φ) D c =
        orderedField (fun _ : TwoTorus => s) (fun _ => φ) c.edge c.vertexSlot := fun {_ D} c =>
    (weightForm_eq_orderedField _ D c).trans (by rw [slotOfForm_oneTensorForm])
  obtain ⟨t⟩ := nonempty_choices (k := 1) Jacobi.Diagram.theta
  have hcl : ∀ {k : ℕ} {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c : Choices D),
      ∃ a, IsClassOf (orderedField (fun _ : TwoTorus => s) (fun _ => φ) c.edge c.vertexSlot) a :=
    fun c => exists_class_orderedField c.edge c.vertexSlot hσ (isClosedSlot_const hφ)
  obtain ⟨a₀, ha₀⟩ := hcl t
  refine ⟨W₀ + twoVertexWeight.smulRight (DirectSum.lof ℂ ℕ
    (fun k => DolbeaultCohomology (Coord 2) TwoTorus (2 * k)) 1 ((-6 : ℂ)⁻¹ • a₀)), fun k D c => ?_⟩
  suffices h : ∃ a, IsClassOf (orderedField (fun _ : TwoTorus => s) (fun _ => φ) c.edge
      c.vertexSlot) a ∧ W₀ (Jacobi.Space.of ℂ (2 * k) D) + twoVertexWeight (Jacobi.Space.of ℂ
        (2 * k) D) • DirectSum.lof ℂ ℕ (fun k => DolbeaultCohomology (Coord 2) TwoTorus (2 * k)) 1
          ((-6 : ℂ)⁻¹ • a₀) = DirectSum.lof ℂ ℕ _ k a by
    obtain ⟨a, ha, h⟩ := h
    exact ⟨a, (congrArg (fun η => IsClassOf η a) (hw c)).mpr ha, h⟩
  rcases k with _ | _ | k
  · obtain ⟨a, ha, hWa⟩ := hW₀ 0 D 0 c hrep
    refine ⟨a, (congrArg (fun η => IsClassOf η a) ?_).mp ha, ?_⟩
    · refine (weightForm_eq_orderedField _ D c).trans (form_ext fun x v => ?_)
      refine (orderedField_apply _ _ _ x v).trans (Eq.trans ?_ (orderedField_apply _ _ _ x v).symm)
      simp
    · rw [hWa, twoVertexWeight_of (by simp), zero_smul, add_zero]
  · obtain ⟨n, h1, h2⟩ := exists_zsmul_theta (σ := fun _ : TwoTorus => s) (φ := fun _ => φ)
      (fun _ => hsym) D c t
    refine ⟨(n : ℂ) • a₀, ?_, ?_⟩
    · refine (congrArg (fun η => IsClassOf η ((n : ℂ) • a₀)) ?_).mpr (ha₀.smul (n : ℂ))
      rw [h2, Int.cast_smul_eq_zsmul ℂ]
    · rw [h0 0 D, zero_add, ← Jacobi.Diagram.cls_fin, h1, map_zsmul, twoVertexWeight_theta,
        ← map_smul, smul_smul]
      congr 2
      simp
  · obtain ⟨a, ha⟩ := hcl c
    refine ⟨a, ha, ?_⟩
    have hz : orderedField (fun _ : TwoTorus => s) (fun _ => φ) c.edge c.vertexSlot = 0 :=
      funext fun x => (ha.mem.2 x).eq_zero_of_finrank_lt (by simp)
    have ha0 : a = 0 := by
      obtain ⟨hm, hc, rfl⟩ := ha
      exact (congrArg DolbeaultCohomology.mk (Subtype.ext (Subtype.ext hz))).trans (map_zero _)
    rw [ha0, h0 (k + 1) D, twoVertexWeight_of (by omega), zero_smul, add_zero, map_zero]

/-- The cube of the `a`-th coordinate as a tensor. -/
def cube (a : Fin 2) : CovariantTensor (Coord 2) 3 :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compContinuousLinearMap
    fun _ => EuclideanSpace.proj a

/-- The form `dz̄₁ ⊗ dz₁³ + dz̄₂ ⊗ dz₂³`. -/
def cubes : Coord 2 →L[ℝ] CovariantTensor (Coord 2) 3 :=
  (conjCoord 0).smulRight (cube 0) + (conjCoord 1).smulRight (cube 1)

theorem cubes_apply (u : Coord 2) (v : Fin 3 → Coord 2) :
    cubes u v = starRingEnd ℂ (u 0) * ∏ i, v i 0 + starRingEnd ℂ (u 1) * ∏ i, v i 1 := by
  simp [cubes, cube, conjCoord]

theorem cubes_comp_perm (u : Coord 2) (p : Equiv.Perm (Fin 3)) (v : Fin 3 → Coord 2) :
    cubes u (v ∘ p) = cubes u v := by
  simp only [cubes_apply, Function.comp_apply]
  rw [Equiv.prod_comp p fun i => v i 0, Equiv.prod_comp p fun i => v i 1]

/-- The value of the theta graph is `-2 dz̄₁ ∧ dz̄₂`. -/
theorem orderedField_cubes
    {σ : (x : TwoTorus) → TangentSpace 𝓘(ℂ, Coord 2) x [⋀^Fin 2]→L[ℂ] ℂ} {x : TwoTorus}
    (hσ : poissonBivector σ x = !![0, -1; 1, 0]) :
    formValue (orderedField σ (fun _ => cubes) thetaChoices.edge thetaChoices.vertexSlot) x
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] = -2 := by
  rw [orderedField_theta hσ fun _ => cubes_comp_perm]
  simp [cubes_apply, Fin.prod_univ_three]

/-- A constant form of type `(0, 2)` with class zero is zero. -/
theorem formValue_eq_zero
    {F : (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin (2 * 1)]→L[ℝ] ℂ}
    (hF : ∀ x y, formValue F x = formValue F y) (h : IsClassOf F 0) (x : TwoTorus) :
    formValue F x = 0 := by
  obtain ⟨_, _, hmk⟩ := h
  obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).1 hmk
  exact eq_zero_of_dolbeault_eq ψ.2 (hψ.trans (funext fun y => hF y x))

/-- The form of a diagram for constant data is constant. -/
theorem formValue_weightForm_const (s : Coord 2 [⋀^Fin 2]→L[ℂ] ℂ)
    (φ : Coord 2 →L[ℝ] CovariantTensor (Coord 2) 3) {k : ℕ}
    (D : Jacobi.Diagram (Fin (2 * k)) Empty) (c : Choices D) (x y : TwoTorus) :
    formValue (weightForm (fun _ : TwoTorus => s) (oneTensorForm fun _ => φ) D c) x =
      formValue (weightForm (fun _ : TwoTorus => s) (oneTensorForm fun _ => φ) D c) y := rfl

/-- The forms of the diagrams for `dz̄₁ ⊗ dz₁³ + dz̄₂ ⊗ dz₂³` define a linear map that is not zero
on the theta graph. -/
theorem exists_weights_cubes :
    ∃ W : Jacobi.Space ℂ Empty →ₗ[ℂ] ⨁ k : ℕ, DolbeaultCohomology (Coord 2) TwoTorus (2 * k),
      (∀ (k : ℕ) (D : Jacobi.Diagram (Fin (2 * k)) Empty) (c : Choices D),
        ∃ a, IsClassOf
            (weightForm (fun _ : TwoTorus => areaForm) (oneTensorForm fun _ => cubes) D c) a ∧
          W (Jacobi.Space.of ℂ (2 * k) D) = DirectSum.lof ℂ ℕ _ k a) ∧
      W (Jacobi.Diagram.theta.cls ℂ) ≠ 0 := by
  obtain ⟨W, hW⟩ := exists_weights eq_zero_of_areaForm (φ := cubes)
    (fun u => by ext v; simp [cubes_apply]; ring) cubes_comp_perm
  refine ⟨W, hW, fun h => ?_⟩
  rw [Jacobi.Diagram.cls_fin] at h
  obtain ⟨a, ha, hWa⟩ := hW 1 Jacobi.Diagram.theta thetaChoices
  have ha0 : a = 0 := DirectSum.of_injective (β := fun k : ℕ =>
    DolbeaultCohomology (Coord 2) TwoTorus (2 * k)) 1 ((hWa.symm.trans h).trans (map_zero _).symm)
  subst ha0
  have h0 := formValue_eq_zero (formValue_weightForm_const areaForm cubes (k := 1)
    Jacobi.Diagram.theta thetaChoices) ha (TwoTorus.proj 0)
  have h1 := orderedField_cubes (poissonBivector_areaForm (TwoTorus.proj 0))
  have h2 := weightForm_eq_orderedField (σ := fun _ : TwoTorus => areaForm)
    (oneTensorForm fun _ => cubes) (k := 1) Jacobi.Diagram.theta thetaChoices
  rw [slotOfForm_oneTensorForm] at h2
  rw [← h2] at h1
  generalize formValue (weightForm (fun _ : TwoTorus => areaForm) (oneTensorForm fun _ => cubes)
    (k := 1) Jacobi.Diagram.theta thetaChoices) (TwoTorus.proj 0) = T at h0 h1
  rw [h0] at h1
  simp at h1

end FurtherTheorems.HyperkahlerWeights.TorusForms
