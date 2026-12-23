/-
Differentials with values in the cotangent bundle of a toric threefold, in one frame.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FamilyConditions
import Canon.Lemmas.GromovWitten.FixedMaps.OrthogonalGerms
import Canon.Lemmas.GromovWitten.ToricSpace.GenericTriangle
import Canon.Lemmas.GromovWitten.ToricSpace.TangentExtension

/-!
# Differentials with values in the cotangent bundle in one frame

Let `f` be a map of a nodal curve to the toric threefold `X` of a triangulation, and let a triangle
be given for every component of the curve, whose chart contains the image of the component up to
finitely many points.  In the frame of this triangle three meromorphic differentials give a
differential with values in `f^*T^*X` off a finite set.  It is regular on the nodal curve if it is
orthogonal to the sections of `f^*TX` next to the points of the set.

## Main definitions

* `GromovWitten.ToricTriangulation.changeNear`: the change of frames next to a point of the curve.
* `GromovWitten.ToricTriangulation.spreadForm`: a differential given in one frame, in all frames.

## Main results

* `GromovWitten.ToricTriangulation.exists_mem_tangentForms_of_orthogonal`: the regular
  differentials.
-/

open Filter Set Topology Module RiemannSurface StableMappingClass.Moduli TopologicalRecursion
open scoped Manifold

noncomputable section

/-- High powers remove a pole. -/
theorem MeromorphicAt.eventually_tendsto_pow_mul {u : ℂ → ℂ} {c : ℂ}
    (hu : _root_.MeromorphicAt u c) :
    ∀ᶠ n : ℕ in atTop, Tendsto (fun z => (z - c) ^ n * u z) (𝓝[≠] c) (𝓝 0) := by
  obtain ⟨N, hN⟩ := hu
  filter_upwards [eventually_gt_atTop N] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have h1 := ((continuous_sub_right c).tendsto c).pow (m + 1) |>.mul hN.continuousAt.tendsto
  rw [sub_self, zero_pow m.succ_ne_zero, zero_mul] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr fun z => ?_
  rw [smul_eq_mul]
  ring

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {node : κ → Y × Y} {f : Y → X.ComplexPoints} {σ : Y → Fin X.numTriangles} {A : Finset Y}

/-- **The change of frames next to the point `x`** of a curve, in the coordinate at `x`. -/
def changeNear (f : Y → X.ComplexPoints) (σ τ : Fin X.numTriangles) (x : Y) :
    (Fin 3 → ℂ → ℂ) →ₗ[ℂ] Fin 3 → ℂ → ℂ where
  toFun w i z := changeOfFrame σ τ (f ((chartAt ℂ x).symm z)) (w · z) i
  map_add' _ _ := funext₂ fun i _ => congrFun (map_add (changeOfFrame σ τ _) _ _) i
  map_smul' c _ := funext₂ fun i _ => congrFun (map_smul (changeOfFrame σ τ _) c _) i

theorem changeNear_apply {σ τ : Fin X.numTriangles} {x : Y} {w : Fin 3 → ℂ → ℂ} {i : Fin 3}
    {z : ℂ} : changeNear f σ τ x w i z = changeOfFrame σ τ (f ((chartAt ℂ x).symm z)) (w · z) i :=
  rfl

theorem sum_apply_single_mul (C : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) (w : Fin 3 → ℂ) (i : Fin 3) :
    ∑ l, C (Pi.single l 1) i * w l = C w i := by
  nth_rw 2 [← Finset.univ_sum_single w]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : (Pi.single l (w l) : Fin 3 → ℂ) = w l • Pi.single l 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- A differential off a finite set, given by coefficients in the frame of the triangle `σ`, in the
frames of all triangles. -/
def spreadForm (f : Y → X.ComplexPoints) (σ : Y → Fin X.numTriangles) (A : Finset Y)
    (ω : Fin 3 → atlas ℂ Y → ℂ → ℂ) (ρ : Fin X.numTriangles) (l : Fin 3) (e : atlas ℂ Y) :
    ℂ → ℂ :=
  (e.1.symm ⁻¹' (f ⁻¹' (chart ρ).source \ A)).indicator fun z =>
    ∑ i, ω i e z * changeOfFrame ρ (σ (e.1.symm z)) (f (e.1.symm z)) (Pi.single l 1) i

/-- The product with a vector. -/
theorem sum_spreadForm_mul {ω : Fin 3 → atlas ℂ Y → ℂ → ℂ} {ρ : Fin X.numTriangles} {e : atlas ℂ Y}
    {z : ℂ} (hzA : e.1.symm z ∉ A) (hρ : f (e.1.symm z) ∈ (chart ρ).source) (w : Fin 3 → ℂ) :
    ∑ l, spreadForm f σ A ω ρ l e z * w l =
      ∑ i, ω i e z * changeOfFrame ρ (σ (e.1.symm z)) (f (e.1.symm z)) w i := by
  have h : ∀ l, spreadForm f σ A ω ρ l e z = _ := fun l =>
    indicator_of_mem (s := e.1.symm ⁻¹' (f ⁻¹' (chart ρ).source \ A)) ⟨hρ, hzA⟩ _
  simp only [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_apply_single_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _

theorem spreadForm_changeOfFrame (hA : {y | f y ∉ (chart (σ y)).source} ⊆ A)
    (ω : Fin 3 → atlas ℂ Y → ℂ → ℂ) (ρ ρ' : Fin X.numTriangles) (e : atlas ℂ Y) (z : ℂ)
    (hρ : f (e.1.symm z) ∈ (chart ρ).source) (hρ' : f (e.1.symm z) ∈ (chart ρ').source)
    (w : Fin 3 → ℂ) : ∑ l, spreadForm f σ A ω ρ l e z * w l =
      ∑ l, spreadForm f σ A ω ρ' l e z * changeOfFrame ρ ρ' (f (e.1.symm z)) w l := by
  by_cases hzA : e.1.symm z ∈ A
  · have h : ∀ ρ l, spreadForm f σ A ω ρ l e z = 0 := fun ρ l =>
      indicator_of_notMem (s := e.1.symm ⁻¹' (f ⁻¹' (chart ρ).source \ A)) (fun h => h.2 hzA) _
    simp only [h, zero_mul]
  · rw [sum_spreadForm_mul hzA hρ, sum_spreadForm_mul hzA hρ',
      changeOfFrame_changeOfFrame hρ hρ' (not_not.1 fun h => hzA (hA h))]

variable [RiemannSurface Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)

include hf in
/-- A triangle for every component of a curve, and a finite set with the exceptional points. -/
theorem exists_isGenericTriangle_finset [CompactSpace Y] {S : Set Y} (hS : S.Finite) :
    ∃ σ : Y → Fin X.numTriangles, IsGenericTriangle f σ ∧
      ∃ A : Finset Y, {y | f y ∉ (chart (σ y)).source} ⊆ A ∧ S ⊆ A := by
  obtain ⟨σ, hσ⟩ := exists_isGenericTriangle hf
  refine ⟨σ, hσ, (hσ.finite.union hS).toFinset, ?_⟩
  rw [Finite.coe_toFinset]
  exact ⟨subset_union_left, subset_union_right⟩

variable (hσ : IsGenericTriangle f σ)

include hf hσ

omit [RiemannSurface Y] in
/-- Next to a point the curve lies in two charts. -/
theorem eventually_mem_source_inter (x : Y) : ∀ᶠ z in 𝓝[≠] chartAt ℂ x x,
    f ((chartAt ℂ x).symm z) ∈ (chart (triangleAt (f x))).source ∩ (chart (σ x)).source := by
  have hx := tendsto_chartAt_symm_punctured x
  filter_upwards [(hx.mono_right nhdsWithin_le_nhds).eventually
    (eventually_mem_source hf.continuous (mem_source_triangleAt (f x))),
    hx.eventually (hσ.eventually_mem x)] with z h1 h2 using ⟨h1, h2⟩

theorem spreadForm_mem (hA : {y | f y ∉ (chart (σ y)).source} ⊆ A)
    {ω : Fin 3 → atlas ℂ Y → ℂ → ℂ} (hω : ∀ i, ω i ∈ formsOn (A : Set Y)ᶜ)
    (ρ : Fin X.numTriangles) (l : Fin 3) :
    spreadForm f σ A ω ρ l ∈ formsOn (f ⁻¹' (chart ρ).source \ A) := by
  have hU : IsOpen (f ⁻¹' (chart ρ).source \ A) :=
    ((chart ρ).open_source.preimage hf.continuous).sdiff A.finite_toSet.isClosed
  refine indicator_mem_formsOn_of_differentiableAt hU (fun e z hz hzU => ?_) (fun e z hz => ?_)
    fun e e' z hz => ?_
  · have hσz : f (e.1.symm z) ∈ (chart (σ (e.1.symm z))).source :=
      not_not.1 fun h => hzU.2 (hA h)
    have h1 : ∀ i, DifferentiableAt ℂ (ω i e) z := fun i => (hω i e e).1.differentiableAt
      ((e.1.isOpen_inter_preimage_symm A.finite_toSet.isClosed.isOpen_compl).mem_nhds ⟨hz, hzU.2⟩)
    have h2 : ∀ i, DifferentiableAt ℂ (fun w => changeOfFrame ρ (σ (e.1.symm z)) (f (e.1.symm w))
        (Pi.single l 1) i) z := fun i => by
      have h3 := differentiableAt_comp_symm
        (mdifferentiableAt_changeOfFrame hf hzU.1 hσz (Pi.single l 1) i) e (e.1.map_target hz)
      rwa [e.1.right_inv hz] at h3
    refine (DifferentiableAt.fun_sum (u := Finset.univ) fun i _ =>
      (h1 i).mul (h2 i)).congr_of_eventuallyEq ?_
    filter_upwards [(e.1.continuousAt_symm hz).eventually (hσ.eventually_eq _)] with w hw
    simp only [hw, Pi.mul_apply]
  · exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ((hω i e e).2.1 fun h => hz h.1) _
  · rw [symm_transition e e' hz, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [(hω i e e').2.2 z hz, mul_right_comm]

/-- The product with a vector next to a point. -/
theorem eventually_sum_spreadForm_mul (ω : Fin 3 → atlas ℂ Y → ℂ → ℂ) (x : Y) :
    ∀ᶠ z in 𝓝[≠] chartAt ℂ x x, ∀ w : Fin 3 → ℂ → ℂ,
      ∑ l, spreadForm f σ A ω (triangleAt (f x)) l (chartMem x) z * w l z =
        ∑ i, changeNear f (triangleAt (f x)) (σ x) x w i z * ω i (chartMem x) z := by
  filter_upwards [eventually_mem_source_inter hf hσ x,
    eventually_chartAt_symm_notMem A.finite_toSet x,
    ((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds).eventually
      (hσ.eventually_eq x)] with z h1 h2 h3 w
  refine (sum_spreadForm_mul (e := chartMem x) h2 h1.1 (w · z)).trans ?_
  refine Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans ?_
  rw [show σ ((chartMem x).1.symm z) = σ x from h3]
  rfl

theorem meromorphicAt_changeNear {x : Y} {w : Fin 3 → ℂ → ℂ}
    (hw : ∀ i, _root_.MeromorphicAt (w i) (chartAt ℂ x x)) (i : Fin 3) :
    _root_.MeromorphicAt (changeNear f (triangleAt (f x)) (σ x) x w i) (chartAt ℂ x x) :=
  meromorphicAt_changeOfFrame hf ((eventually_mem_source_inter hf hσ x).mono fun _ h => h.1)
    ((eventually_mem_source_inter hf hσ x).mono fun _ h => h.2) hw i

theorem meromorphicAt_changeNear_symm {x : Y} {w : Fin 3 → ℂ → ℂ}
    (hw : ∀ i, _root_.MeromorphicAt (w i) (chartAt ℂ x x)) (i : Fin 3) :
    _root_.MeromorphicAt (changeNear f (σ x) (triangleAt (f x)) x w i) (chartAt ℂ x x) :=
  meromorphicAt_changeOfFrame hf ((eventually_mem_source_inter hf hσ x).mono fun _ h => h.2)
    ((eventually_mem_source_inter hf hσ x).mono fun _ h => h.1) hw i

variable (A) in
/-- Powers of the coordinates remove the poles of the changes of frames. -/
theorem exists_tendsto_pow_mul_changeOfFrame : ∃ N : ℕ, ∀ x ∈ A, ∀ i l, Tendsto
    (fun z => (z - chartAt ℂ x x) ^ N * changeOfFrame (σ x) (triangleAt (f x))
      (f ((chartAt ℂ x).symm z)) (Pi.single i 1) l) (𝓝[≠] chartAt ℂ x x) (𝓝 0) :=
  ((Filter.eventually_all_finset A).2 fun _ _ => eventually_all.2 fun i => eventually_all.2
    fun l => (meromorphicAt_changeNear_symm hf hσ (w := fun j _ => (Pi.single i 1 : Fin 3 → ℂ) j)
      (fun _ => MeromorphicAt.const _ _) l).eventually_tendsto_pow_mul).exists

/-- **The regular differentials in one frame** are those that are orthogonal to the sections next to
the exceptional points. -/
theorem exists_mem_tangentForms_of_orthogonal (hn : ∀ k, f (node k).1 = f (node k).2)
    (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
    (hA : {y | f y ∉ (chart (σ y)).source} ⊆ A) (hnA : branches node ⊆ A)
    (ω : Fin 3 → meromorphicForms A) (h : ∀ K : Y → Fin 3 → ℂ → ℂ,
      (∀ x i, AnalyticAt ℂ (K x i) (chartAt ℂ x x)) →
      (∀ k i, K (node k).1 i (chartAt ℂ (node k).1 (node k).1) =
        K (node k).2 i (chartAt ℂ (node k).2 (node k).2)) →
        ∑ i, ∑ x ∈ A, residue (fun z => changeNear f (triangleAt (f x)) (σ x) x (K x) i z *
          (ω i).1 (chartMem x) z) (chartAt ℂ x x) = 0) :
    ∃ θ ∈ tangentForms node f, ∀ ρ l (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ A →
      θ ρ l e z = spreadForm f σ A (fun i => (ω i).1) ρ l e z := by
  set u : Fin 3 → Y → ℂ → ℂ := fun l x =>
    spreadForm f σ A (fun i => (ω i).1) (triangleAt (f x)) l (chartMem x)
  have hu : ∀ l x (P : ℂ → ℂ), (fun z => u l x z * P z) =ᶠ[𝓝[≠] chartAt ℂ x x] fun z =>
      ∑ i, changeNear f (triangleAt (f x)) (σ x) x (Pi.single l P) i z * (ω i).1 (chartMem x) z :=
    fun l x P => by
      filter_upwards [eventually_sum_spreadForm_mul hf hσ (fun i => (ω i).1) x] with z hz
      rw [← hz, Finset.sum_eq_single_of_mem l (Finset.mem_univ l) fun j _ hj => by
        rw [Pi.single_eq_of_ne hj, Pi.zero_apply, mul_zero], Pi.single_eq_same]
  have hs : ∀ {l : Fin 3} {x : Y} {P : ℂ → ℂ}, AnalyticAt ℂ P (chartAt ℂ x x) → ∀ i,
      AnalyticAt ℂ ((Pi.single l P : Fin 3 → ℂ → ℂ) i) (chartAt ℂ x x) := fun {l x P} hP i => by
    obtain rfl | hil := eq_or_ne i l
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hil]
      exact analyticAt_const
  have hm : ∀ {x} (_ : x ∈ A) {K : Fin 3 → ℂ → ℂ}, (∀ i, AnalyticAt ℂ (K i) (chartAt ℂ x x)) →
      ∀ i, _root_.MeromorphicAt (fun z => changeNear f (triangleAt (f x)) (σ x) x K i z *
        (ω i).1 (chartMem x) z) (chartAt ℂ x x) := fun hx K hK i =>
    (meromorphicAt_changeNear hf hσ (fun i => (hK i).meromorphicAt) i).mul ((ω i).2.2 _ hx)
  have h' : ∀ l (K : Y → ℂ → ℂ), (∀ x, AnalyticAt ℂ (K x) (chartAt ℂ x x)) →
      (∀ k, K (node k).1 (chartAt ℂ (node k).1 (node k).1) =
        K (node k).2 (chartAt ℂ (node k).2 (node k).2)) →
        ∑ x ∈ A, residue (fun z => u l x z * K x z) (chartAt ℂ x x) = 0 := fun l K hK hKn => by
    rw [← h (fun x => Pi.single l (K x)) (fun x => hs (hK x)) fun k i => ?_, Finset.sum_comm]
    · exact Finset.sum_congr rfl fun x hx => (residue_congr (hu l x (K x))).trans
        (residue_sum Finset.univ fun i _ => hm hx (hs (hK x)) i)
    · obtain rfl | hil := eq_or_ne i l
      · simpa only [Pi.single_eq_same] using hKn k
      · simp only [Pi.single_eq_of_ne hil, Pi.zero_apply]
  have hum : ∀ l, ∀ x ∈ A, _root_.MeromorphicAt (u l x) (chartAt ℂ x x) := fun l x hx =>
    (MeromorphicAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      hm hx (hs (P := fun _ => 1) analyticAt_const) i).congr
        ((hu l x fun _ => 1).symm.trans (.of_forall fun z => mul_one _))
  have hres : ∀ l, ∀ x ∈ A, HasSimpleResidue (spreadForm f σ A (fun i => (ω i).1)
      (triangleAt (f x)) l) x (residue (u l x) (chartAt ℂ x x)) := fun l x hx =>
    tendsto_residue_of_orthogonal (h' l) hx (hum l x hx)
  refine exists_mem_tangentForms_of_residues hf (fun ρ ρ' e z _ =>
    spreadForm_changeOfFrame hA _ ρ ρ' e z) A.finite_toSet hnA (spreadForm_mem hf hσ hA
      fun i => (ω i).2.1) (τ := fun x => triangleAt (f x)) (fun x => mem_source_triangleAt _) hn
        (fun x hx l => ?_) fun k => ⟨fun l => residue (u l (node k).1)
          (chartAt ℂ (node k).1 (node k).1), fun l => ⟨?_, ?_⟩⟩
  · rw [← residue_eq_zero_of_orthogonal (h' l) hx.1 hx.2]
    exact hres l x hx.1
  · exact hres l _ (hnA (.inl ⟨k, rfl⟩))
  · rw [← residue_node_of_orthogonal (h' l) hinj hnA, hn k]
    exact hres l _ (hnA (.inr ⟨k, rfl⟩))

end GromovWitten.ToricTriangulation
