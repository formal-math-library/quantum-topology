/-
The density in the first point of a differential operator followed by restriction to the diagonal.
-/
import Canon.Lemmas.FieldTheory.BV.DiffOp.Family
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Basic
import Canon.Lemmas.FieldTheory.BV.Fubini
import Canon.Lemmas.FieldTheory.BV.TransposeExistence

/-!
# The density in the first point of a local functional

For a differential operator `D` on `M^(1+k)` and a smooth array `s` the form
`f ↦ ∫ D ((f ∘ first) • s)` over the diagonal is the integral of `f` against one smooth function,
by transposition in the first point.  At each point that function is a finite jet functional of
`s` at the point of the diagonal.

## Main results

* `BVTheory.diagTranspose`: the function.
* `BVTheory.diagTranspose_mul_first`: it is linear over functions of the first point.
* `BVTheory.diagTranspose_prod_smul_eq_zero`: it has finite order at each point.
* `BVTheory.contDiff_diagTranspose_family`: it is smooth on smooth families.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter EllipticTorus DifferentialOperator

noncomputable section

universe u

namespace BVTheory

section

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type*}
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace HY Y] {V W V' W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] {r : ℕ} {A : (X → V) → X → W}

/-- **Pullback of differential operators**: linear maps that carry the multiplications by
functions on `Y` to multiplications on `X`, also changing the values, carry an operator of order
`r` to one of order `r`. -/
theorem IsDiffOpOfOrder.pullback (hA : IsDiffOpOfOrder IX r A) (R : (Y → V') →ₗ[ℝ] (X → V))
    (Q : (X → W) →ₗ[ℝ] (Y → W')) (T : (Y → ℝ) → X → ℝ)
    (hR : ∀ g, ContMDiff IY 𝓘(ℝ, V') ∞ g → ContMDiff IX 𝓘(ℝ, V) ∞ (R g))
    (hQ : ∀ w, ContMDiff IX 𝓘(ℝ, W) ∞ w → ContMDiff IY 𝓘(ℝ, W') ∞ (Q w))
    (hT : ∀ f, ContMDiff IY 𝓘(ℝ, ℝ) ∞ f → ContMDiff IX 𝓘(ℝ, ℝ) ∞ (T f))
    (hRT : ∀ f g, R (f • g) = T f • R g) (hQT : ∀ f w, Q (T f • w) = f • Q w) :
    IsDiffOpOfOrder IY r fun g => Q (A (R g)) := by
  refine ⟨fun g hg => hQ _ (hA.contMDiff_apply _ (hR g hg)), fun g g' hg hg' => ?_,
    fun c g hg => ?_, fun fs hlen hf g hg => ?_⟩
  · rw [_root_.map_add R, hA.map_add _ _ (hR g hg) (hR g' hg'), _root_.map_add Q]
  · rw [_root_.map_smul R, hA.map_smul _ _ (hR g hg), _root_.map_smul Q]
  · have key : ∀ (fs : List (Y → ℝ)) (g : Y → V'),
        iteratedCommutator fs (fun g => Q (A (R g))) g =
          Q (iteratedCommutator (fs.map T) A (R g)) := fun fs => by
      induction fs with
      | nil => exact fun g => rfl
      | cons f fs ih =>
        intro g
        show iteratedCommutator fs _ (f • g) - f • iteratedCommutator fs _ g =
          Q (iteratedCommutator (fs.map T) A (T f • R g) -
            T f • iteratedCommutator (fs.map T) A (R g))
        rw [ih, ih, _root_.map_sub, hQT, hRT]
    rw [key, hA.iteratedCommutator_eq_zero _ (by rw [List.length_map]; exact hlen)
      (fun f hf' => ?_) _ (hR g hg), _root_.map_zero]
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf'
    exact hT _ (hf _ hf₀)

end

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {E : FieldBundle n M} {k r : ℕ}

open scoped Classical in
/-- The smooth function whose integral against a test function `f` is that over the diagonal of
`D` on the product of the array with `f` of the first point. -/
def diagTranspose (μ : Measure M) (D : Kernel E (1 + k) → (Fin (1 + k) → M) → ℝ)
    (s : Kernel E (1 + k)) : M → ℝ :=
  if h : ∃ g : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ f : M → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        ∫ x, D ((fun y : Fin (1 + k) → M => f (y (Fin.castAdd k 0))) • s) (fun _ => x) ∂μ =
          ∫ x, f x * g x ∂μ then h.choose else 0

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] {μ : Measure M}
  {D : Kernel E (1 + k) → (Fin (1 + k) → M) → ℝ} {s t : Kernel E (1 + k)}
  (hμ : IsSmoothPositiveDensity n μ) (hD : IsDiffOpOfOrder (powModel n (1 + k)) r D)
include hμ hD

/-- **The function is smooth and has the integrals that define it.** -/
theorem diagTranspose_spec (hs : IsSmoothKernel s) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (diagTranspose μ D s) ∧ ∀ f : M → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        ∫ x, D ((fun y : Fin (1 + k) → M => f (y (Fin.castAdd k 0))) • s) (fun _ => x) ∂μ =
          ∫ x, f x * diagTranspose μ D s x ∂μ := by
  have h : ∃ g : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ f : M → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        ∫ x, D ((fun y : Fin (1 + k) → M => f (y (Fin.castAdd k 0))) • s) (fun _ => x) ∂μ =
          ∫ x, f x * g x ∂μ := by
    let R : (M → Fin 1 → ℝ) →ₗ[ℝ] Kernel E (1 + k) :=
      { toFun := fun u => (fun y : Fin (1 + k) → M => u (y (Fin.castAdd k 0)) 0) • s
        map_add' := fun u v => funext fun y => funext fun α => by simp [add_mul]
        map_smul' := fun c u => funext fun y => funext fun α => by simp [mul_assoc] }
    let Q : ((Fin (1 + k) → M) → ℝ) →ₗ[ℝ] (M → Fin 1 → ℝ) :=
      { toFun := fun w x _ => w fun _ => x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hA : IsDiffOpOfOrder (𝓡 n) r fun u : M → Fin 1 → ℝ => Q (D (R u)) := by
      refine hD.pullback R Q (fun f y => f (y (Fin.castAdd k 0))) (fun u hu => ?_)
        (fun w hw => ?_) (fun f hf => hf.comp (contMDiff_pow_apply _)) (fun f u => ?_)
        fun f w => ?_
      · exact hs.mul_fun (((contMDiff_pi_space.1 hu) 0).comp (contMDiff_pow_apply _))
      · exact contMDiff_pi_space.2 fun _ => hw.comp (contMDiff_pow_iff.2 fun _ => contMDiff_id)
      · funext y α
        simp [R, mul_assoc]
      · funext x i
        simp [Q]
    obtain ⟨w, hw, hpair⟩ := hA.exists_forall_integral_eq hμ
      (v := fun _ _ => (1 : ℝ)) contMDiff_const
    refine ⟨fun x => w x 0, (contMDiff_pi_space.1 hw) 0, fun f hf hfc => ?_⟩
    simpa [R, Q] using hpair (fun x _ => f x) (contMDiff_pi_space.2 fun _ => hf)
      (hfc.comp_left (g := fun a (_ : Fin 1) => a) rfl)
  rw [diagTranspose, dif_pos h]
  exact h.choose_spec

omit hD in
/-- The function is the only smooth one with these integrals. -/
theorem diagTranspose_eq {g : M → ℝ} (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g)
    (h : ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∫ x, D ((fun y : Fin (1 + k) → M => f (y (Fin.castAdd k 0))) • s) (fun _ => x) ∂μ =
        ∫ x, f x * g x ∂μ) : diagTranspose μ D s = g := by
  have := hμ.isLocallyFiniteMeasure
  have h' : ∃ g : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ f : M → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        ∫ x, D ((fun y : Fin (1 + k) → M => f (y (Fin.castAdd k 0))) • s) (fun _ => x) ∂μ =
          ∫ x, f x * g x ∂μ := ⟨g, hg, h⟩
  rw [diagTranspose, dif_pos h']
  obtain ⟨hg', hg''⟩ := h'.choose_spec
  funext x
  refine sub_eq_zero.1 (eq_zero_of_forall_integral_mul_eq_zero hμ (hg'.sub hg) isOpen_univ
    (fun f hf hfc _ => ?_) (x := x) trivial)
  have hi : ∀ {g : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g → Integrable (fun y => f y * g y) μ :=
    fun hg => (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right
  simp only [mul_sub]
  rw [integral_sub (hi hg') (hi hg), ← hg'' f hf hfc, ← h f hf hfc, sub_self]

/-- The integrand that defines the function is integrable. -/
theorem integrable_diag_mul_first (hs : IsSmoothKernel s) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    Integrable (fun x => D ((fun y : Fin (1 + k) → M => f (y (Fin.castAdd k 0))) • s)
      fun _ => x) μ := by
  have := hμ.isLocallyFiniteMeasure
  have hfs := hs.mul_fun (hf.comp (contMDiff_pow_apply (Fin.castAdd k 0)))
  refine ((hD.contMDiff_apply _ hfs).comp
    (contMDiff_pow_iff.2 fun _ => contMDiff_id)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hfc fun x hx => ?_)
  refine (hD.apply_congr_nhds hfs contMDiff_const ?_).trans (congrFun hD.map_zero _)
  filter_upwards [((continuous_apply (Fin.castAdd k 0)).tendsto fun _ => x).eventually
    (notMem_tsupport_iff_eventuallyEq.1 hx)] with y hy
  funext α
  simp [show f (y (Fin.castAdd k 0)) = 0 from hy]

/-- The function is additive in the array. -/
theorem diagTranspose_add (hs : IsSmoothKernel s) (ht : IsSmoothKernel t) :
    diagTranspose μ D (s + t) = diagTranspose μ D s + diagTranspose μ D t := by
  have := hμ.isLocallyFiniteMeasure
  obtain ⟨hgs, es⟩ := diagTranspose_spec hμ hD hs
  obtain ⟨hgt, et⟩ := diagTranspose_spec hμ hD ht
  refine diagTranspose_eq hμ (hgs.add hgt) fun f hf hfc => ?_
  have hfp : ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ fun y : Fin (1 + k) → M =>
      f (y (Fin.castAdd k 0)) := hf.comp (contMDiff_pow_apply _)
  simp only [smul_add, Pi.add_apply, mul_add,
    hD.map_add _ _ (hs.mul_fun hfp) (ht.mul_fun hfp)]
  rw [integral_add (integrable_diag_mul_first hμ hD hs hf hfc)
    (integrable_diag_mul_first hμ hD ht hf hfc), es f hf hfc, et f hf hfc]
  exact (integral_add
    ((hf.continuous.mul hgs.continuous).integrable_of_hasCompactSupport hfc.mul_right)
    ((hf.continuous.mul hgt.continuous).integrable_of_hasCompactSupport hfc.mul_right)).symm

/-- **A factor that depends on the first point alone comes out.** -/
theorem diagTranspose_mul_first (hs : IsSmoothKernel s) {h : M → ℝ}
    (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) :
    diagTranspose μ D ((fun y : Fin (1 + k) → M => h (y (Fin.castAdd k 0))) • s) =
      fun x => h x * diagTranspose μ D s x := by
  obtain ⟨hgs, es⟩ := diagTranspose_spec hμ hD hs
  refine diagTranspose_eq hμ (hh.mul hgs) fun f hf hfc => ?_
  rw [smul_smul]
  refine (es (fun x => f x * h x) (hf.mul hh) hfc.mul_right).trans
    (integral_congr_ae (.of_forall fun x => mul_assoc _ _ _))

/-- The function commutes with constants. -/
theorem diagTranspose_smul (c : ℝ) (hs : IsSmoothKernel s) :
    diagTranspose μ D (c • s) = fun x => c * diagTranspose μ D s x :=
  diagTranspose_mul_first hμ hD hs contMDiff_const

/-- **Locality**: where the array vanishes near the point of the diagonal, so does the function. -/
theorem diagTranspose_eq_zero (hs : IsSmoothKernel s) {x : M}
    (h : s =ᶠ[𝓝 fun _ => x] 0) : diagTranspose μ D s x = 0 := by
  obtain ⟨hgs, es⟩ := diagTranspose_spec hμ hD hs
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 h
  have hdiag : Continuous fun (z : M) (_ : Fin (1 + k)) => z :=
    continuous_pi fun _ => continuous_id
  refine eq_zero_of_forall_integral_mul_eq_zero hμ hgs (hWo.preimage hdiag)
    (fun f hf hfc hfW => ?_) hxW
  rw [← es f hf hfc]
  refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
  refine (hD.apply_congr_nhds (hs.mul_fun (hf.comp (contMDiff_pow_apply _))) contMDiff_const
    ?_).trans (congrFun hD.map_zero _)
  by_cases hz : z ∈ tsupport f
  · filter_upwards [hWo.mem_nhds (hfW hz)] with y hy
    funext α
    simp [show s y = 0 from hW hy]
  · filter_upwards [((continuous_apply (Fin.castAdd k 0)).tendsto fun _ => z).eventually
      (notMem_tsupport_iff_eventuallyEq.1 hz)] with y hy
    funext α
    simp [show f (y (Fin.castAdd k 0)) = 0 from hy]

/-- Arrays that agree near a point of the diagonal give the same value there. -/
theorem diagTranspose_congr_nhds (hs : IsSmoothKernel s) (ht : IsSmoothKernel t) {x : M}
    (h : s =ᶠ[𝓝 fun _ => x] t) : diagTranspose μ D s x = diagTranspose μ D t x := by
  have hd : IsSmoothKernel (s + (-1 : ℝ) • t) := hs.add (ht.const_smul _)
  have h0 := diagTranspose_eq_zero hμ hD hd (x := x) (h.mono fun y hy => by simp [hy])
  rw [diagTranspose_add hμ hD hs (ht.const_smul _), diagTranspose_smul hμ hD _ ht,
    Pi.add_apply] at h0
  linarith

/-- **The function has order at most `r`**: it vanishes at a point on a product of `r + 1`
functions that vanish at the point of the diagonal. -/
theorem diagTranspose_prod_smul_eq_zero (hs : IsSmoothKernel s)
    {fs : List ((Fin (1 + k) → M) → ℝ)} (hlen : fs.length = r + 1)
    (hf : ∀ f ∈ fs, ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ f) {x : M}
    (hx : ∀ f ∈ fs, f (fun _ => x) = 0) : diagTranspose μ D (fs.prod • s) x = 0 := by
  suffices key : ∀ fs gs : List ((Fin (1 + k) → M) → ℝ), gs.length + fs.length = r + 1 →
      (∀ g ∈ gs, ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ z, g (fun _ => z) = 0) →
      (∀ f ∈ fs, ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ f ∧ f (fun _ => x) = 0) →
        diagTranspose μ D ((gs.prod * fs.prod) • s) x = 0 by
    simpa using key fs [] (by simpa using hlen) (by simp) fun f h => ⟨hf f h, hx f h⟩
  intro fs
  induction fs with
  | nil =>
    intro gs hlen hgs _
    rw [List.prod_nil, mul_one]
    refine congrFun (diagTranspose_eq hμ (g := 0) contMDiff_const fun f hf _ => ?_) x
    simp only [Pi.zero_apply, mul_zero, integral_zero]
    refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
    rw [smul_comm]
    exact hD.apply_prod_smul_eq_zero (by simpa using hlen) (fun g hg => (hgs g hg).1)
      (fun g hg => (hgs g hg).2 z) (hs.mul_fun (hf.comp (contMDiff_pow_apply _)))
  | cons f fs ih =>
    intro gs hlen hgs hfs
    obtain ⟨hfsm, hfx⟩ := hfs f List.mem_cons_self
    have hfs' := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    -- the part of `f` that depends on the first point, and the part that dies on the diagonal
    let h : M → ℝ := fun z => f fun _ => z
    have hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h :=
      hfsm.comp (contMDiff_pow_iff.2 fun _ => contMDiff_id)
    have hhp : ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ fun y : Fin (1 + k) → M =>
        h (y (Fin.castAdd k 0)) := hh.comp (contMDiff_pow_apply _)
    let f' : (Fin (1 + k) → M) → ℝ := fun y => f y - h (y (Fin.castAdd k 0))
    have hf' : ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ f' :=
      hfsm.sub hhp
    have hgs' : ∀ g ∈ f' :: gs,
        ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ z, g (fun _ => z) = 0 := fun g hg => by
      rcases List.mem_cons.1 hg with rfl | hg
      exacts [⟨hf', fun z => sub_self _⟩, hgs g hg]
    have hp : ∀ {gs fs : List ((Fin (1 + k) → M) → ℝ)},
        (∀ g ∈ gs, ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ g) →
        (∀ g ∈ fs, ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ g) →
          IsSmoothKernel ((gs.prod * fs.prod) • s) :=
      fun h₁ h₂ => hs.mul_fun ((contMDiff_list_prod h₁).mul (contMDiff_list_prod h₂))
    have h1 := hp (fun g hg => (hgs' g hg).1) (fun g hg => (hfs' g hg).1)
    have h2 := hp (fun g hg => (hgs g hg).1) (fun g hg => (hfs' g hg).1)
    have e : (gs.prod * (f :: fs).prod) • s = ((f' :: gs).prod * fs.prod) • s +
        (fun y : Fin (1 + k) → M => h (y (Fin.castAdd k 0))) • (gs.prod * fs.prod) • s := by
      funext y α
      simp only [Pi.add_apply, Pi.smul_apply', Pi.smul_apply, List.prod_cons, Pi.mul_apply,
        smul_eq_mul, f']
      ring
    rw [e, diagTranspose_add hμ hD h1 (h2.mul_fun hhp),
      Pi.add_apply, diagTranspose_mul_first hμ hD h2 hh,
      ih (f' :: gs) (by simpa [add_assoc, add_comm 1] using hlen) hgs' hfs', zero_add]
    exact mul_eq_zero_of_left hfx _

/-- **At each point the function depends smoothly on smooth families of arrays.** -/
theorem contDiff_diagTranspose_family {m : ℕ} {σ : EuclideanSpace ℝ (Fin m) → Kernel E (1 + k)}
    (hσ : ContMDiff ((𝓡 m).prod (powModel n (1 + k)))
      𝓘(ℝ, (Fin (1 + k) → Fin E.size) → ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin m) × (Fin (1 + k) → M) => σ p.1 p.2) (x : M) :
    ContDiff ℝ ∞ fun t => diagTranspose μ D (σ t) x := by
  obtain ⟨e, g, χ, he, hg, -, hχ1, hinv⟩ :=
    exists_pow_coordinates n (M := M) (k := 1 + k) fun _ => x
  obtain ⟨L⟩ : Nonempty ((Fin (1 + k) → EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      (Fin (Module.finrank ℝ (Fin (1 + k) → EuclideanSpace ℝ (Fin n))) → ℝ)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
  generalize Module.finrank ℝ (Fin (1 + k) → EuclideanSpace ℝ (Fin n)) = d at L
  let κ : (Fin (1 + k) → M) → Fin d → ℝ := fun y => L (e y)
  let ρ : (Fin d → ℝ) → Fin (1 + k) → M := fun z => g (L.symm z)
  have hκ : ContMDiff (powModel n (1 + k)) 𝓘(ℝ, Fin d → ℝ) ∞ κ := L.contDiff.contMDiff.comp he
  have hρ : ContMDiff 𝓘(ℝ, Fin d → ℝ) (powModel n (1 + k)) ∞ ρ :=
    hg.comp L.symm.contDiff.contMDiff
  set c := κ fun _ => x
  let Λ : ((Fin d → ℝ) → (Fin (1 + k) → Fin E.size) → ℝ) → ℝ :=
    fun u => diagTranspose μ D (u ∘ κ) x
  have hk : ∀ {u : (Fin d → ℝ) → (Fin (1 + k) → Fin E.size) → ℝ}, ContDiff ℝ ∞ u →
      IsSmoothKernel (u ∘ κ : Kernel E (1 + k)) := fun hu => hu.contMDiff.comp hκ
  have hΛ : IsJetFunctional ℝ r c Λ := by
    refine ⟨fun u v hu hv => ?_, fun a u hu => ?_, fun γ hγ u hu => ?_⟩
    · show diagTranspose μ D (u ∘ κ + v ∘ κ) x = _
      rw [diagTranspose_add hμ hD (hk hu) (hk hv)]
      rfl
    · show diagTranspose μ D (a • (u ∘ κ)) x = _
      rw [diagTranspose_smul hμ hD a (hk hu)]
      rfl
    · let F : Fin d → (Fin (1 + k) → M) → ℝ := fun i y => κ y i - c i
      have hmem : ∀ f ∈ (indexList γ).map F, ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ f ∧
          f (fun _ => x) = 0 := fun f hf => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
        exact ⟨(contMDiff_pi_space.1 hκ i).sub contMDiff_const, sub_self _⟩
      refine Eq.trans (congrArg (fun s => diagTranspose μ D s x) ?_)
        (diagTranspose_prod_smul_eq_zero hμ hD (hk hu)
          (by rw [List.length_map, length_indexList]; exact hγ)
          (fun f hf => (hmem f hf).1) fun f hf => (hmem f hf).2)
      funext y α
      have hp : ((indexList γ).map F).prod y = coordMonomial γ (κ y - c) := by
        rw [Pi.list_prod_apply, List.map_map, coordMonomial, ← prod_map_indexList]
        simp [Function.comp_def, F, Pi.sub_def]
      simp [hp]
  have hσt : ∀ t, IsSmoothKernel (σ t) := fun t =>
    hσ.comp (contMDiff_const.prodMk contMDiff_id)
  have key : ∀ t, diagTranspose μ D (σ t) x = Λ (σ t ∘ ρ) := fun t =>
    diagTranspose_congr_nhds hμ hD (hσt t) (hk (contMDiff_iff_contDiff.1 ((hσt t).comp hρ)))
      (hχ1.mono fun y hy => by
        simp [κ, ρ, hinv y (subset_tsupport _ (by simp [hy] : χ y ≠ 0))])
  simp only [key, fun t => hΛ.apply_eq (contMDiff_iff_contDiff.1 ((hσt t).comp hρ))]
  refine ContDiff.sum fun α _ => (hΛ.coefficient α).toContinuousLinearMap.contDiff.comp ?_
  exact contMDiff_iff_contDiff.1 ((contMDiff_multiPartial_family (IP := 𝓡 m) α
    (Ψ := fun t z => σ t (ρ z)) (hσ.comp (contMDiff_fst.prodMk (hρ.comp contMDiff_snd)))).comp
      (contMDiff_id.prodMk contMDiff_const))

/-- When the integrals over the diagonal are those of a functional, the function sees only the
projection to the fields. -/
theorem diagTranspose_projectKernel {F : Functional E (1 + k)} (hF : IsDistribution F)
    (hFD : ∀ s, IsTestKernel s → F s = ∫ x, D s (fun _ => x) ∂μ) (hs : IsSmoothKernel s) :
    diagTranspose μ D (E.projectKernel s) = diagTranspose μ D s := by
  obtain ⟨hgs, es⟩ := diagTranspose_spec hμ hD hs
  refine diagTranspose_eq hμ hgs fun f hf hfc => ?_
  have hfp : ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ fun y : Fin (1 + k) → M =>
      f (y (Fin.castAdd k 0)) := hf.comp (contMDiff_pow_apply _)
  have hdiag : Continuous fun (z : M) (_ : Fin (1 + k)) => z :=
    continuous_pi fun _ => continuous_id
  obtain ⟨ψ, hψ, hψc, -, hψ1⟩ :=
    exists_pow_cutoff (n := n) (hfc.image hdiag) isOpen_univ (subset_univ _)
  have hcut : ∀ {t : Kernel E (1 + k)}, IsSmoothKernel t →
      ∫ x, D ((fun y : Fin (1 + k) → M => f (y (Fin.castAdd k 0))) • t) (fun _ => x) ∂μ =
        F (ψ • (fun y : Fin (1 + k) → M => f (y (Fin.castAdd k 0))) • t) := fun ht => by
    rw [hFD _ ((ht.mul_fun hfp).isTestKernel_mul_fun hψ hψc)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    refine hD.apply_congr_nhds (ht.mul_fun hfp) ((ht.mul_fun hfp).mul_fun hψ) ?_
    by_cases hx : x ∈ tsupport f
    · filter_upwards [hψ1 _ ⟨x, hx, rfl⟩] with y hy
      simp [hy]
    · filter_upwards [((continuous_apply (Fin.castAdd k 0)).tendsto fun _ => x).eventually
        (notMem_tsupport_iff_eventuallyEq.1 hx)] with y hy
      funext α
      simp [show f (y (Fin.castAdd k 0)) = 0 from hy]
  rw [hcut hs.projectKernel, ← projectKernel_mul_fun, ← projectKernel_mul_fun,
    hF.apply_projectKernel _
      (((hs.mul_fun hfp).isTestKernel_mul_fun hψ hψc).isAdmissible F),
    ← hcut hs, es f hf hfc]

end BVTheory
