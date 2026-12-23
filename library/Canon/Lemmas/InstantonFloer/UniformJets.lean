/-
Uniform convergence of all derivatives up to a given order, and the Sobolev norms of orbifold
fields.
-/
import Canon.InstantonFloer.SobolevConnections
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform convergence of jets and Sobolev norms

A family of smooth functions on the coordinate space converges with its jets of order `m` on a
set if it and all its partial derivatives of order at most `m` converge uniformly there.  This
kind of convergence is kept by sums, products and compositions with smooth functions, and lowers
its order by one under a covariant derivative.  So fields supported in a fixed compact set of each
chart whose jets of order `k` tend to zero tend to zero in the Sobolev norm of index `k`.

## Main results

* `InstantonFloer.TendstoJets.mul`, `InstantonFloer.TendstoJets.comp`: closure properties.
* `InstantonFloer.ConeBundle.tendsto_sobolevNormSq_of_tendstoJets`,
  `InstantonFloer.ConeBundle.tendsto_scalarEnergy_of_tendstoJets`: convergence to zero in
  the two norms of the Sobolev gauge distance.
-/

open Matrix Filter MeasureTheory
open scoped ContDiff Topology ENNReal Uniformity

noncomputable section

namespace InstantonFloer

variable {ι : Type*} {l : Filter ι} {K : Set Coord}

/-- The family `F` converges to the `C^m` function `f` uniformly on `K` with all partial
derivatives of order at most `m`. -/
def TendstoJets (l : Filter ι) (K : Set Coord) :
    (m : ℕ) → (ι → Coord → ℝ) → (Coord → ℝ) → Prop
  | 0, F, f => TendstoUniformlyOn F f l K ∧ Continuous f
  | m + 1, F, f => (TendstoUniformlyOn F f l K ∧ ContDiff ℝ (m + 1 : ℕ) f) ∧
      ∀ μ, TendstoJets l K m (fun n => partialDeriv μ (F n)) (partialDeriv μ f)

/-- A partial derivative of a smooth function is smooth. -/
theorem contDiff_partialDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Coord → V} (hf : ContDiff ℝ ∞ f) (μ : Fin 4) : ContDiff ℝ ∞ (partialDeriv μ f) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- A smooth function has a derivative. -/
theorem differentiableAt_of_contDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Coord → V} (hf : ContDiff ℝ ∞ f) (x : Coord) : DifferentiableAt ℝ f x :=
  (hf.differentiable (by simp)).differentiableAt

/-- A function of class `C^(m+1)` has a derivative. -/
theorem differentiableAt_of_succ {m : ℕ} {f : Coord → ℝ} (hf : ContDiff ℝ (m + 1 : ℕ) f)
    (x : Coord) : DifferentiableAt ℝ f x :=
  (hf.differentiable (by exact_mod_cast m.succ_ne_zero)).differentiableAt

namespace TendstoJets

variable {m : ℕ} {F G : ι → Coord → ℝ} {f g : Coord → ℝ}

theorem uniform (h : TendstoJets l K m F f) : TendstoUniformlyOn F f l K ∧ Continuous f := by
  cases m with
  | zero => exact h
  | succ m => exact ⟨h.1.1, h.1.2.continuous⟩

theorem of_succ (h : TendstoJets l K (m + 1) F f) : TendstoJets l K m F f := by
  induction m generalizing F f with
  | zero => exact h.uniform
  | succ m ih =>
    exact ⟨⟨h.1.1, h.1.2.of_le (by exact_mod_cast (m + 1).le_succ)⟩, fun μ => ih (h.2 μ)⟩

theorem mono {m' : ℕ} (h : TendstoJets l K m F f) (hm : m' ≤ m) : TendstoJets l K m' F f := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- A constant family of a smooth function converges with all jets. -/
theorem const {g : Coord → ℝ} (hg : ContDiff ℝ ∞ g) :
    TendstoJets l K m (fun _ => g) g := by
  have h0 : ∀ g : Coord → ℝ, TendstoUniformlyOn (fun _ : ι => g) g l K := fun g _ hu =>
    Eventually.of_forall fun _ x _ => refl_mem_uniformity hu
  induction m generalizing g with
  | zero => exact ⟨h0 g, hg.continuous⟩
  | succ m ih =>
    exact ⟨⟨h0 g, hg.of_le (by exact_mod_cast le_top)⟩, fun μ => ih (contDiff_partialDeriv hg μ)⟩

/-- Uniform convergence under a continuous binary operation. -/
theorem uniform_map₂ (hK : IsCompact K) (Φ : ℝ × ℝ → ℝ) (hΦ : Continuous Φ)
    (hF : TendstoUniformlyOn F f l K ∧ Continuous f)
    (hG : TendstoUniformlyOn G g l K ∧ Continuous g) :
    TendstoUniformlyOn (fun n x => Φ (F n x, G n x)) (fun x => Φ (f x, g x)) l K := by
  intro u hu
  have hL : IsCompact ((fun x => (f x, g x)) '' K) := hK.image (hF.2.prodMk hG.2)
  have hr := hL.uniformContinuousAt_of_continuousAt Φ (fun _ _ => hΦ.continuousAt) hu
  rw [uniformity_prod_eq_prod] at hr
  obtain ⟨a, ha, b, hb, hab⟩ := Filter.mem_prod_iff.1 (Filter.mem_map.1 hr)
  filter_upwards [hF.1 a ha, hG.1 b hb] with n hn hn' x hx
  exact hab (a := ((f x, F n x), (g x, G n x))) ⟨hn x hx, hn' x hx⟩ ⟨x, hx, rfl⟩

theorem congr {F' : ι → Coord → ℝ} {f' : Coord → ℝ} (h : TendstoJets l K m F f)
    (hF : ∀ n x, F' n x = F n x) (hf : ∀ x, f' x = f x) : TendstoJets l K m F' f' := by
  obtain rfl : F' = F := funext fun n => funext (hF n)
  obtain rfl : f' = f := funext hf
  exact h

theorem add (hK : IsCompact K) (hF : TendstoJets l K m F f) (hG : TendstoJets l K m G g)
    (hFs : ∀ n, ContDiff ℝ ∞ (F n)) (hGs : ∀ n, ContDiff ℝ ∞ (G n)) :
    TendstoJets l K m (fun n x => F n x + G n x) fun x => f x + g x := by
  induction m generalizing F G f g with
  | zero =>
    exact ⟨uniform_map₂ hK (fun p => p.1 + p.2) (by fun_prop) hF hG, hF.2.add hG.2⟩
  | succ m ih =>
    refine ⟨⟨uniform_map₂ hK (fun p => p.1 + p.2) (by fun_prop) hF.uniform hG.uniform,
      hF.1.2.add hG.1.2⟩, fun μ => ?_⟩
    refine (ih (hF.2 μ) (hG.2 μ) (fun n => contDiff_partialDeriv (hFs n) μ)
      (fun n => contDiff_partialDeriv (hGs n) μ)).congr (fun n x => ?_) fun x => ?_
    · simp [partialDeriv, fderiv_fun_add (differentiableAt_of_contDiff (hFs n) x)
        (differentiableAt_of_contDiff (hGs n) x)]
    · simp [partialDeriv, fderiv_fun_add (differentiableAt_of_succ hF.1.2 x)
        (differentiableAt_of_succ hG.1.2 x)]

theorem mul (hK : IsCompact K) (hF : TendstoJets l K m F f) (hG : TendstoJets l K m G g)
    (hFs : ∀ n, ContDiff ℝ ∞ (F n)) (hGs : ∀ n, ContDiff ℝ ∞ (G n)) :
    TendstoJets l K m (fun n x => F n x * G n x) fun x => f x * g x := by
  induction m generalizing F G f g with
  | zero =>
    exact ⟨uniform_map₂ hK (fun p => p.1 * p.2) (by fun_prop) hF hG, hF.2.mul hG.2⟩
  | succ m ih =>
    refine ⟨⟨uniform_map₂ hK (fun p => p.1 * p.2) (by fun_prop) hF.uniform hG.uniform,
      hF.1.2.mul hG.1.2⟩, fun μ => ?_⟩
    have hFd := fun n => contDiff_partialDeriv (hFs n) μ
    have hGd := fun n => contDiff_partialDeriv (hGs n) μ
    refine (add hK (ih hF.of_succ (hG.2 μ) hFs hGd) (ih hG.of_succ (hF.2 μ) hGs hFd)
      (fun n => (hFs n).mul (hGd n)) (fun n => (hGs n).mul (hFd n))).congr (fun n x => ?_)
      fun x => ?_
    · have h := (differentiableAt_of_contDiff (hFs n) x).hasFDerivAt.mul
        (differentiableAt_of_contDiff (hGs n) x).hasFDerivAt
      simp [partialDeriv, ← Pi.mul_def, h.fderiv]
    · have h := (differentiableAt_of_succ hF.1.2 x).hasFDerivAt.mul
        (differentiableAt_of_succ hG.1.2 x).hasFDerivAt
      simp [partialDeriv, ← Pi.mul_def, h.fderiv]

theorem sum (hK : IsCompact K) {α : Type*} (s : Finset α) {F : α → ι → Coord → ℝ}
    {f : α → Coord → ℝ} (hF : ∀ a ∈ s, TendstoJets l K m (F a) (f a))
    (hFs : ∀ a ∈ s, ∀ n, ContDiff ℝ ∞ (F a n)) :
    TendstoJets l K m (fun n x => ∑ a ∈ s, F a n x) fun x => ∑ a ∈ s, f a x := by
  induction s using Finset.cons_induction with
  | empty => simpa using const (l := l) (K := K) (m := m) (contDiff_const (c := (0 : ℝ)))
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact add hK (hF a (Finset.mem_cons_self a s))
      (ih (fun b hb => hF b (Finset.mem_cons_of_mem hb))
        fun b hb => hFs b (Finset.mem_cons_of_mem hb))
      (hFs a (Finset.mem_cons_self a s))
      fun n => ContDiff.sum fun b hb => hFs b (Finset.mem_cons_of_mem hb) n

/-- A family tending to zero times a smooth function tends to zero. -/
theorem mul_smooth (hK : IsCompact K) {c : Coord → ℝ} (hc : ContDiff ℝ ∞ c)
    (hF : TendstoJets l K m F 0) (hFs : ∀ n, ContDiff ℝ ∞ (F n)) :
    TendstoJets l K m (fun n x => c x * F n x) 0 :=
  (mul hK (const hc) hF (fun _ => hc) hFs).congr (fun _ _ => rfl) fun x => by simp

/-- A finite sum of families tending to zero tends to zero. -/
theorem sum_zero (hK : IsCompact K) {α : Type*} (s : Finset α) {F : α → ι → Coord → ℝ}
    (hF : ∀ a ∈ s, TendstoJets l K m (F a) 0) (hFs : ∀ a ∈ s, ∀ n, ContDiff ℝ ∞ (F a n)) :
    TendstoJets l K m (fun n x => ∑ a ∈ s, F a n x) 0 :=
  (sum hK s hF hFs).congr (fun _ _ => rfl) fun x => by simp

/-- Composition with a smooth function of one variable. -/
theorem comp (hK : IsCompact K) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hF : TendstoJets l K m F f) (hFs : ∀ n, ContDiff ℝ ∞ (F n)) :
    TendstoJets l K m (fun n x => φ (F n x)) fun x => φ (f x) := by
  induction m generalizing φ with
  | zero =>
    exact ⟨uniform_map₂ (G := F) (g := f) hK (fun p => φ p.1)
      (hφ.continuous.comp continuous_fst) hF hF, hφ.continuous.comp hF.2⟩
  | succ m ih =>
    refine ⟨⟨uniform_map₂ (G := F) (g := f) hK (fun p => φ p.1)
      (hφ.continuous.comp continuous_fst) hF.uniform hF.uniform,
      (hφ.of_le (by exact_mod_cast le_top)).comp hF.1.2⟩, fun μ => ?_⟩
    have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
    have key : ∀ (g : Coord → ℝ) (x : Coord), DifferentiableAt ℝ g x →
        partialDeriv μ (fun y => φ (g y)) x = deriv φ (g x) * partialDeriv μ g x := by
      intro g x hg
      have h : HasFDerivAt (fun y => φ (g y)) (deriv φ (g x) • fderiv ℝ g x) x :=
        ((hφ.differentiable (by simp)).differentiableAt.hasDerivAt).comp_hasFDerivAt x
          hg.hasFDerivAt
      simp [partialDeriv, h.fderiv]
    exact (mul hK (ih hd hF.of_succ) (hF.2 μ) (fun n => hd.comp (hFs n))
      fun n => contDiff_partialDeriv (hFs n) μ).congr
      (fun n x => key _ x (differentiableAt_of_contDiff (hFs n) x))
      fun x => key _ x (differentiableAt_of_succ hF.1.2 x)

/-- Reindexing along a map tending to the filter. -/
theorem comp_tendsto {κ : Type*} {l' : Filter κ} {φ : κ → ι} (hφ : Tendsto φ l' l)
    (h : TendstoJets l K m F f) : TendstoJets l' K m (fun n => F (φ n)) f := by
  induction m generalizing F f with
  | zero => exact ⟨fun u hu => hφ.eventually (h.1 u hu), h.2⟩
  | succ m ih => exact ⟨⟨fun u hu => hφ.eventually (h.1.1 u hu), h.1.2⟩, fun μ => ih (h.2 μ)⟩

/-- The differences of two members of a converging family tend to zero. -/
theorem diff (hK : IsCompact K) (h : TendstoJets l K m F f) (hFs : ∀ n, ContDiff ℝ ∞ (F n)) :
    TendstoJets (l ×ˢ l) K m (fun n x => F n.1 x - F n.2 x) 0 :=
  (add hK (h.comp_tendsto tendsto_fst)
    (mul hK (const (contDiff_const (c := (-1 : ℝ)))) (h.comp_tendsto tendsto_snd)
      (fun _ => contDiff_const) fun n => hFs n.2)
    (fun n => hFs n.1) fun n => contDiff_const.mul (hFs n.2)).congr
    (fun n x => by ring) fun x => by simp

/-- Profiles converging with their derivatives on a set, read at a smooth function with values in
that set, converge with their jets. -/
theorem of_profile (hK : IsCompact K) {v : Coord → ℝ} (hv : ContDiff ℝ ∞ v) {T : Set ℝ}
    (hT : ∀ x ∈ K, v x ∈ T) {H : ι → ℝ → ℝ} {h : ℝ → ℝ} (hHs : ∀ n, ContDiff ℝ ∞ (H n))
    (hh : ContDiff ℝ m h)
    (hH : ∀ j ≤ m, TendstoUniformlyOn (fun n => iteratedDeriv j (H n)) (iteratedDeriv j h) l T) :
    TendstoJets l K m (fun n x => H n (v x)) fun x => h (v x) := by
  induction m generalizing H h with
  | zero =>
    exact ⟨fun u hu => by
      filter_upwards [hH 0 le_rfl u hu] with n hn x hx
      simpa using hn (v x) (hT x hx), hh.continuous.comp hv.continuous⟩
  | succ m ih =>
    refine ⟨⟨fun u hu => ?_, hh.comp (hv.of_le (by exact_mod_cast le_top))⟩, fun μ => ?_⟩
    · filter_upwards [hH 0 (Nat.zero_le _) u hu] with n hn x hx
      simpa using hn (v x) (hT x hx)
    have hd : Differentiable ℝ h := hh.differentiable (by exact_mod_cast m.succ_ne_zero)
    have key : ∀ g : ℝ → ℝ, Differentiable ℝ g → ∀ x,
        partialDeriv μ (fun y => g (v y)) x = deriv g (v x) * partialDeriv μ v x := by
      intro g hg x
      have h : HasFDerivAt (fun y => g (v y)) (deriv g (v x) • fderiv ℝ v x) x :=
        (hg _).hasDerivAt.comp_hasFDerivAt x (differentiableAt_of_contDiff hv x).hasFDerivAt
      simp [partialDeriv, h.fderiv]
    refine (mul hK (ih (H := fun n => deriv (H n)) (h := deriv h) (fun n => (hHs n).deriv') ?_ ?_)
      (const (contDiff_partialDeriv hv μ)) (fun n => (hHs n).deriv'.comp hv)
      fun _ => contDiff_partialDeriv hv μ).congr
      (fun n x => key _ ((hHs n).differentiable (by simp)) x) fun x => key _ hd x
    · exact hh.deriv'
    · intro j hj
      have := hH (j + 1) (by omega)
      simpa only [iteratedDeriv_succ'] using this

end TendstoJets

section CovariantDerivative

variable {G : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A : Coord → Fin 4 → Fin 3 → ℝ}

/-- The entries of the inverse of a smooth nonsingular matrix field are smooth. -/
theorem contDiff_inv_entry (hG : ∀ a b, ContDiff ℝ ∞ fun x => G x a b)
    (hdet : ∀ x, (G x).det ≠ 0) (a b : Fin 4) : ContDiff ℝ ∞ fun x => (G x)⁻¹ a b := by
  have hd : ∀ M : Coord → Matrix (Fin 4) (Fin 4) ℝ, (∀ a b, ContDiff ℝ ∞ fun x => M x a b) →
      ContDiff ℝ ∞ fun x => (M x).det := fun M hM => by
    simp only [det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hM _ _)
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((hd G hG).inv hdet).mul (hd _ fun c d => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact hG c d

theorem contDiff_christoffel (hG : ∀ a b, ContDiff ℝ ∞ fun x => G x a b)
    (hdet : ∀ x, (G x).det ≠ 0) (μ ν ρ : Fin 4) :
    ContDiff ℝ ∞ fun x => christoffel G x μ ν ρ :=
  contDiff_const.mul (ContDiff.sum fun σ _ => (contDiff_inv_entry hG hdet ρ σ).mul
    (((contDiff_partialDeriv (hG ν σ) μ).add (contDiff_partialDeriv (hG μ σ) ν)).sub
      (contDiff_partialDeriv (hG μ ν) σ)))

variable {p m : ℕ}

/-- A partial derivative of a field with values in `ℝ³` is taken by components. -/
theorem partialDeriv_apply {f : Coord → Fin 3 → ℝ} (hf : ∀ s, ContDiff ℝ ∞ fun x => f x s)
    (μ : Fin 4) (x : Coord) (s : Fin 3) :
    partialDeriv μ f x s = partialDeriv μ (fun y => f y s) x := by
  have h : HasFDerivAt f (ContinuousLinearMap.pi fun t => fderiv ℝ (fun y => f y t) x) x :=
    hasFDerivAt_pi.2 fun t => (differentiableAt_of_contDiff (hf t) x).hasFDerivAt
  simp [partialDeriv, h.fderiv]

/-- The fields `a` have smooth components and tend to zero with jets of order `m` on `K`. -/
def JetsToZero (l : Filter ι) (K : Set Coord) (m : ℕ) {p : ℕ} (a : ι → TensorField p) : Prop :=
  ∀ idx s, (∀ n, ContDiff ℝ ∞ fun x => a n x idx s) ∧
    TendstoJets l K m (fun n x => a n x idx s) 0

/-- One covariant derivative lowers the order of convergence of jets to zero by one. -/
theorem JetsToZero.covDeriv (hK : IsCompact K) (hG : ∀ a b, ContDiff ℝ ∞ fun x => G x a b)
    (hdet : ∀ x, (G x).det ≠ 0) (hA : ∀ μ s, ContDiff ℝ ∞ fun x => A x μ s)
    {a : ι → TensorField p} (h : JetsToZero l K (m + 1) a) :
    JetsToZero l K m fun n => InstantonFloer.covDeriv G A (a n) := by
  intro idx s
  have ha := fun n idx' t => (h idx' t).1 n
  have hs := fun idx' t => (h idx' t).2.of_succ
  let D : ι → Coord → ℝ := fun n x => partialDeriv (idx 0) (fun y => a n y (Fin.tail idx) s) x
  let C : ι → Coord → ℝ := fun n x =>
    A x (idx 0) (s + 1) * a n x (Fin.tail idx) (s + 2) +
      (-A x (idx 0) (s + 2)) * a n x (Fin.tail idx) (s + 1)
  let R : ι → Coord → ℝ := fun n x => ∑ t : Fin p, ∑ ρ : Fin 4,
    (-christoffel G x (idx 0) (idx t.succ) ρ) * a n x (Function.update (Fin.tail idx) t ρ) s
  have hΓ := fun (t : Fin p) (ρ : Fin 4) =>
    (contDiff_christoffel hG hdet (idx 0) (idx t.succ) ρ).neg
  have hD : ∀ n, ContDiff ℝ ∞ (D n) := fun n => contDiff_partialDeriv (ha n _ s) _
  have hC : ∀ n, ContDiff ℝ ∞ (C n) := fun n =>
    ((hA _ _).mul (ha n _ _)).add ((hA _ _).neg.mul (ha n _ _))
  have hR : ∀ n, ContDiff ℝ ∞ (R n) := fun n =>
    ContDiff.sum fun t _ => ContDiff.sum fun ρ _ => (hΓ t ρ).mul (ha n _ s)
  have e : (fun n x => InstantonFloer.covDeriv G A (a n) x idx s) =
      fun n x => D n x + C n x + R n x := by
    funext n x
    have hcross : ∀ u v : Fin 3 → ℝ,
        crossProduct u v s = u (s + 1) * v (s + 2) + -u (s + 2) * v (s + 1) := by
      intro u v
      fin_cases s <;> simp [cross_apply] <;> ring
    simp only [InstantonFloer.covDeriv, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, partialDeriv_apply (fun t => ha n _ t), hcross, D, C, R,
      neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  refine ⟨fun n => (congrFun e n) ▸ ((hD n).add (hC n)).add (hR n), e ▸ ?_⟩
  have jD : TendstoJets l K m D 0 :=
    ((h (Fin.tail idx) s).2.2 (idx 0)).congr (fun _ _ => rfl) fun x => by simp [partialDeriv]
  have jC : TendstoJets l K m C 0 :=
    (TendstoJets.add hK (.mul_smooth hK (hA _ _) (hs _ _) fun n => ha n _ _)
      (.mul_smooth hK (hA _ _).neg (hs _ _) fun n => ha n _ _)
      (fun n => (hA _ _).mul (ha n _ _)) fun n => (hA _ _).neg.mul (ha n _ _)).congr
      (fun _ _ => rfl) fun x => by simp
  have jR : TendstoJets l K m R 0 :=
    .sum_zero hK _ (fun t _ => .sum_zero hK _
      (fun ρ _ => .mul_smooth hK (hΓ t ρ) (hs _ s) fun n => ha n _ s)
      fun ρ _ n => (hΓ t ρ).mul (ha n _ s))
      fun t _ n => ContDiff.sum fun ρ _ => (hΓ t ρ).mul (ha n _ s)
  exact (TendstoJets.add hK (TendstoJets.add hK jD jC hD hC) jR (fun n => (hD n).add (hC n))
    hR).congr (fun _ _ => rfl) fun x => by simp

/-- Covariant derivatives of order at most that of the jets tend to zero uniformly on `K`. -/
theorem JetsToZero.iterCovDeriv (hK : IsCompact K) (hG : ∀ a b, ContDiff ℝ ∞ fun x => G x a b)
    (hdet : ∀ x, (G x).det ≠ 0) (hA : ∀ μ s, ContDiff ℝ ∞ fun x => A x μ s)
    {a : ι → TensorField p} (j : ℕ) (h : JetsToZero l K (m + j) a) :
    JetsToZero l K m fun n => InstantonFloer.iterCovDeriv G A (a n) j := by
  induction j generalizing m with
  | zero => exact h
  | succ j ih =>
    exact JetsToZero.covDeriv hK hG hdet hA (ih (m := m + 1) (by rwa [add_assoc, add_comm 1 j]))

/-- The squared lengths of fields tending to zero tend to zero uniformly. -/
theorem JetsToZero.tendsto_lengthSq (hK : IsCompact K)
    (hG : ∀ a b, ContDiff ℝ ∞ fun x => G x a b) (hdet : ∀ x, (G x).det ≠ 0)
    {a : ι → TensorField p} (h : JetsToZero l K 0 a) :
    TendstoUniformlyOn (fun n x => tensorLengthSq (G x) (a n x)) 0 l K := by
  have hc : ∀ idx idx' : Fin p → Fin 4,
      ContDiff ℝ ∞ fun x => ∏ t, (G x)⁻¹ (idx t) (idx' t) :=
    fun idx idx' => contDiff_prod fun t _ => contDiff_inv_entry hG hdet _ _
  have hv : ∀ idx idx' : Fin p → Fin 4, TendstoJets l K 0
      (fun n x => a n x idx ⬝ᵥ a n x idx') 0 := fun idx idx' =>
    TendstoJets.sum_zero hK _ (fun s _ => (TendstoJets.mul hK (h idx s).2 (h idx' s).2
      (h idx s).1 (h idx' s).1).congr (fun _ _ => rfl) fun x => by simp)
      fun s _ n => ((h idx s).1 n).mul ((h idx' s).1 n)
  have hvs : ∀ idx idx' : Fin p → Fin 4, ∀ n,
      ContDiff ℝ ∞ fun x => a n x idx ⬝ᵥ a n x idx' := fun idx idx' n =>
    ContDiff.sum fun s _ => ((h idx s).1 n).mul ((h idx' s).1 n)
  exact (TendstoJets.sum_zero hK _ (fun idx _ => TendstoJets.sum_zero hK _
    (fun idx' _ => TendstoJets.mul_smooth hK (hc idx idx') (hv idx idx') (hvs idx idx'))
    fun idx' _ n => (hc idx idx').mul (hvs idx idx' n))
    fun idx _ n => ContDiff.sum fun idx' _ => (hc idx idx').mul (hvs idx idx' n)).1

/-- A field vanishing on an open set has all covariant derivatives zero there. -/
theorem iterCovDeriv_eq_zero {U : Set Coord} (hU : IsOpen U) {a : TensorField p}
    (ha : ∀ x ∈ U, a x = 0) (j : ℕ) : ∀ x ∈ U, InstantonFloer.iterCovDeriv G A a j x = 0 := by
  induction j with
  | zero => exact ha
  | succ j ih =>
    intro x hx
    funext idx s
    have hz : (fun y => InstantonFloer.iterCovDeriv G A a j y (Fin.tail idx)) =ᶠ[𝓝 x] 0 :=
      Eventually.mono (hU.mem_nhds hx) fun y hy => congrFun (ih y hy) _
    simp [InstantonFloer.iterCovDeriv, InstantonFloer.covDeriv, ih x hx, partialDeriv,
      hz.fderiv_eq]

end CovariantDerivative

namespace ConeBundle

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  (B : ConeBundle X S) {K : B.Index → Set Coord} {p m : ℕ}

/-- The energy integrals of fields supported in a compact set of each chart, with jets tending to
zero, tend to zero, for any smooth connection forms `A`. -/
theorem tendsto_lintegral_lengthSq [Finite B.Index]
    (hG : ∀ i a b, ContDiff ℝ ∞ fun x => B.metric i x a b)
    (hK : ∀ i, IsCompact (K i))
    (hV : @Measure.restrict X (borel X) B.volume Sᶜ (⋃ i, B.coverChart i '' K i) ≠ ⊤)
    (hdet : ∀ i x, (B.metric i x).det ≠ 0)
    {A : B.Index → Coord → Fin 4 → Fin 3 → ℝ} (hA : ∀ i μ s, ContDiff ℝ ∞ fun x => A i x μ s)
    {a : ι → B.Index → TensorField p} (hz : ∀ n i, ∀ x ∉ K i, a n i x = 0)
    (ha : ∀ i, JetsToZero l (K i) m fun n => a n i) {j : ℕ} (hj : j ≤ m) {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun n => @lintegral X (borel X) (@Measure.restrict X (borel X) B.volume Sᶜ)
      fun x => ⨆ (i : B.Index) (r ∈ B.coverDomain i) (_ : B.coverChart i r = x),
        ENNReal.ofReal (tensorLengthSq (B.metric i r)
          (InstantonFloer.iterCovDeriv (B.metric i) (A i) (a n i) j r) / c)) l (𝓝 0) := by
  let _ : MeasurableSpace X := borel X
  set U := ⋃ i, B.coverChart i '' K i
  set M := B.volume.restrict Sᶜ U
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * M ≤ ε := by
    have h : Tendsto (fun t : ℝ => ENNReal.ofReal t * M) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds) (Or.inr hV)
    obtain ⟨δ, h1, h2⟩ := ((h.eventually_le_const hε).and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  have hev := eventually_all.2 fun i => Metric.tendstoUniformlyOn_iff.1
    (JetsToZero.tendsto_lengthSq (hK i) (hG i) (hdet i)
      (JetsToZero.iterCovDeriv (m := 0) (hK i) (hG i) (hdet i) (hA i) j
        (show JetsToZero l (K i) (0 + j) fun n => a n i from
          fun idx s => ⟨(ha i idx s).1, (ha i idx s).2.mono (by omega)⟩))) δ hδ
  filter_upwards [hev] with n hn
  refine le_trans ?_ hδε
  refine le_trans (lintegral_mono fun x => ?_) (lintegral_indicator_const_le U _)
  refine iSup_le fun i => iSup_le fun r => iSup_le fun _ => iSup_le fun hx => ?_
  by_cases hr : r ∈ K i
  · rw [Set.indicator_of_mem (show x ∈ U from Set.mem_iUnion.2 ⟨i, r, hr, hx⟩)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hn i r hr
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at h
    rw [div_le_iff₀ (by linarith)]
    nlinarith [le_abs_self (tensorLengthSq (B.metric i r)
      (InstantonFloer.iterCovDeriv (B.metric i) (A i) (a n i) j r))]
  · have h0 := InstantonFloer.iterCovDeriv_eq_zero (G := B.metric i) (A := A i)
      (hK i).isClosed.isOpen_compl (fun y hy => hz n i y hy) j r hr
    simp [h0, tensorLengthSq]

/-- Fields supported in a compact set of each chart whose jets of order `k` tend to zero tend to
zero in the Sobolev norm of index `k`. -/
theorem tendsto_sobolevNormSq_of_tendstoJets [Finite B.Index]
    (hG : ∀ i a b, ContDiff ℝ ∞ fun x => B.metric i x a b)
    (hK : ∀ i, IsCompact (K i))
    (hV : @Measure.restrict X (borel X) B.volume Sᶜ (⋃ i, B.coverChart i '' K i) ≠ ⊤)
    (hdet : ∀ i x, (B.metric i x).det ≠ 0)
    (hA : ∀ i μ s, ContDiff ℝ ∞ fun x => B.connection i x μ s)
    {a : ι → B.Index → TensorField p} (hz : ∀ n i, ∀ x ∉ K i, a n i x = 0) {k : ℕ}
    (ha : ∀ i, JetsToZero l (K i) k fun n => a n i) :
    Tendsto (fun n => B.sobolevNormSq k (a n)) l (𝓝 0) := by
  rw [show (0 : ℝ≥0∞) = ∑ _j ∈ Finset.range (k + 1), 0 by simp]
  refine tendsto_finsetSum _ fun j hj => ?_
  exact B.tendsto_lintegral_lengthSq hG hK hV hdet hA hz ha
    (Finset.mem_range_succ_iff.1 hj) (c := p.factorial)
    (Nat.one_le_cast.2 p.factorial_pos)

/-- Functions supported in a compact set of each chart whose jets of order `k` tend to zero have
energies tending to zero. -/
theorem tendsto_scalarEnergy_of_tendstoJets [Finite B.Index]
    (hG : ∀ i a b, ContDiff ℝ ∞ fun x => B.metric i x a b)
    (hK : ∀ i, IsCompact (K i))
    (hV : @Measure.restrict X (borel X) B.volume Sᶜ (⋃ i, B.coverChart i '' K i) ≠ ⊤)
    (hdet : ∀ i x, (B.metric i x).det ≠ 0)
    {f : ι → B.Index → Coord → ℝ} (hz : ∀ n i, ∀ x ∉ K i, f n i x = 0) {k : ℕ}
    (hs : ∀ n i, ContDiff ℝ ∞ (f n i))
    (hf : ∀ i, TendstoJets l (K i) k (fun n => f n i) 0) :
    Tendsto (fun n => ∑ j ∈ Finset.range (k + 1), @lintegral X (borel X)
      (@Measure.restrict X (borel X) B.volume Sᶜ)
      (B.scalarEnergyDensity j (f n))) l (𝓝 0) := by
  rw [show (0 : ℝ≥0∞) = ∑ _j ∈ Finset.range (k + 1), 0 by simp]
  refine tendsto_finsetSum _ fun j hj => ?_
  have ha : ∀ i, JetsToZero l (K i) k
      fun n (y : Coord) (_ : Fin 0 → Fin 4) => ![f n i y, 0, 0] := by
    intro i idx s
    fin_cases s
    · exact ⟨fun n => hs n i, hf i⟩
    · exact ⟨fun _ => contDiff_const, TendstoJets.const (g := fun _ => (0 : ℝ)) contDiff_const⟩
    · exact ⟨fun _ => contDiff_const, TendstoJets.const (g := fun _ => (0 : ℝ)) contDiff_const⟩
  have h := B.tendsto_lintegral_lengthSq hG hK hV hdet (A := fun _ => 0)
    (fun _ _ _ => contDiff_const)
    (a := fun n i (y : Coord) (_ : Fin 0 → Fin 4) => ![f n i y, 0, 0])
    (fun n i x hx => by funext _ s; fin_cases s <;> simp [hz n i x hx]) ha
    (Finset.mem_range_succ_iff.1 hj) le_rfl
  simp only [div_one] at h
  exact h

end ConeBundle

end InstantonFloer
