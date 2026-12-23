import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalHom
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Convergence of smooth functions

Complex valued smooth functions on an open set of `ℝ^p` converge if all iterated partial derivatives
converge uniformly on compact sets.  Products and composites with smooth maps are continuous for
this convergence, which is local and complete.

## Main definitions

* `FurtherTheory.TendstoSmooth`: the convergence.

## Main results

* `FurtherTheory.TendstoSmooth.mul`, `FurtherTheory.TendstoSmooth.comp`.
* `FurtherTheory.TendstoSmooth.of_local`: it is local.
* `FurtherTheory.exists_tendstoSmooth`: it is complete.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology Uniformity

noncomputable section

namespace FurtherTheory

variable {p m : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))} {I : Opens (EuclideanSpace ℝ (Fin m))}

instance : LocallyCompactSpace V := V.2.locallyCompactSpace

/-- A smooth function as a continuous function. -/
def toContinuousMap : smoothFunctions V →ₐ[ℂ] C(V, ℂ) where
  toFun f := ⟨f.1, f.2.continuous⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem derivative_append_singleton (w : List (Fin p)) (i : Fin p) (f : smoothFunctions V) :
    derivative (w ++ [i]) f = derivative w (partialDeriv i f) := by
  rw [derivative_append, derivative_singleton]
  rfl

theorem derivative_cons (i : Fin p) (w : List (Fin p)) (f : smoothFunctions V) :
    derivative (i :: w) f = partialDeriv i (derivative w f) := by
  rw [← List.singleton_append, derivative_append, derivative_singleton]
  rfl

section Chain

variable (b : I → V) (hb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
  𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ fun y => (b y).1)

/-- The chain rule. -/
theorem partialDeriv_compSmooth (i : Fin m) (f : smoothFunctions V) :
    partialDeriv i (compSmooth b hb f) = ∑ j,
      partialDeriv i (compSmooth b hb (coordinate j)) * compSmooth b hb (partialDeriv j f) := by
  classical
  refine Subtype.ext (funext fun y => ?_)
  let B : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p) := fun z =>
    if h : z ∈ I then (b ⟨z, h⟩).1 else 0
  have hB : ∀ z : I, B z = (b z).1 := fun z => dif_pos z.2
  have hd : DifferentiableAt ℝ B y := by
    have h := hb y
    rw [show (fun z => (b z).1) = fun z : I => B z from funext fun z => (hB z).symm] at h
    exact (contMDiffAt_subtype_iff.1 h).contDiffAt.differentiableAt (by simp)
  have key : ∀ g : smoothFunctions V, fderiv ℝ (extendZero (compSmooth b hb g).1) y =
      (fderiv ℝ (extendZero g.1) (b y)).comp (fderiv ℝ B y) := fun g => by
    have e : extendZero (compSmooth b hb g).1 =ᶠ[𝓝 y.1] extendZero g.1 ∘ B := by
      filter_upwards [I.2.mem_nhds y.2] with z hz
      rw [show z = (⟨z, hz⟩ : I).1 from rfl, extendZero_apply, Function.comp_apply, hB,
        extendZero_apply]
      rfl
    rw [e.fderiv_eq, fderiv_comp _ (by rw [hB]; exact differentiableAt_extendZero g (b y)) hd, hB]
  have hj : ∀ j, fderiv ℝ (extendZero (compSmooth b hb (coordinate j)).1) y
      (EuclideanSpace.single i 1) = ((fderiv ℝ B y (EuclideanSpace.single i 1) j : ℝ) : ℂ) :=
    fun j => by
    rw [key, show (coordinate j : smoothFunctions V).1 = fun y : V => ((y.1 j : ℝ) : ℂ) from rfl,
      (extendZero_eventuallyEq (fun y => ((y j : ℝ) : ℂ)) (b y)).fderiv_eq, show
      (fun y : EuclideanSpace ℝ (Fin p) => ((y j : ℝ) : ℂ)) = Complex.ofRealCLM.comp
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ) from rfl,
      ContinuousLinearMap.fderiv]
    rfl
  change fderiv ℝ (extendZero (compSmooth b hb f).1) y (EuclideanSpace.single i 1) = _
  rw [key, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  have hs : fderiv ℝ B y (EuclideanSpace.single i 1) =
      ∑ j, fderiv ℝ B y (EuclideanSpace.single i 1) j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  rw [ContinuousLinearMap.comp_apply, hs, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Complex.real_smul, ← hj]
  rfl

end Chain

variable {X : Type*} {l : Filter X}

/-- Convergence of smooth functions: all iterated partial derivatives converge uniformly on compact
sets. -/
def TendstoSmooth (F : X → smoothFunctions V) (l : Filter X) (f : smoothFunctions V) : Prop :=
  ∀ w, Tendsto (fun x => toContinuousMap (derivative w (F x))) l
    (𝓝 (toContinuousMap (derivative w f)))

variable {F G : X → smoothFunctions V} {f g : smoothFunctions V}

namespace TendstoSmooth

theorem const : TendstoSmooth (fun _ : X => f) l f := fun _ => tendsto_const_nhds

theorem add (hF : TendstoSmooth F l f) (hG : TendstoSmooth G l g) :
    TendstoSmooth (fun x => F x + G x) l (f + g) := fun w => by
  simpa only [map_add] using (hF w).add (hG w)

theorem sum {ι : Type*} {s : Finset ι} {F : ι → X → smoothFunctions V} {f : ι → smoothFunctions V}
    (h : ∀ i ∈ s, TendstoSmooth (F i) l (f i)) :
    TendstoSmooth (fun x => ∑ i ∈ s, F i x) l (∑ i ∈ s, f i) := fun w => by
  simpa only [map_sum] using tendsto_finsetSum s fun i hi => h i hi w

theorem map_derivative (hF : TendstoSmooth F l f) (w : List (Fin p)) :
    TendstoSmooth (fun x => derivative w (F x)) l (derivative w f) := fun w' => by
  simpa only [derivative_append, Module.End.mul_apply] using hF (w' ++ w)

theorem map_partialDeriv (hF : TendstoSmooth F l f) (i : Fin p) :
    TendstoSmooth (fun x => partialDeriv i (F x)) l (partialDeriv i f) := by
  simpa only [derivative_singleton] using hF.map_derivative [i]

theorem mul (hF : TendstoSmooth F l f) (hG : TendstoSmooth G l g) :
    TendstoSmooth (fun x => F x * G x) l (f * g) := fun w => by
  induction w using List.reverseRecOn generalizing F G f g with
  | nil => exact ((hF []).mul (hG []) :)
  | append_singleton w i ih =>
    simp only [derivative_append_singleton, partialDeriv_mul, map_add]
    exact (ih (hF.map_partialDeriv i) hG).add (ih hF (hG.map_partialDeriv i))

theorem comp (hF : TendstoSmooth F l f) (b : I → V) (hb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
    𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ fun y => (b y).1) :
    TendstoSmooth (fun x => compSmooth b hb (F x)) l (compSmooth b hb f) := by
  suffices h : ∀ w (c : smoothFunctions I) {F : X → smoothFunctions V} {f : smoothFunctions V},
      TendstoSmooth F l f → Tendsto
        (fun x => toContinuousMap (derivative w (c * compSmooth b hb (F x)))) l
          (𝓝 (toContinuousMap (derivative w (c * compSmooth b hb f)))) from fun w => by
    simpa only [one_mul] using h w 1 hF
  intro w
  have hb' : Continuous b := continuous_induced_rng.2 hb.continuous
  induction w using List.reverseRecOn with
  | nil =>
    intro c F f hF
    have h : Tendsto (fun x => toContinuousMap (compSmooth b hb (F x))) l
        (𝓝 (toContinuousMap (compSmooth b hb f))) :=
      ((ContinuousMap.continuous_precomp (⟨b, hb'⟩ : C(I, V))).tendsto (toContinuousMap f)).comp
        (hF [])
    exact ((tendsto_const_nhds (x := toContinuousMap c)).mul h :)
  | append_singleton w i ih =>
    intro c F f hF
    have e : ∀ f, derivative (w ++ [i]) (c * compSmooth b hb f) =
        derivative w (partialDeriv i c * compSmooth b hb f) + ∑ j, derivative w
          (c * partialDeriv i (compSmooth b hb (coordinate j)) *
            compSmooth b hb (partialDeriv j f)) := fun f => by
      rw [derivative_append_singleton, partialDeriv_mul, partialDeriv_compSmooth, map_add,
        Finset.mul_sum, map_sum]
      simp only [mul_assoc]
    simp only [e, map_add, map_sum]
    exact (ih _ hF).add (tendsto_finsetSum _ fun j _ => ih _ (hF.map_partialDeriv j))

end TendstoSmooth

/-- The restriction of smooth functions to a smaller open set. -/
def restrictSmooth {W : Opens (EuclideanSpace ℝ (Fin p))} (h : W ≤ V) :
    smoothFunctions V →ₐ[ℂ] smoothFunctions W :=
  compSmooth (inclusion h) contMDiff_subtype_val

theorem derivative_restrictSmooth {W : Opens (EuclideanSpace ℝ (Fin p))} (h : W ≤ V)
    (w : List (Fin p)) (f : smoothFunctions V) :
    derivative w (restrictSmooth h f) = restrictSmooth h (derivative w f) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [derivative_cons, derivative_cons, ih]
    refine Subtype.ext (funext fun y => ?_)
    have e : extendZero (restrictSmooth h (derivative w f)).1 =ᶠ[𝓝 y.1]
        extendZero (derivative w f).1 := by
      filter_upwards [W.2.mem_nhds y.2] with z hz
      exact (extendZero_apply _ ⟨z, hz⟩).trans (extendZero_apply (derivative w f).1 ⟨z, h hz⟩).symm
    exact congrArg (fun L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
      e.fderiv_eq

/-- Convergence of smooth functions is local. -/
theorem TendstoSmooth.of_local (h : ∀ y : V, ∃ (W : Opens (EuclideanSpace ℝ (Fin p))) (hW : W ≤ V),
    y.1 ∈ W ∧ TendstoSmooth (fun x => restrictSmooth hW (F x)) l (restrictSmooth hW f)) :
    TendstoSmooth F l f := fun w => by
  refine ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 fun u hu y => ?_
  obtain ⟨W, hW, hy, hF⟩ := h y
  obtain ⟨t, ht, H⟩ := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 (hF w) u hu ⟨y, hy⟩
  refine ⟨inclusion hW '' t, (W.2.isOpenMap_inclusion hW).image_mem_nhds ht, ?_⟩
  filter_upwards [H] with x hx
  rintro _ ⟨z, hz, rfl⟩
  have := hx z hz
  simp only [derivative_restrictSmooth] at this
  exact this

/-- The linear forms `c • dxᵢ`. -/
def smulCoord (i : Fin p) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin p) →L[ℝ] ℂ :=
  ContinuousLinearMap.smulRightL ℝ _ _ (EuclideanSpace.proj i)

theorem hasFDerivAt_extendZero (f : smoothFunctions V) (z : V) :
    HasFDerivAt (extendZero f.1) (∑ i, smulCoord i ((partialDeriv i f).1 z)) z.1 := by
  refine (differentiableAt_extendZero f z).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, sum_apply]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

/-- Convergence of smooth functions is complete. -/
theorem exists_tendstoSmooth [l.NeBot] {c : List (Fin p) → C(V, ℂ)}
    (h : ∀ w, Tendsto (fun x => toContinuousMap (derivative w (F x))) l (𝓝 (c w))) :
    ∃ f, ∀ w, toContinuousMap (derivative w f) = c w := by
  have hd : ∀ w, ∀ z ∈ V, HasFDerivAt (extendZero (c w))
      (∑ i, smulCoord i (extendZero (c (i :: w)) z)) z := by
    intro w z hz
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn V.2 (l := l)
      (f := fun x => extendZero (derivative w (F x)).1)
      (f' := fun x z => ∑ i, smulCoord i (extendZero (derivative (i :: w) (F x)).1 z))
      (g' := fun z => ∑ i, smulCoord i (extendZero (c (i :: w)) z)) ?_ (fun x z hz => ?_)
      (fun z hz => ?_) hz
    · have := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 (tendsto_finsetSum Finset.univ
        fun i _ => ((ContinuousMap.continuous_postcomp
          ⟨smulCoord i, (smulCoord i).continuous⟩).tendsto _).comp (h (i :: w)))
      have hs : ∀ g : Fin p → C(V, ℂ), ⇑(∑ i, (ContinuousMap.mk (smulCoord i)
          (smulCoord i).continuous).comp (g i)) = fun z => ∑ i, smulCoord i (g i z) :=
        fun g => funext fun z => by simp
      rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
      simp only [Function.comp_def, hs] at this
      simp only [Function.comp_def, extendZero_apply]
      exact this
    · lift z to V using hz
      simpa only [extendZero_apply, derivative_cons] using
        hasFDerivAt_extendZero (derivative w (F x)) z
    · lift z to V using hz
      simp only [extendZero_apply]
      exact ((continuous_eval_const z).tendsto _).comp (h w)
  have hc : ∀ (n : ℕ) w, ContDiffOn ℝ n (extendZero (c w)) V := fun n => by
    induction n with
    | zero =>
      refine fun w => contDiffOn_zero.2 fun z hz => ?_
      exact ((hd w z hz).continuousAt).continuousWithinAt
    | succ n ih =>
      refine fun w => (contDiffOn_succ_iff_fderiv_of_isOpen (n := (n : WithTop ℕ∞)) V.2).2
        ⟨fun z hz => (hd w z hz).differentiableAt.differentiableWithinAt,
          fun h => absurd h (by simp), ?_⟩
      refine (ContDiffOn.sum fun i _ => (smulCoord i).contDiff.comp_contDiffOn (ih (i :: w))).congr
        fun z hz => (hd w z hz).fderiv
  refine ⟨⟨fun z => extendZero (c []) z, mem_smoothFunctions fun z hz => contDiffAt_infty.2 fun n =>
    (hc n []).contDiffAt (V.2.mem_nhds hz)⟩, fun w => ?_⟩
  induction w with
  | nil => exact ContinuousMap.ext fun z => extendZero_apply _ z
  | cons i w ih =>
    refine ContinuousMap.ext fun z => ?_
    rw [derivative_cons]
    change fderiv ℝ (extendZero (toContinuousMap (derivative w _))) z.1
      (EuclideanSpace.single i 1) = _
    rw [ih, (hd w z z.2).fderiv, sum_apply, Finset.sum_eq_single i]
    · simp [smulCoord, extendZero_apply]
    · exact fun j _ hj => by simp [smulCoord, hj]
    · simp

/-- The values of the derivatives on coordinate vectors are the iterated partial derivatives. -/
theorem iteratedFDeriv_extendZero (f : smoothFunctions V) {k : ℕ} (w : Fin k → Fin p) (z : V) :
    iteratedFDeriv ℝ k (extendZero f.1) z (fun j => EuclideanSpace.single (w j) 1) =
      (derivative (List.ofFn w) f).1 z := by
  induction k generalizing z with
  | zero =>
    rw [iteratedFDeriv_zero_apply, extendZero_apply]
    rfl
  | succ k ih =>
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin p)) ℂ
      fun j => EuclideanSpace.single (w j.succ) 1
    have e : extendZero (derivative (List.ofFn fun j => w j.succ) f).1 =ᶠ[𝓝 z.1]
        L ∘ iteratedFDeriv ℝ k (extendZero f.1) := by
      filter_upwards [V.2.mem_nhds z.2] with y hy
      exact (extendZero_apply _ ⟨y, hy⟩).trans (ih (fun j => w j.succ) ⟨y, hy⟩).symm
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (extendZero f.1)) z :=
      (contDiffAt_extendZero f z).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top k)
    rw [iteratedFDeriv_succ_apply_left, List.ofFn_succ, derivative_cons]
    change _ = fderiv ℝ (extendZero (derivative _ f).1) z (EuclideanSpace.single (w 0) 1)
    rw [e.fderiv_eq, fderiv_comp _ L.differentiableAt hd, L.fderiv]
    rfl

variable {q n : ℕ}

/-- The coefficient of a product of odd generators, as a smooth function. -/
abbrev coeffFunction (s : Finset (Fin q)) : grassmannFunctions p q V →ₗ[ℂ] smoothFunctions V :=
  applyForm ((grassmannBasis q).coord s)

theorem eq_sum_coeffFunction (g : grassmannFunctions p q V) :
    g = ∑ s, ofSmooth q (coeffFunction s g) * ofGrassmann V (grassmannBasis q s) :=
  Subtype.ext (funext fun z => by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    conv_lhs => rw [← (grassmannBasis q).sum_repr (g.1 z)]
    exact Finset.sum_congr rfl fun s _ => Algebra.smul_def _ _)

theorem coeffFunction_mul (g h : grassmannFunctions p q V) (s : Finset (Fin q)) :
    coeffFunction s (g * h) = ∑ v, ∑ w,
      (coeffFunction v g * coeffFunction w h) * algebraMap ℂ _
        ((grassmannBasis q).repr (grassmannBasis q v * grassmannBasis q w) s) := by
  refine Subtype.ext (funext fun z => ?_)
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  change (grassmannBasis q).repr (g.1 z * h.1 z) s = _
  conv_lhs => rw [← (grassmannBasis q).sum_repr (g.1 z), ← (grassmannBasis q).sum_repr (h.1 z)]
  simp only [Finset.sum_mul_sum, map_sum, Finsupp.finsetSum_apply, smul_mul_smul_comm, map_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

/-- Convergence of functions on a superdomain: all coefficients converge. -/
def TendstoGrassmann (G : X → grassmannFunctions p q V) (l : Filter X)
    (g : grassmannFunctions p q V) : Prop :=
  ∀ s, TendstoSmooth (fun x => coeffFunction s (G x)) l (coeffFunction s g)

namespace TendstoGrassmann

variable {G H : X → grassmannFunctions p q V} {g h : grassmannFunctions p q V}

theorem const : TendstoGrassmann (fun _ : X => g) l g := fun _ => .const

theorem add (hG : TendstoGrassmann G l g) (hH : TendstoGrassmann H l h) :
    TendstoGrassmann (fun x => G x + H x) l (g + h) := fun s => by
  simpa only [map_add] using (hG s).add (hH s)

theorem sum {ι : Type*} {s : Finset ι} {G : ι → X → grassmannFunctions p q V}
    {g : ι → grassmannFunctions p q V} (h : ∀ i ∈ s, TendstoGrassmann (G i) l (g i)) :
    TendstoGrassmann (fun x => ∑ i ∈ s, G i x) l (∑ i ∈ s, g i) := fun v => by
  simpa only [map_sum] using TendstoSmooth.sum fun i hi => h i hi v

theorem mul (hG : TendstoGrassmann G l g) (hH : TendstoGrassmann H l h) :
    TendstoGrassmann (fun x => G x * H x) l (g * h) := fun s => by
  simp only [coeffFunction_mul]
  exact .sum fun v _ => .sum fun w _ => ((hG v).mul (hH w)).mul .const

theorem ofSmooth {F : X → smoothFunctions V} {f : smoothFunctions V} (hF : TendstoSmooth F l f) :
    TendstoGrassmann (fun x => ofSmooth q (F x)) l (FurtherTheory.ofSmooth q f) := fun s => by
  have h : ∀ f : smoothFunctions V, coeffFunction s (FurtherTheory.ofSmooth q f) =
      f * algebraMap ℂ _ ((grassmannBasis q).repr 1 s) := fun f => Subtype.ext (funext fun z => by
    change (grassmannBasis q).repr (algebraMap ℂ _ (f.1 z)) s = f.1 z * _
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    rfl)
  simp only [h]
  exact hF.mul .const

theorem of_mem_span {b : I → V} {hb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ fun y => (b y).1}
    {L : smoothFunctions V →ₗ[ℂ] grassmannFunctions m n I}
    (hL : L ∈ Submodule.span (grassmannFunctions m n I) (Set.range fun w =>
      ((FurtherTheory.ofSmooth n).comp (compSmooth b hb)).toLinearMap ∘ₗ derivative w))
    {F : X → smoothFunctions V} {f : smoothFunctions V} (hF : TendstoSmooth F l f) :
    TendstoGrassmann (fun x => L (F x)) l (L f) := by
  induction hL using Submodule.span_induction with
  | mem L hL =>
    obtain ⟨w, rfl⟩ := hL
    exact .ofSmooth ((hF.map_derivative w).comp b hb)
  | zero => exact .const
  | add L L' _ _ h h' => exact h.add h'
  | smul c L _ h => exact .mul .const h

theorem map (hG : TendstoGrassmann G l g) {b : I → V} {hb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ fun y => (b y).1}
    {Ψ : grassmannFunctions p q V →ₐ[ℂ] grassmannFunctions m n I}
    (hΨ : Ψ.toLinearMap ∘ₗ (FurtherTheory.ofSmooth q).toLinearMap ∈
      Submodule.span (grassmannFunctions m n I) (Set.range fun w =>
        ((FurtherTheory.ofSmooth n).comp (compSmooth b hb)).toLinearMap ∘ₗ derivative w)) :
    TendstoGrassmann (fun x => Ψ (G x)) l (Ψ g) := by
  have h : ∀ g, Ψ g = ∑ s, Ψ (FurtherTheory.ofSmooth q (coeffFunction s g)) *
      Ψ (ofGrassmann V (grassmannBasis q s)) := fun g => by
    conv_lhs => rw [eq_sum_coeffFunction g]
    simp only [map_sum, map_mul]
  rw [h g, funext fun x => h (G x)]
  exact .sum fun s _ => .mul (of_mem_span hΨ (hG s)) .const

end TendstoGrassmann

end FurtherTheory

end
