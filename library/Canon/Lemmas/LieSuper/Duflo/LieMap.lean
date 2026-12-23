import Canon.Lemmas.LieSuper.Duflo.Evaluation
import Canon.Lemmas.LieSuper.Duflo.ConvBracket
import Canon.Lemmas.KashiwaraVergne.Dynkin

/-!
# Lie series as maps into a Lie superalgebra

Let `s` be a Lie superalgebra with zero bracket, so that `U(s)` is a symmetric algebra, graded
by the degree, and let `g` be a Lie superalgebra on `L`.  A family `φ y : s → g` of even linear
maps gives the maps `lieGen s hs φ y : U(s) → L` of degree one, and a Lie series `Φ` in the
letters `y` has a value `lieMap g s hs φ Φ : U(s) → L` at them: by the theorem of Dynkin, Specht
and Wever the term of degree `d` of `Φ` is `1 / d` times the sum over the words `w` of length
`d` of the coefficient of `w` times the iterated convolution bracket along `w`.

The canonical map `ι : g → U(g)` sends `lieMap g s hs φ Φ` to the value of the series `Φ` in the
convolution algebra of maps `U(s) → U(g)`; no injectivity of `ι` enters.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

variable {k : Type*} [Field k] {W L : Type*} [AddCommGroup W] [Module k W]
  [AddCommGroup L] [Module k L]

section Degree

variable (s : LieSuperalgebraB k W) (hs : s.bracket = 0) {N : Type*} [AddCommGroup N] [Module k N]

/-- A linear map on `U(s)`, for a zero bracket, is supported on the homogeneous component of
degree `d`. -/
def SupportedIn (d : ℕ) (f : UniversalEnveloping s →ₗ[k] N) : Prop :=
  ∀ u, f (degreeComp s hs d u) = f u

variable {s hs}

/-- A map supported in degree `d` kills the components of the other degrees. -/
theorem SupportedIn.apply_degreeComp {d : ℕ} {f : UniversalEnveloping s →ₗ[k] N}
    (hf : SupportedIn s hs d f) (n : ℕ) (u : UniversalEnveloping s) :
    f (degreeComp s hs n u) = if n = d then f u else 0 := by
  rw [← hf (degreeComp s hs n u), degreeComp_degreeComp]
  by_cases h : n = d
  · subst h
    rw [if_pos rfl, if_pos rfl, hf]
  · rw [if_neg (fun h' => h h'.symm), if_neg h, map_zero]

/-- The zero map is supported in every degree. -/
theorem SupportedIn.zero (d : ℕ) : SupportedIn s hs d (0 : UniversalEnveloping s →ₗ[k] N) :=
  fun _ => rfl

/-- A sum of two maps supported in degree `d` is supported in degree `d`. -/
theorem SupportedIn.add {d : ℕ} {f f' : UniversalEnveloping s →ₗ[k] N}
    (hf : SupportedIn s hs d f) (hf' : SupportedIn s hs d f') : SupportedIn s hs d (f + f') :=
  fun u => by rw [LinearMap.add_apply, LinearMap.add_apply, hf u, hf' u]

/-- A scalar multiple of a map supported in degree `d` is supported in degree `d`. -/
theorem SupportedIn.smul {d : ℕ} {f : UniversalEnveloping s →ₗ[k] N}
    (hf : SupportedIn s hs d f) (c : k) : SupportedIn s hs d (c • f) :=
  fun u => by rw [LinearMap.smul_apply, LinearMap.smul_apply, hf u]

/-- A finite sum of maps supported in degree `d` is supported in degree `d`. -/
theorem SupportedIn.sum {d : ℕ} {ι' : Type*} (t : Finset ι')
    {f : ι' → UniversalEnveloping s →ₗ[k] N} (hf : ∀ i ∈ t, SupportedIn s hs d (f i)) :
    SupportedIn s hs d (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using SupportedIn.zero d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A linear map on the module of `s` gives a map on `U(s)` supported in degree one. -/
theorem supportedIn_comp_linearPart (φ : W →ₗ[k] N) :
    SupportedIn s hs 1 (φ ∘ₗ linearPart s hs) := by
  intro u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, linearPart_degreeComp, if_pos rfl]

/-- `byDegree` on a homogeneous component. -/
theorem byDegree_apply_degreeComp_of_supportedIn {f : ℕ → UniversalEnveloping s →ₗ[k] N}
    (hf : ∀ d, SupportedIn s hs d (f d)) (d : ℕ) (u : UniversalEnveloping s) :
    byDegree s hs f (degreeComp s hs d u) = f d u := by
  rw [byDegree_degreeComp, hf d u]

/-- A bilinear pairing of a map supported in degree `a` with one supported in degree `b`, along
the coproduct, is supported in degree `a + b`. -/
theorem SupportedIn.lift_map_comul {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (β : N₁ →ₗ[k] N₂ →ₗ[k] N) {a b : ℕ}
    {f : UniversalEnveloping s →ₗ[k] N₁} {f' : UniversalEnveloping s →ₗ[k] N₂}
    (hf : SupportedIn s hs a f) (hf' : SupportedIn s hs b f') :
    SupportedIn s hs (a + b) (TensorProduct.lift β ∘ₗ TensorProduct.map f f' ∘ₗ comul s) := by
  intro u
  simp only [LinearMap.comp_apply]
  rw [comul_degreeComp, map_sum, map_sum]
  have key : ∀ p ∈ Finset.antidiagonal (a + b),
      ∀ t : UniversalEnveloping s ⊗[k] UniversalEnveloping s,
      TensorProduct.lift β (TensorProduct.map f f'
        (TensorProduct.map (degreeComp s hs p.1) (degreeComp s hs p.2) t)) =
      if p = (a, b) then TensorProduct.lift β (TensorProduct.map f f' t) else 0 := by
    intro p _ t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, hf.apply_degreeComp,
        hf'.apply_degreeComp]
      by_cases h1 : p.1 = a
      · by_cases h2 : p.2 = b
        · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2)]
        · rw [if_neg h2, if_neg (fun h => h2 (congrArg Prod.snd h)), map_zero]
      · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h)), map_zero,
          LinearMap.zero_apply]
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl fun p hp => key p hp (comul s u), Finset.sum_ite_eq']
  have hmem : (a, b) ∈ Finset.antidiagonal (a + b) := Finset.mem_antidiagonal.2 rfl
  exact if_pos hmem

end Degree

section LieMap

variable (g : LieSuperalgebraB k L) (s : LieSuperalgebraB k W) (hs : s.bracket = 0) {Y : Type*}

/-- The map `U(s) → L` of degree one attached to a linear map `φ y` from the module of `s` to
`L`: the projection onto the component of degree one, followed by `φ y`. -/
noncomputable def lieGen (φ : Y → W →ₗ[k] L) (y : Y) : UniversalEnveloping s →ₗ[k] L :=
  φ y ∘ₗ linearPart s hs

/-- The term of degree `d` of the value of a Lie series `Φ` at the maps `lieGen s hs φ y`:
`1 / d` times the sum over the words `w` of length `d` of the coefficient of `w` in `Φ` times
the iterated convolution bracket along `w`. -/
noncomputable def lieTerm [Fintype Y] (φ : Y → W →ₗ[k] L) (Φ : KV.Ass k Y) (d : ℕ) :
    UniversalEnveloping s →ₗ[k] L :=
  (d : k)⁻¹ • ∑ w : Fin d → Y,
    KV.Ass.coeff (List.ofFn w) Φ • brWord g s (lieGen s hs φ) (List.ofFn w)

/-- The value `Φ(φ)` of a Lie series `Φ` in the letters `Y` at a family of maps of degree one
from the symmetric algebra `U(s)` to a Lie superalgebra `g`, computed with the convolution
bracket: the sum over `d` of the terms `lieTerm g s hs φ Φ d`, the `d`-th being applied to the
component of degree `d`. -/
noncomputable def lieMap [Fintype Y] (φ : Y → W →ₗ[k] L) (Φ : KV.Ass k Y) :
    UniversalEnveloping s →ₗ[k] L :=
  byDegree s hs fun d => lieTerm g s hs φ Φ d

variable {g s hs}

/-- The maps of degree one attached to even linear maps are even. -/
theorem lieGen_mem_evenMaps {φ : Y → W →ₗ[k] L}
    (hφ : ∀ (y : Y) (i : ZMod 2) (x : W), x ∈ s.part i → φ y x ∈ g.part i) (y : Y) :
    lieGen s hs φ y ∈ evenMaps g s :=
  fun i _ hc => hφ y i _ (linearPart_mem_part hs hc)

/-- The iterated convolution bracket along a word of length `d ≥ 1` is supported in
degree `d`. -/
theorem supportedIn_brWord (φ : Y → W →ₗ[k] L) (w : List Y) :
    SupportedIn s hs w.length (brWord g s (lieGen s hs φ) w) := by
  cases w with
  | nil => exact SupportedIn.zero _
  | cons y w =>
    induction w using List.reverseRecOn with
    | nil => exact supportedIn_comp_linearPart (φ y)
    | append_singleton w z ih =>
      rw [brWord_append_singleton]
      have h : SupportedIn s hs ((y :: w).length + 1)
          (convBracket g s (brWord g s (lieGen s hs φ) (y :: w)) (lieGen s hs φ z)) :=
        SupportedIn.lift_map_comul g.bracket ih (supportedIn_comp_linearPart (hs := hs) (φ z))
      rw [show (y :: (w ++ [z])).length = (y :: w).length + 1 by simp]
      exact h

/-- The term of degree `d` is supported in degree `d`. -/
theorem supportedIn_lieTerm [Fintype Y] (φ : Y → W →ₗ[k] L) (Φ : KV.Ass k Y) (d : ℕ) :
    SupportedIn s hs d (lieTerm g s hs φ Φ d) := by
  refine SupportedIn.smul (SupportedIn.sum _ fun w _ => SupportedIn.smul ?_ _) _
  have h := supportedIn_brWord (g := g) (hs := hs) φ (List.ofFn w)
  rwa [List.length_ofFn] at h

/-- On the component of degree `d`, the value of a Lie series is its term of degree `d`. -/
theorem lieMap_degreeComp [Fintype Y] (φ : Y → W →ₗ[k] L) (Φ : KV.Ass k Y) (d : ℕ)
    (u : UniversalEnveloping s) :
    lieMap g s hs φ Φ (degreeComp s hs d u) = lieTerm g s hs φ Φ d u :=
  byDegree_apply_degreeComp_of_supportedIn (fun d => supportedIn_lieTerm φ Φ d) d u

/-- The terms of the value of a Lie series at even maps are even. -/
theorem lieTerm_mem_evenMaps [CharZero k] [Fintype Y] {φ : Y → W →ₗ[k] L}
    (hφ : ∀ (y : Y) (i : ZMod 2) (x : W), x ∈ s.part i → φ y x ∈ g.part i) (Φ : KV.Ass k Y)
    (d : ℕ) : lieTerm g s hs φ Φ d ∈ evenMaps g s :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (brWord_mem_evenMaps (lieGen_mem_evenMaps hφ) _))

/-- The value of a Lie series at even maps is even. -/
theorem lieMap_mem_evenMaps [CharZero k] [Fintype Y] {φ : Y → W →ₗ[k] L}
    (hφ : ∀ (y : Y) (i : ZMod 2) (x : W), x ∈ s.part i → φ y x ∈ g.part i) (Φ : KV.Ass k Y) :
    lieMap g s hs φ Φ ∈ evenMaps g s := by
  intro i c hc
  obtain ⟨N, hN⟩ := exists_degreeComp_eq_zero s hs c
  rw [lieMap, byDegree_eq_sum s hs _ c hN]
  exact Submodule.sum_mem _ fun n _ =>
    lieTerm_mem_evenMaps hφ Φ n i _ (degreeComp_mem_part s hs hc n)

/-- **Lie series and the enveloping algebra.**  For a Lie series `Φ` and even maps `φ y`, the
canonical map `ι : g → U(g)` sends the value `lieMap g s hs φ Φ : U(s) → g` to the value of
`Φ` at the maps `ι ∘ φ y` in the convolution algebra of maps `U(s) → U(g)`. -/
theorem ι_comp_lieMap [CharZero k] [Fintype Y] {φ : Y → W →ₗ[k] L}
    (hφ : ∀ (y : Y) (i : ZMod 2) (x : W), x ∈ s.part i → φ y x ∈ g.part i) {Φ : KV.Ass k Y}
    (hΦ : Φ ∈ KV.lie k Y) :
    ι g ∘ₗ lieMap g s hs φ Φ = (ev s hs (fun y => ι g ∘ₗ φ y) Φ).ofConv := by
  have hterm : ∀ d, ι g ∘ₗ lieTerm g s hs φ Φ d =
      (FreeAlgebra.lift k (evGen s hs fun y => ι g ∘ₗ φ y)
        (GradedCompletion.component (FreeAlgebra.gradedPart k Y) d Φ)).ofConv := by
    intro d
    rw [KV.lift_eq_sum_commWord (evGen s hs fun y => ι g ∘ₗ φ y) (KV.mem_lie_iff.1 hΦ d)
      (KV.Ass.component_mem d Φ)]
    have hw : ∀ w : Fin d → Y, ι g ∘ₗ brWord g s (lieGen s hs φ) (List.ofFn w) =
        (KV.commWord (evGen s hs fun y => ι g ∘ₗ φ y) (List.ofFn w)).ofConv :=
      fun w => ι_comp_brWord (lieGen_mem_evenMaps hφ) _
    ext u
    simp only [lieTerm, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum, WithConv.ofConv_smul, WithConv.ofConv_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← LinearMap.comp_apply, hw w, KV.Ass.coeff_eq_repr_component, List.length_ofFn]
  ext u
  have h1 := pieces_symm_apply s hs (pieces s hs (ev s hs (fun y => ι g ∘ₗ φ y) Φ)) u
  rw [AlgEquiv.symm_apply_apply] at h1
  rw [h1, LinearMap.comp_apply, lieMap, ← byDegree_comp_left]
  congr 2
  funext d
  rw [hterm d, component_pieces, piece_ev]

end LieMap

end UniversalEnveloping

end LieSuper
