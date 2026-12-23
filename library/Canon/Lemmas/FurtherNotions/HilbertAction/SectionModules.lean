/-
The module of the sections of all degrees of a sheaf on the spaces of flags of ideals.
-/
import Canon.Lemmas.LinearAlgebra.InternalSum
import Canon.Lemmas.FurtherNotions.HilbertAction.QuasiCoherent

/-!
# The module of the sections of all degrees

The sections of all degrees of a quasi-coherent sheaf over a chart are a module over the ring of
functions.

## Main definitions and results

* `Supplements.HilbertKTheory.Sections hF A`: the module.
* `Supplements.HilbertKTheory.Sections.map`: the restriction to smaller charts.
-/

noncomputable section

open CategoryTheory DirectSum

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {F : Site s ⥤ ModuleCat.{0} ℂ} {A B C : Site s}

/-- Multiplication with a homogeneous function. -/
def raise (A : Site s) {v : ℤ × ℤ} (f : piece A.chart v) (w : ℤ × ℤ) : A.up w ⟶ A.up (w + v) :=
  ⟨f.1, subset_refl _, v, (add_assoc _ _ _).symm, f.2⟩

/-- An invertible function divides one that raises the degree. -/
theorem InvertibleOn.exists_raise {w : ℤ × ℤ} {A' : Site s} {k : A.up w ⟶ A'}
    (h : InvertibleOn k (B.up w)) (hB : A.chart ⊆ B.chart) :
    ∃ (v : ℤ × ℤ) (u : piece A.chart v) (j : A' ⟶ A.up (w + v)),
      k ≫ j = raise A u w ∧ IsUnit (res hB u.1) := by
  obtain ⟨v, u, hu, j, hj, hunit⟩ := h.exists_mulHom hB
  refine ⟨v, ⟨u, hu⟩, j ≫ restrict (B := A.up (w + v)) (subset_refl A.chart) (add_assoc _ _ _), ?_,
    hunit⟩
  rw [← Category.assoc, hj]
  exact hom_ext ((mul_one _).trans (res_self _ u))

/-- The components of a restricted function. -/
theorem decompose_res {M M' : Finset (Finset (ℕ × ℕ))} (h : M ⊆ M') (f : Functions M) (w : ℤ × ℤ) :
    (DirectSum.decompose (piece M') (res h f) w : Functions M') =
      res h (DirectSum.decompose (piece M) f w) :=
  DirectSum.coe_decompose_map (piece M) (piece M') Function.injective_id
    (fun _ _ => res_mem_piece h) f rfl

/-- The sections of all degrees over a chart. -/
def Sections (_ : IsQuasiCoherent F) (A : Site s) : Type := ⨁ w : ℤ × ℤ, F.obj (A.up w)

namespace Sections

variable (hF : IsQuasiCoherent F)

instance : AddCommGroup (Sections hF A) :=
  inferInstanceAs (AddCommGroup (⨁ w : ℤ × ℤ, F.obj (A.up w)))

instance : Module ℂ (Sections hF A) :=
  inferInstanceAs (Module ℂ (⨁ w : ℤ × ℤ, F.obj (A.up w)))

/-- The sections of one degree. -/
def of (A : Site s) (w : ℤ × ℤ) : F.obj (A.up w) →ₗ[ℂ] Sections hF A :=
  DirectSum.lof ℂ _ (fun w => F.obj (A.up w)) w

theorem of_map_congr {w w' : ℤ × ℤ} (e : w = w') {f : B ⟶ A.up w} {f' : B ⟶ A.up w'}
    (h : Hom.fn f = Hom.fn f') (x : F.obj B) : of hF A w (F.map f x) = of hF A w' (F.map f' x) := by
  subst e
  rw [hom_ext h]

section

variable {hF} {N : Type*} [AddCommGroup N] [Module ℂ N]

theorem linearMap_ext {φ ψ : Sections hF A →ₗ[ℂ] N}
    (h : ∀ w x, φ (of hF A w x) = ψ (of hF A w x)) : φ = ψ :=
  DirectSum.linearMap_ext ℂ fun w => LinearMap.ext (h w)

variable (hF) in
/-- Linear maps on the sections of each degree. -/
def desc (φ : ∀ w, F.obj (A.up w) →ₗ[ℂ] N) : Sections hF A →ₗ[ℂ] N :=
  DirectSum.toModule ℂ _ _ φ

@[simp]
theorem desc_of (φ : ∀ w, F.obj (A.up w) →ₗ[ℂ] N) (w : ℤ × ℤ) (x : F.obj (A.up w)) :
    desc hF φ (of hF A w x) = φ w x :=
  DirectSum.toModule_lof (M := fun w => F.obj (A.up w)) (φ := φ) ℂ w x

end

/-- Multiplication with the functions of one degree. -/
def act (A : Site s) (v : ℤ × ℤ) : piece A.chart v →ₗ[ℂ] Module.End ℂ (Sections hF A) where
  toFun f := desc hF fun w => of hF A (w + v) ∘ₗ (F.map (raise A f w)).hom
  map_add' f g := linearMap_ext fun w x => by
    rw [LinearMap.add_apply, desc_of, desc_of, desc_of]
    exact (congrArg (of hF A (w + v)) (hF.isLinear.map_add (f := raise A f w) (g := raise A g w)
      (h := raise A (f + g) w) rfl x)).trans (map_add _ _ _)
  map_smul' c f := linearMap_ext fun w x => by
    rw [LinearMap.smul_apply, desc_of, desc_of]
    exact (congrArg (of hF A (w + v)) (hF.isLinear.map_smul (f := raise A f w)
      (h := raise A (c • f) w) rfl x)).trans (map_smul _ _ _)

theorem act_of {v : ℤ × ℤ} (f : piece A.chart v) (w : ℤ × ℤ) (x : F.obj (A.up w)) :
    act hF A v f (of hF A w x) = of hF A (w + v) (F.map (raise A f w) x) :=
  desc_of _ w x

theorem act_one : act hF A 0 ⟨1, one_mem_piece⟩ = 1 :=
  linearMap_ext fun w x => by
    rw [act_of, of_map_congr hF (add_zero w) (f' := 𝟙 (A.up w)) rfl, F.map_id]
    rfl

theorem act_mul {v v' : ℤ × ℤ} (f : piece A.chart v) (g : piece A.chart v') :
    act hF A (v + v') ⟨f * g, mul_mem_piece f.2 g.2⟩ = act hF A v f * act hF A v' g :=
  linearMap_ext fun w x => by
    rw [Module.End.mul_apply, act_of, act_of, act_of, map_map]
    refine of_map_congr hF (by rw [add_comm v, add_assoc]) ?_ x
    exact (mul_comm _ _).trans (congrArg (· * _) (res_self _ _).symm)

/-- Multiplication with sums of homogeneous functions. -/
def actSum (A : Site s) : (⨁ v, piece A.chart v) →ₐ[ℂ] Module.End ℂ (Sections hF A) :=
  DirectSum.toAlgebra ℂ (fun v => piece A.chart v) (act hF A) (act_one hF) (act_mul hF)

theorem actSum_of {v : ℤ × ℤ} (f : piece A.chart v) :
    actSum hF A (DirectSum.of (fun v => piece A.chart v) v f) = act hF A v f :=
  DirectSum.toModule_lof (M := fun v => piece A.chart v) (φ := act hF A) ℂ v f

/-- Multiplication with functions. -/
def actHom (A : Site s) : Functions A.chart →ₐ[ℂ] Module.End ℂ (Sections hF A) :=
  (actSum hF A).comp (DirectSum.decomposeAlgEquiv (piece A.chart)).toAlgHom

instance instModuleFunctions : Module (Functions A.chart) (Sections hF A) :=
  Module.compHom _ (actHom hF A).toRingHom

instance : IsScalarTower ℂ (Functions A.chart) (Sections hF A) where
  smul_assoc c f x := by
    show actHom hF A (c • f) x = c • actHom hF A f x
    rw [map_smul]
    rfl

variable {hF}

theorem smul_of {v : ℤ × ℤ} {f : Functions A.chart} (hf : f ∈ piece A.chart v) (w : ℤ × ℤ)
    (x : F.obj (A.up w)) :
    f • of hF A w x = of hF A (w + v) (F.map (raise A ⟨f, hf⟩ w) x) := by
  have h : actHom hF A f = act hF A v ⟨f, hf⟩ := by
    show actSum hF A (DirectSum.decompose (piece A.chart) f) = _
    rw [DirectSum.decompose_of_mem _ hf, actSum_of]
  exact (congrArg (· (of hF A w x)) h).trans (act_of hF _ w x)

/-- A map over one chart is the multiplication with its function. -/
theorem of_map {v w : ℤ × ℤ} (f : A.up v ⟶ A.up w) {a : Functions A.chart} (ha : Hom.fn f = a)
    (x : F.obj (A.up v)) : of hF A w (F.map f x) = a • of hF A v x := by
  subst ha
  rw [smul_of (mem_piece_sub f)]
  exact of_map_congr hF (add_sub_cancel v w).symm rfl x

theorem induction_on {p : Sections hF A → Prop} (x : Sections hF A) (zero : p 0)
    (of : ∀ w x, p (of hF A w x)) (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  DirectSum.induction_on x zero of add

variable (hF) in
/-- The map of the sections for a map of charts. -/
def map (f : A ⟶ B) : Sections hF A →ₗ[ℂ] Sections hF B :=
  desc hF fun w => of hF B w ∘ₗ (F.map (Hom.up f w)).hom

@[simp]
theorem map_of (f : A ⟶ B) (w : ℤ × ℤ) (x : F.obj (A.up w)) :
    map hF f (of hF A w x) = of hF B w (F.map (Hom.up f w) x) :=
  desc_of _ w x

theorem map_smul (f : A ⟶ B) (a : Functions A.chart) (x : Sections hF A) :
    map hF f (a • x) = res (Hom.le f) a • map hF f x := by
  induction a using DirectSum.Decomposition.inductionOn (piece A.chart) with
  | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
  | @homogeneous v a =>
    induction x using induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | of w x =>
      rw [smul_of a.2, map_of, map_of, smul_of (res_mem_piece (Hom.le f) a.2), map_map, map_map]
      refine of_map_congr hF rfl ?_ x
      exact (mul_comm _ _).trans (congrArg (· * _) (res_self _ _).symm)
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | add a b ha hb => rw [add_smul, map_add, map_add, add_smul, ha, hb]

theorem map_comp (f : A ⟶ B) (g : B ⟶ C) (x : Sections hF A) :
    map hF g (map hF f x) = map hF (f ≫ g) x := by
  refine LinearMap.congr_fun (f := map hF g ∘ₗ map hF f) (linearMap_ext fun w x => ?_) x
  rw [LinearMap.comp_apply, map_of, map_of, map_of, map_map]
  rfl

theorem map_id (x : Sections hF A) : map hF (𝟙 A) x = x := by
  refine LinearMap.congr_fun (g := LinearMap.id) (linearMap_ext fun w x => ?_) x
  rw [map_of, up_id, F.map_id]
  rfl

/-- The section of one degree. -/
def proj (w : ℤ × ℤ) : Sections hF A →ₗ[ℂ] F.obj (A.up w) :=
  DirectSum.component ℂ _ (fun w => F.obj (A.up w)) w

theorem proj_of (w : ℤ × ℤ) (x : F.obj (A.up w)) : proj w (of hF A w x) = x :=
  DirectSum.component.lof_self (M := fun w => F.obj (A.up w)) ℂ w x

theorem proj_of_ne {v w : ℤ × ℤ} (h : v ≠ w) (x : F.obj (A.up v)) : proj w (of hF A v x) = 0 :=
  (DirectSum.component.of (M := fun w => F.obj (A.up w)) ℂ w v x).trans (dif_neg h)

theorem proj_map (f : A ⟶ B) (w : ℤ × ℤ) (x : Sections hF A) :
    proj w (map hF f x) = F.map (Hom.up f w) (proj w x) := by
  refine LinearMap.congr_fun (f := proj w ∘ₗ map hF f)
    (g := (F.map (Hom.up f w)).hom ∘ₗ proj w) (linearMap_ext fun v x => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_of]
  by_cases h : v = w
  · subst h
    rw [proj_of, proj_of]
  · rw [proj_of_ne h, proj_of_ne h, map_zero]

/-- Only finitely many components of a section are not zero. -/
theorem exists_proj_eq_zero (x : Sections hF A) : ∃ t : Finset (ℤ × ℤ), ∀ w ∉ t, proj w x = 0 := by
  classical
  exact ⟨DFinsupp.support x, fun w => DFinsupp.notMem_support_iff.1⟩

theorem ext {x y : Sections hF A} (h : ∀ w, proj w x = proj w y) : x = y :=
  DFinsupp.ext h

/-- A section is the sum of its components. -/
theorem sum_of_proj {x : Sections hF A} {t : Finset (ℤ × ℤ)} (ht : ∀ w ∉ t, proj w x = 0) :
    ∑ w ∈ t, of hF A w (proj w x) = x := by
  refine ext fun v => ?_
  rw [_root_.map_sum]
  by_cases hv : v ∈ t
  · rw [Finset.sum_eq_single_of_mem v hv fun w _ h => proj_of_ne h _, proj_of]
  · rw [ht v hv]
    exact Finset.sum_eq_zero fun w hw => proj_of_ne (fun h : w = v => hv (h ▸ hw)) _

/-- The components of a product. -/
theorem proj_smul_of (f : Functions A.chart) (w v : ℤ × ℤ) (x : F.obj (A.up w)) :
    proj v (f • of hF A w x) = F.map (component A f w v) x := by
  induction f using DirectSum.Decomposition.inductionOn (piece A.chart) with
  | zero => rw [zero_smul, map_zero, hF.isLinear.map_zero (by simp)]
  | @homogeneous u f =>
    rw [smul_of f.2]
    by_cases h : w + u = v
    · subst h
      rw [proj_of]
      refine map_congr ?_ x
      rw [component_fn, add_sub_cancel_left, DirectSum.decompose_of_mem_same _ f.2]
      rfl
    · rw [proj_of_ne h, hF.isLinear.map_zero]
      rw [component_fn, DirectSum.decompose_of_mem_ne _ f.2]
      exact fun h' => h (by rw [h', add_sub_cancel])
  | add f g hf hg =>
    rw [add_smul, map_add, hf, hg, hF.isLinear.map_add (f := component A f w v)
      (g := component A g w v) (h := component A (f + g) w v) (by simp)]

/-- The sections over a smaller chart are fractions. -/
theorem exists_map_eq {ρ : A ⟶ B} (hρ : Hom.fn ρ = 1) {Δ : Functions A.chart}
    (hΔ : ∀ u, IsUnit (res (Hom.le ρ) u) → ∃ r : ℕ, u ∣ Δ ^ r) (x : Sections hF B) :
    ∃ (r : ℕ) (y : Sections hF A), map hF ρ y = res (Hom.le ρ) Δ ^ r • x := by
  induction x using induction_on with
  | zero => exact ⟨0, 0, by rw [map_zero, smul_zero]⟩
  | of w x =>
    obtain ⟨A', k, x', hk, hx⟩ := hF.exists_eq (ρ := Hom.up ρ w) hρ x
    obtain ⟨v, u, j, hj, hunit⟩ := hk.exists_raise (Hom.le ρ)
    obtain ⟨r, a, ha⟩ := hΔ u.1 hunit
    refine ⟨r, a • of hF A (w + v) (F.map j x'), ?_⟩
    rw [map_smul, map_of, map_map, ← map_pow, ha, map_mul, mul_comm, mul_smul,
      smul_of (res_mem_piece (Hom.le ρ) u.2)]
    congr 2
    refine hx _ _ (hom_ext ?_)
    rw [← Category.assoc, hj, comp_fn, comp_fn]
    show res _ u.1 * Hom.fn ρ = res _ (Hom.fn ρ) * res _ u.1
    rw [hρ, map_one, mul_one, one_mul]
  | add x y hx hy =>
    obtain ⟨r, x', hx⟩ := hx
    obtain ⟨r', y', hy⟩ := hy
    refine ⟨r + r', Δ ^ r' • x' + Δ ^ r • y', ?_⟩
    rw [map_add, map_smul, map_smul, hx, hy, map_pow, map_pow, smul_smul, smul_smul, smul_add,
      ← pow_add, ← pow_add, add_comm r']

/-- A section that vanishes on a smaller chart is killed by a denominator. -/
theorem exists_smul_eq_zero {ρ : A ⟶ B} (hρ : Hom.fn ρ = 1) {Δ : Functions A.chart}
    (hΔ : ∀ u, IsUnit (res (Hom.le ρ) u) → ∃ r : ℕ, u ∣ Δ ^ r) {x : Sections hF A}
    (hx : map hF ρ x = 0) : ∃ r : ℕ, Δ ^ r • x = 0 := by
  have h : ∀ w, ∃ r : ℕ, Δ ^ r • of hF A w (proj w x) = 0 := fun w => by
    obtain ⟨A', k, hk, h0⟩ := hF.exists_map_eq_zero (ρ := Hom.up ρ w) hρ (x := proj w x) <| by
      rw [← proj_map, hx, map_zero]
    obtain ⟨v, u, j, hj, hunit⟩ := hk.exists_raise (Hom.le ρ)
    obtain ⟨r, a, ha⟩ := hΔ u.1 hunit
    refine ⟨r, ?_⟩
    rw [ha, mul_comm, mul_smul, smul_of u.2, ← hj, ← map_map, h0, map_zero, map_zero, smul_zero]
  choose r hr using h
  obtain ⟨t, ht⟩ := exists_proj_eq_zero x
  refine ⟨t.sup r, ?_⟩
  rw [← sum_of_proj ht, Finset.smul_sum]
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [← Nat.sub_add_cancel (Finset.le_sup (f := r) hw), pow_add, mul_smul, hr, smul_zero]

/-- The sections of a coherent sheaf are finitely generated. -/
theorem exists_generators (hF' : IsCoherent F) (A : Site s) :
    ∃ (m : ℕ) (x : Fin m → Sections hF A),
      Submodule.span (Functions A.chart) (Set.range x) = ⊤ := by
  obtain ⟨m, w, x, hx⟩ := hF'.finite A
  refine ⟨m, fun i => of hF A (w i) (x i), eq_top_iff.2 fun y _ => ?_⟩
  induction y using induction_on with
  | zero => exact zero_mem _
  | of v y =>
    obtain ⟨f, rfl⟩ := hx v y
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [of_map (f i) rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

end Sections

end Supplements.HilbertKTheory

end
