/-
Finite cohomology along a restriction with a trace.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.Families
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.Restrict
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.RestrictClass

/-!
# The transfer of a trace

Let `j : K → H` be a map of Hopf algebras with a trace, that is a natural way to turn a map of
restricted modules into a map of `H`-modules which leaves the restricted maps alone.  It induces
a transfer on cohomology, a retraction of the restriction linear over the cohomology of `H`, so
finite cohomology passes from `K` to `H`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.HomTrace`: a trace.
* `GarsideBaxter.FiniteGeneration.HomTrace.transfer`: the transfer.

## Main results

* `GarsideBaxter.FiniteGeneration.HasFiniteCohomology.of_homTrace`: finite cohomology passes up.
-/

noncomputable section

universe u v

open CategoryTheory Abelian Limits Bialgebra
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k K H : Type u} [Field k] [Ring K] [HopfAlgebra k K] [Ring H] [HopfAlgebra k H]

/-- The functor restricting along a map of Hopf algebras. -/
abbrev restrictFunctor (j : K →ₐc[k] H) : ModuleCat.{u} H ⥤ ModuleCat.{u} K :=
  ModuleCat.restrictScalars.{u} (ringHomOf j)

/-- A trace along `j`: a natural retraction of the restriction on maps. -/
structure HomTrace (j : K →ₐc[k] H) where
  /-- The trace of a map of restricted modules. -/
  tr : ∀ {X Y : ModuleCat.{u} H},
    ((restrictFunctor j).obj X ⟶ (restrictFunctor j).obj Y) →ₗ[k] (X ⟶ Y)
  /-- The trace commutes with postcomposition by `H`-linear maps. -/
  tr_comp_map : ∀ {X Y Z : ModuleCat.{u} H}
    (f : (restrictFunctor j).obj X ⟶ (restrictFunctor j).obj Y) (b : Y ⟶ Z),
    tr (f ≫ (restrictFunctor j).map b) = tr f ≫ b
  /-- The trace commutes with precomposition by `H`-linear maps. -/
  tr_map_comp : ∀ {X Y Z : ModuleCat.{u} H} (a : X ⟶ Y)
    (f : (restrictFunctor j).obj Y ⟶ (restrictFunctor j).obj Z),
    tr ((restrictFunctor j).map a ≫ f) = a ≫ tr f
  /-- The trace leaves restricted maps alone. -/
  tr_map : ∀ {X Y : ModuleCat.{u} H} (a : X ⟶ Y), tr ((restrictFunctor j).map a) = a

variable (j : K →ₐc[k] H)

/-- A map is determined by a syzygy class in positive degrees. -/
theorem IsSyzygyClass.eq_zero_of_comp_eq_zero {d : ℕ} {Ω : ModuleCat.{u} H}
    {e : Ext.{u} (trivialModule k H) Ω d} (he : IsSyzygyClass k H e) {W : ModuleCat.{u} H} :
    ∀ {i m : ℕ} (h : d + (i + 1) = m) (z : Ext.{u} Ω W (i + 1)), e.comp z h = 0 → z = 0 := by
  induction he with
  | of_iso e =>
    intro i m h z hz
    obtain rfl : m = i + 1 := by lia
    rw [← Ext.mk₀_id_comp z, ← e.inv_hom_id, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      hz, Ext.comp_zero]
  | @comp_extClass d S hS hP hfin e he ih =>
    intro i m h z hz
    have := hP
    rw [Ext.comp_assoc (a₁ := d) (a₂ := 1) (a₃ := i + 1) (a₁₂ := d + 1) (a₂₃ := i + 1 + 1)
      e hS.extClass z rfl (by lia) (by lia)] at hz
    obtain ⟨w, rfl⟩ := Ext.contravariant_sequence_exact₁ hS W z (by lia) (ih _ _ hz)
    rw [w.eq_zero_of_projective, Ext.comp_zero]

variable [FiniteDimensional k H]
  (hproj : ∀ P : ModuleCat.{u} H, Projective P → Projective ((restrictFunctor j).obj P))

namespace HomTrace

variable {j} (T : HomTrace j)

omit [FiniteDimensional k H] in
include hproj in
/-- What restricts to zero traces to zero. -/
theorem comp_tr_eq_zero {n : ℕ} {Ω W : ModuleCat.{u} H}
    {e : Ext.{u} (trivialModule k H) Ω n} (he : IsSyzygyClass k H e)
    (f : (restrictFunctor j).obj Ω ⟶ (restrictFunctor j).obj W)
    (hf : (restrictClass j e).comp (Ext.mk₀ f) (add_zero n) = 0) :
    e.comp (Ext.mk₀ (T.tr f)) (add_zero n) = 0 := by
  cases he with
  | of_iso e =>
    rw [restrictClass, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
      Ext.mk₀_eq_zero_iff, Category.assoc, Preadditive.IsIso.comp_left_eq_zero,
      Preadditive.IsIso.comp_left_eq_zero] at hf
    rw [hf, map_zero, Ext.mk₀_zero, Ext.comp_zero]
  | @comp_extClass d S hS hP hfin e he =>
    rw [restrictClass_comp, Ext.mapExactFunctor_extClass] at hf
    have hz := (he.comap j hproj).eq_zero_of_comp_eq_zero (i := 0) rfl _
      ((Ext.comp_assoc_of_third_deg_zero (restrictClass j e)
        (hS.map_of_exact (restrictFunctor j)).extClass (Ext.mk₀ f) rfl).symm.trans hf)
    obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₁ (hS.map_of_exact (restrictFunctor j)) _
      (Ext.mk₀ f)
      rfl hz
    obtain ⟨h, rfl⟩ := (Ext.mk₀_bijective _ _).2 w
    rw [Ext.mk₀_comp_mk₀] at hw
    obtain rfl := (Ext.mk₀_bijective _ _).1 hw
    show (e.comp hS.extClass rfl).comp (Ext.mk₀ (T.tr ((restrictFunctor j).map S.f ≫ h))) _ = 0
    rw [show T.tr ((restrictFunctor j).map S.f ≫ h) = S.f ≫ T.tr h from T.tr_map_comp _ _,
      ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero,
      ← Ext.comp_assoc_of_second_deg_zero hS.extClass, hS.extClass_comp, Ext.zero_comp,
      Ext.comp_zero]

/-- `x` is obtained from `y` by writing `y` on a restricted syzygy and tracing. -/
def IsTransfer {W : ModuleCat.{u} H} {n : ℕ}
    (y : Ext.{u} (trivialModule k K) ((restrictFunctor j).obj W) n)
    (x : Ext.{u} (trivialModule k H) W n) : Prop :=
  ∃ (Ω : ModuleCat.{u} H) (e : Ext.{u} (trivialModule k H) Ω n) (_ : IsSyzygyClass k H e)
    (f : (restrictFunctor j).obj Ω ⟶ (restrictFunctor j).obj W),
    (restrictClass j e).comp (Ext.mk₀ f) (add_zero n) = y ∧
      e.comp (Ext.mk₀ (T.tr f)) (add_zero n) = x

include hproj in
/-- Every class has a transfer. -/
theorem exists_isTransfer {W : ModuleCat.{u} H} {n : ℕ}
    (y : Ext.{u} (trivialModule k K) ((restrictFunctor j).obj W) n) : ∃ x, T.IsTransfer y x := by
  obtain ⟨Ω, e, he⟩ := IsSyzygyClass.exists_of_degree (k := k) (H := H) n
  obtain ⟨z, hz⟩ := (he.comap j hproj).exists_comp_eq _ (add_zero n) y
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  exact ⟨_, Ω, e, he, f, hz, rfl⟩

omit [FiniteDimensional k H] in
include hproj in
/-- The transfer is unique. -/
theorem IsTransfer.unique {W : ModuleCat.{u} H} {n : ℕ}
    {y : Ext.{u} (trivialModule k K) ((restrictFunctor j).obj W) n}
    {x x' : Ext.{u} (trivialModule k H) W n}
    (h : T.IsTransfer y x) (h' : T.IsTransfer y x') : x = x' := by
  obtain ⟨Ω, e, he, f, rfl, rfl⟩ := h
  obtain ⟨Ω', e', he', f', hy, rfl⟩ := h'
  obtain ⟨z, rfl⟩ := he.exists_comp_eq Ω' (add_zero n) e'
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  rw [restrictClass_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀] at hy
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← T.tr_map_comp]
  refine (sub_eq_zero.1 ?_)
  have key := T.comp_tr_eq_zero hproj he (f - (restrictFunctor j).map g ≫ f')
    (by rw [sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg, Ext.comp_add, Ext.comp_neg, ← hy,
      add_neg_cancel])
  rwa [map_sub, sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg, Ext.comp_add, Ext.comp_neg,
    ← sub_eq_add_neg] at key

/-- The transfer. -/
def transfer {W : ModuleCat.{u} H} {n : ℕ}
    (y : Ext.{u} (trivialModule k K) ((restrictFunctor j).obj W) n) :
    Ext.{u} (trivialModule k H) W n :=
  (T.exists_isTransfer hproj y).choose

include hproj in
/-- The transfer of a class written on a syzygy. -/
theorem transfer_eq {W : ModuleCat.{u} H} {n : ℕ} {Ω : ModuleCat.{u} H}
    {e : Ext.{u} (trivialModule k H) Ω n} (he : IsSyzygyClass k H e)
    (f : (restrictFunctor j).obj Ω ⟶ (restrictFunctor j).obj W) :
    T.transfer hproj ((restrictClass j e).comp (Ext.mk₀ f) (add_zero n)) =
      e.comp (Ext.mk₀ (T.tr f)) (add_zero n) :=
  IsTransfer.unique hproj T (T.exists_isTransfer hproj _).choose_spec ⟨Ω, e, he, f, rfl, rfl⟩

/-- The transfer is linear. -/
def transferLinear (W : ModuleCat.{u} H) (n : ℕ) :
    Ext.{u} (trivialModule k K) ((restrictFunctor j).obj W) n →ₗ[k]
      Ext.{u} (trivialModule k H) W n where
  toFun := T.transfer hproj
  map_add' y y' := by
    obtain ⟨Ω, e, he⟩ := IsSyzygyClass.exists_of_degree (k := k) (H := H) n
    obtain ⟨z, rfl⟩ := (he.comap j hproj).exists_comp_eq _ (add_zero n) y
    obtain ⟨z', rfl⟩ := (he.comap j hproj).exists_comp_eq _ (add_zero n) y'
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
    obtain ⟨f', rfl⟩ := (Ext.mk₀_bijective _ _).2 z'
    rw [← Ext.comp_add, ← Ext.mk₀_add]
    refine (T.transfer_eq hproj he _).trans ?_
    rw [map_add, Ext.mk₀_add, Ext.comp_add]
    exact congrArg₂ (· + ·) (T.transfer_eq hproj he f).symm (T.transfer_eq hproj he f').symm
  map_smul' r y := by
    obtain ⟨Ω, e, he⟩ := IsSyzygyClass.exists_of_degree (k := k) (H := H) n
    obtain ⟨z, rfl⟩ := (he.comap j hproj).exists_comp_eq _ (add_zero n) y
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
    rw [← Ext.comp_smul, ← Ext.mk₀_smul]
    refine (T.transfer_eq hproj he _).trans ?_
    rw [map_smul, Ext.mk₀_smul, Ext.comp_smul]
    exact congrArg (r • ·) (T.transfer_eq hproj he f).symm

include hproj in
/-- The transfer is a retraction of the restriction. -/
theorem transfer_restrictClass {W : ModuleCat.{u} H} {n : ℕ}
    (x : Ext.{u} (trivialModule k H) W n) : T.transfer hproj (restrictClass j x) = x := by
  obtain ⟨Ω, e, he⟩ := IsSyzygyClass.exists_of_degree (k := k) (H := H) n
  obtain ⟨z, rfl⟩ := he.exists_comp_eq W (add_zero n) x
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  rw [restrictClass_comp, Ext.mapExactFunctor_mk₀, T.transfer_eq hproj he, T.tr_map]

include hproj in
/-- The transfer commutes with maps. -/
theorem transfer_comp_mk₀ {W V : ModuleCat.{u} H} {n : ℕ}
    (y : Ext.{u} (trivialModule k K) ((restrictFunctor j).obj W) n) (b : W ⟶ V) :
    T.transfer hproj (y.comp (Ext.mk₀ ((restrictFunctor j).map b)) (add_zero n)) =
      (T.transfer hproj y).comp (Ext.mk₀ b) (add_zero n) := by
  obtain ⟨Ω, e, he⟩ := IsSyzygyClass.exists_of_degree (k := k) (H := H) n
  obtain ⟨z, rfl⟩ := (he.comap j hproj).exists_comp_eq _ (add_zero n) y
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  refine (T.transfer_eq hproj he _).trans ?_
  rw [T.tr_comp_map, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
  exact congrArg (fun t => Ext.comp t _ _) (T.transfer_eq hproj he f).symm

include hproj in
/-- The transfer commutes with the classes of short exact sequences. -/
theorem transfer_comp_extClass {S : ShortComplex (ModuleCat.{u} H)} (hS : S.ShortExact) {n : ℕ}
    (y : Ext.{u} (trivialModule k K) ((restrictFunctor j).obj S.X₃) n) :
    T.transfer hproj (y.comp (hS.map_of_exact (restrictFunctor j)).extClass rfl) =
      (T.transfer hproj y).comp hS.extClass rfl := by
  obtain ⟨Ω, e, he⟩ := IsSyzygyClass.exists_of_degree (k := k) (H := H) n
  obtain ⟨z, rfl⟩ := (he.comap j hproj).exists_comp_eq _ (add_zero n) y
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  have := he.finiteDimensional
  obtain ⟨L, P, a, b, w, hP', hPproj, hPfin⟩ := exists_shortExact_projective k Ω
  have := hproj P hPproj
  have hR := hS.map_of_exact (restrictFunctor j)
  have : Epi ((restrictFunctor j).map S.g) := hR.epi_g
  let h : (restrictFunctor j).obj P ⟶ (restrictFunctor j).obj S.X₂ :=
    Projective.factorThru ((restrictFunctor j).map b ≫ f) ((restrictFunctor j).map S.g)
  have hh : h ≫ (restrictFunctor j).map S.g = (restrictFunctor j).map b ≫ f :=
    Projective.factorThru_comp _ _
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : (restrictFunctor j).obj L ⟶ (restrictFunctor j).obj S.X₁,
      f₁ ≫ (restrictFunctor j).map S.f = (restrictFunctor j).map a ≫ h := by
    have hw : ((restrictFunctor j).map a ≫ h) ≫ (restrictFunctor j).map S.g = 0 := by
      rw [Category.assoc, hh, ← Category.assoc, ← Functor.map_comp, w, Functor.map_zero, zero_comp]
    obtain ⟨f₁, hf₁⟩ := KernelFork.IsLimit.lift' hR.fIsKernel ((restrictFunctor j).map a ≫ h) hw
    exact ⟨f₁, hf₁⟩
  have hRnat := ShortComplex.ShortExact.extClass_naturality
    (hP'.map_of_exact (restrictFunctor j)) hR
    { τ₁ := f₁, τ₂ := h, τ₃ := f, comm₁₂ := hf₁, comm₂₃ := hh }
  have hHnat := ShortComplex.ShortExact.extClass_naturality hP' hS
    { τ₁ := T.tr f₁
      τ₂ := T.tr h
      τ₃ := T.tr f
      comm₁₂ := by rw [← T.tr_comp_map, hf₁, T.tr_map_comp]
      comm₂₃ := by rw [← T.tr_comp_map, hh, T.tr_map_comp] }
  have he' := IsSyzygyClass.comp_extClass hP' hPproj hPfin he
  refine (congrArg (T.transfer hproj)
    ((Ext.comp_assoc_of_second_deg_zero (restrictClass j e) (Ext.mk₀ f) hR.extClass rfl).trans
      ((congrArg (fun t => (restrictClass j e).comp t rfl) hRnat.symm).trans
        (Ext.comp_assoc_of_third_deg_zero (restrictClass j e)
          (hP'.map_of_exact (restrictFunctor j)).extClass (Ext.mk₀ f₁) rfl).symm))).trans ?_
  have hrc : (restrictClass j e).comp (hP'.map_of_exact (restrictFunctor j)).extClass rfl =
      restrictClass j (e.comp hP'.extClass rfl) := by
    rw [restrictClass_comp, Ext.mapExactFunctor_extClass]
    rfl
  rw [hrc]
  refine (T.transfer_eq hproj he' f₁).trans ?_
  rw [Ext.comp_assoc_of_third_deg_zero, hHnat, ← Ext.comp_assoc_of_second_deg_zero]
  exact congrArg (fun t => Ext.comp t hS.extClass rfl) (T.transfer_eq hproj he f).symm

include hproj in
/-- **The transfer commutes with the classes of `H`.** -/
theorem transfer_comp {W V : ModuleCat.{u} H} {e : ℕ} (φ : Ext.{u} W V e) :
    ∀ {n m : ℕ} (h : n + e = m) (y : Ext.{u} (trivialModule k K) ((restrictFunctor j).obj W) n),
      T.transfer hproj (y.comp (φ.mapExactFunctor (restrictFunctor j)) h) =
        (T.transfer hproj y).comp φ h := by
  induction e generalizing W with
  | zero =>
    intro n m h y
    obtain rfl : n = m := by lia
    obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective W V).2 φ
    rw [Ext.mapExactFunctor_mk₀]
    exact T.transfer_comp_mk₀ hproj y b
  | succ e ih =>
    intro n m h y
    obtain ⟨L, P, f, g, w, hS, φ', -, rfl⟩ := Ext.exists_extClass_comp φ
    have key : ∀ {S : ShortComplex (ModuleCat.{u} H)} (hS : S.ShortExact)
        (β : Ext.{u} S.X₁ V e) (y : Ext.{u} (trivialModule k K) ((restrictFunctor j).obj S.X₃) n),
        T.transfer hproj
            (y.comp ((hS.extClass.comp β (add_comm 1 e)).mapExactFunctor (restrictFunctor j)) h) =
          (T.transfer hproj y).comp (hS.extClass.comp β (add_comm 1 e)) h := by
      intro S hS β y
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
      refine (congrArg (T.transfer hproj) (Ext.comp_assoc (a₁ := n) (a₂ := 1) (a₃ := e)
        (a₁₂ := n + 1) (a₂₃ := e + 1) (a := m) y (hS.map_of_exact (restrictFunctor j)).extClass
        (β.mapExactFunctor (restrictFunctor j)) rfl (add_comm 1 e) (by lia)).symm).trans ?_
      refine (ih β (by lia) _).trans ?_
      refine (congrArg (fun t => Ext.comp t β _) (T.transfer_comp_extClass hproj hS y)).trans ?_
      rw [
        Ext.comp_assoc (a₁ := n) (a₂ := 1) (a₃ := e) (a₁₂ := n + 1) (a₂₃ := e + 1) (a := m)
          _ hS.extClass β rfl (add_comm 1 e) (by lia)]
    exact key hS φ' y

end HomTrace

omit [FiniteDimensional k H] in
/-- The trivial module has only the scalar endomorphisms. -/
theorem exists_smul_id_eq (f : trivialModule k H ⟶ trivialModule k H) :
    ∃ c : k, c • 𝟙 (trivialModule k H) = f :=
  ⟨trivialModuleEquiv k H (f.hom ((trivialModuleEquiv k H).symm 1)),
    ModuleCat.hom_ext (LinearMap.ext fun x => by
      obtain ⟨c, rfl⟩ := (trivialModuleEquiv k H).symm.surjective x
      apply (trivialModuleEquiv k H).injective
      have h := (f.hom.restrictScalars k).map_smul c ((trivialModuleEquiv k H).symm 1)
      rw [← map_smul, smul_eq_mul, mul_one] at h
      simp only [LinearMap.coe_restrictScalars] at h
      rw [h]
      simp [mul_comm])⟩

variable {j}

include hproj in
/-- Finitely many classes of a set of restrictions give every member of the set by transfers of
even classes. -/
theorem exists_generators_of_homTrace (T : HomTrace j) {ι : Type v} [Finite ι]
    (ψ : ι → EvenClass k K) {V : ModuleCat.{u} H} (hV : IsFiniteOver ψ ((restrictFunctor j).obj V))
    (s : Set (Σ n : ℕ, Ext.{u} (trivialModule k H) V n)) :
    ∃ G : Finset (Σ n : ℕ, Ext.{u} (trivialModule k H) V n), (G : Set _) ⊆ s ∧ ∀ x ∈ s,
      x.2 ∈ Submodule.span k {z | ∃ g ∈ G, ∃ (i : ℕ) (_ : Even i) (h : i + g.1 = x.1)
        (a : Ext.{u} (trivialModule k H) (trivialModule k H) i), a.comp g.2 h = z} := by
  classical
  let F : (Σ n : ℕ, Ext.{u} (trivialModule k H) V n) → ExtModule ψ ((restrictFunctor j).obj V) :=
    fun x => ExtModule.of x.1 (restrictClass j x.2)
  have hfg : (Submodule.span (MvPolynomial ι k) (F '' s)).FG := IsNoetherian.noetherian _
  obtain ⟨G₁, hG₁, hG₁'⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.1 hfg
  obtain ⟨G, hG, rfl⟩ := Finset.subset_set_image_iff.1 hG₁
  refine ⟨G, hG, fun x hx => ?_⟩
  let U : ∀ n, Submodule k (Ext.{u} (trivialModule k K) ((restrictFunctor j).obj V) n) := fun n =>
    Submodule.span k {z | ∃ g ∈ G, ∃ (i : ℕ) (_ : Even i) (h : i + g.1 = n)
      (r : Ext.{u} (trivialModule k K) (trivialModule k K) i),
      r.comp (restrictClass j g.2) h = z}
  have hU : ∀ (l : ι) (m : ℕ) y, y ∈ U m → (ψ l).cls.comp y rfl ∈ U ((ψ l).degree + m) := by
    intro l m y hy
    induction hy using Submodule.span_induction with
    | zero => rw [Ext.comp_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [Ext.comp_add]; exact add_mem ha hb
    | smul c a _ ha => rw [Ext.comp_smul]; exact Submodule.smul_mem _ c ha
    | mem y hy =>
      obtain ⟨g, hg, i, hi, h, r, rfl⟩ := hy
      exact Submodule.subset_span ⟨g, hg, (ψ l).degree + i, (ψ l).even.add hi, by lia,
        (ψ l).cls.comp r rfl, Ext.comp_assoc _ _ _ rfl h (by lia)⟩
  have hall : ∀ z ∈ Submodule.span (MvPolynomial ι k) (F '' (G : Set _)),
      ∀ n, ExtModule.component n z ∈ U n := by
    intro z hz
    induction hz using ExtModule.span_induction with
    | zero => intro n; rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => intro n; rw [map_add]; exact add_mem (ha n) (hb n)
    | mem z hz =>
      obtain ⟨g, hg, rfl⟩ := hz
      intro n
      rcases eq_or_ne n g.1 with rfl | hne
      · rw [ExtModule.component_of_self]
        exact Submodule.subset_span ⟨g, hg, 0, Even.zero, zero_add _, Ext.mk₀ (𝟙 _),
          Ext.mk₀_id_comp _⟩
      · rw [ExtModule.component_of_ne hne]
        exact zero_mem _
    | smul c z _ hz =>
      intro n
      rw [map_smul]
      exact Submodule.smul_mem _ c (hz n)
    | variable_smul l z _ hz =>
      intro n
      rw [show z = ∑ m ∈ DFinsupp.support z, ExtModule.of m (ExtModule.component m z) from
        (DirectSum.sum_support_of z).symm, Finset.smul_sum, map_sum]
      refine Submodule.sum_mem _ fun m _ => ?_
      rw [ExtModule.X_smul_of]
      rcases eq_or_ne n ((ψ l).degree + m) with rfl | hne
      · rw [ExtModule.component_of_self]
        exact hU l m _ (hz m)
      · rw [ExtModule.component_of_ne hne]
        exact zero_mem _
  have hxU : restrictClass j x.2 ∈ U x.1 := by
    have h₁ : F x ∈ Submodule.span (MvPolynomial ι k) (F '' (G : Set _)) := by
      rw [← Finset.coe_image, ← hG₁']
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    have := hall _ h₁ x.1
    rwa [ExtModule.component_of_self] at this
  rw [← T.transfer_restrictClass hproj x.2]
  suffices U x.1 ≤ Submodule.comap (T.transferLinear hproj V x.1) (Submodule.span k
      {z | ∃ g ∈ G, ∃ (i : ℕ) (_ : Even i) (h : i + g.1 = x.1)
        (a : Ext.{u} (trivialModule k H) (trivialModule k H) i), a.comp g.2 h = z}) from this hxU
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, hg, i, hi, h, r, rfl⟩
  refine Submodule.subset_span ⟨g, hg, i, hi, h,
    T.transfer hproj (r.comp (Ext.mk₀ (comapTrivialIso j).inv) (add_zero i)), ?_⟩
  refine (T.transfer_comp hproj g.2 h _).symm.trans ?_
  exact congrArg (T.transfer hproj) (Ext.comp_assoc_of_second_deg_zero _ _ _ _)

include hproj in
/-- **Finite cohomology passes up along a map with a trace.** -/
theorem HasFiniteCohomology.of_homTrace (T : HomTrace j) (hK : HasFiniteCohomology k K) :
    HasFiniteCohomology k H := by
  classical
  obtain ⟨s, ψ, hψ⟩ := hK
  obtain ⟨A, hA, hAgen⟩ := exists_generators_of_homTrace hproj T ψ
    (hψ ((restrictFunctor j).obj (trivialModule k H)) inferInstance) {a | Even a.1 ∧ 0 < a.1}
  let χ : Fin A.card → EvenClass k H := fun l =>
    ⟨(A.equivFin.symm l).1.1, (hA (A.equivFin.symm l).2).1, (A.equivFin.symm l).1.2⟩
  refine ⟨A.card, χ, fun V hV => ?_⟩
  obtain ⟨G, -, hGgen⟩ := exists_generators_of_homTrace hproj T ψ
    (hψ ((restrictFunctor j).obj V) inferInstance) Set.univ
  let g : (Σ n : ℕ, Ext.{u} (trivialModule k H) V n) → ExtModule χ V :=
    fun x => ExtModule.of x.1 x.2
  let N := Submodule.span (MvPolynomial (Fin A.card) k) (g '' (G : Set _))
  have hact : ∀ i, Even i → ∀ (a : Ext.{u} (trivialModule k H) (trivialModule k H) i) (n : ℕ)
      (x : Ext.{u} (trivialModule k H) V n), ExtModule.of (χ := χ) n x ∈ N →
      ∀ (m : ℕ) (h : i + n = m), ExtModule.of (χ := χ) m (a.comp x h) ∈ N := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi a n x hx m h
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 a
        obtain ⟨c, rfl⟩ := exists_smul_id_eq f
        obtain rfl : n = m := by lia
        rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp, map_smul]
        exact N.smul_of_tower_mem c hx
      · have ha : a ∈ Submodule.span k {z | ∃ g ∈ A, ∃ (l : ℕ) (_ : Even l) (h : l + g.1 = i)
            (b : Ext.{u} (trivialModule k H) (trivialModule k H) l), b.comp g.2 h = z} :=
          hAgen ⟨i, a⟩ ⟨hi, hpos⟩
        induction ha using Submodule.span_induction with
        | zero => rw [Ext.zero_comp, map_zero]; exact N.zero_mem
        | add a b _ _ hb hc => rw [Ext.add_comp, map_add]; exact N.add_mem hb hc
        | smul c a _ hb => rw [Ext.smul_comp, map_smul]; exact N.smul_of_tower_mem c hb
        | mem z hz =>
          obtain ⟨p, hp, b', hb', hbi, b, rfl⟩ := hz
          have hppos := (hA hp).2
          rw [Ext.comp_assoc (a₁ := b') (a₂ := p.1) (a₃ := n) (a₁₂ := i) (a₂₃ := p.1 + n)
            (a := m) b p.2 x hbi rfl (by lia)]
          refine ih b' (by lia) hb' b (p.1 + n) _ ?_ m (by lia)
          have hX := N.smul_mem (MvPolynomial.X (A.equivFin ⟨p, hp⟩)) hx
          rw [ExtModule.X_smul_of] at hX
          have hl : χ (A.equivFin ⟨p, hp⟩) = ⟨p.1, (hA hp).1, p.2⟩ := by
            have key : ∀ y : A, y = ⟨p, hp⟩ → (⟨y.1.1, (hA y.2).1, y.1.2⟩ : EvenClass k H) =
                ⟨p.1, (hA hp).1, p.2⟩ := by
              rintro _ rfl
              rfl
            exact key _ (Equiv.symm_apply_apply _ _)
          rwa [hl] at hX
  refine Module.finite_def.2 ⟨G.image g, eq_top_iff.2 fun z hz => ?_⟩
  clear hz
  rw [Finset.coe_image]
  show z ∈ N
  induction z using ExtModule.induction_on with
  | h0 => exact N.zero_mem
  | hadd a b ha hb => exact N.add_mem ha hb
  | hof n x =>
    have hx := hGgen ⟨n, x⟩ (Set.mem_univ _)
    simp only at hx
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero]; exact N.zero_mem
    | add a b _ _ hb hc => rw [map_add]; exact N.add_mem hb hc
    | smul c a _ hb => rw [map_smul]; exact N.smul_of_tower_mem c hb
    | mem y hy =>
      obtain ⟨p, hp, i, hi, h, a, rfl⟩ := hy
      exact hact i hi a p.1 p.2 (Submodule.subset_span ⟨p, hp, rfl⟩) n h

end GarsideBaxter.FiniteGeneration
