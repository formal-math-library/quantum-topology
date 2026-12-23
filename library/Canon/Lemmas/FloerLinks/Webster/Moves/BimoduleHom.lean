/-
The right adjoint of the tensor product with a finite-dimensional graded bimodule.
-/
import Canon.Lemmas.FloerLinks.Webster.BimoduleTensor
import Canon.Lemmas.FloerLinks.Webster.ModAbelian
import Canon.Lemmas.GradedModule.LinearMaps
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Maps out of a graded bimodule

For a finite-dimensional graded `A`-`B`-bimodule `P` the linear maps of right `B`-modules out of
`P` form a functor from finite-dimensional graded `B`-modules to such `A`-modules, right adjoint to
the tensor product with `P`. It is exact when `P` is projective on the right, and it is natural in
`P`. Left modules are right ones through reflections, as for the tensor product.

## Main definitions

* `FloerLinks.Webster.bimoduleHomFunctor`: the functor `N ↦ Hom_B(P, N)`.
* `FloerLinks.Webster.bimoduleHomEquiv`: the adjunction.
* `FloerLinks.Webster.bimoduleTensorMap`, `FloerLinks.Webster.bimoduleHomMap`: the
  transformations of a map of bimodules.
-/

universe u v

open CategoryTheory Limits MulOpposite
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster

/-- A subgroup that contains the components of its elements is the internal direct sum of its
homogeneous parts, here with the subgroup given by an injective map. -/
theorem isInternal_comap_of_component {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {𝒳 : ℤ → AddSubgroup X} (h : DirectSum.IsInternal 𝒳) (θ : Y →+ X)
    (hθ : Function.Injective θ)
    (hc : ∀ n y, ∃ y', θ y' = GradedModule.component h n (θ y)) :
    DirectSum.IsInternal fun n => (𝒳 n).comap θ := by
  classical
  choose g hg using hc
  refine IdemModule.isInternal_of_proj _
    (fun n => AddMonoidHom.mk' (g n) fun y y' => hθ (by rw [hg, map_add, map_add, map_add, hg, hg]))
    (fun n y => ?_) (fun n y hy => hθ ?_) (fun s n hsn y hy => hθ ?_) fun y => ?_
  · show θ (g n y) ∈ 𝒳 n
    rw [hg]
    exact GradedModule.component_mem h n _
  · exact (hg n y).trans (GradedModule.component_of_mem h hy)
  · exact (hg n y).trans ((GradedModule.component_of_mem_ne h hy hsn).trans (map_zero θ).symm)
  · obtain ⟨s, hs⟩ := GradedModule.exists_sum_component h (θ y)
    exact ⟨s, hθ ((map_sum θ _ s).trans ((Finset.sum_congr rfl fun n _ => hg n y).trans hs))⟩

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (P : GradedBimodule 𝒜 ℬ ℤ)

/-- The underlying graded left module of a bimodule. -/
abbrev bimoduleLeftPart : GradedModuleCatB 𝒜 where
  carrier := P.carrier
  deg := P.deg
  isInternal := P.isInternal
  smul_mem ha hm := by
    have h := P.smul_mem ha hm
    rwa [Int.cast_id] at h

/-- A linear map of right modules as a linear map over the field. -/
def homToLinearMaps (N : GradedModuleCatB ℬ) :
    (P.carrier →ₗ[Bᵐᵒᵖ] ((FoamCat.Webster.toRight ψ hψ).obj N : Type u)) →+
      GradedModuleCatB.linearMaps k A B (bimoduleLeftPart P).carrier N.carrier :=
  AddMonoidHom.mk' (fun f => ⟨AddMonoidHom.mk' (fun x : P.carrier => (show N from f x))
      (map_add f), fun r x => by
        show (show N from f (algebraMap k A r • (show P.carrier from x))) =
          algebraMap k B r • (show N from f x)
        rw [P.central r, map_smul]
        show AlgHom.opComm ψ (op (algebraMap k B r)) • (show N from f x) = _
        rw [← MulOpposite.algebraMap_apply, AlgHom.commutes]⟩)
    fun _ _ => Subtype.ext (AddMonoidHom.ext fun _ => rfl)

/-- The maps that raise degrees by `t`. -/
def homDeg (N : GradedModuleCatB ℬ) (t : ℤ) :
    AddSubgroup (P.carrier →ₗ[Bᵐᵒᵖ] ((FoamCat.Webster.toRight ψ hψ).obj N : Type u)) :=
  (GradedModuleCatB.linearMapsDeg (bimoduleLeftPart P) N t).comap (homToLinearMaps ψ hψ P N)

section Finite

variable [hP : Module.Finite k (RestrictScalars k A P.carrier)] (N : GradedModuleCatB ℬ)
  [Module.Finite k (RestrictScalars k B N)]

/-- A component of a linear map, on a homogeneous element. -/
theorem linearMaps_component_apply (t : ℤ)
    (f : GradedModuleCatB.linearMaps k A B (bimoduleLeftPart P).carrier N.carrier) {j : ℤ}
    {x : P.carrier} (hx : x ∈ P.deg j) :
    (GradedModule.component (GradedModuleCatB.isInternal_linearMapsDeg (bimoduleLeftPart P) N) t f).1 x =
      GradedModule.component N.isInternal (j + t) (f.1 x) := by
  induction f using GradedModule.induction_of_isInternal
      (GradedModuleCatB.isInternal_linearMapsDeg (bimoduleLeftPart P) N) with
  | zero => simp
  | homogeneous s f hf =>
    by_cases hs : s = t
    · subst hs
      rw [GradedModule.component_of_mem _ hf,
        GradedModule.component_of_mem _ (hf j x hx)]
    · rw [GradedModule.component_of_mem_ne _ hf hs,
        GradedModule.component_of_mem_ne _ (hf j x hx) (by omega)]
      rfl
  | add f g hf hg =>
    rw [map_add, AddSubgroup.coe_add, AddMonoidHom.add_apply, hf, hg, AddSubgroup.coe_add,
      AddMonoidHom.add_apply, map_add]

omit hP [Module.Finite k (RestrictScalars k B N)] in
/-- Homogeneous elements shift the components. -/
theorem component_smul_of_mem {i l n : ℤ} {b : B} (hb : b ∈ ℬ i) (hn : n = i + l) (y : N) :
    GradedModule.component N.isInternal n (b • y) =
      b • GradedModule.component N.isInternal l y := by
  induction y using GradedModule.induction_of_isInternal N.isInternal with
  | zero => simp
  | add y z hy hz => rw [smul_add, map_add, hy, hz, map_add, smul_add]
  | homogeneous m y hy =>
    by_cases hm : m = l
    · subst hm
      rw [GradedModule.component_of_mem N.isInternal hy,
        GradedModule.component_of_mem N.isInternal (hn ▸ N.smul_mem hb hy)]
    · rw [GradedModule.component_of_mem_ne N.isInternal hy hm, smul_zero,
        GradedModule.component_of_mem_ne N.isInternal (N.smul_mem hb hy) (by omega)]

/-- A component of a map of right modules is one. -/
theorem exists_homComponent (t : ℤ)
    (f : P.carrier →ₗ[Bᵐᵒᵖ] ((FoamCat.Webster.toRight ψ hψ).obj N : Type u)) :
    ∃ g, homToLinearMaps ψ hψ P N g = GradedModule.component
      (GradedModuleCatB.isInternal_linearMapsDeg (bimoduleLeftPart P) N) t
        (homToLinearMaps ψ hψ P N f) := by
  classical
  set c := GradedModule.component (GradedModuleCatB.isInternal_linearMapsDeg (bimoduleLeftPart P) N) t
    (homToLinearMaps ψ hψ P N f) with hc
  let : DirectSum.Decomposition P.deg := P.isInternal.chooseDecomposition
  have key : ∀ (b : B) (x : P.carrier),
      c.1 (op b • x : P.carrier) = unop (ψ b) • c.1 x := by
    intro b x
    induction b using DirectSum.Decomposition.inductionOn ℬ with
    | zero => simp
    | add b b' hb hb' =>
      rw [MulOpposite.op_add, add_smul, map_add, hb, hb', map_add, MulOpposite.unop_add, add_smul]
    | @homogeneous i b =>
      induction x using DirectSum.Decomposition.inductionOn P.deg with
      | zero => simp
      | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
      | @homogeneous j x =>
        rw [hc, linearMaps_component_apply P N t _ (P.op_smul_mem b.2 x.2),
          linearMaps_component_apply P N t _ x.2]
        refine (congrArg (GradedModule.component N.isInternal _)
          (map_smul f (op (b : B)) (x : P.carrier))).trans ?_
        exact component_smul_of_mem N (hψ i b b.2) (show j + i + t = i + (j + t) by omega) _
  exact ⟨{ toFun := fun x => c.1 x, map_add' := map_add c.1,
           map_smul' := fun b x => key (unop b) x }, Subtype.ext (AddMonoidHom.ext fun _ => rfl)⟩

/-- The maps are the internal direct sum of those that raise degrees by a fixed amount. -/
theorem isInternal_homDeg : DirectSum.IsInternal (homDeg ψ hψ P N) :=
  isInternal_comap_of_component (GradedModuleCatB.isInternal_linearMapsDeg (bimoduleLeftPart P) N)
    (homToLinearMaps ψ hψ P N)
    (fun _ _ h => LinearMap.ext fun x => DFunLike.congr_fun (congrArg Subtype.val h) x)
    (exists_homComponent ψ hψ P N)

/-- The graded module of the maps of right modules: `a` sends `f` to `x ↦ f (φ(a) x)`. -/
def bimoduleHomObj : GradedModuleCatB 𝒜 where
  carrier := P.carrier →ₗ[Bᵐᵒᵖ] ((FoamCat.Webster.toRight ψ hψ).obj N : Type u)
  isModule :=
    { smul := fun a f => f.comp (DistribSMul.toLinearMap Bᵐᵒᵖ P.carrier (unop (φ a)))
      one_smul := fun f => LinearMap.ext fun x => by
        show f (unop (φ 1) • x) = f x
        rw [map_one, unop_one, one_smul]
      mul_smul := fun a b f => LinearMap.ext fun x => by
        show f (unop (φ (a * b)) • x) = f (unop (φ b) • unop (φ a) • x)
        rw [map_mul, unop_mul, mul_smul]
      smul_zero := fun _ => LinearMap.ext fun _ => rfl
      smul_add := fun _ _ _ => LinearMap.ext fun _ => rfl
      add_smul := fun a b f => LinearMap.ext fun x => by
        show f (unop (φ (a + b)) • x) = f (unop (φ a) • x) + f (unop (φ b) • x)
        rw [map_add, MulOpposite.unop_add, add_smul, map_add]
      zero_smul := fun f => LinearMap.ext fun x => by
        show f (unop (φ 0) • x) = 0
        rw [map_zero, MulOpposite.unop_zero, zero_smul, map_zero] }
  deg := homDeg ψ hψ P N
  isInternal := isInternal_homDeg ψ hψ P N
  smul_mem {i t a f} ha hf j x hx := by
    show (show N from f (unop (φ a) • (show P.carrier from x))) ∈ N.deg (j + (i + t))
    have h := hf (i + j) _ ((bimoduleLeftPart P).smul_mem (hφ i a ha) hx)
    rwa [show j + (i + t) = i + j + t by ring]

/-- It has finite dimension. -/
theorem isFiniteDimensional_bimoduleHomObj :
    GradedModuleCatB.isFiniteDimensional k 𝒜 (bimoduleHomObj φ hφ ψ hψ P N) := by
  let L := GradedModuleCatB.linearMapsObj φ (bimoduleLeftPart P) N hφ
  have : Module.Finite k (RestrictScalars k A L) :=
    GradedModuleCatB.isFiniteDimensional_linearMapsObj φ (bimoduleLeftPart P) N hφ
  let ι : bimoduleHomObj φ hφ ψ hψ P N ⟶ L :=
    GradedModuleCatB.ofLinearMap
      { toFun := homToLinearMaps ψ hψ P N
        map_add' := map_add (homToLinearMaps ψ hψ P N)
        map_smul' := fun _ _ => Subtype.ext (AddMonoidHom.ext fun _ => rfl) }
      fun _ _ h => h
  have : IsNoetherian k (RestrictScalars k A L) := by
    let e : Module k L := Module.compHom L (algebraMap k A)
    have : Module.Finite k L := ‹Module.Finite k (RestrictScalars k A L)›
    exact (isNoetherian_of_isNoetherianRing_of_finite k L :)
  exact Module.Finite.of_injective (restrictHom ι) fun f g h =>
    LinearMap.ext fun x => DFunLike.congr_fun (congrArg Subtype.val h) x

end Finite

variable [hP : Module.Finite k (RestrictScalars k A P.carrier)]

/-- The functor `N ↦ Hom_B(P, N)`. -/
def bimoduleHomFunctor : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory ⥤
    (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory where
  obj N := haveI : Module.Finite k (RestrictScalars k B N.obj) := N.property
    ⟨bimoduleHomObj φ hφ ψ hψ P N.obj, isFiniteDimensional_bimoduleHomObj φ hφ ψ hψ P N.obj⟩
  map {N N'} g := haveI : Module.Finite k (RestrictScalars k B N.obj) := N.property
    haveI : Module.Finite k (RestrictScalars k B N'.obj) := N'.property
    ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
      { toFun := fun f => ((FoamCat.Webster.toRight ψ hψ).map g.hom).1.comp f
        map_add' := fun _ _ => LinearMap.ext fun _ => map_add g.hom.1 _ _
        map_smul' := fun _ _ => rfl }
      fun _ _ hf j x hx => g.hom.2 _ _ (hf j x hx))
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (bimoduleHomFunctor φ hφ ψ hψ P).Additive where
  map_add := rfl

variable {φ hφ ψ hψ P} in
/-- A value of the functor, as a map of right modules. -/
abbrev asHomMap {N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory}
    (f : ((bimoduleHomFunctor φ hφ ψ hψ P).obj N).obj) :
    P.carrier →ₗ[Bᵐᵒᵖ] ((FoamCat.Webster.toRight ψ hψ).obj N.obj : Type u) :=
  f

/-- The elementary tensor in the value of the tensor product with `P`. -/
def bimoduleTmul (M : GradedModuleCatB 𝒜) :
    ((FoamCat.Webster.toRight φ hφ).obj M : Type u) →+ P.carrier →+
      (bimoduleFunctor φ hφ ψ hψ P).obj M :=
  tmulHom

variable (hφinv : ∀ a, unop (φ (unop (φ a))) = a) (hψinv : ∀ b, unop (ψ (unop (ψ b))) = b)

include hφinv hψinv in
/-- A map out of a tensor product gives a map to the maps out of `P`. -/
theorem exists_transpose (M : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory)
    (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory)
    (F : (finiteBimoduleFunctor φ hφ ψ hψ P).obj M ⟶ N) :
    ∃ g : M ⟶ (bimoduleHomFunctor φ hφ ψ hψ P).obj N, ∀ m (p : P.carrier),
      asHomMap (g.hom.1 m) p = F.hom.1 (bimoduleTmul φ hφ ψ hψ P M.obj m p) := by
  let t := bimoduleTmul φ hφ ψ hψ P M.obj
  let lin : M.obj → (P.carrier →ₗ[Bᵐᵒᵖ] ((FoamCat.Webster.toRight ψ hψ).obj N.obj : Type u)) :=
    fun m =>
      { toFun := fun p => F.hom.1 (t m p)
        map_add' := fun p q => (congrArg F.hom.1 (map_add (t m) p q)).trans (map_add F.hom.1 _ _)
        map_smul' := fun b p => by
          refine Eq.trans (congrArg F.hom.1 ?_) (map_smul F.hom.1 (unop (ψ (unop b))) (t m p))
          show t m (b • p) = rightAct (ψ (unop (ψ (unop b)))) (t m p)
          rw [show ψ (unop (ψ (unop b))) = b from unop_injective (hψinv (unop b))]
          rfl }
  refine ⟨ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
    { toFun := lin
      map_add' := fun m m' => LinearMap.ext fun p =>
        (congrArg F.hom.1 (DFunLike.congr_fun (map_add t m m') p)).trans (map_add F.hom.1 _ _)
      map_smul' := fun a m => LinearMap.ext fun p => by
        show F.hom.1 (t (a • m) p) = F.hom.1 (t m (unop (φ a) • p))
        refine congrArg F.hom.1 (Eq.trans (congrArg (fun y => t y p) ?_)
          (tmulHom_smul (M := ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u)) m
            (unop (φ a)) p))
        show a • m = unop (φ (unop (φ a))) • m
        rw [hφinv] }
    fun n m hm j p hp => ?_), fun _ _ => rfl⟩
  exact F.hom.2 _ _ (AddSubgroup.subset_closure ⟨n, j, m, hm, p, hp, add_comm n j, rfl⟩)

include hφinv hψinv in
/-- A map to the maps out of `P` gives a map out of a tensor product. -/
theorem exists_untranspose (M : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory)
    (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory)
    (g : M ⟶ (bimoduleHomFunctor φ hφ ψ hψ P).obj N) :
    ∃ F : (finiteBimoduleFunctor φ hφ ψ hψ P).obj M ⟶ N, ∀ m (p : P.carrier),
      F.hom.1 (bimoduleTmul φ hφ ψ hψ P M.obj m p) =
        asHomMap (g.hom.1 m) p := by
  let G : M.obj → (P.carrier →ₗ[Bᵐᵒᵖ] ((FoamCat.Webster.toRight ψ hψ).obj N.obj : Type u)) :=
    fun m => g.hom.1 m
  let L : BalancedTensorProduct A ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u) P.carrier →+
      N.obj := BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun m : ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u) =>
        AddMonoidHom.mk' (fun p : P.carrier => (show N.obj from G m p)) (map_add (G m)))
      fun m m' => AddMonoidHom.ext fun p =>
        DFunLike.congr_fun (congrArg asHomMap (map_add g.hom.1 m m')) p)
    fun m a p => by
      show G (unop (φ a) • (show M.obj from m)) p = G m (a • p)
      have hG : G (unop (φ a) • (show M.obj from m)) =
          (G m).comp (DistribSMul.toLinearMap Bᵐᵒᵖ P.carrier (unop (φ (unop (φ a))))) :=
        map_smul g.hom.1 (unop (φ a)) (show M.obj from m)
      rw [hG, hφinv]
      rfl
  have hL : ∀ (b : B) z, L (rightAct (ψ b) z) = b • L z := fun b z =>
    DFunLike.congr_fun (balanced_ext (f := L.comp (rightAct (ψ b)))
      (g := (DistribSMul.toAddMonoidHom N.obj.carrier b).comp L) fun m p => by
        show (show N.obj from G m (ψ b • p)) = b • (show N.obj from G m p)
        rw [map_smul]
        show AlgHom.opComm ψ (ψ b) • (show N.obj from G m p) = _
        exact congrArg (· • (show N.obj from G m p)) (hψinv b)) z
  refine ⟨ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
    { toFun := L, map_add' := map_add L, map_smul' := hL } fun n x hx => ?_), fun _ _ => rfl⟩
  show L x ∈ N.obj.deg n
  induction hx using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨a, b, m, hm, p, hp, rfl, rfl⟩ := h
    rw [add_comm a b]
    exact (g.hom.2 a m hm) b p hp
  | zero => exact (map_zero L).symm ▸ zero_mem (N.obj.deg n)
  | add x y _ _ hx hy => exact (map_add L x y).symm ▸ (N.obj.deg n).add_mem hx hy
  | neg x _ hx => exact (map_neg L x).symm ▸ (N.obj.deg n).neg_mem hx

/-- Two maps out of a tensor product agree when they do on elementary tensors. -/
theorem tensor_hom_ext {M : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory}
    {N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory}
    {F F' : (finiteBimoduleFunctor φ hφ ψ hψ P).obj M ⟶ N}
    (h : ∀ m p, F.hom.1 (bimoduleTmul φ hφ ψ hψ P M.obj m p) =
      F'.hom.1 (bimoduleTmul φ hφ ψ hψ P M.obj m p)) : F = F' :=
  ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun x => DFunLike.congr_fun
    (balanced_ext (A := A) (M := ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u))
      (P := P.carrier) (f := F.hom.1.toAddMonoidHom) (g := F'.hom.1.toAddMonoidHom) h) x)

/-- Two maps to the maps out of `P` agree when their values do. -/
theorem hom_bimoduleHom_ext {M : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory}
    {N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory}
    {g g' : M ⟶ (bimoduleHomFunctor φ hφ ψ hψ P).obj N}
    (h : ∀ m (p : P.carrier), asHomMap (g.hom.1 m) p =
      asHomMap (g'.hom.1 m) p) : g = g' :=
  ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun m => LinearMap.ext (h m))

/-- **The adjunction**: `Hom(M ⊗ P, N) ≅ Hom(M, Hom_B(P, N))`. -/
def bimoduleHomEquiv (M : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory)
    (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory) :
    ((finiteBimoduleFunctor φ hφ ψ hψ P).obj M ⟶ N) ≃+
      (M ⟶ (bimoduleHomFunctor φ hφ ψ hψ P).obj N) where
  toFun F := (exists_transpose φ hφ ψ hψ P hφinv hψinv M N F).choose
  invFun g := (exists_untranspose φ hφ ψ hψ P hφinv hψinv M N g).choose
  left_inv F := tensor_hom_ext φ hφ ψ hψ P fun m p =>
    ((exists_untranspose φ hφ ψ hψ P hφinv hψinv M N _).choose_spec m p).trans
      ((exists_transpose φ hφ ψ hψ P hφinv hψinv M N F).choose_spec m p)
  right_inv g := hom_bimoduleHom_ext φ hφ ψ hψ P fun m p =>
    ((exists_transpose φ hφ ψ hψ P hφinv hψinv M N _).choose_spec m p).trans
      ((exists_untranspose φ hφ ψ hψ P hφinv hψinv M N g).choose_spec m p)
  map_add' F F' := hom_bimoduleHom_ext φ hφ ψ hψ P fun m p =>
    ((exists_transpose φ hφ ψ hψ P hφinv hψinv M N (F + F')).choose_spec m p).trans
      (congrArg₂ (· + ·) ((exists_transpose φ hφ ψ hψ P hφinv hψinv M N F).choose_spec m p)
        ((exists_transpose φ hφ ψ hψ P hφinv hψinv M N F').choose_spec m p)).symm

/-- The value of the adjunction. -/
theorem bimoduleHomEquiv_apply {M : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory}
    {N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory}
    (F : (finiteBimoduleFunctor φ hφ ψ hψ P).obj M ⟶ N) (m : M.obj) (p : P.carrier) :
    asHomMap ((bimoduleHomEquiv φ hφ ψ hψ P hφinv hψinv M N F).hom.1 m) p =
      F.hom.1 (bimoduleTmul φ hφ ψ hψ P M.obj m p) :=
  (exists_transpose φ hφ ψ hψ P hφinv hψinv M N F).choose_spec m p

/-- The maps out of `P` vanish in low degrees with the module. -/
theorem exists_bimoduleHom_deg_eq_bot :
    ∃ r : ℤ, ∀ (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory) (t : ℤ),
      (∀ i, i ≤ t + r → N.obj.deg i = ⊥) →
        ((bimoduleHomFunctor φ hφ ψ hψ P).obj N).obj.deg t = ⊥ := by
  have : Module.Finite k (RestrictScalars k A (bimoduleLeftPart P)) := hP
  obtain ⟨S, hS⟩ := GradedModuleCatB.exists_degree_bound (bimoduleLeftPart P)
  obtain ⟨r, hr⟩ : ∃ r, ∀ n ∈ S, n ≤ r := S.bddAbove
  refine ⟨r, fun N t h => (AddSubgroup.eq_bot_iff_forall _).2 fun f hf => LinearMap.ext fun x => ?_⟩
  show asHomMap f x = 0
  refine Eq.trans (congrArg (asHomMap f) (hS x).symm) ((map_sum (asHomMap f) _ _).trans ?_)
  refine Finset.sum_eq_zero fun n hn => ?_
  have hmem := hf n _ (GradedModule.component_mem P.isInternal n x)
  rw [h (n + t) (by have := hr n hn; omega), AddSubgroup.mem_bot] at hmem
  exact hmem

/-- The maps out of a bimodule projective on the right keep exact sequences of modules exact. -/
theorem exists_bimoduleHom_lift [Module.Projective Bᵐᵒᵖ P.carrier]
    {S : ShortComplex (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory}
    (hS : Function.Exact S.f.hom.1 S.g.hom.1)
    (f : ((bimoduleHomFunctor φ hφ ψ hψ P).obj S.X₂).obj)
    (hf : ((bimoduleHomFunctor φ hφ ψ hψ P).map S.g).hom.1 f = 0) :
    ∃ h, ((bimoduleHomFunctor φ hφ ψ hψ P).map S.f).hom.1 h = f := by
  let F : P.carrier →ₗ[Bᵐᵒᵖ] ((FoamCat.Webster.toRight ψ hψ).obj S.X₂.obj : Type u) := f
  let i := ((FoamCat.Webster.toRight ψ hψ).map S.f.hom).1
  have hr : ∀ x, F x ∈ LinearMap.range i := fun x => (hS (show S.X₂.obj from F x)).1
    (LinearMap.congr_fun (f := ((FoamCat.Webster.toRight ψ hψ).map S.g.hom).1.comp F) hf x)
  obtain ⟨h, hh⟩ := Module.projective_lifting_property i.rangeRestrict
    (F.codRestrict (LinearMap.range i) hr) i.surjective_rangeRestrict
  exact ⟨h, LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun hh x)⟩

variable {P} {P' : GradedBimodule 𝒜 ℬ ℤ} [hP' : Module.Finite k (RestrictScalars k A P'.carrier)]

/-- The transformation of tensor products of a map of bimodules. -/
def bimoduleTensorMap (u : P ⟶ P') :
    finiteBimoduleFunctor φ hφ ψ hψ P ⟶ finiteBimoduleFunctor φ hφ ψ hψ P' where
  app M := ObjectProperty.homMk ((toLeft ψ hψ).map ((tensorNatTrans u).app
    ((FoamCat.Webster.toRight φ hφ).obj M.obj)))
  naturality _ _ f := ObjectProperty.hom_ext _ ((Functor.whiskerLeft
    (FoamCat.Webster.toRight φ hφ)
      (Functor.whiskerRight (tensorNatTrans u) (toLeft ψ hψ))).naturality f.hom)

/-- The transformation of maps out of bimodules of a map of bimodules. -/
def bimoduleHomMap (u : P ⟶ P') :
    bimoduleHomFunctor φ hφ ψ hψ P' ⟶ bimoduleHomFunctor φ hφ ψ hψ P where
  app N := haveI : Module.Finite k (RestrictScalars k B N.obj) := N.property
    ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
      { toFun := fun f => f.comp (toRightHom u).1
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun a f => LinearMap.ext fun x => by
          show asHomMap f (unop (φ a) • u.1 x) = asHomMap f (u.1 (unop (φ a) • x))
          rw [u.2.1] }
      fun t f hf j x hx => hf j _ (u.2.2.2 j x hx))
  naturality _ _ _ := rfl

/-- The adjunction is natural in the bimodule. -/
theorem bimoduleHomEquiv_naturality_bimodule (u : P ⟶ P')
    (M : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory)
    (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory)
    (F : (finiteBimoduleFunctor φ hφ ψ hψ P').obj M ⟶ N) :
    bimoduleHomEquiv φ hφ ψ hψ P hφinv hψinv M N ((bimoduleTensorMap φ hφ ψ hψ u).app M ≫ F) =
      bimoduleHomEquiv φ hφ ψ hψ P' hφinv hψinv M N F ≫
        (bimoduleHomMap φ hφ ψ hψ u).app N :=
  hom_bimoduleHom_ext φ hφ ψ hψ P fun m p =>
    (bimoduleHomEquiv_apply φ hφ ψ hψ P hφinv hψinv _ m p).trans
      (bimoduleHomEquiv_apply φ hφ ψ hψ P' hφinv hψinv F m (u.1 p)).symm

end FloerLinks.Webster

end
