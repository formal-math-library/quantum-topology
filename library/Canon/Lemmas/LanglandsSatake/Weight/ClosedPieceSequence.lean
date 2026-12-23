import Canon.Lemmas.LanglandsStatement.DeRhamStrata

/-!
# The sequence of an open piece of a closed subset in compactly supported cohomology

For a closed subset `Z'` and a piece `Z` of it with closed complement `B`, extension by zero from
`Z` followed by restriction to `B` vanishes, and where a natural duality makes the maps commuting
with the endomorphisms of each part of the structure module all the functionals, the classes of
`Z'` that vanish on `B` are those extended from `Z`.

## Main results

* `LanglandsSatake.compactDeRhamMap_comp_restriction`: the composite vanishes.
* `LanglandsSatake.exact_compactDeRhamMap_restriction`: exactness.
-/

noncomputable section

universe w u

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry LanglandsStatement DerivedCategory

namespace LanglandsSatake

section

universe t w' v

variable {k : Type t} [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w'} C]

/-- Precomposition with zero is zero. -/
theorem intExt_precomp_zero {A B : C} (Y : C) (i : ℤ) :
    IntExt.precomp (k := k) (0 : A ⟶ B) Y i = 0 :=
  LinearMap.ext fun b => funext fun m => by simp [IntExt.precomp]

/-- For a short exact sequence, the extensions of the middle that vanish on the first object are
those of the last one. -/
private theorem exists_intExt_precomp_eq {S : ShortComplex C} (hS : S.ShortExact) (Y : C) {i : ℤ}
    {b : IntExt S.X₂ Y i} (hb : IntExt.precomp (k := k) S.f Y i b = 0) :
    ∃ c, IntExt.precomp (k := k) S.g Y i c = b := by
  choose c hc using fun m => Ext.contravariant_sequence_exact₂ hS Y (b m) (congrFun hb m)
  exact ⟨c, funext hc⟩

section

variable {K : Type*} [CommRing K] (hK : IsField K) {V V' V'' T : Type*} [AddCommMonoid V]
  [Module K V] [AddCommMonoid V'] [Module K V'] [AddCommMonoid V''] [Module K V'']
  [AddCommMonoid T] [Module K T]

include hK in
/-- A functional that vanishes on the kernel of a linear map factors through the map. -/
private theorem exists_functional_comp_eq (F : V' →ₗ[K] V) (φ : Module.Dual K V')
    (h : ∀ b, F b = 0 → φ b = 0) : ∃ η : Module.Dual K V, η.comp F = φ := by
  let := hK.toField
  let := Module.addCommMonoidToAddCommGroup K (M := V)
  let := Module.addCommMonoidToAddCommGroup K (M := V')
  have hφ : φ ∈ (LinearMap.ker F).dualAnnihilator := (Submodule.mem_dualAnnihilator φ).2 h
  rwa [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ

include hK in
/-- If the maps of two classes to `T` are the functionals, through `τ`, then a map of the second
class that vanishes on the kernel of a linear map is induced from the first. -/
private theorem exists_restriction_eq {τ : T →ₗ[K] K} {P : Submodule K (V →ₗ[K] T)}
    {P' : Submodule K (V' →ₗ[K] T)} {l : P →ₗ[K] Module.Dual K V}
    {l' : P' →ₗ[K] Module.Dual K V'} (hl : Function.Bijective l) (hl' : Function.Bijective l')
    (h : ∀ φ b, l φ b = τ (φ.1 b)) (h' : ∀ φ b, l' φ b = τ (φ.1 b)) {F : V' →ₗ[K] V}
    {G : V'' →ₗ[K] V'} (hF : ∀ b, F b = 0 → ∃ c, G c = b) {r : P →ₗ[K] P'}
    (hr : ∀ ψ b, (r ψ).1 b = ψ.1 (F b)) {φ : P'} (hφ : φ.1.comp G = 0) : ∃ ψ, r ψ = φ := by
  obtain ⟨η, hη⟩ := exists_functional_comp_eq hK F (l' φ) fun b hb => by
    obtain ⟨c, rfl⟩ := hF b hb
    exact (h' _ _).trans ((congrArg τ (LinearMap.congr_fun hφ c)).trans (map_zero τ))
  obtain ⟨ψ, rfl⟩ := hl.2 η
  refine ⟨ψ, hl'.1 (LinearMap.ext fun b => ?_)⟩
  rw [← hη, h', hr]
  exact (h _ _).symm

end

end

attribute [local instance] SheafOfModules.hasExt

section

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{u} (SheafOfModules.{u} R)] {Z Z' : Set T} {hZ : IsLocallyClosed Z}
  {hZ' : IsLocallyClosed Z'} {B : Set T} {hB : IsLocallyClosed B}

/-- For a perfect trace, a class of the middle of a short exact sequence of extensions by zero
that vanishes on the quotient comes from the first. -/
theorem exists_equivariantMap_eq {O : SheafOfModules.{u} R} {n : ℕ}
    (τ : Ext.{u} O O (2 * n) →ₗ[k] k)
    (hτ : Function.Bijective ((yonedaMap k O (2 * n) O (2 * n) 0 (add_zero _)).compr₂ τ))
    (f : extendByZero (R := R) hZ ⟶ extendByZero hZ')
    (g : extendByZero (R := R) hZ' ⟶ extendByZero hB) (M : SheafOfModules.{u} R)
    {h0 : f.app M ≫ g.app M = 0} (hS : (ShortComplex.mk (f.app M) (g.app M) h0).ShortExact)
    {j : ℤ} (φ : SupportDual.equivariant (k := k) O M hZ' n j)
    (hφ : φ.1.comp (IntExt.precomp (k := k) (g.app M) O ((n : ℤ) - j)) = 0) :
    ∃ ψ, ((SupportDual.equivariantMap (k := k) O f n j).app M).hom ψ = φ := by
  exact exists_restriction_eq (Field.toIsField k) (SupportDual.bijective_functional τ hτ hZ j)
    (SupportDual.bijective_functional τ hτ hZ' j) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ hb => exists_intExt_precomp_eq hS O hb) (fun _ _ => rfl) hφ

end

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsProper X.hom] {Z Z' : Set X.left}

omit [CharZero k] [Smooth X.hom] [IsProper X.hom] in
/-- A closed part of a closed subset has the coborder of everything. -/
theorem coborder_subset_of_isClosed (hZ' : IsClosed Z') (hopen : IsClosed (Z' \ Z)) :
    coborder Z' ⊆ coborder (Z' \ Z) := by
  rw [coborder_eq_univ_iff.2 hZ', coborder_eq_univ_iff.2 hopen]

/-- Restriction of compactly supported cohomology from a closed subset to the closed complement of
a piece of it. -/
abbrev restrictionToRest (hZ' : IsClosed Z') (hopen : IsClosed (Z' \ Z)) (j : ℤ) :
    compactDeRham X hZ'.isLocallyClosed j ⟶ compactDeRham X hopen.isLocallyClosed j :=
  moduleProductMap fun n => SupportDual.equivariantMap (k := k)
    (R := differentialOperatorSheaf X) (structureModuleOfDim X n)
    (extendByZeroTrans hZ'.isLocallyClosed hopen.isLocallyClosed
      (coborder_subset_of_isClosed X hZ' hopen) (closure_mono Set.sdiff_subset)) n j

variable (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z') (hopen : IsClosed (Z' \ Z)) (j : ℤ)

/-- Extension by zero from a piece followed by restriction to the rest vanishes. -/
theorem compactDeRhamMap_comp_restriction :
    compactDeRhamMap X hZ hZ' hopen j ≫ restrictionToRest X hZ' hopen j = 0 := by
  refine NatTrans.ext (funext fun M => ?_)
  have h0 : (extendByZeroOpen (R := differentialOperatorSheaf X) hZ hZ' hopen).app M ≫
      (extendByZeroTrans hZ'.isLocallyClosed hopen.isLocallyClosed
        (coborder_subset_of_isClosed X hZ' hopen) (closure_mono Set.sdiff_subset)).app M = 0 :=
    comp_eq_zero_of_disjoint (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx)
  refine ModuleCat.hom_ext (LinearMap.ext fun φ => funext fun n =>
    Subtype.ext (LinearMap.ext fun b => ?_))
  change (φ n).1 (IntExt.precomp (k := k)
      ((extendByZeroOpen (R := differentialOperatorSheaf X) hZ hZ' hopen).app M) _ _
      (IntExt.precomp (k := k) ((extendByZeroTrans hZ'.isLocallyClosed hopen.isLocallyClosed
        (coborder_subset_of_isClosed X hZ' hopen) (closure_mono Set.sdiff_subset)).app M) _ _ b)) =
    0
  rw [← IntExt.precomp_comp, h0]
  rw [intExt_precomp_zero, LinearMap.zero_apply, map_zero]

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
  [P.IsClosedUnderIsomorphisms]
  (hO : ∀ n (a : ℤ), P (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦a⟧))
  (hd : ∀ n, HasNatDuality P k ((singleFunctor _ 0).obj (structureModuleOfDim X n))
    (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧))

include hO hd in
/-- **The sequence is exact in the middle**: the classes of the closed subset that vanish on the
rest are those extended by zero from the piece. -/
theorem exact_compactDeRhamMap_restriction (hsub : Z ⊆ Z')
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Function.Exact ((compactDeRhamMap X hZ hZ' hopen j).app M).hom
      ((restrictionToRest X hZ' hopen j).app M).hom := by
  intro φ
  constructor
  swap
  · rintro ⟨ψ, rfl⟩
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (compactDeRhamMap_comp_restriction X hZ hZ' hopen j) M) ψ
    exact h
  intro hφ
  let f := extendByZeroOpen (R := differentialOperatorSheaf X) hZ hZ' hopen
  let g := extendByZeroTrans (R := differentialOperatorSheaf X) hZ'.isLocallyClosed
    hopen.isLocallyClosed (coborder_subset_of_isClosed X hZ' hopen)
    (closure_mono Set.sdiff_subset)
  have hS := shortExact_of_isCanonical (f := f.app M) (g := g.app M)
    (isCanonical_extendByZeroOpen hZ hZ' hopen) (isCanonical_extendByZeroTrans _ _)
    (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx) (Set.union_sdiff_cancel hsub)
  have h : ∀ n, ∃ ψ, ((SupportDual.equivariantMap (k := k)
      (structureModuleOfDim X n) f n j).app M).hom ψ = φ n := fun n => by
    obtain ⟨τ, hτ, -⟩ := exists_perfect_yonedaMap P hO hd (hO n) n
    exact exists_equivariantMap_eq τ hτ f g M hS (φ n) (congrArg Subtype.val (congrFun hφ n))
  choose ψ hψ using h
  exact ⟨ψ, funext hψ⟩

end LanglandsSatake

end
