import Canon.LanglandsStatement.Satake.SatakeCategory
import Canon.Lemmas.CategoryTheory.StableSystem.Limits
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Biproduct
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure

/-!
# The Satake category has finite biproducts

At a level the objects of the Satake category contain the zero modules and are closed under
isomorphisms and biproducts: holonomic modules are, a biproduct vanishes where both modules do,
so on the complement of the union of the two families of Schubert varieties, and invariance
passes to biproducts. So the stable systems of such objects are closed under the levelwise
biproduct.

## Main results

* `MatrixRealisation.IsSatakeModule.biprod`, `MatrixRealisation.IsSatakeModule.of_iso`,
  `MatrixRealisation.isSatakeModule_of_zero`.
* `MatrixRealisation.hasFiniteBiproducts_satakeCategory`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry Opposite

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} {W : X.left.Opens}

/-- A module isomorphic to one vanishing on an open vanishes there. -/
theorem IsZeroOn.of_iso (e : M ≅ M') (h : IsZeroOn M W) : IsZeroOn M' W := fun V hV => by
  have := h V hV
  refine ⟨fun x y => ?_⟩
  have hl : ∀ z : DSections M' V, (e.hom.val.app (op V)).hom ((e.inv.val.app (op V)).hom z) = z :=
    fun z => congrArg (fun q : M' ⟶ M' => (q.val.app (op V)).hom z) e.inv_hom_id
  exact (hl x).symm.trans ((congrArg (e.hom.val.app (op V)).hom (this.elim _ _)).trans (hl y))

/-- A biproduct of modules vanishing on an open vanishes there. -/
theorem IsZeroOn.biprod [HasBinaryBiproduct M M'] (h : IsZeroOn M W) (h' : IsZeroOn M' W) :
    IsZeroOn (M ⊞ M') W := fun V hV => by
  have := h V hV
  have := h' V hV
  refine ⟨fun x y => ?_⟩
  refine (DModuleMap.biprod_section_eq V x).symm.trans
    (Eq.trans ?_ (DModuleMap.biprod_section_eq V y))
  exact congrArg₂ (· + ·) (congrArg _ ((h V hV).elim _ _)) (congrArg _ ((h' V hV).elim _ _))

end ClassicalLanglands

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X} {N : ℕ}
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

/-- Being an object at a level passes to isomorphic modules. -/
theorem IsSatakeModule.of_iso (e : M ≅ M') (h : ρ.IsSatakeModule P N M) :
    ρ.IsSatakeModule P N M' :=
  ⟨(IsHolonomicDModule (X := ρ.latticeAmbient N k)).prop_of_iso e h.1,
    h.2.1.imp fun _ hS V hV => (hS V hV).of_iso e, h.2.2.of_iso e⟩

/-- A zero module is an object at every level. -/
theorem isSatakeModule_of_zero (hM : IsZero M) : ρ.IsSatakeModule P N M :=
  ⟨isHolonomicDModule_of_isZero hM, ⟨∅, fun _ _ W _ => ⟨fun x y => sub_eq_zero.1
    (congrArg (fun g : M ⟶ M => (g.val.app (op W)).hom (x - y)) (hM.eq_of_src (𝟙 M) 0))⟩⟩,
    isInvariantAlong_of_zero _ _ hM⟩

/-- A biproduct of two objects at a level is an object. -/
theorem IsSatakeModule.biprod [HasBinaryBiproduct M M'] (h : ρ.IsSatakeModule P N M)
    (h' : ρ.IsSatakeModule P N M') : ρ.IsSatakeModule P N (M ⊞ M') := by
  classical
  obtain ⟨hM, ⟨S, hS⟩, hi⟩ := h
  obtain ⟨hM', ⟨S', hS'⟩, hi'⟩ := h'
  refine ⟨?_, ⟨S ∪ S', fun V hV => (hS V ?_).biprod (hS' V ?_)⟩, hi.biprod hi'⟩
  · exact isHolonomicDModule_of_shortExact
      (ShortComplex.Splitting.ofHasBinaryBiproduct M M').shortExact hM hM'
  · exact hV.mono_right (Set.biUnion_subset_biUnion_left
      (fun l hl => Finset.mem_union_left _ hl))
  · exact hV.mono_right (Set.biUnion_subset_biUnion_left
      (fun l hl => Finset.mem_union_right _ hl))

variable (ρ P)

/-- Systems of objects are closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_isSatakeSystem :
    (ρ.IsSatakeSystem P).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨m, hm⟩
    obtain ⟨l, hl⟩ := StableSystemCat.exists_iso_of_iso e
    exact ⟨max m l, fun n hn =>
      (hm n ((le_max_left _ _).trans hn)).of_iso (hl n ((le_max_right _ _).trans hn)).some⟩

/-- The Satake category has finite biproducts, formed levelwise. -/
theorem hasFiniteBiproducts_satakeCategory : HasFiniteBiproducts (ρ.SatakeCategory P) := by
  let S := StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k)
  have hb : HasBinaryBiproducts (ρ.SatakeCategory P) := ⟨fun A B => by
    have hAB : ρ.IsSatakeSystem P (StableSystemCat.biprodBicone A.obj B.obj).pt := by
      obtain ⟨m, hm⟩ := A.property
      obtain ⟨l, hl⟩ := B.property
      exact ⟨max m l, fun n hn =>
        (hm n ((le_max_left _ _).trans hn)).biprod (hl n ((le_max_right _ _).trans hn))⟩
    let b := StableSystemCat.biprodBicone A.obj B.obj
    let c : BinaryBicone A B :=
      { pt := ⟨b.pt, hAB⟩
        fst := ObjectProperty.homMk b.fst
        snd := ObjectProperty.homMk b.snd
        inl := ObjectProperty.homMk b.inl
        inr := ObjectProperty.homMk b.inr
        inl_fst := ObjectProperty.hom_ext _ b.inl_fst
        inl_snd := ObjectProperty.hom_ext _ b.inl_snd
        inr_fst := ObjectProperty.hom_ext _ b.inr_fst
        inr_snd := ObjectProperty.hom_ext _ b.inr_snd }
    refine HasBinaryBiproduct.mk ⟨c, isBinaryBilimitOfTotal c (ObjectProperty.hom_ext _ ?_)⟩
    exact IsBilimit.binary_total (StableSystemCat.isBilimitBiprodBicone A.obj B.obj)⟩
  have hz : ρ.IsSatakeSystem P (StableSystem.zeroSystem : S) :=
    ⟨0, fun n _ => isSatakeModule_of_zero (isZero_zero _)⟩
  have : HasZeroObject (ρ.SatakeCategory P) :=
    ⟨⟨⟨_, hz⟩, (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _
      ((IsZero.iff_id_eq_zero _).1 (StableSystemCat.isZero_zeroSystem (R := k))))⟩⟩
  have : HasFiniteProducts (ρ.SatakeCategory P) := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

end LanglandsStatement.MatrixRealisation

end
