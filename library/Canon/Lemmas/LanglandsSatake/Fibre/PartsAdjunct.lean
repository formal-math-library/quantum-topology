import Canon.Lemmas.LanglandsSatake.Fibre.ClassAction
import Canon.Lemmas.LanglandsSatake.Fibre.LowestFactor

/-!
# Families into parts adjunct to maps into a direct image

Let `F` be exact with a right adjoint `R` on derived categories and `N` a finite sum of parts with
degrees `j`. The adjunct of `a : L ⟶ R (⨁ N k [j k])` is a family `Ψ` of classes out of `F L` with
those degrees. Then `x ↦ F x · Ψ` is injective on families when composition with `a` is injective
in each degree, and when `a` is the lowest cohomology every family of one degree more out of the
image of a module without maps to the next cohomology is a class of degree one followed by `Ψ`.

## Main results

* `LanglandsSatake.exists_partsClasses_adjunct`
* `LanglandsSatake.injective_gradedComp_of_adjunct`
* `LanglandsSatake.exists_partsClasses_injective`
* `LanglandsSatake.exists_gradedSingle_comp_eq`
-/

universe u u' v v' t t' w w'

open CategoryTheory Limits Pretriangulated DerivedCategory CategoryTheory.Abelian

noncomputable section

namespace LanglandsSatake

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]
  {C : Type u'} [Category.{v'} C] [Abelian C] [HasExt.{w'} C]

section Components

variable {κ : Type} {N : κ → C} {bN : Bicone N} (j : κ → ℤ)

/-- A class followed by a family into parts raises the degrees of the parts. -/
theorem gradedSingle_comp_mem_partsClasses {P Q : C} {m : ℕ} (g : Ext P Q m)
    {Ψ : ∀ n, Ext Q bN.pt n} (hΨ : Ψ ∈ partsClasses bN j Q) :
    gradedComp (gradedSingle g) Ψ ∈ partsClasses bN (fun i => j i + m) P := fun n i h => by
  rcases Nat.lt_or_ge n m with hn | hn
  · rw [gradedSingle_gradedComp_eq_zero _ _ hn, Ext.zero_comp]
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [gradedSingle_gradedComp, Ext.comp_assoc_of_third_deg_zero,
      hΨ c i (fun hi => h (show j i + (m : ℤ) = _ by omega)), Ext.comp_zero]

variable [HasDerivedCategory.{t'} C]

/-- The components of a class followed by a family into parts. -/
theorem familyPart_gradedSingle_comp {P Q : C} {m : ℕ} (g : Ext P Q m)
    (Ψ : ∀ n, Ext Q bN.pt n) (i : κ) :
    familyPart bN (fun i => j i + m) (gradedComp (gradedSingle g) Ψ) i =
      g.hom.comp (familyPart bN j Ψ i) rfl := by
  by_cases hi : 0 ≤ j i
  · obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le hi
    rw [familyPart_eq_of_eq bN _ (n := m + c) (by omega), gradedSingle_gradedComp,
      familyPart_eq_of_eq bN j hc, Ext.comp_assoc_of_third_deg_zero, Ext.comp_hom,
      ShiftedHom.comp_assoc]
    omega
  · rw [familyPart, familyPart, dif_neg hi]
    split
    · next h =>
      rw [gradedSingle_gradedComp_eq_zero _ _ (by omega), Ext.zero_comp, Ext.zero_hom,
        ShiftedHom.zero_comp, ShiftedHom.comp_zero]
    · rw [ShiftedHom.comp_zero]

end Components

variable [HasDerivedCategory.{t} A] [HasDerivedCategory.{t'} C]
  (F : A ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {R : DerivedCategory C ⥤ DerivedCategory A} (adj : F.mapDerivedCategory ⊣ R)

/-- The maps from an object moved to a negative degree into `R Z` are those out of its image
into `Z` moved to that degree, compatibly with classes followed by an adjunct. -/
theorem exists_equiv_adjunct (O : A) (m : ℕ) (Z : DerivedCategory C) :
    ∃ e : (((singleFunctor A 0).obj O)⟦-(m : ℤ)⟧ ⟶ R.obj Z) ≃
        ((singleFunctor C 0).obj (F.obj O) ⟶ Z⟦(m : ℤ)⟧),
      ∀ L : A, ∃ e₁ : (((singleFunctor A 0).obj O)⟦-(m : ℤ)⟧ ⟶ (singleFunctor A 0).obj L) ≃
          Ext O L m, ∀ a y, e (y ≫ a) = ((e₁ y).mapExactFunctor F).hom ≫
            ((F.mapDerivedCategorySingleFunctor 0).inv.app L ≫
              (adj.homEquiv _ _).symm a)⟦(m : ℤ)⟧' := by
  let ι := F.mapDerivedCategorySingleFunctor 0
  let Y := ((singleFunctor A 0).obj O)⟦-(m : ℤ)⟧
  let u : Y⟦(m : ℤ)⟧ ≅ (singleFunctor A 0).obj O :=
    (shiftEquiv (DerivedCategory A) (m : ℤ)).counitIso.app _
  let w := (F.mapDerivedCategory.commShiftIso (m : ℤ)).app Y
  let f : F.mapDerivedCategory.obj Y⟦(m : ℤ)⟧ ≅ (singleFunctor C 0).obj (F.obj O) :=
    w.symm ≪≫ F.mapDerivedCategory.mapIso u ≪≫ ι.app O
  refine ⟨(adj.homEquiv _ _).symm.trans
    ((shiftEquiv (DerivedCategory C) (m : ℤ)).fullyFaithfulFunctor.homEquiv.trans f.homFromEquiv),
    fun L => ⟨(((shiftEquiv (DerivedCategory A) (m : ℤ)).fullyFaithfulFunctor.homEquiv).trans
      u.homFromEquiv).trans Ext.homEquiv.symm, fun a y => ?_⟩⟩
  have hy : (Ext.homEquiv.symm (u.inv ≫ y⟦(m : ℤ)⟧' ) : Ext O L m).hom = u.inv ≫ y⟦(m : ℤ)⟧' :=
    Ext.homEquiv.apply_symm_apply _
  have hn := (F.mapDerivedCategory.commShiftIso (m : ℤ)).hom.naturality y
  dsimp at hn
  change f.inv ≫ ((adj.homEquiv _ _).symm (y ≫ a))⟦(m : ℤ)⟧' =
    ((Ext.homEquiv.symm (u.inv ≫ y⟦(m : ℤ)⟧' ) : Ext O L m).mapExactFunctor F).hom ≫ _
  rw [Ext.mapExactFunctor_hom, hy, adj.homEquiv_naturality_left_symm]
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn]
  simp [f, w, ι, Y, ← Functor.map_comp_assoc]

variable {κ : Type} [Fintype κ] {N : κ → C} {bN : Bicone N} (hbN : bN.IsBilimit) (j : κ → ℤ)
  {L : A} (a : (singleFunctor A 0).obj L ⟶
    R.obj (⨁ fun i => ((singleFunctor C 0).obj (N i))⟦j i⟧))

include hbN in
omit [HasExt.{w} A] in
/-- **The family of a map into a direct image.** -/
theorem exists_partsClasses_adjunct : ∃ Ψ ∈ partsClasses bN j (F.obj L),
    biproduct.lift (familyPart bN j Ψ) =
      (F.mapDerivedCategorySingleFunctor 0).inv.app L ≫ (adj.homEquiv _ _).symm a := by
  obtain ⟨Ψ, hΨ, h⟩ := (bijOn_familyPart (P := F.obj L) j hbN).surjOn (Set.mem_univ fun i =>
    ((F.mapDerivedCategorySingleFunctor 0).inv.app L ≫ (adj.homEquiv _ _).symm a) ≫
      biproduct.π _ i)
  exact ⟨Ψ, hΨ, biproduct.hom_ext _ _ fun i => by simpa using congr_fun h i⟩

variable {Ψ : ∀ n, Ext (F.obj L) bN.pt n} (hΨ : Ψ ∈ partsClasses bN j (F.obj L))
  (ha : biproduct.lift (familyPart bN j Ψ) =
    (F.mapDerivedCategorySingleFunctor 0).inv.app L ≫ (adj.homEquiv _ _).symm a)

omit [HasExt.{w'} C] in
/-- Maps into a biproduct moved to a degree agree when their components do. -/
theorem hom_ext_shift_biproduct {P : DerivedCategory C} {Z : κ → DerivedCategory C} (m : ℤ)
    {f g : P ⟶ (⨁ Z)⟦m⟧}
    (h : ∀ i, f ≫ (biproduct.π Z i)⟦m⟧' = g ≫ (biproduct.π Z i)⟦m⟧' ) : f = g := by
  classical
  have e : 𝟙 ((⨁ Z)⟦m⟧) =
      ∑ i, (biproduct.π Z i)⟦m⟧' ≫ (biproduct.ι Z i)⟦m⟧' := by
    rw [← (shiftFunctor (DerivedCategory C) m).map_id,
      ← IsBilimit.total (biproduct.isBilimit Z), Functor.map_sum]
    exact Finset.sum_congr rfl fun i _ => Functor.map_comp _ _ _
  rw [← Category.comp_id f, ← Category.comp_id g, e, Preadditive.comp_sum, Preadditive.comp_sum]
  simp only [reassoc_of% h]

include ha in
omit [HasExt.{w} A] in
/-- The adjunct of a class followed by a map is the class followed by the family. -/
theorem hom_comp_adjunct_eq {P : C} {m : ℕ} (g : Ext P (F.obj L) m) (i : κ) :
    g.hom ≫ ((F.mapDerivedCategorySingleFunctor 0).inv.app L ≫
      (adj.homEquiv _ _).symm a)⟦(m : ℤ)⟧' ≫ (biproduct.π _ i)⟦(m : ℤ)⟧' ≫
        (shiftFunctorAdd' (DerivedCategory C) (j i) (m : ℤ) _ rfl).inv.app _ =
      familyPart bN (fun i => j i + m) (gradedComp (gradedSingle g) Ψ) i := by
  rw [familyPart_gradedSingle_comp, ← ha, ShiftedHom.comp, ← Functor.map_comp_assoc,
    biproduct.lift_π]

include adj hΨ ha in
/-- **Injectivity on families.** If composition with `a` is injective in each degree, so is
`x ↦ F x · Ψ` on families of classes. -/
theorem injective_gradedComp_of_adjunct (O : A)
    (h : ∀ m : ℕ, Function.Injective fun y :
      ((singleFunctor A 0).obj O)⟦-(m : ℤ)⟧ ⟶ (singleFunctor A 0).obj L => y ≫ a) :
    Function.Injective fun x : ∀ m, Ext O L m => gradedComp (gradedMap F x) Ψ := by
  intro x x' hx
  funext m
  have hs : ∀ (x : ∀ m, Ext O L m) (i : κ) (c : ℕ), j i = c →
      (gradedComp (gradedMap F x) Ψ (m + c)).comp (Ext.mk₀ (bN.π i)) (add_zero _) =
        (gradedComp (gradedSingle ((x m).mapExactFunctor F)) Ψ (m + c)).comp
          (Ext.mk₀ (bN.π i)) (add_zero _) := fun x i c hc => by
    rw [gradedComp_eq, finset_sum_comp, Finset.sum_eq_single (m, c) (fun p hp hne => ?_)
      (fun h => absurd (Finset.mem_antidiagonal.2 rfl) h), compIn, dif_pos rfl,
      gradedSingle_gradedComp]
    · rfl
    · have hp' := Finset.mem_antidiagonal.1 hp
      rw [compIn, dif_pos hp', Ext.comp_assoc_of_third_deg_zero,
        hΨ p.2 i (fun hi => hne (Prod.ext (by dsimp only at hp' ⊢; omega)
          (by dsimp only; omega))), Ext.comp_zero]
  have hcomp : ∀ i, familyPart bN (fun i => j i + m)
      (gradedComp (gradedSingle ((x m).mapExactFunctor F)) Ψ) i =
      familyPart bN (fun i => j i + m)
        (gradedComp (gradedSingle ((x' m).mapExactFunctor F)) Ψ) i := fun i => by
    by_cases hi : 0 ≤ j i
    · obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le hi
      rw [familyPart_eq_of_eq bN _ (n := m + c) (by omega),
        familyPart_eq_of_eq bN _ (n := m + c) (by omega), ← hs x i c hc, ← hs x' i c hc]
      dsimp only at hx
      rw [hx]
    · have h0 : familyPart bN j Ψ i = 0 := by rw [familyPart, dif_neg hi]
      rw [familyPart_gradedSingle_comp, familyPart_gradedSingle_comp, h0, ShiftedHom.comp_zero,
        ShiftedHom.comp_zero]
  obtain ⟨e, he⟩ := exists_equiv_adjunct F adj O m
    (⨁ fun i => ((singleFunctor C 0).obj (N i))⟦j i⟧)
  obtain ⟨e₁, he₁⟩ := he L
  obtain ⟨y, hy⟩ := e₁.surjective (x m)
  obtain ⟨y', hy'⟩ := e₁.surjective (x' m)
  rw [← hy, ← hy']
  refine congrArg e₁ (h m (e.injective (hom_ext_shift_biproduct _ fun i => ?_)))
  refine (cancel_mono ((shiftFunctorAdd' (DerivedCategory C) (j i) (m : ℤ) _ rfl).inv.app _)).1 ?_
  rw [he₁, he₁, hy, hy']
  simp only [Category.assoc]
  rw [hom_comp_adjunct_eq F adj j a ha, hom_comp_adjunct_eq F adj j a ha]
  exact hcomp i

include adj hbN in
/-- **The family of a map into an object isomorphic to a direct image of parts** moves classes
injectively where following by the map does. -/
theorem exists_partsClasses_injective {G : DerivedCategory A}
    (e : R.obj (⨁ fun i => ((singleFunctor C 0).obj (N i))⟦j i⟧) ≅ G)
    (b : (singleFunctor A 0).obj L ⟶ G) :
    ∃ Ψ ∈ partsClasses bN j (F.obj L), ∀ O : A,
      (∀ m : ℕ, Function.Injective fun y :
        ((singleFunctor A 0).obj O)⟦-(m : ℤ)⟧ ⟶ (singleFunctor A 0).obj L => y ≫ b) →
      Function.Injective fun x : ∀ m, Ext O L m => gradedComp (gradedMap F x) Ψ := by
  obtain ⟨Ψ, hΨ, ha⟩ := exists_partsClasses_adjunct F adj hbN j (b ≫ e.inv)
  exact ⟨Ψ, hΨ, fun O h => injective_gradedComp_of_adjunct F adj j (b ≫ e.inv) hΨ ha O
    fun m y y' hy => h m ((cancel_mono e.inv).1 (by simpa only [Category.assoc] using hy))⟩

include adj hbN hΨ ha in
/-- **One degree above the lowest.** When `a` is the lowest cohomology, a family of one degree
more out of `F L'` is a class of degree one followed by `Ψ`, for `L'` without maps to the
cohomology in degree one. -/
theorem exists_gradedSingle_comp_eq
    [(R.obj (⨁ fun i => ((singleFunctor C 0).obj (N i))⟦j i⟧)).IsGE 0]
    (hiso : IsIso ((homologyFunctor A 0).map a)) {L' : A}
    (hL : ∀ g : L' ⟶ (homologyFunctor A 1).obj
      (R.obj (⨁ fun i => ((singleFunctor C 0).obj (N i))⟦j i⟧)), g = 0)
    {Φ : ∀ n, Ext (F.obj L') bN.pt n}
    (hΦ : Φ ∈ partsClasses bN (fun i => j i + 1) (F.obj L')) :
    ∃ g : Ext L' L 1, gradedComp (gradedSingle (g.mapExactFunctor F)) Ψ = Φ := by
  classical
  let Z : κ → DerivedCategory C := fun i => ((singleFunctor C 0).obj (N i))⟦j i⟧
  let v : ∀ i, (((singleFunctor C 0).obj (N i))⟦j i⟧)⟦((1 : ℕ) : ℤ)⟧ ≅
      ((singleFunctor C 0).obj (N i))⟦j i + ((1 : ℕ) : ℤ)⟧ :=
    fun i => ((shiftFunctorAdd' (DerivedCategory C) (j i) _ _ rfl).app _).symm
  let W : (singleFunctor C 0).obj (F.obj L') ⟶ (⨁ Z)⟦((1 : ℕ) : ℤ)⟧ :=
    ∑ i, (familyPart bN (fun i => j i + ((1 : ℕ) : ℤ)) Φ i ≫ (v i).inv) ≫
      (biproduct.ι Z i)⟦((1 : ℕ) : ℤ)⟧'
  have hW : ∀ i, W ≫ (biproduct.π Z i)⟦((1 : ℕ) : ℤ)⟧' ≫ (v i).hom =
      familyPart bN (fun i => j i + ((1 : ℕ) : ℤ)) Φ i := fun i => by
    simp only [W, Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_eq_single i (fun i' _ hi => ?_) (by simp)]
    · rw [← Functor.map_comp_assoc, biproduct.ι_π_self, (shiftFunctor (DerivedCategory C) _).map_id, Category.id_comp,
        Iso.inv_hom_id, Category.comp_id]
    · rw [← Functor.map_comp_assoc, biproduct.ι_π_ne _ hi, Functor.map_zero, zero_comp,
        comp_zero, comp_zero]
  obtain ⟨e, he⟩ := exists_equiv_adjunct F adj L' 1 (⨁ Z)
  obtain ⟨e₁, he₁⟩ := he L
  let Z' := ((singleFunctor A 0).obj L')⟦-((1 : ℕ) : ℤ)⟧
  let c : Z'⟦(1 : ℤ)⟧ ≅ (singleFunctor A 0).obj L' :=
    (shiftEquiv (DerivedCategory A) (1 : ℤ)).counitIso.app _
  let y : Z' ⟶ R.obj (⨁ Z) := e.symm W
  obtain ⟨z, hz⟩ := surjective_comp_shift_of_lowest a hiso hL (c.inv ≫ y⟦(1 : ℤ)⟧' )
  obtain ⟨z', hz'⟩ := (shiftFunctor (DerivedCategory A) (1 : ℤ)).map_surjective (c.hom ≫ z)
  have hzy : z' ≫ a = y := (shiftFunctor (DerivedCategory A) (1 : ℤ)).map_injective (by
    dsimp only at hz ⊢
    rw [Functor.map_comp, hz', Category.assoc, hz, Iso.hom_inv_id_assoc])
  refine ⟨e₁ z', (bijOn_familyPart _ hbN).injOn
    (gradedSingle_comp_mem_partsClasses j _ hΨ) hΦ (funext fun i => ?_)⟩
  refine Eq.trans ?_ (hW i)
  rw [← hom_comp_adjunct_eq F adj j a ha, ← Category.assoc, ← he₁, hzy, Equiv.apply_symm_apply]
  simp [v, Z]

end LanglandsSatake

end
