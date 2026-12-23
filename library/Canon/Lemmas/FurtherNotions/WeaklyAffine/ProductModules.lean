import Canon.Lemmas.DerivedGeometry.DGModule.ModuleCategoryBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.HomotopicRestriction
import Canon.Lemmas.DerivedGeometry.SupportConditions.StageRetract
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy

/-!
# Maps to the free module of rank one over a product

Let a dg algebra be the product of algebras `B n`, and `S n ⟶ B n` maps of dg algebras that are
bijective on homology.  Then the homotopy classes of maps from a semifree module to the free module
of rank one are the families of such classes over the algebras `S n`.

## Main results

* `FurtherNotions.exists_map_baseChange_eq`: a family of classes comes from a class.
* `FurtherNotions.eq_id_of_map_baseChange_eq`: the identity is determined by its family.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.DGModule SSet Simplicial
open InfinityCat.SegalFibration (mapHo)

namespace FurtherNotions

section

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} {ι : Type*}

/-- Maps out of a semifree module to the factors of a product, taken degree by degree, come from a
map to the product. -/
theorem exists_hom_comp_eq {M : SemifreeModule A} {U : DGModule A} {N : ι → DGModule A}
    (ε : ∀ n, U ⟶ N n)
    (hε : ∀ (d : ℤ) (y : ∀ n, (N n).carrier), (∀ n, y n ∈ (N n).deg d) →
      ∃! x, x ∈ U.deg d ∧ ∀ n, (ε n).toLinearMap x = y n)
    (g : ∀ n, M.toDGModule ⟶ N n) : ∃ f : M.toDGModule ⟶ U, ∀ n, f ≫ ε n = g n := by
  choose v hv using fun i => (hε (M.degree i) (fun n => (g n).toLinearMap (M.gen i).val)
    fun n => (g n).map_mem (M.gen_mem i)).exists
  have hd (i) : U.d (v i) = M.extend U v (M.differential i) := by
    refine (hε (M.degree i - 1) (fun n => (N n).d ((g n).toLinearMap (M.gen i).val))
      fun n => (N n).d_mem ((g n).map_mem (M.gen_mem i))).unique
        ⟨U.d_mem (hv i).1, fun n => ?_⟩ ⟨M.extend_mem (fun j => (hv j).1)
          fun j => M.differential_mem i j, fun n => ?_⟩
    · rw [(ε n).map_d, (hv i).2]
    · rw [M.d_apply_gen (g n) i]
      refine (Finsupp.apply_linearCombination _ _ _ _).trans ?_
      exact congrArg (fun w => Finsupp.linearCombination A.carrier w (M.differential i))
        (funext fun j => (hv j).2 n)
  exact ⟨M.lift v (fun i => (hv i).1) hd, fun n => M.hom_ext fun i =>
    (congrArg (ε n).toLinearMap (M.lift_gen _ _ _ i)).trans ((hv i).2 n)⟩

end

open SemifreeModule

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section

variable {S B : CommDGAlgCat.{u} k} {π : S ⟶ B}

/-- Maps out of a semifree module that agree after a change of the algebra by a map bijective on
homology are homotopic. -/
theorem homClass_eq_of_comp_reduce (hπ : IsHomologyBijective π) {P W : SemifreeModule S.obj}
    {f g : P.toDGModule ⟶ W.toDGModule}
    (h : homClass (homCycleOfHom (f ≫ toBaseChangeHom π.hom W)) =
      homClass (homCycleOfHom (g ≫ toBaseChangeHom π.hom W))) :
    homClass (homCycleOfHom f) = homClass (homCycleOfHom g) := by
  have hp := quasiIsomorphisms_toBaseChangeHom_of_isHomologyBijective hπ W
  have hq := isQuasiIsoMap_of_homology (homCycleOfHom (toBaseChangeHom π.hom W))
    (fun n y hy => (hp n).1 y hy) fun n x hx hb => (hp n).2 x hx hb
  refine (SemifreeModule.homComp_bijective (F := P) hq 0).1 ?_
  rw [homClass_comp, homClass_comp] at h
  exact h

end

section

variable {ι : Type*} {G : CommDGAlgCat.{u} k} {S B : ι → CommDGAlgCat.{u} k} {φ : ∀ n, G ⟶ S n}
  {π : ∀ n, S n ⟶ B n}

variable (φ π) in
/-- The map from the free module of rank one to that over a factor. -/
noncomputable abbrev toFactor (n : ι) : (unit G.obj).toDGModule ⟶
    ((((unit G.obj).baseChange (φ n).hom).baseChange (π n).hom).toDGModule.restrictScalars
      (π n).hom).restrictScalars (φ n).hom :=
  toBaseChangeHom (φ n).hom (unit G.obj) ≫
    restrictHom (φ n).hom (toBaseChangeHom (π n).hom ((unit G.obj).baseChange (φ n).hom))

variable (hG : ∀ (d : ℤ) (y : ∀ n, (B n).obj.carrier), (∀ n, y n ∈ (B n).obj.deg d) →
    ∃! x, x ∈ G.obj.deg d ∧ ∀ n, (π n).hom.toAlgHom ((φ n).hom.toAlgHom x) = y n)

include hG

omit [Algebra ℚ k] in
/-- The free module of rank one over a product is the product of those over the factors. -/
theorem existsUnique_toFactor (d : ℤ)
    (y : ∀ n, (((unit G.obj).baseChange (φ n).hom).baseChange (π n).hom).toDGModule.carrier)
    (hy : ∀ n, y n ∈
      (((unit G.obj).baseChange (φ n).hom).baseChange (π n).hom).toDGModule.deg d) :
    ∃! x, x ∈ (unit G.obj).toDGModule.deg d ∧ ∀ n, (toFactor φ π n).toLinearMap x = y n := by
  let y' n : PUnit.{u + 1} →₀ (B n).obj.carrier := y n
  obtain ⟨c, ⟨hc, hcy⟩, huniq⟩ := hG (d - 0) (fun n => y' n PUnit.unit) fun n => hy n PUnit.unit
  refine ⟨Finsupp.single PUnit.unit c, ⟨(unit G.obj).single_mem hc (sub_add_cancel _ _),
    fun n => ?_⟩, fun x hx => ?_⟩
  · exact Finsupp.ext fun i => (congrArg (fun z => (π n).hom.toAlgHom ((φ n).hom.toAlgHom z))
      Finsupp.single_eq_same).trans (hcy n)
  · exact Finsupp.ext fun i => (huniq _ ⟨hx.1 PUnit.unit, fun n =>
      DFunLike.congr_fun (show (_ : PUnit.{u + 1} →₀ (B n).obj.carrier) = y' n from hx.2 n)
        PUnit.unit⟩).trans Finsupp.single_eq_same.symm

omit [Algebra ℚ k] in
/-- An endomorphism of the free module of rank one over a product is the identity if it is
homotopic to the identity over the factors. -/
theorem eq_id_of_baseChange_eq (hB : ∀ n, ∀ b ∈ (B n).obj.deg 1, b = 0)
    {f : (unit G.obj).toDGModule ⟶ (unit G.obj).toDGModule}
    (h : ∀ n, homClass (homCycleOfHom (SemifreeModule.baseChangeHom (φ n).hom f)) =
      homClass (homCycleOfHom (𝟙 _))) : f = 𝟙 _ := by
  refine (unit G.obj).hom_ext fun i => (existsUnique_toFactor hG 0 _ fun n =>
    (toFactor φ π n).map_mem ((unit G.obj).gen_mem i)).unique
      ⟨f.map_mem ((unit G.obj).gen_mem i), fun n => ?_⟩ ⟨(unit G.obj).gen_mem i, fun n => rfl⟩
  let W := (unit G.obj).baseChange (φ n).hom
  have h' : homClass (homCycleOfHom (SemifreeModule.baseChangeHom (φ n).hom f ≫
      toBaseChangeHom (π n).hom W)) = homClass (homCycleOfHom (toBaseChangeHom (π n).hom W)) := by
    rw [homClass_comp, h n, ← homClass_comp, Category.id_comp]
  obtain ⟨s, hs, hds⟩ := AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 h')
  have hs₀ : s (W.gen i).val = 0 := Finsupp.ext fun j => hB n _
    ((congrArg (fun m : ℤ => _ ∈ (B n).obj.deg m) (show (0 : ℤ) + (0 + 1) - 0 = 1 by norm_num)).mp
      (hs.1 (W.gen_mem i) j))
  have hd : W.toDGModule.d (W.gen i).val = 0 := (W.d_gen i).trans
    (Finsupp.mapRange_zero (hf := map_zero (φ n).hom.toAlgHom))
  have h₁ := DFunLike.congr_fun hds (W.gen i).val
  rw [homD_apply, hs₀, hd, map_zero, map_zero, smul_zero, sub_zero] at h₁
  have h₂ := sub_eq_zero.1 h₁.symm
  rw [← (unit G.obj).toBaseChange_gen (φ n).hom i] at h₂
  exact (congrArg (fun g => (g ≫ restrictHom (φ n).hom (toBaseChangeHom (π n).hom W)).toLinearMap
    ((unit G.obj).gen i).val) (toBaseChangeHom_naturality (φ n).hom f)).trans h₂

variable (hπ : ∀ n, IsHomologyBijective (π n))

include hπ

/-- **Maps to the free module of rank one over a product** are families of maps over the factors. -/
theorem exists_hom_baseChange_eq {M : SemifreeModule G.obj}
    (γ : ∀ n, (M.baseChange (φ n).hom).toDGModule ⟶
      ((unit G.obj).baseChange (φ n).hom).toDGModule) :
    ∃ f : M.toDGModule ⟶ (unit G.obj).toDGModule, ∀ n,
      homClass (homCycleOfHom (SemifreeModule.baseChangeHom (φ n).hom f)) =
        homClass (homCycleOfHom (γ n)) := by
  obtain ⟨f, hf⟩ := exists_hom_comp_eq (toFactor φ π) (existsUnique_toFactor hG) fun n =>
    toBaseChangeHom (φ n).hom M ≫ restrictHom (φ n).hom (γ n ≫ toBaseChangeHom (π n).hom _)
  refine ⟨f, fun n => homClass_eq_of_comp_reduce (hπ n) (congrArg
    (fun g => homClass (homCycleOfHom g)) ((M.baseChange (φ n).hom).hom_ext fun i => ?_))⟩
  rw [← M.toBaseChange_gen (φ n).hom i]
  exact (congrArg (fun g => (g ≫ restrictHom (φ n).hom (toBaseChangeHom (π n).hom _)).toLinearMap
    (M.gen i).val) (toBaseChangeHom_naturality (φ n).hom f)).symm.trans
      (congrArg (fun g => g.toLinearMap (M.gen i).val) (hf n))

end

/-- Maps between equal objects. -/
theorem eqToHom_comp_comp_eq_iff {C : Type*} [Category* C] {X X' Y Y' : C} (hX : X = X')
    (hY : Y = Y') {m : X' ⟶ Y'} {g : X ⟶ Y} :
    eqToHom hX ≫ m ≫ eqToHom hY.symm = g ↔ m = eqToHom hX.symm ≫ g ≫ eqToHom hY := by
  subst hX hY
  simp

variable {ι : Type*} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {S : ι → {R : CommDGAlgCat.{u} k // IsSemifree R}} {B : ι → CommDGAlgCat.{u} k}
  {φ : ∀ n, R.1 ⟶ (S n).1} {π : ∀ n, (S n).1 ⟶ B n}
  (hG : ∀ (d : ℤ) (y : ∀ n, (B n).obj.carrier), (∀ n, y n ∈ (B n).obj.deg d) →
    ∃! x, x ∈ R.1.obj.deg d ∧ ∀ n, (π n).hom.toAlgHom ((φ n).hom.toAlgHom x) = y n)

include hG

/-- In the homotopy category an endomorphism of the free module of rank one is the identity if it is
so over the factors. -/
theorem eq_id_of_map_baseChange_eq (hB : ∀ n, ∀ b ∈ (B n).obj.deg 1, b = 0)
    {s : (moduleCategory R) _⦋0⦌} (hs : s = moduleObject R (unit R.1.obj))
    {f : hoObj s ⟶ hoObj s} (h : ∀ n, (mapHo (moduleCategoryBaseChange (φ n))).map f = 𝟙 _) :
    f = 𝟙 _ := by
  subst hs
  obtain ⟨f, rfl⟩ := exists_moduleClass_eq f
  refine (congrArg moduleClass (eq_id_of_baseChange_eq hG hB fun n => ?_)).trans
    homMk_chainMapEdge_id
  have h₀ := congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject (φ n) (unit R.1.obj))
  exact homMk_chainMapEdge_eq_iff.1 ((((eqToHom_comp_comp_eq_iff h₀ h₀).1
    ((mapHomotopyCategory_baseChange_moduleClass (φ n) f).symm.trans (h n))).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))).trans
        homMk_chainMapEdge_id.symm)

/-- In the homotopy category the maps to the free module of rank one are the families of maps over
the factors. -/
theorem exists_map_baseChange_eq (hπ : ∀ n, IsHomologyBijective (π n))
    (x : (moduleCategory R) _⦋0⦌) {s : (moduleCategory R) _⦋0⦌}
    (hs : s = moduleObject R (unit R.1.obj))
    (γ : ∀ n, (mapHo (moduleCategoryBaseChange (φ n))).obj (hoObj x) ⟶
      (mapHo (moduleCategoryBaseChange (φ n))).obj (hoObj s)) :
    ∃ f, ∀ n, (mapHo (moduleCategoryBaseChange (φ n))).map f = γ n := by
  subst hs
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  have h n (P : SemifreeModule R.1.obj) := congrArg SSet.hoObj
    (moduleCategoryBaseChange_moduleObject (φ n) P)
  choose g hg using fun n => exists_moduleClass_eq (eqToHom (h n M).symm ≫ γ n ≫ eqToHom (h n _))
  obtain ⟨f, hf⟩ := exists_hom_baseChange_eq hG hπ g
  exact ⟨moduleClass f, fun n => (mapHomotopyCategory_baseChange_moduleClass (φ n) f).trans
    ((eqToHom_comp_comp_eq_iff (h n M) (h n _)).2
      ((homMk_chainMapEdge_eq_iff.2 (hf n)).trans (hg n)))⟩

end FurtherNotions
