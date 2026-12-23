import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.NestedFibres
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.RowAlgebras
import Canon.Lemmas.InfinityCat.Proofs.MapsOverEquivalence

/-!
# Maps to the powers of a symmetric monoidal infinity-category

An object of the `k`-th power of a symmetric monoidal infinity-category `V` is a map to `V` from the
nerve of the pointed finite sets under `⟨k⟩`.  So a map from `O` to this power is a map of two
variables to `V`.  We show that the infinity-category of maps to the power, over the nerve of the
`n`-fold product of the simplex category, is isomorphic to that of the maps of two variables over
pointed finite sets that send the edges in the first variable to coCartesian edges.

## Main definitions

* `InfinityCat.deltaPowerValues`: the maps of two variables that belong to maps to a power.
* `InfinityCat.deltaPowerMaps`: the maps of two variables that give maps to a power.

## Main results

* `InfinityCat.isIso_deltaPowerHom`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry uncurry_curry uncurry_natural_left uncurry_natural_right
  uncurry_injective)

noncomputable section

namespace SSet

/-- The map of two variables that belongs to the universal family of families of maps. -/
theorem uncurry_ihomTensorIso (O J V : SSet.{u}) : uncurry ((ihomTensorIso O J).hom.app V) =
    (α_ O J _).hom ≫ O ◁ (ihom.ev J).app ((ihom O).obj V) ≫ (ihom.ev O).app V :=
  Adjunction.homEquiv_symm_rightAdjointUniq_hom_app _ _ V

/-- The map of two variables that belongs to a family of families of maps. -/
theorem uncurry_comp_ihomTensorIso {O J V K : SSet.{u}} (z : K ⟶ (ihom J).obj ((ihom O).obj V)) :
    uncurry (z ≫ (ihomTensorIso O J).hom.app V) = (α_ O J K).hom ≫ uncurry (uncurry z) := by
  rw [uncurry_natural_left, uncurry_ihomTensorIso, MonoidalClosed.uncurry_eq (uncurry z),
    MonoidalClosed.uncurry_eq z]
  ext m ⟨⟨a, b⟩, k⟩
  rfl

/-- Restriction of maps of two variables in the second variable. -/
theorem ihomTensorIso_comp_pre {O J J' V : SSet.{u}} (F : J' ⟶ J) :
    (ihomTensorIso O J).hom.app V ≫ (MonoidalClosed.pre (O ◁ F)).app V =
      (MonoidalClosed.pre F).app _ ≫ (ihomTensorIso O J').hom.app V := by
  refine uncurry_injective ?_
  rw [uncurry_comp_ihomTensorIso, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre,
    uncurry_natural_left, uncurry_ihomTensorIso, MonoidalClosed.uncurry_eq]
  ext m ⟨⟨a, b⟩, k⟩
  rfl

end SSet

namespace InfinityCat

open HigherCat.Bridge (overHom)

/-- A map of two variables at an edge of the first one and a vertex of the second one. -/
theorem lift_const_associator_app {A B M D E : SSet.{u}} (f : B ⊗ M ⟶ D) (g : A ⊗ D ⟶ E)
    (e : A _⦋1⦌) (o : B _⦋0⦌) (x : M _⦋0⦌) :
    (lift (𝟙 (A ⊗ B)) (SSet.const x) ≫ (α_ A B M).hom ≫ A ◁ f ≫ g).app (op ⦋1⦌) (e, B.σ 0 o) =
      g.app (op ⦋1⦌) (e, D.σ 0 (f.app (op ⦋0⦌) (o, x))) := by
  let z : (B ⊗ M) _⦋0⦌ := (o, x)
  have h := NatTrans.naturality_apply f (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z
  rw [← const_app_one o e, ← const_app_one (f.app (op ⦋0⦌) z) e]
  exact congrArg (fun w => g.app (op ⦋1⦌) (e, w)) h

variable {n : ℕ} {O V : SSet.{u}} (q : V ⟶ NFin.{u}) (k : HigherCat.SegalGamma)

/-- The map of two variables to pointed finite sets over which those lie that belong to maps to a
power over `t`. -/
abbrev deltaPowerBase (t : O ⟶ NDelta.{u} n) : gammaUnder.{u}.obj (op k) ⊗ O ⟶ NFin.{u} :=
  gammaUnder.{u}.obj (op k) ◁ t ≫ gammaBase.{u} n k

/-- The maps of two variables that give maps to a power over `t`. -/
def deltaPowerMaps (t : O ⟶ NDelta.{u} n) : Set (gammaUnder.{u}.obj (op k) ⊗ O ⟶ V) :=
  {a | a ≫ q = deltaPowerBase k t ∧ ∀ e o, IsCoCartesianEdge q (a.app (op ⦋1⦌) (e, O.σ 0 o))}

variable (n O)

/-- The maps of two variables that belong to maps to a power. -/
def deltaPowerValues : (ihom O).obj (deltaPower q n k : SSet.{u}) ⟶
    (ihom (gammaUnder.{u}.obj (op k) ⊗ O)).obj V :=
  (ihom O).map ((deltaPower q n k).ι ≫ fst _ _) ≫ (ihomTensorIso _ O).hom.app V

variable {n O}

/-- The map of two variables that belongs to a family of maps to a power. -/
theorem uncurry_deltaPowerValues {K : SSet.{u}}
    (z : K ⟶ (ihom O).obj (deltaPower q n k : SSet.{u})) : uncurry (z ≫ deltaPowerValues n O q k) =
      (α_ _ _ _).hom ≫ uncurry (uncurry z ≫ (deltaPower q n k).ι ≫ fst _ _) := by
  rw [deltaPowerValues, ← Category.assoc, uncurry_comp_ihomTensorIso, uncurry_natural_right]

variable (t : O ⟶ NDelta.{u} n)

/-- Families of maps to a power over `t` lie over `t`. -/
theorem uncurry_overHom_proj {K : SSet.{u}}
    (z : K ⟶ (overHom t (deltaPower.proj q n k) : SSet.{u})) :
    uncurry (z ≫ (overHom t (deltaPower.proj q n k)).ι) ≫ deltaPower.proj q n k = fst O K ≫ t := by
  rw [← uncurry_natural_right, Category.assoc, fibre_ι_comp, SSet.comp_const,
    uncurry_const_eq_fst_comp, Equiv.symm_apply_apply]

/-- The maps of two variables that belong to maps to a power over `t` lie over pointed finite
sets. -/
theorem uncurry_overHom_comp {K : SSet.{u}}
    (z : K ⟶ (overHom t (deltaPower.proj q n k) : SSet.{u})) :
    uncurry (uncurry (z ≫ (overHom t (deltaPower.proj q n k)).ι) ≫ (deltaPower q n k).ι ≫
      fst _ _) ≫ q = _ ◁ (fst O K ≫ t) ≫ gammaBase n k := by
  rw [← uncurry_natural_right, Category.assoc, Category.assoc, deltaPower_ι_fst_comp,
    ← Category.assoc (deltaPower q n k).ι]
  change uncurry (uncurry _ ≫ deltaPower.proj q n k ≫ _) = _
  rw [← Category.assoc, uncurry_overHom_proj, uncurry_natural_left, uncurry_curry]

/-- The values of an object of a power are related by coCartesian edges. -/
theorem isCoCartesianEdge_deltaPower (e : (gammaUnder.{u}.obj (op k)) _⦋1⦌)
    (y : (deltaPower q n k : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge q ((uncurry ((deltaPower q n k).ι ≫ fst _ _)).app (op ⦋1⦌)
      (e, (deltaPower q n k : SSet.{u}).σ 0 y)) := by
  rw [← const_app_one y e]
  exact (congrArg (fun a : gammaUnder.{u}.obj (op k) ⟶ V => IsCoCartesianEdge q (a.app _ e))
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry ((deltaPower q n k).ι ≫ fst _ _) y)).mp
      ((vertex_mem_fullSubcomplex_iff _).1 y.2.2 e)

/-- Maps to a power over `t` give maps of two variables over pointed finite sets. -/
theorem range_deltaPowerValues_le :
    Subcomplex.range ((overHom t (deltaPower.proj q n k)).ι ≫ deltaPowerValues n O q k) ≤
      mapsOver (deltaPowerBase k t) q (deltaPowerMaps q k t) := by
  have h : Subcomplex.range ((overHom t (deltaPower.proj q n k)).ι ≫ deltaPowerValues n O q k) ≤
      fibre ((ihom _).map q) (homVertexEquiv _ _ (deltaPowerBase k t)) := by
    refine range_le_fibre _ _ _ (uncurry_injective ?_)
    rw [uncurry_natural_right, uncurry_deltaPowerValues, uncurry_const_eq_fst_comp,
      Equiv.symm_apply_apply]
    have e := uncurry_overHom_comp q k t (𝟙 _)
    rw [Category.id_comp] at e
    rw [Category.assoc, e]
    ext m ⟨⟨a, b⟩, c⟩
    rfl
  refine le_inf h (range_le_fullSubcomplex _ fun x => ⟨?_, fun e o => ?_⟩)
  · exact (homVertexEquiv_symm_ihom_map q _).symm.trans ((Equiv.symm_apply_eq _).2
      ((vertex_mem_fibre_iff _ _ _).1 (h _ ⟨x, rfl⟩)))
  · rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, uncurry_deltaPowerValues,
      uncurry_natural_left, lift_const_associator_app]
    exact isCoCartesianEdge_deltaPower q k e _

/-- The map from the infinity-category of maps to a power over `t` to that of maps of two
variables. -/
def deltaPowerHom : (overHom t (deltaPower.proj q n k) : SSet.{u}) ⟶
    (mapsOver (deltaPowerBase k t) q (deltaPowerMaps q k t) : SSet.{u}) :=
  Subcomplex.lift _ (range_deltaPowerValues_le q k t)

/-- The maps of two variables that belong to maps to a power over `t`. -/
theorem deltaPowerHom_ι : deltaPowerHom q k t ≫ Subcomplex.ι _ =
    (overHom t (deltaPower.proj q n k)).ι ≫ deltaPowerValues n O q k :=
  rfl

/-- A map to a power is determined by its map of two variables. -/
theorem mono_deltaPowerHom : Mono (deltaPowerHom q k t) := ⟨fun z z' h => by
  have h₁ := congrArg (· ≫ Subcomplex.ι _) h
  simp only [Category.assoc, deltaPowerHom_ι] at h₁
  have h₂ := congrArg uncurry h₁
  rw [← Category.assoc, ← Category.assoc, uncurry_deltaPowerValues, uncurry_deltaPowerValues,
    Iso.cancel_iso_hom_left] at h₂
  refine (cancel_mono (Subcomplex.ι _)).1 (uncurry_injective
    ((cancel_mono (deltaPower q n k).ι).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)))
  · exact (Category.assoc _ _ _).trans ((uncurry_injective h₂).trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((uncurry_overHom_proj q k t z).trans
      ((uncurry_overHom_proj q k t z').symm.trans (Category.assoc _ _ _).symm))⟩

/-- Families of maps of two variables give families of maps to a power. -/
theorem exists_lift_deltaPower {K : SSet.{u}} (v : (gammaUnder.{u}.obj (op k) ⊗ O) ⊗ K ⟶ V)
    (hq : v ≫ q = fst _ K ≫ deltaPowerBase k t)
    (hv : ∀ x : K _⦋0⦌, lift (𝟙 _) (SSet.const x) ≫ v ∈ deltaPowerMaps q k t) :
    ∃ d : O ⊗ K ⟶ (deltaPower q n k : SSet.{u}), d ≫ deltaPower.proj q n k = fst O K ≫ t ∧
      (α_ _ _ _).hom ≫ uncurry (d ≫ (deltaPower q n k).ι ≫ fst _ _) = v := by
  let X := lift (curry ((α_ _ _ _).inv ≫ v)) (fst O K ≫ t)
  have hX : Subcomplex.range X ≤ deltaPower q n k := by
    refine le_inf ?_ ?_
    · have e : X ≫ fst _ _ ≫ (ihom _).map q = X ≫ snd _ _ ≫ curry (gammaBase n k) := by
        rw [lift_fst_assoc, lift_snd_assoc]
        refine uncurry_injective ?_
        rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry,
          Category.assoc, hq]
        ext m ⟨a, b, c⟩
        rfl
      rintro Δ _ ⟨x, rfl⟩
      exact congrArg (fun φ => φ.app Δ x) e
    · have e := range_le_fullSubcomplex (P := {x | ∀ e : (gammaUnder.{u}.obj (op k)) _⦋1⦌,
        IsCoCartesianEdge q (((homVertexEquiv _ V).symm x).app _ e)}) (X ≫ fst _ _) fun x e => by
        rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, lift_fst, uncurry_curry]
        have h := (hv x.2).2 e x.1
        rw [← const_app_one x.1 e] at h
        exact h
      rintro Δ _ ⟨x, rfl⟩
      exact e _ ⟨x, rfl⟩
  refine ⟨Subcomplex.lift X hX, ?_, ?_⟩
  · exact (Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)
  · rw [Subcomplex.lift_ι_assoc, lift_fst, uncurry_curry, Iso.hom_inv_id_assoc]

/-- **Maps to a power are maps of two variables** over pointed finite sets that send the edges in
the first variable to coCartesian edges. -/
theorem isIso_deltaPowerHom : IsIso (deltaPowerHom q k t) := by
  let M := mapsOver (deltaPowerBase k t) q (deltaPowerMaps q k t)
  obtain ⟨d, hd, hd'⟩ := exists_lift_deltaPower q k t (uncurry M.ι) (by
    rw [← uncurry_natural_right, mapsOver_ι_comp, uncurry_const_eq_fst_comp,
      Equiv.symm_apply_apply]) fun x => by
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    exact (vertex_mem_fullSubcomplex_iff _).1 x.2.2
  have hr : Subcomplex.range (curry d) ≤ overHom t (deltaPower.proj q n k) :=
    range_le_fibre _ _ _ (uncurry_injective (by
      rw [uncurry_natural_right, uncurry_curry, uncurry_const_eq_fst_comp, Equiv.symm_apply_apply,
        hd]))
  have e : Subcomplex.lift (curry d) hr ≫ deltaPowerHom q k t = 𝟙 _ := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, deltaPowerHom_ι, ← Category.assoc,
      Subcomplex.lift_ι, Category.id_comp]
    refine uncurry_injective ?_
    rw [uncurry_deltaPowerValues, uncurry_curry, hd']
  have := mono_deltaPowerHom q k t
  have : IsSplitEpi (deltaPowerHom q k t) := ⟨⟨_, e⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

end InfinityCat
