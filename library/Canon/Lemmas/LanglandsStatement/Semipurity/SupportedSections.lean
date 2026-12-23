import Canon.Lemmas.LanglandsStatement.ExtensionByZero.SectionsGenerator
import Canon.Lemmas.LanglandsStatement.Semipurity.SupportStep

/-!
# Restriction and connecting maps of extensions with supports

For a locally closed `Y` the groups `Ext^q((D|_V)_Y, O)` are modules over `D(V)`. Restriction to a
smaller open is semilinear over restriction of operators, and the connecting maps of the support
steps are linear and commute with restriction.

## Main results

* `Semipurity.localExtRes`: restriction.
* `Semipurity.localExtConnecting`: the connecting map, linear and natural.
-/

universe w u

open CategoryTheory Limits Abelian TopologicalSpace Opposite SheafOfModules LanglandsStatement

noncomputable section

namespace Semipurity

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Multiplication on the generators commutes with the maps of free modules. -/
theorem generatorMul_freeOnMap {V U : Opens X} (h : V ≤ U) (s : R.obj.obj (op U)) :
    generatorMul V (R.obj.map (homOfLE h).op s) ≫ freeOnMap R h =
      freeOnMap R h ≫ generatorMul U s := by
  refine (freeOnEquiv V _).injective ?_
  rw [freeOnEquiv_map_comp, freeOnEquiv_comp, generatorMul, generatorMul, sectionHom, sectionHom,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  refine (((freeOnMap R h).val.app (op V)).hom.map_smul _ _).trans ?_
  refine (congrArg (R.obj.map (homOfLE h).op s • ·)
    ((app_freeOnSection _).trans ((freeOnEquiv V _).apply_symm_apply _))).trans ?_
  exact (PresheafOfModules.map_smul (freeOn R U).val (homOfLE h).op s _).symm

variable [HasExt.{w} (SheafOfModules.{u} R)] {Y : Set X} {hY : IsLocallyClosed Y}
  {O : SheafOfModules.{u} R} {q : ℕ}

/-- Precomposition with a map of free modules on opens. -/
def localExtPrecomp {V' V : Opens X} (a : freeOn R V' ⟶ freeOn R V) :
    LocalExt V hY O q →+ LocalExt V' hY O q :=
  AddMonoidHom.mk' (fun α => (Ext.mk₀ ((extendByZero hY).map a)).comp α (zero_add q))
    fun _ _ => Ext.comp_add _ _ _ _

/-- Precomposition with a composite. -/
theorem localExtPrecomp_comp {V'' V' V : Opens X} (a : freeOn R V'' ⟶ freeOn R V')
    (b : freeOn R V' ⟶ freeOn R V) (α : LocalExt V hY O q) :
    localExtPrecomp a (localExtPrecomp b α) = localExtPrecomp (a ≫ b) α := by
  change (Ext.mk₀ _).comp ((Ext.mk₀ _).comp α (zero_add q)) (zero_add q) =
    (Ext.mk₀ ((extendByZero hY).map (a ≫ b))).comp α (zero_add q)
  rw [Functor.map_comp]
  exact Ext.mk₀_comp_mk₀_assoc _ _ _

/-- Restriction to a smaller open. -/
def localExtRes {V' V : Opens X} (h : V' ≤ V) : LocalExt V hY O q →+ LocalExt V' hY O q :=
  localExtPrecomp (freeOnMap R h)

/-- Restriction is semilinear. -/
theorem localExtRes_smul {V' V : Opens X} (h : V' ≤ V) (s : R.obj.obj (op V))
    (α : LocalExt V hY O q) :
    localExtRes h (s • α) = R.obj.map (homOfLE h).op s • localExtRes h α := by
  change localExtPrecomp _ (localExtPrecomp _ α) = localExtPrecomp _ (localExtPrecomp _ α)
  rw [localExtPrecomp_comp, localExtPrecomp_comp, generatorMul_freeOnMap]

/-- Restriction in two steps. -/
theorem localExtRes_res {V'' V' V : Opens X} (h : V'' ≤ V') (h' : V' ≤ V)
    (α : LocalExt V hY O q) :
    localExtRes h (localExtRes h' α) = localExtRes (h.trans h') α := by
  change localExtPrecomp _ (localExtPrecomp _ α) = localExtPrecomp _ α
  rw [localExtPrecomp_comp, freeOnMap_comp]

variable {Y' : Set X} {hY' : IsLocallyClosed Y'} (hc : coborder Y ⊆ coborder Y')
  (he : closure Y' ⊆ closure Y) (hsub : Y' ⊆ Y) {V' V : Opens X} (h : V' ≤ V)
  (hd : ∀ x ∈ Y', x ∉ V') (hu : ∀ x ∈ Y, x ∈ V → x ∈ Y' ∨ x ∈ V')

/-- The connecting map from the sections on `V'` supported in `Y` to the sections on `V` supported
in `Y'`. -/
def localExtConnecting : LocalExt V' hY O q →+ LocalExt V hY' O (q + 1) :=
  AddMonoidHom.mk'
    (fun β => (shortExact_supportStep R hY hY' h hc he hsub hd hu).extClass.comp β (add_comm 1 q))
    fun _ _ => Ext.comp_add _ _ _ _

/-- The connecting map commutes with precomposition by compatible maps. -/
theorem localExtConnecting_precomp {W' W : Opens X} (k : W' ≤ W) (kd : ∀ x ∈ Y', x ∉ W')
    (ku : ∀ x ∈ Y, x ∈ W → x ∈ Y' ∨ x ∈ W') (a' : freeOn R W' ⟶ freeOn R V')
    (a : freeOn R W ⟶ freeOn R V) (ha : a' ≫ freeOnMap R h = freeOnMap R k ≫ a)
    (β : LocalExt V' hY O q) :
    localExtConnecting (hY' := hY') hc he hsub k kd ku (localExtPrecomp a' β) =
      localExtPrecomp a (localExtConnecting (hY' := hY') hc he hsub h hd hu β) := by
  let φ : ShortComplex.mk _ _ (supportStepMap_comp R hY hY' k hc he kd) ⟶
      ShortComplex.mk _ _ (supportStepMap_comp R hY hY' h hc he hd) :=
    { τ₁ := (extendByZero hY).map a', τ₂ := (extendByZero hY).map a
      τ₃ := (extendByZero hY').map a
      comm₁₂ := by
        change (extendByZero hY).map a' ≫ (extendByZero hY).map (freeOnMap R h) =
          (extendByZero hY).map (freeOnMap R k) ≫ (extendByZero hY).map a
        rw [← Functor.map_comp, ha, Functor.map_comp]
      comm₂₃ := (extendByZeroTrans hY hY' hc he).naturality a }
  have hnat := ShortComplex.ShortExact.extClass_naturality
    (shortExact_supportStep R hY hY' k hc he hsub kd ku)
    (shortExact_supportStep R hY hY' h hc he hsub hd hu) φ
  change _ = (Ext.mk₀ ((extendByZero hY').map a)).comp
    ((shortExact_supportStep R hY hY' h hc he hsub hd hu).extClass.comp β (add_comm 1 q))
    (zero_add (q + 1))
  refine Eq.trans ?_ (Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 q) (by omega))
  refine Eq.trans ?_ (congrArg (fun e => Ext.comp e β (add_comm 1 q)) hnat)
  exact (Ext.comp_assoc _ _ _ (add_zero 1) (zero_add q) (by omega)).symm

/-- The connecting map is linear over the sections on the larger open. -/
theorem localExtConnecting_smul (s : R.obj.obj (op V)) (β : LocalExt V' hY O q) :
    localExtConnecting (hY' := hY') hc he hsub h hd hu (R.obj.map (homOfLE h).op s • β) =
      s • localExtConnecting (hY' := hY') hc he hsub h hd hu β :=
  localExtConnecting_precomp hc he hsub h hd hu h hd hu _ _ (generatorMul_freeOnMap h s) β

/-- The connecting map commutes with restriction. -/
theorem localExtConnecting_res {W' W : Opens X} (k : W' ≤ W) (kd : ∀ x ∈ Y', x ∉ W')
    (ku : ∀ x ∈ Y, x ∈ W → x ∈ Y' ∨ x ∈ W') (l' : W' ≤ V') (l : W ≤ V)
    (β : LocalExt V' hY O q) :
    localExtConnecting (hY' := hY') hc he hsub k kd ku (localExtRes l' β) =
      localExtRes l (localExtConnecting (hY' := hY') hc he hsub h hd hu β) :=
  localExtConnecting_precomp hc he hsub h hd hu k kd ku _ _
    ((freeOnMap_comp l' h).trans (freeOnMap_comp k l).symm) β

end Semipurity
