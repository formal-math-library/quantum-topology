import Canon.ClassicalLanglands.ChernClass.CocycleLine

/-!
# Linear forms on the line of a cocycle

Functions `f i` on the opens of a cover with `f i = g i j * f j` on overlaps give a map from the
line of the cocycle `g` to the structure sheaf, `s ↦ s i * f i`. It is bijective on sections over
an open on which every `f i` is a unit.

## Main definitions

* `ClassicalLanglands.cocycleForm`: the map.

## Main results

* `ClassicalLanglands.bijective_cocycleForm_app`: where it is bijective.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

variable {Y : Scheme.{u}} {ι : Type u} {U : ι → Y.Opens} {g : ∀ i j, Γ(Y, U i ⊓ U j)}

variable (U g) in
/-- The functions `f i` transform as the values of a linear form on the frames of the cocycle. -/
def IsFormValues (f : ∀ i, Γ(Y, U i)) : Prop :=
  ∀ (i j : ι) (T : Y.Opens) (hi : T ≤ U i) (hj : T ≤ U j),
    restrictFun hi (f i) = restrictFun (le_inf hi hj) (g i j) * restrictFun hj (f j)

variable (hU : iSup U = ⊤) {f : ∀ i, Γ(Y, U i)} (hf : IsFormValues U g f)

include hU hf

/-- The values of the form on the components of a section glue. -/
theorem existsUnique_cocycleFormValue {V : Y.Opens} (z : cocycleSections U g V) :
    ∃! a : Γ(Y, V), ∀ i, restrictFun (inf_le_left : V ⊓ U i ≤ V) a =
      z.1 i * restrictFun inf_le_right (f i) := by
  refine Y.sheaf.existsUnique_gluing' (fun i ↦ V ⊓ U i) V (fun i ↦ homOfLE inf_le_left)
    (by rw [← inf_iSup_eq, hU, inf_top_eq]) (fun i ↦ z.1 i * restrictFun inf_le_right (f i))
    fun i j ↦ ?_
  show restrictFun inf_le_left (z.1 i * restrictFun inf_le_right (f i)) =
    restrictFun inf_le_right (z.1 j * restrictFun inf_le_right (f j))
  have hV : (V ⊓ U i) ⊓ (V ⊓ U j) ≤ V := inf_le_left.trans inf_le_left
  have hi : (V ⊓ U i) ⊓ (V ⊓ U j) ≤ U i := inf_le_left.trans inf_le_right
  have hj : (V ⊓ U i) ⊓ (V ⊓ U j) ≤ U j := inf_le_right.trans inf_le_right
  rw [map_mul, map_mul, restrictFun_restrictFun, restrictFun_restrictFun, hf i j _ hi hj]
  refine Eq.trans ?_ (congrArg (· * _) (z.2 i j _ hV hi hj)).symm
  ring

omit hU hf in
/-- Restriction to an open that is not smaller is injective. -/
theorem restrictFun_injective {V W : Y.Opens} (h : V ≤ W) (h' : W ≤ V) {a b : Γ(Y, V)}
    (e : restrictFun h' a = restrictFun h' b) : a = b := by
  have := congrArg (restrictFun h) e
  rwa [restrictFun_restrictFun, restrictFun_restrictFun, restrictFun_self, restrictFun_self]
    at this

/-- The value of the form at a section. -/
def cocycleFormValue {V : Y.Opens} (z : cocycleSections U g V) : Γ(Y, V) :=
  (existsUnique_cocycleFormValue hU hf z).choose

theorem cocycleFormValue_spec {V : Y.Opens} (z : cocycleSections U g V) (i : ι) :
    restrictFun (inf_le_left : V ⊓ U i ≤ V) (cocycleFormValue hU hf z) =
      z.1 i * restrictFun inf_le_right (f i) :=
  (existsUnique_cocycleFormValue hU hf z).choose_spec.1 i

theorem eq_cocycleFormValue {V : Y.Opens} (z : cocycleSections U g V) {a : Γ(Y, V)}
    (ha : ∀ i, restrictFun (inf_le_left : V ⊓ U i ≤ V) a =
      z.1 i * restrictFun inf_le_right (f i)) : cocycleFormValue hU hf z = a :=
  ((existsUnique_cocycleFormValue hU hf z).choose_spec.2 a ha).symm

/-- The form as a map to the structure sheaf. -/
def cocycleForm : cocycleLine U g ⟶ SheafOfModules.unit Y.ringCatSheaf :=
  ⟨PresheafOfModules.homMk
    { app := fun V ↦ AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun z : cocycleSections U g V.unop ↦ cocycleFormValue hU hf z)
          fun (z w : cocycleSections U g V.unop) ↦ eq_cocycleFormValue hU hf (z + w) fun i ↦
            ((map_add (restrictFun inf_le_left) _ _).trans (congrArg₂ (· + ·)
              (cocycleFormValue_spec hU hf z i) (cocycleFormValue_spec hU hf w i))).trans (add_mul _ _ _).symm)
      naturality := fun V W h ↦ by
        ext (z : cocycleSections U g V.unop)
        refine eq_cocycleFormValue hU hf _ fun i ↦ ?_
        show restrictFun _ (restrictFun h.unop.le (cocycleFormValue hU hf z)) =
          restrictFun (inf_le_inf_right (U i) h.unop.le) (z.1 i) * _
        rw [restrictFun_restrictFun,
          ← restrictFun_restrictFun (inf_le_left : V.unop ⊓ U i ≤ V.unop)
            (inf_le_inf_right (U i) h.unop.le), cocycleFormValue_spec, map_mul, restrictFun_restrictFun] }
    fun V (r : Γ(Y, V.unop)) (z : cocycleSections U g V.unop) ↦
      eq_cocycleFormValue hU hf (r • z) fun i ↦ by
        show restrictFun _ (r * cocycleFormValue hU hf z) = restrictFun _ r * z.1 i * _
        rw [map_mul, cocycleFormValue_spec, mul_assoc]⟩

theorem cocycleForm_app {V : Y.Opens} (z : cocycleSections U g V) :
    (show Γ(Y, V) from (cocycleForm hU hf).app V z) = cocycleFormValue hU hf z := rfl

/-- Over an open on which the values of the form are units the form is bijective. -/
theorem bijective_cocycleForm_app {T : Y.Opens}
    (hT : ∀ i, IsUnit (restrictFun (inf_le_right : T ⊓ U i ≤ U i) (f i))) :
    Function.Bijective ((cocycleForm hU hf).app T) := by
  refine ⟨fun z w h ↦ ?_, fun a ↦ ?_⟩
  · let z' : cocycleSections U g T := z
    let w' : cocycleSections U g T := w
    refine (Subtype.ext (funext fun i ↦ (hT i).mul_left_inj.1 ?_) : z' = w')
    rw [← cocycleFormValue_spec hU hf z', ← cocycleFormValue_spec hU hf w']
    exact congrArg _ h
  · let b : Γ(Y, T) := a
    let z : ∀ i, Γ(Y, T ⊓ U i) := fun i ↦
      restrictFun (inf_le_left : T ⊓ U i ≤ T) b * ((hT i).unit⁻¹ : Γ(Y, T ⊓ U i)ˣ).1
    have hz : ∀ i, z i * restrictFun inf_le_right (f i) = restrictFun inf_le_left b := fun i ↦ by
      rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
    have hmem : z ∈ cocycleSections U g T := fun i j S hS hi hj ↦ by
      have hu : IsUnit (restrictFun hj (f j)) := by
        have := (hT j).map (restrictFun (le_inf hS hj))
        rwa [restrictFun_restrictFun] at this
      refine hu.mul_left_inj.1 ?_
      have ei := congrArg (restrictFun (le_inf hS hi)) (hz i)
      have ej := congrArg (restrictFun (le_inf hS hj)) (hz j)
      rw [map_mul, restrictFun_restrictFun, restrictFun_restrictFun] at ei ej
      rw [ej, ← ei, hf i j S hi hj]
      ring
    exact ⟨(⟨z, hmem⟩ : cocycleSections U g T),
      eq_cocycleFormValue hU hf ⟨z, hmem⟩ fun i ↦ (hz i).symm⟩

end ClassicalLanglands
