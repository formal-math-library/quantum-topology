import Canon.ClassicalLanglands.ChernClass.CocycleLine
import Canon.Lemmas.ClassicalLanglands.ChernClass.Product
import Canon.Lemmas.LanglandsSatake.Pinning.CocyclePullback

/-!
# Frames of the line of a cocycle

A frame of the line of a cocycle has units as components, and conversely. So the
products of the components pair the lines of two cocycles into that of the product cocycle, and
the lines of two inverse cocycles have opposite first Chern classes.

## Main results

* `ClassicalLanglands.isUnit_of_isFrame_cocycleLine`.
* `ClassicalLanglands.chernClass_cocycleLine_mul`, `ClassicalLanglands.chernClass_cocycleLine_add_eq_zero`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] componentModule sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  {U : ι → X.left.Opens} {g : ∀ i j, Γ(X.left, U i ⊓ U j)}

/-- The components of a frame are units. -/
theorem isUnit_of_isFrame_cocycleLine (hone : ∀ i, g i i = 1)
    (hcocycle : ∀ (i j l : ι) (T : X.left.Opens) (hi : T ≤ U i) (hj : T ≤ U j) (hl : T ≤ U l),
      restrictFun (le_inf hi hl) (g i l) =
        restrictFun (le_inf hj hl) (g j l) * restrictFun (le_inf hi hj) (g i j))
    {V : X.left.Opens} (p : cocycleSections U g V)
    (hp : IsFrame (X := X) (cocycleLine U g) (V := V) p) (i : ι) : IsUnit (p.1 i) := by
  let W := V ⊓ U i
  let P : cocycleSections U g W :=
    (cocycleLine U g).presheaf.map (homOfLE (inf_le_left : W ≤ V)).op p
  let F : cocycleSections U g W := (cocycleLine U g).presheaf.map
    (homOfLE (inf_le_right : W ≤ U i)).op (cocycleFrame hcocycle i)
  obtain ⟨a, ha⟩ := IsFrame.exists_unit (L := cocycleLine U g)
    ((isFrame_cocycleFrame (X := X) hone hcocycle i).map (inf_le_right : W ≤ U i))
    (hp.map (inf_le_left : W ≤ V))
  have e := congrArg (fun s : cocycleSections U g W =>
    restrictFun (le_inf le_rfl inf_le_right : W ≤ W ⊓ U i) (s.1 i))
    (show P = (a : Γ(X.left, W)) • F from ha)
  change restrictFun _ (restrictFun _ (p.1 i)) =
    restrictFun _ (restrictFun _ (a : Γ(X.left, W)) * restrictFun _ (g i i)) at e
  rw [hone, map_one, mul_one, restrictFun_restrictFun, restrictFun_restrictFun, restrictFun_self,
    restrictFun_self] at e
  exact e ▸ a.isUnit

variable [CharZero k]

/-- The line of a product of two cocycles has the sum of the classes. -/
theorem chernClass_cocycleLine_mul {g' g'' : ∀ i j, Γ(X.left, U i ⊓ U j)} (hU : iSup U = ⊤)
    (hone : ∀ i, g i i = 1)
    (hcocycle : ∀ (i j l : ι) (T : X.left.Opens) (hi : T ≤ U i) (hj : T ≤ U j) (hl : T ≤ U l),
      restrictFun (le_inf hi hl) (g i l) =
        restrictFun (le_inf hj hl) (g j l) * restrictFun (le_inf hi hj) (g i j))
    (hone' : ∀ i, g' i i = 1)
    (hcocycle' : ∀ (i j l : ι) (T : X.left.Opens) (hi : T ≤ U i) (hj : T ≤ U j) (hl : T ≤ U l),
      restrictFun (le_inf hi hl) (g' i l) =
        restrictFun (le_inf hj hl) (g' j l) * restrictFun (le_inf hi hj) (g' i j))
    (hmul : ∀ i j, g i j * g' i j = g'' i j) (hL : HasFrames (cocycleLine U g))
    (hL' : HasFrames (cocycleLine U g')) (hL'' : HasFrames (cocycleLine U g'')) :
    letI := SheafOfModules.hasExt (differentialOperatorSheaf X)
    chernClass X (cocycleLine U g'') hL'' =
      chernClass X (cocycleLine U g) hL + chernClass X (cocycleLine U g') hL' := by
  let β : ∀ V : X.left.Opens, Γ(cocycleLine U g, V) → Γ(cocycleLine U g', V) →
      Γ(cocycleLine U g'', V) := fun V a b =>
    (⟨fun i => (a : cocycleSections U g V).1 i * (b : cocycleSections U g' V).1 i,
      fun i j T hV hi hj => by
        rw [map_mul, map_mul, (a : cocycleSections U g V).2 i j T hV hi hj,
          (b : cocycleSections U g' V).2 i j T hV hi hj, mul_mul_mul_comm, ← map_mul, hmul]⟩ :
      cocycleSections U g'' V)
  refine chernClass_eq_add (β := β) (IsFramePairing.mk
    (fun {V W} h a b => Subtype.ext (funext fun i => map_mul _ _ _))
    (fun {V} r s a b => Subtype.ext (funext fun i => by
      show restrictFun _ r * _ * (restrictFun _ s * _) = restrictFun _ (r * s) * _
      rw [map_mul, mul_mul_mul_comm]))
    (fun a b ha hb => LanglandsSatake.isFrame_of_isUnit_components hU
      (fun i => by rw [← hmul, hone, hone', one_mul])
      (fun i j l T hi hj hl => by
        simp only [← hmul, map_mul]
        rw [hcocycle i j l T hi hj hl, hcocycle' i j l T hi hj hl, mul_mul_mul_comm]) _ fun i =>
      (isUnit_of_isFrame_cocycleLine hone hcocycle a ha i).mul
        (isUnit_of_isFrame_cocycleLine hone' hcocycle' b hb i))) hL hL' hL''

/-- The lines of two inverse cocycles have opposite classes. -/
theorem chernClass_cocycleLine_add_eq_zero {g' : ∀ i j, Γ(X.left, U i ⊓ U j)} (hU : iSup U = ⊤)
    (hone : ∀ i, g i i = 1)
    (hcocycle : ∀ (i j l : ι) (T : X.left.Opens) (hi : T ≤ U i) (hj : T ≤ U j) (hl : T ≤ U l),
      restrictFun (le_inf hi hl) (g i l) =
        restrictFun (le_inf hj hl) (g j l) * restrictFun (le_inf hi hj) (g i j))
    (hone' : ∀ i, g' i i = 1)
    (hcocycle' : ∀ (i j l : ι) (T : X.left.Opens) (hi : T ≤ U i) (hj : T ≤ U j) (hl : T ≤ U l),
      restrictFun (le_inf hi hl) (g' i l) =
        restrictFun (le_inf hj hl) (g' j l) * restrictFun (le_inf hi hj) (g' i j))
    (hinv : ∀ i j, g i j * g' i j = 1) (hL : HasFrames (cocycleLine U g))
    (hL' : HasFrames (cocycleLine U g')) :
    letI := SheafOfModules.hasExt (differentialOperatorSheaf X)
    chernClass X (cocycleLine U g) hL + chernClass X (cocycleLine U g') hL' = 0 := by
  let o : ∀ i j, Γ(X.left, U i ⊓ U j) := fun _ _ => 1
  let e : cocycleSections U o ⊤ := ⟨fun _ => 1, fun i j T hV hi hj => by simp [o]⟩
  have hL'' : HasFrames (cocycleLine U o) := fun _ =>
    ⟨⊤, trivial, _, LanglandsSatake.isFrame_of_isUnit_components hU (fun _ => rfl)
      (fun i j l T _ _ _ => by simp [o]) e fun _ => isUnit_one⟩
  rw [← chernClass_cocycleLine_mul (g'' := o) hU hone hcocycle hone' hcocycle' hinv hL hL' hL'']
  refine (add_eq_left (a := chernClass X (cocycleLine U o) hL'')).1 (Eq.symm ?_)
  exact chernClass_cocycleLine_mul (g := o) hU (fun _ => rfl) (fun i j l T _ _ _ => by simp [o])
    (fun _ => rfl) (fun i j l T _ _ _ => by simp [o]) (fun i j => one_mul _) hL'' hL'' hL''

end ClassicalLanglands

end
