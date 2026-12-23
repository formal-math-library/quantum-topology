/-
The pull-back of the line bundle of a cocycle.
-/
import Canon.ClassicalLanglands.ChernClass.CocycleLine

/-!
# The pull-back of a cocycle line

A morphism `f : X ⟶ Y` pulls a cocycle of functions on `Y` back to one on `X`, and the sections
of the line of the first to those of the line of the second, frames to frames. To be a frame is a
local property, and a section of the line of a cocycle all of whose components are invertible is
a frame.

## Main definitions

* `LanglandsSatake.preimageCocycle`: the cocycle pulled back.
* `LanglandsSatake.cocyclePullbackMap`: the map `cocycleLine U g ⟶ f_* (cocycleLine (f⁻¹ U) _)`.

## Main results

* `LanglandsSatake.isFrame_of_iSup_eq`: frames are found locally.
* `LanglandsSatake.isFrame_of_isUnit_components`: sections with invertible components.
* `LanglandsSatake.isFrame_cocyclePullbackMap`: frames go to frames.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ClassicalLanglands

namespace LanglandsSatake

section Local

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {L : X.left.Modules}

/-- A section that is locally a frame is a frame. -/
theorem isFrame_of_iSup_eq {κ : Type u} {V : X.left.Opens} (T : κ → X.left.Opens)
    (hT : ∀ i, T i ≤ V) (hcov : V ≤ iSup T) {e : Γ(L, V)}
    (he : ∀ i, IsFrame L (L.presheaf.map (homOfLE (hT i)).op e)) : IsFrame L e := by
  intro W hW
  have hWcov : W ≤ ⨆ i, W ⊓ T i := by
    rw [← inf_iSup_eq]
    exact le_inf le_rfl (hW.trans hcov)
  have hloc : ∀ (i : κ) (S : X.left.Opens) (hS : S ≤ W) (hSi : S ≤ T i),
      Function.Bijective fun a : Γ(X.left, S) =>
        a • L.presheaf.map (homOfLE (hS.trans hW)).op e := by
    intro i S hS hSi
    have h := he i S hSi
    rw [map_map_sections] at h
    exact h
  let sh : TopCat.Sheaf Ab X.left := ⟨L.presheaf, L.isSheaf⟩
  refine ⟨fun a b hab => ?_, fun z => ?_⟩
  · refine X.left.sheaf.eq_of_locally_eq' (fun i => W ⊓ T i) W (fun i => homOfLE inf_le_left)
      hWcov a b fun i => ?_
    refine (hloc i _ inf_le_left inf_le_right).1 ?_
    have h := congrArg (L.presheaf.map (homOfLE (inf_le_left : W ⊓ T i ≤ W)).op) hab
    simp only [Scheme.Modules.map_smul, map_map_sections] at h
    exact h
  · choose a ha using fun i => (hloc i (W ⊓ T i) inf_le_left inf_le_right).2
      (L.presheaf.map (homOfLE (inf_le_left : W ⊓ T i ≤ W)).op z)
    obtain ⟨b, hb, -⟩ := X.left.sheaf.existsUnique_gluing' (fun i => W ⊓ T i) W
      (fun i => homOfLE inf_le_left) hWcov a fun i j => by
        refine (hloc i ((W ⊓ T i) ⊓ (W ⊓ T j)) (inf_le_left.trans inf_le_left)
          (inf_le_left.trans inf_le_right)).1 ?_
        have hi := congrArg (L.presheaf.map
          (homOfLE (inf_le_left : (W ⊓ T i) ⊓ (W ⊓ T j) ≤ W ⊓ T i)).op) (ha i)
        have hj := congrArg (L.presheaf.map
          (homOfLE (inf_le_right : (W ⊓ T i) ⊓ (W ⊓ T j) ≤ W ⊓ T j)).op) (ha j)
        simp only [Scheme.Modules.map_smul, map_map_sections] at hi hj
        exact hi.trans hj.symm
    refine ⟨(show Γ(X.left, W) from b), sh.eq_of_locally_eq' (fun i => W ⊓ T i) W (fun i => homOfLE inf_le_left)
      hWcov _ _ fun i => ?_⟩
    show L.presheaf.map (homOfLE inf_le_left).op ((show Γ(X.left, W) from b) • _) = _
    rw [Scheme.Modules.map_smul, map_map_sections]
    exact (congrArg (fun r : Γ(X.left, W ⊓ T i) => r • L.presheaf.map
      (homOfLE (inf_le_left.trans hW : W ⊓ T i ≤ V)).op e) (hb i)).trans (ha i)

/-- An invertible multiple of a frame is a frame. -/
theorem isFrame_units_smul {V : X.left.Opens} (u : Γ(X.left, V)ˣ) {e : Γ(L, V)}
    (he : IsFrame L e) : IsFrame L ((u : Γ(X.left, V)) • e) := by
  intro W hW
  have e' : ∀ a : Γ(X.left, W), a • L.presheaf.map (homOfLE hW).op ((u : Γ(X.left, V)) • e) =
      (a * restrictFun hW (u : Γ(X.left, V))) • L.presheaf.map (homOfLE hW).op e := fun a => by
    rw [Scheme.Modules.map_smul, ← mul_smul]
  simp only [e']
  exact (he W hW).comp ((u.isUnit.map (restrictFun hW)).unit.mulRight.bijective)

variable {ι : Type u} {U : ι → X.left.Opens} {g : ∀ i j, Γ(X.left, U i ⊓ U j)}

/-- A section of the line of a cocycle whose components are invertible is a frame. -/
theorem isFrame_of_isUnit_components (hU : iSup U = ⊤) (hone : ∀ i, g i i = 1)
    (hcocycle : ∀ (i j l : ι) (T : X.left.Opens) (hi : T ≤ U i) (hj : T ≤ U j) (hl : T ≤ U l),
      restrictFun (le_inf hi hl) (g i l) =
        restrictFun (le_inf hj hl) (g j l) * restrictFun (le_inf hi hj) (g i j))
    {V : X.left.Opens} (e : cocycleSections U g V) (he : ∀ i, IsUnit (e.1 i)) :
    IsFrame (cocycleLine U g) (show Γ(cocycleLine U g, V) from e) := by
  refine isFrame_of_iSup_eq (fun i => V ⊓ U i) (fun i => inf_le_left)
    (by rw [← inf_iSup_eq, hU, inf_top_eq]) fun i => ?_
  have key : (cocycleLine U g).presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op
        (show Γ(cocycleLine U g, V) from e) =
      ((he i).unit : Γ(X.left, V ⊓ U i)) • (cocycleLine U g).presheaf.map
        (homOfLE (inf_le_right : V ⊓ U i ≤ U i)).op (cocycleFrame hcocycle i) := by
    refine Subtype.ext (funext fun l => ?_)
    show restrictFun _ (e.1 l) = restrictFun inf_le_left (e.1 i) * restrictFun _ (g i l)
    have h := e.2 i l ((V ⊓ U i) ⊓ U l) (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) inf_le_right
    rw [mul_comm] at h
    exact h
  rw [key]
  exact isFrame_units_smul _ ((isFrame_cocycleFrame hone hcocycle i).map _)

end Local

section Pullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} {U : ι → Y.Opens}

/-- Pulling back functions commutes with restriction. -/
theorem restrictFun_app {A : Y.Opens} {B : X.Opens} (h : B ≤ f ⁻¹ᵁ A) (s : Γ(Y, A)) :
    restrictFun h (f.app A s) = f.appLE A B h s :=
  rfl

/-- Pulling back commutes with restriction of functions. -/
theorem app_restrictFun {A A' : Y.Opens} (hA : A' ≤ A) (s : Γ(Y, A)) :
    f.app A' (restrictFun hA s) = restrictFun (f.preimage_mono hA) (f.app A s) :=
  congrArg (fun m => m.hom s) (f.naturality (homOfLE hA).op)

/-- Pulling back a restricted function. -/
theorem appLE_restrictFun {A A' : Y.Opens} {B : X.Opens} (hA : A' ≤ A) (h : B ≤ f ⁻¹ᵁ A')
    (s : Γ(Y, A)) :
    f.appLE A' B h (restrictFun hA s) = f.appLE A B (h.trans (f.preimage_mono hA)) s :=
  congrArg (fun m => m.hom s) (Scheme.Hom.map_appLE f h (homOfLE hA).op)

variable (g : ∀ i j, Γ(Y, U i ⊓ U j))

/-- A cocycle of functions pulled back along a morphism. -/
def preimageCocycle (i j : ι) : Γ(X, f ⁻¹ᵁ U i ⊓ f ⁻¹ᵁ U j) :=
  f.app (U i ⊓ U j) (g i j)

/-- The opens pulled back cover. -/
theorem iSup_preimage (hU : iSup U = ⊤) : ⨆ i, f ⁻¹ᵁ U i = ⊤ := by
  rw [← f.preimage_iSup, hU, f.preimage_top]

variable {g}

/-- The diagonal of the cocycle pulled back. -/
theorem preimageCocycle_self (hone : ∀ i, g i i = 1) (i : ι) : preimageCocycle f g i i = 1 := by
  rw [preimageCocycle, hone]
  exact map_one _

/-- The cocycle pulled back is a cocycle. -/
theorem preimageCocycle_mul
    (hcocycle : ∀ (i j l : ι) (T : Y.Opens) (hi : T ≤ U i) (hj : T ≤ U j) (hl : T ≤ U l),
      restrictFun (le_inf hi hl) (g i l) =
        restrictFun (le_inf hj hl) (g j l) * restrictFun (le_inf hi hj) (g i j))
    (i j l : ι) (T : X.Opens) (hi : T ≤ f ⁻¹ᵁ U i) (hj : T ≤ f ⁻¹ᵁ U j) (hl : T ≤ f ⁻¹ᵁ U l) :
    restrictFun (le_inf hi hl) (preimageCocycle f g i l) =
      restrictFun (le_inf hj hl) (preimageCocycle f g j l) *
        restrictFun (le_inf hi hj) (preimageCocycle f g i j) := by
  have hT : T ≤ f ⁻¹ᵁ (U i ⊓ U j ⊓ U l) := le_inf (le_inf hi hj) hl
  have h := congrArg (f.appLE _ T hT) (hcocycle i j l (U i ⊓ U j ⊓ U l)
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right)
  rw [map_mul, appLE_restrictFun, appLE_restrictFun, appLE_restrictFun] at h
  exact h

variable (g)

attribute [local instance] componentModule cocycleAction

/-- A section of the line of a cocycle, pulled back componentwise. -/
def pullbackSection (V : Y.Opens) (s : cocycleSections U g V) :
    cocycleSections (fun i => f ⁻¹ᵁ U i) (preimageCocycle f g) (f ⁻¹ᵁ V) :=
  ⟨fun i => f.app (V ⊓ U i) (s.1 i), fun i j T hV hi hj => by
    have hT : T ≤ f ⁻¹ᵁ (V ⊓ U i ⊓ U j) := le_inf (le_inf hV hi) hj
    have h := congrArg (f.appLE _ T hT) (s.2 i j (V ⊓ U i ⊓ U j)
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right)
    rw [map_mul, appLE_restrictFun, appLE_restrictFun, appLE_restrictFun] at h
    exact h⟩

/-- The line of a cocycle maps to the direct image of the line of the cocycle pulled back. -/
def cocyclePullbackMap : cocycleLine U g ⟶
    (Scheme.Modules.pushforward f).obj (cocycleLine (fun i => f ⁻¹ᵁ U i) (preimageCocycle f g)) :=
  ⟨{ app := fun V => ModuleCat.ofHom (X := (cocyclePresheaf U g).obj V)
      (Y := ((Scheme.Modules.pushforward f).obj
        (cocycleLine (fun i => f ⁻¹ᵁ U i) (preimageCocycle f g))).val.obj V)
      { toFun := fun s => pullbackSection f g V.unop s
        map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
        map_smul' := fun a s => Subtype.ext (funext fun i =>
          (map_mul (f.app (V.unop ⊓ U i)).hom _ _).trans
            (congrArg (· * f.app (V.unop ⊓ U i) (s.1 i))
              (app_restrictFun f inf_le_left (a : Γ(Y, V.unop))))) }
     naturality := fun {_ _} h => ModuleCat.hom_ext (LinearMap.ext fun s =>
      Subtype.ext (funext fun i => app_restrictFun f (inf_le_inf_right (U i) h.unop.le) (s.1 i))) }⟩

/-- The map on sections is componentwise. -/
theorem cocyclePullbackMap_app (V : Y.Opens) (s : cocycleSections U g V) :
    (cocyclePullbackMap f g).app V s = pullbackSection f g V s :=
  rfl

end Pullback

section Frames

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) {ι : Type u}
  {U : ι → Y.left.Opens} {g : ∀ i j, Γ(Y.left, U i ⊓ U j)}

/-- The line pulled back along a morphism over `k` is a line bundle. -/
theorem hasFrames_preimageCocycle (hU : iSup U = ⊤) (hone : ∀ i, g i i = 1)
    (hcocycle : ∀ (i j l : ι) (T : Y.left.Opens) (hi : T ≤ U i) (hj : T ≤ U j) (hl : T ≤ U l),
      restrictFun (le_inf hi hl) (g i l) =
        restrictFun (le_inf hj hl) (g j l) * restrictFun (le_inf hi hj) (g i j)) :
    HasFrames (X := X) (cocycleLine (fun i => f.left ⁻¹ᵁ U i) (preimageCocycle f.left g)) :=
  hasFrames_cocycleLine (iSup_preimage f.left hU) (preimageCocycle_self f.left hone)
    (preimageCocycle_mul f.left hcocycle)

/-- Frames go to frames. -/
theorem isFrame_cocyclePullbackMap (hU : iSup U = ⊤) (hone : ∀ i, g i i = 1)
    (hcocycle : ∀ (i j l : ι) (T : Y.left.Opens) (hi : T ≤ U i) (hj : T ≤ U j) (hl : T ≤ U l),
      restrictFun (le_inf hi hl) (g i l) =
        restrictFun (le_inf hj hl) (g j l) * restrictFun (le_inf hi hj) (g i j))
    {V : Y.left.Opens} {e : Γ(cocycleLine U g, V)} (he : IsFrame (cocycleLine U g) e) :
    IsFrame (X := X) (cocycleLine (fun i => f.left ⁻¹ᵁ U i) (preimageCocycle f.left g))
      ((cocyclePullbackMap f.left g).app V e) := by
  let e' : cocycleSections U g V := e
  refine isFrame_of_isUnit_components (iSup_preimage f.left hU)
    (preimageCocycle_self f.left hone) (preimageCocycle_mul f.left hcocycle)
    (pullbackSection f.left g V e') fun i => ?_
  have hf := isFrame_cocycleFrame hone hcocycle i
  obtain ⟨u, hu⟩ := (hf.map (inf_le_right : V ⊓ U i ≤ U i)).exists_unit
    (he.map (inf_le_left : V ⊓ U i ≤ V))
  have h := congrArg (fun q : cocycleSections U g (V ⊓ U i) =>
    restrictFun (le_inf le_rfl inf_le_right : V ⊓ U i ≤ (V ⊓ U i) ⊓ U i) (q.1 i)) hu
  change restrictFun _ (restrictFun _ (e'.1 i)) =
    restrictFun _ (restrictFun _ (u : Γ(Y.left, V ⊓ U i)) * restrictFun _ (g i i)) at h
  rw [hone, map_one, mul_one, restrictFun_restrictFun, restrictFun_restrictFun,
    restrictFun_self, restrictFun_self] at h
  show IsUnit (f.left.app (V ⊓ U i) (e'.1 i))
  rw [h]
  exact u.isUnit.map _

end Frames

end LanglandsSatake

end
