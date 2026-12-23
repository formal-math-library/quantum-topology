import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeNetwork
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.TowerFrames

/-!
# A visit away from a vertex

At a vertex that a visit does not pass it has no point, so its layer there is the open vertex of
no strings and combing it is the change to empty bundles.

## Main results

* `LatticeConjectures.Modular.combedVisit_of_vert_ne`.
* `LatticeConjectures.Modular.visitLayer_of_vert_ne`.
* `LatticeConjectures.Modular.frameMatrix_combedLayer_of_vert_ne`: its matrix is the identity.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

/-- Families that correspond up to a scalar under isometric changes of the strings have amplitudes
that differ by that scalar. -/
theorem LatticeConjectures.SplitFamily.amplitude_of_intertwines {M : Type u} [Fintype M]
    [DecidableEq M] {T : FusionTheory M} {Xr X₁ X₂ Zr Z₁ Z₂ : T.Obj} {ν : SplitFamily Xr X₁ X₂}
    {μ : SplitFamily Zr Z₁ Z₂} {g : Xr ⟶ Zr} {g₁ : X₁ ⟶ Z₁} {g₂ : X₂ ⟶ Z₂} {c : ℂ}
    (h : ∀ A B, g ▷ (A ⊗ B) ≫ μ.app A B = c • (ν.app A B ≫ ((g₁ ▷ A) ⊗ₘ (g₂ ▷ B))))
    (h₁ : g₁ ≫ adjointHom g₁ = 𝟙 _) (h₂ : g₂ ≫ adjointHom g₂ = 𝟙 _)
    (y' y : Σ a b c, T.V a b c) (vr : simpleObj T y'.2.2.1 ⟶ Xr ⊗ simpleObj T y.2.2.1)
    (v₁ : simpleObj T y'.1 ⟶ X₁ ⊗ simpleObj T y.1)
    (v₂ : simpleObj T y'.2.1 ⟶ X₂ ⊗ simpleObj T y.2.1) :
    μ.amplitude y' y (vr ≫ g ▷ _) (v₁ ≫ g₁ ▷ _) (v₂ ≫ g₂ ▷ _) =
      c * ν.amplitude y' y vr v₁ v₂ := by
  simp only [SplitFamily.amplitude, adjointHom_comp, adjointHom_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc, reassoc_of% h]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, scalarOf_smul,
    tensorHom_comp_tensorHom_assoc, ← comp_whiskerRight_assoc, h₁, h₂, id_whiskerRight,
    Category.id_comp]

/-- A family that corresponds to another up to a scalar still does once the morphism put before it
is split off and its strings are changed further. -/
theorem LatticeConjectures.SplitFamily.restrict_intertwines {M : Type u} [Fintype M]
    [DecidableEq M] {T : FusionTheory M} {Xr X₁ X₂ Yr Y₁ Y₂ Zr Z₁ Z₂ : T.Obj}
    {ν : SplitFamily Xr X₁ X₂} {μ : SplitFamily Zr Z₁ Z₂} {g : Xr ⟶ Yr} {k : Yr ⟶ Zr}
    {m₁ : X₁ ⟶ Z₁} {m₂ : X₂ ⟶ Z₂} {j₁ : Z₁ ⟶ Y₁} {j₂ : Z₂ ⟶ Y₂} {n₁ : X₁ ⟶ Y₁}
    {n₂ : X₂ ⟶ Y₂} {c : ℂ} {A B : T.Obj}
    (h : (g ≫ k) ▷ (A ⊗ B) ≫ μ.app A B = c • (ν.app A B ≫ ((m₁ ▷ A) ⊗ₘ (m₂ ▷ B))))
    (h₁ : m₁ ≫ j₁ = n₁) (h₂ : m₂ ≫ j₂ = n₂) :
    g ▷ (A ⊗ B) ≫ (μ.restrict k j₁ j₂).app A B =
      c • (ν.app A B ≫ ((n₁ ▷ A) ⊗ₘ (n₂ ▷ B))) := by
  simp only [SplitFamily.restrict]
  rw [← comp_whiskerRight_assoc, reassoc_of% h, Linear.smul_comp, Category.assoc,
    tensorHom_comp_tensorHom, ← comp_whiskerRight, ← comp_whiskerRight, h₁, h₂]

/-- Families that correspond under isometric changes of the strings have the same matrices. -/
theorem LatticeConjectures.SplitFamily.frameMatrix_of_intertwines {M : Type u} [Fintype M]
    [DecidableEq M] {T : FusionTheory M} {Xr X₁ X₂ Zr Z₁ Z₂ : T.Obj} {ν : SplitFamily Xr X₁ X₂}
    {μ : SplitFamily Zr Z₁ Z₂} {g : Xr ⟶ Zr} {g₁ : X₁ ⟶ Z₁} {g₂ : X₂ ⟶ Z₂}
    (h : ∀ A B, g ▷ (A ⊗ B) ≫ μ.app A B = ν.app A B ≫ ((g₁ ▷ A) ⊗ₘ (g₂ ▷ B)))
    (h₁ : g₁ ≫ adjointHom g₁ = 𝟙 _) (h₂ : g₂ ≫ adjointHom g₂ = 𝟙 _) (out : Bool)
    {tr t₁ t₂ : M → M} (vr : ∀ a, simpleObj T (tr a) ⟶ Xr ⊗ simpleObj T a)
    (v₁ : ∀ a, simpleObj T (t₁ a) ⟶ X₁ ⊗ simpleObj T a)
    (v₂ : ∀ a, simpleObj T (t₂ a) ⟶ X₂ ⊗ simpleObj T a) :
    μ.frameMatrix out (fun a => vr a ≫ g ▷ _) (fun a => v₁ a ≫ g₁ ▷ _)
        (fun a => v₂ a ≫ g₂ ▷ _) = ν.frameMatrix out vr v₁ v₂ := by
  ext y' y
  have key := SplitFamily.amplitude_of_intertwines (c := 1) (fun A B => (h A B).trans
    (one_smul ℂ _).symm) h₁ h₂ y' y (simpleMap T y'.2.2.1 _ ≫ vr y.2.2.1)
      (simpleMap T y'.1 _ ≫ v₁ y.1) (simpleMap T y'.2.1 _ ≫ v₂ y.2.1)
  rw [one_mul, Category.assoc, Category.assoc, Category.assoc] at key
  simp only [SplitFamily.frameMatrix, Matrix.of_apply]
  rw [key]

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {p : P} {dir : E → D} {d : D} {i : ℕ}

/-- Away from the vertex of a visit there is neither its exit nor its entry. -/
theorem exitWord_eq_nil (h : Γ.vert d ≠ Γ.vert (L.entryPoint p i).1) :
    exitWord L dir p d i = [] ∧ entryWord L dir p d i = [] :=
  ⟨if_neg fun e => h ((congrArg Γ.vert e).symm.trans (L.vert_exitPoint (L.entryPoint_side p i))),
    if_neg fun e => h (congrArg Γ.vert e).symm⟩

variable (L) (hdir : Γ.IsBranching dir) (hi : i < L.visitCount p)
  {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) (lab : P → M) (B : T.Braiding)
include hdir hi

open Classical in
/-- Combing a visit away from its vertex is the change to empty bundles. -/
theorem combedVisit_of_vert_ne (h : Γ.vert d ≠ Γ.vert (L.entryPoint p i).1) :
    (λ_ (𝟙_ T.Obj)).inv ≫ eqToHom (by rw [(exitWord_eq_nil h).1, (exitWord_eq_nil h).2]; rfl) ≫
        combedVisit L hdir hi T lab B (d := d) =
      emptyBundle (pointLabel L lab) (funext (visitWords_eq_nil hdir hi h)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have key : ∀ {v u a c : List (Γ.SidePoint L.mid L.corner)}
      {f : pointsObj T (pointLabel L lab) (v ++ u) ⟶ pointsObj T (pointLabel L lab) (a ++ c)}
      (_ : IsCombing (fun x => pointObj T (pointLabel L lab x)) (fun x => x.2.2.1) (v ++ u)
        (a ++ c) f) (_ : v = []) (_ : u = []) (_ : a = []) (_ : c = [])
      (e : 𝟙_ T.Obj ⊗ 𝟙_ T.Obj =
        pointsObj T (pointLabel L lab) v ⊗ pointsObj T (pointLabel L lab) u)
      (e' : 𝟙_ T.Obj ⊗ 𝟙_ T.Obj =
        pointsObj T (pointLabel L lab) a ⊗ pointsObj T (pointLabel L lab) c),
      (λ_ (𝟙_ T.Obj)).inv ≫ eqToHom e ≫
          (appendIso (fun x => pointObj T (pointLabel L lab x)) v u).inv ≫ f ≫
            (appendIso (fun x => pointObj T (pointLabel L lab x)) a c).hom =
        (λ_ (𝟙_ T.Obj)).inv ≫ eqToHom e' := by
    intro v u a c f hf hv hu ha hc e e'
    subst hv hu ha hc
    cases hf
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Iso.inv_hom_id_assoc (λ_ (𝟙_ T.Obj)) _).trans (Category.id_comp _)
  exact key (exists_isCombing_visit hdir hi T lab B).choose_spec (exitWord_eq_nil h).1
    (exitWord_eq_nil h).2 (visitWords_eq_nil hdir hi h false) (visitWords_eq_nil hdir hi h true) _ _

open Classical in
/-- **The layer of a visit away from the root** is the family of empty strings. -/
theorem visitLayer_of_vert_ne {r : D} {out : Bool}
    (h : Γ.vert r ≠ Γ.vert (L.entryPoint p i).1) (A A' : T.Obj) :
    emptyBundle (pointLabel L lab) (funext (visitWords_eq_nil hdir hi h)) ▷ (A ⊗ A') ≫
        (visitLayer L T lab B p dir r out i).app A A' =
      unitFamily.app A A' ≫
        ((emptyBundle (pointLabel L lab) (funext (visitWords_eq_nil hdir hi
            (fun e => h ((vert_legs r).1.symm.trans e)))) ▷ A) ⊗ₘ
          (emptyBundle (pointLabel L lab) (funext (visitWords_eq_nil hdir hi
            (fun e => h ((vert_legs r).2.symm.trans e)))) ▷ A')) := by
  refine wordFamily_empty _ _ B (W := visitVertex L p dir r out i) _ _ _ (funext fun j => ?_) A A'
  refine List.filter_eq_nil_iff.2 fun x hx hxi => h ?_
  refine Eq.trans ?_ (vert_of_visitOf_eq hi (of_decide_eq_true hxi))
  simp only [cornerWord, selectPoints, List.mem_filter, mem_sideWord] at hx
  rw [hx.1.1]
  cases out <;> fin_cases j <;> simp [wordCorner, Γ.vert_rot_apply]

variable {L T lab B}

omit hdir hi in
/-- The change of no strings to the exit and the entry of a visit away from its vertex. -/
noncomputable def idleObj (b : {dir : E → D // Γ.IsBranching dir}) {d : D}
    {i : Fin (L.visitCount p)} (h : Γ.vert d ≠ Γ.vert (L.entryPoint p i).1) :
    𝟙_ T.Obj ⟶ curveObj T L b lab p d i :=
  (λ_ (𝟙_ T.Obj)).inv ≫ eqToHom (by
    rw [curveObj, (exitWord_eq_nil h).1, (exitWord_eq_nil h).2]; rfl)

omit hdir hi in
open Classical in
/-- **An idle visit keeps the state**: its layer on its exit and its entry, both empty, has the
identity as matrix between the vectors of no strings. -/
theorem frameMatrix_combedLayer_of_vert_ne (b : {dir : E → D // Γ.IsBranching dir}) {r : D}
    {out : Bool} {i : Fin (L.visitCount p)} (h : Γ.vert r ≠ Γ.vert (L.entryPoint p i).1) :
    (combedLayer T L b lab B p r out i).frameMatrix out
        (fun a => (λ_ (simpleObj T a)).inv ≫ idleObj b h ▷ simpleObj T a)
        (fun a => (λ_ (simpleObj T a)).inv ≫
          idleObj b (fun e => h ((vert_legs r).1.symm.trans e)) ▷ simpleObj T a)
        (fun a => (λ_ (simpleObj T a)).inv ≫
          idleObj b (fun e => h ((vert_legs r).2.symm.trans e)) ▷ simpleObj T a) = 1 := by
  have hu : ∀ (d : D) (hd : Γ.vert d ≠ Γ.vert (L.entryPoint p i).1),
      idleObj (T := T) (lab := lab) b hd ≫ adjointHom (idleObj b hd) = 𝟙 _ := fun d hd => by
    have key : ∀ {X : T.Obj} (q : 𝟙_ T.Obj ⊗ 𝟙_ T.Obj = X),
        ((λ_ (𝟙_ T.Obj)).inv ≫ eqToHom q) ≫ adjointHom ((λ_ (𝟙_ T.Obj)).inv ≫ eqToHom q) =
          𝟙 _ := by
      rintro X rfl
      simp [adjointHom_leftUnitor_inv]
    exact key _
  have hc : ∀ (d : D) (hd : Γ.vert d ≠ Γ.vert (L.entryPoint p i).1),
      idleObj b hd ≫ combedVisit L b.2 i.isLt T lab B =
        emptyBundle (pointLabel L lab) (funext (visitWords_eq_nil b.2 i.isLt hd)) :=
    fun d hd => (Category.assoc _ _ _).trans
      (combedVisit_of_vert_ne L b.2 i.isLt T lab B hd)
  refine (SplitFamily.frameMatrix_of_intertwines (ν := unitFamily) (fun A A' => ?_)
    (hu _ fun e => h ((vert_legs r).1.symm.trans e))
    (hu _ fun e => h ((vert_legs r).2.symm.trans e)) out
    (fun a => (λ_ (simpleObj T a)).inv) (fun a => (λ_ (simpleObj T a)).inv)
    fun a => (λ_ (simpleObj T a)).inv).trans ?_
  · refine (SplitFamily.restrict_intertwines
      (μ := visitLayer L T lab B p b.1 r out i) (c := 1)
      (m₁ := emptyBundle (pointLabel L lab) (funext (visitWords_eq_nil b.2 i.isLt
        fun e => h ((vert_legs r).1.symm.trans e))))
      (m₂ := emptyBundle (pointLabel L lab) (funext (visitWords_eq_nil b.2 i.isLt
        fun e => h ((vert_legs r).2.symm.trans e)))) ?_ ?_ ?_).trans (one_smul ℂ _)
    · rw [one_smul, hc r h]
      exact visitLayer_of_vert_ne L b.2 i.isLt T lab B h A A'
    all_goals
      rw [← hc, Category.assoc, (combedVisit_unitary L b.2 i.isLt T lab B).1, Category.comp_id]
  · cases out
    · exact SplitFamily.frameMatrix_unitFamily
    · rw [SplitFamily.frameMatrix_true]
      exact (congrArg (starRingEnd ℂ).mapMatrix SplitFamily.frameMatrix_unitFamily).trans
        (map_one _)

end LatticeConjectures.Modular
