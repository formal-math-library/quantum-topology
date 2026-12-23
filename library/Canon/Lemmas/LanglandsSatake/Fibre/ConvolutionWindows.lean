/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsSatake.ConvolutionPairing
import Canon.Lemmas.LanglandsSatake.Convolution.CodimensionPairing
import Canon.Lemmas.LanglandsSatake.Convolution.GraphSmooth
import Canon.Lemmas.LanglandsSatake.Convolution.PairingClauses
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothSpaces

/-!
# The windows of a convolution pairing

The graph ambients of the windows are smooth spaces with smooth compositions, and the classes of a
universal pairing are even from some gap between the levels on, as they live on the parts of the
composition of graphs.  So the even part of a pairing agrees with it there, and with any choice of
families for the maps of objects it is natural.

## Main definitions

* `LanglandsSatake.windowSpace`, `LanglandsSatake.windowMult`: the windows as smooth spaces.
* `LanglandsSatake.windowHom`: a map of objects on each window.
* `LanglandsSatake.evenPairing`: the classes of a pairing where they are even, zero elsewhere.

## Main results

* `LanglandsSatake.exists_evenPairing_eq`: it agrees with the pairing from some gap on.
* `LanglandsSatake.IsNaturalPairing.evenPairing`: it is natural.
* `LanglandsSatake.evenPairing_assoc`: it is associative.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H]

section Spaces

variable (ρ : MatrixRealisation k H)

/-- The graph ambient of a window as a smooth space. -/
abbrev windowSpace (a b : ℕ) : SmoothSpace k :=
  ⟨graphAmbient ρ a b, smooth_graphAmbient ρ a b⟩

/-- The composition of graphs as a map of smooth spaces. -/
abbrev windowMult (a b c : ℕ) :
    (windowSpace ρ b c).prod (windowSpace ρ a b) ⟶ windowSpace ρ a c :=
  ⟨graphComp ρ a b c, smooth_graphComp ρ a b c⟩

end Spaces

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- A family of maps of the members for each map of objects. -/
def representative {A B : ρ.SatakeCategory P} (f : A ⟶ B) :
    StableSystem.compatibleFamilies k A.obj B.obj :=
  (StableSystem.Hom.mk_surjective f.hom).choose

theorem mk_representative {A B : ρ.SatakeCategory P} (f : A ⟶ B) :
    StableSystem.Hom.mk (representative ρ P f) = f.hom :=
  (StableSystem.Hom.mk_surjective f.hom).choose_spec

/-- The module of an object on a window. -/
abbrev windowObj (A : ρ.SatakeCategory P) (a b : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a b)) :=
  (graphLift ρ a b).obj (StableSystem.obj A.obj b)

/-- A map of objects on a window. -/
def windowHom {A B : ρ.SatakeCategory P} (f : A ⟶ B) (a b : ℕ) :
    windowObj ρ P A a b ⟶ windowObj ρ P B a b :=
  (graphLift ρ a b).map ((representative ρ P f).1 b)

variable {ρ P}
  [MonoidalCategory (ρ.SatakeCategory P)]
  (ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n)

/-- A family of classes if it is even, zero otherwise. -/
def evenPart {C : Type*} [Category C] [Abelian C] [HasExt C] {M N : C}
    (φ : ∀ n, Abelian.Ext M N n) : ∀ n, Abelian.Ext M N n :=
  open scoped Classical in if IsEven φ then φ else 0

theorem isEven_evenPart {C : Type*} [Category C] [Abelian C] [HasExt C] {M N : C}
    (φ : ∀ n, Abelian.Ext M N n) : IsEven (evenPart φ) := by
  unfold evenPart
  split
  · assumption
  · exact fun _ _ => rfl

theorem evenPart_eq_self {C : Type*} [Category C] [Abelian C] [HasExt C] {M N : C}
    {φ : ∀ n, Abelian.Ext M N n} (h : IsEven φ) : evenPart φ = φ :=
  if_pos h

variable (ρ P) in
/-- The even parts of all pairings, as data: a field of a structure keeps the types of the pairings
free of lifted proofs, which a definition with their binders does not. -/
structure EvenParts where
  /-- The classes. -/
  val : (∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n) →
    ∀ (A B : ρ.SatakeCategory P) (a b c : ℕ),
    ∀ n, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj (windowObj ρ P (A ⊗ B) a c))
      (liftPair ρ P A B a b c) n
  /-- They are the even parts. -/
  val_eq : ∀ ψ A B a b c, val ψ A B a b c = evenPart (ψ A B a b c)

theorem nonempty_evenParts : Nonempty (EvenParts ρ P) :=
  ⟨⟨fun ψ A B a b c => evenPart (ψ A B a b c), fun _ _ _ _ _ _ => rfl⟩⟩

/-- The classes of a pairing where they are even, zero elsewhere. -/
def evenPairing :
    (∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n) →
    ∀ (A B : ρ.SatakeCategory P) (a b c : ℕ),
    ∀ n, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj (windowObj ρ P (A ⊗ B) a c))
      (liftPair ρ P A B a b c) n :=
  (Classical.choice nonempty_evenParts).val

theorem evenPairing_eq (A B : ρ.SatakeCategory P) (a b c : ℕ) :
    evenPairing ψ A B a b c = evenPart (ψ A B a b c) :=
  (Classical.choice nonempty_evenParts).val_eq ψ A B a b c

theorem isEven_evenPairing (A B : ρ.SatakeCategory P) (a b c : ℕ) :
    IsEven (evenPairing ψ A B a b c) :=
  (evenPairing_eq ψ A B a b c).symm ▸ isEven_evenPart _

variable {ψ}

/-- **The classes of a universal pairing are even** from some gap between the levels on. -/
theorem exists_evenPairing_eq (h : IsUniversalPairing ρ P ψ) (A B : ρ.SatakeCategory P) :
    ∃ n₀, ∀ a b c, a + n₀ ≤ b → b + n₀ ≤ c → evenPairing ψ A B a b c = ψ A B a b c := by
  obtain ⟨n₀, h₀⟩ := h.exists_bijOn A B
  obtain ⟨N, -, hN⟩ := exists_hasSatakeLevel ρ P (A ⊗ B)
  refine ⟨n₀ + N, fun a b c hb hc => (evenPairing_eq ψ A B a b c).trans (evenPart_eq_self ?_)⟩
  obtain ⟨hS, hV⟩ := hN c (by omega)
  have hmem := (h₀ a b c (by omega) (by omega) _ hS (hV.mono (by omega))).mapsTo
    (Set.mem_univ (𝟙 (StableSystem.obj (A ⊗ B).obj c)))
  have e : (modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map
      (𝟙 (StableSystem.obj (A ⊗ B).obj c))) = 𝟙 _ :=
    (congrArg _ ((graphLift ρ a c).map_id _)).trans ((modulePullback _).map_id _)
  intro n hn
  have h0 := isEven_of_mem_codimensionClasses_graphComp ρ a b c b hmem n hn
  dsimp only [gradedPre] at h0
  rw [e, Abelian.Ext.mk₀_id_comp] at h0
  exact h0

/-- A square of classes along a functor and a bifunctor does not see how its objects and maps are
spelled. -/
theorem natural_congr {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Abelian D] [HasExt D] {F : C ⥤ D} {G : A ⥤ B ⥤ D} {Z Z' W W' : C} {X X' X₁ X₁' : A}
    {Y Y' Y₁ Y₁' : B} (hZ : Z = Z') (hW : W = W') (hX : X = X') (hX₁ : X₁ = X₁') (hY : Y = Y')
    (hY₁ : Y₁ = Y₁') {u : Z ⟶ W} {u' : Z' ⟶ W'} (hu : HEq u u') {f : X ⟶ X₁} {f' : X' ⟶ X₁'}
    (hf : HEq f f') {g : Y ⟶ Y₁} {g' : Y' ⟶ Y₁'} (hg : HEq g g')
    {x : ∀ n, Abelian.Ext (F.obj W) ((G.obj X₁).obj Y₁) n}
    {x' : ∀ n, Abelian.Ext (F.obj W') ((G.obj X₁').obj Y₁') n} (hx : HEq x x')
    {y : ∀ n, Abelian.Ext (F.obj Z) ((G.obj X).obj Y) n}
    {y' : ∀ n, Abelian.Ext (F.obj Z') ((G.obj X').obj Y') n} (hy : HEq y y')
    (h : gradedPre (F.map u) x = gradedPost y ((G.map f).app Y ≫ (G.obj X₁).map g)) :
    gradedPre (F.map u') x' = gradedPost y' ((G.map f').app Y' ≫ (G.obj X₁').map g') := by
  subst hZ hW hX hX₁ hY hY₁; cases hu; cases hf; cases hg; cases hx; cases hy
  exact h

/-- **The even part of a natural universal pairing is natural**, for the chosen families of the
maps. -/
theorem IsNaturalPairing.evenPairing (h : IsNaturalPairing ρ P ψ)
    (hu : IsUniversalPairing ρ P ψ) {A A' B B' : ρ.SatakeCategory P} (f : A ⟶ A')
    (g : B ⟶ B') : ∃ n₀, ∀ a b c, a + n₀ ≤ b → b + n₀ ≤ c →
      gradedPre ((modulePullback (graphComp ρ a b c)).map (windowHom ρ P (f ⊗ₘ g) a c))
          (LanglandsSatake.evenPairing ψ A' B' a b c) =
        gradedPost (LanglandsSatake.evenPairing ψ A B a b c)
          (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).map (windowHom ρ P f b c)).app _ ≫
            ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj _).map
              (windowHom ρ P g a b)) := by
  obtain ⟨n₁, h₁⟩ := exists_evenPairing_eq hu A B
  obtain ⟨n₂, h₂⟩ := exists_evenPairing_eq hu A' B'
  obtain ⟨n₃, h₃⟩ := h.exists_eq (mk_representative ρ P f) (mk_representative ρ P g)
    (mk_representative ρ P (f ⊗ₘ g))
  refine ⟨n₁ + n₂ + n₃, fun a b c hb hc => ?_⟩
  rw [h₁ a b c (by omega) (by omega), h₂ a b c (by omega) (by omega)]
  exact natural_congr (F := modulePullback (graphComp ρ a b c))
    (G := externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b))
    (Z := (graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))
    (W := (graphLift ρ a c).obj (StableSystem.obj (A' ⊗ B').obj c))
    (X := (graphLift ρ b c).obj (StableSystem.obj A.obj c))
    (X₁ := (graphLift ρ b c).obj (StableSystem.obj A'.obj c))
    (Y := (graphLift ρ a b).obj (StableSystem.obj B.obj b))
    (Y₁ := (graphLift ρ a b).obj (StableSystem.obj B'.obj b))
    (Z' := windowObj ρ P (A ⊗ B) a c) (W' := windowObj ρ P (A' ⊗ B') a c)
    (X' := windowObj ρ P A b c) (X₁' := windowObj ρ P A' b c) (Y' := (graphLift ρ a b).obj (StableSystem.obj B.obj b))
    (Y₁' := windowObj ρ P B' a b) rfl rfl rfl rfl rfl rfl
    (u' := windowHom ρ P (f ⊗ₘ g) a c) HEq.rfl (f' := windowHom ρ P f b c) HEq.rfl
    (g' := windowHom ρ P g a b) HEq.rfl (x := ψ A' B' a b c) (x' := ψ A' B' a b c) HEq.rfl (y := ψ A B a b c) (y' := ψ A B a b c) HEq.rfl
    (h₃ a b c (by omega) (by omega))

variable (ρ P) in
/-- **The even part of an associative universal pairing is associative**, for the chosen families
of the constraints. -/
theorem evenPairing_assoc (hu : IsUniversalPairing ρ P ψ) (ha : IsAssociativePairing ρ P ψ)
    (A B D : ρ.SatakeCategory P) :
    ∃ n₀, ∀ a b c e, a + n₀ ≤ b → b + n₀ ≤ c → c + n₀ ≤ e →
      IsAssociatedPairings externalProduct (fun U V => externalPairing U V) (graphComp ρ b c e)
        (graphComp ρ a b e) (graphComp ρ a b c) (graphComp ρ a c e)
        (graphComp_assoc ρ a b c e).symm
        (evenPairing ψ A B b c e) (evenPairing ψ (A ⊗ B) D a b e) (evenPairing ψ B D a b c)
        (evenPairing ψ A (B ⊗ D) a c e) (windowHom ρ P (α_ A B D).hom a e) := by
  obtain ⟨n₁, h₁⟩ := exists_evenPairing_eq hu (A ⊗ B) D
  obtain ⟨n₂, h₂⟩ := exists_evenPairing_eq hu A B
  obtain ⟨n₃, h₃⟩ := exists_evenPairing_eq hu A (B ⊗ D)
  obtain ⟨n₄, h₄⟩ := exists_evenPairing_eq hu B D
  have h₀ := ha A B D (representative ρ P (α_ A B D).hom) (mk_representative ρ P (α_ A B D).hom)
  obtain ⟨n₀, h₀⟩ := h₀
  refine ⟨n₀ + n₁ + n₂ + n₃ + n₄, fun a b c e hb hc he => ?_⟩
  rw [h₁ a b e (by omega) (by omega), h₂ b c e (by omega) (by omega),
    h₃ a c e (by omega) (by omega), h₄ a b c (by omega) (by omega)]
  exact h₀ a b c e (by omega) (by omega) (by omega)

end LanglandsSatake

end
