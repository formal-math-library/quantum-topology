import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityHolonomic

/-!
# Duality exchanges the bounds on degrees

A property of objects of a derived category which is closed under extensions and holds for the
objects of `S` placed in a single degree of an interval holds for every object with cohomology in
`S` concentrated in that interval.  As the dual of a holonomic module is in degree zero, the dual
of a bounded complex with holonomic cohomology in degrees `≥ a` is in degrees `≤ -a`.

## Main results

* `LanglandsSatake.prop_of_homology_mem_interval`: dévissage by extensions.
* `LanglandsSatake.isLE_duality_of_isGE`: the exchange of bounds.
-/

noncomputable section

universe w u v

open CategoryTheory Limits Pretriangulated AlgebraicGeometry DerivedGeometry Opposite
open DerivedCategory

namespace LanglandsSatake

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- **Dévissage by extensions.** A property closed under extensions and true of zero objects and of
the objects of `S` placed in a degree between `a` and `b` is true of every complex in those degrees
with cohomology in `S`. -/
theorem prop_of_homology_mem_interval (P : ObjectProperty (DerivedCategory C))
    [P.IsClosedUnderIsomorphisms] (hzero : ∀ X, IsZero X → P X)
    (hext : ∀ T ∈ distTriang (DerivedCategory C), P T.obj₁ → P T.obj₃ → P T.obj₂)
    (S : ObjectProperty C) [S.IsClosedUnderIsomorphisms] {a b : ℤ}
    (hS : ∀ n, a ≤ n → n ≤ b → ∀ Y : C, S Y → P ((singleFunctor C n).obj Y))
    (X : DerivedCategory C) [X.IsGE a] [hXb : X.IsLE b]
    (hX : ∀ i, a ≤ i → i ≤ b → S ((homologyFunctor C i).obj X)) : P X := by
  suffices ∀ (m : ℕ) (c : ℤ) (Y : DerivedCategory C), c ≤ b → c + 1 ≤ a + m → Y.IsGE a →
      Y.IsLE c → (∀ i, a ≤ i → i ≤ c → S ((homologyFunctor C i).obj Y)) → P Y from
    this (b + 1 - a).toNat b X le_rfl (by omega) ‹_› hXb hX
  intro m
  induction m with
  | zero =>
    intro c Y _ h hGE hLE _
    exact hzero _ (TStructure.t.isZero Y c a (by omega))
  | succ m ih =>
    intro c Y hcb h hGE hLE hY
    let T := (TStructure.t.triangleLEGE (c - 1) c (by omega)).obj Y
    have hT : T ∈ distTriang _ := TStructure.t.triangleLEGE_distinguished (c - 1) c (by omega) Y
    have h₁ : T.obj₁.IsLE (c - 1) :=
      inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE (c - 1)).obj Y) (c - 1))
    have h₁' : T.obj₁.IsGE a :=
      inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE (c - 1)).obj Y) a)
    have h₃ : T.obj₃.IsGE c :=
      inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE c).obj Y) c)
    have h₃' : T.obj₃.IsLE c :=
      inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncGE c).obj Y) c)
    refine hext T hT (ih (c - 1) _ (by omega) (by omega) h₁' h₁ fun i hi hi' => ?_) ?_
    · have : Mono ((homologyFunctor C i).map T.mor₁) :=
        (HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i).2
          ((isZero_of_isGE T.obj₃ c (i - 1) (by omega)).eq_of_src _ _)
      have : Epi ((homologyFunctor C i).map T.mor₁) :=
        (HomologySequence.epi_homologyMap_mor₁_iff T hT i).2
          ((isZero_of_isGE T.obj₃ c i (by omega)).eq_of_tgt _ _)
      have := isIso_of_mono_of_epi ((homologyFunctor C i).map T.mor₁)
      exact S.prop_of_iso (asIso ((homologyFunctor C i).map T.mor₁)).symm (hY i hi (by omega))
    · rcases lt_or_ge c a with hca | hac
      · have := TStructure.t.isZero Y c a hca
        exact hzero _ ((TStructure.t.truncGE c).map_isZero this)
      · have : Mono ((homologyFunctor C c).map T.mor₂) :=
          (HomologySequence.mono_homologyMap_mor₂_iff T hT c).2
            ((isZero_of_isLE T.obj₁ (c - 1) c (by omega)).eq_of_src _ _)
        have : Epi ((homologyFunctor C c).map T.mor₂) :=
          (HomologySequence.epi_homologyMap_mor₂_iff T hT c (c + 1)).2
            ((isZero_of_isLE T.obj₁ (c - 1) (c + 1) (by omega)).eq_of_tgt _ _)
        have := isIso_of_mono_of_epi ((homologyFunctor C c).map T.mor₂)
        obtain ⟨e⟩ := nonempty_iso_single_homology T.obj₃ c
        exact P.prop_of_iso e.symm (hS c hac hcb _
          (S.prop_of_iso (asIso ((homologyFunctor C c).map T.mor₂)) (hY c hac le_rfl)))

end

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

open ClassicalLanglands

/-- **Duality exchanges the bounds on degrees**: the dual of a bounded complex with holonomic
cohomology in degrees `≥ a` is in degrees `≤ -a`. -/
theorem isLE_duality_of_isGE
    (A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hA : holonomicComplexes X A) (a : ℤ) [A.IsGE a] :
    ((duality X).obj (op A)).IsLE (-a) := by
  let P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :=
    fun K => ((duality X).obj (op K)).IsLE (-a)
  have : P.IsClosedUnderIsomorphisms :=
    ⟨fun e (h : TStructure.t.IsLE _ _) => TStructure.t.isLE_of_iso
      ((duality X).mapIso e.symm.op) _⟩
  obtain ⟨⟨-, b, hb⟩, hH⟩ := hA
  refine prop_of_homology_mem_interval P (fun K hK => TStructure.t.isLE_of_isZero
      ((duality X).map_isZero hK.op) _) (fun T hT h₁ h₃ => ?_) IsHolonomicDModule
    (a := a) (b := b) (fun n hn _ M hM => ?_) A (hXb := hb) fun i _ _ => hH i
  · obtain ⟨_, hh⟩ := exists_distinguished_duality_map X hT
    exact TStructure.t.isLE₂ _ hh _ h₃ h₁
  · let M₀ := (DerivedCategory.singleFunctor
      (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).obj M
    have h₀ : ((duality X).obj (op M₀)).IsLE 0 :=
      (DerivedCategory.isLE_iff _ 0).2 fun i hi => isZero_homology_duality_single hM hi.ne'
    obtain ⟨e⟩ := nonempty_iso_obj_shift (duality X) (exists_distinguished_duality_map X) M₀ (-n)
    let c := ((DerivedCategory.singleFunctors
      (SheafOfModules.{u} (differentialOperatorSheaf X))).shiftIso (-n) n 0 (by omega)).app M
    have := TStructure.t.isLE_shift ((duality X).obj (op M₀)) 0 (- -n) (-n) (by omega)
    have := TStructure.t.isLE_of_iso (e.symm ≪≫ (duality X).mapIso c.op.symm) (-n)
    exact TStructure.t.isLE_of_le _ (-n) (-a) (by omega)

end LanglandsSatake
