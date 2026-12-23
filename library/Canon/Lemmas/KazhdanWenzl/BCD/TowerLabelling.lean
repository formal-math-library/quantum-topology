/-
A one-box labelling from a power tower with a corner rule whose vertices are Young diagrams.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxLevel
import Canon.Lemmas.KazhdanWenzl.BCD.CornerEigen

/-!
# The labelling of the simple objects by the vertices of a walk rule

* `TubaWenzl.Tower.CornerRule.exists_labelling`: let the vertices of the walk rule be the diagrams
  of `S`, joined when they differ by one box. If every simple object is a retract of a power of the
  generating object and powers of different parity have no morphisms between them, the objects of
  the vertices are a one-box labelling by `S`, and the braiding of the generating object has the
  eigenvalues of the tower on the objects of degree two and on the unit object.
-/

namespace TubaWenzl.Tower.CornerRule

open CategoryTheory MonoidalCategory Limits KazhdanWenzl

universe w v u

variable {k : Type w} [Field k] {P : Param k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [IsIdempotentComplete C]
  [HasKernels C] [TensorCat.IsSemisimple C]
  {X : C} {T : Tower P fun n => End (lpow X n)} {Γ : WalkRule P} (K : T.CornerRule Γ)
  {p : ExactPairing X X} {γ : k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [HasKernels C]
  [TensorCat.IsSemisimple C] in
/-- Two vertices whose objects at their degrees are isomorphic have degrees of one parity, if
powers of different parity have no morphisms between them. -/
theorem deg_modEq_of_iso (hpar : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow X m ⟶ lpow X m', f = 0)
    {a b : Γ.V} (e : K.obj (WalkRule.atLevel_deg a) ≅ K.obj (WalkRule.atLevel_deg b)) :
    Γ.deg a ≡ Γ.deg b [MOD 2] := by
  by_contra hne
  refine K.id_ne_zero (WalkRule.atLevel_deg a) ?_
  have h := hpar _ _ hne
    (K.proj (WalkRule.atLevel_deg a) ≫ e.hom ≫ K.incl (WalkRule.atLevel_deg b))
  have h' := congrArg
    (fun f => K.incl (WalkRule.atLevel_deg a) ≫ f ≫ K.proj (WalkRule.atLevel_deg b) ≫ e.inv) h
  simpa using h'

omit [HasKernels C] in
/-- Vertices with isomorphic objects are equal. -/
theorem eq_of_iso (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0)
    (hpar : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow X m ⟶ lpow X m', f = 0)
    {a b : Γ.V} (e : K.obj (WalkRule.atLevel_deg a) ≅ K.obj (WalkRule.atLevel_deg b)) :
    a = b := by
  by_contra hne
  have hp : Γ.deg a % 2 = Γ.deg b % 2 := K.deg_modEq_of_iso hpar e
  have ha : Γ.AtLevel (max (Γ.deg a) (Γ.deg b)) a := ⟨le_max_left _ _, by omega⟩
  have hb : Γ.AtLevel (max (Γ.deg a) (Γ.deg b)) b := ⟨le_max_right _ _, by omega⟩
  obtain ⟨ea⟩ := K.nonempty_iso_obj_deg hT hγ ha
  obtain ⟨eb⟩ := K.nonempty_iso_obj_deg hT hγ hb
  have hs := K.simple_obj ha
  exact id_nonzero (K.obj ha) (by
    rw [← (ea ≪≫ e ≪≫ eb.symm).hom_inv_id, K.hom_eq_zero ha hb hne (ea ≪≫ e ≪≫ eb.symm).hom,
      zero_comp])

include K in
/-- The objects of the vertices label the simple objects under the one-box rule, and the braiding
of the generating object has the eigenvalues of the tower. -/
theorem exists_labelling (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0)
    (hret : ∀ Z : C, Simple Z → ∃ m, Nonempty (Retract Z (lpow X m)))
    (hpar : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow X m ⟶ lpow X m', f = 0)
    {S : Set YoungDiagram} (f : Γ.V → YoungDiagram) (hf : Function.Injective f)
    (hS : Set.range f = S) (hroot : f Γ.root = ⊥)
    (hnbr : ∀ a b, b ∈ Γ.nbr a ↔ Adjacent (f a) (f b)) (hbox : oneBox ∈ S) :
    ∃ Y : YoungDiagram → C, IsBoxRuleLabelling S Y ∧
      (∀ a, Nonempty (Y (f a) ≅ K.obj (WalkRule.atLevel_deg a))) ∧ Nonempty (Y oneBox ≅ X) ∧
      (∀ b c, b ∈ Γ.nbr Γ.root → c ∈ Γ.nbr b → Γ.deg c = 2 →
        Nontrivial (Y (f c) ⟶ X ⊗ X) ∧
          TensorCat.rSymbol k X X (Y (f c)) = (γ * Γ.val b c) • LinearMap.id) ∧
      Nontrivial (𝟙_ C ⟶ X ⊗ X) ∧
        TensorCat.rSymbol k X X (𝟙_ C) = Tower.unitEigenvalue k P γ • LinearMap.id := by
  classical
  let O : Γ.V → C := fun a => K.obj (WalkRule.atLevel_deg a)
  let Y : YoungDiagram → C := fun μ => if h : ∃ a, f a = μ then O h.choose else 𝟙_ C
  have hY : ∀ a, Y (f a) = O a := fun a => by
    have h : ∃ a', f a' = f a := ⟨a, rfl⟩
    simp only [Y, dif_pos h]
    rw [hf h.choose_spec]
  subst hS
  obtain ⟨b, hb⟩ := hbox
  have hb' : b ∈ Γ.nbr Γ.root := by
    rw [hnbr, hroot, hb]
    exact Or.inl ⟨bot_le, by rw [YoungDiagram.card_bot]; rfl⟩
  obtain ⟨iB⟩ := K.nonempty_iso_generator hT hb'
  obtain ⟨jB⟩ := K.nonempty_iso_obj_deg hT hγ (WalkRule.atLevel_root.succ hb')
  let boxIso : Y oneBox ≅ X := eqToIso ((congrArg Y hb).symm.trans (hY b)) ≪≫ jB.symm ≪≫ iB
  obtain ⟨r0⟩ := K.nonempty_iso_obj_deg hT hγ (WalkRule.atLevel_root (Γ := Γ))
  refine ⟨Y, ⟨⟨Γ.root, hroot⟩, ⟨b, hb⟩,
    ⟨K.rootIso.symm ≪≫ r0 ≪≫ eqToIso ((hY Γ.root).symm.trans (congrArg Y hroot))⟩,
    ?_, ?_, ?_⟩, fun a => ⟨eqToIso (hY a)⟩, ⟨boxIso⟩, fun b' c hb'' hc hdeg => ?_,
    (K.rSymbol_unit hT hγ hb').1,
    (K.rSymbol_unit hT hγ hb').2⟩
  · rintro _ ⟨a, rfl⟩
    rw [hY]
    exact K.simple_obj _
  · intro Z hZ
    obtain ⟨m, ⟨R⟩⟩ := hret Z hZ
    obtain ⟨a, ha, ⟨e⟩⟩ := K.exists_iso_of_simple hZ R
    obtain ⟨e'⟩ := K.nonempty_iso_obj_deg hT hγ ha
    refine ⟨f a, ⟨⟨a, rfl⟩, ⟨e ≪≫ e' ≪≫ eqToIso (hY a).symm⟩⟩, ?_⟩
    rintro _ ⟨⟨a', rfl⟩, ⟨e''⟩⟩
    exact congrArg f
      (K.eq_of_iso hT hγ hpar (eqToIso (hY a').symm ≪≫ e''.symm ≪≫ e ≪≫ e'))
  · rintro _ ⟨a, rfl⟩
    obtain ⟨s, r, hsr, hsr', hrs, -⟩ := K.exists_decomposition hT (WalkRule.atLevel_deg a)
    let ι := {ν // ν ∈ Set.range f ∧ Adjacent (f a) ν}
    let φ : {c // c ∈ Γ.nbr a} → ι := fun c => ⟨f c.1, ⟨c.1, rfl⟩, (hnbr _ _).1 c.2⟩
    have hφ : Function.Bijective φ := by
      refine ⟨fun c d h => Subtype.ext (hf (congrArg Subtype.val h)), ?_⟩
      rintro ⟨_, ⟨c, rfl⟩, hc⟩
      exact ⟨⟨c, (hnbr _ _).2 hc⟩, rfl⟩
    let E := Equiv.ofBijective φ hφ
    have : Fintype ι := Fintype.ofEquiv _ E
    have hiso : ∀ ν : ι,
        Nonempty (K.obj ((WalkRule.atLevel_deg a).succ (E.symm ν).2) ≅ Y ν.1) := fun ν => by
      obtain ⟨e⟩ := K.nonempty_iso_obj_deg hT hγ ((WalkRule.atLevel_deg a).succ (E.symm ν).2)
      refine ⟨e ≪≫ eqToIso ?_⟩
      rw [← congrArg (fun x : ι => x.1) (E.apply_symm_apply ν)]
      exact (hY _).symm
    let t : ∀ ν : ι, _ ≅ Y ν.1 := fun ν => (hiso ν).some
    let i₀ : Y (f a) ⊗ Y oneBox ≅ O a ⊗ X :=
      whiskerRightIso (eqToIso (hY a)) _ ≪≫ whiskerLeftIso _ boxIso
    let β : Bicone fun ν : ι => Y ν.1 :=
      { pt := Y (f a) ⊗ Y oneBox
        π := fun ν => i₀.hom ≫ r (E.symm ν) ≫ (t ν).hom
        ι := fun ν => (t ν).inv ≫ s (E.symm ν) ≫ i₀.inv
        ι_π := fun ν ν' => by
          split_ifs with h
          · subst h
            simp [reassoc_of% hsr (E.symm ν)]
          · simp [reassoc_of% hsr' (E.symm ν) (E.symm ν') (fun he => h (E.symm.injective he))] }
    have htot : ∑ ν, β.π ν ≫ β.ι ν = 𝟙 β.pt := by
      calc ∑ ν, β.π ν ≫ β.ι ν
          = ∑ ν : ι, i₀.hom ≫ (r (E.symm ν) ≫ s (E.symm ν)) ≫ i₀.inv := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            simp [β]
        _ = i₀.hom ≫ (∑ c, r c ≫ s c) ≫ i₀.inv := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]
            exact Equiv.sum_comp E.symm fun c => i₀.hom ≫ (r c ≫ s c) ≫ i₀.inv
        _ = _ := by
            rw [hrs]
            exact (congrArg (i₀.hom ≫ ·) (Category.id_comp _)).trans i₀.hom_inv_id
    have hlim : β.IsBilimit := isBilimitOfTotal _ htot
    have : HasBiproduct fun ν : ι => Y ν.1 := HasBiproduct.mk ⟨β, hlim⟩
    exact ⟨this, ⟨biproduct.uniqueUpToIso _ hlim⟩⟩
  · exact K.rSymbol_of_deg_eq_two hT hγ hb'' hc hdeg (eqToIso (hY c))

end TubaWenzl.Tower.CornerRule
