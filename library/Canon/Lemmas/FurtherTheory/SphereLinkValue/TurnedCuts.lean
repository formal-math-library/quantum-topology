import Canon.Lemmas.FurtherTheory.SphereLinkValue.TurnedPairs

/-!
# The number of a tangle with some components run backwards

When some components of a tangle whose strings join the two ends of each pair are run backwards, and
the pairs are turned back below it, the number at a point of the coend that the antipode fixes does
not change.

## Main results

* `FurtherTheory.isTurned_cutCups`: the little arcs with components run backwards.
* `FurtherTheory.exists_turnPairs_value`: the pairs that are turned fix the powers of the point.
* `FurtherTheory.cutNumber_turned`: the number does not change.
-/

universe v u

open Lyubashenko CategoryTheory MonoidalCategory TangleB Autonomous TangleB.RibbonCat

namespace FurtherTheory

/-! ### The combinatorics of the turned pairs -/

/-- The cups below the pairs that are turned are the little arcs with components run backwards. -/
theorem isTurned_cutCups : ∀ (m : ℕ) (δ : Fin m → Bool) {D : FramedHom [] (cutWord m)},
    D = cutCups m → IsTurned D [] (endFlags m δ) (turnedCups m δ)
  | 0, _, D, h => by
    subst h
    exact isTurned_strands [] rfl
  | m + 1, δ, D, h => by
    obtain ⟨D', hD'⟩ : ∃ D' : FramedHom [] (cutWord m), D' = cutCups m := ⟨_, rfl⟩
    have e : D = FramedHom.stacking.tensor (u := []) (FramedHom.cup false) D' := by
      rw [h, hD']
      exact (Category.id_comp _)
    have hc : D.NoCircles := h ▸ noCircles_cutCups (m + 1)
    have h₁ := isTurned_cup false (δ 0)
    rw [Bool.xor_false] at h₁
    obtain ⟨h', ht, hh⟩ := h₁.tensor (isTurned_cutCups m (fun j => δ j.succ) hD')
      ((FramedHom.stacking.isTensor_iff _ _ _).2 e) hc
    obtain rfl := (FramedHom.stacking.isTensor_iff _ _ _).1 hh
    exact ht

theorem isDet_turnIf : ∀ b : Bool, IsDet (turnIf b)
  | false => isDet_strands _
  | true => isDet_pairTurn

theorem noCircles_turnIf : ∀ b : Bool, (turnIf b).NoCircles
  | false => noCircles_strands _
  | true => noCircles_pairTurn

theorem isDet_turnPairs : ∀ (m : ℕ) (δ : Fin m → Bool), IsDet (turnPairs m δ)
  | 0, _ => isDet_strands _
  | m + 1, δ => (isDet_turnIf (δ 0)).tensor (isDet_turnPairs m _)

theorem noCircles_turnPairs : ∀ (m : ℕ) (δ : Fin m → Bool), (turnPairs m δ).NoCircles
  | 0, _ => noCircles_strands _
  | m + 1, δ => noCircles_tensor (noCircles_turnIf (δ 0)) (noCircles_turnPairs m _)

theorem admits_turnIf {S : Type*} [Nonempty S] (x : S) : ∀ b : Bool, (turnIf b).Admits [x, x] [x, x]
  | false => (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩
  | true => admits_pairTurn x x

theorem admits_turnPairs {S : Type*} [Nonempty S] : ∀ (m : ℕ) (δ : Fin m → Bool) (g : ℕ → S),
    (turnPairs m δ).Admits (pairColours m fun j _ => g j) (pairColours m fun j _ => g j)
  | 0, _, _ => (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩
  | m + 1, δ, g => (FramedHom.stacking.admits_tensor_iff _ _).2 ⟨[g 0, g 0], _, [g 0, g 0], _, rfl,
      rfl, admits_turnIf (g 0) (δ 0), admits_turnPairs m _ fun j => g (j + 1)⟩

section Coherence

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- A morphism of the first pair beside one of the others, followed by the comparison of the colours
and by the morphisms to the coend. -/
theorem turned_coherence {P Q P' Q' P'' Q'' F V W W' K K' : D} {s : P ⊗ Q ⟶ P' ⊗ Q'} {φ : V ⟶ W}
    {a : P' ⟶ P''} {b : Q' ⟶ Q''} {e : W ⟶ W'} {j : P ⊗ Q ⟶ F} {j' : P'' ⊗ Q'' ⟶ F} {g : F ⟶ F}
    {l : V ⟶ K} {l' : W' ⟶ K'} {G : K ⟶ K'} (h : s ≫ (a ⊗ₘ b) ≫ j' = j ≫ g)
    (h' : φ ≫ e ≫ l' = l ≫ G) :
    ((P ◁ (Q ◁ (λ_ V).inv ≫ (α_ Q (𝟙_ D) V).inv) ≫ (α_ P (Q ⊗ 𝟙_ D) V).inv) ≫
      ((𝟙 (P ⊗ Q ⊗ 𝟙_ D) ⊗≫ s ⊗≫ 𝟙 (P' ⊗ Q' ⊗ 𝟙_ D)) ⊗ₘ φ) ≫
        (α_ P' (Q' ⊗ 𝟙_ D) W).hom ≫ P' ◁ ((α_ Q' (𝟙_ D) W).hom ≫ Q' ◁ (λ_ W).hom)) ≫
      (a ⊗ₘ (b ⊗ₘ e)) ≫ (α_ P'' Q'' W').inv ≫ (j' ⊗ₘ l') =
    ((α_ P Q V).inv ≫ (j ⊗ₘ l)) ≫ (g ⊗ₘ G) := by
  have h₁ : (P ◁ (Q ◁ (λ_ V).inv ≫ (α_ Q (𝟙_ D) V).inv) ≫ (α_ P (Q ⊗ 𝟙_ D) V).inv) ≫
      ((𝟙 (P ⊗ Q ⊗ 𝟙_ D) ⊗≫ s ⊗≫ 𝟙 (P' ⊗ Q' ⊗ 𝟙_ D)) ⊗ₘ φ) ≫
        (α_ P' (Q' ⊗ 𝟙_ D) W).hom ≫ P' ◁ ((α_ Q' (𝟙_ D) W).hom ≫ Q' ◁ (λ_ W).hom) =
      (α_ P Q V).inv ≫ (s ⊗ₘ φ) ≫ (α_ P' Q' W).hom := by
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  rw [h₁, Category.assoc, Category.assoc, associator_inv_naturality_assoc, Iso.hom_inv_id_assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.assoc, tensorHom_comp_tensorHom,
    h, h']

end Coherence

section Values

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {γ : F ⟶ F}

/-- A pair that is turned, or not, acts on the coend by the antipode, or by the identity. -/
theorem exists_turnIf_value (hθ : TensorCat.IsRibbon θ)
    (hγ : TensorCat.IsDualCoendAntipode (𝟭 C) F i γ) (X : C) : ∀ b : Bool,
    ∃ (Y : C) (s : ((ᘁX : C)ᘁ : C) ⊗ (ᘁX : C) ⟶
        signedObj ((ᘁX : C), b) ⊗ signedObj ((ᘁX : C), !b))
      (a : signedObj ((ᘁX : C), b) ⟶ ((ᘁY : C)ᘁ : C)) (c : signedObj ((ᘁX : C), !b) ⟶ (ᘁY : C)),
      FramedHom.HasValue θ (turnIf b) [((ᘁX : C), false), ((ᘁX : C), true)]
        [((ᘁX : C), b), ((ᘁX : C), !b)] (𝟙 (((ᘁX : C)ᘁ : C) ⊗ (ᘁX : C) ⊗ 𝟙_ C) ⊗≫ s ⊗≫
          𝟙 (signedObj ((ᘁX : C), b) ⊗ signedObj ((ᘁX : C), !b) ⊗ 𝟙_ C)) ∧
      (∀ {α : List Bool} {vb vb' : List (C × Bool)}
        {e : listObj signedObj vb ⟶ listObj signedObj vb'}, IsTurnedLine θ α vb vb' e →
        IsTurnedLine θ (b :: b :: α) (((ᘁX : C), b) :: ((ᘁX : C), !b) :: vb)
          (((ᘁY : C), false) :: ((ᘁY : C), true) :: vb') (a ⊗ₘ (c ⊗ₘ e))) ∧
      s ≫ (a ⊗ₘ c) ≫ endLeg i Y = endLeg i X ≫ cond b γ (𝟙 F)
  | false => by
    refine ⟨X, 𝟙 _, 𝟙 _, 𝟙 _, ?_, ?_, ?_⟩
    · have h := FramedHom.hasValue_strands θ [((ᘁX : C), false), ((ᘁX : C), true)]
        (w := [false, true]) rfl
      refine (congrArg (FramedHom.HasValue θ (turnIf false) _ _) ?_).mp h
      exact (by monoidal : 𝟙 (((ᘁX : C)ᘁ : C) ⊗ (ᘁX : C) ⊗ 𝟙_ C) =
        𝟙 _ ⊗≫ 𝟙 (((ᘁX : C)ᘁ : C) ⊗ (ᘁX : C)) ⊗≫ 𝟙 _)
    · exact fun h => (h.cons false ((ᘁX : C), true)).cons false ((ᘁX : C), false)
    · exact (Category.id_comp _).trans ((congrArg (· ≫ endLeg i X) (id_tensorHom_id _ _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))
  | true => ⟨(ᘁX : C), _, (leftDualIso (ᘁX : C)).hom, (dualComparison θ (ᘁX : C)).hom,
      hasValue_pairTurn (ᘁX : C) rfl,
      fun h => (h.cons true ((ᘁX : C), false)).cons true ((ᘁX : C), true),
      turned_comp_endLeg hθ hγ X rfl⟩

/-- **The pairs that are turned act on the powers of the coend**, and the power of a point that the
antipode fixes is fixed. -/
theorem exists_turnPairs_value (hθ : TensorCat.IsRibbon θ)
    (hγ : TensorCat.IsDualCoendAntipode (𝟭 C) F i γ) {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≫ γ = Λ) :
    ∀ (m : ℕ) (δ : Fin m → Bool), ∃ G : BraidRep.tensorPow F m ⟶ BraidRep.tensorPow F m,
      powPoint Λ m ≫ G = powPoint Λ m ∧ ∀ X : Fin m → C, ∃ (vt : List (C × Bool)) (Y : Fin m → C)
        (φ : listObj signedObj (cutColours m X) ⟶ listObj signedObj vt)
        (e : listObj signedObj vt ⟶ listObj signedObj (cutColours m Y)),
        vt.map Prod.fst = (cutColours m X).map Prod.fst ∧ vt.map Prod.snd = turnedWord m δ ∧
        FramedHom.HasValue θ (turnPairs m δ) (cutColours m X) vt φ ∧
        IsTurnedLine θ (endFlags m δ) vt (cutColours m Y) e ∧
        φ ≫ e ≫ lineLegs i m Y = lineLegs i m X ≫ G
  | 0, _ => ⟨𝟙 _, Category.comp_id _, fun X => ⟨[], X, 𝟙 _, 𝟙 _, rfl, rfl,
      FramedHom.hasValue_strands θ [] rfl, .nil,
      (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)⟩⟩
  | m + 1, δ => by
    obtain ⟨G, hG, h⟩ := exists_turnPairs_value hθ hγ hΛ m fun j => δ j.succ
    refine ⟨cond (δ 0) γ (𝟙 F) ⊗ₘ G, ?_, fun X => ?_⟩
    · have h₁ : Λ ≫ cond (δ 0) γ (𝟙 F) = Λ := by cases δ 0 <;> simp [hΛ]
      exact (Category.assoc _ _ _).trans (congrArg ((λ_ (𝟙_ C)).inv ≫ ·)
        ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) h₁ hG)))
    · obtain ⟨vt, Y, φ, e, hv, hw, hφ, he, h₂⟩ := h fun j => X j.succ
      obtain ⟨Y₀, s, a, c, hs, hl, h₁⟩ := exists_turnIf_value hθ hγ (X 0) (δ 0)
      refine ⟨((ᘁ(X 0) : C), δ 0) :: ((ᘁ(X 0) : C), !δ 0) :: vt, Fin.cons Y₀ Y, _, _,
        congrArg (List.cons _) (congrArg (List.cons _) hv),
        congrArg (List.cons _) (congrArg (List.cons _) hw), hs.tensor hφ, hl he, ?_⟩
      rw [lineLegs_succ, lineLegs_succ]
      exact turned_coherence h₁ h₂

end Values

/-! ### The number -/

theorem IsTurned.noCircles {v w v' w' α β : List Bool} {f : FramedHom v w} {f' : FramedHom v' w'}
    (h : IsTurned f α β f') : f'.NoCircles := by
  obtain ⟨a, T, κ, -, -, -, -, h'⟩ := h
  exact ⟨_, _, h'⟩

/-- The flags of the ends are colours of the ends. -/
theorem IsTurned.admits {v w v' w' α β : List Bool} {f : FramedHom v w} {f' : FramedHom v' w'}
    (h : IsTurned f α β f') : f.Admits α β := by
  obtain ⟨a, T, κ, hf, hκ, hα, hβ, -⟩ := h
  exact ⟨a, 0, T, hf, κ, hκ, hα, hβ⟩

/-- There is one turned class. -/
theorem IsTurned.unique {v w v' w' α β : List Bool} {f : FramedHom v w} {f₁ f₂ : FramedHom v' w'}
    (h₁ : IsTurned f α β f₁) (h₂ : IsTurned f α β f₂) : f₁ = f₂ := by
  obtain ⟨a, T, κ, hf, hκ, hα, hβ, h⟩ := h₁
  exact h.eq (h₂.isClassOf hf hκ hα hβ)

variable {m : ℕ} {δ : Fin m → Bool} {f : FramedHom (cutWord m) []}
  {f' : FramedHom (turnedWord m δ) []}

/-- The strings join again the two ends of each pair. -/
theorem IsCut.turned (hf : IsCut f) (h : IsTurned f (endFlags m δ) [] f') :
    IsCut (FramedHom.stacking.comp (turnPairs m δ) f') := by
  refine ⟨(isDet_turnPairs m δ).noCircles_comp (noCircles_turnPairs m δ) h.noCircles,
    (FramedHom.stacking.admits_comp_iff _ _).2 ⟨_, ?_, h.admits_iff.2 hf.2⟩⟩
  rw [show (endLabels m).map Fin.val = pairColours m fun i _ => i from
    map_endLabels_eq_pairColours m id]
  exact admits_turnPairs m δ id

section Number

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {γ : F ⟶ F}

/-- **The number does not change when components are run backwards**, at a point that the antipode
fixes. -/
theorem cutNumber_turned (hγ : TensorCat.IsDualCoendAntipode (𝟭 C) F i γ) {Λ : 𝟙_ C ⟶ F}
    (hΛ : Λ ≫ γ = Λ) (hf : IsCut f) (h : IsTurned f (endFlags m δ) [] f') :
    cutNumber hθ i Λ m (FramedHom.stacking.comp (turnPairs m δ) f') = cutNumber hθ i Λ m f := by
  obtain ⟨Φ, hΦ, -⟩ := hf.existsUnique hθ hγ.1
  obtain ⟨G, hG, hv⟩ := exists_turnPairs_value hθ hγ hΛ m δ
  rw [cutNumber_eq hθ hγ.1 hf Λ hΦ, cutNumber_eq hθ hγ.1 (hf.turned h) Λ (Φ := G ≫ Φ) fun X => ?_,
    reassoc_of% hG]
  obtain ⟨vt, Y, φ, e, hfst, hsnd, hφ, he, h₁⟩ := hv X
  obtain ⟨L, hL⟩ := exists_isCutTangle_of_admits (f := f) hf.1 hf.2
  have hA : f'.Admits (vt.map Prod.fst) (([] : List (C × Bool)).map Prod.fst) := by
    rw [hfst]
    exact h.admits_iff.2 (hL.admits_cutColours X)
  have hψ := FramedHom.hasValue_cval hθ h.noCircles hA hsnd rfl
  obtain ⟨v, w, f₁, ψ, hf₁, hψ₁, h₂⟩ :=
    exists_hasValue_turned hθ.1 h.noCircles hψ h.symm.admits he .nil
  obtain ⟨rfl, rfl⟩ : v = cutWord m ∧ w = [] :=
    ⟨hf₁.words.1.trans h.symm.words.1.symm, hf₁.words.2⟩
  obtain rfl := hf₁.unique h.symm
  have h₃ := (hφ.comp hψ).eq_cval hθ (hf.turned h).1
  have h₄ := hψ₁.eq_cval hθ hf.1
  rw [← h₃, ← reassoc_of% h₁, hΦ, ← h₄, h₂]
  exact congrArg (φ ≫ ·) (Category.comp_id _)

end Number

end FurtherTheory
