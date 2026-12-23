/-
2-morphisms of graded 2-vector spaces that scale each summand.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.PlainTensor

/-!
# Scaled relabellings

A 2-morphism of graded 2-vector spaces scales by `w` when it relabels the basis and multiplies a
vector from the summand `x` by `w x`.  Composites, whiskerings and tensor products of such
2-morphisms are again of this kind, and two of them into a 1-morphism with one basis vector at
each summand are equal once their weights are.

## Main definitions

* `HigherFusion.GradedTwoVect.ScalesBy`: relabellings with a weight on summands.
* `HigherFusion.GradedTwoVect.Moves`: 1-morphisms whose targets are a function of their sources.
-/

universe u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} {X Y Z : GradedTwoVect k G}

/-- The target of every basis vector of `f` is `φ` of its source. -/
def Moves (f : X ⟶ Y) (φ : X.ι → Y.ι) : Prop := ∀ b, f.tgt b = φ (f.src b)

/-- A 2-morphism that relabels the basis and multiplies a vector from the summand `x` by `w x`. -/
def ScalesBy {f g : X ⟶ Y} (η : f ⟶ g) (w : X.ι → k) : Prop :=
  ∃ (e : f.basis ≃ g.basis) (hs : ∀ b, g.src (e b) = f.src b)
    (ht : ∀ b, g.tgt (e b) = f.tgt b), η = monoHom e (fun b => w (f.src b)) hs ht

namespace ScalesBy

variable {f g h : X ⟶ Y}

theorem of_isPlain (η : f ⟶ g) [hη : IsPlain η] : ScalesBy η fun _ => 1 :=
  let ⟨e, hs, ht, he⟩ := hη.exists_eq
  ⟨e, hs, ht, he⟩

theorem comp {η : f ⟶ g} {θ : g ⟶ h} {w w' : X.ι → k} (hη : ScalesBy η w)
    (hθ : ScalesBy θ w') : ScalesBy (η ≫ θ) fun x => w x * w' x := by
  obtain ⟨e, hs, ht, rfl⟩ := hη
  obtain ⟨e', hs', ht', rfl⟩ := hθ
  exact ⟨_, trans_src e hs e' hs', trans_tgt e ht e' ht',
    (monoHom_comp e _ hs ht e' _ hs' ht').trans
    (monoHom_congr (fun _ => rfl) fun b =>
      congrArg (fun x => w (f.src b) * w' x) (hs b))⟩

theorem inv {e : f ≅ g} {w : X.ι → k} (h : ScalesBy e.hom w) :
    ScalesBy e.inv fun x => (w x)⁻¹ := by
  obtain ⟨φ, hs, ht, he⟩ := h
  have hne : ∀ b, w (f.src b) ≠ 0 := fun b hb => by
    have h1 : (e.hom ≫ e.inv).mat b b = (1 : k) := by rw [e.hom_inv_id, id_mat, if_pos rfl]
    rw [he, monoHom_comp_mat, hb, zero_mul] at h1
    exact zero_ne_one h1
  have he' : e = monoIso φ (fun b => Units.mk0 (w (f.src b)) (hne b)) hs ht := Iso.ext he
  refine ⟨φ.symm, symm_src φ hs, symm_tgt φ ht, ?_⟩
  rw [he', monoIso_inv]
  refine monoHom_congr (fun _ => rfl) fun d => ?_
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, symm_src φ hs]

theorem congr {η : f ⟶ g} {w w' : X.ι → k} (h : ScalesBy η w) (hw : ∀ x, w x = w' x) :
    ScalesBy η w' :=
  funext hw ▸ h

theorem symm {e : f ≅ g} {w : X.ι → k} (h : ScalesBy e.hom w) :
    ScalesBy e.symm.hom fun x => (w x)⁻¹ :=
  h.inv

theorem trans {e : f ≅ g} {e' : g ≅ h} {w w' : X.ι → k} (he : ScalesBy e.hom w)
    (he' : ScalesBy e'.hom w') : ScalesBy (e ≪≫ e').hom fun x => w x * w' x :=
  he.comp he'

theorem bicategoricalComp {i : X ⟶ Y} {c : BicategoricalCoherence g h}
    {η : f ⟶ g} {θ : h ⟶ i} {w w' : X.ι → k} (hη : ScalesBy η w) (hθ : ScalesBy θ w')
    (hc : IsPlain c.iso.hom) :
    ScalesBy (@CategoryTheory.bicategoricalComp _ _ _ _ _ _ _ _ c η θ)
      fun x => w x * ((1 : k) * w' x) :=
  hη.comp ((of_isPlain c.iso.hom).comp hθ)

theorem whiskerLeft (l : X ⟶ Y) {φ : X.ι → Y.ι} {g g' : Y ⟶ Z} {η : g ⟶ g'}
    {w : Y.ι → k} (hη : ScalesBy η w) (hl : Moves l φ) : ScalesBy (l ◁ η) fun x => w (φ x) := by
  obtain ⟨e, hs, ht, rfl⟩ := hη
  exact ⟨_, whiskerLeftEquiv_src l e hs, whiskerLeftEquiv_tgt l e hs ht,
    (whiskerLeft_monoHom l e _ hs ht).trans (monoHom_congr (fun _ => rfl)
      fun p => congrArg w (p.meet.symm.trans (hl p.fst)))⟩

theorem whiskerRight {η : f ⟶ g} {w : X.ι → k} (hη : ScalesBy η w) (l : Y ⟶ Z) :
    ScalesBy (η ▷ l) w := by
  obtain ⟨e, hs, ht, rfl⟩ := hη
  exact ⟨_, whiskerRightEquiv_src e hs ht l, whiskerRightEquiv_tgt e ht l,
    monoHom_whiskerRight e _ hs ht l⟩

/-- Two scaled relabellings into a 1-morphism with one basis vector at each summand are equal
once their weights are. -/
theorem eq (hg : Function.Injective g.src) {η θ : f ⟶ g} {w w' : X.ι → k} (hη : ScalesBy η w)
    (hθ : ScalesBy θ w') (hw : ∀ x, w x = w' x) : η = θ := by
  obtain ⟨e, hs, ht, rfl⟩ := hη
  obtain ⟨e', hs', ht', rfl⟩ := hθ
  exact monoHom_congr_of_injective hg fun b => hw _

/-- Equal scaled relabellings have equal weights where one of these does not vanish. -/
theorem weight_eq {η : f ⟶ g} {w w' : X.ι → k} (hη : ScalesBy η w) (hη' : ScalesBy η w')
    (b : f.basis) (hb : w (f.src b) ≠ 0) : w (f.src b) = w' (f.src b) := by
  obtain ⟨e, hs, ht, rfl⟩ := hη
  obtain ⟨e', hs', ht', he⟩ := hη'
  have h' := congrArg (fun η => η.mat b (e b)) he
  simp only [monoHom_mat_apply] at h'
  change _ = ite _ _ _ at h'
  split_ifs at h' with he'
  · exact h'
  · exact absurd h' hb

end ScalesBy

/-! ### The tensor product -/

omit [Field k] in
theorem moves_id (X : GradedTwoVect k G) : Moves (𝟙 X) fun x => x := fun _ => rfl

omit [Field k] in
theorem Moves.comp {f : X ⟶ Y} {g : Y ⟶ Z} {φ : X.ι → Y.ι} {ψ : Y.ι → Z.ι} (hf : Moves f φ)
    (hg : Moves g ψ) : Moves (f ≫ g) fun x => ψ (φ x) :=
  fun p => (hg p.snd).trans (congrArg ψ (p.meet.symm.trans (hf p.fst)))

variable [Monoid G] {A B C A' B' : GradedTwoVect k G}

theorem Moves.tensorHom {f : A ⟶ A'} {g : B ⟶ B'} {φ : A.ι → A'.ι} {ψ : B.ι → B'.ι}
    {χ : ((tensorAssociator k G).tensorObj A B).ι → ((tensorAssociator k G).tensorObj A' B').ι}
    (hf : Moves f φ) (hg : Moves g ψ) (h : χ = fun x => Prod.map φ ψ x) :
    Moves ((tensorAssociator k G).tensorHom f g) χ :=
  fun b => h ▸ Prod.ext (hf b.1) (hg b.2)

theorem moves_assocApp (A B C : GradedTwoVect k G)
    {φ : ((tensorAssociator k G).tensorObj ((tensorAssociator k G).tensorObj A B) C).ι →
      ((tensorAssociator k G).tensorObj A ((tensorAssociator k G).tensorObj B C)).ι}
    (h : φ = fun x => Equiv.prodAssoc A.ι B.ι C.ι x) :
    Moves ((tensorAssociator k G).assocApp A B C) φ :=
  fun _ => h ▸ rfl

theorem moves_assocInvApp (A B C : GradedTwoVect k G)
    {φ : ((tensorAssociator k G).tensorObj A ((tensorAssociator k G).tensorObj B C)).ι →
      ((tensorAssociator k G).tensorObj ((tensorAssociator k G).tensorObj A B) C).ι}
    (h : φ = fun x => (Equiv.prodAssoc A.ι B.ι C.ι).symm x) :
    Moves ((tensorAssociator k G).assocInvApp A B C) φ :=
  fun _ => h ▸ rfl

namespace ScalesBy

theorem tensor₂ {f f' : A ⟶ A'} {g g' : B ⟶ B'} {η : f ⟶ f'} {θ : g ⟶ g'} {w : A.ι → k}
    {w' : B.ι → k} (hη : ScalesBy η w) (hθ : ScalesBy θ w') :
    ScalesBy (GradedTwoVect.tensor₂ η θ) fun x => w x.1 * w' x.2 := by
  obtain ⟨e, hs, ht, rfl⟩ := hη
  obtain ⟨e', hs', ht', rfl⟩ := hθ
  exact ⟨_, pairEquiv_src e e' hs hs', pairEquiv_tgt e e' ht ht',
    tensor₂_monoHom e e' _ _ hs ht hs' ht'⟩

theorem tensorRightIso3 {a b c d b' c' : GradedTwoVect k G} {x₁ : a ⟶ b} {x₂ : b ⟶ c}
    {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}
    {e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃} {w : a.ι → k} (he : ScalesBy e.hom w)
    (A : GradedTwoVect k G) :
    ScalesBy ((tensorAssociator k G).tensorRightIso3 e A).hom fun x => w x.1 := by
  have h := ((of_isPlain (whiskerLeftIso ((tensorAssociator k G).tensorHom x₁ (𝟙 A))
      (tensorator (tensorAssociator k G).tensor x₂ x₃ (𝟙 A) (𝟙 A))).hom).comp
    ((of_isPlain (tensorator (tensorAssociator k G).tensor x₁ _ (𝟙 A) _).hom).comp
      ((he.tensor₂ (of_isPlain (𝟙 (𝟙 A ≫ 𝟙 A ≫ 𝟙 A)))).comp
        ((of_isPlain (tensorator (tensorAssociator k G).tensor y₁ _ (𝟙 A) _).symm.hom).comp
          (of_isPlain (whiskerLeftIso ((tensorAssociator k G).tensorHom y₁ (𝟙 A))
            (tensorator (tensorAssociator k G).tensor y₂ y₃ (𝟙 A) (𝟙 A)).symm).hom)))))
  simp only [one_mul, mul_one] at h
  simpa only [TensorAssociator.tensorRightIso3, Iso.trans_hom, Iso.refl_hom, tensorHomIso_hom,
    Category.assoc] using h

theorem tensorLeftIso3 (A : GradedTwoVect k G) {a b c d b' c' : GradedTwoVect k G} {x₁ : a ⟶ b}
    {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}
    {e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃} {w : a.ι → k} (he : ScalesBy e.hom w) :
    ScalesBy ((tensorAssociator k G).tensorLeftIso3 A e).hom fun x => w x.2 := by
  have h := ((of_isPlain (whiskerLeftIso ((tensorAssociator k G).tensorHom (𝟙 A) x₁)
      (tensorator (tensorAssociator k G).tensor (𝟙 A) (𝟙 A) x₂ x₃)).hom).comp
    ((of_isPlain (tensorator (tensorAssociator k G).tensor (𝟙 A) _ x₁ _).hom).comp
      (((of_isPlain (𝟙 (𝟙 A ≫ 𝟙 A ≫ 𝟙 A))).tensor₂ he).comp
        ((of_isPlain (tensorator (tensorAssociator k G).tensor (𝟙 A) _ y₁ _).symm.hom).comp
          (of_isPlain (whiskerLeftIso ((tensorAssociator k G).tensorHom (𝟙 A) y₁)
            (tensorator (tensorAssociator k G).tensor (𝟙 A) (𝟙 A) y₂ y₃).symm).hom)))))
  simp only [one_mul, mul_one] at h
  simpa only [TensorAssociator.tensorLeftIso3, Iso.trans_hom, Iso.refl_hom, tensorHomIso_hom,
    Category.assoc] using h

end ScalesBy

end HigherFusion.GradedTwoVect

end
