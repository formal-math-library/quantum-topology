/-
Multiplication by a scalar between 1-morphisms of graded 2-vector spaces.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Scaled
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectSelfCentreObj

/-!
# Multiplication by a scalar

A 2-morphism of graded 2-vector spaces multiplies by a scalar `c` if it relabels the basis vectors
and scales each of them by `c`.  Between 1-morphisms with one basis vector every isomorphism is of
this kind.

## Main definitions and results

* `HigherFusion.GradedTwoVect.MultipliesBy`: multiplication by a scalar, up to a relabelling.
* `HigherFusion.GradedTwoVect.exists_multipliesBy`: isomorphisms between 1-morphisms with one basis
  vector.
-/

universe u v

open CategoryTheory Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} {X Y Z : GradedTwoVect k G} {f g : X ⟶ Y}

/-- The 2-morphism `η` multiplies by `c`, up to a relabelling of the basis vectors. -/
abbrev MultipliesBy (η : f ⟶ g) (c : k) : Prop := ScalesBy η fun _ => c

namespace MultipliesBy

variable {h : X ⟶ Y} {η : f ⟶ g} {θ : g ⟶ h} {c d : k}

theorem congr (hη : MultipliesBy η c) (h : c = d) : MultipliesBy η d :=
  h ▸ hη

theorem comp (hη : MultipliesBy η c) (hθ : MultipliesBy θ d) : MultipliesBy (η ≫ θ) (c * d) :=
  ScalesBy.comp hη hθ

theorem whiskerLeft {g g' : Y ⟶ Z} {η : g ⟶ g'} (l : X ⟶ Y) (hη : MultipliesBy η c) :
    MultipliesBy (l ◁ η) c := by
  obtain ⟨e, hs, ht, rfl⟩ := hη
  exact ⟨_, whiskerLeftEquiv_src l e hs, whiskerLeftEquiv_tgt l e hs ht,
    whiskerLeft_monoHom l e _ hs ht⟩

theorem whiskerRight (hη : MultipliesBy η c) (l : Y ⟶ Z) : MultipliesBy (η ▷ l) c :=
  ScalesBy.whiskerRight hη l

theorem trans {e : f ≅ g} {e' : g ≅ h} (he : MultipliesBy e.hom c) (he' : MultipliesBy e'.hom d) :
    MultipliesBy (e ≪≫ e').hom (c * d) :=
  ScalesBy.comp he he'

theorem inv {e : f ≅ g} (he : MultipliesBy e.hom c) : MultipliesBy e.inv c⁻¹ :=
  ScalesBy.inv he

theorem symm {e : f ≅ g} (he : MultipliesBy e.hom c) : MultipliesBy e.symm.hom c⁻¹ :=
  ScalesBy.inv he

theorem whiskerLeftIso {g g' : Y ⟶ Z} {e : g ≅ g'} (l : X ⟶ Y) (he : MultipliesBy e.hom c) :
    MultipliesBy (whiskerLeftIso l e).hom c :=
  he.whiskerLeft l

theorem tensorHomIso [Monoid G] {A B A' B' : GradedTwoVect k G} {f f' : A ⟶ A'} {g g' : B ⟶ B'}
    {e : f ≅ f'} {e' : g ≅ g'} (he : MultipliesBy e.hom c) (he' : MultipliesBy e'.hom d) :
    MultipliesBy ((tensorAssociator k G).tensorHomIso e e').hom (c * d) :=
  ScalesBy.tensor₂ he he'

end MultipliesBy

theorem multipliesBy_smul_id (f : X ⟶ Y) (c : k) : MultipliesBy (c • 𝟙 f) c := by
  refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, hom₂_ext fun b d => ?_⟩
  rw [smul_mat, id_mat]
  change c * _ = ite (b = d) c 0
  split_ifs
  · exact mul_one c
  · exact mul_zero c

/-- An isomorphism between 1-morphisms with one basis vector is the multiplication by a unit. -/
theorem exists_multipliesBy (hX : Subsingleton X.ι) (hY : Subsingleton Y.ι)
    (hf : Function.Bijective f.src) (hg : Function.Bijective g.src) (e : f ≅ g) :
    ∃ c : kˣ, MultipliesBy e.hom (c : k) := by
  let σ := (Equiv.ofBijective _ hf).trans (Equiv.ofBijective _ hg).symm
  have hs (b) : g.src (σ b) = f.src b := (Equiv.ofBijective _ hg).apply_symm_apply _
  obtain ⟨c, hc⟩ := exists_eq_monoIso σ hs (fun _ => hY.elim _ _) hg.1 e
  rcases isEmpty_or_nonempty f.basis with h | ⟨⟨b₀⟩⟩
  · exact ⟨1, σ, hs, fun _ => hY.elim _ _, hom₂_ext fun b => h.elim b⟩
  · refine ⟨c b₀, σ, hs, fun _ => hY.elim _ _, ?_⟩
    exact (congrArg Iso.hom hc).trans (monoHom_congr (hs := hs) (ht := fun _ => hY.elim _ _)
      (fun _ => rfl) fun b => by rw [hf.1 (hX.elim (f.src b) (f.src b₀))])

/-- An equivalence has one basis vector at each summand of its source. -/
theorem bijective_src_of_isEquivalence (hf : Bicategory.IsEquivalence f) :
    Function.Bijective f.src := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact (bijective_of_equivalence (Bicategory.Equivalence.mkOfAdjointifyCounit η ε)).1

end HigherFusion.GradedTwoVect
