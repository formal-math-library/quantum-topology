/-
Foams on the empty sequence of labels.
-/
import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.Lemmas.FoamCategories.GradedCharacter
import Canon.Lemmas.FoamCategories.Foam.TwoCategory

/-!
# Foams on the empty sequence

On a sequence of zeros the only web that is not zero is the identity and its foams are the scalars,
so a 2-morphism there is its scalar.

* `FoamCat.EmptySequence.exists_eq_smul`: every foam is a scalar.
* `FoamCat.EmptySequence.character`: the scalar of a 2-morphism, as a graded character.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

noncomputable section

namespace FoamCat.EmptySequence

variable {n : ℕ}

/-- A vertex does not fit the empty sequence. -/
theorem apply_nil (e : WebStep) : e.apply n [] = none := by
  rcases e with p | ⟨p, a⟩ <;> cases p <;> rfl

/-- The only word that does not lead from the empty sequence to the zero object is empty. -/
theorem word_eq_nil {w : List WebStep} (h : wordAct (webAct n) w (some []) ≠ none) : w = [] := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rw [wordAct_cons] at h
    have hw : w = [] := ih fun e' => h (by rw [e']; rfl)
    subst hw
    exact absurd (apply_nil e) h

/-- A generating foam needs a sheet. -/
theorem reg_ne_empty (g : FoamGen) : g.reg ≠ some [] := by
  obtain ⟨L, π, R⟩ := g
  intro h
  simp only [FoamGen.reg, Option.some.injEq, List.append_eq_nil_iff] at h
  obtain ⟨⟨-, h⟩, -⟩ := h
  cases π <;> simp [FoamPiece.source] at h
  all_goals
    rename_i u M v
    cases u <;> simp [Vertex.input] at h

variable {k : Type u}

section Ring

variable [CommRing k]

/-- The only diagram between empty words on the empty sequence is the empty one. -/
theorem isDiag_eq_nil {d : List (Layer WebStep FoamGen)}
    (h : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some []) [] [] d) : d = [] := by
  cases d with
  | nil => rfl
  | cons l d =>
    obtain ⟨h1, -, h3, -⟩ := isDiag_cons_iff.1 h
    obtain ⟨h3, hv⟩ := List.append_eq_nil_iff.1 h3.symm
    rw [hv] at h1
    exact absurd h1 (reg_ne_empty _)

/-- A combination of foams between empty words on the empty sequence is a scalar. -/
theorem eq_smul_one {ρ : FoamCell k}
    (h : ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some []) [] []) :
    ρ = monomialCoeff k [] ρ • 1 := by
  induction h using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [isDiag_eq_nil hd, monomialCoeff_prod, if_pos rfl]
    simp
  | zero => simp
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    rw [map_add, add_smul]
  | smul c x _ hx =>
    conv_lhs => rw [hx]
    rw [map_smul, smul_eq_mul, smul_smul]

variable {a b : NFoamDiagrams k n} (ha : eraseObject (FoamTwoCategory.label a) = some [])
  {f g : a ⟶ b} (hf : ¬Limits.IsZero f) (hg : ¬Limits.IsZero g)

include ha hf

/-- The only web on the empty sequence that is not zero. -/
theorem word_web : FoamTwoCategory.word f = [] :=
  word_eq_nil (n := n) fun h => hf (FoamTwoCategory.isZero_of_wordAct (by rwa [ha]))

include hg

/-- The webs are equal. -/
theorem web_eq : f = g :=
  FoamTwoCategory.word_injective ((word_web ha hf).trans (word_web ha hg).symm)

/-- Every 2-morphism is a scalar. -/
theorem exists_eq_smul (η : f ⟶ g) : ∃ c : k, η = c • eqToHom (web_eq ha hf hg) := by
  obtain rfl := web_eq ha hf hg
  obtain ⟨ρ, hρ, rfl⟩ := FoamTwoCategory.exists_foam η
  refine ⟨monomialCoeff k [] ρ, ?_⟩
  have h : ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some []) [] [] := by
    simpa only [FoamTwoCategory.cellsBetween, ha, word_web ha hf] using hρ
  rw [eqToHom_refl, ← FoamTwoCategory.foam_one f,
    ← FoamTwoCategory.foam_smul _ (one_mem_cells _ _), ← eq_smul_one h]

end Ring

variable [Field k] {a b : NFoamDiagrams k n}
  (ha : eraseObject (FoamTwoCategory.label a) = some [])

section Scalar

variable {f g : a ⟶ b} (hf : ¬Limits.IsZero f) (hg : ¬Limits.IsZero g)

include ha hf hg

/-- The scalar is unique. -/
theorem smul_inj {c d : k} (h : c • eqToHom (web_eq ha hf hg) = d • eqToHom (web_eq ha hf hg)) :
    c = d := by
  obtain rfl := web_eq ha hf hg
  by_contra hne
  rw [eqToHom_refl, ← sub_eq_zero, ← sub_smul] at h
  exact hf ((Limits.IsZero.iff_id_eq_zero f).2 ((smul_eq_zero_iff_right (sub_ne_zero.2 hne)).1 h))

/-- The scalar of a 2-morphism. -/
def scalar (η : f ⟶ g) : k :=
  (exists_eq_smul ha hf hg η).choose

theorem scalar_eq {η : f ⟶ g} {c : k} (h : η = c • eqToHom (web_eq ha hf hg)) :
    scalar ha hf hg η = c :=
  smul_inj ha hf hg ((exists_eq_smul ha hf hg η).choose_spec.symm.trans h)

theorem scalar_spec (η : f ⟶ g) : η = scalar ha hf hg η • eqToHom (web_eq ha hf hg) :=
  (exists_eq_smul ha hf hg η).choose_spec

/-- A homogeneous 2-morphism of a degree other than zero has scalar zero. -/
theorem scalar_of_deg {d : ℤ} {η : f ⟶ g} (h : η ∈ Grading.deg f g d) (hd : d ≠ 0) :
    scalar ha hf hg η = 0 := by
  obtain rfl := web_eq ha hf hg
  obtain ⟨ρ, hρ, hh, e⟩ := Hom₂.mem_degree_iff.1 h
  have h' : ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some []) [] [] := by
    rw [← ha, ← word_web ha hf]
    exact hρ
  have h0 : monomialCoeff k [] ρ = 0 := by
    clear e h' hρ h
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      rw [monomialCoeff_prod, if_neg]
      rintro rfl
      exact hd hw.symm
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  refine scalar_eq ha hf hg ?_
  rw [zero_smul]
  refine e.symm.trans ?_
  have hρ0 : ρ = 0 := by rw [eq_smul_one h', h0, zero_smul]
  subst hρ0
  exact (FoamTwoCategory.foam_eq_mk hρ).symm.trans (FoamTwoCategory.foam_zero f f)

end Scalar

/-- The scalar, as a graded character with values in a `k`-algebra. -/
def character (R : Type*) [CommRing R] [Algebra k R] : GradedCharacter a b R :=
  .extend
    (fun f g hf hg => AddMonoidHom.mk' (fun η => algebraMap k R (scalar ha hf hg η)) fun η θ => by
      rw [← map_add]
      refine congrArg _ (scalar_eq ha hf hg ?_)
      rw [add_smul, ← scalar_spec, ← scalar_spec])
    (fun {f g h} hf hg hh η θ => by
      show algebraMap k R (scalar ha hf hh (η ≫ θ)) = _
      rw [scalar_eq ha hf hh (c := scalar ha hf hg η * scalar ha hg hh θ) ?_, map_mul]
      · rfl
      · conv_lhs => rw [scalar_spec ha hf hg η, scalar_spec ha hg hh θ]
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, eqToHom_trans])
    (fun f hf => by
      show algebraMap k R (scalar ha hf hf (𝟙 f)) = 1
      rw [scalar_eq ha hf hf (c := 1) (by simp), map_one])
    fun {f g} hf hg {d η} h hd => by
      show algebraMap k R (scalar ha hf hg η) = 0
      rw [scalar_of_deg ha hf hg h hd, map_zero]

end FoamCat.EmptySequence
