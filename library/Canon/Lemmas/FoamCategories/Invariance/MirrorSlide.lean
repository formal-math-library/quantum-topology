/-
Rickard complexes and crossings of gl_m read from right to left.
-/
import Canon.Lemmas.FoamCategories.Invariance.MirrorKilled
import Canon.Lemmas.FoamCategories.Invariance.MirrorRickard
import Canon.Lemmas.FoamCategories.Invariance.MirrorTranslateGen
import Canon.Lemmas.FoamCategories.Invariance.SlideTwoTerm
import Canon.Lemmas.FoamCategories.Complexes.TwoTerm

/-!
# The mirror image of the complexes of a half slide

Reading `gl_m` from right to left with `λ` sent to `(n, …, n) - λ` sends the Rickard complex
`T_i 1_λ` to `T_i` at `(n, …, n) - s_i λ` (`FoamCat.nonempty_killedMirror_killedRickard`), and
the two-term complex of the crossing of `E_j` and `E_i` to that of the roles exchanged
(`FoamCat.nonempty_killedMirror_slideTwoTerm`).

## Main results

* `FoamCat.nonempty_killedMirror_killedRickard`, `FoamCat.nonempty_killedMirror_slideTwoTerm`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

/-- A Rickard complex to a weight equal to the reflected one, without the unbounded weights. -/
theorem killedRickard_val (i : Fin (m - 1)) {lam mu : Fin m → ℤ} (h : glReflect i lam = mu) :
    (killedRickard (k := k) n i lam mu h false).1 =
      ((toKilled (k := k) n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (h ▸ glRickard i lam false : CochainComplex (GlCompletedHom (k := k) lam mu) ℤ) := by
  subst h
  rfl

/-- **The mirror image of a Rickard complex.** -/
theorem nonempty_killedMirror_killedRickard (i : Fin (m - 1)) {lam mu : Fin m → ℤ}
    (h : glReflect i lam = mu)
    (h' : glReflect i (topWeight n m - mu) = topWeight n m - lam) :
    Nonempty ((killedMirrorComplex (killedRickard (k := k) n i lam mu h false)).1 ≅
      (killedRickard n i (topWeight n m - mu) (topWeight n m - lam) h' false).1) := by
  subst h
  obtain ⟨e⟩ := nonempty_translated_rickardComplex (c := glBubble k m) (c' := glBubble k m)
    (glCartan m) (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
    (glQ_isWeightedHomogeneous k) (fun s t => glQ_eq_rename_swap k t s) (topWeight n m)
    (coroot_topWeight n m) i lam
  rw [killedRickard_val i h']
  exact ⟨((toKilled (k := k) n _ _).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso e⟩

variable (i j : Fin (m - 1)) (mu mu' : Fin m → ℤ) (hij : (glCartan m).cartan j i = -1)
  (hji : (glCartan m).cartan i j = -1)
  (hw : wordAct (act (glRoot m)) [((1 : ℤˣ), j), (1, i)] mu = mu')
  (hw' : wordAct (act (glRoot m)) [((1 : ℤˣ), i), (1, j)] (topWeight n m - mu') =
    topWeight n m - mu)

/-- The mirror image of the crossing is minus the other crossing. -/
theorem exists_killedMirror_killedCross (t : ℤ) :
    ∃ (e₀ : (killedMirror n mu mu').obj
        (killedWord (k := k) n [((1 : ℤˣ), j), (1, i)] mu mu' hw t) ≅
        killedWord n [((1 : ℤˣ), i), (1, j)] (topWeight n m - mu') (topWeight n m - mu) hw' t)
      (e₁ : (killedMirror n mu mu').obj
        (killedWord (k := k) n [((1 : ℤˣ), i), (1, j)] mu mu' (wordAct_swap_pair i j mu mu' hw)
          (t - 1)) ≅
        killedWord n [((1 : ℤˣ), j), (1, i)] (topWeight n m - mu') (topWeight n m - mu)
          (wordAct_swap_pair j i _ _ hw') (t - 1)),
      e₀.inv ≫ (killedMirror n mu mu').map (killedCross (k := k) n i j mu mu' hij hw t) ≫ e₁.hom =
        -killedCross n j i (topWeight n m - mu') (topWeight n m - mu) hji hw' t := by
  let f₀ : U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu ⟶
      U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu' := homMk _ hw
  let f₁ : U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu ⟶
      U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu' :=
    homMk _ (wordAct_swap_pair i j mu mu' hw)
  let g₀ : U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
      (topWeight n m - mu') ⟶ U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) (topWeight n m - mu) := homMk _ hw'
  let g₁ : U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
      (topWeight n m - mu') ⟶ U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) (topWeight n m - mu) := homMk _ (wordAct_swap_pair j i _ _ hw')
  have p₀ : (glMirrorData k n m).hom f₀ = g₀ := Subtype.ext rfl
  have p₁ : (glMirrorData k n m).hom f₁ = g₁ := Subtype.ext rfl
  have key : ∀ {D : Type _} [Category D] {A B : D} (p : A = B) (e : A ⟶ A), e = 𝟙 A →
      (eqToHom p.symm ≫ e ≫ eqToHom p) ≫ 𝟙 B = 𝟙 B ∧
        𝟙 B ≫ eqToHom p.symm ≫ e ≫ eqToHom p = eqToHom p.symm ≫ e ≫ eqToHom p := by
    intro D _ A B p e he
    subst p he
    simp
  let i₀ : (glMirror (k := k) n mu mu').obj
      (Shifted.shiftObj (B := CategorifiedGl.Diagrams k m) f₀ t) ≅
      Shifted.shiftObj (B := CategorifiedGl.Diagrams k m) g₀ t :=
    (glMirrorData k n m).completedIdemIso (he' := Category.comp_id _) p₀ rfl
      (key p₀ _ ((glMirrorData k n m).map_id f₀)).1 (key p₀ _ ((glMirrorData k n m).map_id f₀)).2
  let i₁ : (glMirror (k := k) n mu mu').obj
        (Shifted.shiftObj (B := CategorifiedGl.Diagrams k m) f₁ (t - 1)) ≅
      Shifted.shiftObj (B := CategorifiedGl.Diagrams k m) g₁ (t - 1) :=
    (glMirrorData k n m).completedIdemIso (he' := Category.comp_id _) p₁ rfl
      (key p₁ _ ((glMirrorData k n m).map_id f₁)).1 (key p₁ _ ((glMirrorData k n m).map_id f₁)).2
  refine ⟨(toKilled n _ _).mapIso i₀, (toKilled n _ _).mapIso i₁, ?_⟩
  change (toKilled (k := k) n _ _).map i₀.inv ≫ (toKilled (k := k) n _ _).map _ ≫
    (toKilled (k := k) n _ _).map i₁.hom = -(toKilled (k := k) n _ _).map _
  have hmap : ∀ {D D' : Type _} [Category D] [Preadditive D] [Category D'] [Preadditive D']
      (F : D ⥤ D') [F.Additive] {A B B' A' : D} (x : A ⟶ B) (y : B ⟶ B') (z : B' ⟶ A')
      (r : A ⟶ A'), x ≫ y ≫ z = -r → F.map x ≫ F.map y ≫ F.map z = -F.map r := by
    intro D D' _ _ _ _ F _ A B B' A' x y z r h
    rw [← F.map_comp, ← F.map_comp, h, F.map_neg]
  refine hmap (toKilled (k := k) n _ _) _ _ _ _ ?_
  apply singleEntry_injective
  refine ((glMirrorData k n m).singleEntry_completedIdemIso_conj p₀ rfl _ _ p₁ rfl _ _ _).trans ?_
  have hM := translatedMirror_gen_cross (α := glRoot m) (c := glBubble k m) (c' := glBubble k m)
    (t := topWeight n m) (topWeight n m - mu') mu [] [] j i (by rw [← hw]; rfl)
  refine (congrArg (fun z => eqToHom p₀.symm ≫ z ≫ eqToHom p₁ ≫ 𝟙 g₁)
    ((isMirror_translated_fact (α := glRoot m) (h := (ReductiveDatum.gl m).coroot)
      (c := glBubble k m) (c' := glBubble k m) (fun a b => glQ_eq_rename_swap k b a)
      (topWeight n m) (coroot_topWeight n m)).homMap_cell _ _)).trans ?_
  refine ((congrArg (fun z => eqToHom p₀.symm ≫ _ ≫ z) (Category.comp_id _)).trans
    (eqToHom_cell_eqToHom p₀ p₁ (r := (-1 : k)) (hM.trans (neg_one_smul k _).symm) _ ?_)).trans ?_
  · exact gen_cross_mem_cells (k := k) (α := glRoot m) (topWeight n m - mu') [] i j []
  · simp only [neg_one_smul]
    rfl

/-- **The mirror image of the two-term complex of a half slide.** -/
theorem nonempty_killedMirror_slideTwoTerm (t : ℤ) :
    Nonempty ((killedMirrorComplex (slideTwoTerm k n i j mu mu' hij hw t)).1 ≅
      (slideTwoTerm k n j i (topWeight n m - mu') (topWeight n m - mu) hji hw' t).1) := by
  obtain ⟨e₀, e₁, he⟩ := exists_killedMirror_killedCross (k := k) i j mu mu' hij hji hw hw' t
  have hR : (ComplexShape.up ℤ).Rel (-t) (1 - t) := by simp; ring
  have hne : (-t : ℤ) ≠ 1 - t := by omega
  let φ₀ := (killedMirror n mu mu').mapIso
    (HomologicalComplex.doubleXIso₀ (killedCross (k := k) n i j mu mu' hij hw t) hR) ≪≫ e₀
  let φ₁ := (killedMirror n mu mu').mapIso
    (HomologicalComplex.doubleXIso₁ (killedCross (k := k) n i j mu mu' hij hw t) hR hne) ≪≫ e₁
  refine nonempty_iso_double_of_isZero _ hR _ φ₀
    ({ hom := -φ₁.hom, inv := -φ₁.inv
       hom_inv_id := by rw [Preadditive.neg_comp_neg, Iso.hom_inv_id]
       inv_hom_id := by rw [Preadditive.neg_comp_neg, Iso.inv_hom_id] } : _ ≅ _) ?_ fun q h₀ h₁ =>
    (killedMirror n mu mu').map_isZero (HomologicalComplex.isZero_double_X _ hR q h₀ h₁)
  have he' : e₀.inv ≫ (killedMirror n mu mu').map (killedCross (k := k) n i j mu mu' hij hw t) =
      -(killedCross n j i (topWeight n m - mu') (topWeight n m - mu) hji hw' t ≫ e₁.inv) := by
    rw [← Preadditive.neg_comp, ← he, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  change φ₀.inv ≫ (killedMirror n mu mu').map
    ((HomologicalComplex.double (killedCross n i j mu mu' hij hw t) hR).d (-t) (1 - t)) = _
  rw [HomologicalComplex.double_d _ _ hne, Functor.map_comp, Functor.map_comp]
  simp only [φ₀, φ₁, Iso.trans_inv, Functor.mapIso_inv, Category.assoc,
    ← Functor.map_comp_assoc]
  rw [Iso.inv_hom_id_assoc, reassoc_of% he']
  exact (Preadditive.neg_comp _ _).trans
    ((congrArg Neg.neg (Category.assoc _ _ _)).trans (Preadditive.comp_neg _ _).symm)

end FoamCat

end
