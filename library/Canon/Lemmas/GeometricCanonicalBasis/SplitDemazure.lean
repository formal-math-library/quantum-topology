import Canon.Lemmas.GeometricCanonicalBasis.DemazureAction
import Canon.Lemmas.GeometricCanonicalBasis.FlagSorted
import Canon.Lemmas.GeometricCanonicalBasis.LineClass.PlaneClass
import Canon.Lemmas.GeometricCanonicalBasis.SplitAction
import Canon.Lemmas.GeometricCanonicalBasis.SplitReplace

/-!
# Demazure operators for two lines in a plane

The scheme of the decompositions of a plane into two lines has the involution which exchanges the
lines, and its direct image is free on the unit and the class of the first line. So the Demazure
operator of this class acts on the direct image, and it acts on every direct image of the
decompositions of representations into lines which only depends on the sum of the two lines.

## Main results

* `exists_lineAction_demazure`: the Demazure operator of two lines.
* `exists_splitAction_demazure`: the case of the decompositions of representations into lines.
-/

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

open AdicComplex

section Functors

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] {P₁ : C₁ ⥤ D} {P₂ : C₂ ⥤ D}
  {F : C₂ ⥤ C₁} [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift D ℤ] [P₁.CommShift ℤ]
  [P₂.CommShift ℤ] [F.CommShift ℤ]

/-- A transformation of functors moves a shifted morphism from one functor to the other. -/
theorem map_comp_map_comp_shift_app (α : F ⋙ P₁ ⟶ P₂) [NatTrans.CommShift α ℤ] {A : C₁} {B : C₂}
    {m : ℤ} (u : A ⟶ F.obj B) (d : ShiftedHom B B m) :
    ShiftedHom.map (X := A) (Y := F.obj B) (u ≫ d.map F) P₁ ≫ (α.app B)⟦m⟧' =
      (P₁.map u ≫ α.app B) ≫ d.map P₂ := by
  have h₁ := NatTrans.shift_app_comm α m B
  have h₂ := α.naturality d
  rw [Functor.commShiftIso_comp_hom_app] at h₁
  simp only [ShiftedHom.map, Functor.map_comp, Functor.comp_obj, Functor.comp_map,
    Category.assoc] at *
  rw [h₁, reassoc_of% h₂]

end Functors

section Action

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {ι : Type} [Fintype ι] {c : LineClass ℓ k ι}
  {S X X' : Scheme.{u}} {t : X ⟶ Spec (.of k)} {p : X ⟶ S} {p' : X' ⟶ S} {n : ℕ}
  {f : Fin n → Matrix ι ι Γ(X, ⊤)} {q π : X' ⟶ X} {σ : X' ⟶ X'} {δ : X ⟶ X'}

/-- Let `q` project the pairs of lines in the plane of the lines `a` and `b` on `X` to `X`, let `π`
replace these lines by the pair, `σ` exchange the pair, and let `δ` be the pair `a`, `b`. If the
first line of the pair has a class that is a basis over `q`, the Demazure operator of `a` and `b`
comes from an endomorphism of the direct image. -/
theorem exists_lineAction_demazure (hf : ∀ r, IsLine (f r)) (hq : q ≫ p = p') (hπ : π ≫ p = p')
    (hπt : π ≫ t = q ≫ t) (hσ : σ ≫ q = q) (hδ : δ ≫ q = 𝟙 X) (hδ' : δ ≫ π = 𝟙 X) {a b : Fin n}
    (hab : a ≠ b) (hσf : ∀ r, ((f r).map π.appTop).map σ.appTop =
      (f (Equiv.swap a b r)).map π.appTop)
    (h₁ : IsClassBasis q (c.cls (q ≫ t) ((f a).map π.appTop)))
    {x : ShiftedHom (constant ℓ X) (constant ℓ X) (2 : ℤ)}
    (h₂ : c.cls (q ≫ t) ((f a).map π.appTop) + c.cls (q ≫ t) ((f b).map π.appTop) =
      pullbackClass q x) :
    ∃ D : ShiftedHom (direct ℓ p) (direct ℓ p) (-2 : ℤ), ∀ g (i j : ℤ) (e : -2 + i = j),
      (c.lineAction t p f g i).comp D e = c.lineAction t p f (Soergel.demazure a b g) j := by
  let f' (r : Fin n) : Matrix ι ι Γ(X', ⊤) := (f r).map π.appTop
  have hf' (r : Fin n) : IsLine (f' r) := (hf r).map π.appTop.hom
  let φ := c.lineAction (q ≫ t) p' f'
  have hφπ (g) (i : ℤ) : c.lineAction t p f g i ≫ (directMap π hπ)⟦i⟧' = φ g i := by
    rw [c.lineAction_directMap t p f π hπ hf, hπt]
  have hδp : δ ≫ p' = p := by rw [← hq, reassoc_of% hδ]
  have hφδ (g) (i : ℤ) : φ g i ≫ (directMap δ hδp)⟦i⟧' = c.lineAction t p f g i := by
    have h (r) : (f' r).map δ.appTop.hom = f r := by
      have := congrArg (fun h : X ⟶ X => (f r).map h.appTop) hδ'
      simp only [Scheme.Hom.comp_appTop] at this
      exact this.trans (Matrix.map_id _)
    rw [c.lineAction_directMap (q ≫ t) p' f' δ hδp hf', reassoc_of% hδ, funext h]
  have hσp : σ ≫ p' = p' := by rw [← hq, reassoc_of% hσ]
  have hφσ (g) (i : ℤ) : φ g i ≫ (directMap σ hσp)⟦i⟧' = φ (rename (Equiv.swap a b) g) i := by
    rw [c.lineAction_directMap (q ≫ t) p' f' σ hσp hf', reassoc_of% hσ, c.lineAction_rename]
    exact congrArg (fun f => c.lineAction (q ≫ t) p' f g i) (funext hσf)
  let y (r : Fin n) := c.cls (q ≫ t) (f' r)
  have hy (r : Fin n) : pullbackClass σ (y r) = y (Equiv.swap a b r) := by
    rw [c.pullbackClass_cls σ _ (hf' r), reassoc_of% hσ]
    exact congrArg _ (hσf r)
  have hb : IsShiftedBasis (directMap (ℓ := ℓ) q hq)
      ((ShiftedHom.mk₀ (0 : ℤ) rfl (directMap q hq)).comp ((y a).map (pushforward ℓ p'))
        (add_zero 2)) := by
    have h := (isShiftedBasis_map_iff (u := constantUnit ℓ q)
      (x := constantUnit ℓ q ≫ (y a).map (pushforward ℓ q)) (pushforward ℓ p)).2
        (have : IsIso _ := h₁; inferInstance)
    refine (isShiftedBasis_iff_of_iso (Iso.refl _) ((pushforwardComp' hq).app (constant ℓ X'))
      (Category.id_comp _).symm ?_).1 h
    rw [ShiftedHom.mk₀_comp]
    exact (map_comp_map_comp_shift_app (pushforwardComp' hq).hom _ _).trans
      (Category.id_comp _).symm
  obtain ⟨r, v, hr, hv, hv'⟩ := hb.exists_projections
  obtain ⟨D, hD⟩ := exists_demazure φ (fun r => (c.cls (q ≫ t) (f' r)).map (pushforward ℓ p'))
    (fun r g m m' e => c.lineAction_comp (q ≫ t) p' f' r g e) hab (directMap σ hσp) hφσ
    (ShiftedHom.mk₀ (0 : ℤ) rfl (directMap q hq)) (by
      rw [← ShiftedHom.comp_mk₀ _ 0 rfl, ShiftedHom.mk₀_comp_mk₀,
        directMap_comp q hq σ hσp hσ hq]) (by
      rw [ShiftedHom.mk₀_comp, ShiftedHom.mk₀_comp, Category.assoc, map_directMap, hy,
        ← Category.assoc, directMap_comp q hq σ hσp hσ hq, Equiv.swap_apply_left])
        r v hr hv hv' (x.map (pushforward ℓ p)) (by
      rw [ShiftedHom.mk₀_comp, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, map_directMap, ← h₂,
        ← Preadditive.comp_add]
      congr 1
      exact (ShiftedHom.map_add _ _ _).symm)
  refine ⟨((ShiftedHom.mk₀ (0 : ℤ) rfl (directMap π hπ)).comp D (add_zero (-2))).comp
    (ShiftedHom.mk₀ (0 : ℤ) rfl (directMap δ hδp)) (zero_add (-2)), fun g i j e => ?_⟩
  rw [← ShiftedHom.comp_assoc _ _ _ e (zero_add (-2)) (by rwa [zero_add]),
    ← ShiftedHom.comp_assoc _ _ _ (zero_add i) (add_zero (-2)) (by rwa [add_zero]),
    ShiftedHom.comp_mk₀, ShiftedHom.comp_mk₀, hφπ, hD, hφδ]

end Action

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {N n : ℕ} {ℓ : ℕ} [Fact ℓ.Prime]
  {w : Fin n → I} {S : Scheme.{u}}

/-- The Demazure operator of two neighbouring lines at the same vertex comes from an endomorphism
of the direct image. -/
theorem exists_splitAction_demazure [Finite Ω] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)
    (hloop : ∀ h, out h ≠ inn h) {c : LineClass ℓ k (Fin N)} (hc : c.IsNontrivial)
    (hc' : c.IsInvariant) (hN : 3 ≤ N) {p : lineScheme out inn k N w ⟶ S} (hp : AgreeOnSums p p)
    {a b : Fin n} (hab : a.1 + 1 = b.1) (hw : w a = w b) :
    ∃ t : ShiftedHom (direct ℓ p) (direct ℓ p) (-2 : ℤ), ∀ f (i j : ℤ) (e : -2 + i = j),
      (splitAction c p f i).comp t e = splitAction c p (Soergel.demazure a b f) j := by
  classical
  have hne : a ≠ b := fun h => by subst h; omega
  have hcomp {X Y Z : Scheme.{u}} (y : X ⟶ Y) (z : Y ⟶ Z) (f : Matrix (Fin N) (Fin N) Γ(Z, ⊤)) :
      f.map (y ≫ z).appTop = (f.map z.appTop).map y.appTop := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  have hid {X : Scheme.{u}} (f : Matrix (Fin N) (Fin N) Γ(X, ⊤)) :
      f.map (𝟙 X : X ⟶ X).appTop = f := by
    rw [Scheme.Hom.id_appTop]
    exact Matrix.map_id f
  let f := splitLine out inn k N w fun _ r s => r ≤ s
  have hf := isSplitting_splitLine out inn k N w fun _ r s => r ≤ s
  have hff : IsLinePair (f a + f b) (f a) (f b) :=
    ⟨hf.isLine a, hf.isLine b, hf.mul_eq_zero a b hne hw, hf.mul_eq_zero b a hne.symm hw.symm, rfl⟩
  obtain ⟨X', q, g, g', -, hX'⟩ := exists_isLinePairScheme (lineScheme out inn k N w) (f a + f b)
  have hs : IsLineSplitting (N := N) out inn w (fun _ r s => r ≤ s)
      (pointMatrix (q ≫ splitMap out inn k N w _))
        (replaceLines (fun r => (f r).map q.appTop) a b g g') := by
    have h := hf.map q.appTop.hom
    rw [show (fun h => (pointMatrix (splitMap out inn k N w _) h).map q.appTop.hom) =
      pointMatrix (q ≫ splitMap out inn k N w _) from
        (funext fun h => (pointMatrix_comp _ _ h).symm)] at h
    exact h.replace hloop hab hw (Matrix.map_add q.appTop.hom (map_add _) _ _ ▸ hX'.isLinePair)
  obtain ⟨π, ⟨hπ, hπ'⟩, -⟩ := existsUnique_hom_splitScheme hs
  obtain ⟨σ, ⟨hσ, hσ₁, hσ₂⟩, -⟩ := hX'.existsUnique q hX'.isLinePair.symm
  obtain ⟨δ, ⟨hδ, hδ₁, hδ₂⟩, -⟩ := hX'.existsUnique (𝟙 _) (a := f a) (b := f b) (by rwa [hid])
  have ha : (f a).map π.appTop = g := (hπ' a).trans (if_pos rfl)
  have hb : (f b).map π.appTop = g' := (hπ' b).trans ((if_neg hne.symm).trans (if_pos rfl))
  have hr {r : Fin n} (h₁ : r ≠ a) (h₂ : r ≠ b) : (f r).map π.appTop = (f r).map q.appTop :=
    (hπ' r).trans ((if_neg h₁).trans (if_neg h₂))
  have := isNoetherian_repSpace out inn k (d := fun _ => N)
  have := LocallyOfFiniteType.isLocallyNoetherian (splitMap out inn k N w fun _ r s => r ≤ s)
  let t := splitMap out inn k N w (fun _ r s => r ≤ s) ≫
    repSpace out inn k (fun _ => N) ↘ Spec (.of k)
  have hN' : 3 ≤ Fintype.card (Fin N) := hN.trans_eq (Fintype.card_fin N).symm
  obtain ⟨x, h₂⟩ := LineClass.exists_cls_add_cls hℓ hc hc' hN' t hff hX'
  refine exists_lineAction_demazure (p' := q ≫ p) (π := π) (q := q) (σ := σ) (δ := δ) hf.isLine rfl
    (hp _ _ hπ fun i => ?_) (by rw [reassoc_of% hπ]) hσ hδ ?_ hne (fun r => ?_)
      (ha ▸ LineClass.isClassBasis hℓ hc hc' t hff hX') (x := x) (by rwa [ha, hb])
  · rw [Finset.sum_congr rfl fun r _ => hπ' r]
    refine sum_replaceLines hne ?_ (by simp [hw])
    exact hX'.isLinePair.add_eq.trans (Matrix.map_add q.appTop.hom (map_add _) _ _)
  · refine (existsUnique_hom_splitScheme hf).unique ⟨?_, fun r => ?_⟩
      ⟨Category.id_comp _, fun r => hid _⟩
    · rw [Category.assoc, hπ, reassoc_of% hδ]
    · rw [hcomp]
      by_cases h₁ : r = a
      · subst h₁
        rw [ha, hδ₁]
      by_cases h₂ : r = b
      · subst h₂
        rw [hb, hδ₂]
      rw [hr h₁ h₂, ← hcomp, hδ, hid]
  · by_cases h₁ : r = a
    · subst h₁
      rw [ha, hσ₁, Equiv.swap_apply_left, hb]
    by_cases h₂ : r = b
    · subst h₂
      rw [hb, hσ₂, Equiv.swap_apply_right, ha]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, hr h₁ h₂, ← hcomp, hσ]

end ComparisonTheorems.GeometricCanonicalBasis
