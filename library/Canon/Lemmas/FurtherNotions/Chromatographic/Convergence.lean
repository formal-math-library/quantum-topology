import Canon.CategoryTheory.Triangulated.SpectralObject.SpectralSequence
import Canon.StatementNotions.WebsterWilliamson.GradedComplex

/-!
# Convergence of the spectral sequence of a filtered object

A homological functor turns a filtered object of a triangulated category into a spectral sequence.
If the filtration is finite, then it converges: from one page on its terms are the quotients of a
filtration of the value of the functor on the object.

## Main results

* `FurtherNotions.exists_intervalFiltration`: convergence for a spectral object of an abelian category.
* `FurtherNotions.exists_filtration`: convergence for an object with a complex of graded pieces.
-/

open CategoryTheory Limits Pretriangulated ComposableArrows Abelian.SpectralObject

namespace FurtherNotions

section Images

variable {B : Type*} [Category* B] [Abelian B]

/-- Let `S` be exact at its middle term `Z`. The image of `A` in the last term of `S` is the
quotient of its image in `Z` by the image of the first term. -/
theorem nonempty_iso_cokernel_ofLE {S : ShortComplex B} (hS : S.Exact) {Z : B} (i : S.X₂ ≅ Z)
    {A E : B} {u : A ⟶ S.X₂} {e : A ⟶ E} {m : E ⟶ S.X₃} (he : Epi e) (hm : Mono m)
    (w : e ≫ m = u ≫ S.g) {P Q : Subobject Z} (hP : P = imageSubobject (S.f ≫ i.hom))
    (hQ : Q = imageSubobject (u ≫ i.hom)) (h : P ≤ Q) : Nonempty (E ≅ cokernel (P.ofLE Q h)) := by
  subst hP hQ
  have sq : CommSq e (factorThruImageSubobject (u ≫ i.hom)) m
      ((imageSubobject (u ≫ i.hom)).arrow ≫ i.inv ≫ S.g) :=
    ⟨by rw [w, imageSubobject_arrow_comp_assoc, Category.assoc, i.hom_inv_id_assoc]⟩
  have := strongEpi_of_epi (factorThruImageSubobject (u ≫ i.hom))
  have := StrongEpi.llp (f := factorThruImageSubobject (u ≫ i.hom)) m
  have hl : Epi sq.lift := by
    have : Epi (factorThruImageSubobject (u ≫ i.hom) ≫ sq.lift) := by rwa [sq.fac_left]
    exact epi_of_epi (factorThruImageSubobject (u ≫ i.hom)) _
  let T := ShortComplex.mk (Subobject.ofLE _ _ h) sq.lift (by
    rw [← cancel_mono m, Category.assoc, sq.fac_right, Subobject.ofLE_arrow_assoc, zero_comp,
      ← cancel_epi (factorThruImageSubobject (S.f ≫ i.hom)), imageSubobject_arrow_comp_assoc,
      Category.assoc, i.hom_inv_id_assoc, S.zero, comp_zero])
  have hT : T.Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro Y x hx
    obtain ⟨Y', π, hπ, y, hy⟩ := hS.exact_up_to_refinements
      (x ≫ (imageSubobject (u ≫ i.hom)).arrow ≫ i.inv) (by
        rw [Category.assoc, Category.assoc, ← sq.fac_right, ← Category.assoc]
        exact (congrArg (· ≫ m) hx).trans zero_comp)
    refine ⟨Y', π, hπ, y ≫ factorThruImageSubobject (S.f ≫ i.hom), ?_⟩
    rw [← cancel_mono (imageSubobject (u ≫ i.hom)).arrow, ← cancel_mono i.inv]
    simp only [Category.assoc]
    rw [hy]
    change _ = y ≫ factorThruImageSubobject (S.f ≫ i.hom) ≫ Subobject.ofLE _ _ h ≫ _ ≫ _
    rw [Subobject.ofLE_arrow_assoc, imageSubobject_arrow_comp_assoc, Category.assoc, i.hom_inv_id,
      Category.comp_id]
  have : Epi T.g := hl
  exact ⟨hT.gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)⟩

/-- The image of an epimorphism is the whole target. -/
theorem imageSubobject_eq_top {X Y : B} (f : X ⟶ Y) [Epi f] : imageSubobject f = ⊤ := by
  have : Epi (imageSubobject f).arrow := epi_of_epi_fac (imageSubobject_arrow_comp f)
  have := isIso_of_mono_of_epi (imageSubobject f).arrow
  exact Subobject.eq_top_of_isIso_arrow _

/-- The quotient of a subobject by an equal one is zero. -/
theorem isZero_cokernel_ofLE {X : B} {P Q : Subobject X} (h : P = Q) :
    IsZero (cokernel (P.ofLE Q h.le)) := by
  subst h
  rw [Subobject.ofLE_refl]
  exact isZero_cokernel_of_epi _

end Images

section Intervals

variable {B : Type*} [Category* B] [Abelian B] (Y : Abelian.SpectralObject B ℤ)

/-- The morphism between two intervals. -/
noncomputable def intervalHom {s t s' t' : ℤ} {h : s ≤ t} {h' : s' ≤ t'} (hs : s ≤ s')
    (ht : t ≤ t') : mk₁ (homOfLE h) ⟶ mk₁ (homOfLE h') :=
  homMk₁ (homOfLE hs) (homOfLE ht)

/-- The terms of the pages of a spectral object are images. -/
theorem exists_page_factorisation {n r s : ℤ} (hr : 1 ≤ r) (h₀ : s - r ≤ s)
    (h₃ : s - 1 ≤ s + r - 1) :
    ∃ (e : (Y.H n).obj (mk₁ (homOfLE h₀)) ⟶
        ((Y.spectralSequence coreE₁Homological).page r).X (s, -n - s))
      (m : ((Y.spectralSequence coreE₁Homological).page r).X (s, -n - s) ⟶
        (Y.H n).obj (mk₁ (homOfLE h₃))),
      Epi e ∧ Mono m ∧ e ≫ m = (Y.H n).map (intervalHom (by lia) (by lia)) := by
  let f₁ := homOfLE (by lia : s - r ≤ s - 1)
  let f₂ := homOfLE (by lia : s - 1 ≤ s)
  let f₃ := homOfLE (by lia : s ≤ s + r - 1)
  let E := Y.spectralSequencePageXIso coreE₁Homological r hr (s, -n - s) (s - r) (s - 1) s
    (s + r - 1) rfl rfl rfl rfl (n - 1) n (n + 1) (by change n = -(s + (-n - s)); lia)
  refine ⟨(Y.toCycles f₁ f₂ _ rfl n ≫ Y.πE f₁ f₂ f₃ (n - 1) n (n + 1)) ≫ E.inv, E.hom ≫
    Y.ιE f₁ f₂ f₃ (n - 1) n (n + 1) ≫ Y.fromOpcycles f₂ f₃ _ rfl n, inferInstance, inferInstance,
    ?_⟩
  rw [Category.assoc, E.inv_hom_id_assoc, Category.assoc, Y.πE_ιE_assoc f₁ f₂ f₃ _ n _,
    Y.toCycles_i_assoc, Y.p_fromOpcycles, ← Functor.map_comp]
  rfl

/-- A spectral object is zero on an interval if it is zero on its parts of length one. -/
theorem isZero_interval {n s t : ℤ} (h : s ≤ t) (hY : ∀ u (_ : s ≤ u) (_ : u < t),
    IsZero ((Y.H n).obj (mk₁ (homOfLE (by lia : u ≤ u + 1))))) :
    IsZero ((Y.H n).obj (mk₁ (homOfLE h))) := by
  induction t, h using Int.leInduction with
  | base => exact Y.isZero_H_map_mk₁_of_isIso n (𝟙 s)
  | succ t h ih =>
    exact (Y.exact₂ (homOfLE h) (homOfLE (by lia : t ≤ t + 1)) _ rfl n).isZero_of_both_isZero
      (ih fun u hu hu' ↦ hY u hu (by lia)) (hY t h (by lia))

variable {n a b : ℤ} (h : a ≤ b) {Z : B} (i : (Y.H n).obj (mk₁ (homOfLE h)) ≅ Z)

/-- The value of a spectral object on an interval, filtered by its values on the initial parts. -/
noncomputable def intervalFiltration : ℤ →o Subobject Z where
  toFun s := imageSubobject ((Y.H n).map (intervalHom (h := le_max_left a (min s b)) le_rfl
    (by lia)) ≫ i.hom)
  monotone' s t hst := by
    let f := (Y.H n).map (intervalHom (h := le_max_left a (min s b))
      (h' := le_max_left a (min t b)) le_rfl (by lia))
    refine (le_of_eq ?_).trans (imageSubobject_comp_le f _)
    rw [← Category.assoc, ← Functor.map_comp]
    rfl

/-- The `s`-th step is the image of the value on the part of the interval up to `s`. -/
theorem intervalFiltration_eq {s t : ℤ} (ht : a ≤ t) (ht' : t ≤ b) (hst : max a (min s b) = t) :
    intervalFiltration Y h i s =
      imageSubobject ((Y.H n).map (intervalHom (h := ht) le_rfl ht') ≫ i.hom) := by
  subst hst
  rfl

/-- The filtration is zero at and before the start of the interval. -/
theorem intervalFiltration_eq_bot {s : ℤ} (hs : s ≤ a) : intervalFiltration Y h i s = ⊥ := by
  have key (f : (Y.H n).obj (mk₁ (homOfLE (le_refl a))) ⟶ Z) : imageSubobject f = ⊥ := by
    rw [IsZero.eq_of_src (Y.isZero_H_map_mk₁_of_isIso n (𝟙 a)) f 0, imageSubobject_zero]
  exact (intervalFiltration_eq Y h i le_rfl h (by lia)).trans (key _)

/-- The filtration is everything from the end of the interval on. -/
theorem intervalFiltration_eq_top {s : ℤ} (hs : b ≤ s) : intervalFiltration Y h i s = ⊤ := by
  have : IsIso ((Y.H n).map (intervalHom (h := h) (h' := h) le_rfl le_rfl)) :=
    (Y.H n).map_isIso (𝟙 _)
  exact (intervalFiltration_eq Y h i h le_rfl (by lia)).trans (imageSubobject_eq_top _)

/-- The terms of the late pages are the quotients of the filtration. -/
theorem nonempty_page_iso {r s : ℤ} (hr : 1 ≤ r) (h₁ : a ≤ s - 1) (h₂ : s ≤ b) (h₀ : s - r ≤ a)
    (h₃ : b ≤ s + r - 1) (hz : ∀ n, IsZero ((Y.H n).obj (mk₁ (homOfLE h₀))))
    (hz' : ∀ n, IsZero ((Y.H n).obj (mk₁ (homOfLE h₃)))) :
    Nonempty (((Y.spectralSequence coreE₁Homological).page r).X (s, -n - s) ≅
      cokernel ((intervalFiltration Y h i (s - 1)).ofLE (intervalFiltration Y h i s)
        (OrderHom.monotone _ (by lia)))) := by
  have h₄ : s - 1 ≤ b := by lia
  have h₅ : a ≤ s := by lia
  obtain ⟨e, m, he, hm, hem⟩ := exists_page_factorisation Y (n := n) hr (by lia : s - r ≤ s)
    (by lia : s - 1 ≤ s + r - 1)
  let α := (Y.H n).map (twoδ₁Toδ₀ (homOfLE h₀) (homOfLE h₅) (homOfLE (by lia : s - r ≤ s)) rfl)
  let β := (Y.H n).map (twoδ₂Toδ₁ (homOfLE h₄) (homOfLE h₃) (homOfLE (by lia)) rfl)
  have hα : IsIso α := Y.isIso_H_map_twoδ₁Toδ₀ n (n + 1) rfl _ _ _ _ (hz _) (hz _)
  have : Mono β := (Y.exact₁ (homOfLE h₄) (homOfLE h₃) _ rfl (n - 1) n (by lia)).mono_g
    ((hz' _).eq_of_src _ _)
  have : Epi β := (Y.exact₂ (homOfLE h₄) (homOfLE h₃) _ rfl n).epi_f ((hz' _).eq_of_tgt _ _)
  have hβ : IsIso β := isIso_of_mono_of_epi β
  have w : (inv α ≫ e) ≫ m ≫ inv β = (Y.H n).map (intervalHom (h := h₅) (h' := h) le_rfl h₂) ≫
      (Y.H n).map (intervalHom (h' := h₄) h₁ le_rfl) := by
    rw [← cancel_epi α, ← cancel_mono β]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [hem, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  exact nonempty_iso_cokernel_ofLE (Y.exact₂ (homOfLE h₁) (homOfLE h₄) (homOfLE h) rfl n) i
    (epi_comp _ _) (mono_comp m (inv β)) w (intervalFiltration_eq Y h i h₁ h₄ (by lia))
      (intervalFiltration_eq Y h i h₅ h₂ (by lia)) (OrderHom.monotone _ (by lia))

include h i in
/-- **Convergence.** Let the values of the spectral object `Y` on `s ≤ s + 1` be zero for `s < a`
and for `s ≥ b`. From one page on the terms of the spectral sequence are the quotients of a
filtration of the value `Z` of `Y` on `a ≤ b`. -/
theorem exists_intervalFiltration
    (hY : ∀ n s, s < a ∨ b ≤ s → IsZero ((Y.H n).obj (mk₁ (homOfLE (by lia : s ≤ s + 1))))) :
    ∃ G : ℤ →o Subobject Z, (∃ s, G s = ⊥) ∧ (∃ s, G s = ⊤) ∧
      ∃ N, ∀ (r : ℤ) (hr : 1 ≤ r), N ≤ r → ∀ s, Nonempty
        (((Y.spectralSequence coreE₁Homological).page r).X (s, -n - s) ≅
          cokernel ((G (s - 1)).ofLE (G s) (G.monotone (by lia)))) := by
  refine ⟨intervalFiltration Y h i, ⟨a, intervalFiltration_eq_bot Y h i le_rfl⟩,
    ⟨b, intervalFiltration_eq_top Y h i le_rfl⟩, b - a + 1, fun r hr hN s ↦ ?_⟩
  have hzero (hs : s - 1 < a ∨ b ≤ s - 1)
      (h' : intervalFiltration Y h i (s - 1) = intervalFiltration Y h i s) :=
    IsZero.iso (Y.isZero_spectralSequence_page_X_of_isZero_H coreE₁Homological r hr (s, -n - s) n
      (by change n = -(s + (-n - s)); lia) (s - 1) (s - 1 + 1) rfl (by change _ = s; lia)
        (hY n _ hs)) (isZero_cokernel_ofLE h')
  rcases le_or_gt s a with hs | hs
  · exact ⟨hzero (by lia) ((intervalFiltration_eq_bot Y h i (by lia)).trans
      (intervalFiltration_eq_bot Y h i hs).symm)⟩
  rcases le_or_gt s b with hs' | hs'
  · exact nonempty_page_iso Y h i hr (by lia) hs' (by lia) (by lia)
      (fun n ↦ isZero_interval Y _ fun u _ _ ↦ hY n u (by lia))
      (fun n ↦ isZero_interval Y _ fun u _ _ ↦ hY n u (by lia))
  · exact ⟨hzero (by lia) ((intervalFiltration_eq_top Y h i (by lia)).trans
      (intervalFiltration_eq_top Y h i (by lia)).symm)⟩

end Intervals

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {Z : C} {K : CochainComplex C ℤ}

/-- Only finitely many graded pieces of an object are different from zero. -/
theorem exists_isZero_piece (h : WebsterWilliamson.IsGradedComplex Z K) :
    ∃ a b, ∀ t, t ≤ a ∨ b < t → IsZero ((K.X (-t))⟦t⟧) := by
  obtain ⟨T, i, g, δ, hT, -, a, b, ha, hb, -⟩ := h
  refine ⟨-b, -a, fun t ht ↦ ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, t = -p := ⟨-t, (neg_neg t).symm⟩
  rw [neg_neg]
  obtain hp | hp : b ≤ p ∨ p < a := by lia
  · exact (Triangle.isZero₃_iff_isIso₁ _ (hT p)).2
      (isIso_of_source_target_iso_zero _ (hb _ (by lia)).isoZero (hb _ hp).isoZero)
  · exact (shiftFunctor C (-p)).map_isZero (ha p hp)

/-- **Convergence.** Let `S` be the spectral object of a finite filtration of `Z` with the terms of
`K` as its graded pieces. From one page on the terms of the spectral sequence of a homological
functor are the quotients of a filtration of its values on `Z`. -/
theorem exists_filtration (hK : WebsterWilliamson.IsGradedComplex Z K)
    {S : Triangulated.SpectralObject C ℤ}
    (hZ : ∃ a b, ∀ {s t : ℤ} (f : s ⟶ t), s ≤ a → b ≤ t → Nonempty (S.ω₁.obj (mk₁ f) ≅ Z))
    (hS : ∀ {s t : ℤ} (f : s ⟶ t), s + 1 = t → Nonempty (S.ω₁.obj (mk₁ f) ≅ (K.X (-t))⟦t⟧))
    {B : Type*} [Category* B] [Abelian B] (π : C ⥤ B) [π.IsHomological] [π.ShiftSequence ℤ]
    (n : ℤ) :
    ∃ G : ℤ →o Subobject ((π.shift n).obj Z), (∃ s, G s = ⊥) ∧ (∃ s, G s = ⊤) ∧
      ∃ N, ∀ (r : ℤ) (hr : 1 ≤ r), N ≤ r → ∀ s, Nonempty (((S.spectralSequence π).page r).X
        (s, -n - s) ≅ cokernel ((G (s - 1)).ofLE (G s) (G.monotone (by lia)))) := by
  obtain ⟨a, b, hab⟩ := hZ
  obtain ⟨a', b', h⟩ := exists_isZero_piece hK
  have hle : min a a' ≤ max (max b b') (min a a') := le_max_right _ _
  obtain ⟨i⟩ := hab (homOfLE hle) (by lia) (by lia)
  exact exists_intervalFiltration (S.mapHomologicalFunctor π) hle ((π.shift n).mapIso i)
    fun n s hs ↦ (π.shift n).map_isZero ((h (s + 1) (by lia)).of_iso (hS _ rfl).some)

end FurtherNotions
