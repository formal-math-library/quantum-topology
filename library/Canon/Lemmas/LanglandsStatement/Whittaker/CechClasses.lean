import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterExtension
import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionLifts

/-!
# Čech classes on two covers

A section of a module on the overlap of two opens covering a scheme has a class in the first
cohomology, and so has a section on the overlap of two other opens. They have the same class when
the first section is a difference of sections on each of the other opens, and the second section is
the change of these differences.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.HaveSameClass`: the relation.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_haveSameClass`: classes can be read on affine opens.
* `AlgebraicGeometry.Scheme.Modules.HaveSameClass.exists_sub_eq`: Čech differences correspond.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {L M : Y.Modules} {U₀ U₁ V₀ V₁ : Y.Opens}

/-- Sections on two opens of a cover that agree on the overlap come from one section. -/
private theorem exists_glue (hU : U₀ ⊔ U₁ = ⊤) {V : Y.Opens} {x₀ : Γ(L, V ⊓ U₀)}
    {x₁ : Γ(L, V ⊓ U₁)} (h : sectionRes L (inf_le_inf_left V inf_le_left : V ⊓ (U₀ ⊓ U₁) ≤ V ⊓ U₀)
      x₀ = sectionRes L (inf_le_inf_left V inf_le_right) x₁) :
    ∃ m : Γ(L, V), sectionRes L inf_le_left m = x₀ ∧ sectionRes L inf_le_left m = x₁ := by
  obtain ⟨m, ⟨h₀, h₁⟩, -⟩ := exists_app_eq_glue (V ⊓ U₀) (V ⊓ U₁) x₀ x₁ (by
    have e := congrArg (sectionRes L (show (V ⊓ U₀) ⊓ (V ⊓ U₁) ≤ V ⊓ (U₀ ⊓ U₁) from
      le_inf (inf_le_left.trans inf_le_left) (inf_le_inf inf_le_right inf_le_right))) h
    rwa [sectionRes_sectionRes, sectionRes_sectionRes] at e)
  have hV : V ≤ (V ⊓ U₀) ⊔ (V ⊓ U₁) := by rw [← inf_sup_left, hU, inf_top_eq]
  exact ⟨sectionRes L hV m, (sectionRes_sectionRes L _ _ m).trans h₀,
    (sectionRes_sectionRes L _ _ m).trans h₁⟩

/-- Sections that agree on two opens of a cover are equal. -/
private theorem eq_of_res (hU : U₀ ⊔ U₁ = ⊤) {V : Y.Opens} {x y : Γ(L, V)}
    (h₀ : sectionRes L (inf_le_left : V ⊓ U₀ ≤ V) x = sectionRes L inf_le_left y)
    (h₁ : sectionRes L (inf_le_left : V ⊓ U₁ ≤ V) x = sectionRes L inf_le_left y) : x = y :=
  TopCat.Sheaf.eq_of_locally_eq₂ (⟨L.presheaf, L.isSheaf⟩ : TopCat.Sheaf Ab.{u} Y)
    (homOfLE inf_le_left) (homOfLE inf_le_left)
    (show V ≤ (V ⊓ U₀) ⊔ (V ⊓ U₁) by rw [← inf_sup_left, hU, inf_top_eq]) _ _ h₀ h₁

/-- Sections on the overlaps of two covers with the same class: on each open of the second cover the
first section is a difference, and these differences change by the second section. -/
def HaveSameClass (c : Γ(L, U₀ ⊓ U₁)) (c' : Γ(L, V₀ ⊓ V₁)) : Prop :=
  ∃ (p₀ : Γ(L, V₀ ⊓ U₀)) (p₁ : Γ(L, V₀ ⊓ U₁)) (q₀ : Γ(L, V₁ ⊓ U₀)) (q₁ : Γ(L, V₁ ⊓ U₁)),
    sectionRes L (inf_le_inf_left V₀ inf_le_right) p₁ -
        sectionRes L (inf_le_inf_left V₀ inf_le_left) p₀ =
      sectionRes L (inf_le_right : V₀ ⊓ (U₀ ⊓ U₁) ≤ U₀ ⊓ U₁) c ∧
    sectionRes L (inf_le_inf_left V₁ inf_le_right) q₁ -
        sectionRes L (inf_le_inf_left V₁ inf_le_left) q₀ =
      sectionRes L (inf_le_right : V₁ ⊓ (U₀ ⊓ U₁) ≤ U₀ ⊓ U₁) c ∧
    sectionRes L (inf_le_inf_right U₀ inf_le_left) p₀ -
        sectionRes L (inf_le_inf_right U₀ inf_le_right) q₀ =
      sectionRes L (inf_le_left : V₀ ⊓ V₁ ⊓ U₀ ≤ V₀ ⊓ V₁) c' ∧
    sectionRes L (inf_le_inf_right U₁ inf_le_left) p₁ -
        sectionRes L (inf_le_inf_right U₁ inf_le_right) q₁ =
      sectionRes L (inf_le_left : V₀ ⊓ V₁ ⊓ U₁ ≤ V₀ ⊓ V₁) c'

namespace HaveSameClass

variable {c d : Γ(L, U₀ ⊓ U₁)} {c' d' : Γ(L, V₀ ⊓ V₁)}

/-- Maps of modules keep the relation. -/
theorem map (h : HaveSameClass c c') (φ : L ⟶ M) : HaveSameClass (φ.app _ c) (φ.app _ c') := by
  obtain ⟨p₀, p₁, q₀, q₁, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨φ.app _ p₀, φ.app _ p₁, φ.app _ q₀, φ.app _ q₁, ?_, ?_, ?_, ?_⟩
  · simp only [← app_sectionRes, ← map_sub, h₁]
  · simp only [← app_sectionRes, ← map_sub, h₂]
  · simp only [← app_sectionRes, ← map_sub, h₃]
  · simp only [← app_sectionRes, ← map_sub, h₄]

/-- The relation is symmetric. -/
theorem symm (h : HaveSameClass c c') : HaveSameClass c' c := by
  obtain ⟨p₀, p₁, q₀, q₁, h₁, h₂, h₃, h₄⟩ := h
  have key {U V W : Y.Opens} {x : Γ(L, U)} {y : Γ(L, V)} {z : Γ(L, W)} {S T : Y.Opens}
      {i : S ≤ U} {j : S ≤ V} {l : S ≤ W} (h : sectionRes L i x - sectionRes L j y =
        sectionRes L l z) (e : T ≤ S) {U' V' : Y.Opens} (a : T ≤ U') (b : T ≤ V') (hU : U' ≤ U)
      (hV : V' ≤ V) : sectionRes L b (-sectionRes L hV y) - sectionRes L a (-sectionRes L hU x) =
        sectionRes L (e.trans l) z := by
    simpa only [map_sub, map_neg, neg_sub_neg, sectionRes_sectionRes] using
      congrArg (sectionRes L e) h
  have hc {U V : Y.Opens} : U ⊓ V ≤ V ⊓ U := inf_comm U V |>.le
  exact ⟨-sectionRes L hc p₀, -sectionRes L hc q₀, -sectionRes L hc p₁, -sectionRes L hc q₁,
    key h₃ hc _ _ _ _, key h₄ hc _ _ _ _, key h₁ hc _ _ _ _, key h₂ hc _ _ _ _⟩

/-- Differences keep the relation. -/
theorem sub (h : HaveSameClass c c') (h' : HaveSameClass d d') :
    HaveSameClass (c - d) (c' - d') := by
  obtain ⟨p₀, p₁, q₀, q₁, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨p₀', p₁', q₀', q₁', h₁', h₂', h₃', h₄'⟩ := h'
  refine ⟨p₀ - p₀', p₁ - p₁', q₀ - q₀', q₁ - q₁', ?_, ?_, ?_, ?_⟩
  · simp only [map_sub, ← h₁, ← h₁']
    abel
  · simp only [map_sub, ← h₂, ← h₂']
    abel
  · simp only [map_sub, ← h₃, ← h₃']
    abel
  · simp only [map_sub, ← h₄, ← h₄']
    abel

/-- A section with the class of a Čech difference is a Čech difference. -/
theorem exists_sub_eq (hU : U₀ ⊔ U₁ = ⊤) {a₀ : Γ(L, U₀)} {a₁ : Γ(L, U₁)}
    (h : HaveSameClass (sectionRes L inf_le_left a₀ - sectionRes L inf_le_right a₁) c') :
    ∃ m₀ m₁, sectionRes L inf_le_left m₀ - sectionRes L inf_le_right m₁ = c' := by
  obtain ⟨p₀, p₁, q₀, q₁, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨m₀, hm₀, hm₀'⟩ := exists_glue hU (x₀ := p₀ + sectionRes L inf_le_right a₀)
    (x₁ := p₁ + sectionRes L inf_le_right a₁) (by
      simp only [map_add, map_sub, sectionRes_sectionRes] at h₁ ⊢
      exact (add_comm _ _).trans (sub_eq_sub_iff_add_eq_add.1 h₁).symm)
  obtain ⟨m₁, hm₁, hm₁'⟩ := exists_glue hU (x₀ := q₀ + sectionRes L inf_le_right a₀)
    (x₁ := q₁ + sectionRes L inf_le_right a₁) (by
      simp only [map_add, map_sub, sectionRes_sectionRes] at h₂ ⊢
      exact (add_comm _ _).trans (sub_eq_sub_iff_add_eq_add.1 h₂).symm)
  have key {U : Y.Opens} {p : Γ(L, V₀ ⊓ U)} {q : Γ(L, V₁ ⊓ U)} {a : Γ(L, U)}
      (h : sectionRes L (inf_le_inf_right U inf_le_left) p -
        sectionRes L (inf_le_inf_right U inf_le_right) q =
          sectionRes L (inf_le_left : V₀ ⊓ V₁ ⊓ U ≤ V₀ ⊓ V₁) c')
      (h₀ : sectionRes L inf_le_left m₀ = p + sectionRes L inf_le_right a)
      (h₁ : sectionRes L inf_le_left m₁ = q + sectionRes L inf_le_right a) :
      sectionRes L (inf_le_left : V₀ ⊓ V₁ ⊓ U ≤ V₀ ⊓ V₁)
        (sectionRes L inf_le_left m₀ - sectionRes L inf_le_right m₁) =
          sectionRes L inf_le_left c' := by
    have e₀ := congrArg (sectionRes L (inf_le_inf_right U inf_le_left :
      V₀ ⊓ V₁ ⊓ U ≤ V₀ ⊓ U)) h₀
    have e₁ := congrArg (sectionRes L (inf_le_inf_right U inf_le_right :
      V₀ ⊓ V₁ ⊓ U ≤ V₁ ⊓ U)) h₁
    simp only [map_add, sectionRes_sectionRes] at e₀ e₁
    rw [map_sub, sectionRes_sectionRes, sectionRes_sectionRes, ← h, e₀, e₁,
      add_sub_add_right_eq_sub]
  exact ⟨m₀, m₁, eq_of_res hU (key h₃ hm₀ hm₁) (key h₄ hm₀' hm₁')⟩

end HaveSameClass

/-- **Every class can be read on two affine opens**, and it is zero on both covers or on none. -/
theorem exists_haveSameClass [L.IsQuasicoherent] (hU : U₀ ⊔ U₁ = ⊤) (h₀ : IsAffineOpen V₀)
    (h₁ : IsAffineOpen V₁) (hV : V₀ ⊔ V₁ = ⊤) (c : Γ(L, U₀ ⊓ U₁)) :
    ∃ c' : Γ(L, V₀ ⊓ V₁), HaveSameClass c c' ∧
      ((∀ a₀ a₁, sectionRes L inf_le_left a₀ - sectionRes L inf_le_right a₁ ≠ c) →
        ∀ m₀ m₁, sectionRes L inf_le_left m₀ - sectionRes L inf_le_right m₁ ≠ c') := by
  by_cases hc : ∀ a₀ a₁, sectionRes L inf_le_left a₀ - sectionRes L inf_le_right a₁ ≠ c
  · obtain ⟨w₀, w₁, c', hw₀, hw₁, hw, hne⟩ := exists_lift_sub (cocycleExtension_shortExact L c hU)
      (isEmpty_cocycleExtension_splitting L c hc) h₀ h₁ hV
    let z₀ : cocycleSections L U₀ U₁ c V₀ := w₀
    let z₁ : cocycleSections L U₀ U₁ c V₁ := w₁
    refine ⟨c', ⟨z₀.1.1, z₀.1.2.1, z₁.1.1, z₁.1.2.1, ?_, ?_, ?_, ?_⟩, fun _ ↦ hne⟩
    · exact z₀.2.trans ((congrArg (· • _) ((congrArg (resRing inf_le_left) hw₀).trans
        (map_one _))).trans (one_smul _ _))
    · exact z₁.2.trans ((congrArg (· • _) ((congrArg (resRing inf_le_left) hw₁).trans
        (map_one _))).trans (one_smul _ _))
    · exact sub_eq_iff_eq_add'.2
        (congrArg (fun z : cocycleSections L U₀ U₁ c (V₀ ⊓ V₁) ↦ z.1.1) hw)
    · exact sub_eq_iff_eq_add'.2
        (congrArg (fun z : cocycleSections L U₀ U₁ c (V₀ ⊓ V₁) ↦ z.1.2.1) hw)
  · push Not at hc
    obtain ⟨a₀, a₁, rfl⟩ := hc
    refine ⟨0, ⟨-sectionRes L inf_le_right a₀, -sectionRes L inf_le_right a₁,
      -sectionRes L inf_le_right a₀, -sectionRes L inf_le_right a₁, ?_, ?_, ?_, ?_⟩,
      fun h ↦ (h _ _ rfl).elim⟩
    all_goals
      simp only [map_neg, map_sub, map_zero, sectionRes_sectionRes, sub_self, neg_sub_neg]

end AlgebraicGeometry.Scheme.Modules
