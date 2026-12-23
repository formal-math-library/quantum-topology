import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.InfinityCat.CoCartesianSectionsFullyFaithful
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction

/-!
# CoCartesian sections with values in a family of sets of objects

Let `q : E ⟶ S`, `v : K ⟶ S` and let `P` give for each vertex of `K` a set of objects of `E`,
closed under coCartesian edges over the edges of `K`.  The pullback of `q` along `v` has the full
subfamily on `P`; its coCartesian sections over `u : C ⟶ K` are the coCartesian sections of `q`
over `u ≫ v` with values in `P`.

## Main definitions and results

* `InfinityCat.MarkedPair.valuesIn`: the sections with values in `P`.
* `InfinityCat.MarkedPair.mem_valuesIn_of_isInvertibleEdge`: they are closed under equivalence.
* `InfinityCat.MarkedPair.valuesFamilyProj`: the full subfamily of the pullback.
* `InfinityCat.MarkedPair.exists_iso_valuesIn`: its sections, naturally in restriction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.MarkedPair

variable {E S K C C' T : SSet.{u}} {q : E ⟶ S}

/-- The two forms of the family of the sections at a vertex agree. -/
theorem sectionFamily_eq_family (q : E ⟶ S) (g : C ⊗ T ⟶ S) (t : T _⦋0⦌) :
    sectionFamily q g t = InfinityCat.sectionsAt.family q g t := by
  rw [sectionFamily, MonoidalClosed.uncurry_natural_left]

/-- The value of a section at a vertex is the value of the family. -/
theorem value_app_eq {g : C ⊗ T ⟶ S} {t : T _⦋0⦌} (s : (sectionsAt q g t : SSet.{u}) _⦋0⦌)
    (c : C _⦋0⦌) :
    (InfinityCat.sectionsAt.value q g t s).app _ c = (sectionFamily q g t).app _ (c, s) := by
  rw [InfinityCat.sectionsAt.value, sectionFamily_eq_family, NatTrans.comp_app_apply]
  exact congrArg (fun z => (InfinityCat.sectionsAt.family q g t).app _ z)
    (Prod.ext rfl (const_app_zero s c))

/-- The family of a map to the sections has coCartesian edges along the base of the sections. -/
theorem isCoCartesianEdge_whiskerLeft_sectionFamily {L : SSet.{u}} {g : C ⊗ T ⟶ S} {t : T _⦋0⦌}
    (h : L ⟶ (sectionsAt q g t : SSet.{u})) (e : C _⦋1⦌) (y : L _⦋0⦌) :
    IsCoCartesianEdge q ((C ◁ h ≫ sectionFamily q g t).app _ (e, L.σ 0 y)) := by
  have h' := isCoCartesianEdge_sectionFamily e (h.app _ y)
  rw [← σ_naturality_apply] at h'
  exact h'

/-- The value of a restricted section is the restricted value. -/
theorem value_restriction {u : C' ⟶ S} {w : C ⟶ S} (r : C' ⟶ C) (h : r ≫ w = u)
    (s : (sectionsOver q w) _⦋0⦌) :
    InfinityCat.sectionsAt.value q (fst C' (Δ[0] : SSet.{u}) ≫ u)
        (stdSimplex.obj₀Equiv.symm 0) ((restriction q r h).app _ s) =
      r ≫ InfinityCat.sectionsAt.value q (fst C (Δ[0] : SSet.{u}) ≫ w)
        (stdSimplex.obj₀Equiv.symm 0) s :=
  InfinityCat.sectionsAt.value_app_of_whiskerLeft_family
    (by simpa only [sectionFamily_eq_family] using restriction_family r h) s

/-- The sections over `w` with values in `P`, where `u` gives the points at which `P` is taken. -/
def valuesIn (q : E ⟶ S) (P : K _⦋0⦌ → Set (E _⦋0⦌)) (u : C ⟶ K) (w : C ⟶ S) :
    Set ((sectionsOver q w) _⦋0⦌) :=
  {s | ∀ c : C _⦋0⦌, (InfinityCat.sectionsAt.value q _ _ s).app _ c ∈ P (u.app _ c)}

/-- Restriction keeps the values. -/
theorem restriction_app_mem_valuesIn {P : K _⦋0⦌ → Set (E _⦋0⦌)} {u : C ⟶ K} {w : C ⟶ S}
    {w' : C' ⟶ S} (r : C' ⟶ C) (h : r ≫ w = w') {s : (sectionsOver q w) _⦋0⦌}
    (hs : s ∈ valuesIn q P u w) : (restriction q r h).app _ s ∈ valuesIn q P (r ≫ u) w' :=
  fun c => by
  rw [value_restriction]
  exact hs (r.app _ c)

variable (q) (v : K ⟶ S) (P : K _⦋0⦌ → Set (E _⦋0⦌))

/-- The objects of the pullback in `P`. -/
def valuesSet : Set ((pullback q v) _⦋0⦌) :=
  {z | (pullback.fst q v).app _ z ∈ P ((pullback.snd q v).app _ z)}

/-- The full subfamily of the pullback on `P`. -/
abbrev valuesFamily : SSet.{u} := fullSubcomplex (pullback q v) (valuesSet q v P)

/-- The projection of the full subfamily. -/
abbrev valuesFamilyProj : valuesFamily q v P ⟶ K :=
  (fullSubcomplex (pullback q v) (valuesSet q v P)).ι ≫ pullback.snd q v

/-- The map of the full subfamily to the family. -/
abbrev valuesFamilyToTotal : valuesFamily q v P ⟶ E :=
  (fullSubcomplex (pullback q v) (valuesSet q v P)).ι ≫ pullback.fst q v

variable {q v P} (hq : IsCoCartesianFibration q)
  (hP : ∀ (h : K _⦋1⦌) (e : E _⦋1⦌), IsCoCartesianEdge q e → q.app _ e = v.app _ h →
    E.δ 1 e ∈ P (K.δ 1 h) → E.δ 0 e ∈ P (K.δ 0 h))
include hq hP

/-- The objects in `P` are closed under coCartesian edges. -/
theorem isPushforwardClosed_valuesSet :
    IsPushforwardClosed (pullback.snd q v) (valuesSet q v P) := fun e he h₁ => by
  change (pullback.fst q v).app _ _ ∈ P ((pullback.snd q v).app _ _) at h₁ ⊢
  rw [δ_naturality_apply, δ_naturality_apply] at h₁ ⊢
  exact hP _ _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hq
    (IsPullback.of_hasPullback q v) _).2 he)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := q) (g := v)) _) e) h₁

/-- Sections equivalent to one with values in `P` have values in `P`. -/
theorem mem_valuesIn_of_isInvertibleEdge [Quasicategory S] {u : C ⟶ K} {w : C ⟶ S}
    (hw : u ≫ v = w) {s s' : (sectionsOver q w) _⦋0⦌} (e : Edge s s') (he : IsInvertibleEdge e)
    (hs : s ∈ valuesIn q P u w) : s' ∈ valuesIn q P u w := fun c => by
  subst hw
  have := hq.1
  have := quasicategory_of_innerFibration q
  let Φ := sectionFamily q (fst C (Δ[0] : SSet.{u}) ≫ u ≫ v) (stdSimplex.obj₀Equiv.symm 0)
  let ev : sectionsOver q (u ≫ v) ⟶ E := lift (SSet.const c) (𝟙 _) ≫ Φ
  have hev : ev ≫ q = SSet.const (v.app _ (u.app _ c)) := by
    rw [Category.assoc, sectionFamily_comp, baseAt_fst, lift_fst_assoc, SSet.const_comp]
    rfl
  have hval : ∀ a, (InfinityCat.sectionsAt.value q _ _ a).app _ c = ev.app _ a := fun a => by
    rw [value_app_eq]
    exact congrArg (fun z => Φ.app (op ⦋0⦌) z) (Prod.ext (const_app_zero c a).symm rfl)
  have h := hP (K.σ 0 (u.app _ c)) (e.map ev).edge
    (isCoCartesianEdge_of_isInvertibleEdge hq.1 _ ((isInvertibleEdge_iff_edge _).1 (he.map ev))) (by
      rw [σ_naturality_apply]
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hev (op ⦋1⦌)) e.edge
      rw [NatTrans.comp_app_apply, const_app_one] at h₁
      exact h₁)
  rw [show K.δ 1 (K.σ 0 (u.app _ c)) = u.app _ c from δ_comp_σ_succ_apply (i := 0) _,
    show K.δ 0 (K.σ 0 (u.app _ c)) = u.app _ c from δ_comp_σ_self_apply (i := 0) _,
    (e.map ev).src_eq,
    (e.map ev).tgt_eq] at h
  have h' := h ((hval s) ▸ hs c)
  rw [hval]
  exact h'

/-- The full subfamily is a coCartesian fibration. -/
theorem isCoCartesianFibration_valuesFamilyProj :
    IsCoCartesianFibration (valuesFamilyProj q v P) :=
  isCoCartesianFibration_fullSubfamily (hq.of_isPullback (IsPullback.of_hasPullback q v))
    (isPushforwardClosed_valuesSet hq hP)

variable [Quasicategory K]

/-- Sections of the full subfamily give sections of `q` with values in `P`. -/
theorem exists_toValuesIn (u : C ⟶ K) :
    ∃ θ : sectionsOver (valuesFamilyProj q v P) u ⟶
        (fullSubcomplex (sectionsOver q (u ≫ v)) (valuesIn q P u (u ≫ v)) : SSet.{u}),
      C ◁ (θ ≫ (fullSubcomplex _ (valuesIn q P u (u ≫ v))).ι) ≫
          sectionFamily q (fst C Δ[0] ≫ u ≫ v) (stdSimplex.obj₀Equiv.symm 0) =
        sectionFamily (valuesFamilyProj q v P) (fst C Δ[0] ≫ u) (stdSimplex.obj₀Equiv.symm 0) ≫
          valuesFamilyToTotal q v P := by
  have sq := IsPullback.of_hasPullback q v
  have hΦ := (sectionFamily_comp (q := valuesFamilyProj q v P) (g := fst C (Δ[0] : SSet.{u}) ≫ u)
    (t := stdSimplex.obj₀Equiv.symm 0)).trans (congrArg (_ ≫ ·) (baseAt_fst u))
  obtain ⟨θ, hθ⟩ := exists_hom_sectionsAt (q := q) (g := fst C (Δ[0] : SSet.{u}) ≫ u ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0)
    (sectionFamily (valuesFamilyProj q v P) (fst C Δ[0] ≫ u) (stdSimplex.obj₀Equiv.symm 0) ≫
      valuesFamilyToTotal q v P)
    (by
      simp only [Category.assoc, pullback.condition, baseAt_fst]
      simp only [← Category.assoc] at hΦ ⊢
      exact congrArg (· ≫ v) hΦ)
    (fun e y => (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).2
      (isCoCartesianEdge_of_fullSubfamily (hq.of_isPullback sq)
        (isPushforwardClosed_valuesSet hq hP) (isCoCartesianEdge_sectionFamily e y)))
  have hθv : ∀ s, θ.app _ s ∈ valuesIn q P u (u ≫ v) := fun s c => by
    rw [value_app_eq]
    let z : (C ⊗ sectionsOver (valuesFamilyProj q v P) u) _⦋0⦌ := (c, s)
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hθ (op ⦋0⦌)) z
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋0⦌)) z
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h₁ h₂
    refine Set.mem_of_eq_of_mem h₁ ?_
    refine cast (congrArg (fun c => _ ∈ P c) h₂) ?_
    exact (vertex_mem_fullSubcomplex_iff (P := valuesSet q v P) _).1
      ((sectionFamily (valuesFamilyProj q v P) (fst C Δ[0] ≫ u)
        (stdSimplex.obj₀Equiv.symm 0)).app _ z).2
  exact ⟨Subcomplex.lift θ (range_le_fullSubcomplex θ hθv), by rw [Subcomplex.lift_ι, hθ]⟩

omit hP [Quasicategory K] in
/-- Sections of `q` with values in `P` give sections of the full subfamily. -/
theorem exists_ofValuesIn (u : C ⟶ K) :
    ∃ back : (fullSubcomplex (sectionsOver q (u ≫ v)) (valuesIn q P u (u ≫ v)) : SSet.{u}) ⟶
        sectionsOver (valuesFamilyProj q v P) u,
      (C ◁ back ≫
        sectionFamily (valuesFamilyProj q v P) (fst C Δ[0] ≫ u) (stdSimplex.obj₀Equiv.symm 0)) ≫
          valuesFamilyToTotal q v P =
        C ◁ (fullSubcomplex _ (valuesIn q P u (u ≫ v))).ι ≫
          sectionFamily q (fst C Δ[0] ≫ u ≫ v) (stdSimplex.obj₀Equiv.symm 0) := by
  have sq := IsPullback.of_hasPullback q v
  let W := fullSubcomplex (sectionsOver q (u ≫ v)) (valuesIn q P u (u ≫ v))
  let Ψ := sectionFamily q (fst C (Δ[0] : SSet.{u}) ≫ u ≫ v) (stdSimplex.obj₀Equiv.symm 0)
  have hΨ : (C ◁ W.ι ≫ Ψ) ≫ q = (fst _ _ ≫ u) ≫ v := by
    rw [Category.assoc, sectionFamily_comp, baseAt_fst, whiskerLeft_fst_assoc, Category.assoc]
  let l : C ⊗ (W : SSet.{u}) ⟶ pullback q v := pullback.lift _ _ hΨ
  have hl₁ : l ≫ pullback.fst q v = C ◁ W.ι ≫ Ψ := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd q v = fst _ _ ≫ u := pullback.lift_snd _ _ _
  have hlP : ∀ y, l.app _ y ∈ valuesSet q v P := fun y => by
    change (pullback.fst q v).app _ _ ∈ P ((pullback.snd q v).app _ _)
    rw [show (pullback.fst q v).app _ (l.app _ y) = (C ◁ W.ι ≫ Ψ).app _ y from
        ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ _) y,
      show (pullback.snd q v).app _ (l.app _ y) = u.app _ y.1 from
        ConcreteCategory.congr_hom (NatTrans.congr_app hl₂ _) y]
    have h := (vertex_mem_fullSubcomplex_iff (P := valuesIn q P u (u ≫ v)) _).1 y.2.2 y.1
    rw [value_app_eq] at h
    exact h
  have he : ∀ (e : C _⦋1⦌) (y : (W : SSet.{u}) _⦋0⦌), IsCoCartesianEdge (valuesFamilyProj q v P)
      ((Subcomplex.lift l (range_le_fullSubcomplex l hlP) : _ ⟶ valuesFamily q v P).app _
        (e, (W : SSet.{u}).σ 0 y)) := fun e y => by
    have h := isCoCartesianEdge_whiskerLeft_sectionFamily W.ι e y
    rw [← hl₁] at h
    exact isCoCartesianEdge_fullSubcomplex_ι_comp _ (valuesSet q v P) _
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).1 h)
  obtain ⟨back, hback⟩ := exists_hom_sectionsAt (q := valuesFamilyProj q v P)
    (g := fst C (Δ[0] : SSet.{u}) ≫ u) (t := stdSimplex.obj₀Equiv.symm 0)
    (Subcomplex.lift l (range_le_fullSubcomplex l hlP)) (by rw [baseAt_fst]; exact hl₂) he
  refine ⟨back, ?_⟩
  rw [hback]
  exact hl₁

/-- **The sections of the full subfamily are the sections with values in `P`.** -/
theorem exists_iso_valuesIn (u : C ⟶ K) {w : C ⟶ S} (hw : u ≫ v = w) :
    ∃ ψ : sectionsOver (valuesFamilyProj q v P) u ≅
        (fullSubcomplex (sectionsOver q w) (valuesIn q P u w) : SSet.{u}),
      C ◁ (ψ.hom ≫ (fullSubcomplex _ (valuesIn q P u w)).ι) ≫
          sectionFamily q (fst C Δ[0] ≫ w) (stdSimplex.obj₀Equiv.symm 0) =
        sectionFamily (valuesFamilyProj q v P) (fst C Δ[0] ≫ u) (stdSimplex.obj₀Equiv.symm 0) ≫
          valuesFamilyToTotal q v P := by
  subst hw
  obtain ⟨θ, hθ⟩ := exists_toValuesIn hq hP u
  obtain ⟨back, hback⟩ := exists_ofValuesIn hq (P := P) u
  have hext : ∀ {L : SSet.{u}} (f g : L ⟶ sectionsOver (valuesFamilyProj q v P) u),
      (C ◁ f ≫ sectionFamily (valuesFamilyProj q v P) (fst C Δ[0] ≫ u)
        (stdSimplex.obj₀Equiv.symm 0)) ≫ valuesFamilyToTotal q v P =
      (C ◁ g ≫ sectionFamily (valuesFamilyProj q v P) (fst C Δ[0] ≫ u)
        (stdSimplex.obj₀Equiv.symm 0)) ≫ valuesFamilyToTotal q v P → f = g := fun f g h => by
    refine sectionsAt_hom_ext ((cancel_mono (fullSubcomplex (pullback q v) (valuesSet q v P)).ι).1
      (pullback.hom_ext ?_ ?_))
    · simp only [valuesFamilyToTotal, ← Category.assoc] at h
      exact h
    · simp only [Category.assoc, sectionFamily_comp, whiskerLeft_fst_assoc]
  refine ⟨⟨θ, back, hext _ _ ?_, ?_⟩, hθ⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
    rw [Category.assoc] at hback
    rw [hback, ← MonoidalCategory.whiskerLeft_comp_assoc, hθ, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  · refine (cancel_mono (fullSubcomplex _ (valuesIn q P u (u ≫ v))).ι).1 (sectionsAt_hom_ext ?_)
    rw [Category.assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc, hθ, ← Category.assoc,
      hback, Category.id_comp]

omit hq hP [Quasicategory K] in
/-- The identifications of the sections commute with restriction. -/
theorem restriction_comp_valuesIn {u : C ⟶ K} {w : C ⟶ S} {u' : C' ⟶ K} {w' : C' ⟶ S}
    (r : C' ⟶ C) (hu : r ≫ u = u') (hw : r ≫ w = w')
    {θ : sectionsOver (valuesFamilyProj q v P) u ⟶ sectionsOver q w}
    {θ' : sectionsOver (valuesFamilyProj q v P) u' ⟶ sectionsOver q w'}
    (hθ : C ◁ θ ≫ sectionFamily q (fst C Δ[0] ≫ w) (stdSimplex.obj₀Equiv.symm 0) =
      sectionFamily (valuesFamilyProj q v P) (fst C Δ[0] ≫ u) (stdSimplex.obj₀Equiv.symm 0) ≫
        valuesFamilyToTotal q v P)
    (hθ' : C' ◁ θ' ≫ sectionFamily q (fst C' Δ[0] ≫ w') (stdSimplex.obj₀Equiv.symm 0) =
      sectionFamily (valuesFamilyProj q v P) (fst C' Δ[0] ≫ u') (stdSimplex.obj₀Equiv.symm 0) ≫
        valuesFamilyToTotal q v P) :
    restriction (valuesFamilyProj q v P) r hu ≫ θ' = θ ≫ restriction q r hw := by
  refine sectionsAt_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hθ', ← Category.assoc,
    restriction_family r hu, Category.assoc, ← hθ, MonoidalCategory.whiskerLeft_comp,
    Category.assoc,
    restriction_family r hw, whisker_exchange_assoc]

end InfinityCat.MarkedPair
