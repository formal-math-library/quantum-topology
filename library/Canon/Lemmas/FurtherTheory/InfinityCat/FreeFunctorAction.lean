import Canon.Lemmas.FurtherTheory.InfinityCat.EvaluationLeftAdjoint
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner

/-!
# Endomorphisms act differently on a free functor

Let `a` be an object of a category `J` with small sets of arrows out of `a`, and `x` an object of a
cocomplete quasicategory `X` with a zero object.  The free functor on `x` at `a` sends `a` to the
sum of copies of `x` over the endomorphisms of `a`.  An endomorphism `s` moves the leg of the
identity to the leg of `s`, and different legs of a sum of copies of a nonzero object are different.
So different endomorphisms of `a` have different images.

## Main results

* `FurtherTheory.exists_nerveHoFunctor_map_comp`: a colimit cone maps to every other cone.
* `FurtherTheory.exists_map_endomorphism_ne`: functors that tell two endomorphisms apart.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat InfinityCat.NerveCone InfinityCat.FreeSections InfinityCat.SectionKan
open SSet.Truncated (HomotopyCategory)

namespace FurtherTheory

open AnimatedEquivalence AugmentedCechNerve

section Cone

variable {K : Type u} [Category.{u} K] [Quiver.IsThin K] [Nonempty K]
  (hK : ∀ {k k' : K}, (k ⟶ k') → k = k') {X T : SSet.{u}} [Quasicategory X]

include hK in
/-- **A colimit cone on a discrete diagram maps to every other cone.** -/
theorem exists_nerveHoFunctor_map_comp {p : X ⟶ T} (hT : Limits.IsTerminal T)
    {P : nerve (Join K (Fin 1)) ⟶ X} (hP : IsColimitOver p P) {z : X _⦋0⦌}
    (ψ : ∀ k, (nerveHoFunctor P).obj (.left k) ⟶ HomotopyCategory.mk z) :
    ∃ r : (nerveHoFunctor P).obj (.right 0) ⟶ HomotopyCategory.mk z,
      ∀ k, (nerveHoFunctor P).map (Join.edge k 0) ≫ r = ψ k := by
  choose e he using fun k => TwoCells.exists_homMk_eq (ψ k)
  let leg := fun k => (nerve.edgeMk (Join.edge k (0 : Fin 1))).map P
  -- the horns
  let h : K → ((Λ[2, 0] : SSet.{u}) ⟶ X) := fun k => horn₂₀.isPushout.desc
    (SSet.yonedaEquiv.symm (leg k).edge) (SSet.yonedaEquiv.symm (e k).edge)
    (SSet.yonedaEquiv.injective (by
      simp only [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
      exact (leg k).src_eq.trans (e k).src_eq.symm))
  have h₁ : ∀ k (hj : (1 : Fin 3) ≠ 0), horn.ι 0 1 hj ≫ h k = SSet.yonedaEquiv.symm (e k).edge :=
    fun k _ => horn₂₀.isPushout.inr_desc _ _ _
  have h₂ : ∀ k (hj : (2 : Fin 3) ≠ 0),
      horn.ι 0 2 hj ≫ h k = SSet.yonedaEquiv.symm (leg k).edge :=
    fun k _ => horn₂₀.isPushout.inl_desc _ _ _
  obtain ⟨f, hf⟩ := exists_rim_desc hK (r := 0) h fun k k' j hj => SSet.yonedaEquiv.injective (by
    fin_cases j
    · exact absurd rfl hj
    · refine (congrArg (fun φ => SSet.yonedaEquiv (stdSimplex.δ 0 ≫ φ)) (h₁ k hj)).trans
        (Eq.trans ?_ (congrArg (fun φ => SSet.yonedaEquiv (stdSimplex.δ 0 ≫ φ)) (h₁ k' hj)).symm)
      simp [stdSimplex.δ_comp_yonedaEquiv_symm]
    · refine (congrArg (fun φ => SSet.yonedaEquiv (stdSimplex.δ 0 ≫ φ)) (h₂ k hj)).trans
        (Eq.trans ?_ (congrArg (fun φ => SSet.yonedaEquiv (stdSimplex.δ 0 ≫ φ)) (h₂ k' hj)).symm)
      simp [stdSimplex.δ_comp_yonedaEquiv_symm])
  obtain ⟨G, hG, -⟩ := hP 0 f (hT.from _) (hT.hom_ext _ _) (join_hom_ext hK fun k => by
    have e₀ : coneSimplex k 0 ≫ toRim 0 = horn.ι 0 2 (by decide) ≫ rimPart k 1 := by
      rw [← cancel_mono (rim K 1).ι, Category.assoc, Category.assoc, rimPart_ι, horn.ι_ι_assoc]
      exact SSet.yonedaEquiv.injective (join_chain_ext fun i => by fin_cases i <;> rfl)
    rw [reassoc_of% e₀, hf, h₂]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    exact congrArg (P.app _) (join_chain_ext fun i => by fin_cases i <;> rfl))
  -- the triangles
  let σ : K → X _⦋2⦌ := fun k => SSet.yonedaEquiv (coneSimplex k 1 ≫ G)
  have hσ : ∀ k j (hj : j ≠ 0), X.δ j (σ k) = SSet.yonedaEquiv (horn.ι 0 j hj ≫ h k) :=
    fun k j hj => by
      refine (stdSimplex.yonedaEquiv_δ_comp _ j).symm.trans (congrArg SSet.yonedaEquiv ?_)
      rw [← hf k, ← horn.ι_ι_assoc 0 j hj, ← reassoc_of% rimPart_ι, hG]
  have hσ₁ : ∀ k, X.δ 1 (σ k) = (e k).edge := fun k => (hσ k 1 one_ne_zero).trans
    ((congrArg SSet.yonedaEquiv (h₁ k _)).trans (Equiv.apply_symm_apply _ _))
  have hσ₂ : ∀ k, X.δ 2 (σ k) = (leg k).edge := fun k => (hσ k 2 two_ne_zero).trans
    ((congrArg SSet.yonedaEquiv (h₂ k _)).trans (Equiv.apply_symm_apply _ _))
  have hσ₀ : ∀ k k', X.δ 0 (σ k) = X.δ 0 (σ k') := fun k k' => by
    refine (stdSimplex.yonedaEquiv_δ_comp _ 0).symm.trans
      (Eq.trans ?_ (stdSimplex.yonedaEquiv_δ_comp _ 0))
    exact congrArg (G.app _) (join_chain_ext fun i => by fin_cases i <;> rfl)
  obtain ⟨k₀⟩ := ‹Nonempty K›
  let r : Edge (P.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (C := K) (0 : Fin 1)))) z :=
    Edge.mk (X.δ 0 (σ k₀))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) (σ k₀)).symm.trans
        ((congrArg (X.δ 0) (hσ₂ k₀)).trans (leg k₀).tgt_eq))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl (σ k₀)).symm.trans
        ((congrArg (X.δ 0) (hσ₁ k₀)).trans (e k₀).tgt_eq))
  exact ⟨HomotopyCategory.homMk r.toTruncated, fun k => (HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (σ k) (hσ₂ k) (hσ₀ k k₀) (hσ₁ k) :
      Edge.CompStruct (leg k) r (e k)).toTruncated).trans (he k)⟩

end Cone

/-- **Functors on which two endomorphisms act differently.** -/
theorem exists_map_endomorphism_ne {J : Type (u + 1)} [SmallCategory J] {X : SSet.{u + 1}}
    [Quasicategory X] (hX : SSet.IsCocomplete.{w} X) (hz : ∃ z, IsZeroVertex X z) {x : X _⦋0⦌}
    (hx : ¬ IsZeroVertex X x) {a : J} [∀ b, Small.{w} (a ⟶ b)] {s t : a ⟶ a} (hst : s ≠ t) :
    ∃ F : nerve J ⟶ X,
      HomotopyCategory.homMk ((nerve.edgeMk s).map F).toTruncated ≠
        HomotopyCategory.homMk ((nerve.edgeMk t).map F).toTruncated := by
  classical
  obtain ⟨F, rfl, hF⟩ := exists_isColimitOver (a := a)
    (fun s => hasColimitsOfShape_of_isCocomplete hX (small_nerve_below s)) x
  let top : J ⥤ BelowObject a := Stage.top (fun b : J => b = a) (identityArrows J)
  refine ⟨nerveMap top ≫ F, fun h => hx ?_⟩
  let Φ := nerveHoFunctor F
  have hΦ : (top ⋙ Φ).map s = (top ⋙ Φ).map t := by
    rw [comp_nerveHoFunctor]
    exact h
  -- the objects over `a`, and the sum that is the value there
  have ha : ¬ IsFurther a (top.obj a) := one_ne_zero (α := Fin 2)
  let y : ObjectProperty.FullSubcategory (IsFurther a) := ⟨⟨a, 0, fun _ => rfl⟩, rfl⟩
  let l : ∀ f : a ⟶ a, (ObjectProperty.ι (IsFurther a)).obj y ⟶ top.obj a :=
    fun f => ⟨f, Fin.zero_le _, fun h => absurd h ha⟩
  let k : (a ⟶ a) → KanExtension.Below.{u + 1, u + 1} (IsFurther a)
    ((ComposableArrows.mk₀ (top.obj a)).obj 0) := fun f => CostructuredArrow.mk (Y := y) (l f)
  have hk : k t ≠ k s := fun h => hst
    ((Category.id_comp s).symm.trans ((congrArg arrowOf h.symm).trans (Category.id_comp t)))
  have : Nonempty (KanExtension.Below.{u + 1, u + 1} (IsFurther a)
    ((ComposableArrows.mk₀ (top.obj a)).obj 0)) := ⟨k s⟩
  have hr := exists_nerveHoFunctor_map_comp eq_of_hom Limits.terminalIsTerminal (hF _ ha)
    (z := F.app _ (further a))
  rw [← comp_nerveHoFunctor] at hr
  -- the map from the sum that is the identity on the leg of `s` and zero on the others
  have := hasZeroObject_hoFunctor hz
  have : Limits.HasZeroMorphisms ((truncation 2).obj X).HomotopyCategory :=
    Limits.HasZeroObject.zeroMorphismsOfZeroObject (C := hoFunctor.obj X)
  obtain ⟨r, hr⟩ := hr fun k' => if h : k' = k s then eqToHom (by rw [h]; rfl) else 0
  have hl : ∀ f, Φ.map (l f ≫ 𝟙 _) = Φ.map (l (𝟙 a)) ≫ (top ⋙ Φ).map f := fun f =>
    (congrArg Φ.map (Stage.hom_ext ((Category.comp_id f).trans (Category.id_comp f).symm))).trans
      (Φ.map_comp _ _)
  have hs := (congrArg (· ≫ r) (hl s)).symm.trans ((hr (k s)).trans (dif_pos rfl))
  have ht := (congrArg (· ≫ r) (hl t)).symm.trans ((hr (k t)).trans (dif_neg hk))
  have h₀ : Limits.IsZero (Φ.obj y.obj) := (Limits.IsZero.iff_id_eq_zero _).2
    (hs.symm.trans ((congrArg (fun g => (Φ.map (l (𝟙 a)) ≫ g) ≫ r) hΦ).trans ht))
  obtain ⟨z, hz⟩ := hz
  exact isZeroVertex_of_iso ((isZero_hoObj hz).iso h₀) hz

end FurtherTheory
