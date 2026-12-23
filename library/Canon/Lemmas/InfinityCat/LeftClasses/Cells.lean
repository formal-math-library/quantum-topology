import Canon.Lemmas.InfinityCat.LeftClasses.Family
import Canon.Lemmas.InfinityCat.LeftClasses.Relative

/-!
# Morphisms into a colimit meet finitely many cells

Let a shape `L` be obtained from `A` by attaching a family of pieces `M j ⟶ N j`, and let `p` be
a diagram on `L` in a quasicategory with a zero object.  A morphism to the colimit of `p` out of
an object that meets coproducts finitely, and lifts along a map whenever everything that kills
the map kills it, comes from the colimit over every part of `L` that contains `A` and a suitable finite set of pieces.

The cocones that are zero on `A` are the families of relative cocones on the pieces, so their
universal one is a coproduct, and a morphism into it meets finitely many summands.

## Main results

* `InfinityCat.LeftClass.exists_finset_comp_cls_eq_zero_of_pieces`: finitely many pieces detect.
* `InfinityCat.LeftClass.exists_finset_lift_of_pieces`: the statement.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.LeftClass

open altSlice

variable {C : SSet.{u}} [Quasicategory C]
  [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory]

/-- The map to a pullback with given vertices. -/
theorem exists_pullback_vertex {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} (x : X _⦋0⦌)
    (y : Y _⦋0⦌) (h : f.app _ x = g.app _ y) :
    ∃ e : (pullback f g) _⦋0⦌, (pullback.fst f g).app _ e = x ∧ (pullback.snd f g).app _ e = y :=
  ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm x) (yonedaEquiv.symm y)
      (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h])),
    by rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply],
    by rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]⟩

/-- A vertex of a pullback is determined by its two images. -/
theorem pullback_vertex_ext {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {e e' : (pullback f g) _⦋0⦌}
    (h₁ : (pullback.fst f g).app _ e = (pullback.fst f g).app _ e')
    (h₂ : (pullback.snd f g).app _ e = (pullback.snd f g).app _ e') : e = e' :=
  yonedaEquiv.symm.injective (pullback.hom_ext
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h₁])
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h₂]))

variable {o : C _⦋0⦌} (ho : IsStronglyInitial o) (ho' : IsZero (hoObj o))

include ho ho' in
/-- A section of the slice under `i ≫ p` lifts to a section of the slice under `p`. -/
theorem exists_section_over {K L : SSet.{u}} (i : L ⟶ K) [Mono i] {p : K ⟶ C} {p' : L ⟶ C}
    (h : i ≫ p = p') {c : (altSlice p) _⦋0⦌} (hc : IsStronglyInitial c)
    {a : (altSlice p') _⦋0⦌} (ha : IsStronglyInitial a) (σ' : C ⟶ altSlice p')
    (hσ' : σ' ≫ forget p' = 𝟙 C) :
    ∃ σ : C ⟶ altSlice p, σ ≫ forget p = 𝟙 C ∧ σ ≫ restrictTo i h = σ' := by
  let r := restrictTo i h
  have hr : leftFibrations r := leftFibrations_restrictTo i h
  obtain ⟨t, ht, -⟩ := exists_cls_eq (leftFibrations_forget p) hc (z := o) 0
  have hrt : (forget p').app _ (r.app _ t) = o :=
    (app_map r (restrictTo_forget i h) t).trans ht
  have hσo : (forget p').app _ (σ'.app _ o) = o := congrArg (fun ψ : C ⟶ C => ψ.app _ o) hσ'
  obtain ⟨d, -⟩ := exists_edge_of_cls_eq (leftFibrations_forget p') ha hrt hσo
    (ho'.eq_of_tgt _ _)
  obtain ⟨t', ht', -, -⟩ := exists_edge_from hr (t := t) rfl d
  let P := pullback σ' r
  obtain ⟨e, he, -⟩ := exists_pullback_vertex (f := σ') (g := r) o t' ht'.symm
  obtain ⟨s, hs, -⟩ := exists_section (π := pullback.fst σ' r)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback σ' r).flip hr) ho he
  refine ⟨s ≫ pullback.snd _ _, ?_, ?_⟩
  · calc (s ≫ pullback.snd σ' r) ≫ forget p
        = s ≫ (pullback.snd σ' r ≫ r) ≫ forget p' := by
          rw [Category.assoc, Category.assoc, restrictTo_forget]
      _ = 𝟙 C := by rw [← pullback.condition, Category.assoc, hσ', Category.comp_id, hs]
  · rw [Category.assoc, ← pullback.condition, reassoc_of% hs]

include ho ho' in
/-- The component at a piece inside `L₁` of a relative cocone with the zero section on `L₁` has
class zero. -/
theorem cls_piece_eq_zero {A L L₁ : SSet.{u}} {J : Type u} {M N : J → SSet.{u}}
    {l : ∀ j, M j ⟶ N j} [∀ j, Mono (l j)] {t : ∐ M ⟶ A} {r : A ⟶ L} {b : ∐ N ⟶ L}
    (sq : IsPushout t (Limits.Sigma.map l) r b) (p : L ⟶ C) (σ' : C ⟶ altSlice (r ≫ p))
    (i : A ⟶ L₁) (k : L₁ ⟶ L) (hik' : i ≫ k ≫ p = r ≫ p) {j₀ : J} (x : N j₀ ⟶ L₁)
    (hlx : l j₀ ≫ x = (Limits.Sigma.ι M j₀ ≫ t) ≫ i)
    (hxp : x ≫ k ≫ p = (Limits.Sigma.ι N j₀ ≫ b) ≫ p)
    (σ₁ : C ⟶ altSlice (k ≫ p))
    (hσ₁' : σ₁ ≫ restrictTo i hik' = σ')
    (hx : x ≫ k = Limits.Sigma.ι N j₀ ≫ b)
    {q : (relativeCocones.piece sq p σ' j₀) _⦋0⦌} (hq : IsStronglyInitial q) (z : C _⦋0⦌)
    (e : (relativeCocones r (rfl : r ≫ p = _) σ') _⦋0⦌)
    (he₁ : (relativeCocones.proj r rfl σ').app _ e = z) (τ' : (altSlice p) _⦋0⦌)
    (hτ' : (restrictTo k (rfl : k ≫ p = _)).app _ τ' = σ₁.app _ z)
    (he₂ : (relativeCocones.cocone r rfl σ').app _ e = τ') :
    cls hq ((app_map (relativeCocones.toPiece sq p σ' j₀)
      (relativeCocones.toPiece_proj sq p σ' j₀) e).trans he₁) = 0 := by
  let sj : C ⟶ relativeCocones.piece sq p σ' j₀ := pullback.lift (𝟙 C) (σ₁ ≫ restrictTo x hxp)
    ((Category.id_comp _).trans (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (σ₁ ≫ ·) ((restrictTo_comp _ _ _ _).trans ((restrictTo_congr hlx _).trans
        (restrictTo_comp i (Limits.Sigma.ι M j₀ ≫ t) hik' rfl).symm))).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hσ₁'))))))
  have hsj : sj ≫ relativeCocones.proj _ _ _ = 𝟙 C := pullback.lift_fst _ _ _
  have heq : (relativeCocones.toPiece sq p σ' j₀).app _ e = sj.app _ z := by
    refine pullback_vertex_ext ?_ ?_
    · refine ((app_map _ (relativeCocones.toPiece_proj sq p σ' j₀) e).trans he₁).trans ?_
      exact (congrArg (fun ψ : C ⟶ C => ψ.app _ z) hsj).symm
    · refine (congrArg (fun ψ : relativeCocones r (rfl : r ≫ p = _) σ' ⟶
          altSlice ((Limits.Sigma.ι N j₀ ≫ b) ≫ p) => ψ.app _ e)
          (relativeCocones.toPiece_cocone sq p σ' j₀)).trans
        (Eq.trans ?_ (congrArg (fun ψ : C ⟶ altSlice ((Limits.Sigma.ι N j₀ ≫ b) ≫ p) => ψ.app _ z)
          (pullback.lift_snd _ _ _ : sj ≫ relativeCocones.cocone _ _ _ = _)).symm)
      refine (congrArg ((restrictTo (Limits.Sigma.ι N j₀ ≫ b) rfl).app _) he₂).trans
        (Eq.trans ?_ (congrArg ((restrictTo x hxp).app _) hτ'))
      exact (congrArg (fun ψ : altSlice p ⟶ altSlice ((Limits.Sigma.ι N j₀ ≫ b) ≫ p) => ψ.app _ τ')
        ((restrictTo_comp k x rfl hxp).trans (restrictTo_congr hx _))).symm
  have h := cls_section relativeCocones.leftFibrations_proj hq sj hsj ho ho' z
    (congrArg (fun ψ : C ⟶ C => ψ.app _ z) hsj)
  generalize_proofs at h ⊢
  revert h
  rename_i ht
  revert ht
  rw [heq]
  intro ht h
  exact h

include ho in
/-- For a shape obtained from `A` by attaching pieces, finitely many of the pieces detect whether
a relative cocone kills a morphism to the colimit. -/
theorem exists_finset_comp_cls_eq_zero_of_pieces {A L : SSet.{u}} {J : Type u} [Small.{w} J]
    [Limits.HasColimitsOfShape (Discrete J) ((truncation 2).obj C).HomotopyCategory]
    (hpush : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ C,
      ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c)
    {M N : J → SSet.{u}} (l : ∀ j, M j ⟶ N j) [∀ j, Mono (l j)]
    (hM : ∀ j (q : M j ⟶ C), ∃ c : (altSlice q) _⦋0⦌, IsStronglyInitial c)
    (hN : ∀ j (q : N j ⟶ C), ∃ c : (altSlice q) _⦋0⦌, IsStronglyInitial c)
    {t : ∐ M ⟶ A} {r : A ⟶ L} [Mono r] {b : ∐ N ⟶ L}
    (sq : IsPushout t (Limits.Sigma.map l) r b) (p : L ⟶ C)
    {c : (altSlice p) _⦋0⦌} (hc : IsStronglyInitial c)
    (σ' : C ⟶ altSlice (r ≫ p)) (hσ' : σ' ≫ forget (r ≫ p) = 𝟙 C)
    {X : ((truncation 2).obj C).HomotopyCategory} (hX : MeetsFinitely.{w} X)
    (α : X ⟶ hoObj ((forget p).app _ c)) :
    ∃ s : Finset J, ∀ (z : C _⦋0⦌) (e : (relativeCocones r (rfl : r ≫ p = _) σ') _⦋0⦌)
      (he : (relativeCocones.proj r rfl σ').app _ e = z),
      (∀ j ∈ s, ∀ (q : (relativeCocones.piece sq p σ' j) _⦋0⦌) (hq : IsStronglyInitial q),
        cls hq ((app_map (relativeCocones.toPiece sq p σ' j)
          (relativeCocones.toPiece_proj sq p σ' j) e).trans he) = 0) →
      α ≫ cls hc ((app_map (relativeCocones.cocone r rfl σ')
        (relativeCocones.cocone_forget hσ') e).trans he) = 0 := by
  have hσM : ∀ j, (σ' ≫ restrictTo (Limits.Sigma.ι M j ≫ t) rfl) ≫
      forget ((Limits.Sigma.ι M j ≫ t) ≫ r ≫ p) = 𝟙 C := fun j => by
    rw [Category.assoc, restrictTo_forget, hσ']
  have hq' : ∀ j, ∃ q : (relativeCocones.piece sq p σ' j) _⦋0⦌, IsStronglyInitial q := fun j => by
    obtain ⟨b', hb'⟩ := hM j ((Limits.Sigma.ι M j ≫ t) ≫ r ≫ p)
    obtain ⟨d', hd'⟩ := hN j ((Limits.Sigma.ι N j ≫ b) ≫ p)
    exact relativeCocones.exists_isStronglyInitial hpush ho (hσM j) hb' hd'
  choose q hq using hq'
  obtain ⟨s, hs⟩ := exists_finset_comp_cls_eq_zero (leftFibrations_forget p)
    (relativeCocones.leftFibrations_proj (r := r) (h := (rfl : r ≫ p = _)) (σ := σ')) hc
    (relativeCocones.cocone r rfl σ') (relativeCocones.cocone_forget hσ')
    (fun j => relativeCocones.leftFibrations_proj) hq (relativeCocones.toPiece sq p σ')
    (relativeCocones.toPiece_proj sq p σ') (relativeCocones.exists_glue_pieces sq p hσ')
    (relativeCocones.pieces_ext sq p hσ') hX α
  exact ⟨s, fun z e he h => hs z e he fun j hj => h j hj (q j) (hq j)⟩

include ho ho' in
/-- **Finitely many pieces.**  For a shape obtained from `A` by attaching pieces, a morphism to
the colimit lifts to the colimit over each part containing `A` and the pieces of a finite set. -/
theorem exists_finset_lift_of_pieces {A L : SSet.{u}} {J : Type u} [Small.{w} J]
    [Limits.HasColimitsOfShape (Discrete J) ((truncation 2).obj C).HomotopyCategory]
    (hpush : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ C,
      ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c)
    {M N : J → SSet.{u}} (l : ∀ j, M j ⟶ N j) [∀ j, Mono (l j)]
    (hM : ∀ j (q : M j ⟶ C), ∃ c : (altSlice q) _⦋0⦌, IsStronglyInitial c)
    (hN : ∀ j (q : N j ⟶ C), ∃ c : (altSlice q) _⦋0⦌, IsStronglyInitial c)
    {t : ∐ M ⟶ A} {r : A ⟶ L} [Mono r] {b : ∐ N ⟶ L}
    (sq : IsPushout t (Limits.Sigma.map l) r b) (p : L ⟶ C)
    {c : (altSlice p) _⦋0⦌} (hc : IsStronglyInitial c)
    {a : (altSlice (r ≫ p)) _⦋0⦌} (ha : IsStronglyInitial a)
    {X : ((truncation 2).obj C).HomotopyCategory} (hX : MeetsFinitely.{w} X) (hX' : LiftsAlong X)
    (α : X ⟶ hoObj ((forget p).app _ c)) :
    ∃ s : Finset J, ∀ (L₁ : SSet.{u}) (i : A ⟶ L₁) (k : L₁ ⟶ L), Mono k → i ≫ k = r →
      (∀ j ∈ s, ∃ x : N j ⟶ L₁, x ≫ k = Limits.Sigma.ι N j ≫ b) →
        ∀ (c₁ : (altSlice (k ≫ p)) _⦋0⦌) (hc₁ : IsStronglyInitial c₁),
          ∃ β : X ⟶ hoObj ((forget (k ≫ p)).app _ c₁),
            β ≫ cls hc₁ (app_map (restrictTo k rfl) (restrictTo_forget k rfl) c) = α := by
  obtain ⟨t₀, ht₀, -⟩ := exists_cls_eq (leftFibrations_forget (r ≫ p)) ha (z := o) 0
  obtain ⟨σ', hσ', -⟩ := exists_section (leftFibrations_forget (r ≫ p)) ho ht₀
  obtain ⟨s, hs⟩ := exists_finset_comp_cls_eq_zero_of_pieces ho hpush l hM hN sq p hc σ' hσ' hX α
  refine ⟨s, fun L₁ i k hk hik hlift c₁ hc₁ => ?_⟩
  have : Mono k := hk
  have : Mono (i ≫ k) := hik.symm ▸ inferInstance
  have : Mono i := mono_of_mono i k
  refine hX' _ _ _ α fun Z f hf => ?_
  obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
  have hik' : i ≫ k ≫ p = r ≫ p := by rw [reassoc_of% hik]
  obtain ⟨σ₁, hσ₁, hσ₁'⟩ := exists_section_over ho ho' i hik' hc₁ ha σ' hσ'
  obtain ⟨τ, hτ, hcls⟩ := exists_cls_eq (leftFibrations_forget p) hc f
  let rk := restrictTo k (rfl : k ≫ p = _)
  have hkτ : (forget (k ≫ p)).app _ (rk.app _ τ) = z :=
    (app_map rk (restrictTo_forget k rfl) τ).trans hτ
  have hσz : (forget (k ≫ p)).app _ (σ₁.app _ z) = z := congrArg (fun ψ : C ⟶ C => ψ.app _ z) hσ₁
  obtain ⟨d, hd⟩ := exists_edge_of_cls_eq (leftFibrations_forget (k ≫ p)) hc₁ hkτ hσz
    (((cls_map (leftFibrations_forget _) hc hc₁ rk (restrictTo_forget k rfl) hτ
        (app_map rk (restrictTo_forget k rfl) c) hkτ).trans
          ((congrArg (_ ≫ ·) hcls).trans hf)).trans
      (cls_section (leftFibrations_forget _) hc₁ σ₁ hσ₁ ho ho' z hσz).symm)
  obtain ⟨τ', hτ', d', hd'⟩ := exists_edge_from (leftFibrations_restrictTo k rfl) (t := τ) rfl d
  have hτ'z : (forget p).app _ τ' = z :=
    (app_map rk (restrictTo_forget k rfl) τ').symm.trans
      ((congrArg ((forget (k ≫ p)).app _) hτ').trans hσz)
  have hcls' : cls hc hτ'z = f := by
    rw [← hcls]
    refine (cls_eq_of_edge (leftFibrations_forget p) hc hτ hτ'z d' ?_).symm
    rw [← hd, ← hd']
    exact (congrArg (fun ψ : altSlice p ⟶ C => ψ.app _ d'.edge) (restrictTo_forget k rfl)).symm
  have hRτ : σ'.app _ z = (restrictTo r (rfl : r ≫ p = _)).app _ τ' := by
    have h := congrArg (fun ψ : C ⟶ altSlice (r ≫ p) => ψ.app _ z) hσ₁'
    refine h.symm.trans ((congrArg ((restrictTo i hik').app _) hτ').symm.trans ?_)
    exact congrArg (fun ψ : altSlice p ⟶ altSlice (r ≫ p) => ψ.app _ τ')
      ((restrictTo_comp k i rfl hik').trans (restrictTo_congr hik _))
  obtain ⟨e, he₁, he₂⟩ := exists_pullback_vertex (f := σ') (g := restrictTo r rfl) z τ' hRτ
  have h := hs z e he₁ fun j hj q hq => ?_
  · subst he₂
    rw [← hcls']
    exact h
  obtain ⟨x, hx⟩ := hlift j hj
  have hlx : l j ≫ x = (Limits.Sigma.ι M j ≫ t) ≫ i := by
    rw [← cancel_mono k, Category.assoc, hx, Category.assoc, hik, relativeCocones.piece_comm sq j]
  have hxp : x ≫ k ≫ p = (Limits.Sigma.ι N j ≫ b) ≫ p := by rw [← Category.assoc, hx]
  exact cls_piece_eq_zero ho ho' sq p σ' i k hik' x hlx hxp σ₁ hσ₁' hx hq z e he₁ τ'
    hτ' he₂

end InfinityCat.LeftClass
