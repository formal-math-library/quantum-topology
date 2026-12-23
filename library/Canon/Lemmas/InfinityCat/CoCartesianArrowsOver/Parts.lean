import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Basic
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.SatakeTheory.Tori.Orbit.TransportAlong
import Canon.Lemmas.SatakeTheory.Tori.Orbit.TransportComp
import Canon.Lemmas.SatakeTheory.Tori.Scalars.FullTransports

/-!
# Transport between parts of a family

Let `r` be a family over a category, and `E` and `E'` its parts over the values of two functors.  A
transformation between the functors gives a functor from `E` to `E'` that keeps coCartesian edges:
transport along it.  The coCartesian edges over the transformation start in `E` and end in `E'`.

See more: Lurie, *Higher topos theory*, Section 2.4.1 and Corollary 3.2.2.13.

## Main results

* `InfinityCat.coCartesianArrowsOver.isTransportOf`: the coCartesian edges over a transformation
  are a transport along it.
* `InfinityCat.exists_transport_of_parts`: transport between parts of a family.
* `InfinityCat.coCartesianArrowsOver.exists_ends_of_parts`: it leads from the starts of the
  coCartesian edges to their ends.
* `InfinityCat.coCartesianArrowsOver.exists_section_of_parts`: given functors to the starts and the
  ends of the coCartesian edges are transport along the transformation.
* `InfinityCat.areNaturallyEquivalentOver_of_transports`: transports along equal composites agree.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SatakeTheory

namespace InfinityCat

namespace coCartesianArrowsOver

variable {D O : Type u} [Category.{0} D] [Category.{0} O] {F G : D ⥤ O} {α : F ⟶ G} {A X : SSet.{u}}
  {q : X ⟶ nerve O} {g : nerve D ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve O)}
  (hg : MonoidalClosed.uncurry g = lift (snd _ _) (fst _ _) ≫ nerveHomotopy α)

include hg

/-- The coCartesian edges over a transformation are a transport along it. -/
theorem isTransportOf : IsTransportOf q α (proj q g) (start q g) (finish q g) := by
  have hβ : ∀ i : Fin 2, lift (𝟙 (coCartesianArrowsOver q g))
      (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ (β_ _ Δ[1]).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) := fun i =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hend : ∀ i : Fin 2, lift (𝟙 (coCartesianArrowsOver q g))
      (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ (β_ _ Δ[1]).hom ≫
        MonoidalClosed.uncurry (arrow q g) = arrow q g ≫ arrowEnd X i :=
    fun i => by rw [reassoc_of% hβ i, lift_const_uncurry]
  refine ⟨(β_ _ Δ[1]).hom ≫ MonoidalClosed.uncurry (arrow q g), ?_, hend 0, hend 1, fun k => ?_⟩
  · rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, arrow_map,
      MonoidalClosed.uncurry_natural_left, hg]
    simp only [← Category.assoc]
    congr 1
  · rw [lift_braiding_hom_assoc, ← ihomEdge_app]
    exact isCoCartesianEdge_arrow k

/-- Every map over the values of the first functor starts a family of coCartesian edges over the
transformation. -/
theorem exists_family_of_start (hq : IsCoCartesianFibration q) (t : A ⟶ nerve D) (a : A ⟶ X)
    (ha : a ≫ q = t ≫ nerveMap F) :
    ∃ v : A ⟶ coCartesianArrowsOver q g, v ≫ proj q g = t ∧ v ≫ start q g = a := by
  have h₀ : g ≫ arrowEnd (nerve O) 0 = nerveMap F := by
    rw [← lift_const_uncurry, hg, ← ι₀_nerveHomotopy α, ← Category.assoc]
    congr 1
  let σ : ((⊥ : A.Subcomplex) : SSet.{u}) ⟶ coCartesianArrowsOver q g :=
    { app := fun _ => ↾fun x => x.2.elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim }
  obtain ⟨v, -, hv, hv'⟩ := exists_extension hq (⊥ : A.Subcomplex).ι σ t a
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
    (by rw [h₀, ha]) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
  exact ⟨v, hv, hv'⟩

end coCartesianArrowsOver

section Parts

variable {D D' O : Type u} [Category.{0} D] [Category.{0} D'] [Category.{0} O] {E E' R : SSet.{u}}
  {q : E ⟶ nerve D} {q' : E' ⟶ nerve D'} {r : R ⟶ nerve O} {S : D ⥤ O} {S' : D' ⥤ O} {j : E ⟶ R}
  {j' : E' ⟶ R} (hr : IsCoCartesianFibration r) (sq : IsPullback j q r (nerveMap S))
  (sq' : IsPullback j' q' r (nerveMap S')) {Φ : D ⥤ D'}

include hr sq sq'

/-- **Transport between parts of a family.**  If `E` and `E'` are the parts of a family over the
values of two functors, transport along a transformation leads from `E` to `E'` and keeps
coCartesian edges. -/
theorem exists_transport_of_parts (τ : S ⟶ Φ ⋙ S') :
    ∃ t : E ⟶ E', t ≫ q' = q ≫ nerveMap Φ ∧
      (∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (t.app _ e)) ∧
        IsTransportOf r τ q j (t ≫ j') := by
  obtain ⟨y, hy⟩ := exists_isTransportOf hr τ j q sq.w
  have hy' : y ≫ r = (q ≫ nerveMap Φ) ≫ nerveMap S' := hy.comp_eq
  refine ⟨sq'.lift y (q ≫ nerveMap Φ) hy', sq'.lift_snd _ _ _, fun e he => .of_isPullback sq' ?_,
    by rwa [sq'.lift_fst]⟩
  rw [← NatTrans.comp_app_apply, sq'.lift_fst]
  obtain ⟨H, -, hH, rfl, hc⟩ := hy
  refine isCoCartesianEdge_app_end hr.1 H e ?_ hc
  rw [hH]
  exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hr sq e).2 he

namespace coCartesianArrowsOver

variable {τ : S ⟶ Φ ⋙ S'} {g : nerve D ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve O)}
  (hg : MonoidalClosed.uncurry g = lift (snd _ _) (fst _ _) ≫ nerveHomotopy τ)

include hg

/-- If `t` is transport between the parts `E` and `E'` of a family along a transformation, then the
coCartesian edges over the transformation start in `E` and end at the values of `t` in `E'`. -/
theorem exists_ends_of_parts {t : E ⟶ E'} (ht : t ≫ q' = q ≫ nerveMap Φ)
    (htt : IsTransportOf r τ q j (t ≫ j')) :
    ∃ (a : coCartesianArrowsOver r g ⟶ E) (b : coCartesianArrowsOver r g ⟶ E'),
      a ≫ j = start r g ∧ b ≫ j' = finish r g ∧ AreNaturallyEquivalentOver q' (a ≫ t) b := by
  have := hr.1
  have hT := isTransportOf (q := r) hg
  have hb : finish r g ≫ r = (proj r g ≫ nerveMap Φ) ≫ nerveMap S' := hT.comp_eq
  refine ⟨sq.lift _ _ hT.start_comp_eq, sq'.lift _ _ hb, sq.lift_fst _ _ _, sq'.lift_fst _ _ _, ?_⟩
  have h := htt.comp_left (sq.lift _ _ hT.start_comp_eq)
  rw [sq.lift_fst, sq.lift_snd] at h
  refine (h.equivalent hr hT (CatTransfer.areNaturallyEquivalentOver_rfl _)).baseChangeOver sq' hr
    (i := 𝟙 _) ?_ ?_ ?_
  · rw [Category.id_comp, Category.assoc]
  · rw [Category.id_comp, sq'.lift_fst]
  · rw [sq'.lift_snd, Category.assoc, ht, ← Category.assoc, sq.lift_snd]

/-- Let `E` and `E'` be the parts of a family over the values of two injective functors.  If the
coCartesian edges over a transformation start in `E` by `a` and end in `E'` by `z`, then `a` has a
section `v`, and `v ≫ z` is transport along the transformation. -/
theorem exists_section_of_parts [Mono (nerveMap S)] [Mono (nerveMap S')]
    {a : coCartesianArrowsOver r g ⟶ E} {z : coCartesianArrowsOver r g ⟶ E'}
    (ha : a ≫ j = start r g) (hz : z ≫ j' = finish r g) :
    ∃ v : E ⟶ coCartesianArrowsOver r g, v ≫ a = 𝟙 E ∧ (v ≫ z) ≫ q' = q ≫ nerveMap Φ ∧
      IsTransportOf r τ q j ((v ≫ z) ≫ j') := by
  have hT := isTransportOf (q := r) hg
  obtain ⟨v, hv, hv'⟩ := exists_family_of_start hg hr q j sq.w
  have hz' : z ≫ q' = proj r g ≫ nerveMap Φ := by
    have := hT.comp_eq
    rw [← hz, Category.assoc, sq'.w] at this
    exact (cancel_mono (nerveMap S')).1 ((Category.assoc _ _ _).trans this)
  have ha' : a ≫ q = proj r g := by
    rw [← cancel_mono (nerveMap S), Category.assoc, ← sq.w, ← Category.assoc, ha,
      hT.start_comp_eq]
  refine ⟨v, sq.hom_ext ?_ ?_, ?_, ?_⟩
  · rw [Category.assoc, ha, hv', Category.id_comp]
  · rw [Category.assoc, ha', hv, Category.id_comp]
  · rw [Category.assoc, hz', ← Category.assoc, hv]
  · have := hT.comp_left v
    rwa [hv, hv', ← hz, ← Category.assoc] at this

end coCartesianArrowsOver

end Parts

/-- **Transports that agree.**  Let `n₀` and `n₁` be two copies of a family `N` in a family that
transport along `ν` identifies.  Maps `g` and `g'` from parts of the family to `N` are transports
along `α` and `α'`.  Then transport along `τ` leads from `g` to `g'`, if the composites of the
transformations are equal. -/
theorem areNaturallyEquivalentOver_of_transports {D D' C O : Type u} [Category.{0} D]
    [Category.{0} D'] [Category.{0} C] [Category.{0} O] {E E' N R : SSet.{u}} {q : E ⟶ nerve D}
    {q' : E' ⟶ nerve D'} {p : N ⟶ nerve C} {r : R ⟶ nerve O} {S : D ⥤ O} {S' : D' ⥤ O}
    {S₀ S₁ : C ⥤ O} {j : E ⟶ R} {j' : E' ⟶ R} {n₀ n₁ : N ⟶ R} (hr : IsCoCartesianFibration r)
    (sq : IsPullback n₁ p r (nerveMap S₁)) {Φ : D ⥤ D'} {K : D ⥤ C} {K' : D' ⥤ C}
    (hK : Φ ⋙ K' = K) {α : S ⟶ K ⋙ S₀} {α' : S' ⟶ K' ⋙ S₁} {ν : S₀ ⟶ S₁} {τ : S ⟶ Φ ⋙ S'}
    (h : nerveHomotopy (α ≫ Functor.whiskerLeft K ν) = nerveHomotopy (τ ≫ Functor.whiskerLeft Φ α'))
    (hν : IsTransportOf r ν p n₀ n₁) {g : E ⟶ N} (hg : g ≫ p = q ≫ nerveMap K)
    (hα : IsTransportOf r α q j (g ≫ n₀)) {g' : E' ⟶ N} (hg' : g' ≫ p = q' ≫ nerveMap K')
    (hα' : IsTransportOf r α' q' j' (g' ≫ n₁)) {t : E ⟶ E'} (ht : t ≫ q' = q ≫ nerveMap Φ)
    (hτ : IsTransportOf r τ q j (t ≫ j')) : AreNaturallyEquivalentOver p (t ≫ g') g := by
  have := hr.1
  have h₁ := hν.comp_left g
  rw [hg] at h₁
  have h₂ := hα'.comp_left t
  rw [ht] at h₂
  obtain ⟨H, hH, h₃⟩ := hα.comp hr.1 h₁.whiskerLeft
  have h₄ : IsTransportOf r (τ ≫ Functor.whiskerLeft Φ α') q j (g ≫ n₁) := ⟨H, h ▸ hH, h₃⟩
  refine ((hτ.comp hr.1 h₂.whiskerLeft).equivalent hr h₄
    (CatTransfer.areNaturallyEquivalentOver_rfl _)).baseChangeOver sq hr (i := 𝟙 _) ?_ ?_ ?_
  · rw [Category.id_comp, Category.assoc]
  · rw [Category.id_comp]
  · rw [hg, ← hK, Category.assoc, hg', ← Category.assoc, ht, Category.assoc]
    rfl

end InfinityCat
