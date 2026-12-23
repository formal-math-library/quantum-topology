import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Coherent transformations out of levelwise weakly equivalent diagrams

Into a diagram of Kan complexes, coherent families extend along a levelwise monomorphism of
sources that is a levelwise weak homotopy equivalence, with any subobject of parameters where
they are already given: chain by chain, because a monomorphism that is a weak homotopy
equivalence stays one after a pushout-product with any monomorphism.

## Main results

* `HigherFusion.CoherentFamily.exists_extension_of_isWeakEquivalence`
* `HigherFusion.exists_extension_of_isWeakEquivalence`: maps into a Kan complex extend.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat Limits

universe u

namespace HigherFusion

/-- A map into a Kan complex extends along a monomorphism that is a weak homotopy equivalence. -/
theorem exists_extension_of_isWeakEquivalence {A B Y : SSet.{u}} (i : A ⟶ B) [Mono i]
    (hi : IsWeakEquivalence i) [SSet.KanComplex Y] (a : A ⟶ Y) :
    ∃ v : B ⟶ Y, i ≫ v = a := by
  obtain ⟨c, hc⟩ := (hi Y).2 (HomotopyClass.mk a)
  obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq (f := i ≫ g) (g := a) hc
  obtain ⟨G, -, hG, -⟩ := exists_lift_cylinder_of_mono i (p := terminal.from Y)
    (terminal.from _) H.h 0 g (terminal.hom_ext _ _) (terminal.hom_ext _ _) H.h₀.symm
  exact ⟨SSet.ι₁ ≫ G, by rw [← SSet.ι₁_comp_assoc, hG, H.h₁]⟩

/-- The inclusion of the image of a monomorphism that is a weak homotopy equivalence is one. -/
theorem isWeakEquivalence_range_ι {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (hi : IsWeakEquivalence i) : IsWeakEquivalence (SSet.Subcomplex.range i).ι := by
  have : IsIso (SSet.Subcomplex.toRange i) := inferInstance
  refine (isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange i)).of_comp_left ?_
  rwa [SSet.Subcomplex.toRange_ι]

section Three

variable {A B T K Y : SSet.{u}} {i : A ⟶ B} {S : T.Subcomplex} {L : K.Subcomplex}

/-- Maps into a Kan complex given on the three parts of a triple product, agreeing where two
parts meet, extend to the product when the map of the
first factor is a weak homotopy equivalence. -/
theorem exists_extension_of_three_of_isWeakEquivalence [Mono i] [SSet.KanComplex Y]
    (hi₀ : IsWeakEquivalence i)
    (a : A ⊗ T ⊗ K ⟶ Y) (b : B ⊗ (S : SSet.{u}) ⊗ K ⟶ Y) (c : B ⊗ T ⊗ (L : SSet.{u}) ⟶ Y)
    (hab : ∀ n (x : A.obj n) (s : (S : SSet.{u}).obj n) (κ : K.obj n),
      a.app n (x, (s.1, κ)) = b.app n (i.app n x, (s, κ)))
    (hac : ∀ n (x : A.obj n) (t : T.obj n) (l : (L : SSet.{u}).obj n),
      a.app n (x, (t, l.1)) = c.app n (i.app n x, (t, l)))
    (hbc : ∀ n (y : B.obj n) (s : (S : SSet.{u}).obj n) (l : (L : SSet.{u}).obj n),
      b.app n (y, (s, l.1)) = c.app n (y, (s.1, l))) :
    ∃ v : B ⊗ T ⊗ K ⟶ Y, i ▷ _ ≫ v = a ∧ B ◁ (S.ι ▷ K) ≫ v = b ∧ B ◁ (T ◁ L.ι) ≫ v = c := by
  classical
  have hi : ∀ n, Function.Injective (i.app n) := fun n =>
    (CategoryTheory.mono_iff_injective _).1 inferInstance
  let val : ∀ n, ((threeParts i S L : SSet.{u})).obj n → Y.obj n := fun n w =>
    if hs : w.1.2.1 ∈ S.obj n then b.app n (w.1.1, (⟨_, hs⟩, w.1.2.2))
    else if hl : w.1.2.2 ∈ L.obj n then c.app n (w.1.1, (w.1.2.1, ⟨_, hl⟩))
    else a.app n ((((mem_threeParts_iff w.1).1 w.2).resolve_left hs).resolve_left hl |>.choose,
      (w.1.2.1, w.1.2.2))
  have valS : ∀ n (w : ((threeParts i S L : SSet.{u})).obj n) (hs : w.1.2.1 ∈ S.obj n),
      val n w = b.app n (w.1.1, (⟨_, hs⟩, w.1.2.2)) := fun n w hs => dif_pos hs
  have valL : ∀ n (w : ((threeParts i S L : SSet.{u})).obj n) (hl : w.1.2.2 ∈ L.obj n),
      val n w = c.app n (w.1.1, (w.1.2.1, ⟨_, hl⟩)) := fun n w hl => by
    by_cases hs : w.1.2.1 ∈ S.obj n
    · exact (valS n w hs).trans (hbc n w.1.1 ⟨_, hs⟩ ⟨_, hl⟩)
    · exact (dif_neg hs).trans (dif_pos hl)
  have valA : ∀ n (w : ((threeParts i S L : SSet.{u})).obj n) (x : A.obj n),
      i.app n x = w.1.1 → val n w = a.app n (x, (w.1.2.1, w.1.2.2)) := fun n w x hx => by
    by_cases hs : w.1.2.1 ∈ S.obj n
    · rw [valS n w hs, ← hx]
      exact (hab n x ⟨_, hs⟩ _).symm
    by_cases hl : w.1.2.2 ∈ L.obj n
    · rw [valL n w hl, ← hx]
      exact (hac n x _ ⟨_, hl⟩).symm
    refine (dif_neg hs).trans ((dif_neg hl).trans ?_)
    have := ((((mem_threeParts_iff w.1).1 w.2).resolve_left hs).resolve_left hl).choose_spec
    exact congrArg (fun x' => a.app n (x', (w.1.2.1, w.1.2.2))) (hi n (this.trans hx.symm))
  let glue : (threeParts i S L : SSet.{u}) ⟶ Y :=
    { app := fun n => ↾(val n)
      naturality := fun n n' f => by
        refine ConcreteCategory.hom_ext _ _ fun w => ?_
        change val n' ((threeParts i S L : SSet.{u}).map f w) = Y.map f (val n w)
        rcases (mem_threeParts_iff w.1).1 w.2 with hs | hl | ⟨x, hx⟩
        · rw [valS n w hs]
          exact (valS n' _ (by exact S.map f hs)).trans
            (NatTrans.naturality_apply b f ((w.1.1, (⟨_, hs⟩, w.1.2.2)) :
              (B ⊗ (S : SSet.{u}) ⊗ K).obj n))
        · rw [valL n w hl]
          exact (valL n' _ (by exact L.map f hl)).trans
            (NatTrans.naturality_apply c f ((w.1.1, (w.1.2.1, ⟨_, hl⟩)) :
              (B ⊗ T ⊗ (L : SSet.{u})).obj n))
        · rw [valA n w x hx]
          refine (valA n' _ (A.map f x) ?_).trans
            (NatTrans.naturality_apply a f ((x, (w.1.2.1, w.1.2.2)) : (A ⊗ T ⊗ K).obj n))
          exact (NatTrans.naturality_apply i f x).trans (congrArg (B.map f) hx) }
  obtain ⟨v, hv⟩ := exists_extension_of_isWeakEquivalence (threeParts i S L).ι
    ((isWeakEquivalence_range_ι i hi₀).unionProd_ι (S.unionProd L)) glue
  have key : ∀ n (w : (B ⊗ T ⊗ K).obj n) (hw : w ∈ (threeParts i S L).obj n),
      v.app n w = val n ⟨w, hw⟩ := fun n w hw => congrArg (fun g => g.app n ⟨w, hw⟩) hv
  refine ⟨v, ?_, ?_, ?_⟩
  · ext n ⟨x, t, κ⟩
    exact (key n (i.app n x, (t, κ))
      ((mem_threeParts_iff _).2 (Or.inr (Or.inr ⟨x, rfl⟩)))).trans (valA n _ x rfl)
  · ext n ⟨y, s, κ⟩
    exact (key n (y, (s.1, κ)) ((mem_threeParts_iff _).2 (Or.inl s.2))).trans (valS n _ s.2)
  · ext n ⟨y, t, l⟩
    exact (key n (y, (t, l.1)) ((mem_threeParts_iff _).2 (Or.inr (Or.inl l.2)))).trans
      (valL n _ l.2)

end Three

open HigherCat.coherentExtension

variable {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}} {K : SSet.{u}} {L : K.Subcomplex}
  {α : F' ⟶ F} {φ : CoherentFamily F' G K} {ψ : CoherentFamily F G (L : SSet.{u})}

/-- Along a levelwise monomorphism of sources that is a levelwise weak equivalence, choices for
the chains of one length extend to those of the next length, whatever the subobject
of parameters. -/
theorem exists_next_of_isWeakEquivalence [∀ d, Mono (α.app d)]
    (hα : ∀ d, IsWeakEquivalence (α.app d))
    (hG : ∀ d, SSet.KanComplex (G.obj d)) (hφ : φ.IsCoherent) (hψ : ψ.IsCoherent)
    (hφψ : ψ.precomp α = φ.comap L.ι) {m : ℕ} {g : Choice F G K m} (hg : Extends L α φ ψ g)
    (hg' : ∀ θ, Compatible g g θ) :
    ∃ g' : Choice F G K (m + 1), Extends L α φ ψ g' ∧ (∀ θ, Compatible g' g' θ) ∧
      (∀ k, Compatible g g' (SimplexCategory.δ k)) ∧
      ∀ k, Compatible g' g (SimplexCategory.σ k) := by
  have ext : ∀ τ : ComposableArrows D (m + 1),
      ∃ v : F.obj τ.left ⊗ Δ[m + 1] ⊗ K ⟶ G.obj τ.right,
        (α.app τ.left ▷ _ ≫ F.obj τ.left ◁ (Δ[m + 1] ◁ 𝟙 K) ≫ v = φ (m + 1) τ) ∧
        ((𝟙 F : F ⟶ F).app τ.left ▷ _ ≫ F.obj τ.left ◁ (Δ[m + 1] ◁ L.ι) ≫ v = ψ (m + 1) τ) ∧
        (∀ k, F.obj τ.left ◁ (SSet.stdSimplex.map (SimplexCategory.δ k) ▷ K) ≫ v =
          push g τ (SimplexCategory.δ k)) ∧
        ((∃ k, restrict τ (collapse k) = τ) →
          ∃ k, restrict τ (collapse k) = τ ∧ v = forced g τ k) := fun τ => by
    by_cases hτ : ∃ k, restrict τ (collapse k) = τ
    · obtain ⟨k, hk⟩ := hτ
      exact ⟨forced g τ k, pull_forced α (𝟙 K) hφ hg.1 hk, pull_forced (𝟙 F) L.ι hψ hg.2 hk,
        forced_faces hg' hk, fun _ => ⟨k, hk, rfl⟩⟩
    · obtain ⟨b, hb⟩ := exists_boundary hg' τ
      have := hG τ.right
      have face : ∀ n (t : (∂Δ[m + 1] : SSet.{u}).obj n), ∃ (k : Fin (m + 2))
          (s : (Δ[m] : SSet.{u}).obj n),
          SSet.stdSimplex.objEquiv s ≫ SimplexCategory.δ k = SSet.stdSimplex.objEquiv t.1 ∧
            t.1 = (SSet.stdSimplex.map (SimplexCategory.δ k)).app n s := fun n t => by
        obtain ⟨k, θ, h⟩ := SimplexCategory.eq_comp_δ_of_not_surjective
          (SSet.stdSimplex.objEquiv t.1) t.2
        refine ⟨k, SSet.stdSimplex.objEquiv.symm θ, by rw [Equiv.apply_symm_apply]; exact h.symm,
          SSet.stdSimplex.objEquiv.injective ?_⟩
        rw [map_app_objEquiv, Equiv.apply_symm_apply]
        exact h
      obtain ⟨v, h₁, h₂, h₃⟩ := exists_extension_of_three_of_isWeakEquivalence (i := α.app τ.left)
        (S := (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex)) (hα τ.left) (φ (m + 1) τ) b
        (ψ (m + 1) τ)
        (fun n x t κ => by
          obtain ⟨k, s, hs, ht⟩ := face n t
          rw [hb n _ t κ k s hs, ht]
          refine Eq.trans ?_ (congrArg (fun y => (push g τ (SimplexCategory.δ k)).app n y) rfl)
          refine (congrArg (fun f => f.app n (x, (s, κ)))
            (compatible_of_isCoherent hφ (SimplexCategory.δ k) τ)).trans ?_
          rw [← hg.1, push_pull]
          rfl)
        (fun n x t l => (congrArg (fun r : CoherentFamily F' G (L : SSet.{u}) =>
          (r (m + 1) τ).app n (x, (t, l))) hφψ).symm)
        (fun n x t l => by
          obtain ⟨k, s, hs, ht⟩ := face n t
          rw [hb n _ t l.1 k s hs, ht]
          refine Eq.trans ?_ (congrArg (fun f => f.app n (x, (s, l)))
            (compatible_of_isCoherent hψ (SimplexCategory.δ k) τ)).symm
          rw [← hg.2, push_pull]
          rfl)
      refine ⟨v, ?_, ?_, fun k => ?_, fun h => absurd h hτ⟩
      · rw [← h₁]
        rfl
      · rw [← h₃]
        rfl
      · ext n ⟨x, s, κ⟩
        have hmem : (SSet.stdSimplex.map (SimplexCategory.δ k)).app n s ∈
            (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj n := fun hsurj => by
          obtain ⟨i, hi⟩ := hsurj k
          exact Fin.succAbove_ne k _ hi
        refine (congrArg (fun f => f.app n (x, (⟨_, hmem⟩, κ))) h₂).trans ?_
        exact hb n x ⟨_, hmem⟩ κ k s rfl
  choose g' he₁ he₂ hδ hdeg using ext
  have hσ := compatible_σ hg' hdeg
  refine ⟨g', ⟨funext he₁, funext he₂⟩, fun θ => ?_, fun k τ => hδ τ k, hσ⟩
  by_cases hθ : Function.Injective θ.toOrderHom
  · have := (SimplexCategory.mono_iff_injective (f := θ)).2 hθ
    exact SimplexCategory.eq_id_of_mono θ ▸ Compatible.refl _
  · obtain ⟨k, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hθ
    obtain ⟨l, θ'', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ' fun h => by
      simpa using Fintype.card_le_of_surjective _ h
    exact (hσ k).comp ((hg' θ'').comp fun τ => hδ τ l)

/-- Choices for the chains of length zero, along a levelwise monomorphism of sources that is a
levelwise weak equivalence. -/
theorem exists_zero_of_isWeakEquivalence [∀ d, Mono (α.app d)]
    (hα : ∀ d, IsWeakEquivalence (α.app d))
    (hG : ∀ d, SSet.KanComplex (G.obj d)) (hφψ : ψ.precomp α = φ.comap L.ι) :
    ∃ g : Choice F G K 0, Extends L α φ ψ g ∧ ∀ θ, Compatible g g θ := by
  have ext : ∀ τ : ComposableArrows D 0, ∃ v : F.obj τ.left ⊗ Δ[0] ⊗ K ⟶ G.obj τ.right,
      (α.app τ.left ▷ _ ≫ F.obj τ.left ◁ (Δ[0] ◁ 𝟙 K) ≫ v = φ 0 τ) ∧
        ((𝟙 F : F ⟶ F).app τ.left ▷ _ ≫ F.obj τ.left ◁ (Δ[0] ◁ L.ι) ≫ v = ψ 0 τ) := fun τ => by
    have := hG τ.right
    let b : F.obj τ.left ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ K ⟶ G.obj τ.right :=
      { app := fun n => ↾fun w => isEmptyElim w.2.1
        naturality := fun n n' f => ConcreteCategory.hom_ext _ _ fun w => isEmptyElim w.2.1 }
    obtain ⟨v, h₁, -, h₃⟩ := exists_extension_of_three_of_isWeakEquivalence (i := α.app τ.left)
      (S := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)) (hα τ.left) (φ 0 τ) b (ψ 0 τ)
      (fun n x s κ => isEmptyElim s)
      (fun n x t l => (congrArg (fun r : CoherentFamily F' G (L : SSet.{u}) =>
        (r 0 τ).app n (x, (t, l))) hφψ).symm)
      (fun n x s l => isEmptyElim s)
    exact ⟨v, by rw [← h₁]; rfl, by rw [← h₃]; rfl⟩
  choose g h₁ h₂ using ext
  exact ⟨g, ⟨funext h₁, funext h₂⟩, fun θ =>
    SimplexCategory.isTerminalZero.hom_ext θ (𝟙 _) ▸ Compatible.refl g⟩

open coherentExtension in
/-- A coherent family on a subdiagram of the source with all parameters and one on the whole source
with parameters in a subcomplex, agreeing where both are given, are restrictions of one coherent
family, when the inclusion of the subdiagram is a levelwise weak homotopy equivalence and the
values of the target are Kan complexes. -/
theorem CoherentFamily.exists_extension_of_isWeakEquivalence {D : Type} [SmallCategory D]
    {F F' G : D ⥤ SSet.{u}} {K : SSet.{u}} {α : F' ⟶ F} [∀ d, Mono (α.app d)] {L : K.Subcomplex}
    (hα : ∀ d, IsWeakEquivalence (α.app d)) (hG : ∀ d, SSet.KanComplex (G.obj d))
    {φ : CoherentFamily F' G K} (hφ : φ.IsCoherent)
    {ψ : CoherentFamily F G (L : SSet.{u})} (hψ : ψ.IsCoherent)
    (hφψ : ψ.precomp α = φ.comap L.ι) :
    ∃ χ : CoherentFamily F G K, χ.IsCoherent ∧ χ.precomp α = φ ∧ χ.comap L.ι = ψ := by
  let g : ∀ m, {g : Choice F G K m // Extends L α φ ψ g ∧ ∀ θ, Compatible g g θ} :=
    Nat.rec ⟨(exists_zero_of_isWeakEquivalence hα hG hφψ).choose,
      (exists_zero_of_isWeakEquivalence hα hG hφψ).choose_spec⟩ fun m g =>
      ⟨(exists_next_of_isWeakEquivalence hα hG hφ hψ hφψ g.2.1 g.2.2).choose,
        (exists_next_of_isWeakEquivalence hα hG hφ hψ hφψ g.2.1 g.2.2).choose_spec.1,
        (exists_next_of_isWeakEquivalence hα hG hφ hψ hφψ g.2.1 g.2.2).choose_spec.2.1⟩
  refine ⟨fun m => (g m).1, fun k n θ σ => ?_, ?_, ?_⟩
  · exact (compatible_of_generators (g := fun m => (g m).1)
      (fun m =>
        (exists_next_of_isWeakEquivalence hα hG hφ hψ hφψ (g m).2.1 (g m).2.2).choose_spec.2.2.1)
      (fun m =>
        (exists_next_of_isWeakEquivalence hα hG hφ hψ hφψ (g m).2.1 (g m).2.2).choose_spec.2.2.2) θ
          σ).symm
  · funext m σ
    rw [← (g m).2.1.1]
    rfl
  · funext m σ
    rw [← (g m).2.1.2]
    rfl


end HigherFusion
