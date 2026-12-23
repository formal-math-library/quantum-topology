import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CatTransfer.UniverseLifts
import Canon.Lemmas.InfinityCat.LocalizationIsoSource
import Canon.Lemmas.InfinityCat.PathObjectLocalization.Projection
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Finite products of localizations

Localizations of quasicategories compose, and the product of finitely many localizations is a
localization at the product of the classes, each class holding the degenerate edges: a map out of
a product inverts an edge as soon as, in curried form, its values are inverted.

## Main results

* `InfinityCat.isLocalizationAt_comp`: composites of localizations.
* `InfinityCat.isLocalizationAt_whiskerLeft`, `InfinityCat.isLocalizationAt_tensorHom`: binary
  products.
* `InfinityCat.isLocalizationAt_piMap`: finite products.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

open LocalizationExistence CobordismGeneral.Localisation

variable {B X Y Z L M : SSet.{u}}

/-- Inverting a class is invariant under natural equivalence. -/
theorem invertsEdges_congr [Quasicategory Y] {S : X _⦋1⦌ → Prop} {f g : X ⟶ Y}
    (h : NatEquiv f g) (hf : InvertsEdges S f) : InvertsEdges S g := by
  have := invertsEdges_of_iso (S := S) (G := diagramVertex f) (G' := diagramVertex g) h.some
    (by rwa [SSet.homOfVertex_diagramVertex_eq])
  rwa [SSet.homOfVertex_diagramVertex_eq] at this

/-- A composite of localizations is a localization at a class that it inverts, that contains the
first one and that is inverted only by maps inverting the second one. -/
theorem isLocalizationAt_comp [Quasicategory X] [Quasicategory Y] [Quasicategory Z]
    {S U : X _⦋1⦌ → Prop} {T : Y _⦋1⦌ → Prop} {i : X ⟶ Y} {j : Y ⟶ Z}
    (hi : IsLocalizationAt S i) (hj : IsLocalizationAt T j) (hU : InvertsEdges U (i ≫ j))
    (hS : ∀ e, S e → U e)
    (hT : ∀ (E : SSet.{u}) [Quasicategory E] (G : Y ⟶ E),
      InvertsEdges U (i ≫ G) → InvertsEdges T G) :
    IsLocalizationAt U (i ≫ j) := by
  refine isLocalizationAt_of_extension hU (fun E hE f hf => ?_) fun E hE f g h => ?_
  · obtain ⟨g, hg⟩ := exists_extension hi hE f fun e he => hf e (hS e he)
    obtain ⟨h, hh⟩ := exists_extension hj hE g
      (hT E g (invertsEdges_congr (natEquiv_symm hg) hf))
    refine ⟨h, ?_⟩
    rw [Category.assoc]
    exact natEquiv_trans (natEquiv_comp_left i hh) hg
  · rw [Category.assoc, Category.assoc] at h
    exact natEquiv_of_comp hj hE (natEquiv_of_comp hi hE h)

/-- The edges of a product with degenerate first component and second component in a class. -/
def whiskerEdges (B : SSet.{u}) (S : X _⦋1⦌ → Prop) : (B ⊗ X : SSet.{u}) _⦋1⦌ → Prop :=
  fun e => ∃ b s, S s ∧ e = (B.σ 0 b, s)

/-- Pairs of invertible edges are invertible. -/
theorem isInvertibleEdge_mk [Quasicategory B] [Quasicategory X] {a : B _⦋1⦌} {b : X _⦋1⦌}
    (ha : B.IsInvertibleEdge a) (hb : X.IsInvertibleEdge b) :
    (B ⊗ X : SSet.{u}).IsInvertibleEdge (a, b) := by
  have := quasicategory_tensorObj B X
  obtain ⟨p⟩ := ha
  obtain ⟨q⟩ := hb
  exact ⟨{ inv := Edge.mk (p.inv.edge, q.inv.edge) (Prod.ext p.inv.src_eq q.inv.src_eq)
              (Prod.ext p.inv.tgt_eq q.inv.tgt_eq)
           homInvId := Edge.CompStruct.mk (p.homInvId.simplex, q.homInvId.simplex)
              (Prod.ext p.homInvId.d₂ q.homInvId.d₂) (Prod.ext p.homInvId.d₀ q.homInvId.d₀)
              (Prod.ext p.homInvId.d₁ q.homInvId.d₁)
           invHomId := Edge.CompStruct.mk (p.invHomId.simplex, q.invHomId.simplex)
              (Prod.ext p.invHomId.d₂ q.invHomId.d₂) (Prod.ext p.invHomId.d₀ q.invHomId.d₀)
              (Prod.ext p.invHomId.d₁ q.invHomId.d₁) }⟩

/-- A degenerate edge is invertible. -/
theorem isInvertibleEdge_σ (b : B _⦋0⦌) : B.IsInvertibleEdge (B.σ 0 b) :=
  ⟨(Edge.InvStruct.invStructId b).ofEq rfl⟩

/-- The curried map inverts a class when the map inverts it at each vertex. -/
theorem invertsEdges_curry {S : X _⦋1⦌ → Prop} [Quasicategory Z] {f : B ⊗ X ⟶ Z}
    (hf : InvertsEdges (whiskerEdges B S) f) : InvertsEdges S (curry f) := fun e he => by
  have h : (curry f).app _ e = SSet.yonedaEquiv (curry ((B ◁ SSet.yonedaEquiv.symm e) ≫ f)) := by
    rw [curry_natural_left, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [h]
  refine isInvertibleEdge_curry_of_components _ fun b => ?_
  rw [lift_whiskerLeft_assoc, Category.id_comp, SSet.yonedaEquiv_comp]
  refine hf _ ⟨b, e, he, Prod.ext (InfinityCat.const_app_one (A := Δ[1]) b _) ?_⟩
  exact Equiv.apply_symm_apply SSet.yonedaEquiv e

/-- A product with a quasicategory keeps a localization. -/
theorem isLocalizationAt_whiskerLeft [Quasicategory B] [Quasicategory X] [Quasicategory L]
    {S : X _⦋1⦌ → Prop} {i : X ⟶ L} (hi : IsLocalizationAt S i) :
    IsLocalizationAt (whiskerEdges B S) (B ◁ i) := by
  have := quasicategory_tensorObj B X
  have := quasicategory_tensorObj B L
  refine isLocalizationAt_of_extension ?_ (fun E hE f hf => ?_) fun E hE f g h => ?_
  · rintro _ ⟨b, s, hs, rfl⟩
    exact isInvertibleEdge_mk (isInvertibleEdge_σ b) (hi.1 s hs)
  · obtain ⟨g, hg⟩ := exists_extension hi inferInstance (curry f) (invertsEdges_curry hf)
    refine ⟨uncurry g, ?_⟩
    have h := natEquiv_uncurry hg
    rwa [uncurry_natural_left, uncurry_curry] at h
  · have h' := natEquiv_curry h
    rw [curry_natural_left, curry_natural_left] at h'
    have := natEquiv_uncurry (natEquiv_of_comp hi inferInstance h')
    rwa [uncurry_curry, uncurry_curry] at this

/-- A product with a quasicategory on the right keeps a localization. -/
theorem isLocalizationAt_whiskerRight [Quasicategory B] [Quasicategory X] [Quasicategory L]
    {S : X _⦋1⦌ → Prop} {i : X ⟶ L} (hi : IsLocalizationAt S i) :
    IsLocalizationAt (fun e => ∃ b s, S s ∧ e = (s, B.σ 0 b)) (i ▷ B) := by
  have := quasicategory_tensorObj B X
  have := quasicategory_tensorObj X B
  have := quasicategory_tensorObj B L
  have := quasicategory_tensorObj L B
  rw [show i ▷ B = ((β_ X B).hom ≫ B ◁ i) ≫ (β_ B L).hom from
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)]
  refine isLocalizationAt_comp_of_isEquivalence
    (isLocalizationAt_iso_comp (β_ X B) (fun e => ?_) (isLocalizationAt_whiskerLeft hi))
    (isEquivalence_of_isIso _)
  exact ⟨fun ⟨b, s, hs, h⟩ => ⟨b, s, hs, (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩,
    fun ⟨b, s, hs, h⟩ => ⟨b, s, hs, (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩⟩

/-- A binary product of localizations at classes with the degenerate edges is a localization. -/
theorem isLocalizationAt_tensorHom [Quasicategory X] [Quasicategory Y] [Quasicategory L]
    [Quasicategory M] {S : X _⦋1⦌ → Prop} {T : Y _⦋1⦌ → Prop} {i : X ⟶ L} {j : Y ⟶ M}
    (hi : IsLocalizationAt S i) (hj : IsLocalizationAt T j) (hS : ∀ x, S (X.σ 0 x))
    (hT : ∀ y, T (Y.σ 0 y)) :
    IsLocalizationAt (fun e : (X ⊗ Y : SSet.{u}) _⦋1⦌ => S e.1 ∧ T e.2) (i ⊗ₘ j) := by
  have := quasicategory_tensorObj X Y
  have := quasicategory_tensorObj X M
  have := quasicategory_tensorObj L M
  rw [tensorHom_def']
  refine isLocalizationAt_comp (isLocalizationAt_whiskerLeft hj) (isLocalizationAt_whiskerRight hi)
    ?_ ?_ fun E _ G hG => ?_
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    exact isInvertibleEdge_mk (hi.1 s hs) (hj.1 t ht)
  · rintro _ ⟨b, t, ht, rfl⟩
    exact ⟨hS b, ht⟩
  · rintro _ ⟨m, s, hs, rfl⟩
    obtain ⟨y, hy⟩ := exists_vertexIso_of_isLocalizationAt hj m
    let G' : M ⟶ (ihom X).obj E := curry G
    have key : ∀ (m : M _⦋0⦌) (s : X _⦋1⦌),
        ((homOfVertex (G'.app _ m)).app _ s) = G.app _ (s, M.σ 0 m) := fun m s => by
      rw [CatTransfer.homOfVertex_app G' m, uncurry_curry]
      exact congrArg (G.app _) (lift_id_const_app_one m s)
    rw [← key]
    refine invertsEdges_of_iso (S := S) (nonempty_hoIso_map G' hy).some (fun s' hs' => ?_) s hs
    rw [key]
    have h := hG (s', Y.σ 0 y) ⟨hs', hT y⟩
    change E.IsInvertibleEdge (G.app _ (s', j.app _ (Y.σ 0 y))) at h
    rwa [σ_naturality_apply j 0 y] at h

/-- A finite product of quasicategories splits off its first factor. -/
def piFinSuccIso {n : ℕ} (X : Fin (n + 1) → SSet.{u}) :
    ∏ᶜ X ≅ (X 0 ⊗ ∏ᶜ fun a : Fin n => X a.succ) where
  hom := CartesianMonoidalCategory.lift (Pi.π X 0) (Pi.lift fun a => Pi.π X a.succ)
  inv := Pi.lift (Fin.cases (fst _ _) fun a => snd _ _ ≫ Pi.π (fun a : Fin n => X a.succ) a)
  hom_inv_id := by
    refine Pi.hom_ext _ _ fun a => ?_
    rw [Category.assoc, Pi.lift_π, Category.id_comp]
    cases a using Fin.cases <;> simp
  inv_hom_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) (Pi.hom_ext _ _ fun a => ?_)
    simp

/-- A finite product of localizations at classes with the degenerate edges is a localization. -/
theorem isLocalizationAt_piMap {n : ℕ} {X L : Fin n → SSet.{u}}
    [∀ a, Quasicategory (X a)] [∀ a, Quasicategory (L a)] {S : ∀ a, (X a) _⦋1⦌ → Prop}
    {i : ∀ a, X a ⟶ L a} (hi : ∀ a, IsLocalizationAt (S a) (i a))
    (hS : ∀ a x, S a ((X a).σ 0 x)) :
    IsLocalizationAt (fun e => ∀ a, S a ((Pi.π X a).app _ e)) (Limits.Pi.map i) := by
  induction n with
  | zero =>
    have : IsIso (Limits.Pi.map i) :=
      ⟨Pi.lift (fun a => Fin.elim0 a), Pi.hom_ext _ _ fun a => Fin.elim0 a,
        Pi.hom_ext _ _ fun a => Fin.elim0 a⟩
    refine isLocalizationAt_of_extension (fun e _ => ?_) (fun E _ f _ => ?_) fun E _ f g h => ?_
    · obtain ⟨p⟩ := (isInvertibleEdge_pi (Edge.mk' ((Limits.Pi.map i).app _ e))
        fun a => Fin.elim0 a).nonempty_invStruct
      exact ⟨p⟩
    · exact ⟨inv (Limits.Pi.map i) ≫ f, by rw [IsIso.hom_inv_id_assoc]; exact ⟨Iso.refl _⟩⟩
    · have := natEquiv_comp_left (inv (Limits.Pi.map i)) h
      rwa [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc] at this
  | succ n ih =>
    let X' := fun a : Fin n => X a.succ
    let L' := fun a : Fin n => L a.succ
    have := quasicategory_tensorObj (X 0) (∏ᶜ X')
    have := quasicategory_tensorObj (L 0) (∏ᶜ L')
    rw [show Limits.Pi.map i = ((piFinSuccIso X).hom ≫ (i 0 ⊗ₘ Limits.Pi.map fun a : Fin n => i a.succ)) ≫
        (piFinSuccIso L).inv from (Iso.eq_comp_inv _).2
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [piFinSuccIso])
        (Pi.hom_ext _ _ fun a => by simp [piFinSuccIso]))]
    refine isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_iso_comp (piFinSuccIso X)
      (fun e => ?_) (isLocalizationAt_tensorHom (hi 0) (ih (fun a => hi a.succ)
        fun a => hS a.succ) (hS 0) fun y a => ?_)) (isEquivalence_of_isIso _)
    · have h0 : ((piFinSuccIso X).hom.app _ e).1 = (Pi.π X 0).app _ e :=
        congrArg (fun φ : ∏ᶜ X ⟶ X 0 => φ.app _ e)
          (lift_fst (Pi.π X 0) (Pi.lift fun a : Fin n => Pi.π X a.succ))
      have h1 : ∀ a : Fin n, (Pi.π X' a).app _ ((piFinSuccIso X).hom.app _ e).2 =
          (Pi.π X a.succ).app _ e := fun a =>
        congrArg (fun φ : ∏ᶜ X ⟶ X a.succ => φ.app _ e)
          (show ((piFinSuccIso X).hom ≫ snd _ _) ≫ Pi.π X' a = Pi.π X a.succ by
            simp [piFinSuccIso, X'])
      refine ⟨fun h a => ?_, fun h => ⟨h0 ▸ h 0, fun a => h1 a ▸ h a.succ⟩⟩
      cases a using Fin.cases with
      | zero => exact h0 ▸ h.1
      | succ a => exact h1 a ▸ h.2 a
    · exact (σ_naturality_apply (Pi.π X' a) 0 y).symm ▸ hS a.succ _

end InfinityCat
