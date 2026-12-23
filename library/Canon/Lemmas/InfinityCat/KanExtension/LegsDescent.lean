import Canon.Lemmas.InfinityCat.CommutativeModules.SegalLegs
import Canon.Lemmas.InfinityCat.KanExtension.LeftUnique
import Canon.Lemmas.InfinityCat.KanExtension.SplitLegs
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.RestrictionDescent
import Canon.Lemmas.InfinityCat.SectionsRestrictionAdjoint

/-!
# Descent of coCartesian sections to objects whose legs split the fibres

Let every object of a category have finitely many arrows, its legs, to the objects of a class, such
that every arrow to the class factors uniquely through exactly one of them, and let `p` be a
coCartesian fibration whose fibre over an object is the product of those over the targets of its
legs.  A map over the base that sends the legs to coCartesian edges sends all edges to coCartesian
edges.  So the coCartesian sections are determined on the class, and descend along every functor
from a category with the same legs.

## Main results

* `InfinityCat.KanExtension.descends_ι_of_legs`: descent to the class.
* `InfinityCat.KanExtension.descends_of_adjunction`: descent along left adjoints.
* `InfinityCat.KanExtension.descends_of_isInitial`: descent between categories with an initial
  object.
* `InfinityCat.KanExtension.descends_of_legs`: descent along a functor with the same legs.
-/

universe u

open CategoryTheory Simplicial SSet Opposite Limits MonoidalCategory CartesianMonoidalCategory

attribute [local instance] uliftCategory

noncomputable section

namespace InfinityCat.KanExtension

variable {X : SSet.{u}} {B Q : Type u} [Category.{0} B] [Category.{0} Q] {p : X ⟶ nerve B}
  {P : ObjectProperty Q} {v : nerve Q ⟶ nerve B} {I : ∀ b, ¬ P b → Type}
  {c : ∀ b hb, I b hb → Q} {a : ∀ b hb i, b ⟶ c b hb i}

/-- A map that sends the legs to coCartesian edges sends all edges to coCartesian edges. -/
theorem isCoCartesianEdge_of_legs (hp : IsCoCartesianFibration p)
    (ha : ∀ b hb, AreLegs P (a b hb)) (hs : ∀ b hb, SplitFibre p v (a b hb))
    (hP : ∀ {y y' : Q} (f : y ⟶ y'), P y → P y' → IsIso f) {F : nerve Q ⟶ X} (hF : F ≫ p = v)
    (hl : ∀ b hb i, IsCoCartesianEdge p (F.app _ (ComposableArrows.mk₁ (a b hb i))))
    {x y : Q} (f : x ⟶ y) : IsCoCartesianEdge p (F.app _ (ComposableArrows.mk₁ f)) := by
  have := hp.1
  have : SSet.Quasicategory X := SSet.quasicategory_of_innerFibration p
  have h₀ : ∀ {x y : Q} (f : x ⟶ y), P y →
      IsCoCartesianEdge p (F.app _ (ComposableArrows.mk₁ f)) := by
    intro x y f hy
    have h₁ : ∀ {x : Q} (f : x ⟶ y), P x →
        IsCoCartesianEdge p (F.app _ (ComposableArrows.mk₁ f)) := fun f hx => by
      have := hP f hx hy
      exact isCoCartesianEdge_of_isInvertibleEdge hp.1 ((nerve.edgeMk f).map F)
        ((isInvertibleEdge_iff_edge _).1 ((isInvertibleEdge_edgeMk_of_isIso f).map F))
    by_cases hx : P x
    · exact h₁ f hx
    · obtain ⟨⟨i, k⟩, hk, -⟩ := (ha x hx).existsUnique hy f
      obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff (a x hx i) k f).2 hk
      exact (congrArg (IsCoCartesianEdge p) (σ.map F).d₁).mp
        (IsCoCartesianEdge.long_of_triangle hp.1 (σ.map F).simplex
          ((congrArg (IsCoCartesianEdge p) (σ.map F).d₂).mpr (hl x hx i))
          ((congrArg (IsCoCartesianEdge p) (σ.map F).d₀).mpr (h₁ k ((ha x hx).mem i))))
  by_cases hy : P y
  · exact h₀ f hy
  · subst hF
    obtain ⟨G, hG, hE⟩ := hs y hy
    refine IsCoCartesianEdge.of_pi_lift hp ((nerve.edgeMk f).map F) hG hE fun i => ?_
    obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff f (a y hy i) _).2 rfl
    exact ⟨_, (nerve.edgeMk (a y hy i)).map F, _, hl y hy i, rfl, ⟨σ.map F⟩,
      h₀ (f ≫ a y hy i) ((ha y hy).mem i)⟩

/-- **CoCartesian sections descend to a class of objects whose legs split the fibres.** -/
theorem descends_ι_of_legs (hp : IsCoCartesianFibration p)
    (ha : ∀ b hb, AreLegs P (a b hb)) (hs : ∀ b hb, SplitFibre p v (a b hb))
    (hP : ∀ {y y' : Q} (f : y ⟶ y'), P y → P y' → IsIso f) :
    MarkedPair.Descends p v (nerveMap P.ι) := by
  have h : MarkedPair.Descends p v (chainsIn (opClass P)).ι := by
    rw [MarkedPair.descends_iff_extends hp,
      show Subcomplex.range (chainsIn (opClass P)).ι = _ from Subfunctor.range_ι _,
      MarkedPair.extends_iff_isStablyExtendable]
    intro T T' f hf hfM
    obtain ⟨F, hFf, hFp, hFM⟩ := isStablyExtendable_of_legs hp ha hs T T' f hf fun e he =>
      hfM e (he.imp_left fun h => ⟨Set.mem_univ _, h.2⟩)
    refine ⟨F, hFf, hFp, ?_⟩
    rintro ⟨e, t⟩ (⟨-, t, rfl⟩ | ⟨h, -⟩)
    · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      have key : ∀ e : (nerve Q) _⦋1⦌, (lift (𝟙 _) (SSet.const t) ≫ F).app _ e =
          F.app _ (e, T.σ 0 t) := fun e =>
        congrArg (fun z => F.app _ (e, z)) (const_app_one t e)
      exact (congrArg (IsCoCartesianEdge p) (key _)).mp (isCoCartesianEdge_of_legs hp ha hs hP
        (by rw [Category.assoc, hFp, lift_fst_assoc, Category.id_comp])
        (fun b hb i => (congrArg (IsCoCartesianEdge p) (key _)).mpr
          (hFM _ (Or.inl ⟨⟨b, hb, i, rfl⟩, t, rfl⟩))) f)
    · exact absurd h (Set.notMem_empty _)
  have e : nerveMap P.ι = (chainsInIso P).inv ≫ (chainsIn (opClass P)).ι := rfl
  rw [e]
  exact h.comp (MarkedPair.descends_of_isIso hp.1 (chainsInIso P).inv)

/-- CoCartesian sections descend along left adjoints. -/
theorem descends_of_adjunction {S : SSet.{u}} [SSet.Quasicategory S] {q : X ⟶ S}
    (hq : IsCoCartesianFibration q) {J : Type u} [Category.{0} J] {F : Q ⥤ J} {G : J ⥤ Q}
    (adj : F ⊣ G) (w : nerve J ⟶ S) : MarkedPair.Descends q w (nerveMap F) := by
  have : SSet.Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  exact descends_of_isEquivalence_coCartesianSectionsRestrict hq.1 w _
    (isEquivalence_coCartesianSectionsRestrict_of_adjunction hq adj _)

/-- CoCartesian sections descend along functors that preserve an initial object. -/
theorem descends_of_isInitial {S : SSet.{u}} [SSet.Quasicategory S] {q : X ⟶ S}
    (hq : IsCoCartesianFibration q) {J : Type u} [Category.{0} J] {F : Q ⥤ J} {i : Q}
    (hi : IsInitial i) (hi' : IsInitial (F.obj i)) (w : nerve J ⟶ S) :
    MarkedPair.Descends q w (nerveMap F) := by
  let E := ULift.{u} (Discrete Unit)
  have key {C : Type u} [Category.{0} C] (K : E ⥤ C) (hK : ∀ e, IsInitial (K.obj e)) :
      K ⊣ (Functor.const C).obj (ULift.up ⟨()⟩) :=
    Adjunction.mkOfHomEquiv
      { homEquiv e y :=
          { toFun _ := 𝟙 (ULift.up ⟨()⟩ : E)
            invFun _ := (hK e).to y
            left_inv _ := (hK e).hom_ext _ _
            right_inv _ := Subsingleton.elim (α := (Discrete.mk () ⟶ Discrete.mk ())) _ _ }
        homEquiv_naturality_left_symm _ _ := (hK _).hom_ext _ _
        homEquiv_naturality_right _ _ :=
          Subsingleton.elim (α := (Discrete.mk () ⟶ Discrete.mk ())) _ _ }
  exact (descends_of_adjunction hq (key ((Functor.const E).obj i) fun _ => hi) _).of_comp_right
    (descends_of_adjunction hq (key ((Functor.const E).obj i ⋙ F) fun _ => hi') w)

section Functor

variable {J : Type u} [Category.{0} J] {R : ObjectProperty J} {w : nerve J ⟶ nerve B} {G : Q ⥤ J}

/-- Arrows whose images are legs are legs, for a functor that is bijective on the arrows to the
class. -/
theorem AreLegs.of_map {b : Q} {K : Type} {d : K → Q} {f : ∀ i, b ⟶ d i}
    (h : AreLegs R fun i => G.map (f i))
    (hG : ∀ (x y : Q), R (G.obj y) → Function.Bijective (G.map : (x ⟶ y) → _)) :
    AreLegs (R.inverseImage G) f where
  mem := h.mem
  existsUnique {y} hy k := by
    obtain ⟨⟨i, l⟩, hl, hu⟩ := h.existsUnique hy (G.map k)
    obtain ⟨l, rfl⟩ := (hG _ _ hy).2 l
    refine ⟨⟨i, l⟩, (hG _ _ hy).1 ((G.map_comp _ _).trans hl), ?_⟩
    rintro ⟨j, m⟩ rfl
    have h := hu ⟨j, G.map m⟩ (G.map_comp _ _).symm
    obtain rfl : j = i := congrArg Sigma.fst h
    exact congrArg (Sigma.mk j) ((hG _ _ hy).1 (eq_of_heq (Sigma.ext_iff.1 h).2))

omit [Category.{0} B] in
/-- Whether edges split the fibre over their source depends on the underlying edges alone. -/
theorem exists_isEquivalence_pi_lift_congr {S : SSet.{u}} {q : X ⟶ S} {K : Type} {s s' : S _⦋0⦌}
    {t t' : K → S _⦋0⦌} {φ : ∀ i, Edge s (t i)} {φ' : ∀ i, Edge s' (t' i)} (hs : s = s')
    (h : ∀ i, (φ i).edge = (φ' i).edge)
    (H : ∃ F : ∀ i, (fibre q s : SSet.{u}) ⟶ fibre q (t i),
      (∀ i, IsAssociatedFunctor q (φ i) (F i)) ∧ IsEquivalence (Pi.lift F)) :
    ∃ F : ∀ i, (fibre q s' : SSet.{u}) ⟶ fibre q (t' i),
      (∀ i, IsAssociatedFunctor q (φ' i) (F i)) ∧ IsEquivalence (Pi.lift F) := by
  subst hs
  obtain rfl : t = t' := funext fun i => by rw [← (φ i).tgt_eq, h, (φ' i).tgt_eq]
  obtain rfl : φ = φ' := funext fun i => Edge.ext (h i)
  exact H

/-- Arrows whose images split the fibre split it. -/
theorem SplitFibre.of_map {b : Q} {K : Type} {d : K → Q} {f : ∀ i, b ⟶ d i}
    (h : SplitFibre p w fun i => G.map (f i)) : SplitFibre p (nerveMap G ≫ w) f :=
  exists_isEquivalence_pi_lift_congr (φ := fun i => (nerve.edgeMk (G.map (f i))).map w)
    (congrArg (w.app (op ⦋0⦌)) (ComposableArrows.ext₀ (rfl : G.obj b = _)))
    (fun i => congrArg (w.app (op ⦋1⦌)) (nerveMap_app_mk₁ G (f i)).symm) h

variable {L : ∀ b, ¬ R b → Type} {e : ∀ b hb, L b hb → Q} {g : ∀ b hb i, b ⟶ G.obj (e b hb i)}

/-- **CoCartesian sections descend along a functor with the same legs.** -/
theorem descends_of_legs (hp : IsCoCartesianFibration p) (hg : ∀ b hb, AreLegs R (g b hb))
    (hs : ∀ b hb, SplitFibre p w (g b hb)) (hR : ∀ {y y' : J} (f : y ⟶ y'), R y → R y' → IsIso f)
    (hG : ∀ (x y : Q), R (G.obj y) → Function.Bijective (G.map : (x ⟶ y) → _))
    (hG' : ∀ y, R y → ∃ x, R (G.obj x) ∧ Nonempty (G.obj x ≅ y)) :
    MarkedPair.Descends p w (nerveMap G) := by
  let P : ObjectProperty Q := R.inverseImage G
  have hP (b hb) : ∃ a : ∀ i, b ⟶ e (G.obj b) hb i, (fun i => G.map (a i)) = g (G.obj b) hb := by
    choose a ha using fun i => (hG b (e (G.obj b) hb i) ((hg _ hb).mem i)).2 (g (G.obj b) hb i)
    exact ⟨a, funext ha⟩
  choose a ha using hP
  let H : P.FullSubcategory ⥤ R.FullSubcategory := R.lift (P.ι ⋙ G) fun x => x.property
  have : H.IsEquivalence :=
    { faithful := ⟨fun {_ y} _ _ h => ObjectProperty.hom_ext _
        ((hG _ _ y.property).1 (congrArg (fun f => f.hom) h))⟩
      full := ⟨fun {_ y} f => by
        obtain ⟨k, hk⟩ := (hG _ _ y.property).2 f.hom
        exact ⟨ObjectProperty.homMk k, ObjectProperty.hom_ext _ hk⟩⟩
      essSurj := ⟨fun y => by
        obtain ⟨x, hx, ⟨i⟩⟩ := hG' y.obj y.property
        exact ⟨⟨x, hx⟩, ⟨R.isoMk i⟩⟩⟩ }
  have h₁ : MarkedPair.Descends p (nerveMap G ≫ w) (nerveMap P.ι) := by
    refine descends_ι_of_legs (a := a) hp (fun b hb => ?_) (fun b hb => ?_) fun {x y} f hx hy => ?_
    · exact AreLegs.of_map (ha b hb ▸ hg _ hb) hG
    · exact SplitFibre.of_map (ha b hb ▸ hs _ hb)
    · have := hR (G.map f) hx hy
      obtain ⟨k, hk⟩ := (hG _ _ hx).2 (inv (G.map f))
      exact ⟨k, (hG _ _ hx).1 (by rw [G.map_comp, hk, IsIso.hom_inv_id, G.map_id]),
        (hG _ _ hy).1 (by rw [G.map_comp, hk, IsIso.inv_hom_id, G.map_id])⟩
  have h₂ := (descends_ι_of_legs (v := w) hp hg hs hR).comp
    (descends_of_adjunction hp H.asEquivalence.toAdjunction (nerveMap R.ι ≫ w))
  exact h₁.of_comp_right h₂

end Functor

end InfinityCat.KanExtension
