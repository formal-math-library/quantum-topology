import Canon.InfinityCat.Equivalence
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.UniverseClassify
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.UniverseExtension
import Canon.Lemmas.InfinityCat.LeftStraighten.EndsFamily
import Canon.Lemmas.InfinityCat.LeftStraighten.Pushforward
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Trivial fibrations and classifying maps

Let `P ⟶ Y` be a trivial fibration and `Y ⟶ B` a left fibration.  Replacing one end of the product
of `Y` with the coherent isomorphism `J` by `P` gives a left fibration over `B × J` with fibres `P`
and `Y` at the ends.  When the members are small it has a classifying map on `B × J`, so the
classifying maps of `P` and of `Y` are naturally equivalent.

Original citation: Cisinski, Higher Categories and Homotopical Algebra, Section 5.2.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition 3.3; Proposition 3.4.

## Main definitions and results

* `FurtherNotions.MappingSpectrum.exists_comp_eq_of_iso`: classifying maps with prescribed restriction.
* `FurtherNotions.MappingSpectrum.replaceStart`: the cylinder with one end replaced.
* `FurtherNotions.MappingSpectrum.areNaturallyEquivalent_of_trivialFibration`
-/

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityCat.LeftStraighten Family FoundationalLemmas.SigmaInfinity

noncomputable section

namespace FurtherNotions.MappingSpectrum

open Classical in
/-- **A left family with small members has a classifying map with a prescribed restriction along a
monomorphism.** -/
theorem exists_comp_eq_of_iso {A Z : SSet.{u + 1}} {e : Family Z} (he : e.IsLeft)
    (hs : ∀ (d : SimplexCategoryᵒᵖ) (t : Z.obj d), Small.{u} (e.Fibre t)) (i : A ⟶ Z) [Mono i]
    (a : A ⟶ leftUniverse.{u}) (φ : Family.Iso (spaceFamily.{u}.pull a) (e.pull i)) :
    ∃ T : Z ⟶ leftUniverse.{u}, i ≫ T = a := by
  have hi : ∀ d, Function.Injective (i.app d) := fun d => (mono_iff_injective _).1 inferInstance
  let Q : ∀ (d : SimplexCategoryᵒᵖ) (x : A.obj d), Σ L : Type u, L ≃ e.Fibre (i.app d x) :=
    fun d x => ⟨(universalLabelling d (a.app d x)).1,
      (universalLabelling d (a.app d x)).2.trans (φ.equiv x)⟩
  let P : SmallLabelling e := fun d t =>
    if h : ∃ x, i.app d x = t then h.choose_spec ▸ Q d h.choose
    else
      haveI := hs d t
      ⟨Shrink.{u} (e.Fibre t), (equivShrink _).symm⟩
  have hP : ∀ d (x : A.obj d), P d (i.app d x) = Q d x := fun d x => by
    have h : ∃ x', i.app d x' = i.app d x := ⟨x, rfl⟩
    refine (dif_pos h).trans ?_
    generalize h.choose_spec = hx
    generalize h.choose = x' at hx
    obtain rfl := hi d hx
    rfl
  have hU : spaceFamily.{u}.IsLeft := leftFibrations_universalFamily
  refine ⟨classifyLabelled e P he, (comp_classifyLabelled e P he i).trans
    ((classifyLabelled_congr _ _ φ (fun d x => universalLabelling d (a.app d x)) hP _
      (hU.pull a)).trans ?_)⟩
  rw [← comp_classifyLabelled _ universalLabelling hU a, classifyLabelled_universalFamily,
    Category.comp_id]

/-- The ends of a map out of a product with the coherent isomorphism are naturally equivalent. -/
theorem areNaturallyEquivalent_ends {B Y : SSet.{u}} (T : B ⊗ coherentIso.{u} ⟶ Y) :
    AreNaturallyEquivalent (lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ T)
      (lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ T) := by
  let h : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  have h₀ : h.app _ (stdSimplex.obj₀Equiv.symm 0) = coherentIso.x₀.{u} := ComposableArrows.ext₀ rfl
  have h₁ : h.app _ (stdSimplex.obj₀Equiv.symm 1) = coherentIso.x₁.{u} := ComposableArrows.ext₀ rfl
  refine ⟨B ◁ h ≫ T, ?_, ?_, fun k => ?_⟩
  · rw [← Category.assoc, ← h₀, ← const_comp]
    rfl
  · rw [← Category.assoc, ← h₁, ← const_comp]
    rfl
  · let I := coherentIso.invStructOfEqMapHom (X := Y)
      (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ B ◁ h ≫ T)))
      (g := lift (SSet.const k) (𝟙 _) ≫ T) (by
        have : lift (SSet.const k) (𝟙 Δ[1]) ≫ B ◁ h = h ≫ lift (SSet.const k) (𝟙 _) := by
          rw [lift_whiskerLeft, comp_lift, comp_const, Category.id_comp, Category.comp_id]
        change SSet.yonedaEquiv _ = _
        rw [reassoc_of% this, SSet.yonedaEquiv_comp]
        exact congrArg _ (SSet.yonedaEquiv.apply_symm_apply _))
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

section Cylinder

variable {B P Y : SSet.{u}}

/-- The first end of the cylinder on the coherent isomorphism. -/
abbrev isoStart (Y : SSet.{u}) : Y ⟶ Y ⊗ coherentIso.{u} := lift (𝟙 Y) (SSet.const coherentIso.x₀)

/-- The second end of the cylinder on the coherent isomorphism. -/
abbrev isoEnd (Y : SSet.{u}) : Y ⟶ Y ⊗ coherentIso.{u} := lift (𝟙 Y) (SSet.const coherentIso.x₁)

/-- The two ends of the cylinder are disjoint. -/
theorem isoStart_app_snd_ne {B Y : SSet.{u}} {d : SimplexCategoryᵒᵖ} (y : Y.obj d) (b : B.obj d) :
    ((isoStart Y).app d y).2 ≠ ((isoEnd B).app d b).2 := fun h => by
  have h' := congrArg (fun F : ComposableArrows WalkingIso.{u} d.unop.len => F.obj 0) h
  cases h'

variable (q : P ⟶ Y) (y : Y ⟶ B)

/-- The cylinder on `Y` with the first end replaced by `P`, over the cylinder on `B`. -/
abbrev replaceStart : (LeftStraighten.pushforward (q ≫ Subcomplex.toRange (isoStart Y))).total ⟶
    B ⊗ coherentIso.{u} :=
  (LeftStraighten.pushforward (q ≫ Subcomplex.toRange (isoStart Y))).proj ≫ y ▷ coherentIso

variable {q y}

/-- The first end is `P`. -/
theorem nonempty_iso_start : Nonempty (Family.Iso (ofMap (q ≫ y))
    ((ofMap (replaceStart q y)).pull (isoStart B))) := by
  let q' := q ≫ Subcomplex.toRange (isoStart Y)
  have h : ∀ {d} (x : P.obj d), (replaceStart q y).app d ((pushforwardIncl q').app d x) =
      (isoStart B).app d ((q ≫ y).app d x) := fun x => rfl
  refine ⟨⟨fun {d} b => Equiv.ofBijective (fun x => ⟨(pushforwardIncl q').app d x.1,
    (h x.1).trans (congrArg _ x.2)⟩) ⟨fun x x' hx => ?_, fun t => ?_⟩, fun θ _ v => ?_⟩⟩
  · refine Subtype.ext ?_
    have hv := val_eq_of_eq q' (congrArg Subtype.val hx) (θ := 𝟙 d) rfl
      ⟨q.app d x.1, (Functor.map_id_apply (Y ⊗ coherentIso.{u}) d _).symm⟩
    exact (Functor.map_id_apply P d _).symm.trans (hv.trans (Functor.map_id_apply P d _))
  · have ht : t.1.1 ∈ (Subcomplex.range (isoStart Y)).obj d :=
      ⟨t.1.1.1, Prod.ext rfl (congrArg Prod.snd t.2).symm⟩
    have hx := exists_incl_of_mem q' t.1 ht
    refine ⟨⟨_, ?_⟩, Subtype.ext hx⟩
    exact congrArg Prod.fst ((h _).symm.trans ((congrArg _ hx).trans t.2))
  · exact Subtype.ext (by exact NatTrans.naturality_apply (pushforwardIncl q') θ (Subtype.val v))

/-- The second end is `Y`. -/
theorem nonempty_iso_end : Nonempty (Family.Iso ((ofMap (replaceStart q y)).pull (isoEnd B))
    (ofMap y)) := by
  let q' := q ≫ Subcomplex.toRange (isoStart Y)
  have hD : ∀ {d d'} (x : Y.obj d) (θ : d ⟶ d'), (Y ⊗ coherentIso.{u}).map θ
      ((isoEnd Y).app d x) ∉ (Subcomplex.range (isoStart Y)).obj d' := fun x θ ⟨x', hx'⟩ =>
    isoStart_app_snd_ne x' (Y.map θ x) (congrArg Prod.snd
      (hx'.trans (NatTrans.naturality_apply (isoEnd Y) θ x).symm))
  refine ⟨⟨fun {d} b => Equiv.ofBijective (fun t => ⟨t.1.1.1, congrArg Prod.fst t.2⟩)
    ⟨fun t t' ht => ?_, fun x => ?_⟩, fun θ _ v => rfl⟩⟩
  · have h : ∀ t : ((ofMap (replaceStart q y)).pull (isoEnd B)).Fibre b,
        t.1.1 = (isoEnd Y).app d t.1.1.1 := fun t => Prod.ext rfl (congrArg Prod.snd t.2 :)
    refine Subtype.ext (pushforward_total_ext q' ?_ fun θ hθ => ?_)
    · exact (h t).trans ((congrArg ((isoEnd Y).app d) (congrArg Subtype.val ht)).trans (h t').symm)
    · rw [h t] at hθ
      exact (hD _ θ hθ).elim
  · exact ⟨⟨⟨(isoEnd Y).app d x.1,
      { val := fun θ hθ => (hD _ θ hθ).elim
        app_val := fun θ hθ => (hD _ θ hθ).elim
        map_val := fun θ _ hθ _ => (hD _ θ hθ).elim }⟩, Prod.ext x.2 rfl⟩, rfl⟩

/-- Replacing an end along a trivial fibration keeps left fibrations. -/
theorem leftFibrations_replaceStart (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q)
    (hy : leftFibrations y) : leftFibrations (replaceStart q y) := by
  have hm : IsSplitMono (isoStart Y) := ⟨⟨⟨fst _ _, lift_fst _ _⟩⟩⟩
  have hq' : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (q ≫ Subcomplex.toRange (isoStart Y)) :=
    (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 hq
  have h : leftFibrations (LeftStraighten.pushforward (q ≫ Subcomplex.toRange (isoStart Y))).proj :=
    fun _ _ _ ⟨_, _⟩ => rlp_monomorphisms_pushforward hq' _
      (MorphismProperty.monomorphisms.infer_property _)
  exact MorphismProperty.comp_mem (leftHornInclusions.rlp) _ _ h
    (leftFibrations_whiskerRight hy coherentIso)

open Classical in
/-- Replacing an end keeps small fibres. -/
theorem small_replaceStart
    (hP : ∀ (d : SimplexCategoryᵒᵖ) (b : B.obj d), Small.{w} {x : P.obj d // (q ≫ y).app d x = b})
    (hY : ∀ (d : SimplexCategoryᵒᵖ) (b : B.obj d), Small.{w} {x : Y.obj d // y.app d x = b})
    (d : SimplexCategoryᵒᵖ) (t : (B ⊗ coherentIso.{u}).obj d) :
    Small.{w} {x // (replaceStart q y).app d x = t} := by
  let D := Subcomplex.range (isoStart Y)
  let S (p : Σ d' : SimplexCategoryᵒᵖ, d ⟶ d') := {x : P.obj p.1 // (q ≫ y).app _ x = B.map p.2 t.1}
  have hS : ∀ p, Small.{w} (Option (S p)) := fun p => by
    have : Small.{w} (S p) := hP _ _
    exact small_map (Equiv.optionEquivSumPUnit.{0} (S p))
  have := hY d t.1
  have hw : ∀ (x : {x // (replaceStart q y).app d x = t}) (p : Σ d' : SimplexCategoryᵒᵖ, d ⟶ d')
      (h : (Y ⊗ coherentIso.{u}).map p.2 x.1.1 ∈ D.obj p.1),
      (q ≫ y).app _ (x.1.2.val p.2 h) = B.map p.2 t.1 := fun x p h => by
    have h₁ : q.app _ (x.1.2.val p.2 h) = Y.map p.2 x.1.1.1 :=
      congrArg Prod.fst (x.1.2.app_val p.2 h)
    have h₂ : y.app _ x.1.1.1 = t.1 := congrArg Prod.fst x.2
    exact (congrArg (y.app _) h₁).trans ((NatTrans.naturality_apply y p.2 _).trans
      (congrArg (B.map p.2) h₂))
  refine small_of_injective (β := {x : Y.obj d // y.app d x = t.1} × ∀ p, Option (S p))
    (f := fun x => (⟨x.1.1.1, congrArg Prod.fst x.2⟩, fun p =>
      if h : (Y ⊗ coherentIso.{u}).map p.2 x.1.1 ∈ D.obj p.1 then
        some ⟨x.1.2.val p.2 h, hw x p h⟩ else none)) fun x x' h => ?_
  have h₁ : x.1.1 = x'.1.1 := Prod.ext (congrArg (fun z => z.1.1) h)
    ((congrArg Prod.snd x.2).trans (congrArg Prod.snd x'.2).symm)
  refine Subtype.ext (pushforward_total_ext _ h₁ fun θ hθ => ?_)
  have h₂ := congrFun (congrArg Prod.snd h) ⟨_, θ⟩
  dsimp only at h₂
  rw [dif_pos hθ, dif_pos (h₁ ▸ hθ)] at h₂
  exact congrArg Subtype.val (Option.some.inj h₂)

/-- The two ends of the cylinder on the coherent isomorphism are an inclusion. -/
instance mono_isoEnds (B : SSet.{u}) : Mono (twoCopies.desc (isoStart B) (isoEnd B)) :=
  have : ∀ d, Mono ((twoCopies.desc (isoStart B) (isoEnd B)).app d) := fun d =>
    (mono_iff_injective _).2 fun x y h => by
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      rcases x with x | x <;> rcases y with y | y
      · exact congrArg Sum.inl h₁
      · exact (isoStart_app_snd_ne x y h₂).elim
      · exact (isoStart_app_snd_ne y x h₂.symm).elim
      · exact congrArg Sum.inr h₁
  NatTrans.mono_of_mono_app _

end Cylinder

/-- **The classifying maps of the source and the target of a trivial fibration are naturally
equivalent.** -/
theorem areNaturallyEquivalent_of_trivialFibration {B P Y : SSet.{u + 1}} {q : P ⟶ Y} {p : P ⟶ B}
    {y : Y ⟶ B} (w : q ≫ y = p) (hq : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp q)
    (hy : leftFibrations y) {F G : B ⟶ leftUniverse.{u}}
    (φ : Family.Iso (spaceFamily.{u}.pull F) (ofMap p))
    (ψ : Family.Iso (spaceFamily.{u}.pull G) (ofMap y)) : AreNaturallyEquivalent F G := by
  subst w
  have hs : ∀ (H : B ⟶ leftUniverse.{u}) {e : Family B} (_ : Family.Iso (spaceFamily.{u}.pull H) e)
      (d : SimplexCategoryᵒᵖ) (b : B.obj d), Small.{u} (e.Fibre b) := fun H e χ d b =>
    small_map ((universalLabelling d (H.app d b)).2.trans (χ.equiv b)).symm
  let e := ofMap (replaceStart q y)
  obtain ⟨φ'⟩ := nonempty_iso_start (q := q) (y := y)
  obtain ⟨ψ'⟩ := nonempty_iso_end (q := q) (y := y)
  let χ₀ : Family.Iso (spaceFamily.{u}.pull F) (e.pull (isoStart B)) :=
    ⟨fun b => (φ.equiv b).trans (φ'.equiv b), fun θ h v =>
      (congrArg (φ'.equiv _) (φ.equiv_act θ h v)).trans (φ'.equiv_act θ h _)⟩
  let χ₁ : Family.Iso (spaceFamily.{u}.pull G) (e.pull (isoEnd B)) :=
    ⟨fun b => (ψ.equiv b).trans (ψ'.symm.equiv b), fun θ h v =>
      (congrArg (ψ'.symm.equiv _) (ψ.equiv_act θ h v)).trans (ψ'.symm.equiv_act θ h _)⟩
  let χ : Family.Iso (spaceFamily.{u}.pull (twoCopies.desc F G))
      (e.pull (twoCopies.desc (isoStart B) (isoEnd B))) :=
    { equiv := fun {_} x => match x with
        | Sum.inl b => χ₀.equiv b
        | Sum.inr b => χ₁.equiv b
      equiv_act := fun {d d' b b'} θ h v => by
        rcases b with b | b <;> rcases b' with b' | b'
        · exact χ₀.equiv_act θ (Sum.inl.inj h) v
        · nomatch h
        · nomatch h
        · exact χ₁.equiv_act θ (Sum.inr.inj h) v }
  obtain ⟨T, hT⟩ := exists_comp_eq_of_iso (isLeft_ofMap (leftFibrations_replaceStart hq hy))
    (small_replaceStart (hs F φ) (hs G ψ)) _ _ χ
  have h₀ : isoStart B ≫ T = F := congrArg (twoCopies.inl ≫ ·) hT
  have h₁ : isoEnd B ≫ T = G := congrArg (twoCopies.inr ≫ ·) hT
  rw [← h₀, ← h₁]
  exact areNaturallyEquivalent_ends T

end FurtherNotions.MappingSpectrum
