import Canon.Lemmas.InfinityCat.CommutativeModules.InitialFamily
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.LiftArrows
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.KanExtension.ColimitEdgeNerve
import Canon.Lemmas.InfinityCat.KanExtension.DualFamily
import Canon.Lemmas.InfinityCat.KanExtension.Single

/-!
# Transports of modules from their initial parts

Over a chain `m₀ ⟶ m₁` of pointed finite sets a family of modules is given on the maps at the
position `0` and the null ones.  Its admissible extension to the labelled maps there has a left
Kan extension to all labelled maps.  This is admissible: an inert arrow at the position `1` is
the apex of a transformation with coCartesian components between colimit cones on the stars.  So
its restriction to the semi-inert maps is a transport (Lurie, *Higher algebra*, proof of
Theorem 3.4.4.3).  The properties of colimit cones and of admissible maps are hypotheses here.

## Main results

* `InfinityCat.LabelledSemiInert.exists_isTransport_of_cones`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.LabelledSemiInert

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {σ : ComposableArrows FinPtd.{u} 1}

variable (σ) in
/-- The semi-inert maps of the initial part, among the labelled ones. -/
abbrev initialPure :
    SemiInertOver.InitialPart σ ⥤ ObjectProperty.FullSubcategory (IsInitialPart (σ := σ)) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ofSemiInert σ) fun a ↦ a.2

/-- An inert arrow that keeps the labels into an object at the position `1` starts at the
position `0`, if it starts in the initial part and the object is not null. -/
theorem lev_eq_zero_of_hom {a b : LabelledSemiInert σ} (ha : IsInitialPart a)
    (hb : ¬ IsInitialPart b) (g : a ⟶ b) : SemiInertOver.lev a.base = 0 := by
  by_contra h0
  have hn := ha.resolve_left h0
  have e : a.base.obj.left = b.base.obj.left :=
    (Fin.eq_one_of_ne_zero _ h0).trans (lev_eq_one hb).symm
  have key : ∀ {i j : Fin 2} (f : i ⟶ j), i = j →
      ∀ z : Fin (σ.obj j).card, ∃ y, σ.map f y = some z := by
    rintro i _ f rfl z
    refine ⟨z, ?_⟩
    rw [Subsingleton.elim f (𝟙 i), σ.map_id]
    rfl
  refine hb (Or.inr fun z ↦ ?_)
  obtain ⟨y, hy⟩ := key g.toHom.hom.left e z
  have hw := congrFun g.toHom.hom.w y
  change (σ.map g.toHom.hom.left y).bind b.base.obj.hom =
    (a.base.obj.hom y).bind g.toHom.hom.right at hw
  rw [hy, hn y] at hw
  exact hw

/-- **Transports from initial parts.**  An admissible map on the initial part of the labelled
maps gives a transport, if colimit cones over it exist, stay colimit cones on the stars,
constant cones on the simplex category are colimit cones, and admissible maps with the same
semi-inert part are homotopic by coCartesian edges. -/
theorem exists_isTransport_of_cones (hq : IsCoCartesianFibration q)
    (F₀ : nerve (ObjectProperty.FullSubcategory (IsInitialPart (σ := σ))) ⟶ C)
    (hF₀q : F₀ ≫ q = nerveMap (ObjectProperty.ι _) ≫ target σ)
    (hF₀ : ∀ (a b : ObjectProperty.FullSubcategory (IsInitialPart (σ := σ))) (g : a ⟶ b),
      IsInertHom g.hom → IsCoCartesianEdge q (F₀.app _ (nerve.edgeMk g).edge))
    (hcone : ∀ b : LabelledSemiInert σ, ¬ IsInitialPart b →
      ∃ c : nerve (Join (KanExtension.Below IsInitialPart b) (Fin 1)) ⟶ C,
        c ≫ q = nerveMap (KanExtension.cone IsInitialPart (ComposableArrows.mk₀ b)) ≫ target σ ∧
          NerveCone.IsColimitOver q c ∧
            nerveMap (Join.inclLeft _ _) ≫ c = nerveMap (CostructuredArrow.proj _ b) ≫ F₀)
    (hstar : ∀ (F : nerve (LabelledSemiInert σ) ⟶ C) (b : LabelledSemiInert σ)
      (hb : ¬ IsInitialPart b), F ≫ q = target σ →
      NerveCone.IsColimitOver q
          (nerveMap (KanExtension.cone IsInitialPart (ComposableArrows.mk₀ b)) ≫ F) →
        NerveCone.IsColimitOver q (nerveMap (starCone hb) ≫ F))
    (hconst : ∀ x : C _⦋0⦌, NerveCone.IsColimitOver q
      (SSet.const x : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ C))
    (hunique : ∀ F F' : nerve (LabelledSemiInert σ) ⟶ C, IsAdmissible q F → IsAdmissible q F' →
      nerveMap (ofSemiInert σ) ≫ F = nerveMap (ofSemiInert σ) ≫ F' →
        ∃ H : Δ[1] ⊗ nerve (LabelledSemiInert σ) ⟶ C, atEnd 0 H = F ∧ atEnd 1 H = F' ∧
          ∀ a, IsCoCartesianEdge q (component H a)) :
    ∃ G : nerve (SemiInertOver σ) ⟶ C, SemiInertOver.IsInertPreserving σ q G ∧
      IsTransport q G ∧ nerveMap (ObjectProperty.ι _) ≫ G = nerveMap (initialPure σ) ≫ F₀ := by
  have := hq.1
  let R : (nerve (LabelledSemiInert σ)).Subcomplex :=
    KanExtension.chainsIn (fun b : (LabelledSemiInert σ)ᵒᵖ ↦ IsInitialPart b.unop)
  let toFull : (R : SSet.{u}) ⟶
      nerve (ObjectProperty.FullSubcategory (IsInitialPart (σ := σ))) :=
    { app := fun d ↦ ↾fun x ↦
        (ObjectProperty.lift _ (x.1 : ComposableArrows (LabelledSemiInert σ) d.unop.len) x.2 :
          ComposableArrows _ d.unop.len)
      naturality := fun _ _ _ ↦ rfl }
  obtain ⟨F, hFR, hFq, hFc⟩ := KanExtension.exists_extension_single (Y := IsInitialPart) R
    (fun x hx ↦ hx) (fun r x hx hxR ↦ absurd (hxR 0) hx) (toFull ≫ F₀) (target σ)
    (by rw [Category.assoc, hF₀q]; rfl) (fun b hb ↦ by
      obtain ⟨c, hcq, hc, hcl⟩ := hcone b hb
      refine ⟨c, hcq, hc, fun d x hx ↦ ?_⟩
      obtain ⟨y, rfl⟩ := NerveCone.exists_comp_inclLeft_eq
        (x : ComposableArrows (Join (KanExtension.Below IsInitialPart b) (Fin 1)) d.unop.len)
        fun i ↦ by
          rcases hxi : (x : ComposableArrows _ d.unop.len).obj i with a | j
          · exact ⟨a, rfl⟩
          · refine absurd ?_ hb
            obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
            have h := hx i
            change IsInitialPart ((KanExtension.cone _ _).obj
              ((x : ComposableArrows _ d.unop.len).obj i)) at h
            rw [hxi] at h
            exact h
      refine (congrArg (fun φ ↦ φ.app d y) hcl).trans ?_
      exact congrArg (F₀.app d) (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl))
  have hYY : ∀ {a c : LabelledSemiInert σ} (g : a ⟶ c), IsInitialPart a → IsInitialPart c →
      IsInertHom g → IsCoCartesianEdge q (F.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) := by
    intro a c g ha hc hg
    have hR : (ComposableArrows.mk₁ g : ComposableArrows (LabelledSemiInert σ) 1) ∈
        R.obj (op ⦋1⦌) := fun i ↦ by
      match i with
      | 0 => exact ha
      | 1 => exact hc
    rw [show F.app (op ⦋1⦌) (ComposableArrows.mk₁ g) = F₀.app _ (toFull.app (op ⦋1⦌) ⟨_, hR⟩) from
      congrArg (fun φ ↦ φ.app (op ⦋1⦌) ⟨_, hR⟩) hFR]
    refine Eq.mpr (congrArg (fun e ↦ IsCoCartesianEdge q (F₀.app _ e)) ?_)
      (hF₀ ⟨a, ha⟩ ⟨c, hc⟩ (ObjectProperty.homMk g) hg)
    exact ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hadm : IsAdmissible q F := by
    refine ⟨hFq, fun a c g hg ↦ ?_⟩
    change IsCoCartesianEdge q (F.app (op ⦋1⦌) (ComposableArrows.mk₁ g))
    by_cases ha : IsInitialPart a <;> by_cases hc : IsInitialPart c
    · exact hYY g ha hc hg
    · obtain ⟨τ, hτ, rfl⟩ := exists_const_hom_starCone hc (lev_eq_zero_of_hom ha hc g) hg
      refine NerveCone.isCoCartesianEdge_app_apex (K := (DeltaN.{u} 1)ᵒᵖ) (D := FinPtd.{u})
        (p := q) τ hq F ?_ (hstar F c hc hFq (hFc c hc)) fun X ↦ hYY _ ha (star c _).2 (hτ X)
      exact Eq.mpr (congrArg (NerveCone.IsColimitOver q)
        ((congrArg (· ≫ F) (nerveMap_const _)).trans (SSet.const_comp _ _))) (hconst _)
    · have hcn : SemiInertOver.IsNull c.base := hc.resolve_left fun h0 ↦ by
        have h := (lev_eq_one ha).ge.trans ((leOfHom g.toHom.hom.left).trans_eq h0)
        exact absurd h (by decide)
      obtain ⟨τ, hτ, rfl⟩ := exists_starCone_hom_const ha hcn hg.1
      refine NerveCone.isCoCartesianEdge_app_apex (K := (DeltaN.{u} 1)ᵒᵖ) (D := FinPtd.{u})
        (p := q) τ hq F (hstar F a ha hFq (hFc a ha)) ?_ fun X ↦ hYY _ (star a _).2 hc (hτ X)
      exact Eq.mpr (congrArg (NerveCone.IsColimitOver q)
        ((congrArg (· ≫ F) (nerveMap_const _)).trans (SSet.const_comp _ _))) (hconst _)
    · obtain ⟨τ, hτ, rfl⟩ := exists_starCone_hom ha hc hg.1
      exact NerveCone.isCoCartesianEdge_app_apex (K := (DeltaN.{u} 1)ᵒᵖ) (D := FinPtd.{u})
        (p := q) τ hq F (hstar F a ha hFq (hFc a ha)) (hstar F c hc hFq (hFc c hc))
          fun X ↦ hYY _ (star a _).2 (star c _).2 (hτ X)
  refine ⟨nerveMap (ofSemiInert σ) ≫ F, ⟨?_, fun a b g hlev hg ↦ ?_⟩,
    fun F' hF' hF'G b hb ↦ ?_, ?_⟩
  · rw [Category.assoc, hFq]
    rfl
  · rw [show (nerveMap (ofSemiInert σ) ≫ F).app _ (nerve.edgeMk g).edge =
      F.app _ (nerve.edgeMk ((ofSemiInert σ).map g)).edge from congrArg (F.app _)
        (ComposableArrows.ext₁ rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm)]
    exact hadm.2 _ _ _ ⟨hg, fun _ _ _ ↦ hlev, Or.inl hlev⟩
  · obtain ⟨H, hH₀, hH₁, hH⟩ := hunique F F' hadm hF' hF'G.symm
    let κ := nerveMap (KanExtension.cone IsInitialPart (ComposableArrows.mk₀ b))
    have : InnerFibration (show C ⟶ nerve FinPtd.{u} from q) := hq.1
    have h := NerveCone.IsColimitOver.atEnd_one_of_nerve (D := FinPtd.{u}) (p := q)
      (H := Δ[1] ◁ κ ≫ H) (by rw [atEnd_whiskerLeft, hH₀]; exact hFc b hb)
      (fun v ↦ by rw [NerveCone.component_comp]; exact hH _)
    rw [atEnd_whiskerLeft, hH₁] at h
    exact h
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    let z' : (R : SSet.{u}).obj d :=
      ⟨(nerveMap (ObjectProperty.ι _ ⋙ ofSemiInert σ)).app d z,
        fun i ↦ ((z : ComposableArrows (SemiInertOver.InitialPart σ) d.unop.len).obj i).2⟩
    refine (congrArg (fun φ ↦ φ.app d z') hFR).trans (congrArg (F₀.app d) ?_)
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

end InfinityCat.LabelledSemiInert
