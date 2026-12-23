import Canon.Lemmas.InfinityCat.CommutativeModules.DiscreteCone
import Canon.Lemmas.InfinityCat.LinearFunctors.FibredRestriction

/-!
# Values of coCartesian sections

A coCartesian section over the nerve of a discrete category is a family of objects of the fibres.
So if the coCartesian sections over a simplicial set descend to a discrete category, they are given
by their values at its objects.

## Main definitions and results

* `InfinityCat.MarkedPair.sectionsValue`: the value at a vertex.
* `InfinityCat.MarkedPair.isEquivalence_pi_lift_sectionsValue`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.MarkedPair

variable {X S K C : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {s : S _⦋0⦌}

variable (q) in
/-- The value of coCartesian sections at a vertex. -/
def sectionsValue {k : K _⦋0⦌} (h : v.app _ k = s) : sectionsOver q v ⟶ fibre q s :=
  Subcomplex.lift (lift (SSet.const k) (𝟙 _) ≫ familyOver q v) (range_le_fibre _ _ _ (by
    rw [Category.assoc, sectionFamily_comp, baseAt_fst, lift_fst_assoc, const_comp, h]))

/-- The value as an object of the total space. -/
theorem sectionsValue_ι {k : K _⦋0⦌} (h : v.app _ k = s) : sectionsValue q h ≫ (fibre q s).ι =
    lift (SSet.const k) (𝟙 _) ≫ familyOver q v :=
  Subcomplex.lift_ι _ _

/-- Restriction keeps the values of sections. -/
theorem restriction_sectionsValue {w : C ⟶ S} (r : C ⟶ K) (hr : r ≫ v = w) {c : C _⦋0⦌}
    (h : w.app _ c = s) (h' : v.app _ (r.app _ c) = s) :
    restriction q r hr ≫ sectionsValue q h = sectionsValue q h' := by
  rw [← cancel_mono (fibre q s).ι, Category.assoc, sectionsValue_ι, sectionsValue_ι]
  have e := lift (SSet.const c) (𝟙 _) ≫= restriction_family (q := q) r hr
  rw [lift_whiskerRight_assoc, const_comp] at e
  rw [← e, lift_whiskerLeft_assoc, comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp]

variable {Q : Type u} [Category.{0} Q] [IsDiscrete Q] {v : nerve Q ⟶ S} {s : Q → S _⦋0⦌}
  (h : ∀ k, v.app (op ⦋0⦌) (nerveEquiv.symm k) = s k)

include h in
/-- **CoCartesian sections over a discrete category** are families of objects of the fibres. -/
theorem isIso_pi_lift_sectionsValue [SSet.Quasicategory S] (hq : InnerFibration q) :
    IsIso (Pi.lift fun k => sectionsValue q (h k)) := by
  let F (k : Q) : SSet.{u} := fibre q (s k)
  have hF {k k' : Q} (e : k = k') (n) (t : (∏ᶜ F).obj n) :
      ((Pi.π F k).app n t).1 = ((Pi.π F k').app n t).1 := by
    subst e
    rfl
  let l : nerve Q ⊗ ∏ᶜ F ⟶ X :=
    { app n := ↾fun z => ((Pi.π F ((z.1 : ComposableArrows Q _).obj 0)).app n z.2).1
      naturality n m f := by
        ext ⟨z, t⟩
        exact (hF (IsDiscrete.eq_of_hom ((z : ComposableArrows Q _).map
          (homOfLE (Fin.zero_le _)))).symm _ _).trans
            (congrArg Subtype.val (NatTrans.naturality_apply (Pi.π F _) f t)) }
  have hl (k : Q) : lift (SSet.const (nerveEquiv.symm k)) (𝟙 _) ≫ l = Pi.π F k ≫ (fibre q _).ι := by
    ext n t
    rfl
  have hz {n : SimplexCategoryᵒᵖ} (z : (nerve Q).obj n) : z = (nerve Q).map
      (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (nerveEquiv.symm ((z : ComposableArrows Q n.unop.len).obj 0)) :=
    ComposableArrows.ext (fun i => (IsDiscrete.eq_of_hom ((z : ComposableArrows Q n.unop.len).map
      (homOfLE (Fin.zero_le i)))).symm) fun _ _ => Subsingleton.elim _ _
  have hlq : l ≫ q = fst _ _ ≫ v := by
    ext n ⟨z, t⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp q (s _)) n) _).trans ?_
    refine Eq.trans ?_ (congrArg (v.app n) (hz z)).symm
    exact (congrArg (S.map _) (h _)).symm.trans (NatTrans.naturality_apply v _ _).symm
  have hle (e : (nerve Q) _⦋1⦌) (y : (∏ᶜ F) _⦋0⦌) :
      IsCoCartesianEdge q (l.app _ (e, (∏ᶜ F).σ 0 y)) := by
    let x : (nerve Q) _⦋0⦌ := nerveEquiv.symm ((e : ComposableArrows Q 1).obj 0)
    have h₀ : e = (nerve Q).σ 0 x := (hz e).trans (congrArg
      (fun f => (nerve Q).map (Quiver.Hom.op f) x) (SimplexCategory.isTerminalZero.hom_ext
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)))
    have h₁ : (show (nerve Q ⊗ ∏ᶜ F : SSet.{u}) _⦋1⦌ from (e, (∏ᶜ F).σ 0 y)) =
        (nerve Q ⊗ ∏ᶜ F).σ 0 (x, y) := Prod.ext h₀ rfl
    exact (congrArg (IsCoCartesianEdge q) ((congrArg (l.app _) h₁).trans
      (σ_naturality_apply l 0 _))).mpr (isCoCartesianEdge_σ hq _)
  obtain ⟨ψ, hψ⟩ := exists_hom_sectionsAt (q := q) (g := fst (nerve Q) (Δ[0] : SSet.{u}) ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) l (by rw [hlq, baseAt_fst]) hle
  have hψ' (x : (nerve Q) _⦋0⦌) : ψ ≫ lift (SSet.const x) (𝟙 _) ≫ familyOver q v =
      lift (SSet.const x) (𝟙 _) ≫ l := by
    rw [← hψ, lift_whiskerLeft_assoc, comp_lift_assoc, comp_const, Category.comp_id,
      Category.id_comp]
  have hev (k : Q) : ψ ≫ sectionsValue q (h k) = Pi.π F k := (cancel_mono (fibre q _).ι).1
    ((congrArg (ψ ≫ ·) (sectionsValue_ι (h k))).trans ((hψ' _).trans (hl k)))
  refine ⟨ψ, sectionsAt_hom_ext ?_, Pi.hom_ext _ _ fun k => ?_⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hψ, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
    ext n ⟨z, t⟩
    refine (congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Pi.lift_π (fun k => sectionsValue q (h k)) _) n) t)).trans ?_
    exact congrArg (fun z => (familyOver q v).app n (z, t)) (hz z).symm
  · rw [Category.assoc, Pi.lift_π, Category.id_comp]
    exact hev k

include h in
/-- If coCartesian sections descend to a discrete category, they are given by their values. -/
theorem isEquivalence_pi_lift_sectionsValue [SSet.Quasicategory S] (hq : InnerFibration q)
    {w : K ⟶ S} {r : nerve Q ⟶ K} (hr : r ≫ w = v) (hd : Descends q w r)
    (h' : ∀ k, w.app _ (r.app (op ⦋0⦌) (nerveEquiv.symm k)) = s k) :
    IsEquivalence (Pi.lift fun k => sectionsValue q (h' k)) := by
  have e : (Pi.lift fun k => sectionsValue q (h' k)) =
      restriction q r hr ≫ Pi.lift fun k => sectionsValue q (h k) := Pi.hom_ext _ _ fun k => by
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    exact (restriction_sectionsValue r hr (h k) (h' k)).symm
  have := isIso_pi_lift_sectionsValue h hq
  have := quasicategory_sectionsOver hq v
  have := quasicategory_of_iso (asIso (Pi.lift fun k => sectionsValue q (h k)))
  exact e ▸ ((descends_iff_isEquivalence hr).1 hd).comp (isEquivalence_of_isIso _)

end InfinityCat.MarkedPair
