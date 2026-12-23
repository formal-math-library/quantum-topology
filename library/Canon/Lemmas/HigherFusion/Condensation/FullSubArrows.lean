import Canon.HigherFusion.Condensation.Free
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.LoopingReplacement

/-!
# The arrows of a full subobject

The inclusion of a full subobject is componentwise, and an arrow lies in the full subobject as
soon as both of its ends do. Paths to an object of the subobject stay in it, so the inclusion
induces isomorphisms of all spaces of arrows.

## Main results

* `HigherFusion.Condensation.isIso_hoPullback_map_of_isPullback`
* `HigherFusion.Condensation.isIso_homSpaceMap_fullSubι`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

section HoPullback

variable {A B C A' B' C' : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'} {g' : B' ⟶ C'}

/-- A map of cospans whose middle part is a componentwise inclusion and whose first part is the
preimage of that inclusion induces an isomorphism of homotopy fibre products: paths to the image
stay in it. -/
theorem isIso_hoPullback_map_of_isPullback (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C')
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') [IsIso β] (hγ : IsComponentwiseMono γ)
    (sq : IsPullback α f f' γ) : IsIso (hoPullback.map α β γ hf hg) := by
  let W := hoPullback f' g'
  let p : W ⟶ pathSpace C' := hoPullback.path f' g'
  let b : W ⟶ B := hoPullback.snd f' g' ≫ inv β
  have hb : b ≫ β = hoPullback.snd f' g' := by simp [b]
  have hp : pathSpace.incl W 1 ≫ MonoidalClosed.uncurry p = (b ≫ g) ≫ γ := by
    rw [← pathSpace.comp_ev, ← hoPullback.condition₁, Category.assoc, hg, reassoc_of% hb]
  obtain ⟨δ, hδ⟩ := hγ.exists_lift_homotopy _ _ hp
  let q : W ⟶ pathSpace C := MonoidalClosed.curry δ
  have hq : q ≫ (ihom Δ[1]).map γ = p := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hδ]
  have hev : ∀ i : Fin 2, (q ≫ pathSpace.ev C i) ≫ γ = p ≫ pathSpace.ev C' i := fun i => by
    rw [← hq, Category.assoc, Category.assoc, ← pathSpace.map_ev]
  have ha : hoPullback.fst f' g' ≫ f' = (q ≫ pathSpace.ev C 0) ≫ γ :=
    (hoPullback.condition₀ f' g').trans (hev 0).symm
  have h₁ : b ≫ g = q ≫ pathSpace.ev C 1 := hγ.eq_of_comp <| by
    rw [hev, Category.assoc, hg, reassoc_of% hb, hoPullback.condition₁]
  refine ⟨hoPullback.mk (sq.lift _ _ ha) b q (sq.lift_snd _ _ _) h₁, ?_, ?_⟩
  · have hpath : (hoPullback.map α β γ hf hg ≫ q) ≫ (ihom Δ[1]).map γ =
        hoPullback.path f g ≫ (ihom Δ[1]).map γ := by
      rw [Category.assoc, hq, hoPullback.map_path]
    have hq' : hoPullback.map α β γ hf hg ≫ q = hoPullback.path f g :=
      MonoidalClosed.uncurry_injective <| hγ.eq_of_comp <| by
        rw [← MonoidalClosed.uncurry_natural_right, hpath, MonoidalClosed.uncurry_natural_right]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · refine sq.hom_ext ?_ ?_
      · simp
      · simp only [Category.assoc, hoPullback.mk_fst_assoc, Category.id_comp, sq.lift_snd]
        rw [reassoc_of% hq', hoPullback.condition₀]
    · simp [b]
    · rw [Category.assoc, hoPullback.mk_path, hq', Category.id_comp]
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · simp
    · simp [hb]
    · simp [hq, p]

end HoPullback

variable {n : ℕ}

/-- The inclusion of a full subobject is componentwise. -/
theorem isComponentwiseMono_fullSubι (X : NUpleSimplicialSpace.{u} n)
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsComponentwiseMono ((fullSubι X S).app K) := by
  refine ⟨fun L _ _ h => Subtype.ext h, fun L s v ⟨b, hb⟩ => ?_⟩
  refine ⟨⟨s, fun w => mem_componentsSubcomplex_of_vertex (v.toOrderHom 0) ?_⟩, rfl⟩
  have hb' := b.2 w
  rw [show b.1 = (X.obj K).map v.op s from hb] at hb'
  have h := mem_componentsSubcomplex_zero.1 hb'
  rw [NatTrans.naturality_apply (X.map w.op), SimplexCategory.eq_const_of_zero v] at h
  exact h

/-- An arrow lies in the full subobject exactly when both of its ends do. -/
theorem isPullback_ends_fullSubι (X : NUpleSimplicialSpace.{u} (n + 1))
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex (n + 1)))))) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsPullback (((curryMap (fullSubι X S)).app (op ⦋1⦌)).app k) ((fullSub X S).ends.app k)
      (X.ends.app k)
      (((curryMap (fullSubι X S)).app (op ⦋0⦌) ⊗ₘ (curryMap (fullSubι X S)).app (op ⦋0⦌)).app
        k) := by
  have w := (congrArg (fun t => t.app k) (ends_comp_tensorHom (fullSubι X S))).symm
  refine IsPullback.of_forall_isPullback_app fun L => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact congrArg (fun t => t.app L) w
  · rintro x y ⟨h, -⟩
    exact Subtype.ext h
  · intro z p h
    refine ⟨⟨z, fun v => ?_⟩, rfl, ?_⟩
    · -- a vertex of an index `(1, k)` is one of one of its ends
      let v' : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, k.unop) :=
        fun i => Fin.cases (motive := fun i => ⦋0⦌ ⟶ (consFunctor n).obj (⦋0⦌, k.unop) i)
          (𝟙 _) (fun i => v i.succ) i
      let φ (j : Fin 2) : (consFunctor n).obj (⦋0⦌, k.unop) ⟶ (consFunctor n).obj (⦋1⦌, k.unop) :=
        (consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 k.unop) :
          ((⦋0⦌, k.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, k.unop))
      have hv : ∀ j, v 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ j → v = v' ≫ φ j := fun j hj => by
        funext i
        induction i using Fin.cases with
        | zero => exact hj.trans (Category.id_comp _).symm
        | succ i => exact (Category.comp_id (v i.succ)).symm
      obtain ⟨j, hj⟩ : ∃ j, v 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ j :=
        ⟨_, SimplexCategory.eq_const_of_zero (v 0)⟩
      have e : ∀ (q : ((fullSub X S).curry.obj (op ⦋0⦌)).obj k |>.obj L),
          (X.map (φ j).op).app L z = q.1 → (X.map v.op).app L z ∈
            (componentsSubcomplex (X.obj (op (zeroIndex (n + 1)))) S).obj L := fun q hq => by
        rw [hv j hj, op_comp, X.map_comp]
        exact (congrArg ((X.map v'.op).app L) hq).symm ▸ q.2 v'
      fin_cases j
      · exact e p.1 (congrArg Prod.fst h)
      · exact e p.2 (congrArg Prod.snd h)
    · exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- **Fullness.** The inclusion of a full subobject induces isomorphisms of spaces of arrows. -/
instance isIso_homSpaceMap_fullSubι (X : NUpleSimplicialSpace.{u} (n + 1))
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex (n + 1)))))) (x y : (fullSub X S).Obj) :
    IsIso (homSpaceMap (fullSubι X S) x y) := by
  have h : ∀ k, IsIso ((homSpaceMap (fullSubι X S) x y).app k) := fun k => by
    dsimp only [homSpaceMap, hoPullbackFunctor.map]
    have : IsIso (NatTrans.app
        (𝟙 ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}))) k) :=
      inferInstanceAs (IsIso (𝟙 _))
    exact isIso_hoPullback_map_of_isPullback _ _ _ _ _
      (IsComponentwiseMono.tensorHom (isComponentwiseMono_fullSubι X S _)
        (isComponentwiseMono_fullSubι X S _))
      (isPullback_ends_fullSubι X S k)
  exact NatIso.isIso_of_isIso_app _

end HigherFusion.Condensation
