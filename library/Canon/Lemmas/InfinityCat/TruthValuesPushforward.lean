/-
Active pushforwards of algebras of predicates on boxes in pullbacks of the truth values.
-/
import Canon.Lemmas.InfinityCat.TruthValuesTensor

/-!
# Active pushforwards of algebras of predicates on boxes

In a pullback of the symmetric monoidal infinity-category of truth values along the nerve of the
cut functor, the algebra of a monotone predicate on boxes restricts along every functor to the
objects over `I` to an algebra, and the truth value of an active pushforward to the underlying
infinity-category is the disjunction of the family that is pushed forward.

## Main results

* `InfinityCat.IsThin.val_iff`: two valuations that present a simplicial set as the nerve of
  the poset of all truth values agree.
* `InfinityCat.PropFam.isDeltaAlg_nerveMap_comp_boxAlg`: the restriction of the algebra of a
  monotone predicate on boxes is an algebra.
* `InfinityCat.PropFam.exists_isActivePushforward_boxAlg`: its active pushforward along a cocone
  of active morphisms from the corolla.
* `InfinityCat.PropFam.fibreVal_iff_of_isActivePushforward`: the truth value of an active
  pushforward.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Two valuations that present a simplicial set as the nerve of the poset of all truth values
agree: the vertices of value false are the strongly initial ones. -/
theorem IsThin.val_iff {Q : SSet.{u}} {val val' : Q _⦋0⦌ → Prop}
    (hQ : IsThin Q val fun _ => True) (hQ' : IsThin Q val' fun _ => True) (x : Q _⦋0⦌) :
    val x ↔ val' x := by
  have key : ∀ {v : Q _⦋0⦌ → Prop}, IsThin Q v (fun _ => True) →
      ∀ y, IsStronglyInitial y ↔ ¬ v y := by
    intro v hv y
    obtain ⟨f, hf⟩ := hv.2.2.2 Δ[0] (fun _ => False) (fun _ => trivial) (fun _ h => h)
    exact (hv.isStronglyInitial_iff y).trans
      ⟨fun h hy => (hf (stdSimplex.obj₀Equiv.symm 0)).1 (h _ hy), fun h z hy => absurd hy h⟩
  exact not_iff_not.1 ((key hQ x).symm.trans (key hQ' x))

namespace PropFam

section Pull

variable {B : Type u} [Category.{0} B] {Φ : B ⥤ FinPtd.{u}} {C : SSet.{u}}
  {t : C ⟶ nerve PropFam.{u}} {r : C ⟶ nerve B} (sq : IsPullback t r proj.{u} (baseMap Φ))
  {J J' : Type u} [Category.{0} J] [Category.{0} J']

/-- The map given by families of propositions over a functor `G`, restricted along the nerve
of a functor `U`, is the map given by the restricted families over `U ⋙ G`. -/
theorem nerveMap_comp_pullMap (U : J' ⥤ J) (G : J ⥤ B)
    (fam : ∀ j, Fin (Φ.obj (G.obj j)).card → Prop)
    (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'), Φ.map (G.map f) a = some a' → fam j a → fam j' a') :
    nerveMap U ≫ pullMap sq G fam hfam =
      pullMap sq (U ⋙ G) (fun j => fam (U.obj j)) fun f a a' h => hfam (U.map f) a a' h := by
  refine pull_hom_ext sq ?_ fun k => ?_
  · exact (Category.assoc _ _ _).trans
      ((congrArg (nerveMap U ≫ ·) (pullMap_comp_snd sq G fam hfam)).trans
        (pullMap_comp_snd sq (U ⋙ G) _ _).symm)
  · obtain ⟨j, rfl⟩ := ComposableArrows.mk₀_surjective k
    exact ((congrArg ((pullMap sq G fam hfam).app _) (nerveMap_app_mk₀ U j)).trans
      (pullMap_app_mk₀ sq G fam hfam _)).trans (pullMap_app_mk₀ sq (U ⋙ G)
        (fun j => fam (U.obj j)) (fun f a a' h => hfam (U.map f) a a' h) j).symm

end Pull

section Box

variable {n : ℕ} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n)) {I : Fin n → SimplexCategory}
  {Pval : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop}
  (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ')
  {J : Type u} [Category.{0} J]

/-- The algebra of a monotone predicate on boxes, restricted along the nerve of a functor `U`
to the objects over `I`, is an algebra over the map that forgets the morphism to `I`. -/
theorem isDeltaAlg_nerveMap_comp_boxAlg (U : J ⥤ (Over (DeltaN.of.{u} I))ᵒᵖ) :
    IsDeltaAlg (nerveMap (U ⋙ (Over.forget (DeltaN.of.{u} I)).op)) p
      (nerveMap U ≫ boxAlg sq I Pval hmono) := by
  refine ⟨(Category.assoc _ _ _).trans
    (congrArg (nerveMap U ≫ ·) (isDeltaAlg_boxAlg sq hmono).1), fun e _ hin => ?_⟩
  obtain ⟨j, j', f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (isDeltaAlg_boxAlg sq hmono).2 _
    ((congrArg (IsCoCartesianEdge (NDelta.overProj I)) (nerveMap_app_mk₁ U f)).mpr
      (isCoCartesianEdge_nerveMap_over_forget_op _ (U.map f))) hin

/-- The algebra of a monotone predicate on boxes, restricted along the nerve of a functor `U`
to the objects over `I`, has an active pushforward along every cocone of active morphisms from
the corolla to the values of `U`, when the predicate holds at a cell of each value exactly
when the truth value `Q` holds: a map from the cylinder that restricts to the restricted
algebra over the vertex `0` and is constant at the vertex of `Q` over the vertex `1`. -/
theorem exists_isActivePushforward_boxAlg (U : J ⥤ (Over (DeltaN.of.{u} I))ᵒᵖ)
    (γ : U ⋙ (Over.forget (DeltaN.of.{u} I)).op ⟶
      (Functor.const J).obj (op (DeltaN.corolla.{u} n)))
    (hγ : ∀ j, DeltaN.IsActive (γ.app j).unop) (Q : Prop)
    (hQ : ∀ j, Q ↔ ∃ a, boxFam I Pval (U.obj j) a) :
    ∃ G : nerve J ⊗ Δ[1] ⟶ C, IsActivePushforward p G ∧
      ι₀ ≫ G = nerveMap U ≫ boxAlg sq I Pval hmono ∧
        ι₁ ≫ G =
          const (pullVertex (Φ := DeltaN.cut n) sq (op (DeltaN.corolla n)) fun _ => Q) := by
  obtain ⟨G, hG, h₀, h₁⟩ := exists_isActivePushforward_pullMap sq
    (U ⋙ (Over.forget (DeltaN.of.{u} I)).op) (fun j => boxFam I Pval (U.obj j))
    (fun f a a' h => boxFam_mono hmono (U.map f) a a' h) γ hγ Q hQ
  exact ⟨G, hG, h₀.trans (nerveMap_comp_pullMap (Φ := DeltaN.cut n) sq U _ _ _).symm, h₁⟩

end Box

section Value

variable {n : ℕ} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n)) {K : SSet.{u}}

/-- The truth value of an active pushforward to the underlying infinity-category: if a map
from the cylinder whose edges are coCartesian over active edges sends the vertex `k` to the
vertex of a family `q` over the vertex `0`, and to the vertex `d k` of the underlying
infinity-category over the vertex `1`, then the truth value of `d k` is the disjunction of the
members of `q`. -/
theorem fibreVal_iff_of_isActivePushforward {G : K ⊗ Δ[1] ⟶ C} (hG : IsActivePushforward p G)
    {d : K ⟶ (deltaUnderlying n p : SSet.{u})} (h₁ : ι₁ ≫ G = d ≫ (deltaUnderlying n p).ι)
    (k : K _⦋0⦌) {b : (DeltaN.{u} n)ᵒᵖ} (q : Fin ((DeltaN.cut.{u} n).obj b).card → Prop)
    (h₀ : (ι₀ ≫ G).app _ k = pullVertex (Φ := DeltaN.cut n) sq b q) :
    fibreVal t (op (DeltaN.corolla n)) (d.app _ k) ↔ ∃ a, q a := by
  have hsrc : C.δ 1 (yonedaEquiv (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ G)) =
      pullVertex (Φ := DeltaN.cut n) sq b q := (δ_one_component G k).trans h₀
  have htgt : C.δ 0 (yonedaEquiv (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ G)) =
      (d.app _ k).1 :=
    (δ_zero_component G k).trans (congrArg (fun φ => φ.app (op ⦋0⦌) k) h₁)
  obtain ⟨b', f, q', hf, hq'v, hq'⟩ := exists_eq_pullVertex_of_isCoCartesianEdge
    (Φ := DeltaN.cut n) sq _ (hG k).1 hsrc
  have hz := htgt.symm.trans hq'v
  have hb' : b' = op (DeltaN.corolla.{u} n) :=
    congrArg (fun s : ComposableArrows (DeltaN.{u} n)ᵒᵖ 0 => s.obj 0)
      ((snd_pullVertex (Φ := DeltaN.cut n) sq b' q').symm.trans
        ((congrArg (p.app _) hz.symm).trans
          ((vertex_mem_fibre_iff p _ _).1 (d.app (op ⦋0⦌) k).2)))
  subst hb'
  have hact : DeltaN.IsActive f.unop := (congrArg NDelta.IsActiveEdge hf).mp (hG k).2
  refine (fibreVal_iff_of_eq_pullVertex sq _ q' hz).trans ⟨?_, ?_⟩
  · rintro ⟨a', ha'⟩
    obtain ⟨a, -, ha⟩ := (hq' a').1 ha'
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 (DeltaN.cut_map_ne_none_of_isActive hact a)
    exact ⟨a', (hq' a').2 ⟨a, ha', ha⟩⟩

end Value

end PropFam

end InfinityCat
