import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.RightComplete.CompletionTStructure
import Canon.Lemmas.InfinityCat.RightComplete.SeparatedTStructure

/-!
# Countable coproducts in the right completion

Let a stable infinity-category with a t-structure have countable coproducts, and let its
coconnective part be closed under them.  Then the right completion has countable coproducts, and
they are computed term by term.

## Main results

* `InfinityCat.RightCompleteness.hasCoproductsOfShape_nat_and_isClosed`: coproducts in the homotopy
  category.
* `InfinityCat.RightCompleteness.exists_isColimitCocone_rightCompletion`: coproducts in the right
  completion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.RightCompleteness

open DiscreteDiagram (sset)

variable {C : SSet.{u}}

/-- The edges of a colimit cocone on a sequence of objects form a coproduct in the homotopy
category. -/
theorem nonempty_isColimit_cofan [Quasicategory C] {h : sset (ULift.{u} ℕ) ⊗ Δ[1] ⟶ C}
    {x : C _⦋0⦌} (hh : IsColimitCocone h x) {a : ℕ → C _⦋0⦌} (c : ∀ n, Edge (a n) x)
    (hc : ∀ n, (c n).edge = SSet.yonedaEquiv
      (lift (SSet.const (ULift.up n : (sset (ULift.{u} ℕ)) _⦋0⦌)) (𝟙 Δ[1]) ≫ h)) :
    Nonempty (Limits.IsColimit (Limits.Cofan.mk (hoObj x) fun n =>
      (Truncated.HomotopyCategory.homMk (c n).toTruncated : hoObj (a n) ⟶ hoObj x))) := by
  obtain rfl : (fun n => (ι₀ ≫ h).app _ (ULift.up n)) = a := funext fun n =>
    (DiscreteDiagram.leg hh (ULift.up n)).src_eq.symm.trans
      ((congrArg (C.δ 1) (hc n).symm).trans (c n).src_eq)
  obtain rfl : (fun n => DiscreteDiagram.leg hh (ULift.up n)) = c :=
    funext fun n => SSet.Edge.ext (hc n).symm
  obtain ⟨L⟩ := DiscreteDiagram.nonempty_isColimit_cofan hh
  exact ⟨Limits.Cofan.IsColimit.mk _ (fun t => Limits.Cofan.IsColimit.desc L fun n => t.inj n.down)
    (fun t n => Limits.Cofan.IsColimit.fac L _ (ULift.up n))
    fun t m hm => Limits.Cofan.IsColimit.hom_ext L _ _ fun n =>
      (hm n.down).trans (Limits.Cofan.IsColimit.fac L (fun n => t.inj n.down) n).symm⟩

/-- If sequences of objects have colimits, the homotopy category has countable coproducts, and a
class of objects closed under the former is closed under the latter. -/
theorem hasCoproductsOfShape_nat_and_isClosed [Quasicategory C]
    (W : ObjectProperty (hoFunctor.obj C)) [W.IsClosedUnderIsomorphisms]
    (H : ∀ p : sset (ULift.{u} ℕ) ⟶ C, ∃ h x, ι₀ ≫ h = p ∧ IsColimitCocone h x ∧
      ((∀ n, W (hoObj (p.app _ n))) → W (hoObj x))) :
    Limits.HasCoproductsOfShape ℕ (hoFunctor.obj C) ∧
      W.IsClosedUnderColimitsOfShape (Discrete ℕ) := by
  have key (X : ℕ → hoFunctor.obj C) : ∃ c : Limits.Cofan X, Nonempty (Limits.IsColimit c) ∧
      ((∀ n, W (X n)) → W c.pt) := by
    obtain ⟨h, x, h₀, hh, hW⟩ := H (DiscreteDiagram.hom fun n => (X n.down).as.as)
    have e (n : ℕ) : (ι₀ ≫ h).app _ (ULift.up n : (sset (ULift.{u} ℕ)) _⦋0⦌) = (X n).as.as :=
      (congrArg (fun φ => φ.app (op ⦋0⦌) (ULift.up n)) h₀).trans (DiscreteDiagram.hom_app_zero _ _)
    exact ⟨_, nonempty_isColimit_cofan hh
      (fun n => (DiscreteDiagram.leg hh (ULift.up n)).ofEq (e n) rfl) fun _ => rfl, fun hX =>
        hW fun n => (DiscreteDiagram.hom_app_zero (fun n => (X n.down).as.as) n).symm ▸ hX n.down⟩
  refine ⟨⟨fun F => ?_⟩, ⟨fun Z hZ => ?_⟩⟩
  · obtain ⟨c, ⟨L⟩, -⟩ := key fun n => F.obj ⟨n⟩
    have : Limits.HasColimit (Discrete.functor fun n => F.obj ⟨n⟩) := ⟨⟨c, L⟩⟩
    exact Limits.hasColimit_of_iso (F := Discrete.functor fun n => F.obj ⟨n⟩) Discrete.natIsoFunctor
  · obtain ⟨hZ⟩ := hZ
    obtain ⟨c, ⟨L⟩, hc⟩ := key fun n => hZ.diag.obj ⟨n⟩
    exact W.prop_of_iso (L.coconePointsIsoOfNatIso hZ.isColimit Discrete.natIsoFunctor.symm)
      (hc fun n => hZ.prop_diag_obj ⟨n⟩)

variable {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q)
  (hC : HasColimitsOfShape (sset (ULift.{u} ℕ)) C)
  (hQ : ∀ (c : sset (ULift.{u} ℕ) ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), IsColimitCocone c x →
    (∀ n, (ι₀ ≫ c).app _ n ∈ Q) → x ∈ Q)
include h hC hQ

/-- **A coproduct of truncation towers**, taken term by term, is a truncation tower. -/
theorem mem_truncationTowers_of_isColimitCocone
    {c : sset (ULift.{u} ℕ) ⊗ Δ[1] ⟶ (ihom (nerve (ULift.{u} ℤ))).obj C}
    {x : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌} (hc : ι₁ ≫ c = SSet.const x)
    (hk : ∀ k, IsColimitCocone (c ≫ SSet.evalAt C k) ((SSet.evalAt C k).app _ x))
    (hc₀ : ∀ n : (sset (ULift.{u} ℕ)) _⦋0⦌, (ι₀ ≫ c).app _ n ∈ truncationTowers P Q) :
    x ∈ truncationTowers P Q := by
  have hst := h.isStableCategory
  have := hst.quasicategory
  let := hoPreadditive hst
  let := suspensionHasShift hst
  have := hasZeroObject_hoFunctor hst.exists_zero
  have hadd := additive_shiftFunctor_hoFunctor hst
  let φ := suspensionShiftIso hst
  let := cofiberPretriangulated hst φ
  obtain ⟨t, ht, ht'⟩ := h.exists_homotopy_tStructure (φ := φ) fun T => Iff.rfl
  obtain ⟨_, _⟩ := hasCoproductsOfShape_nat_and_isClosed (t.ge 0) fun p => by
    obtain ⟨c, x, h₀, hc⟩ := hC p
    exact ⟨c, x, h₀, hc, fun hp => (ht' x).2 (hQ c x hc fun n => h₀ ▸ (ht' _).1 (hp n))⟩
  have := isClosedUnderColimitsOfShape_ge t
  obtain rfl : {x | t.le 0 (hoObj x)} = P := Set.ext ht
  let θ (n : ℕ) := lift (SSet.const (ULift.up n : (sset (ULift.{u} ℕ)) _⦋0⦌)) (𝟙 Δ[1]) ≫ c
  have hend (n : ℕ) (i : Fin 2) {v} (hv : (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (θ n))).app _
      (stdSimplex.obj₀Equiv.symm i) = v) : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        MonoidalClosed.uncurry (θ n) = homOfVertex v := by
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry, ← hv, Equiv.symm_apply_apply,
      InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex]
  have h₀ (n : ℕ) := hend n 0 ((yonedaEquiv_symm_app_vertex_zero _).trans (δ_one_component c _))
  have h₁ (n : ℕ) := hend n 1 ((yonedaEquiv_symm_app_vertex_one _).trans
    ((δ_zero_component c _).trans (by rw [hc, SSet.const_app_vertex])))
  have hcof (k) := nonempty_isColimit_cofan (evalAt_app_eq_homOfVertex_app x k ▸ hk k)
    (fun n => MapEdge.component _ (h₀ n) (h₁ n) k) fun n =>
      congrArg SSet.yonedaEquiv ((comp_evalAt (θ n) k).symm.trans (Category.assoc _ _ _))
  refine mem_truncationTowers_iff.2 fun {k l} e => ?_
  have hG (n : ℕ) := (isTruncationEdge_iff_bijective h _ _).1
    (mem_truncationTowers_iff.1 (hc₀ (ULift.up n)) e)
  rw [isTruncationEdge_iff_bijective h, connectiveFrom_neg_le_eq φ hst t]
  rw [connectiveFrom_neg_le_eq φ hst t] at hG
  obtain ⟨L⟩ := hcof k
  obtain ⟨L'⟩ := hcof l
  exact (bijective_comp_of_isColimit t L L' (fun n => homMk_component_square _ (h₀ n) (h₁ n) e)
    (fun n => (hG n).1) fun n W hW => (hG n).2 W.as.as hW).imp_right fun H w hw => H _ hw

/-- **Countable coproducts in the right completion** are computed term by term. -/
theorem exists_isColimitCocone_rightCompletion
    (p : sset (ULift.{u} ℕ) ⟶ (rightCompletion C P Q : SSet.{u})) :
    ∃ c x, ι₀ ≫ c = p ∧ IsColimitCocone c x ∧
      ((∀ n, p.app _ n ∈ termMembers P Q Q) → x ∈ termMembers P Q Q) := by
  have := h.isStableCategory.quasicategory
  obtain ⟨c, x, hc₀, hc, hk⟩ := exists_isColimitCocone_evalAt (p ≫ (rightCompletion C P Q).ι)
    fun k => hC _
  have hp (n) : (ι₀ ≫ c).app _ n = (p.app _ n).1 := congrArg (fun φ => φ.app (op ⦋0⦌) n) hc₀
  have hx : x ∈ truncationTowers P Q := mem_truncationTowers_of_isColimitCocone h hC hQ hc.1 hk
    fun n => hp n ▸ (vertex_mem_fullSubcomplex_iff _).1 (p.app _ n).2
  have hmem : ∀ v, c.app (op ⦋0⦌) v ∈ truncationTowers P Q := by
    rintro ⟨n, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · refine (congrArg (· ∈ truncationTowers P Q) ?_).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 (p.app _ n).2)
      exact (congrArg (fun t => c.app (op ⦋0⦌) (n, t))
        (SSet.const_app_vertex _ n).symm).trans (hp n)
    · refine (congrArg (· ∈ truncationTowers P Q) ?_).mpr hx
      exact (congrArg (fun t => c.app (op ⦋0⦌) (n, t)) (SSet.const_app_vertex _ n).symm).trans
        ((congrArg (fun φ => φ.app (op ⦋0⦌) n) hc.1).trans (SSet.const_app_vertex _ _))
  let c' : sset (ULift.{u} ℕ) ⊗ Δ[1] ⟶ (rightCompletion C P Q : SSet.{u}) :=
    Subcomplex.lift c (range_le_fullSubcomplex _ hmem)
  have hc' : c' ≫ (rightCompletion C P Q).ι = c := Subcomplex.lift_ι _ _
  refine ⟨c', ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩, ?_,
    isColimitCocone_of_comp_fullSubcomplex_ι _ _ (hc' ▸ hc), fun hpQ k => hQ _ _ (hk k) fun n => ?_⟩
  · rw [← cancel_mono (rightCompletion C P Q).ι, Category.assoc, hc', hc₀]
  · exact (congrArg (fun v => (SSet.evalAt C k).app _ v ∈ Q) (hp n)).mpr (hpQ n k)

end InfinityCat.RightCompleteness
