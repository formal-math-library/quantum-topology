import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.LanglandsTheory.HeckeValueFamilies

/-!
# Values of actions and of the unit in small families

A source with edges over an operation to two unrelated ends has none of them as a value; a colour
whose edge over the Hecke map and whose edge over the projection end at different objects does
not act as the unit; an object with a colour is not without points.

## Main results

* `LanglandsTheory.HeckeValueExamples.le_of_isLocallyCoCartesianEdge`: a value is below every edge
  over its operation, for a monotone invariant.
* `LanglandsTheory.HeckeValueExamples.not_hasActionValues_twoEnds`.
* `LanglandsTheory.HeckeValueExamples.not_isUnitalAt_span`.
* `LanglandsTheory.HeckeValueExamples.not_isWithoutPoints_heckeObject`.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsTheory.HeckeValueExamples

/-- An object with a colour is not without points, whatever the labels of its module. -/
theorem not_isWithoutPoints_heckeObject :
    ¬ IsWithoutPoints (ComposableArrows.mk₀ (HeckeActionOperad.heckeObject.{u + 1} 0)) :=
  fun h => Nat.one_ne_zero h.1

/-- A locally coCartesian edge ends below every edge with the same source and image, measured by
a map to the nerve of a preorder. -/
theorem le_of_isLocallyCoCartesianEdge {A S : SSet.{u + 1}} {P : Type (u + 1)} [Preorder P]
    {q : A ⟶ S} (g : A ⟶ nerve P) {e s : A _⦋1⦌} (he : IsLocallyCoCartesianEdge q e)
    (hs : q.app _ s = q.app _ e) (h₀ : A.δ 1 s = A.δ 1 e) :
    (g.app _ (A.δ 0 e)).obj 0 ≤ (g.app _ (A.δ 0 s)).obj 0 := by
  let f : Δ[1] ⟶ S := SSet.yonedaEquiv.symm (q.app _ e)
  let π : pullback q f ⟶ A := pullback.fst _ _
  let s' : (pullback q f) _⦋1⦌ := SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm s) (𝟙 _)
    (by rw [Category.id_comp, SSet.yonedaEquiv_symm_comp, hs]))
  let ι : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  have hπ : ∀ (w : A _⦋1⦌) hw, π.app _ (SSet.yonedaEquiv
      (pullback.lift (SSet.yonedaEquiv.symm w) (𝟙 Δ[1]) hw : Δ[1] ⟶ pullback q f)) = w :=
    fun w hw => by rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hsnd : ∀ (w : A _⦋1⦌) hw, (pullback.snd q f).app _ (SSet.yonedaEquiv
      (pullback.lift (SSet.yonedaEquiv.symm w) (𝟙 Δ[1]) hw : Δ[1] ⟶ pullback q f)) = ι :=
    fun w hw => by rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  have hd : (pullback q f).δ 1 s' = (pullback q f).δ 1 (edgeOverImage q e) := by
    refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_) <;>
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] <;>
        refine congrArg _ ((SSet.δ_naturality_apply _ 1 _).trans ?_)
    · refine Eq.trans ?_ (SSet.δ_naturality_apply _ 1 _).symm
      rw [edgeOverImage]
      exact (congrArg _ (hπ s _)).trans (h₀.trans (congrArg _ (hπ e _)).symm)
    · refine Eq.trans ?_ (SSet.δ_naturality_apply _ 1 _).symm
      rw [edgeOverImage]
      exact (congrArg _ (hsnd s _)).trans (congrArg _ (hsnd e _)).symm
  obtain ⟨σ, hσ₂, hσ₁, -⟩ := IsCoCartesianEdge.exists_two_simplex he s' hd
    ((Δ[1] : SSet.{u + 1}).σ 1 ι)
    ((δ_comp_σ_succ_apply 1 ι).trans (hsnd e _).symm)
    ((δ_comp_σ_self_apply 1 ι).trans (hsnd s _).symm)
  let t : ComposableArrows P 2 := g.app _ (π.app _ σ)
  have t₂ : (nerve P).δ 2 t = g.app _ e := by
    refine (SSet.δ_naturality_apply g 2 _).symm.trans (congrArg _ ?_)
    refine (SSet.δ_naturality_apply π 2 σ).symm.trans ?_
    rw [hσ₂]
    exact hπ e _
  have t₁ : (nerve P).δ 1 t = g.app _ s := by
    refine (SSet.δ_naturality_apply g 1 _).symm.trans (congrArg _ ?_)
    refine (SSet.δ_naturality_apply π 1 σ).symm.trans ?_
    rw [hσ₁]
    exact hπ s _
  have o₁ : t.obj 1 = (g.app _ (A.δ 0 e)).obj 0 :=
    (congrArg (fun c : ComposableArrows P 1 => c.obj 1) t₂).trans
      (congrArg (fun c : ComposableArrows P 0 => c.obj 0) (SSet.δ_naturality_apply g 0 e)).symm
  have o₂ : t.obj 2 = (g.app _ (A.δ 0 s)).obj 0 :=
    (congrArg (fun c : ComposableArrows P 1 => c.obj 1) t₁).trans
      (congrArg (fun c : ComposableArrows P 0 => c.obj 0) (SSet.δ_naturality_apply g 0 s)).symm
  exact o₁ ▸ o₂ ▸ leOfHom (t.map' 1 2)

/-! ### Two unrelated ends -/

/-- **But none of them is a value**, so this family has no values of actions. -/
theorem not_hasActionValues_twoEnds : ¬ HasActionValues twoEnds.proj.{u} := by
  intro h
  let o : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌ :=
    ComposableArrows.mk₀ (HeckeActionOperad.heckeObject 0)
  have ho : ∀ j, o ≠ ComposableArrows.mk₀ (HeckeActionOperad.moduleObject j) := fun j e =>
    Nat.one_ne_zero (congrArg
      (fun o : ComposableArrows HeckeActionOperad.{u + 1} 0 => (o.obj 0).points.index.card) e)
  let x : (twoEnds.{u} : SSet.{u + 1}) _⦋0⦌ := ⟨(o, nerveEquiv.symm start),
    (vertex_mem_fullSubcomplex_iff _).2 (iff_of_true ho rfl)⟩
  let f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌ :=
    ComposableArrows.mk₁ (HeckeActionOperad.heckeMap 0)
  have f₁ : (nerve HeckeActionOperad.{u + 1}).δ 1 f = twoEnds.proj.app _ x :=
    ComposableArrows.ext₀ rfl
  have f₀ : (nerve HeckeActionOperad.{u + 1}).δ 0 f =
      ComposableArrows.mk₀ (HeckeActionOperad.moduleObject 1) := ComposableArrows.ext₀ rfl
  obtain ⟨e, e₁, ef, he⟩ := h x f 1 ho f₁ f₀
  obtain ⟨a, a₁, af, ac⟩ := exists_edge_to x f 1 ho f₁ f₀ fstEnd (by decide)
  obtain ⟨b, b₁, bf, bc⟩ := exists_edge_to x f 1 ho f₁ f₀ sndEnd (by decide)
  have la := le_of_isLocallyCoCartesianEdge twoEnds.endMap he (af.trans ef.symm)
    (a₁.trans e₁.symm)
  have lb := le_of_isLocallyCoCartesianEdge twoEnds.endMap he (bf.trans ef.symm)
    (b₁.trans e₁.symm)
  rw [ac] at la
  rw [bc] at lb
  have hend : (twoEnds.endMap.app _ ((twoEnds.{u} : SSet.{u + 1}).δ 0 e)).obj 0 ≠ start := by
    refine fun hs => ((vertex_mem_fullSubcomplex_iff _).1
      ((twoEnds.{u} : SSet.{u + 1}).δ 0 e).2).2 hs 1 ?_
    exact ((SSet.δ_naturality_apply twoEnds.proj 0 e).trans (congrArg _ ef)).trans f₀
  revert la lb hend
  generalize (twoEnds.endMap.app _ ((twoEnds.{u} : SSet.{u + 1}).δ 0 e)).obj 0 = w
  obtain ⟨⟨⟨w₁, w₂⟩, hw⟩⟩ := w
  intro la lb hend
  have h₁ : w₁ = 0 := le_antisymm lb.1 (Fin.zero_le _)
  have h₂ : w₂ = 0 := le_antisymm la.2 (Fin.zero_le _)
  subst h₁ h₂
  exact hend rfl

/-! ### A unit with two values -/

section Unit

attribute [local instance] uliftCategory

/-- **A colour whose values along the Hecke map and along the projection differ does not act as
the unit.** -/
theorem not_isUnitalAt_span : ¬ IsUnitalAt spanArrows.{u} spanColours fun n _ => n = 0 := by
  intro h
  obtain ⟨F, F', ⟨g, hg, -, g₀, g₁⟩, ⟨g', hg', -, g'₀, g'₁⟩, H, hH₀, hH₁, -⟩ :=
    h 0 (SSet.stdSimplex.obj₀Equiv.symm 0) rfl
  let x : (fibre ((fibre spanArrows.{u}
      (ComposableArrows.mk₀ (HeckeActionOperad.heckeObject 0))).ι ≫ spanColours)
        (SSet.stdSimplex.obj₀Equiv.symm 0) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨⟨nerveEquiv.symm (ULift.up WalkingSpan.zero),
      (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)⟩,
      (vertex_mem_fibre_iff _ _ _).2
        (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))⟩
  have hend : ∀ {M : HeckeActionOperad.heckeObject.{u + 1} 0 ⟶ HeckeActionOperad.moduleObject 1}
      {G : (fibre ((fibre spanArrows.{u}
          (ComposableArrows.mk₀ (HeckeActionOperad.heckeObject 0))).ι ≫ spanColours)
            (SSet.stdSimplex.obj₀Equiv.symm 0) : SSet.{u + 1}) ⟶ (fibre spanArrows.{u}
        (ComposableArrows.mk₀ (HeckeActionOperad.moduleObject.{u + 1} 1)) : SSet.{u + 1})}
      (k : (fibre ((fibre spanArrows.{u}
          (ComposableArrows.mk₀ (HeckeActionOperad.heckeObject 0))).ι ≫ spanColours)
            (SSet.stdSimplex.obj₀Equiv.symm 0) : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve Span.{u}),
      k ≫ spanArrows = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ M) →
      SSet.ι₀ ≫ k = (fibre ((fibre spanArrows.{u}
        (ComposableArrows.mk₀ (HeckeActionOperad.heckeObject 0))).ι ≫ spanColours)
          (SSet.stdSimplex.obj₀Equiv.symm 0)).ι ≫ (fibre spanArrows.{u} _).ι →
      SSet.ι₁ ≫ k = G ≫ (fibre spanArrows.{u} _).ι →
      (M = HeckeActionOperad.heckeMap 0 →
          nerveEquiv (G.app _ x).1 = ULift.up WalkingSpan.left) ∧
        (M = HeckeActionOperad.projectionMap 0 →
          nerveEquiv (G.app _ x).1 = ULift.up WalkingSpan.right) := by
    intro M G k hk k₀ k₁
    have hkey := nerveEquiv_δ_zero_of_spanArrows (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ k)) (by
      refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      rw [Category.assoc, hk, lift_snd_assoc, Category.id_comp]
      exact Equiv.apply_symm_apply _ _) ((δ_one_component k x).trans (by rw [k₀]; rfl))
    rw [δ_zero_component, k₁] at hkey
    exact hkey
  have hF := (hend g hg g₀ g₁).1 rfl
  have hF' := (hend g' hg' g'₀ g'₁).2 rfl
  let d := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)
  have φ := (ComposableArrows.map' d.1 0 1)
  have d₀ := congrArg Subtype.val (δ_one_component H x)
  have d₁ := congrArg Subtype.val (δ_zero_component H x)
  rw [hH₀] at d₀
  rw [hH₁] at d₁
  have o₀ : d.1.obj 0 = ULift.up WalkingSpan.left :=
    (congrArg nerveEquiv d₀).trans hF
  have o₁ : d.1.obj 1 = ULift.up WalkingSpan.right :=
    (congrArg nerveEquiv d₁).trans hF'
  exact nomatch (eqToHom o₀.symm ≫ φ ≫ eqToHom o₁ :
    ULift.up WalkingSpan.left ⟶ (ULift.up WalkingSpan.right : Span.{u}))

end Unit

end LanglandsTheory.HeckeValueExamples

end
