import Canon.InfinityCat.CommutativeModule
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject
import Canon.LanglandsStatement.TwistedCohomology
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.CommaSquares
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.TerminalOverEquivalence

/-!
# Right adjoints on values, read on a fibre

A fibre of a family over a category is a full part of it when the object has no endomorphism but
the identity, as the module without labels in the operad of Hecke actions.  Objects over a vertex
along a square of full inclusions form a full part of all of them, so values of a right adjoint
that lie in the fibres are values of a right adjoint of the map of fibres.

## Main results

* `LanglandsSpectral.isFullInclusion_fibre_nerve`: such a fibre is full.
* `LanglandsSpectral.isRightAdjointOn_of_fullInclusions`: descent to full parts.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace LanglandsSpectral

/-- Chains of objects all equal to one without other endomorphisms agree. -/
theorem composableArrows_eq_of_forall_obj_eq {O : Type u} [Category.{v} O] (X : O)
    [Subsingleton (X ⟶ X)] {n : ℕ} {σ τ : ComposableArrows O n} (hσ : ∀ i, σ.obj i = X)
    (hτ : ∀ i, τ.obj i = X) : σ = τ := by
  refine ComposableArrows.ext (fun i => (hσ i).trans (hτ i).symm) fun i hi => ?_
  have key : ∀ {a b : O}, a = X → b = X → Subsingleton (a ⟶ b) := by
    rintro a b rfl rfl
    infer_instance
  exact (key (hσ _) (hσ _)).elim _ _

/-- **A fibre over an object without endomorphisms is a full part of the family.** -/
theorem isFullInclusion_fibre_nerve {O : Type u} [Category.{v} O] {A : SSet.{max u v}}
    (q : A ⟶ nerve O) (X : O) [Subsingleton (X ⟶ X)] :
    SSet.IsFullInclusion (fibre q (nerveEquiv.symm X)).ι := by
  refine IsFullInclusion.of_subcomplex _ fun n σ h => ?_
  have hobj : ∀ i : Fin (n.unop.len + 1),
      (q.app n σ : ComposableArrows O n.unop.len).obj i = X := fun i => by
    have h' := (vertex_mem_fibre_iff q _ _).1 (h (SimplexCategory.const ⦋0⦌ n.unop i))
    rw [NatTrans.naturality_apply] at h'
    exact congrArg (fun c : ComposableArrows O 0 => c.obj 0) h'
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨n.unop.const ⦋0⦌ 0, ?_⟩
  exact composableArrows_eq_of_forall_obj_eq X (fun _ => rfl) hobj

/-- If both ends of a homotopy have their vertices in the image of a map, so has the homotopy. -/
theorem exists_app_eq_of_ends {T D' D : SSet.{u}} {b : D' ⟶ D} {H : T ⊗ Δ[1] ⟶ D}
    {g₀ g₁ : T ⟶ D'} (e₀ : g₀ ≫ b = ι₀ ≫ H) (e₁ : g₁ ≫ b = ι₁ ≫ H)
    (t : (T ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : ∃ s, b.app _ s = H.app _ t := by
  obtain ⟨t, j⟩ := t
  obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective j
  fin_cases j
  · exact ⟨g₀.app _ t, (congrArg (fun φ : T ⟶ D => φ.app _ t) e₀).trans
      (congrArg (H.app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)))⟩
  · exact ⟨g₁.app _ t, (congrArg (fun φ : T ⟶ D => φ.app _ t) e₁).trans
      (congrArg (H.app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)))⟩

variable {C D C' D' : SSet.{u}} {π' : C' ⟶ D'} {π : C ⟶ D} {a : C' ⟶ C} {b : D' ⟶ D}

/-- Objects over a vertex along a square of full inclusions form a full part of all of them. -/
theorem isFullInclusion_mapSquare (h : π' ≫ b = a ≫ π) (ha : IsFullInclusion a)
    (hb : IsFullInclusion b) {d' : D' _⦋0⦌} {d : D _⦋0⦌} (hd : b.app _ d' = d) :
    IsFullInclusion (overObjects.mapSquare a b h hd) := by
  have := ha.mono
  have := hb.mono
  let S := overObjects.mapSquare a b h hd
  have hbase : ∀ {T : SSet.{u}} (f : T ⟶ overObjects π' d'),
      (f ≫ S) ≫ overObjects.base π d = (f ≫ overObjects.base π' d') ≫ a := fun f => by
    rw [Category.assoc, Category.assoc]
    exact overObjects.comp_mapSquare_base f
  have hhom : ∀ {T : SSet.{u}} (f : T ⟶ overObjects π' d'),
      overObjects.homotopy (f ≫ S) = overObjects.homotopy f ≫ b :=
    fun f => overObjects.homotopy_comp_mapSquare f
  refine ⟨⟨fun f g hfg => ?_⟩, fun {T} f hf => ?_⟩
  · refine overObjects.hom_ext ((cancel_mono a).1 ?_) ((cancel_mono b).1 ?_)
    · exact (hbase f).symm.trans ((congrArg (· ≫ overObjects.base π d) hfg).trans (hbase g))
    · exact (hhom f).symm.trans ((congrArg overObjects.homotopy hfg).trans (hhom g))
  obtain ⟨g, hg⟩ := ha.exists_lift (f ≫ overObjects.base π d) fun t => by
    obtain ⟨s, hs⟩ := hf t
    refine ⟨(overObjects.base π' d').app _ s, Eq.trans ?_ (congrArg (fun z => (overObjects.base π
      d).app _ z) hs)⟩
    exact (congrArg (fun φ : overObjects π' d' ⟶ C => φ.app _ s)
      (((congrArg (· ≫ overObjects.base π d) (Category.id_comp S)).symm.trans (hbase (𝟙 _))).trans
        (congrArg (· ≫ a) (Category.id_comp _)))).symm
  have e₀ : (g ≫ π') ≫ b = ι₀ ≫ overObjects.homotopy f := by
    rw [overObjects.ι₀_homotopy, Category.assoc, h, ← Category.assoc, hg]
  have e₁ : (SSet.const d' : T ⟶ D') ≫ b = ι₁ ≫ overObjects.homotopy f := by
    rw [overObjects.ι₁_homotopy, const_comp, hd]
  obtain ⟨H, hH⟩ := hb.exists_lift (overObjects.homotopy f) (exists_app_eq_of_ends e₀ e₁)
  refine ⟨overObjects.mk g H ((cancel_mono b).1 ?_) ((cancel_mono b).1 ?_),
    overObjects.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hH, e₀]
  · rw [Category.assoc, hH, e₁]
  · rw [hbase, overObjects.mk_base, hg]
  · rw [hhom, overObjects.homotopy_mk, hH]

/-- **Values of a right adjoint descend to full parts**: if `T` and `R` take their values in full
parts of the target and the source, they give values of a right adjoint of the map between
these. -/
theorem isRightAdjointOn_of_fullInclusions (h : π' ≫ b = a ≫ π) (ha : IsFullInclusion a)
    (hb : IsFullInclusion b) {X : SSet.{u}} {T : X ⟶ D'} {R : X ⟶ C'}
    (hR : LanglandsStatement.IsRightAdjointOn π (T ≫ b) (R ≫ a)) :
    LanglandsStatement.IsRightAdjointOn π' T R := by
  have := ha.mono
  have := hb.mono
  obtain ⟨ε, hε₀, hε₁, hε⟩ := hR
  have e₀ : ι₀ ≫ ε = (R ≫ π') ≫ b := by rw [hε₀, Category.assoc, Category.assoc, h]
  obtain ⟨ε', hε'⟩ :=
    hb.exists_lift ε (exists_app_eq_of_ends e₀.symm hε₁.symm)
  have hε'₀ : ι₀ ≫ ε' = R ≫ π' := (cancel_mono b).1 (by rw [Category.assoc, hε', e₀])
  have hε'₁ : ι₁ ≫ ε' = T := (cancel_mono b).1 (by rw [Category.assoc, hε', hε₁])
  refine ⟨ε', hε'₀, hε'₁, fun x => ?_⟩
  obtain ⟨v, hv, hbase, hhom⟩ := hε x
  let w : Δ[0] ⟶ overObjects π' (T.app _ x) :=
    overObjects.mk (SSet.const x ≫ R) (SSet.const x ▷ Δ[1] ≫ ε')
      (by rw [ι₀_comp_assoc, hε'₀, Category.assoc])
      (by rw [ι₁_comp_assoc, hε'₁, const_comp])
  let S := overObjects.mapSquare a b h (rfl : b.app _ (T.app _ x) = _)
  have hw : w ≫ S = SSet.yonedaEquiv.symm v := by
    refine overObjects.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((overObjects.comp_mapSquare_base w).trans ?_)
      rw [← Category.assoc, overObjects.mk_base, Category.assoc, const_comp,
        ← SSet.yonedaEquiv_symm_zero]
      exact (congrArg SSet.yonedaEquiv.symm hbase.symm).trans
        (SSet.yonedaEquiv_symm_comp _ _).symm
    · refine (overObjects.homotopy_comp_mapSquare w).trans ?_
      rw [overObjects.homotopy_mk, Category.assoc, hε']
      exact hhom.symm
  refine ⟨SSet.yonedaEquiv w, ?_, ?_, ?_⟩
  · refine (isFullInclusion_mapSquare h ha hb rfl).isHomTerminal_of_app ?_
    exact ((SSet.yonedaEquiv_comp w S).symm.trans ((congrArg SSet.yonedaEquiv hw).trans
      (Equiv.apply_symm_apply _ _))) ▸ hv
  · rw [← SSet.yonedaEquiv_comp, overObjects.mk_base, SSet.yonedaEquiv_comp,
      ← SSet.yonedaEquiv_symm_zero x, Equiv.apply_symm_apply]
  · rw [Equiv.symm_apply_apply, overObjects.homotopy_mk]

open LanglandsStatement HeckeActionOperad in
/-- The module without labels has no endomorphism but the identity. -/
instance subsingleton_moduleObject_hom :
    Subsingleton (moduleObject.{u} 0 ⟶ moduleObject.{u} 0) :=
  ⟨fun f g => HeckeActionOperad.Hom.ext_of
    (FactorisationOperad.Hom.ext (funext fun a => a.elim0)
      (Function.hfunext rfl fun a => a.elim0) (funext fun b => b.elim0))
    (funext fun i => i.elim0) (fun a => a.elim0) (funext fun i => i.elim0) fun a => a.elim0⟩

end LanglandsSpectral

end
