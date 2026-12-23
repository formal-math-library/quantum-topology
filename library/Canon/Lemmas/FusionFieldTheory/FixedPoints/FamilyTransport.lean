/-
Families moved along paths of their parameters.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeTransport
import Canon.Lemmas.FusionFieldTheory.Powers.HoPullbackFibration
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.KanEdge

/-!
# Families moved along paths of their parameters

Let a map of total spaces over one of bases lie over one of coarser bases to which the bases
project by trivial fibrations. A family in the total space over the value of a family of sides at
one index, with a constant image, moves to a family over a given lift to the base of the value at
an index in the same component; at a point the moved family and the value of a member are joined
over the base.

## Main results

* `FusionFieldTheory.exists_homotopy_over`: homotopies lifted relative to their ends.
* `FusionFieldTheory.exists_familyTransport`: **the moved family.**
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HomotopicalAlgebra HigherCat

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

set_option backward.isDefEq.respectTransparency false

/-- Homotopies lift relative to their ends along maps which lift monomorphisms. -/
theorem exists_homotopy_over {X E B : SSet.{u}} (p : E ⟶ B)
    (hp : ∀ {A K : SSet.{u}} (i : A ⟶ K) [Mono i], HasLiftingProperty i p)
    (b₀ b₁ : X ⟶ E) (H : X ⊗ Δ[1] ⟶ B) (h₀ : SSet.ι₀ ≫ H = b₀ ≫ p)
    (h₁ : SSet.ι₁ ≫ H = b₁ ≫ p) :
    ∃ G : X ⊗ Δ[1] ⟶ E, G ≫ p = H ∧ SSet.ι₀ ≫ G = b₀ ∧ SSet.ι₁ ≫ G = b₁ := by
  let j : (∂Δ[1] : SSet.{u}) ⊗ X ⟶ (Δ[1] : SSet.{u}) ⊗ X :=
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ X
  have : Mono j := ⟨fun a b h => by
    apply CartesianMonoidalCategory.hom_ext
    · have h' := congrArg (· ≫ fst _ _) h
      simp only [j, Category.assoc, whiskerRight_fst] at h'
      exact (cancel_mono _).1 (by simpa only [Category.assoc] using h')
    · simpa [j] using congrArg (· ≫ snd _ _) h⟩
  have := hp j
  have hι : ∀ v : Fin 2, pathSpace.incl X v ≫ (β_ (Δ[1] : SSet.{u}) X).hom =
      lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) := fun v => by
    ext n t <;> rfl
  have sq : CommSq (boundaryOneTensorDesc b₀ b₁) j p ((β_ _ _).hom ≫ H) := ⟨by
    rw [boundary_ι_whiskerRight_comp, boundaryOneTensorDesc_comp, reassoc_of% (hι 0),
      reassoc_of% (hι 1)]
    exact congrArg₂ boundaryOneTensorDesc h₀.symm h₁.symm⟩
  obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq sq.fac_left
  refine ⟨(β_ X (Δ[1] : SSet.{u})).hom ≫ sq.lift, ?_, ?_, ?_⟩
  · rw [Category.assoc, sq.fac_right, SymmetricCategory.symmetry_assoc]
  · refine Eq.trans ?_ e₀
    rw [← Category.assoc]
    refine congrArg (· ≫ sq.lift) ?_
    ext n t <;> rfl
  · refine Eq.trans ?_ e₁
    rw [← Category.assoc]
    refine congrArg (· ≫ sq.lift) ?_
    ext n t <;> rfl

variable {S S' B B' R R' T I : SSet.{u}} [SSet.KanComplex S']
  [SSet.KanComplex B] [SSet.KanComplex B'] [SSet.KanComplex R] [SSet.KanComplex R']
  {s : S ⟶ S'} {b : B ⟶ B'} {r : R ⟶ R'} {f : S ⟶ B} {f' : S' ⟶ B'} {ρ : B ⟶ R} {ρ' : B' ⟶ R'}
  [Fibration f] [Fibration f'] [Fibration ρ] [Fibration ρ']

/-- Evaluation of a space of maps at a point. -/
theorem comp_lift_const_ev {X F : SSet.{u}} (t₀ : T _⦋0⦌) (h : X ⟶ (ihom T).obj F) :
    h ≫ lift (SSet.const t₀) (𝟙 _) ≫ (ihom.ev T).app F =
      lift (SSet.const t₀) (𝟙 X) ≫ uncurry h := by
  rw [uncurry_eq, lift_whiskerLeft_assoc, comp_lift_assoc, SSet.comp_const, Category.id_comp,
    Category.comp_id]

/-- **The moved family.** Let `ρ`, `ρ'` be trivial fibrations, `A` a family of sides with image
those of `v`, `σ` a family over its value at `i₀` with image constant and joined over the sides to
that of `v`, and `v₂` over the member at `t₀`, joined there to `σ`. For a family `c` of the base
over the value at `i₁`, a point in the component of `i₀`, with image that of `v`, a family over `c`
has constant image up to the paths of the homotopy fibre, and at `t₀` it is joined over `c` to
`v₂`. -/
theorem exists_familyTransport (hf : f ≫ b = s ≫ f') (hρ : ρ ≫ r = b ≫ ρ')
    (hw : HigherCat.IsWeakEquivalence ρ) (hw' : HigherCat.IsWeakEquivalence ρ')
    (A : I ⊗ T ⟶ R) (v : I ⟶ S') (hv : A ≫ r = fst _ _ ≫ v ≫ f' ≫ ρ')
    (v₂ : I ⟶ S) (t₀ : T _⦋0⦌) (hv₂ : v₂ ≫ f ≫ ρ = lift (𝟙 I) (SSet.const t₀) ≫ A)
    (i₀ i₁ : I _⦋0⦌) (hi : SSet.π₀.mk i₀ = SSet.π₀.mk i₁)
    (σ : T ⟶ S) (hσ : σ ≫ f ≫ ρ = lift (SSet.const i₀) (𝟙 T) ≫ A)
    {s₀ : S' _⦋0⦌} (hσs : σ ≫ s = SSet.const s₀)
    (P₁ : SSet.Edge s₀ (v.app _ i₀))
    (hP₁ : (f' ≫ ρ').app _ P₁.edge = R'.σ 0 ((f' ≫ ρ').app _ s₀))
    (P₂ : SSet.Edge (σ.app _ t₀) (v₂.app _ i₀))
    (hP₂ : (f ≫ ρ).app _ P₂.edge = R.σ 0 ((f ≫ ρ).app _ (σ.app _ t₀)))
    (c : T ⟶ B) (hc : c ≫ ρ = lift (SSet.const i₁) (𝟙 T) ≫ A)
    (hcb : c ≫ b = SSet.const (f'.app _ (v.app _ i₁)))
    (hc₂ : f.app _ (v₂.app _ i₁) = c.app _ t₀) :
    ∃ a : T ⟶ hoPullback s (SSet.const (v.app _ i₁) : Δ[0] ⟶ S'),
      a ≫ hoFibreMapTo hf rfl = hoPullback.lift (a := c)
          (b := SSet.stdSimplex.isTerminalObj₀.from T) (hcb.trans (SSet.comp_const _ _).symm) ∧
        ∃ Q : S _⦋1⦌, f.app _ Q = B.σ 0 (c.app _ t₀) ∧
          S.δ 1 Q = (hoPullback.fst _ _).app _ (a.app _ t₀) ∧ S.δ 0 Q = v₂.app _ i₁ := by
  let F := hoPullback r (f' ≫ ρ')
  let fS : hoPullback s (𝟙 S') ⟶ hoPullback b f' := hoPullback.map f (𝟙 S') f' hf.symm rfl
  let fR : hoPullback b f' ⟶ F :=
    hoPullback.map ρ (𝟙 S') ρ' hρ.symm (Category.id_comp _).symm
  have : SSet.KanComplex F := kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback b f') := kanComplex_hoPullback _ _
  have : Fibration fS := fibration_hoPullback_map _ _ _ _ _
  have : Fibration fR := fibration_hoPullback_map _ _ _ _ _
  have hfR : HigherCat.IsWeakEquivalence fR :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hw (isWeakEquivalence_of_isIso _) hw' _ _
  have hR : ∀ {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i], HasLiftingProperty i fR :=
    fun i _ => hasLiftingProperty_of_fibration_of_isWeakEquivalence hfR i
  -- a path from `i₀` to `i₁` in the families of sides, read at `t₀` in the total space
  let f₁ : I ⊗ T ⟶ F := hoPullback.lift (a := A) (b := fst _ _ ≫ v)
    (hv.trans (Category.assoc _ _ _).symm)
  let q : (ihom T).obj F ⟶ R :=
    (lift (SSet.const t₀) (𝟙 _) ≫ (ihom.ev T).app F) ≫ hoPullback.fst _ _
  have : SSet.KanComplex ((ihom T).obj F) := inferInstance
  have : Fibration (pullback.fst q (f ≫ ρ)) :=
    fibration_of_isPullback (IsPullback.of_hasPullback q (f ≫ ρ)).flip
  have : SSet.KanComplex (pullback q (f ≫ ρ)) := isFibrant_of_fibration (pullback.fst _ _)
  let k : I ⟶ (ihom T).obj F := curry ((β_ T I).hom ≫ f₁)
  have hk : k ≫ q = v₂ ≫ f ≫ ρ := by
    rw [hv₂, ← Category.assoc, comp_lift_const_ev, uncurry_curry, Category.assoc, Category.assoc,
      hoPullback.lift_fst, ← Category.assoc (lift _ _)]
    refine congrArg (· ≫ A) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  obtain ⟨ε⟩ := nonempty_edge_of_π₀_mk_eq (pullback q (f ≫ ρ))
    (x := (pullback.lift k v₂ hk).app _ i₀) (y := (pullback.lift k v₂ hk).app _ i₁)
    (by rw [← SSet.mapπ₀_mk, hi, SSet.mapπ₀_mk])
  let εm : Δ[1] ⟶ pullback q (f ≫ ρ) := SSet.yonedaEquiv.symm ε.edge
  have hε₀ : intervalVertex 0 ≫ εm = SSet.const i₀ ≫ pullback.lift k v₂ hk := by
    rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      ε.src_eq, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  have hε₁ : intervalVertex 1 ≫ εm = SSet.const i₁ ≫ pullback.lift k v₂ hk := by
    rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      ε.tgt_eq, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  let H : T ⊗ Δ[1] ⟶ F := uncurry (εm ≫ pullback.fst _ _)
  have hH : ∀ (j : Fin 2) (i : I _⦋0⦌),
      intervalVertex j ≫ εm = SSet.const i ≫ pullback.lift k v₂ hk →
        lift (𝟙 T) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫ H =
          lift (SSet.const i) (𝟙 T) ≫ f₁ := fun j i h => by
    have e : lift (𝟙 T) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) =
        lift (𝟙 T) (SSet.stdSimplex.isTerminalObj₀.from T) ≫ T ◁ intervalVertex j := by
      rw [lift_whiskerLeft, intervalVertex, SSet.comp_const]
    rw [e, Category.assoc, ← uncurry_natural_left, reassoc_of% h, pullback.lift_fst,
      uncurry_natural_left, uncurry_curry, lift_whiskerLeft_assoc, SSet.comp_const,
      ← Category.assoc (lift _ _)]
    refine congrArg (· ≫ f₁) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  -- its ends
  let γ : Δ[1] ⟶ S' := SSet.yonedaEquiv.symm P₁.edge
  let l₀ : T ⟶ hoPullback s (𝟙 S') := hoPullback.mk σ (SSet.const (v.app _ i₀))
    (SSet.stdSimplex.isTerminalObj₀.from T ≫ pathSpace.ofHom γ)
    (by
      rw [hσs, Category.assoc, pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_one_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, P₁.src_eq, SSet.yonedaEquiv_symm_zero,
        SSet.comp_const])
    (by
      rw [Category.comp_id, Category.assoc, pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_zero_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, P₁.tgt_eq, SSet.yonedaEquiv_symm_zero,
        SSet.comp_const])
  let b₁ : T ⟶ hoPullback b f' := hoPullback.lift (a := c) (b := SSet.const (v.app _ i₁))
    (hcb.trans (SSet.const_comp _ _).symm)
  have h₀ : SSet.ι₀ ≫ H = (l₀ ≫ fS) ≫ fR := by
    refine (hH 0 i₀ hε₀).trans (hoPullback.hom_ext ?_ ?_ ?_)
    · simp [f₁, l₀, fS, fR, hσ]
    · simp [f₁, l₀, fS, fR, SSet.const_comp]
    · have hγ : γ ≫ f' ≫ ρ' = SSet.const ((f' ≫ ρ').app _ s₀) := by
        rw [← yonedaEquiv_symm_σ, ← hP₁, SSet.yonedaEquiv_symm_comp]
      simp only [f₁, l₀, fS, fR, Category.assoc, hoPullback.lift_path, hoPullback.map_path,
        hoPullback.mk_path_assoc, hoPullback.map_path_assoc, ← Functor.map_comp]
      rw [pathSpace.ofHom, ← curry_natural_right, Category.assoc, hγ]
      have hx : (f' ≫ ρ').app _ s₀ = (f' ≫ ρ').app _ (v.app _ i₀) := by
        have h := congrArg (R'.δ 0) hP₁
        rw [← SSet.δ_naturality_apply, P₁.tgt_eq] at h
        exact (h.trans (SSet.δ_comp_σ_self_apply 0 _)).symm
      rw [reassoc_of% hv, lift_fst_assoc, pathSpace.const, ← curry_natural_left,
        ← curry_natural_left, hx]
      simp only [← Category.assoc, ← curry_natural_left]
      refine congrArg curry ?_
      simp [SSet.comp_const, SSet.const_comp, whiskerLeft_snd_assoc]
  have h₁ : SSet.ι₁ ≫ H = b₁ ≫ fR := by
    refine (hH 1 i₁ hε₁).trans ?_
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ hc.symm (by simp [SSet.const_comp])
  obtain ⟨G, hG, hG₀, hG₁⟩ := exists_homotopy_over fR hR (l₀ ≫ fS) b₁ H h₀ h₁
  obtain ⟨GE, hGE, -, hGE₀⟩ := exists_lift_cylinder_of_mono (p := fS) (⊥ : T.Subcomplex).ι G
    (fst _ _ ≫ SSet.Subcomplex.isInitialBot.to _) 0 l₀ (by ext n ⟨⟨_, hx⟩, _⟩; simp at hx)
    hG₀.symm (by ext n ⟨_, hx⟩; simp at hx)
  let e₁ := SSet.ι₁ ≫ GE
  have he₁ : e₁ ≫ fS = b₁ := by rw [Category.assoc, hGE, hG₁]
  have he₁f : e₁ ≫ hoPullback.fst _ _ ≫ f = c := by
    simpa [fS, b₁] using congrArg (· ≫ hoPullback.fst _ _) he₁
  have he₁s : e₁ ≫ hoPullback.snd _ _ = SSet.const (v.app _ i₁) := by
    simpa [fS, b₁] using congrArg (· ≫ hoPullback.snd _ _) he₁
  let a : T ⟶ hoPullback s (SSet.const (v.app _ i₁) : Δ[0] ⟶ S') :=
    hoPullback.mk (e₁ ≫ hoPullback.fst _ _) (SSet.stdSimplex.isTerminalObj₀.from T)
      (e₁ ≫ hoPullback.path _ _)
      (by rw [Category.assoc e₁, Category.assoc e₁, hoPullback.condition₀])
      (by
        rw [Category.assoc, ← hoPullback.condition₁, ← Category.assoc e₁, he₁s, SSet.comp_const,
          Category.comp_id])
  refine ⟨a, ?_, ?_⟩
  · have hp : e₁ ≫ hoPullback.path _ _ ≫ (ihom Δ[1]).map f' = (c ≫ b) ≫ pathSpace.const _ := by
      simpa [fS, b₁] using congrArg (· ≫ hoPullback.path _ _) he₁
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · simp [a, he₁f]
    · simp [a, hp]
  -- the two tracks at `t₀`
  let L : Δ[1] ⟶ S := lift (SSet.const t₀) (𝟙 _) ≫ GE ≫ hoPullback.fst _ _
  let L₂ : Δ[1] ⟶ S := εm ≫ pullback.snd _ _
  have hL : L ≫ f ≫ ρ = L₂ ≫ f ≫ ρ := by
    have e : GE ≫ hoPullback.fst _ _ ≫ f ≫ ρ = H ≫ hoPullback.fst _ _ := by
      rw [← hG, ← hGE]
      simp [fS, fR]
    simp only [L, L₂, Category.assoc, e]
    rw [← pullback.condition]
    simp only [q, Category.assoc]
    rw [← Category.assoc (pullback.fst _ _) (lift _ _), ← Category.assoc εm]
    exact ((reassoc_of% (comp_lift_const_ev t₀ (εm ≫ pullback.fst q (f ≫ ρ)))) _).symm
  have hLend : ∀ j : Fin 2, intervalVertex j ≫ L = SSet.const t₀ ≫
      lift (𝟙 T) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫ GE ≫ hoPullback.fst _ _ :=
    fun j => by
      simp only [L, comp_lift_assoc, SSet.comp_const, Category.comp_id, intervalVertex]
  have hδ : ∀ (g : Δ[1] ⟶ S) (x : S _⦋0⦌) (j : Fin 2), SSet.stdSimplex.δ j ≫ g = SSet.const x →
      S.δ j (SSet.yonedaEquiv g) = x := fun g x j h => by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h, SSet.yonedaEquiv_const]
  have hL₁ : S.δ 1 (SSet.yonedaEquiv L) = σ.app _ t₀ := hδ _ _ 1 (by
    rw [SSet.stdSimplex.δ_one_eq_const]
    exact (hLend 0).trans (by
      rw [reassoc_of% hGE₀, hoPullback.mk_fst, SSet.const_comp]))
  have hL₀ : S.δ 0 (SSet.yonedaEquiv L) = (hoPullback.fst _ _).app _ (a.app _ t₀) := hδ _ _ 0 (by
    rw [SSet.stdSimplex.δ_zero_eq_const]
    refine (hLend 1).trans ?_
    rw [← NatTrans.comp_app_apply, hoPullback.mk_fst, ← SSet.const_comp]
    rfl)
  have hL₂₁ : S.δ 1 (SSet.yonedaEquiv L₂) = v₂.app _ i₀ := hδ _ _ 1 (by
    rw [SSet.stdSimplex.δ_one_eq_const]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hε₀).trans (by
      rw [Category.assoc, pullback.lift_snd, SSet.const_comp])))
  have hL₂₀ : S.δ 0 (SSet.yonedaEquiv L₂) = v₂.app _ i₁ := hδ _ _ 0 (by
    rw [SSet.stdSimplex.δ_zero_eq_const]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hε₁).trans (by
      rw [Category.assoc, pullback.lift_snd, SSet.const_comp])))
  have hρ2 : HasLiftingProperty (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι ρ :=
    hasLiftingProperty_of_fibration_of_isWeakEquivalence hw _
  have hrim : (f ≫ ρ).app _ (SSet.yonedaEquiv L) = (f ≫ ρ).app _ (SSet.yonedaEquiv L₂) := by
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hL]
  obtain ⟨Q, hQ, hQ₁, hQ₀⟩ := exists_edge_between_ends f ρ hρ2 hrim (P := P₂.edge)
    (by rw [← SSet.δ_naturality_apply, hL₁]; exact hP₂)
    (P₂.src_eq.trans hL₁.symm) (P₂.tgt_eq.trans hL₂₁.symm) (b := c.app _ t₀)
    (by rw [hL₀, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hoPullback.mk_fst_assoc,
      Category.assoc, he₁f])
    (by rw [hL₂₀, hc₂])
  exact ⟨Q, hQ, hQ₁.trans hL₀, hQ₀.trans hL₂₀⟩

end FusionFieldTheory
