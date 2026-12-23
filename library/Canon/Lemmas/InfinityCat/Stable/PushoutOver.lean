import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts
import Canon.Lemmas.InfinityCat.Stable.ConeConverse
import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare
import Canon.Lemmas.InfinityCat.Stable.Sign.Families
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer

/-!
# Pushout squares over a pushout square of the base

Two initial extensions of one restriction are related by an invertible family that is constant on
the restriction.  So when an inner fibration `p` lifts invertible edges, a pushout square whose
image under `p` is a pushout square can be changed at its last corner so that it lies over any given
pushout square on the same span.

## Main results

* `InfinityCat.IsInitialExtension.exists_invertible_family`: comparison of initial extensions.
* `InfinityCat.isPushoutSquare_of_components`: pushout squares along invertible families.
* `InfinityCat.isInitialExtension_const_span`: constant squares.
* `InfinityCat.exists_pushoutSquare_over`: pushout squares over a given one.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

variable {B X Y : SSet.{u}} {S : B.Subcomplex}

/-- **Initial extensions with the same restriction are equivalent, relative to it.** -/
theorem IsInitialExtension.exists_invertible_family [Quasicategory Y] {z z' : B ⟶ Y}
    (hz : IsInitialExtension S.ι z) (hz' : IsInitialExtension S.ι z') (h : S.ι ≫ z = S.ι ≫ z') :
    ∃ (H : B ⊗ Δ[1] ⟶ Y) (H₀ : ι₀ ≫ H = z) (H₁ : ι₁ ≫ H = z'),
      S.ι ▷ Δ[1] ≫ H = fst _ _ ≫ S.ι ≫ z ∧
        ∀ b, Nonempty (MapEdge.component H H₀ H₁ b).InvStruct := by
  obtain ⟨H, H₀, H₁, Hs⟩ := hz.exists_family (z' := z') (fst _ Δ[1] ≫ S.ι ≫ z) (ι₀_fst_assoc _ _)
    ((ι₁_fst_assoc _ _).trans h)
  let F := (pre S.ι).app Y
  have hv : ∀ w : B ⟶ Y, MapEdge.mapVertex w = homVertexEquiv _ Y w := fun w =>
    Functor.functorHom_ext fun _ _ => rfl
  let M : Edge (X := (ihom B).obj Y) (homVertexEquiv _ _ z) (homVertexEquiv _ _ z') :=
    (MapEdge.mapEdge H H₀ H₁).ofEq (hv _) (hv _)
  have hM : F.app _ M.edge = (Edge.id (F.app _ (homVertexEquiv _ _ z))).edge := by
    refine (edge_mapEdge_pre S.ι H H₀ H₁).trans ?_
    rw [pre_app_homVertexEquiv]
    apply Functor.functorHom_ext
    intro d f
    ext x
    exact congrArg (fun φ => φ.app d (x, stdSimplex.objEquiv.symm f.unop)) Hs
  obtain ⟨J⟩ := IsInitialOver.isInvertibleEdge hz hz' M
    ((Edge.InvStruct.invStructId _).ofEq hM.symm)
  have : IsIso (MapEdge.cls H H₀ H₁) :=
    isIso_homMk_of_invStruct (e := MapEdge.mapEdge H H₀ H₁) (J.ofEq rfl)
  exact ⟨H, H₀, H₁, Hs, fun b => nonempty_invStruct_of_isIso_homMk _
    (MapEdge.isIso_component_of_isIso_cls H H₀ H₁ b)⟩

/-- **A square that is related to a pushout square by an invertible family is a pushout square.** -/
theorem isPushoutSquare_of_components [Quasicategory X]
    (L : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X)
    (hL : ∀ b, X.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ L)))
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map (ι₀ ≫ L))
      ((unitSquareTriangle 1 0).map (ι₀ ≫ L))) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (ι₁ ≫ L))
      ((unitSquareTriangle 1 0).map (ι₁ ≫ L)) := by
  let E : Edge (homVertexEquiv _ X (ι₀ ≫ L)) (homVertexEquiv _ X (ι₁ ≫ L)) :=
    Edge.mk (SSet.yonedaEquiv (curry L))
      (by
        rw [δ_one_yonedaEquiv, ← (homVertexEquiv _ X).symm.injective.eq_iff,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, uncurry_curry, Equiv.symm_apply_apply]
        rfl)
      (by
        rw [δ_zero_yonedaEquiv, ← (homVertexEquiv _ X).symm.injective.eq_iff,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, uncurry_curry, Equiv.symm_apply_apply]
        rfl)
  obtain ⟨K⟩ := isInvertibleEdge_curry_of_components L hL
  exact isPushoutSquare_of_invertible (K.ofEq (hom' := E) rfl).inv
    ⟨(Edge.InvStruct.invStructInv _).ofEq rfl⟩ h

/-- A constant square is an initial extension of its span. -/
theorem isInitialExtension_const_span [Quasicategory X] (x : X _⦋0⦌) :
    IsInitialExtension squareSpan.ι (SSet.const x : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) := by
  have h := isInitialExtension_firstColumn_span (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X)
  rwa [SSet.comp_const] at h

/-- **A pushout square moves, fixed on its span, to one over any given pushout square of the
base.** -/
theorem exists_pushoutSquare_over [Quasicategory X] [Quasicategory Y] {p : X ⟶ Y}
    [InnerFibration p]
    (hp : ∀ (x : X _⦋0⦌) {b : Y _⦋0⦌} (e : Edge (p.app _ x) b), e.InvStruct →
      ∃ (x' : X _⦋0⦌) (e' : Edge x x'), Nonempty e'.InvStruct ∧ p.app _ e'.edge = e.edge)
    {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} (hz : IsInitialExtension squareSpan.ι z)
    (hzp : IsInitialExtension squareSpan.ι (z ≫ p)) {y : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y}
    (hy : IsInitialExtension squareSpan.ι y) (h : squareSpan.ι ≫ z ≫ p = squareSpan.ι ≫ y) :
    ∃ z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsInitialExtension squareSpan.ι z' ∧
      squareSpan.ι ≫ z' = squareSpan.ι ≫ z ∧ z' ≫ p = y := by
  let sq : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ Δ[1]
  obtain ⟨H, H₀, H₁, Hs, hH⟩ := hzp.exists_invertible_family hy h
  -- the lift of the comparison at the last corner
  let v : sq _⦋0⦌ := (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨I⟩ := hH v
  obtain ⟨x', e, ⟨J⟩, he⟩ := hp (z.app _ v) (MapEdge.component H H₀ H₁ v) I
  let corner : sq.Subcomplex :=
    { obj := fun _ => {x | ∀ l, stdSimplex.asOrderHom x.1 l = 1 ∧ stdSimplex.asOrderHom x.2 l = 1}
      map := fun φ _ hx l => hx (φ.unop.toOrderHom l) }
  let A : sq.Subcomplex := squareSpan ⊔ corner
  let P : ((Δ[1] : SSet.{u}) ⊗ sq : SSet.{u}).Subcomplex := squareSpan.preimage (snd _ _)
  let Q : ((Δ[1] : SSet.{u}) ⊗ sq : SSet.{u}).Subcomplex := corner.preimage (snd _ _)
  obtain ⟨F, hP, hQ⟩ := exists_glue P Q (P ⊔ Q) le_rfl (P.ι ≫ snd _ _ ≫ z)
    (Q.ι ≫ fst _ _ ≫ SSet.yonedaEquiv.symm e.edge) (fun d x hP hQ => by
      rcases hP with h' | h'
      · exact absurd ((h' 0).symm.trans (hQ 0).1) (by decide)
      · exact absurd ((h' 0).symm.trans (hQ 0).2) (by decide))
  let g : (Δ[1] : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ X :=
    Subcomplex.lift (Δ[1] ◁ A.ι) (by rintro d _ ⟨⟨t, x, hx⟩, rfl⟩; exact hx) ≫ F
  have hgP : ∀ {d} (t : (Δ[1] : SSet.{u}).obj d) (x : sq.obj d) (hx : x ∈ A.obj d)
      (_ : x ∈ squareSpan.obj d), g.app d (t, ⟨x, hx⟩) = z.app d x := fun t x hx hx' =>
    hP _ _ _ hx'
  have hgQ : ∀ {d} (t : (Δ[1] : SSet.{u}).obj d) (x : sq.obj d) (hx : x ∈ A.obj d)
      (_ : x ∈ corner.obj d), g.app d (t, ⟨x, hx⟩) = (SSet.yonedaEquiv.symm e.edge).app d t :=
    fun t x hx hx' => hQ _ _ _ hx'
  have hcases : ∀ b : sq _⦋0⦌, b ∈ squareSpan.obj (op ⦋0⦌) ∨ b = v := fun b => by
    by_cases h₁ : stdSimplex.asOrderHom b.1 0 = 0
    · exact Or.inl (Or.inl fun l => by rwa [Subsingleton.elim (α := Fin 1) l 0])
    by_cases h₂ : stdSimplex.asOrderHom b.2 0 = 0
    · exact Or.inl (Or.inr fun l => by rwa [Subsingleton.elim (α := Fin 1) l 0])
    have key : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
    refine Or.inr (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_)
      (SSet.stdSimplex.ext _ _ fun l => ?_)) <;> rw [Subsingleton.elim (α := Fin 1) l 0]
    exacts [key _ h₁, key _ h₂]
  have hA : ∀ b : sq _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    obtain h' | rfl := hcases b
    · exact Or.inl h'
    · exact Or.inr fun _ => ⟨rfl, rfl⟩
  have hcorner : ∀ {d} {x : sq.obj d}, x ∈ corner.obj d →
      x = sq.map (SimplexCategory.const d.unop ⦋0⦌ 0).op v := fun hx =>
    Prod.ext (SSet.stdSimplex.ext _ _ fun l => (hx l).1) (SSet.stdSimplex.ext _ _ fun l => (hx l).2)
  have hep : SSet.yonedaEquiv.symm e.edge ≫ p = lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ H :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, he]
      rfl)
  have he₀ : (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = z.app _ v := by
    rw [← δ_one_yonedaEquiv, Equiv.apply_symm_apply, e.src_eq]
  -- on the span the family is constant
  have hconst : ∀ (b : sq _⦋0⦌) (_ : b ∈ squareSpan.obj (op ⦋0⦌)),
      SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (Y := (A : SSet.{u})) ⟨b, hA b⟩) ≫
        g) = X.σ 0 (z.app _ b) := fun b hb => by
    rw [← SSet.yonedaEquiv_const_one]
    refine congrArg SSet.yonedaEquiv ?_
    ext d t
    exact (hgP t (sq.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b) _
      (squareSpan.map _ hb)).trans (NatTrans.naturality_apply z _ b)
  let w : (Δ[1] : SSet.{u}) ⊗ sq ⟶ Y := lift (snd _ _) (fst _ _) ≫ H
  obtain ⟨l, hl, hl₀, hlp⟩ := exists_lift_homotopy_zero (p := p) A hA g z w
    (by
      ext d ⟨x, hx⟩
      rcases hx with h' | h'
      · exact hgP _ x _ h'
      · refine (hgQ _ x _ h').trans ?_
        exact (NatTrans.naturality_apply (SSet.yonedaEquiv.symm e.edge)
          (SimplexCategory.const d.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)).trans
            ((congrArg _ he₀).trans ((NatTrans.naturality_apply z _ v).symm.trans
              (congrArg (z.app d) (hcorner h')).symm)))
    (by
      ext d ⟨t, x, hx⟩
      rcases hx with h' | h'
      · refine (congrArg (p.app d) (hgP t x _ h')).trans ?_
        exact (congrArg (fun φ => φ.app d (⟨x, h'⟩, t)) Hs).symm
      · refine (congrArg (p.app d) (hgQ t x _ h')).trans ?_
        refine (congrArg (fun φ => φ.app d t) hep).trans ?_
        exact congrArg (fun y => H.app d (y, t)) (hcorner h').symm)
    H₀.symm
    (fun n b _ hbA => by
      obtain h' | h' := hcases (sq.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b)
      · exact (hconst _ h').symm ▸ isCoCartesianEdge_σ inferInstance _
      · refine absurd (Or.inr fun l => ?_) hbA
        have key : ∀ a a' : Fin 2, a = 1 → a ≤ a' → a' = 1 := by decide
        exact ⟨key _ _ (congrArg (fun x => stdSimplex.asOrderHom x.1 0) h')
            ((stdSimplex.asOrderHom b.1).monotone (Fin.zero_le l)),
          key _ _ (congrArg (fun x => stdSimplex.asOrderHom x.2 0) h')
            ((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le l))⟩)
  have hl' : ∀ {d} (t : (Δ[1] : SSet.{u}).obj d) (x : sq.obj d) (hx : x ∈ A.obj d),
      l.app d (t, x) = g.app d (t, ⟨x, hx⟩) := fun {d} t x hx =>
    congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ X => φ.app d (t, ⟨x, hx⟩)) hl
  let z' : sq ⟶ X := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 sq) ≫ l
  refine ⟨z', ?_, ?_, ?_⟩
  · let L : sq ⊗ (Δ[1] : SSet.{u}) ⟶ X := lift (snd _ _) (fst _ _) ≫ l
    have hL₀ : ι₀ ≫ L = z := hl₀
    rw [← isPushoutSquare_iff_isInitialExtension] at hz ⊢
    refine isPushoutSquare_of_components L (fun b => ?_) (hL₀ ▸ hz)
    obtain hb | rfl := hcases b
    · have hc : SSet.yonedaEquiv (lift (SSet.const b) (𝟙 (Δ[1] : SSet.{u})) ≫ L) =
          X.σ 0 (z.app _ b) := by
        refine (congrArg SSet.yonedaEquiv ?_).trans (hconst b hb)
        ext d t
        exact hl' t (sq.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b) _
      exact ⟨(Edge.InvStruct.invStructId _).ofEq hc.symm⟩
    · have hc : SSet.yonedaEquiv (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ L) = e.edge := by
        refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv.apply_symm_apply _)
        ext d t
        have hv : sq.map (SimplexCategory.const d.unop ⦋0⦌ 0).op v ∈ corner.obj d :=
          fun _ => ⟨rfl, rfl⟩
        exact (hl' t _ (Or.inr hv)).trans (hgQ t _ _ hv)
      exact ⟨J.ofEq hc.symm⟩
  · ext d ⟨x, hx⟩
    exact (hl' _ x (Or.inl hx)).trans (hgP _ x _ hx)
  · rw [Category.assoc, hlp, ← H₁]
    rfl

end InfinityCat
