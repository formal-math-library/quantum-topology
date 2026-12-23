import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Diagonal
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.LiftSquares
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SupSquare

/-!
# Squares that are pullbacks up to a trivial fibration

A commutative square compares its first corner with the pullback of the others.  When this is a
trivial fibration the square is called trivial.  Pullback squares are trivial, and so are the
squares of a left fibration in which diagrams are evaluated at an initial vertex.

## Main definitions and results

* `InfinityCat.IsTrivialSquare`
* `InfinityCat.IsTrivialSquare.of_isPullback`, `comp`, `ihom`, `evalAt`: trivial squares.
* `InfinityCat.IsTrivialSquare.exists_vertex`, `exists_edge`: lifts of vertices and edges.
* `InfinityCat.exists_lift_of_isTrivialSquare`: vertices with a prescribed restriction, from
  diagrams with a prescribed restriction.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed (uncurry curry)

namespace InfinityCat

variable {B B' B'' X X' X'' T : SSet.{u}}

/-- A commutative square is *trivial* if its comparison with the pullback is a trivial fibration:
maps to the pullback lift, with given lifts on a simplicial subset. -/
structure IsTrivialSquare (e : X' ⟶ X) (q' : X' ⟶ B') (q : X ⟶ B) (b : B' ⟶ B) : Prop where
  w : e ≫ q = q' ≫ b
  exists_lift {A A' : SSet.{u}} (i : A ⟶ A') [Mono i] {a : A ⟶ X'} {c : A' ⟶ B'} {v : A' ⟶ X}
    (h : a ≫ q' = i ≫ c) (h' : a ≫ e = i ≫ v) (hv : v ≫ q = c ≫ b) :
    ∃ l : A' ⟶ X', i ≫ l = a ∧ l ≫ q' = c ∧ l ≫ e = v

namespace IsTrivialSquare

variable {e : X' ⟶ X} {q' : X' ⟶ B'} {q : X ⟶ B} {b : B' ⟶ B}

/-- Pullback squares are trivial. -/
theorem of_isPullback (sq : IsPullback e q' q b) : IsTrivialSquare e q' q b :=
  ⟨sq.w, fun i _ a c v h h' hv => ⟨sq.lift v c hv, sq.hom_ext (by simp [h']) (by simp [h]),
    sq.lift_snd _ _ _, sq.lift_fst _ _ _⟩⟩

/-- Trivial squares can be put side by side. -/
theorem comp {e' : X'' ⟶ X'} {q'' : X'' ⟶ B''} {b' : B'' ⟶ B'} (h' : IsTrivialSquare e' q'' q' b')
    (h : IsTrivialSquare e q' q b) : IsTrivialSquare (e' ≫ e) q'' q (b' ≫ b) := by
  refine ⟨by rw [Category.assoc, h.w, ← Category.assoc, h'.w, Category.assoc],
    fun i _ a c v h₁ h₂ h₃ => ?_⟩
  obtain ⟨l, hl, hl', rfl⟩ := h.exists_lift i (a := a ≫ e') (c := c ≫ b')
    (by rw [Category.assoc, h'.w, reassoc_of% h₁]) ((Category.assoc _ _ _).trans h₂)
    (h₃.trans (Category.assoc _ _ _).symm)
  obtain ⟨m, hm, hm', rfl⟩ := h'.exists_lift i h₁ hl.symm hl'
  exact ⟨m, hm, hm', (Category.assoc _ _ _).symm⟩

/-- Maps out of a simplicial set keep trivial squares. -/
theorem ihom (h : IsTrivialSquare e q' q b) (T : SSet.{u}) :
    IsTrivialSquare ((ihom T).map e) ((ihom T).map q') ((ihom T).map q) ((ihom T).map b) := by
  refine ⟨by rw [← Functor.map_comp, h.w, Functor.map_comp], fun i _ a c v h₁ h₂ h₃ => ?_⟩
  have := mono_whiskerLeft (X := T) i
  obtain ⟨l, hl, hl', hl''⟩ := h.exists_lift (T ◁ i) (a := uncurry a) (c := uncurry c)
    (v := uncurry v)
    (by rw [← MonoidalClosed.uncurry_natural_right, h₁, MonoidalClosed.uncurry_natural_left])
    (by rw [← MonoidalClosed.uncurry_natural_right, h₂, MonoidalClosed.uncurry_natural_left])
    (by rw [← MonoidalClosed.uncurry_natural_right, h₃, MonoidalClosed.uncurry_natural_right])
  refine ⟨curry l, ?_, ?_, ?_⟩
  · rw [← MonoidalClosed.curry_natural_left, hl, MonoidalClosed.curry_uncurry]
  · rw [← MonoidalClosed.curry_natural_right, hl', MonoidalClosed.curry_uncurry]
  · rw [← MonoidalClosed.curry_natural_right, hl'', MonoidalClosed.curry_uncurry]

/-- Evaluation at a left anodyne vertex is a trivial square for a left fibration. -/
theorem evalAt (hq : SSet.leftFibrations q) (t : T _⦋0⦌)
    (ht : SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T)) :
    IsTrivialSquare (SSet.evalAt X t) ((CategoryTheory.ihom T).map q) q (SSet.evalAt B t) := by
  have hw {A Z : SSet.{u}} (a : A ⟶ (CategoryTheory.ihom T).obj Z) :
      SSet.const t ▷ A ≫ uncurry a = snd Δ[0] A ≫ a ≫ SSet.evalAt Z t := by
    rw [MonoidalClosed.uncurry_eq, SSet.evalAt, ← Category.assoc, ← Category.assoc,
      ← Category.assoc]
    congr 1
  refine ⟨(KeepsLifts.evalAt hq t ht).w, fun {A A'} i _ a c v h₁ h₂ h₃ => ?_⟩
  obtain ⟨L, hL, hL', hL''⟩ := hq.exists_lift_pushoutProduct _ i
    (SSet.leftAnodyne_pushoutObjObjι' _ ht) (uncurry c) (snd _ _ ≫ v) (uncurry a)
    (by rw [Category.assoc, h₃, hw]) (by
      rw [← MonoidalClosed.uncurry_natural_right, h₁, MonoidalClosed.uncurry_natural_left])
    (by rw [hw, h₂, whiskerLeft_snd_assoc])
  refine ⟨curry L, ?_, ?_, ?_⟩
  · rw [← MonoidalClosed.curry_natural_left, hL'', MonoidalClosed.curry_uncurry]
  · rw [← MonoidalClosed.curry_natural_right, hL, MonoidalClosed.curry_uncurry]
  · have := hw (curry L)
    rw [MonoidalClosed.uncurry_curry, hL'] at this
    have hs : lift (SSet.stdSimplex.isTerminalObj₀.from A') (𝟙 A') ≫ snd Δ[0] A' = 𝟙 A' := by simp
    rw [← Category.id_comp (curry L ≫ _), ← hs, Category.assoc, ← this, ← Category.assoc, hs,
      Category.id_comp]

/-- A trivial square lifts vertices. -/
theorem exists_vertex (h : IsTrivialSquare e q' q b) {c : B' _⦋0⦌} {v : X _⦋0⦌}
    (hv : q.app _ v = b.app _ c) : ∃ x : X' _⦋0⦌, q'.app _ x = c ∧ e.app _ x = v := by
  obtain ⟨l, -, h₁, h₂⟩ := h.exists_lift (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (a := SSet.Subcomplex.isInitialBot.to X') (c := SSet.yonedaEquiv.symm c)
    (v := SSet.yonedaEquiv.symm v) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _) (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, hv]))
  exact ⟨SSet.yonedaEquiv l, by rw [← SSet.yonedaEquiv_comp, h₁, Equiv.apply_symm_apply],
    by rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]⟩

/-- A trivial square lifts edges with given ends. -/
theorem exists_edge (h : IsTrivialSquare e q' q b) {x y : X' _⦋0⦌}
    (c : SSet.Edge (q'.app _ x) (q'.app _ y)) (v : SSet.Edge (e.app _ x) (e.app _ y))
    (hv : q.app _ v.edge = b.app _ c.edge) :
    ∃ f : SSet.Edge x y, q'.app _ f.edge = c.edge ∧ e.app _ f.edge = v.edge := by
  obtain ⟨σ, hσ⟩ := SSet.boundary.exists_desc₁ ![SSet.yonedaEquiv.symm y, SSet.yonedaEquiv.symm x]
  have key {Y : SSet.{u}} (g : X' ⟶ Y) (s : SSet.Edge (g.app _ x) (g.app _ y)) :
      σ ≫ g = ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm s.edge :=
    ((boundary_ι_comp_eq_iff _ _).2 fun i => by
      rw [Equiv.apply_symm_apply, ← Category.assoc, hσ, SSet.yonedaEquiv_comp]
      fin_cases i
      exacts [s.tgt_eq.trans (congrArg _ (Equiv.apply_symm_apply _ _).symm),
        s.src_eq.trans (congrArg _ (Equiv.apply_symm_apply _ _).symm)]).symm
  obtain ⟨l, h₀, h₁, h₂⟩ := h.exists_lift ∂Δ[1].ι (key q' c) (key e v)
    (SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, hv]))
  have h₃ := (boundary_ι_comp_eq_iff _ _).1 h₀
  simp only [hσ] at h₃
  have h₄ {Y : SSet.{u}} {g : X' ⟶ Y} {s : Y _⦋1⦌} (hl : l ≫ g = SSet.yonedaEquiv.symm s) :
      g.app _ (SSet.yonedaEquiv l) = s :=
    (SSet.yonedaEquiv_comp l g).symm.trans (SSet.yonedaEquiv.eq_symm_apply.1 hl)
  exact ⟨.mk (SSet.yonedaEquiv l) ((h₃ 1).trans (Equiv.apply_symm_apply _ _))
    ((h₃ 0).trans (Equiv.apply_symm_apply _ _)), h₄ h₁, h₄ h₂⟩

end IsTrivialSquare

section

variable {P Q P' Q' T' V V' : SSet.{u}} {U : V' ⟶ V} {F : P ⟶ Q} {F' : P' ⟶ Q'} {f : P ⟶ P'}
  {f' : Q ⟶ Q'} {r : T' ⟶ T} {a : P ⟶ (ihom T).obj V'} {b : Q ⟶ (ihom T).obj V}
  {a' : P' ⟶ (ihom T').obj V'} {b' : Q' ⟶ (ihom T').obj V}

/-- The diagram of the image of a vertex is the restricted diagram. -/
theorem homVertexEquiv_symm_app_of_pre (w : f' ≫ b' = b ≫ (MonoidalClosed.pre r).app V)
    (y : Q _⦋0⦌) : (homVertexEquiv _ _).symm (b'.app _ (f'.app _ y)) =
      r ≫ (homVertexEquiv _ _).symm (b.app _ y) := by
  have h : b'.app _ (f'.app _ y) = ((MonoidalClosed.pre r).app V).app (op ⦋0⦌) (b.app _ y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) y
  rw [h]
  exact homVertexEquiv_symm_pre_app r _

/-- The diagram of the image of a vertex is the composite diagram. -/
theorem homVertexEquiv_symm_app_of_map (w : a ≫ (ihom T).map U = F ≫ b) (x : P _⦋0⦌) :
    (homVertexEquiv _ _).symm (a.app _ x) ≫ U =
      (homVertexEquiv _ _).symm (b.app _ (F.app _ x)) := by
  have h : b.app _ (F.app _ x) = ((ihom T).map U).app (op ⦋0⦌) (a.app _ x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) x).symm
  rw [h]
  exact (homVertexEquiv_symm_map_app U _).symm

/-- Let two trivial squares present lifts along `F` and `F'` as lifts of diagrams along `U`.  Then a
vertex over the image of `y` is, up to a path in the fibre, the image of one over `y` if its diagram
is equivalent to the restriction of a lift of the diagram of `y`. -/
theorem exists_lift_of_isTrivialSquare (sq : IsTrivialSquare a F ((ihom T).map U) b)
    (sq' : IsTrivialSquare a' F' ((ihom T').map U) b') (w : f ≫ F' = F ≫ f')
    (wa : f ≫ a' = a ≫ (MonoidalClosed.pre r).app V')
    (wb : f' ≫ b' = b ≫ (MonoidalClosed.pre r).app V) {y : Q _⦋0⦌} {x' : P' _⦋0⦌}
    (hxy : F'.app _ x' = f'.app _ y)
    (h : ∀ {A : T ⟶ V} {B : T' ⟶ V'}, A = (homVertexEquiv _ _).symm (b.app _ y) → B ≫ U = r ≫ A →
      ∃ A' : T ⟶ V', A' ≫ U = A ∧ AreNaturallyEquivalentOver U (r ≫ A') B) :
    ∃ x : P _⦋0⦌, F.app _ x = y ∧ ∃ e : SSet.Edge (f.app _ x) x',
      F'.app _ e.edge = Q'.σ 0 (f'.app _ y) := by
  obtain ⟨A', hA', -, H, h₀, h₁, h₂, -⟩ := h rfl (B := (homVertexEquiv _ _).symm (a'.app _ x')) (by
    rw [homVertexEquiv_symm_app_of_map sq'.w x', hxy]
    exact homVertexEquiv_symm_app_of_pre wb y)
  obtain ⟨x, rfl, hx⟩ := sq.exists_vertex (c := y) (v := homVertexEquiv _ _ A')
    ((homVertexEquiv _ _).symm.injective ((homVertexEquiv_symm_map_app _ _).trans
      ((congrArg (· ≫ U) ((homVertexEquiv _ _).symm_apply_apply A')).trans hA')))
  have hF : F'.app (op ⦋0⦌) (f.app _ x) = f'.app _ (F.app _ x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) x
  have hs : a'.app (op ⦋0⦌) (f.app _ x) = homVertexEquiv _ _ (r ≫ A') := by
    refine (homVertexEquiv _ _).symm.injective ((homVertexEquiv_symm_app_of_pre wa x).trans ?_)
    rw [hx, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hH := ComplementaryLemmas.δ_yonedaEquiv_curry H
  obtain ⟨e, he, -⟩ := sq'.exists_edge (x := f.app _ x) (y := x')
    ((SSet.Edge.id (f'.app _ (F.app _ x))).ofEq hF.symm hxy.symm)
    (SSet.Edge.mk (SSet.yonedaEquiv (MonoidalClosed.curry H)) (hH.1.trans (by rw [h₀, hs]))
      (hH.2.trans (by rw [h₁, Equiv.apply_symm_apply]))) (by
      have hc : curry (fst T' Δ[1] ≫ (r ≫ A') ≫ U) =
          SSet.const (homVertexEquiv _ _ ((r ≫ A') ≫ U)) := by
        ext m t
        exact Functor.functorHom_ext fun Y f => rfl
      have hv : b'.app (op ⦋0⦌) (f'.app _ (F.app _ x)) = homVertexEquiv _ _ ((r ≫ A') ≫ U) := by
        refine (homVertexEquiv _ _).symm.injective ?_
        rw [← hF, ← homVertexEquiv_symm_app_of_map sq'.w, hs, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
      refine (ihom_map_yonedaEquiv_curry H).trans ?_
      rw [h₂, hc, yonedaEquiv_const_edge, ← hv]
      exact (SSet.σ_naturality_apply b' 0 _).symm)
  exact ⟨x, rfl, e, he⟩

end

end InfinityCat
