/-
Chains on moduli spaces of open–closed surfaces along a map of D-branes.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OrientedClasses
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Branes
import Canon.Lemmas.StatementNotions.OpenModuli.OrientedFunctor
import Canon.FurtherNotions.OpenClosedModuli.OpenClosedUnion

/-!
# Chains on moduli spaces of open–closed surfaces along a map of D-branes

A map of sets of D-branes changes the labels of surfaces.  The determinant lines do not depend on
the labels, so it gives a symmetric monoidal functor of the categories of chains.

## Main definitions

* `FurtherNotions.OpenClosedModuli.OpenClosedChains.mapBranes`: the functor.
* `FurtherNotions.OpenClosedModuli.OpenClosedChains.mapBranesMonoidal`: the functor as a symmetric
  monoidal functor.
-/

open CategoryTheory ChainFactorization Function Set Simplicial StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L L' : Type u} {f : L → L'} {α α' β β' γ : OpenClosedBoundary L} {n : ℕ}

/-- The boundary type `α` with other D-branes. -/
abbrev withBranes (α : OpenClosedBoundary L) (s t : Fin α.numOpen → L') : OpenClosedBoundary L' :=
  ⟨α.numClosed, α.numOpen, s, t⟩

variable (f α) in
/-- The D-branes `s` and `t` are the images of those of `α`. -/
def AreImages (s t : Fin α.numOpen → L') : Prop := s = f ∘ α.src ∧ t = f ∘ α.tgt

theorem areImages_comp : AreImages f α (f ∘ α.src) (f ∘ α.tgt) := ⟨rfl, rfl⟩

variable {s t : Fin α.numOpen → L'} {s' t' : Fin β.numOpen → L'} {u v : Fin α'.numOpen → L'}
  {u' v' : Fin β'.numOpen → L'} {p q : Fin γ.numOpen → L'}

theorem AreImages.append (h : AreImages f α s t) (k : AreImages f β s' t') :
    AreImages f (α.union β) (Fin.append s s') (Fin.append t t') := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := k
  exact ⟨funext (BoundaryIso.unionMapBranes f α β).src_eq |>.symm,
    funext (BoundaryIso.unionMapBranes f α β).tgt_eq |>.symm⟩

/-- A family of surfaces with `f` applied to its D-branes. -/
def relabel (h : AreImages f α s t) (h' : AreImages f β s' t') (X : OpenClosedFamily α β n) :
    OpenClosedFamily (withBranes α s t) (withBranes β s' t') n :=
  { X.mapBranes f with
    label_incoming := fun i b z x hx =>
      ((X.mapBranes f).label_incoming i b z x hx).trans (by rw [h.1, h.2])
    label_outgoing := fun j b z x hx =>
      ((X.mapBranes f).label_outgoing j b z x hx).trans (by rw [h'.1, h'.2]) }

variable (h : AreImages f α s t) (h' : AreImages f β s' t') (k : AreImages f α' u v)
  (k' : AreImages f β' u' v') (l : AreImages f γ p q)

theorem relabel_isEmbedding {X : OpenClosedFamily α β n} {Y : OpenClosedFamily α' β' n} {φ}
    (hφ : X.IsEmbedding Y φ) : (relabel h h' X).IsEmbedding (relabel k k' Y) φ :=
  ⟨⟨hφ.1.1, hφ.1.2.1, fun b x y hy => congrArg f (hφ.1.2.2 b x y hy)⟩, hφ.2⟩

theorem relabel_isIso {X Y : OpenClosedFamily α β n} {φ} (hφ : X.IsIso Y φ) :
    (relabel h h' X).IsIso (relabel h h' Y) φ :=
  ⟨⟨hφ.1.1, hφ.1.2.1, fun b x y hy => congrArg f (hφ.1.2.2 b x y hy)⟩, hφ.2, hφ.3, hφ.4, hφ.5⟩

theorem relabel_isComposite {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily α γ n} {i j} (H : X.IsComposite Y Z i j) :
    (relabel h h' X).IsComposite (relabel h' l Y) (relabel h l Z) i j :=
  ⟨relabel_isEmbedding h h' h l H.1, relabel_isEmbedding h' l h l H.2, H.3, H.4, H.5, H.6⟩

theorem relabel_isUnion {X : OpenClosedFamily α β n} {Y : OpenClosedFamily α' β' n}
    {Z : OpenClosedFamily (α.union α') (β.union β') n} {i j} (H : X.IsUnion Y Z i j) :
    (relabel h h' X).IsUnion (relabel k k' Y) (relabel (h.append k) (h'.append k') Z) i j :=
  ⟨relabel_isEmbedding h h' _ _ H.1, relabel_isEmbedding k k' _ _ H.2, H.3, H.4, H.5, H.6, H.7, H.8⟩

section Classes

/-- An oriented family with `f` applied to its D-branes. -/
def relabelOriented (x : OrientedFamily α β n) :
    OrientedFamily (withBranes α s t) (withBranes β s' t') n := ⟨relabel h h' x.1, x.2⟩

theorem relabelOriented_comap (x : OrientedFamily α β n) {m : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) :
    relabelOriented h h' (x.comap θ) = (relabelOriented h h' x).comap θ :=
  have e : (x.comap θ).2 = (((relabelOriented h h' x).comap θ).2 :
    PairOrientation (outgoingEnds (x.1.comap θ))) := rfl
  Sigma.ext rfl (heq_of_eq e)

theorem relabelOriented_neg (x : OrientedFamily α β n) :
    relabelOriented h h' ⟨x.1, -x.2⟩ = ⟨(relabelOriented h h' x).1, -(relabelOriented h h' x).2⟩ :=
  have e : (relabelOriented h h' ⟨x.1, -x.2⟩).2 = -(relabelOriented h h' x).2 := Subtype.ext rfl
  congrArg (Sigma.mk _) e

theorem relabelOriented_isIso {x y : OrientedFamily α β n} (hxy : x.IsIso y) :
    (relabelOriented h h' x).IsIso (relabelOriented h h' y) := by
  obtain ⟨φ, hφ, ho⟩ := OrientedFamily.isIso_iff.1 hxy
  exact OrientedFamily.isIso_iff.2 ⟨φ, relabel_isIso h h' hφ, ho⟩

/-- The class of an oriented family with `f` applied to its D-branes. -/
def relabelClass (a : ((surfaceCategory L).hom α β).simplices _⦋n⦌) :
    ((surfaceCategory L').hom (withBranes α s t) (withBranes β s' t')).simplices _⦋n⦌ :=
  (relabelOriented h h' (surjInv OrientedFamily.cls_surjective a)).cls

theorem relabelClass_cls (x : OrientedFamily α β n) :
    relabelClass h h' x.cls = (relabelOriented h h' x).cls :=
  OrientedFamily.cls_eq_cls.2 (relabelOriented_isIso h h' (OrientedFamily.cls_eq_cls.1
    (surjInv_eq OrientedFamily.cls_surjective _)))

/-- The map of moduli spaces that a map of D-branes gives. -/
def relabelHom : ((surfaceCategory L).hom α β).Hom
    ((surfaceCategory L').hom (withBranes α s t) (withBranes β s' t')) where
  toFun _ := relabelClass h h'
  map_toFun θ a := by
    obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective a
    rw [relabelClass_cls, OrientedFamily.map_cls, OrientedFamily.map_cls, relabelClass_cls,
      relabelOriented_comap]
  reverse_toFun n a := by
    obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective a
    rw [relabelClass_cls, OrientedFamily.reverse_cls, OrientedFamily.reverse_cls, relabelClass_cls,
      relabelOriented_neg]
  degree_toFun n a := by
    obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective a
    rw [relabelClass_cls, OrientedFamily.degree_cls, OrientedFamily.degree_cls]
    rfl

theorem relabelClass_comp (b : ((surfaceCategory L).hom β γ).simplices _⦋n⦌)
    (a : ((surfaceCategory L).hom α β).simplices _⦋n⦌) :
    relabelClass h l (((surfaceCategory L).comp α β γ).toFun n b a) =
      ((surfaceCategory L').comp _ _ _).toFun n (relabelClass h' l b) (relabelClass h h' a) := by
  obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective a
  obtain ⟨y, rfl⟩ := OrientedFamily.cls_surjective b
  obtain ⟨z, i, j, hz, ho⟩ := x.exists_isComposite y
  rw [OrientedFamily.comp_cls ⟨i, j, hz, ho⟩, relabelClass_cls, relabelClass_cls, relabelClass_cls]
  exact (OrientedFamily.comp_cls (x := relabelOriented h h' x) (y := relabelOriented h' l y)
    (z := relabelOriented h l z) ⟨i, j, relabel_isComposite h h' l hz, ho⟩).symm

theorem relabelClass_union (a : ((surfaceCategory L).hom α β).simplices _⦋n⦌)
    (b : ((surfaceCategory L).hom α' β').simplices _⦋n⦌) :
    relabelClass (h.append k) (h'.append k') (((surfaceCategory L).union α β α' β').toFun n a b) =
      ((surfaceCategory L').union (withBranes α s t) (withBranes β s' t') (withBranes α' u v)
        (withBranes β' u' v')).toFun n (relabelClass h h' a) (relabelClass k k' b) := by
  obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective a
  obtain ⟨y, rfl⟩ := OrientedFamily.cls_surjective b
  obtain ⟨z, i, j, hz, ho⟩ := x.exists_isUnion y
  rw [OrientedFamily.union_cls ⟨i, j, hz, ho⟩, relabelClass_cls, relabelClass_cls]
  refine (relabelClass_cls _ _ z).trans ?_
  exact (OrientedFamily.union_cls (x := relabelOriented h h' x) (y := relabelOriented k k' y)
    (z := relabelOriented (h.append k) (h'.append k') z)
      ⟨i, j, relabel_isUnion h h' k k' hz, ho⟩).symm

theorem relabelClass_strip (e : BoundaryIso α β)
    (e' : BoundaryIso (withBranes α s t) (withBranes β s' t')) (hc : e'.closed = e.closed)
    (ho : e'.intervals = e.intervals) : relabelClass h h' ((surfaceCategory L).strip n e) =
      (surfaceCategory L').strip n e' := by
  obtain ⟨x, hx, h₁⟩ := OrientedFamily.exists_isThin n e
  rw [OrientedFamily.strip_eq ⟨hx, h₁⟩, relabelClass_cls]
  obtain ⟨c', i', hs, ht⟩ := e'
  obtain rfl : c' = e.closed := hc
  obtain rfl : i' = e.intervals := ho
  exact (OrientedFamily.strip_eq (x := relabelOriented h h' x) ⟨hx, h₁⟩).symm

end Classes

section Chains

variable {K : Type u} [CommRing K] {d e : ℤ}

/-- A chain with `f` applied to the D-branes of its surfaces. -/
def relabelChain : SurfaceChains (det K d α β) →ₗ[K]
    SurfaceChains (det K d (withBranes α s t) (withBranes β s' t')) :=
  (classEquiv K d _ _).symm.toLinearMap ∘ₗ (relabelHom h h').mapChains K d ∘ₗ
    (classEquiv K d α β).toLinearMap

theorem classEquiv_relabelChain (x : SurfaceChains (det K d α β)) :
    classEquiv K d _ _ (relabelChain h h' x) =
      (relabelHom h h').mapChains K d (classEquiv K d α β x) :=
  (classEquiv K d _ _).apply_symm_apply _

theorem relabelChain_comp (y : SurfaceChains (det K d β γ)) (x : SurfaceChains (det K d α β)) :
    relabelChain h l (comp K d α β γ y x) =
      comp K d _ _ _ (relabelChain h' l y) (relabelChain h h' x) :=
  (classEquiv K d _ _).injective (by
    rw [classEquiv_relabelChain, classEquiv_comp, classEquiv_comp, classEquiv_relabelChain,
      classEquiv_relabelChain]
    exact OrientedCategory.Hom.mapChains_cross _ _ _ _ _ (fun _ => relabelClass_comp h h' l) _ _)

theorem heq_of_classEquiv {ξ ξ' η η' : OpenClosedBoundary L'} (hξ : ξ = ξ') (hη : η = η')
    {x : SurfaceChains (det K d ξ η)} {y : SurfaceChains (det K d ξ' η')}
    (h : HEq (classEquiv K d ξ η x) (classEquiv K d ξ' η' y)) : HEq x y := by
  subst hξ hη
  exact heq_of_eq ((classEquiv K d ξ η).injective (eq_of_heq h))

theorem relabelChain_union (x : SurfaceChains (det K d α β)) (y : SurfaceChains (det K d α' β')) :
    relabelChain (h.append k) (h'.append k') (union K d α β α' β' x y) =
      union K d (withBranes α s t) (withBranes β s' t') (withBranes α' u v) (withBranes β' u' v')
        (relabelChain h h' x) (relabelChain k k' y) := by
  have h₁ := classEquiv_union (α := withBranes α s t) (α' := withBranes β s' t')
    (β := withBranes α' u v) (β' := withBranes β' u' v') (relabelChain h h' x) (relabelChain k k' y)
  have h₂ := classEquiv_relabelChain (h.append k) (h'.append k') (union K d α β α' β' x y)
  rw [classEquiv_relabelChain, classEquiv_relabelChain] at h₁
  rw [classEquiv_union] at h₂
  have h₃ := h₂.trans ((OrientedCategory.Hom.mapChains_cross _ ((surfaceCategory L').union _ _ _ _)
    (relabelHom h h') (relabelHom k k') _ (fun _ => relabelClass_union h h' k k') _ _).trans
      h₁.symm)
  have hα : (withBranes α s t).union (withBranes α' u v) =
    withBranes (α.union α') (Fin.append s u) (Fin.append t v) := rfl
  have hβ : (withBranes β s' t').union (withBranes β' u' v') =
    withBranes (β.union β') (Fin.append s' u') (Fin.append t' v') := rfl
  exact eq_of_heq (heq_of_classEquiv hα.symm hβ.symm (heq_of_eq h₃))

theorem relabelChain_thin (e : BoundaryIso α β)
    (e' : BoundaryIso (withBranes α s t) (withBranes β s' t')) (hc : e'.closed = e.closed)
    (ho : e'.intervals = e.intervals) : relabelChain h h' (thin K d e) = thin K d e' :=
  (classEquiv K d _ _).injective (by
    rw [classEquiv_relabelChain, classEquiv_thin, classEquiv_thin, OrientedCategory.stripChain,
      OrientedSimplicialSet.Hom.mapChains_chain]
    exact congrArg _ (relabelClass_strip h h' e e' hc ho))

theorem boundary_relabelChain (x : SurfaceChains (det K d α β)) :
    SurfaceChains.boundary (det K d _ _) (relabelChain h h' x) =
      relabelChain h h' (SurfaceChains.boundary (det K d α β) x) :=
  (classEquiv K d _ _).injective (by
    rw [classEquiv_boundary, classEquiv_relabelChain, classEquiv_relabelChain, classEquiv_boundary,
      OrientedSimplicialSet.Hom.boundary_mapChains])

theorem relabelChain_mem {m : ℤ} {x : SurfaceChains (det K d α β)}
    (hx : x ∈ SurfaceChains.ofDegree (det K d α β) m) :
    relabelChain h h' x ∈ SurfaceChains.ofDegree (det K d _ _) m := by
  rw [mem_ofDegree_iff, classEquiv_relabelChain]
  exact OrientedSimplicialSet.Hom.mapChains_mem _ (mem_ofDegree_iff.1 hx)

variable (f) in
/-- A simplex with `f` applied to the D-branes of its surfaces, with the same section. -/
def mapSimplex (x : TwistedSimplex (det K d α β) n e) :
    TwistedSimplex (det K d (mapBoundary f α) (mapBoundary f β)) n e :=
  ⟨x.1.mapBranes f, x.1.mapSections f x.2⟩

theorem line_mapSimplex (x : TwistedSimplex (det K d α β) n e) :
    line (mapSimplex f x) = line x :=
  have h := surfaceLine.pull_of_eq_id (hf := x.1.isLineIso_branesMap f) rfl
    (x.2 : x.1.detSections K d e).1
  have h' : IsEndRelative x.1 (x.1.mapSections f x.2).1 (line x) :=
    isEndRelative_iff.2 (congrArg (endEquiv x.1) h)
  (isEndRelative_iff (X := x.1.mapBranes f)).1 h'

theorem toChain_mapSimplex (x : TwistedSimplex (det K d α β) n e)
    {o : PairOrientation (outgoingEnds x.1)} {r : K} (h : line x = r • o.power K d) :
    toChain (mapSimplex f x) = r • OrientedSimplicialSet.chain K d
      (relabelOriented (f := f) areImages_comp areImages_comp ⟨x.1, o⟩).cls :=
  toChain_eq (x := mapSimplex f x) (o := o) (r := r) ((line_mapSimplex x).trans h)

theorem relabelChain_surfaceChain (x : TwistedSimplex (det K d α β) n e) :
    relabelChain areImages_comp areImages_comp (surfaceChain x) = surfaceChain (mapSimplex f x) :=
  (classEquiv K d _ _).injective (by
    obtain ⟨o, r, h⟩ := exists_line_eq x
    rw [classEquiv_relabelChain, classEquiv_surfaceChain, toChain_eq h, map_smul,
      OrientedSimplicialSet.Hom.mapChains_chain, classEquiv_surfaceChain, toChain_mapSimplex x h,
      ← relabelClass_cls]
    rfl)

/-- Strips and annuli that only rewrite the images of D-branes commute with `relabelChain`. -/
theorem comp_relabelChain {s₁ t₁ : Fin α.numOpen → L'} {s₁' t₁' : Fin β.numOpen → L'}
    (h₁ : AreImages f α s₁ t₁) (h₁' : AreImages f β s₁' t₁')
    (e : BoundaryIso (withBranes α s t) (withBranes α s₁ t₁))
    (e' : BoundaryIso (withBranes β s' t') (withBranes β s₁' t₁'))
    (he : e.closed = .refl _ ∧ e.intervals = .refl _)
    (he' : e'.closed = .refl _ ∧ e'.intervals = .refl _) (x : SurfaceChains (det K d α β)) :
    comp K d _ _ _ (thin K d e') (relabelChain h h' x) =
      comp K d _ _ _ (relabelChain h₁ h₁' x) (thin K d e) := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₁'
  obtain rfl : e = .refl _ := BoundaryIso.ext_apply (fun c => by rw [he.1]; rfl)
    fun o => by rw [he.2]; rfl
  obtain rfl : e' = .refl _ := BoundaryIso.ext_apply (fun c => by rw [he'.1]; rfl)
    fun o => by rw [he'.2]; rfl
  rw [thin_refl_comp, comp_thin_refl]

variable (f) in
/-- A map of D-branes respects disjoint unions. -/
theorem comp_union_relabelChain (x : SurfaceChains (det K d α β))
    (y : SurfaceChains (det K d α' β')) :
    comp K d ((mapBoundary f α).union (mapBoundary f α')) ((mapBoundary f β).union
        (mapBoundary f β')) (mapBoundary f (β.union β')) (thin K d (.unionMapBranes f β β'))
        (union K d (mapBoundary f α) (mapBoundary f β) (mapBoundary f α') (mapBoundary f β')
          (relabelChain areImages_comp areImages_comp x)
            (relabelChain areImages_comp areImages_comp y)) =
      comp K d ((mapBoundary f α).union (mapBoundary f α')) (mapBoundary f (α.union α'))
        (mapBoundary f (β.union β'))
          (relabelChain areImages_comp areImages_comp (union K d α β α' β' x y))
            (thin K d (.unionMapBranes f α α')) := by
  have h₁ := relabelChain_union (f := f) (areImages_comp (α := α)) (areImages_comp (α := β))
    (areImages_comp (α := α')) (areImages_comp (α := β')) x y
  have h₂ := comp_relabelChain (f := f) (K := K) (d := d) (α := α.union α') (β := β.union β')
    (areImages_comp.append areImages_comp) (areImages_comp.append areImages_comp)
    areImages_comp areImages_comp (.unionMapBranes f α α') (.unionMapBranes f β β')
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (union K d α β α' β' x y)
  exact (congrArg (comp K d ((mapBoundary f α).union (mapBoundary f α')) ((mapBoundary f β).union
    (mapBoundary f β')) (mapBoundary f (β.union β')) (thin K d (.unionMapBranes f β β')))
      h₁.symm).trans h₂

end Chains

namespace OpenClosedChains

open DGSymmetricMonoidalCategory

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} (f : L → L')

/-- The functor of chains that a map of D-branes gives. -/
def mapBranes : OpenClosedChains K d L ⥤ OpenClosedChains K d L' where
  obj X := ⟨mapBoundary f X.boundary⟩
  map x := chain.symm (relabelChain areImages_comp areImages_comp (chain x))
  map_id _ := chain.injective (relabelChain_thin _ _ (.refl _) (.refl _) rfl rfl)
  map_comp x y := chain.injective (relabelChain_comp _ _ _ (chain y) (chain x))

/-- The union of two boundary types with other D-branes is their union with other D-branes. -/
def branesUnion (X Y : OpenClosedChains K d L) :
    tensorObj (R := K) ((mapBranes f).obj X) ((mapBranes f).obj Y) ≅
      (mapBranes f).obj (tensorObj (R := K) X Y) :=
  thinIso (.unionMapBranes f X.boundary Y.boundary)

theorem chain_map {X Y : OpenClosedChains K d L} (x : X ⟶ Y) : chain ((mapBranes f).map x) =
    relabelChain areImages_comp areImages_comp (chain x) := rfl

theorem chain_branesUnion (X Y : OpenClosedChains K d L) :
    chain (branesUnion f X Y).hom = thin K d (.unionMapBranes f X.boundary Y.boundary) :=
  chain_thinIso _

theorem thinIso_comp {X Y Z : OpenClosedChains K d L} (e : BoundaryIso X.boundary Y.boundary)
    (e' : BoundaryIso Y.boundary Z.boundary) :
    (thinIso e).hom ≫ (thinIso e').hom = (thinIso (X := X) (Y := Z) (e.trans e')).hom :=
  thin_comp_thin e e'

theorem mapBranes_thinIso {X Y : OpenClosedChains K d L}
    (e : BoundaryIso X.boundary Y.boundary) : (mapBranes f).map (thinIso e).hom =
      (thinIso (X := (mapBranes f).obj X) (Y := (mapBranes f).obj Y) (e.mapBranes f)).hom :=
  relabelChain_thin _ _ e (e.mapBranes f) rfl rfl

theorem braiding_branesUnion (X Y : OpenClosedChains K d L) :
    (braiding (R := K) ((mapBranes f).obj X) ((mapBranes f).obj Y)).hom ≫
        (branesUnion f Y X).hom =
      (branesUnion f X Y).hom ≫ (mapBranes f).map (braiding (R := K) X Y).hom := by
  have h₁ := mapBranes_thinIso (K := K) (d := d) f (X := tensorObj (R := K) X Y)
    (Y := tensorObj (R := K) Y X) (.swap X.boundary Y.boundary)
  have h₂ := thinIso_comp (K := K) (d := d)
    (X := tensorObj (R := K) ((mapBranes f).obj X) ((mapBranes f).obj Y))
    (Y := tensorObj (R := K) ((mapBranes f).obj Y) ((mapBranes f).obj X))
    (Z := (mapBranes f).obj (tensorObj (R := K) Y X)) (.swap _ _)
    (.unionMapBranes f Y.boundary X.boundary)
  have h₃ := thinIso_comp (K := K) (d := d)
    (X := tensorObj (R := K) ((mapBranes f).obj X) ((mapBranes f).obj Y))
    (Y := (mapBranes f).obj (tensorObj (R := K) X Y))
    (Z := (mapBranes f).obj (tensorObj (R := K) Y X))
    (.unionMapBranes f X.boundary Y.boundary) (.mapBranes f (.swap X.boundary Y.boundary))
  have h₄ : (BoundaryIso.swap (mapBoundary f X.boundary) (mapBoundary f Y.boundary)).trans
      (.unionMapBranes f Y.boundary X.boundary) = (BoundaryIso.unionMapBranes f X.boundary
        Y.boundary).trans (.mapBranes f (.swap X.boundary Y.boundary)) :=
    BoundaryIso.ext_apply (fun _ => rfl) fun _ => rfl
  exact (h₂.trans (congrArg (fun e => (thinIso (K := K) (d := d)
    (X := tensorObj (R := K) ((mapBranes f).obj X) ((mapBranes f).obj Y))
    (Y := (mapBranes f).obj (tensorObj (R := K) Y X)) e).hom) h₄)).trans
      (h₃.symm.trans (congrArg (_ ≫ ·) h₁.symm))

theorem tensorHom_eqToHom {X X' Y Y' : OpenClosedChains K d L} (h : X = X') (h' : Y = Y') :
    tensorHom (R := K) (eqToHom h) (eqToHom h') =
      eqToHom (congrArg₂ (tensorObj (R := K)) h h') := by
  subst h h'
  exact tensorHom_id (R := K) X Y

theorem associator_branesUnion (X Y Z : OpenClosedChains K d L) :
    tensorHom (R := K) (branesUnion f X Y).hom (𝟙 ((mapBranes f).obj Z)) ≫
        (branesUnion f (tensorObj (R := K) X Y) Z).hom ≫
          (mapBranes f).map (associator (R := K) X Y Z).hom =
      (associator (R := K) ((mapBranes f).obj X) ((mapBranes f).obj Y) ((mapBranes f).obj Z)).hom ≫
        tensorHom (R := K) (𝟙 ((mapBranes f).obj X)) (branesUnion f Y Z).hom ≫
          (branesUnion f X (tensorObj (R := K) Y Z)).hom := by
  choose h h' using fun X Y : OpenClosedChains K d L => thinIso_eq_eqToHom
    (X := tensorObj (R := K) ((mapBranes f).obj X) ((mapBranes f).obj Y))
    (Y := (mapBranes f).obj (tensorObj (R := K) X Y))
    (.unionMapBranes f X.boundary Y.boundary) (fun _ => rfl) fun _ => rfl
  have h' (X Y) : (branesUnion f X Y).hom = eqToHom (h X Y) := h' X Y
  rw [h', h', h', h', StrictDGSymmetricMonoidalCategory.associator_eq,
    StrictDGSymmetricMonoidalCategory.associator_eq, eqToHom_map, ← eqToHom_refl _ rfl,
    ← eqToHom_refl _ rfl, tensorHom_eqToHom, tensorHom_eqToHom]
  simp only [eqToHom_trans]

theorem tensorHom_branesUnion {X X' Y Y' : OpenClosedChains K d L} (x : X ⟶ X') (y : Y ⟶ Y') :
    tensorHom (R := K) ((mapBranes f).map x) ((mapBranes f).map y) ≫ (branesUnion f X' Y').hom =
      (branesUnion f X Y).hom ≫ (mapBranes f).map (tensorHom (R := K) x y) := by
  refine chain.injective ?_
  rw [chain_comp, chain_comp, chain_tensorHom, chain_branesUnion, chain_branesUnion, chain_map,
    chain_map, chain_map]
  exact comp_union_relabelChain f (chain x) (chain y)

/-- A map of D-branes as a symmetric monoidal functor. -/
def mapBranesMonoidal :
    DGSymmetricMonoidalFunctor K (OpenClosedChains K d L) (OpenClosedChains K d L') where
  toFunctor := mapBranes f
  map_add := map_add (relabelChain areImages_comp areImages_comp)
  map_smul := map_smul (relabelChain areImages_comp areImages_comp)
  map_mem h := relabelChain_mem _ _ h
  map_d x := (boundary_relabelChain _ _ x).symm
  μ X Y := (branesUnion f X Y).hom
  μ_mem _ _ := ⟨thin_mem _, boundary_thin _⟩
  μ_natural := tensorHom_branesUnion f
  associativity := associator_branesUnion f
  symmetry := braiding_branesUnion f

end OpenClosedChains

end FurtherNotions.OpenClosedModuli
