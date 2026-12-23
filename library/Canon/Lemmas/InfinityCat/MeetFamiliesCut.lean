import Canon.Lemmas.InfinityCat.CoCartesianDescent
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.MeetFamiliesFrame

/-!
# The finite families of a meet-semilattice, pulled back along the cut functor

Let `L` be a meet-semilattice with a greatest element.  The nerve of the finite families of
elements of `L` is a symmetric monoidal infinity-category over the nerve of the finite pointed
sets, and its pullback along the nerve of the cut functor is a monoidal infinity-category
`p : V ⟶ NDelta 1`.  This file identifies the underlying infinity-category of `p` with the
nerve of `L` and computes the functors associated to the edges of `NDelta 1`: they descend to
the pushforwards of families along the pointed maps that the cut functor assigns to the
edges, the two projections of a family indexed by the two cells of `[2]`, and its fold, which
takes the meet.  All maps into the nerve of a poset that are naturally equivalent are equal.

Only the values of the cut functor on `[1]`, on `[2]`, on its two cells and on the active map
`[1] → [2]` are used, and the results are stated for the pullbacks along any map
`g : NDelta 1 ⟶ NFin` with these values (`InfinityCat.NDelta.CutsTwo`).

## Main definitions

* `InfinityCat.NDelta.CutsTwo`: a map `NDelta 1 ⟶ NFin` cuts `[2]` into two points.
* `InfinityCat.OrderPair`: the pairs of elements of `L`, with the product order.
* `InfinityCat.nerveProdOrderIso`: the product of two copies of the nerve of a preorder is
  the nerve of the product order.
* `InfinityCat.MeetFam.deltaIso`: the underlying infinity-category of `p` is the nerve of `L`.
* `InfinityCat.MeetFam.infMap`: the meet, as a map `nerve L ⊗ nerve L ⟶ nerve L`.

## Main results

* `InfinityCat.MeetFam.eq_of_isAssociatedFunctor_of_isPullback`: the functors associated to
  the edges of the base of a pullback of the finite families are the pushforwards.
* `InfinityCat.NDelta.cut_edgeMk_δ_one`: the cut functor sends the active map `[1] → [2]` to
  the fold of the two cells.
* `InfinityCat.NDelta.cutsTwo_cut`: the nerve of the cut functor cuts `[2]` into two points.
* `InfinityCat.MeetFam.nerveEquiv_deltaIso_app_comp`: the functor of the active map
  `[1] → [2]`, composed with an inverse of the Segal equivalence, sends objects carrying `a`
  and `b` to an object carrying `a ⊓ b`.
* `InfinityCat.MeetFam.exists_homotopy_comp_fst`: there is a natural transformation from that
  composite to the first projection.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

section Descent

variable {X' X S' S : SSet.{w}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}

/-- Descent of associated functors along a pullback square, for an edge of the base of the
right-hand map known to be the image of the given edge, and for isomorphisms of the fibres
induced by the top map. -/
theorem IsAssociatedFunctor.of_isPullback_of_forall_of_eq (sq : IsPullback t p' p g)
    (hdesc : ∀ e : X' _⦋1⦌, IsCoCartesianEdge p' e → IsCoCartesianEdge p (t.app _ e))
    {s s' : S' _⦋0⦌} (f : Edge s s') {v v' : S _⦋0⦌} (φ : Edge v v')
    (hs : g.app _ s = v) (hs' : g.app _ s' = v') (hf : g.app _ f.edge = φ.edge)
    (e : (fibre p' s : SSet.{w}) ≅ (fibre p v : SSet.{w}))
    (he : e.hom ≫ (fibre p v).ι = (fibre p' s).ι ≫ t)
    (e' : (fibre p' s' : SSet.{w}) ≅ (fibre p v' : SSet.{w}))
    (he' : e'.hom ≫ (fibre p v').ι = (fibre p' s').ι ≫ t)
    {F : (fibre p' s : SSet.{w}) ⟶ (fibre p' s' : SSet.{w})} (hF : IsAssociatedFunctor p' f F) :
    IsAssociatedFunctor p φ (e.inv ≫ F ≫ e'.hom) := by
  subst hs hs'
  obtain rfl : f.map g = φ := Edge.ext hf
  obtain rfl : e = fibreIsoOfIsPullback sq s :=
    Iso.ext ((cancel_mono (fibre p _).ι).1 (he.trans (fibreIsoOfIsPullback_hom_ι sq s).symm))
  obtain rfl : e' = fibreIsoOfIsPullback sq s' :=
    Iso.ext ((cancel_mono (fibre p _).ι).1 (he'.trans (fibreIsoOfIsPullback_hom_ι sq s').symm))
  exact hF.of_isPullback_of_forall sq hdesc f

end Descent

namespace MeetFam

variable {L : Type w} [SemilatticeInf L] [OrderTop L]

section BaseChange

variable {V S : SSet.{w}} {t : V ⟶ nerve (MeetFam L)} {p : V ⟶ S} {g : S ⟶ NFin.{w}}

/-- In a pullback of the nerve of the finite families of elements of `L`, a functor associated
to an edge whose image is the edge of a pointed map `α` is, through the isomorphisms of the
fibres, the pushforward along `α`. -/
theorem eq_of_isAssociatedFunctor_of_isPullback (sq : IsPullback t p (proj L) g)
    {s s' : S _⦋0⦌} (f : Edge s s') {m k : ℕ} (α : FinPtd.of.{w} m ⟶ FinPtd.of k)
    (hs : g.app _ s = NFin.pt m) (hs' : g.app _ s' = NFin.pt k)
    (hf : g.app _ f.edge = (nerve.edgeMk α).edge)
    (e : (fibre p s : SSet.{w}) ≅ (fibre (proj L) (NFin.pt m) : SSet.{w}))
    (he : e.hom ≫ (fibre (proj L) (NFin.pt m)).ι = (fibre p s).ι ≫ t)
    (e' : (fibre p s' : SSet.{w}) ≅ (fibre (proj L) (NFin.pt k) : SSet.{w}))
    (he' : e'.hom ≫ (fibre (proj L) (NFin.pt k)).ι = (fibre p s').ι ≫ t)
    {F : (fibre p s : SSet.{w}) ⟶ (fibre p s' : SSet.{w})} (hF : IsAssociatedFunctor p f F) :
    F = e.hom ≫ pushMap α ≫ e'.inv := by
  have h := hF.of_isPullback_of_forall_of_eq sq
    (fun _ hc => isCoCartesianEdge_app_of_isPullback (index L) sq isCoCartesianFibration_proj hc)
    f (nerve.edgeMk α) hs hs' hf e he e' he'
  have h' : e.inv ≫ F ≫ e'.hom = pushMap α := eq_pushMap_of_isAssociatedFunctor α h
  rw [← h']
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

end BaseChange

end MeetFam

namespace NDelta

open DeltaN

/-- The nerve of the cut functor sends the edge of the active map `[1] → [2]` onto `{0, 2}`
to the edge of the pointed map that sends both cells of `[2]` to the one point. -/
theorem cut_edgeMk_δ_one :
    (NDelta.cut.{w} 1).app _ (nerve.edgeMk (Quiver.Hom.op
      (show DeltaN.of.{w} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋2⦌ from
        fun _ => SimplexCategory.δ (1 : Fin 3)))).edge =
      (NFin.fold.{w} (numCells fun _ : Fin 1 => ⦋2⦌)).edge := by
  have key : ∀ (m : ℕ) (_ : m = 1)
      (g : FinPtd.of.{w} (numCells fun _ : Fin 1 => ⦋2⦌) ⟶ FinPtd.of m),
      (∀ i, g i ≠ none) →
        ComposableArrows.mk₁ g =
          ComposableArrows.mk₁ (FinPtd.fold.{w} (numCells fun _ : Fin 1 => ⦋2⦌)) := by
    rintro m rfl g hg
    have : g = FinPtd.fold.{w} _ := funext fun i => by
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hg i)
      rw [hj]
      exact congrArg some (Subsingleton.elim _ _)
    rw [this]
  let f : DeltaN.corolla.{w} 1 ⟶ DeltaN.of fun _ : Fin 1 => ⦋2⦌ :=
    fun _ => SimplexCategory.δ (1 : Fin 3)
  have hf : IsActive f := fun _ => ⟨rfl, rfl⟩
  have e1 : (nerve.edgeMk (Quiver.Hom.op
      (show DeltaN.of.{w} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋2⦌ from
        fun _ => SimplexCategory.δ (1 : Fin 3)))).edge = ComposableArrows.mk₁ f.op := rfl
  have e2 : (NFin.fold.{w} (numCells fun _ : Fin 1 => ⦋2⦌)).edge =
      ComposableArrows.mk₁ (FinPtd.fold.{w} (numCells fun _ : Fin 1 => ⦋2⦌)) := rfl
  rw [e1, e2]
  exact (nerveMap_app_mk₁ (DeltaN.cut.{w} 1) f.op).trans
    (key _ (numCells_corolla.{w} 1) _ fun i => cut_map_ne_none_of_isActive hf i)

/-- A map `g` from `N(Δᵒᵖ)` to the nerve of the pointed finite sets *cuts `[2]` into the
points `i₀` and `i₁`* of `{*, 1, …, m}` if it sends `[1]` to `{*, 1}` and `[2]` to
`{*, 1, …, m}`, whose points other than the base point are `i₀` and `i₁`, the edges of the two
cells of `[2]` to the edges `ρ` of `i₀` and `i₁`, and the edge of the active map `[1] → [2]`
onto `{0, 2}` to the edge of the fold.  The nerve of the cut functor does. -/
structure CutsTwo (g : NDelta.{w} 1 ⟶ NFin.{w}) {m : ℕ} (i₀ i₁ : Fin m) : Prop where
  /-- The vertex `[1]` goes to `{*, 1}`. -/
  app_corolla : g.app _ (NDelta.corolla 1) = NFin.pt 1
  /-- The vertex `[2]` goes to `{*, 1, …, m}`. -/
  app_pt : g.app _ (NDelta.pt fun _ => ⦋2⦌) = NFin.pt m
  /-- The points of `{*, 1, …, m}` other than the base point are `i₀` and `i₁`. -/
  eq_or_eq : ∀ i : Fin m, i = i₀ ∨ i = i₁
  /-- The edge of the cell `{0, 1}` of `[2]` goes to the edge `ρ` of `i₀`. -/
  app_cellEdge_zero :
    g.app _ (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)).edge = (NFin.rho m i₀).edge
  /-- The edge of the cell `{1, 2}` of `[2]` goes to the edge `ρ` of `i₁`. -/
  app_cellEdge_one :
    g.app _ (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)).edge = (NFin.rho m i₁).edge
  /-- The edge of the active map `[1] → [2]` goes to the edge of the fold. -/
  app_edgeMk : g.app _ (nerve.edgeMk (Quiver.Hom.op
    (show DeltaN.of.{w} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋2⦌ from
      fun _ => SimplexCategory.δ (1 : Fin 3)))).edge = (NFin.fold m).edge

/-- The nerve of the cut functor cuts `[2]` into its two cells. -/
theorem cutsTwo_cut : CutsTwo (NDelta.cut.{w} 1)
    (cellEquiv (fun _ : Fin 1 => ⦋2⦌) fun _ => (0 : Fin 2))
    (cellEquiv (fun _ : Fin 1 => ⦋2⦌) fun _ => (1 : Fin 2)) where
  app_corolla := cut_corolla 1
  app_pt := cut_pt _
  eq_or_eq i := by
    obtain ⟨c, rfl⟩ := (cellEquiv fun _ : Fin 1 => ⦋2⦌).surjective i
    have hlt : (c 0 : ℕ) < 2 := (c 0).isLt
    have h01 : (c 0 : ℕ) = 0 ∨ (c 0 : ℕ) = 1 := by omega
    refine h01.imp (fun h => congrArg _ (funext fun k => ?_))
      fun h => congrArg _ (funext fun k => ?_)
    · rw [Subsingleton.elim k 0]
      exact Fin.ext h
    · rw [Subsingleton.elim k 0]
      exact Fin.ext h
  app_cellEdge_zero := cut_cellEdge_edge _ _
  app_cellEdge_one := cut_cellEdge_edge _ _
  app_edgeMk := cut_edgeMk_δ_one

end NDelta

section ProdOrder

/-- The pairs of elements of `L`.  They carry the product order, and with it the category
structure of a preorder rather than the one of a product of categories. -/
@[ext]
structure OrderPair (L : Type w) : Type w where
  /-- The first component. -/
  fst : L
  /-- The second component. -/
  snd : L

variable (L : Type w) [Preorder L]

/-- The product order on pairs. -/
instance OrderPair.preorder : Preorder (OrderPair L) where
  le x y := x.fst ≤ y.fst ∧ x.snd ≤ y.snd
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- The first component of a pair is monotone in the pair. -/
theorem OrderPair.monotone_fst : Monotone fun x : OrderPair L => x.fst :=
  fun _ _ h => h.1

/-- The second component of a pair is monotone in the pair. -/
theorem OrderPair.monotone_snd : Monotone fun x : OrderPair L => x.snd :=
  fun _ _ h => h.2

/-- The product of two copies of the nerve of a preorder `L` is the nerve of the product
order on pairs: a pair of chains is a chain of pairs. -/
def nerveProdOrderIso : nerve L ⊗ nerve L ≅ nerve (OrderPair L) where
  hom := nerveHomMk
    (fun x : (nerve L ⊗ nerve L) _⦋0⦌ => (⟨nerveEquiv x.1, nerveEquiv x.2⟩ : OrderPair L))
    (fun e => ⟨leOfHom (e.1.map (homOfLE (Fin.zero_le 1))),
      leOfHom (e.2.map (homOfLE (Fin.zero_le 1)))⟩)
  inv := lift (nerveMap (OrderPair.monotone_fst L).functor)
    (nerveMap (OrderPair.monotone_snd L).functor)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      refine nerve_hom_ext_of_isThin fun x => ?_
      change (nerveMap (OrderPair.monotone_fst L).functor).app (op ⦋0⦌)
        ((nerveHomMk _ _).app (op ⦋0⦌) x) = x.1
      rw [nerveHomMk_app_zero]
      exact (nerveMap_app_mk₀ _ _).trans (nerveEquiv.symm_apply_apply x.1)
    · rw [Category.assoc, lift_snd, Category.id_comp]
      refine nerve_hom_ext_of_isThin fun x => ?_
      change (nerveMap (OrderPair.monotone_snd L).functor).app (op ⦋0⦌)
        ((nerveHomMk _ _).app (op ⦋0⦌) x) = x.2
      rw [nerveHomMk_app_zero]
      exact (nerveMap_app_mk₀ _ _).trans (nerveEquiv.symm_apply_apply x.2)
  inv_hom_id := by
    refine nerve_hom_ext_of_isThin fun x => ?_
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective x
    refine Eq.trans (b := nerveEquiv.symm y) ?_ rfl
    refine (nerveHomMk_app_zero (P := OrderPair L)
      (fun x : (nerve L ⊗ nerve L) _⦋0⦌ =>
        (⟨nerveEquiv x.1, nerveEquiv x.2⟩ : OrderPair L))
      (fun e => And.intro (leOfHom (e.1.map (homOfLE (Fin.zero_le 1))))
        (leOfHom (e.2.map (homOfLE (Fin.zero_le 1))))) _).trans ?_
    refine congrArg (nerveEquiv (C := OrderPair L)).symm (OrderPair.ext ?_ ?_)
    · exact congrArg nerveEquiv (nerveMap_app_mk₀ (OrderPair.monotone_fst L).functor y)
    · exact congrArg nerveEquiv (nerveMap_app_mk₀ (OrderPair.monotone_snd L).functor y)

/-- On vertices, the isomorphism to the nerve of the product order takes a pair of vertices to
the pair of the elements they carry. -/
theorem nerveProdOrderIso_hom_app (x : (nerve L ⊗ nerve L) _⦋0⦌) :
    (nerveProdOrderIso L).hom.app (op ⦋0⦌) x =
      nerveEquiv.symm (⟨nerveEquiv x.1, nerveEquiv x.2⟩ : OrderPair L) :=
  nerveHomMk_app_zero (P := OrderPair L)
    (fun x : (nerve L ⊗ nerve L) _⦋0⦌ => (⟨nerveEquiv x.1, nerveEquiv x.2⟩ : OrderPair L))
    (fun e => And.intro (leOfHom (e.1.map (homOfLE (Fin.zero_le 1))))
      (leOfHom (e.2.map (homOfLE (Fin.zero_le 1))))) x

end ProdOrder

namespace MeetFam

variable {L : Type w} [SemilatticeInf L] [OrderTop L]

/-- The meet of a family whose indices are `i₀` and `i₁` is the meet of its members at
`i₀` and `i₁`. -/
theorem inf_univ_eq_inf {m : ℕ} {i₀ i₁ : Fin m} (h : ∀ i, i = i₀ ∨ i = i₁) (x : Fin m → L) :
    Finset.univ.inf x = x i₀ ⊓ x i₁ := by
  refine le_antisymm (le_inf (Finset.inf_le (Finset.mem_univ _))
    (Finset.inf_le (Finset.mem_univ _))) (Finset.le_inf fun i _ => ?_)
  obtain rfl | rfl := h i
  · exact inf_le_left
  · exact inf_le_right

section Cut

variable {V : SSet.{w}} {t : V ⟶ nerve (MeetFam L)} {p : V ⟶ NDelta.{w} 1}
  {g : NDelta.{w} 1 ⟶ NFin.{w}}

/-- The isomorphism from the underlying infinity-category of a pullback of the nerve of the
finite families of elements of `L`, along a map that sends `[1]` to `{*, 1}`, to the nerve of
`L`. -/
noncomputable def deltaIso (sq : IsPullback t p (proj L) g)
    (hc : g.app _ (NDelta.corolla 1) = NFin.pt 1) :
    (deltaUnderlying 1 p : SSet.{w}) ≅ nerve L :=
  (exists_fibre_iso_of_isPullback sq hc).choose ≪≫ underlyingIso

/-- Two naturally equivalent maps to the underlying infinity-category of a pullback of the
nerve of the finite families of elements of `L`, along a map that sends `[1]` to `{*, 1}`,
are equal. -/
theorem eq_of_areNaturallyEquivalent_deltaUnderlying (sq : IsPullback t p (proj L) g)
    (hc : g.app _ (NDelta.corolla 1) = NFin.pt 1) {X : SSet.{w}}
    {f f' : X ⟶ (deltaUnderlying 1 p : SSet.{w})} (h : AreNaturallyEquivalent f f') : f = f' :=
  (cancel_mono (exists_fibre_iso_of_isPullback sq hc).choose.hom).1
    (eq_of_areNaturallyEquivalent (h.comp_right _))

section SegalInverse

variable {m : ℕ} {i₀ i₁ : Fin m}
  {F₀ F₁ D : (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{w}) ⟶
    (deltaUnderlying 1 p : SSet.{w})}
  {G : (deltaUnderlying 1 p : SSet.{w}) ⊗ (deltaUnderlying 1 p : SSet.{w}) ⟶
    (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{w})}
  {f : Edge (NDelta.pt.{w} fun _ : Fin 1 => ⦋2⦌) (NDelta.pt fun _ : Fin 1 => ⦋1⦌)}

/-- For a pullback `p` of the nerve of the finite families of elements of `L` along a map `g`
that cuts `[2]` into two points, let `F₀` and `F₁` be functors associated to the edges of the
two cells of `[2]`, let `G` be a right inverse of `(F₀, F₁)` up to natural equivalence, and
let `D` be a functor associated to an edge that `g` sends to the fold of the two points.
Then `G ≫ D` sends a pair of objects carrying `a` and `b` to an object carrying the meet of
`a` and `b`. -/
theorem nerveEquiv_deltaIso_app_comp (sq : IsPullback t p (proj L) g)
    (hg : NDelta.CutsTwo g i₀ i₁) (hf : g.app _ f.edge = (NFin.fold.{w} m).edge)
    (h₀ : IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)) F₀)
    (h₁ : IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)) F₁)
    (hD : IsAssociatedFunctor p f D) (hG : AreNaturallyEquivalent (G ≫ lift F₀ F₁) (𝟙 _))
    (x : ((deltaUnderlying 1 p : SSet.{w}) ⊗ (deltaUnderlying 1 p : SSet.{w})) _⦋0⦌) :
    nerveEquiv ((deltaIso sq hg.app_corolla).hom.app _ ((G ≫ D).app _ x)) =
      nerveEquiv ((deltaIso sq hg.app_corolla).hom.app _ x.1) ⊓
        nerveEquiv ((deltaIso sq hg.app_corolla).hom.app _ x.2) := by
  let e₁ := (exists_fibre_iso_of_isPullback sq hg.app_corolla).choose
  have he₁ : e₁.hom ≫ (underlying (proj L)).ι = (deltaUnderlying 1 p).ι ≫ t :=
    (exists_fibre_iso_of_isPullback sq hg.app_corolla).choose_spec
  obtain ⟨e₂, he₂⟩ := exists_fibre_iso_of_isPullback sq hg.app_pt
  have hF₀ : F₀ = e₂.hom ≫ pushMap (FinPtd.rho.{w} m i₀) ≫ e₁.inv :=
    eq_of_isAssociatedFunctor_of_isPullback sq
      (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)) (FinPtd.rho.{w} m i₀) hg.app_pt
      hg.app_corolla hg.app_cellEdge_zero e₂ he₂ e₁ he₁ h₀
  have hF₁ : F₁ = e₂.hom ≫ pushMap (FinPtd.rho.{w} m i₁) ≫ e₁.inv :=
    eq_of_isAssociatedFunctor_of_isPullback sq
      (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)) (FinPtd.rho.{w} m i₁) hg.app_pt
      hg.app_corolla hg.app_cellEdge_one e₂ he₂ e₁ he₁ h₁
  have hD' : D = e₂.hom ≫ pushMap (FinPtd.fold.{w} m) ≫ e₁.inv :=
    eq_of_isAssociatedFunctor_of_isPullback sq f (FinPtd.fold.{w} m) hg.app_pt hg.app_corolla
      hf e₂ he₂ e₁ he₁ hD
  have hG₀ : G ≫ F₀ = fst _ _ := by
    have h := eq_of_areNaturallyEquivalent_deltaUnderlying sq hg.app_corolla
      (hG.comp_right (fst _ _))
    rwa [Category.assoc, lift_fst, Category.id_comp] at h
  have hG₁ : G ≫ F₁ = snd _ _ := by
    have h := eq_of_areNaturallyEquivalent_deltaUnderlying sq hg.app_corolla
      (hG.comp_right (snd _ _))
    rwa [Category.assoc, lift_snd, Category.id_comp] at h
  have k₀ : fst _ _ ≫ e₁.hom = G ≫ e₂.hom ≫ pushMap (FinPtd.rho.{w} m i₀) := by
    rw [← hG₀, hF₀]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have k₁ : snd _ _ ≫ e₁.hom = G ≫ e₂.hom ≫ pushMap (FinPtd.rho.{w} m i₁) := by
    rw [← hG₁, hF₁]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have kT : (G ≫ D) ≫ e₁.hom = G ≫ e₂.hom ≫ pushMap (FinPtd.fold.{w} m) := by
    rw [hD']
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have a₀ := congrArg (fun φ : (deltaUnderlying 1 p : SSet.{w}) ⊗
    (deltaUnderlying 1 p : SSet.{w}) ⟶ (underlying (proj L) : SSet.{w}) =>
      val (φ.app (op ⦋0⦌) x)) k₀
  have a₁ := congrArg (fun φ : (deltaUnderlying 1 p : SSet.{w}) ⊗
    (deltaUnderlying 1 p : SSet.{w}) ⟶ (underlying (proj L) : SSet.{w}) =>
      val (φ.app (op ⦋0⦌) x)) k₁
  have aT := congrArg (fun φ : (deltaUnderlying 1 p : SSet.{w}) ⊗
    (deltaUnderlying 1 p : SSet.{w}) ⟶ (underlying (proj L) : SSet.{w}) =>
      val (φ.app (op ⦋0⦌) x)) kT
  refine aT.trans (Eq.trans ?_ (congrArg₂ (· ⊓ ·) a₀ a₁).symm)
  simp only [val_eq_family]
  erw [family_pushMap_app, family_pushMap_app, family_pushMap_app]
  rw [push_rho, push_rho, push_fold, inf_univ_eq_inf hg.eq_or_eq]

/-- In the situation of `nerveEquiv_deltaIso_app_comp` there is a natural transformation from
`G ≫ D` to the first projection: the meet of two elements is below the first of them. -/
theorem exists_homotopy_comp_fst (sq : IsPullback t p (proj L) g)
    (hg : NDelta.CutsTwo g i₀ i₁) (hf : g.app _ f.edge = (NFin.fold.{w} m).edge)
    (h₀ : IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)) F₀)
    (h₁ : IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)) F₁)
    (hD : IsAssociatedFunctor p f D) (hG : AreNaturallyEquivalent (G ≫ lift F₀ F₁) (𝟙 _)) :
    ∃ h : ((deltaUnderlying 1 p : SSet.{w}) ⊗ (deltaUnderlying 1 p : SSet.{w})) ⊗ Δ[1] ⟶
        (deltaUnderlying 1 p : SSet.{w}),
      ι₀ ≫ h = G ≫ D ∧ ι₁ ≫ h = fst _ _ := by
  obtain ⟨H, H₀, H₁⟩ := exists_nerve_homotopy ((G ≫ D) ≫ (deltaIso sq hg.app_corolla).hom)
    (fst _ _ ≫ (deltaIso sq hg.app_corolla).hom) fun x =>
      (le_of_eq (nerveEquiv_deltaIso_app_comp sq hg hf h₀ h₁ hD hG x)).trans inf_le_left
  refine ⟨H ≫ (deltaIso sq hg.app_corolla).inv, ?_, ?_⟩
  · rw [← Category.assoc, H₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [← Category.assoc, H₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end SegalInverse

omit [OrderTop L] in
/-- The meet of the two components of a pair is monotone in the pair. -/
theorem monotone_inf : Monotone fun x : OrderPair L => x.fst ⊓ x.snd :=
  fun _ _ h => inf_le_inf h.1 h.2

variable (L) in
/-- The meet, as a map from the product of two copies of the nerve of `L` to the nerve of
`L`. -/
def infMap : nerve L ⊗ nerve L ⟶ nerve L :=
  (nerveProdOrderIso L).hom ≫ nerveMap (monotone_inf (L := L)).functor

omit [OrderTop L] in
/-- The meet map sends a pair of vertices to the meet of the elements they carry. -/
theorem nerveEquiv_infMap_app (x : (nerve L ⊗ nerve L) _⦋0⦌) :
    nerveEquiv ((infMap L).app (op ⦋0⦌) x) = nerveEquiv x.1 ⊓ nerveEquiv x.2 := by
  have h : (infMap L).app (op ⦋0⦌) x =
      (nerveMap (monotone_inf (L := L)).functor).app (op ⦋0⦌)
        (nerveEquiv.symm (⟨nerveEquiv x.1, nerveEquiv x.2⟩ : OrderPair L)) :=
    congrArg ((nerveMap (monotone_inf (L := L)).functor).app (op ⦋0⦌))
      (nerveProdOrderIso_hom_app L x)
  rw [h]
  exact congrArg nerveEquiv (nerveMap_app_mk₀ (monotone_inf (L := L)).functor _)

end Cut

end MeetFam

end InfinityCat
