import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.IntegralTransform.TotalisationConservative

/-!
# Detecting invertibility of morphisms of sections

For an inner fibration over a nerve, two squares with coCartesian sides over one arrow have
invertible sides at the targets together.  Hence a morphism of sections is invertible at an object
`x` as soon as it is invertible at objects `aᵢ` receiving arrows from `x` that go to coCartesian
edges, if the functors associated to these arrows give an equivalence from the fibre over `x` to
the product of the fibres over the `aᵢ`.  This is the reason why algebras and modules have
conservative forgetful functors (Lurie, *Higher algebra*, Lemma 3.2.2.6).

## Main results

* `InfinityCat.isInvertibleEdge_subcomplex`: invertibility in a simplicial subset of a fibre.
* `InfinityCat.isInvertibleEdge_pi`: invertibility in a product.
* `InfinityCat.IsEquivalence.isInvertibleEdge_of_map`: equivalences reflect invertibility.
* `InfinityCat.isInvertibleEdge_evalAt_of_segal`: the criterion for sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.LocalizationExistence (pairEdge homMk_square isInvertibleEdge_app)

namespace InfinityCat

/-! ### Vertices of simplicial sets of maps -/

/-- The map of a vertex of the maps out of `A` is evaluation at the vertex. -/
theorem homVertexEquiv_symm_eq_lift_ev {A T : SSet.{u}} (w : ((ihom A).obj T) _⦋0⦌) :
    (homVertexEquiv A T).symm w = lift (𝟙 A) (SSet.const w) ≫ (ihom.ev A).app T := by
  refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (𝟙 ((ihom A).obj T)) w).trans ?_
  rw [MonoidalClosed.uncurry_id_eq_ev]

/-- Postcomposition acts on the maps of vertices as composition. -/
theorem homVertexEquiv_symm_map_app {A T U : SSet.{u}} (p : T ⟶ U)
    (w : ((ihom A).obj T) _⦋0⦌) :
    (homVertexEquiv A U).symm (((ihom A).map p).app _ w) = (homVertexEquiv A T).symm w ≫ p := by
  rw [homVertexEquiv_symm_eq_lift_ev, homVertexEquiv_symm_eq_lift_ev, Category.assoc,
    ← ihom.ev_naturality, lift_whiskerLeft_assoc, const_comp]

/-! ### Subcomplexes of fibres, products, equivalences -/

/-- An invertible edge over a degenerate edge is invertible in every simplicial subset that
contains the simplices over that degenerate edge with vertices at its ends. -/
theorem isInvertibleEdge_subcomplex {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]
    (Z : X.Subcomplex) {s : S _⦋0⦌} {x y : (Z : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (hs : p.app _ e.edge.1 = S.σ 0 s)
    (hZ : ∀ {n : ℕ} (a : X _⦋n⦌), p.app _ a = S.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op s →
      (∀ v : ⦋0⦌ ⟶ ⦋n⦌, X.map v.op a = x.1 ∨ X.map v.op a = y.1) → a ∈ Z.obj _)
    (he : IsInvertibleEdge (e.map Z.ι)) : IsInvertibleEdge e := by
  obtain ⟨g, l, σ, τ, hσ, hτ⟩ := exists_inverses_over p he hs
  have h₁ : S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op s = S.σ 0 s :=
    congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => S.map r.op s) (Subsingleton.elim _ _)
  have h₂ : S.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op s = S.σ 0 (S.σ 0 s) := by
    rw [Subsingleton.elim (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)
      (SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)), op_comp,
      Functor.map_comp_apply]
    rfl
  have lift₁ : ∀ k : Edge (Z.ι.app _ y) (Z.ι.app _ x), p.app _ k.edge = S.σ 0 s →
      k.edge ∈ Z.obj _ := fun k hk => hZ _ (hk.trans h₁.symm) fun v => by
    rcases vertex_one v with rfl | rfl
    exacts [.inr k.src_eq, .inl k.tgt_eq]
  have verts : ∀ {a b c : X _⦋0⦌} {e₁ : Edge a b} {e₂ : Edge b c} {e₃ : Edge a c}
      (t : Edge.CompStruct e₁ e₂ e₃) (v : ⦋0⦌ ⟶ ⦋2⦌),
      X.map v.op t.simplex = a ∨ X.map v.op t.simplex = b ∨ X.map v.op t.simplex = c := by
    intro a b c e₁ e₂ e₃ t v
    rcases vertex_two v with rfl | rfl | rfl
    all_goals rw [op_comp, Functor.map_comp_apply]
    · exact .inl ((congrArg _ t.d₂).trans e₁.src_eq)
    · exact .inr (.inl ((congrArg _ t.d₂).trans e₁.tgt_eq))
    · exact .inr (.inr ((congrArg _ t.d₀).trans e₂.tgt_eq))
  have hg : p.app _ g.edge = S.σ 0 s := by
    rw [← σ.d₀, δ_naturality_apply, hσ]
    exact δ_comp_σ_self_apply (0 : Fin 2) _
  have hl : p.app _ l.edge = S.σ 0 s := by
    rw [← τ.d₂, δ_naturality_apply, hτ]
    exact (δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) _).trans
      (congrArg (S.σ 0) (δ_comp_σ_succ_apply (0 : Fin 1) _))
  have hσm := hZ σ.simplex (hσ.trans h₂.symm) fun v => by
    rcases verts σ v with h | h | h
    exacts [.inl h, .inr h, .inl h]
  have hτm := hZ τ.simplex (hτ.trans h₂.symm) fun v => by
    rcases verts τ v with h | h | h
    exacts [.inr h, .inl h, .inr h]
  refine ⟨Edge.mk ⟨g.edge, lift₁ g hg⟩ (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq),
    Edge.mk ⟨l.edge, lift₁ l hl⟩ (Subtype.ext l.src_eq) (Subtype.ext l.tgt_eq),
    ⟨Edge.CompStruct.mk ⟨σ.simplex, hσm⟩ (Subtype.ext σ.d₂) (Subtype.ext σ.d₀)
      (Subtype.ext σ.d₁)⟩,
    ⟨Edge.CompStruct.mk ⟨τ.simplex, hτm⟩ (Subtype.ext τ.d₂) (Subtype.ext τ.d₀)
      (Subtype.ext τ.d₁)⟩⟩

/-- An edge of a product is invertible if all its components are. -/
theorem isInvertibleEdge_pi {ι : Type*} {Z : ι → SSet.{u}} [HasProduct Z]
    {x y : (∏ᶜ Z) _⦋0⦌} (e : Edge x y) (h : ∀ i, IsInvertibleEdge (e.map (Pi.π Z i))) :
    IsInvertibleEdge e := by
  choose g l hσ hτ using h
  let mk : ∀ {n : ℕ}, (∀ i, (Z i) _⦋n⦌) → (∏ᶜ Z) _⦋n⦌ := fun a =>
    SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (a i))
  have hmk : ∀ {n : ℕ} (a : ∀ i, (Z i) _⦋n⦌) (i : ι), (Pi.π Z i).app _ (mk a) = a i :=
    fun a i => by rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
  have face : ∀ {n : ℕ} (a : ∀ i, (Z i) _⦋n + 1⦌) (j : Fin (n + 2)) (z : (∏ᶜ Z) _⦋n⦌),
      (∀ i, (Z i).δ j (a i) = (Pi.π Z i).app _ z) → (∏ᶜ Z).δ j (mk a) = z :=
    fun a j z hz => pi_obj_ext _ _ _ fun i => by rw [δ_naturality_apply, hmk, hz]
  let G : ∀ _ : (∀ i, Edge ((Pi.π Z i).app _ y) ((Pi.π Z i).app _ x)), Edge y x := fun k =>
    Edge.mk (mk fun i => (k i).edge) (face _ _ _ fun i => (k i).src_eq)
      (face _ _ _ fun i => (k i).tgt_eq)
  refine ⟨G g, G l,
    ⟨Edge.CompStruct.mk (mk fun i => (hσ i).some.simplex) (face _ _ _ fun i => (hσ i).some.d₂)
      (face _ _ _ fun i => (hσ i).some.d₀.trans (hmk (fun j => (g j).edge) i).symm)
      (face _ _ _ fun i => (hσ i).some.d₁.trans (σ_naturality_apply (Pi.π Z i) 0 x).symm)⟩,
    ⟨Edge.CompStruct.mk (mk fun i => (hτ i).some.simplex)
      (face _ _ _ fun i => (hτ i).some.d₂.trans (hmk (fun j => (l j).edge) i).symm)
      (face _ _ _ fun i => (hτ i).some.d₀)
      (face _ _ _ fun i => (hτ i).some.d₁.trans (σ_naturality_apply (Pi.π Z i) 0 y).symm)⟩⟩

/-- Invertibility of an edge of a quasicategory, in either formulation. -/
theorem isInvertibleEdge_iff_edge {X : SSet.{u}} [SSet.Quasicategory X] {x y : X _⦋0⦌}
    (e : Edge x y) : IsInvertibleEdge e ↔ X.IsInvertibleEdge e.edge := by
  refine ⟨fun h => ?_, fun ⟨I⟩ => ?_⟩
  · obtain ⟨I⟩ := h.nonempty_invStruct
    exact ⟨I.ofEq rfl⟩
  · exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

open Truncated.HomotopyCategory in
/-- An equivalence of quasicategories reflects invertible edges. -/
theorem IsEquivalence.isInvertibleEdge_of_map {A B : SSet.{u}} {F : A ⟶ B} (hF : IsEquivalence F)
    {x y : A _⦋0⦌} (e : Edge x y) (he : IsInvertibleEdge (e.map F)) : IsInvertibleEdge e := by
  obtain ⟨hA, hB, G, ⟨h, h₀, h₁, hh⟩, -⟩ := hF
  let q : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) := Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1]))
    (by apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; rfl)
    (by apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; rfl)
  have hcomp : ∀ z : A _⦋0⦌,
      IsIso (homMk ((pairEdge (Edge.id z) q).map h).toTruncated) := fun z => by
    refine (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ?_
    have := (isInvertibleEdge_iff_edge _).1 (hh z)
    rwa [show (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ h))).edge =
      ((pairEdge (Edge.id z) q).map h).edge from component_eq_app_σ h z] at this
  have end₀ : ((pairEdge e (Edge.id (stdSimplex.obj₀Equiv.symm 0))).map h).edge = e.edge := by
    refine Eq.trans ?_ (congrArg (fun φ : A ⟶ A => φ.app _ e.edge) h₀)
    exact congrArg (h.app _) (Prod.ext rfl (const_app_one (K := Δ[1]) _ e.edge).symm)
  have end₁ : ((pairEdge e (Edge.id (stdSimplex.obj₀Equiv.symm 1))).map h).edge =
      G.app _ (F.app _ e.edge) := by
    refine Eq.trans ?_ (congrArg (fun φ : A ⟶ A => φ.app _ e.edge) h₁)
    exact congrArg (h.app _) (Prod.ext rfl (const_app_one (K := Δ[1]) _ e.edge).symm)
  have := hcomp x
  have := hcomp y
  have := (SSet.isInvertibleEdge_iff_isIso_homMk
    ((pairEdge e (Edge.id (stdSimplex.obj₀Equiv.symm 1))).map h)).1
    (end₁.symm ▸ isInvertibleEdge_app G ((isInvertibleEdge_iff_edge _).1 he))
  have i : IsIso (homMk ((pairEdge (Edge.id x) q).map h).toTruncated ≫
      homMk ((pairEdge e (Edge.id (stdSimplex.obj₀Equiv.symm 1))).map h).toTruncated) :=
    inferInstance
  rw [← homMk_square h e q] at i
  have := (SSet.isInvertibleEdge_iff_isIso_homMk _).2
    (IsIso.of_isIso_comp_right (homMk ((pairEdge e (Edge.id _)).map h).toTruncated)
      (homMk ((pairEdge (Edge.id y) q).map h).toTruncated))
  exact (isInvertibleEdge_iff_edge e).2 (end₀ ▸ this)

/-! ### Squares with coCartesian sides -/

variable {D : Type u} [Category.{0} D]

/-- Parallel arrows of a nerve that are equal as edges are equal up to their targets. -/
theorem homEquiv_comp_eqToHom {x y y' : (nerve D) _⦋0⦌} (f : Edge x y) (g : Edge x y')
    (h : f.edge = g.edge) :
    ∃ hy : y = y', nerve.homEquiv f ≫ eqToHom (congrArg nerveEquiv hy) = nerve.homEquiv g := by
  obtain rfl : y = y' := by rw [← f.tgt_eq, ← g.tgt_eq, h]
  obtain rfl : f = g := Edge.ext h
  exact ⟨rfl, by simp⟩

variable {X : SSet.{u}} {p : X ⟶ nerve D}

open Truncated.HomotopyCategory in
/-- Two squares with coCartesian sides over one arrow, with the same side between the sources:
if the side between the targets of one is invertible, so is that of the other. -/
theorem IsCoCartesianEdge.isInvertibleEdge_of_two_squares [SSet.Quasicategory X]
    {a a' b b' c c' : X _⦋0⦌} {e : Edge a b} {e' : Edge a' b'} {d : Edge a c} {d' : Edge a' c'}
    {l : Edge a a'} {r : Edge b b'} {s : Edge c c'} {f : (nerve D) _⦋1⦌} {v : (nerve D) _⦋0⦌}
    (he : IsCoCartesianEdge p e.edge) (he' : IsCoCartesianEdge p e'.edge)
    (hd : IsCoCartesianEdge p d.edge) (hd' : IsCoCartesianEdge p d'.edge)
    (pe : p.app _ e.edge = f) (pe' : p.app _ e'.edge = f) (pd : p.app _ d.edge = f)
    (pd' : p.app _ d'.edge = f) (hr : p.app _ r.edge = (nerve D).σ 0 v)
    (hs : p.app _ s.edge = (nerve D).σ 0 v)
    (hsq₁ : homMk e.toTruncated ≫ homMk r.toTruncated = homMk l.toTruncated ≫ homMk e'.toTruncated)
    (hsq₂ : homMk d.toTruncated ≫ homMk s.toTruncated = homMk l.toTruncated ≫ homMk d'.toTruncated)
    (hri : X.IsInvertibleEdge r.edge) : X.IsInvertibleEdge s.edge := by
  have comp : ∀ {a b c : X _⦋0⦌} {e : Edge a b} {e' : Edge a c},
      IsCoCartesianEdge p e.edge → IsCoCartesianEdge p e'.edge →
      p.app _ e.edge = p.app _ e'.edge →
      ∃ (hb : p.app _ c = p.app _ b) (k : Edge b c),
        arrowBelow p k = eqToHom (congrArg nerveEquiv hb.symm) ∧
        homMk e.toTruncated ≫ homMk k.toTruncated = homMk e'.toTruncated ∧
        IsIso (homMk k.toTruncated) := by
    intro a b c e e' he he' hee
    obtain ⟨hy, hh⟩ := homEquiv_comp_eqToHom (e.map p) (e'.map p) hee
    obtain ⟨k, hk, ⟨t⟩⟩ := he.exists_comp_eq e' _ hh
    have hek := (TwoCells.nonempty_compStruct_iff e k e').1 ⟨t⟩
    refine ⟨hy.symm, k, hk, hek, (SSet.isInvertibleEdge_iff_isIso_homMk k).1 ?_⟩
    refine he.isInvertibleEdge_of_square he' (l := Edge.id a) rfl hy.symm ?_ hk ?_
      ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id a))
    · rw [arrowBelow_id, eqToHom_refl]
    · rw [hek]
      exact (Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (homMk_id _).symm)
  obtain ⟨hb, k, hk, hek, ik⟩ := comp hd he (pd.trans pe.symm)
  obtain ⟨hb', k', hk', hek', ik'⟩ := comp hd' he' (pd'.trans pe'.symm)
  have := (SSet.isInvertibleEdge_iff_isIso_homMk r).1 hri
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (homMk k.toTruncated ≫ homMk r.toTruncated)
  obtain ⟨g', hg'⟩ := TwoCells.exists_homMk_eq (homMk s.toTruncated ≫ homMk k'.toTruncated)
  obtain ⟨tg⟩ := (TwoCells.nonempty_compStruct_iff k r g).2 hg.symm
  obtain ⟨tg'⟩ := (TwoCells.nonempty_compStruct_iff s k' g').2 hg'.symm
  obtain ⟨hr', hbr⟩ := arrowBelow_eq_eqToHom hr
  obtain ⟨hs', hbs⟩ := arrowBelow_eq_eqToHom hs
  have key : homMk g.toTruncated = homMk g'.toTruncated := by
    refine hd.eq_of_comp_eq ?_ ?_
    · rw [← arrowBelow_comp tg, ← arrowBelow_comp tg', hbr, hbs, hk, hk', eqToHom_trans,
        eqToHom_trans]
    · rw [hg, hg', reassoc_of% hek, hsq₁, reassoc_of% hsq₂, hek']
  rw [hg, hg'] at key
  rw [SSet.isInvertibleEdge_iff_isIso_homMk]
  have : IsIso (homMk s.toTruncated ≫ homMk k'.toTruncated) := by
    rw [← key]; infer_instance
  exact IsIso.of_isIso_comp_right _ (homMk k'.toTruncated)

open Truncated.HomotopyCategory in
/-- A commutative square in the homotopy category only depends on the edges of its sides. -/
theorem homMk_square_congr {a a' b b' c c' d d' : X _⦋0⦌} {e : Edge a b} {r : Edge b b'}
    {l : Edge a a'} {e' : Edge a' b'} {e₁ : Edge c d} {r₁ : Edge d d'} {l₁ : Edge c c'}
    {e₁' : Edge c' d'} (he : e.edge = e₁.edge) (hr : r.edge = r₁.edge) (hl : l.edge = l₁.edge)
    (he' : e'.edge = e₁'.edge)
    (h : homMk e.toTruncated ≫ homMk r.toTruncated = homMk l.toTruncated ≫ homMk e'.toTruncated) :
    homMk e₁.toTruncated ≫ homMk r₁.toTruncated =
      homMk l₁.toTruncated ≫ homMk e₁'.toTruncated := by
  obtain rfl : a = c := by rw [← e.src_eq, ← e₁.src_eq, he]
  obtain rfl : b = d := by rw [← e.tgt_eq, ← e₁.tgt_eq, he]
  obtain rfl : a' = c' := by rw [← l.tgt_eq, ← l₁.tgt_eq, hl]
  obtain rfl : b' = d' := by rw [← r.tgt_eq, ← r₁.tgt_eq, hr]
  obtain rfl : e = e₁ := Edge.ext he
  obtain rfl : r = r₁ := Edge.ext hr
  obtain rfl : l = l₁ := Edge.ext hl
  obtain rfl : e' = e₁' := Edge.ext he'
  exact h

/-- A functor associated to an arrow sends an edge of the fibre to an invertible edge, if some
square with coCartesian sides over the arrow on that edge has invertible side at the targets. -/
theorem IsAssociatedFunctor.isInvertibleEdge_map [InnerFibration p] {u v : (nerve D) _⦋0⦌}
    {f : Edge u v} {F : (fibre p u : SSet.{u}) ⟶ fibre p v} (hF : IsAssociatedFunctor p f F)
    {x y : (fibre p u : SSet.{u}) _⦋0⦌} (L : Edge x y) {a a' b b' : X _⦋0⦌} {e : Edge a b}
    {e' : Edge a' b'} {l : Edge a a'} {r : Edge b b'}
    (he : IsCoCartesianEdge p e.edge) (he' : IsCoCartesianEdge p e'.edge)
    (pe : p.app _ e.edge = f.edge) (pe' : p.app _ e'.edge = f.edge) (hl : l.edge = L.edge.1)
    (hr : p.app _ r.edge = (nerve D).σ 0 v)
    (hsq : Truncated.HomotopyCategory.homMk e.toTruncated ≫
        Truncated.HomotopyCategory.homMk r.toTruncated =
      Truncated.HomotopyCategory.homMk l.toTruncated ≫
        Truncated.HomotopyCategory.homMk e'.toTruncated)
    (hri : X.IsInvertibleEdge r.edge) : IsInvertibleEdge (L.map F) := by
  have : SSet.Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨h, ⟨hp, hc⟩, h₀, h₁⟩ := hF
  let A : SSet.{u} := fibre p u
  let q : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) := Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1]))
    (by apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; rfl)
    (by apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; rfl)
  have end₀ : ((pairEdge L (Edge.id (stdSimplex.obj₀Equiv.symm 0))).map h).edge = L.edge.1 := by
    refine Eq.trans ?_ (congrArg (fun φ : A ⟶ X => φ.app _ L.edge) h₀)
    exact congrArg (h.app _) (Prod.ext rfl (const_app_one (K := Δ[1]) _ L.edge).symm)
  have end₁ : ((pairEdge L (Edge.id (stdSimplex.obj₀Equiv.symm 1))).map h).edge =
      (F.app _ L.edge).1 := by
    refine Eq.trans ?_ (congrArg (fun φ : A ⟶ X => φ.app _ L.edge) h₁)
    exact congrArg (h.app _) (Prod.ext rfl (const_app_one (K := Δ[1]) _ L.edge).symm)
  have side : ∀ z : A _⦋0⦌, IsCoCartesianEdge p ((pairEdge (Edge.id z) q).map h).edge ∧
      p.app _ ((pairEdge (Edge.id z) q).map h).edge = f.edge := fun z => by
    refine ⟨?_, ?_⟩
    · have := hc z
      rwa [component_eq_app_σ] at this
    · refine (congrArg (fun φ : A ⊗ Δ[1] ⟶ nerve D =>
        φ.app _ (pairEdge (Edge.id z) q).edge) hp).trans ?_
      exact (SSet.yonedaEquiv_comp (𝟙 Δ[1]) (SSet.yonedaEquiv.symm f.edge)).symm.trans
        (by rw [Category.id_comp, Equiv.apply_symm_apply])
  have sq₂ := homMk_square h L q
  let sqe := hsq
  -- move the given square to the endpoints of the associated transformation
  have hax : h.app _ (x, stdSimplex.obj₀Equiv.symm 0) = a := by
    rw [← ((pairEdge L (Edge.id (stdSimplex.obj₀Equiv.symm 0))).map h).src_eq, end₀, ← hl,
      l.src_eq]
  have hay : h.app _ (y, stdSimplex.obj₀Equiv.symm 0) = a' := by
    rw [← ((pairEdge L (Edge.id (stdSimplex.obj₀Equiv.symm 0))).map h).tgt_eq, end₀, ← hl,
      l.tgt_eq]
  let e₁ : Edge (h.app _ (x, stdSimplex.obj₀Equiv.symm 0)) b :=
    Edge.mk e.edge (e.src_eq.trans hax.symm) e.tgt_eq
  let e₁' : Edge (h.app _ (y, stdSimplex.obj₀Equiv.symm 0)) b' :=
    Edge.mk e'.edge (e'.src_eq.trans hay.symm) e'.tgt_eq
  have hs : p.app _ ((pairEdge L (Edge.id (stdSimplex.obj₀Equiv.symm 1))).map h).edge =
      (nerve D).σ 0 v := by
    rw [end₁]
    refine ((congrArg (fun φ : (fibre p v : SSet.{u}) ⟶ nerve D => φ.app _ (F.app _ L.edge))
      (fibre_ι_comp p v))).trans (const_app_one v _)
  have key := IsCoCartesianEdge.isInvertibleEdge_of_two_squares (e := e₁) (e' := e₁')
    (r := r) he he' (side x).1 (side y).1 pe pe' (side x).2 (side y).2 hr hs
    (l := (pairEdge L (Edge.id (stdSimplex.obj₀Equiv.symm 0))).map h)
    (homMk_square_congr (e := e) (r := r) (l := l) (e' := e') rfl rfl (hl.trans end₀.symm) rfl hsq)
    sq₂.symm hri
  rw [end₁] at key
  refine isInvertibleEdge_subcomplex p (fibre p v) (L.map F) (s := v) ?_
    (fun a ha _ => (Subcomplex.mem_ofSimplex_obj_iff v _).2 ⟨_, ha.symm⟩) ?_
  · exact ((congrArg (fun φ : (fibre p v : SSet.{u}) ⟶ nerve D => φ.app _ (F.app _ L.edge))
      (fibre_ι_comp p v))).trans (const_app_one v _)
  · exact (isInvertibleEdge_iff_edge _).2 key

/-! ### Sections -/

/-- The value at a vertex of a morphism of maps over `u` is an edge of the fibre. -/
theorem evalAt_mem_fibre {P : SSet.{u}} {u : P ⟶ nerve D} {ε : ((ihom P).obj X) _⦋1⦌}
    (hε : ((ihom P).map p).app _ ε = ((ihom P).obj (nerve D)).σ 0 (homVertexEquiv P (nerve D) u))
    (x : P _⦋0⦌) : (evalAt X x).app _ ε ∈ (fibre p (u.app _ x)).obj _ := by
  refine (Subcomplex.mem_ofSimplex_obj_iff (u.app _ x) _).2 ⟨SimplexCategory.σ 0, ?_⟩
  have h1 := congrArg (fun φ => φ.app _ (((SSet.const x : _ ⟶ P).app _ ε, ε) :
    (P ⊗ _ : SSet.{u}) _⦋1⦌)) ((ihom.ev P).naturality p).symm
  refine Eq.trans ?_ h1.symm
  refine Eq.trans ?_ (congrArg (fun z : ((ihom P).obj (nerve D)) _⦋1⦌ =>
    ((ihom.ev P).app (nerve D)).app _ (((SSet.const x : _ ⟶ P).app _ ε, z) :
      (P ⊗ _ : SSet.{u}) _⦋1⦌)) hε).symm
  rw [const_app_one]
  refine (σ_naturality_apply u 0 x).symm.trans ?_
  conv_lhs => rw [← Equiv.symm_apply_apply (homVertexEquiv P (nerve D)) u,
    homVertexEquiv_symm_eq_lift_ev, NatTrans.comp_app_apply, lift_id_const_app_one]

/-- A functor associated to the image of an arrow `φ : x ⟶ a` sends the value at `x` of a morphism
of sections, both ends of which send `φ` to coCartesian edges, to an invertible edge, if the value
at `a` is invertible. -/
theorem IsAssociatedFunctor.isInvertibleEdge_map_evalAt [InnerFibration p] {P : Type u}
    [Category.{0} P] {u : nerve P ⟶ nerve D} {s t : ((ihom (nerve P)).obj X) _⦋0⦌} (ε : Edge s t)
    (hε : ((ihom (nerve P)).map p).app _ ε.edge =
      ((ihom (nerve P)).obj (nerve D)).σ 0 (homVertexEquiv (nerve P) (nerve D) u))
    {x a : (nerve P) _⦋0⦌} (φ : Edge x a)
    {F : (fibre p (u.app _ x) : SSet.{u}) ⟶ fibre p (u.app _ a)}
    (hF : IsAssociatedFunctor p (φ.map u) F)
    (hs : IsCoCartesianEdge p (((homVertexEquiv (nerve P) X).symm s).app _ φ.edge))
    (ht : IsCoCartesianEdge p (((homVertexEquiv (nerve P) X).symm t).app _ φ.edge))
    (hri : X.IsInvertibleEdge ((evalAt X a).app _ ε.edge))
    {y z : (fibre p (u.app _ x) : SSet.{u}) _⦋0⦌} (L : Edge y z)
    (hL : L.edge.1 = (evalAt X x).app _ ε.edge) : IsInvertibleEdge (L.map F) := by
  have : SSet.Quasicategory X := quasicategory_of_innerFibration p
  let ev : nerve P ⊗ ((ihom (nerve P)).obj X) ⟶ X := (ihom.ev (nerve P)).app X
  have hev : ∀ (w : ((ihom (nerve P)).obj X) _⦋0⦌) {b c : (nerve P) _⦋0⦌} (ψ : Edge b c),
      ((pairEdge ψ (Edge.id w)).map ev).edge =
        ((homVertexEquiv (nerve P) X).symm w).app _ ψ.edge := fun w b c ψ => by
    rw [homVertexEquiv_symm_eq_lift_ev, NatTrans.comp_app_apply, lift_id_const_app_one]
    rfl
  have hat : ∀ b : (nerve P) _⦋0⦌, (evalAt X b).app _ ε.edge =
      ((pairEdge (Edge.id b) ε).map ev).edge := fun b =>
    congrArg (fun z : (nerve P) _⦋1⦌ => ev.app _ ((z, ε.edge) : (nerve P ⊗ _ : SSet.{u}) _⦋1⦌))
      (const_app_one (K := nerve P) b ε.edge)
  have hp : ∀ {b c : (nerve P) _⦋0⦌} (ψ : Edge b c),
      p.app _ ((pairEdge ψ ε).map ev).edge = u.app _ ψ.edge := fun ψ => by
    have h1 := congrArg (fun φ => φ.app _ ((ψ.edge, ε.edge) : (nerve P ⊗ _ : SSet.{u}) _⦋1⦌))
      ((ihom.ev (nerve P)).naturality p).symm
    refine h1.trans ((congrArg (fun z : ((ihom (nerve P)).obj (nerve D)) _⦋1⦌ =>
      ((ihom.ev (nerve P)).app (nerve D)).app _
        ((ψ.edge, z) : (nerve P ⊗ _ : SSet.{u}) _⦋1⦌)) hε).trans ?_)
    conv_rhs => rw [← Equiv.symm_apply_apply (homVertexEquiv (nerve P) (nerve D)) u,
      homVertexEquiv_symm_eq_lift_ev, NatTrans.comp_app_apply, lift_id_const_app_one]
  have hpid : ∀ b : (nerve P) _⦋0⦌, p.app _ ((evalAt X b).app _ ε.edge) =
      (nerve D).σ 0 (u.app _ b) := fun b => by
    rw [hat]
    exact (hp (Edge.id b)).trans (σ_naturality_apply u 0 b)
  have hps : ∀ (w : ((ihom (nerve P)).obj X) _⦋0⦌),
      ((ihom (nerve P)).map p).app _ w = homVertexEquiv _ _ u →
      ∀ {b c : (nerve P) _⦋0⦌} (ψ : Edge b c),
        p.app _ (((homVertexEquiv (nerve P) X).symm w).app _ ψ.edge) = u.app _ ψ.edge := by
    intro w hw b c ψ
    have : (homVertexEquiv (nerve P) X).symm w ≫ p = u := by
      rw [← homVertexEquiv_symm_map_app, hw, Equiv.symm_apply_apply]
    exact congrArg (fun φ : nerve P ⟶ nerve D => φ.app _ ψ.edge) this
  have hps₀ : ((ihom (nerve P)).map p).app _ s = homVertexEquiv _ _ u := by
    rw [← ε.src_eq, δ_naturality_apply, hε]
    exact δ_comp_σ_succ_apply (0 : Fin 1) _
  have hpt₀ : ((ihom (nerve P)).map p).app _ t = homVertexEquiv _ _ u := by
    rw [← ε.tgt_eq, δ_naturality_apply, hε]
    exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _
  rw [hat] at hri
  exact hF.isInvertibleEdge_map L (e := (pairEdge φ (Edge.id s)).map ev)
    (e' := (pairEdge φ (Edge.id t)).map ev) (by rw [hev]; exact hs)
    (by rw [hev]; exact ht) (by rw [hev]; exact hps s hps₀ φ)
    (by rw [hev]; exact hps t hpt₀ φ) (l := (pairEdge (Edge.id x) ε).map ev)
    ((hat x).symm.trans hL.symm)
    (r := (pairEdge (Edge.id a) ε).map ev) (by rw [← hat]; exact hpid a) (homMk_square ev φ ε) hri

/-- Let `ε` be a morphism of maps `nerve P ⟶ X` over `u`.  If the functors associated to a
family of arrows `x ⟶ aᵢ` give an equivalence of the fibre over `x` with the product of the fibres
over the `aᵢ`, the ends of `ε` send these arrows to coCartesian edges and `ε` is invertible at
each `aᵢ`, then it is invertible at `x`. -/
theorem isInvertibleEdge_evalAt_of_segal [InnerFibration p] {P : Type u} [Category.{0} P]
    {u : nerve P ⟶ nerve D} {s t : ((ihom (nerve P)).obj X) _⦋0⦌} (ε : Edge s t)
    (hε : ((ihom (nerve P)).map p).app _ ε.edge =
      ((ihom (nerve P)).obj (nerve D)).σ 0 (homVertexEquiv (nerve P) (nerve D) u))
    {x : (nerve P) _⦋0⦌} {ι : Type*} {a : ι → (nerve P) _⦋0⦌} (φ : ∀ i, Edge x (a i))
    [HasProduct fun i => (fibre p (u.app _ (a i)) : SSet.{u})]
    (F : ∀ i, (fibre p (u.app _ x) : SSet.{u}) ⟶ fibre p (u.app _ (a i)))
    (hF : ∀ i, IsAssociatedFunctor p ((φ i).map u) (F i)) (hE : IsEquivalence (Pi.lift F))
    (hs : ∀ i, IsCoCartesianEdge p (((homVertexEquiv (nerve P) X).symm s).app _ (φ i).edge))
    (ht : ∀ i, IsCoCartesianEdge p (((homVertexEquiv (nerve P) X).symm t).app _ (φ i).edge))
    (hε' : ∀ i, X.IsInvertibleEdge ((evalAt X (a i)).app _ ε.edge)) :
    X.IsInvertibleEdge ((evalAt X x).app _ ε.edge) := by
  have : SSet.Quasicategory X := quasicategory_of_innerFibration p
  let L := Edge.mk' (X := (fibre p (u.app _ x) : SSet.{u}))
    (⟨_, evalAt_mem_fibre hε x⟩ : (fibre p (u.app _ x) : SSet.{u}) _⦋1⦌)
  have hL : IsInvertibleEdge (L.map (Pi.lift F)) := isInvertibleEdge_pi _ fun i =>
    isInvertibleEdge_of_edge_eq (f := L.map (F i))
      (congrArg (fun φ => φ.app _ L.edge) (Pi.lift_π F i).symm)
      ((hF i).isInvertibleEdge_map_evalAt ε hε (φ i) (hs i) (ht i) (hε' i) L rfl)
  have := hE.1
  exact isInvertibleEdge_app (fibre p (u.app _ x)).ι
    ((isInvertibleEdge_iff_edge L).1 (hE.isInvertibleEdge_of_map L hL))

/-- A morphism of sections over `u` that is invertible at every object is invertible in every
simplicial subset of maps containing the simplices over `u` between its ends. -/
theorem isInvertibleEdge_sections [InnerFibration p] {P : SSet.{u}} {u : P ⟶ nerve D}
    (Z : ((ihom P).obj X).Subcomplex) {s t : (Z : SSet.{u}) _⦋0⦌} (ε : Edge s t)
    (hε : ((ihom P).map p).app _ ε.edge.1 =
      ((ihom P).obj (nerve D)).σ 0 (homVertexEquiv P (nerve D) u))
    (hZ : ∀ {n : ℕ} (a : ((ihom P).obj X) _⦋n⦌), ((ihom P).map p).app _ a =
        ((ihom P).obj (nerve D)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
          (homVertexEquiv P (nerve D) u) →
      (∀ v : ⦋0⦌ ⟶ ⦋n⦌, ((ihom P).obj X).map v.op a = s.1 ∨ ((ihom P).obj X).map v.op a = t.1) →
        a ∈ Z.obj _)
    (h : ∀ b : P _⦋0⦌, X.IsInvertibleEdge ((evalAt X b).app _ ε.edge.1)) :
    IsInvertibleEdge ε := by
  have : SSet.Quasicategory X := quasicategory_of_innerFibration p
  refine isInvertibleEdge_subcomplex ((ihom P).map p) Z ε hε hZ ?_
  exact (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components (ε.map Z.ι) h)

end InfinityCat
