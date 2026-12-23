import Canon.InfinityCat.SemiInert
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.RestrictedCoCartesian

/-!
# Full subcategories in which semi-inert maps have unital lifts

Let `q : C ⟶ N(Fin_*)` be a symmetric monoidal ∞-category and `E` an idempotent object.  Among
the objects whose components are local, the semi-inert maps out of `⟨0⟩` and `⟨1⟩` have
coCartesian lifts, their components being identities and the unit of `E`; this is all that the
classification of algebras on `E` and of their modules uses (Lurie, *Higher algebra*,
Propositions 4.8.2.7, 4.8.2.9 and 4.8.2.10).  `HasUnitalLifts q P` records these properties of
a set `P` of objects of `C`.

## Main results

* `InfinityCat.HasUnitalLifts.isCoCartesianEdge_of_projections`: coCartesian edges relative to
  `P` are detected by the projections.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C : SSet.{u}}

/-- The restriction of `q : C ⟶ N(Fin_*)` to the objects in `P`. -/
abbrev restrictTo (q : C ⟶ NFin.{u}) (P : Set (C _⦋0⦌)) :
    (fullSubcomplex C P : SSet.{u}) ⟶ nerve FinPtd.{u} :=
  (fullSubcomplex C P).ι ≫ q

/-- A set `P` of objects of `C` *has unital lifts*: it is closed under inert transport and under
equivalence, contains the objects whose projections it contains, the semi-inert maps out of
`⟨0⟩` and `⟨1⟩` have coCartesian lifts among its objects, the objects over `⟨0⟩` form a
contractible space and invertibility is detected by the projections. -/
structure HasUnitalLifts (q : C ⟶ NFin.{u}) (P : Set (C _⦋0⦌)) : Prop where
  inert_lift : ∀ x ∈ P, ∀ f : NFin.{u} _⦋1⦌, NFin.IsInertEdge f → NFin.{u}.δ 1 f = q.app _ x →
    ∃ e : C _⦋1⦌, C.δ 1 e = x ∧ q.app _ e = f ∧ IsCoCartesianEdge q e ∧ C.δ 0 e ∈ P
  lift : ∀ (x : (fullSubcomplex C P : SSet.{u}) _⦋0⦌) (m : ℕ) (f : NFin.{u} _⦋1⦌), m ≤ 1 →
    q.app _ x.1 = NFin.pt m → NFin.{u}.δ 1 f = q.app _ x.1 →
    FinPtd.IsSemiInert (ComposableArrows.hom (C := FinPtd.{u}) f) →
    ∃ e : (fullSubcomplex C P : SSet.{u}) _⦋1⦌, (fullSubcomplex C P : SSet.{u}).δ 1 e = x ∧
      q.app _ e.1 = f ∧ IsCoCartesianEdge (restrictTo q P) e
  zero_extension : ∀ {K L : SSet.{u}} (i : K ⟶ L), Mono i →
    ∀ f : K ⟶ (fibre q (NFin.pt 0) : SSet.{u}), ∃ g, i ≫ g = f
  mem_of_projections : ∀ (n : ℕ) (y : C _⦋0⦌), q.app _ y = NFin.pt n →
    (∀ i : Fin n, ∃ e : C _⦋1⦌, C.δ 1 e = y ∧ q.app _ e = (NFin.rho n i).edge ∧
      IsCoCartesianEdge q e ∧ C.δ 0 e ∈ P) → y ∈ P
  mem_of_isInvertibleEdge : ∀ e : C _⦋1⦌, C.IsInvertibleEdge e → C.δ 1 e ∈ P → C.δ 0 e ∈ P
  isIso_of_projections : ∀ (n : ℕ) {a a' : C _⦋0⦌} (l : Edge a a'),
    q.app _ l.edge = NFin.{u}.σ 0 (NFin.pt n) →
    (∀ i : Fin n, ∃ (b b' : C _⦋0⦌) (e : Edge a b) (e' : Edge a' b') (r : Edge b b'),
      IsCoCartesianEdge q e.edge ∧ IsCoCartesianEdge q e'.edge ∧
      q.app _ e.edge = (NFin.rho n i).edge ∧ q.app _ e'.edge = (NFin.rho n i).edge ∧
      q.app _ r.edge = NFin.{u}.σ 0 (NFin.pt 1) ∧
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk r.toTruncated =
        HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated ∧
      IsIso (HomotopyCategory.homMk r.toTruncated)) →
    IsIso (HomotopyCategory.homMk l.toTruncated)

/-- The edge `ρ^i` is inert. -/
theorem NFin.isInertEdge_rho (n : ℕ) (i : Fin n) : NFin.IsInertEdge (NFin.rho.{u} n i).edge := by
  intro j
  fin_cases j
  refine ⟨i, if_pos rfl, fun k hk => ?_⟩
  by_contra hki
  exact Option.some_ne_none _ (hk.symm.trans (if_neg hki))

variable {q : C ⟶ NFin.{u}} {P : Set (C _⦋0⦌)}

/-- An invertible edge between objects in `P` is coCartesian relative to `P`. -/
theorem isCoCartesianEdge_restrictTo_of_isInvertibleEdge [Quasicategory C]
    {a b : (fullSubcomplex C P : SSet.{u}) _⦋0⦌} (e : Edge a b)
    (he : C.IsInvertibleEdge e.edge.1) : IsCoCartesianEdge (restrictTo q P) e.edge :=
  isCoCartesianEdge_fullSubcomplex_ι_comp q P e.edge
    (isCoCartesianEdge_of_isInvertibleEdge (innerFibration_of_quasicategory_nerve (D := FinPtd) q)
      (e.map (fullSubcomplex C P).ι) he)

namespace HasUnitalLifts

/-- An edge relative to `P` over an inert edge is coCartesian for `q` as soon as it is coCartesian
relative to `P`. -/
theorem isCoCartesianEdge_app_ι [Quasicategory C] (h : HasUnitalLifts q P)
    {e : (fullSubcomplex C P : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (restrictTo q P) e)
    (hf : NFin.IsInertEdge (q.app _ e.1)) : IsCoCartesianEdge q e.1 := by
  obtain ⟨e₀, h₁, h₂, h₃, h₄⟩ := h.inert_lift (C.δ 1 e.1)
    ((vertex_mem_fullSubcomplex_iff _).1 (((fullSubcomplex C P : SSet.{u}).δ 1 e).2))
    _ hf (δ_naturality_apply q 1 e.1).symm
  exact isCoCartesianEdge_app_ι_of_lift (D := FinPtd) he h₁ h₂ h₃ h₄

/-- An edge out of an object over `⟨0⟩` or `⟨1⟩` over a semi-inert map is coCartesian relative to
`P` when its composites with coCartesian edges over the projections are. -/
theorem isCoCartesianEdge_of_projections [Quasicategory C] (h : HasUnitalLifts q P)
    {x y : (fullSubcomplex C P : SSet.{u}) _⦋0⦌} (e : Edge x y) {m n : ℕ} (hm : m ≤ 1)
    (hx : q.app _ x.1 = NFin.pt m) (hy : q.app _ y.1 = NFin.pt n)
    (hφ : FinPtd.IsSemiInert (ComposableArrows.hom (C := FinPtd.{u}) (q.app _ e.edge.1)))
    (hproj : ∀ i : Fin n, ∃ (z : (fullSubcomplex C P : SSet.{u}) _⦋0⦌) (c : Edge y z)
      (d : Edge x z), q.app _ c.edge.1 = (NFin.rho n i).edge ∧ IsCoCartesianEdge q c.edge.1 ∧
        IsCoCartesianEdge (restrictTo q P) d.edge ∧ Nonempty (Edge.CompStruct e c d)) :
    IsCoCartesianEdge (restrictTo q P) e.edge := by
  have : InnerFibration (restrictTo q P) := innerFibration_of_quasicategory_nerve _
  obtain ⟨e₀, he₀, hp₀, hc₀⟩ := h.lift x m (q.app _ e.edge.1) hm hx
    ((δ_naturality_apply q 1 e.edge.1).symm.trans
      (congrArg (fun w => q.app _ (Subtype.val w)) e.src_eq)) hφ
  let e' : Edge x ((fullSubcomplex C P : SSet.{u}).δ 0 e₀) := Edge.mk e₀ he₀ rfl
  have hy' : (restrictTo q P).app _ ((fullSubcomplex C P : SSet.{u}).δ 0 e₀) =
      (restrictTo q P).app _ y := by
    rw [δ_naturality_apply, show (restrictTo q P).app _ e₀ = (restrictTo q P).app _ e.edge from hp₀,
      ← δ_naturality_apply]
    exact congrArg _ e.tgt_eq
  have hφ' : arrowBelow (restrictTo q P) e' ≫ eqToHom (congrArg nerveEquiv hy') =
      arrowBelow (restrictTo q P) e :=
    (homEquiv_eqToHom_square (e'.map _) (e.map _) rfl hy' hp₀).trans (Category.id_comp _)
  obtain ⟨r, hr, ⟨sr⟩⟩ := IsCoCartesianEdge.exists_comp_eq (e := e') hc₀ e _ hφ'
  have hr₀ : q.app _ r.edge.1 = NFin.{u}.σ 0 (NFin.pt n) :=
    (edge_eq_σ_of_homEquiv_eq_eqToHom (r.map _) hy' hr).trans
      (congrArg (NFin.{u}.σ 0) (hy'.trans hy))
  have e₁ := (TwoCells.nonempty_compStruct_iff e' r e).1 ⟨sr⟩
  have hri : C.IsInvertibleEdge r.edge.1 := by
    refine (isInvertibleEdge_iff_isIso_homMk (r.map (fullSubcomplex C P).ι)).2 ?_
    refine h.isIso_of_projections n _ hr₀ fun i => ?_
    obtain ⟨z, c, d, hpc, hc, hd, ⟨sd⟩⟩ := hproj i
    obtain ⟨c₀, hc₀s, hc₀p, hc₀c, hc₀m⟩ := h.inert_lift _
      ((vertex_mem_fullSubcomplex_iff _).1 ((fullSubcomplex C P : SSet.{u}).δ 0 e₀).2)
      (NFin.rho n i).edge (NFin.isInertEdge_rho n i)
      ((NFin.rho n i).src_eq.trans (hy.symm.trans hy'.symm))
    have hmem : c₀ ∈ (fullSubcomplex C P).obj (op ⦋1⦌) := mem_fullSubcomplex_of_edge (Edge.mk' c₀)
      (hc₀s.symm ▸ (vertex_mem_fullSubcomplex_iff _).1 ((fullSubcomplex C P : SSet.{u}).δ 0 e₀).2) hc₀m
    let c' : Edge ((fullSubcomplex C P : SSet.{u}).δ 0 e₀) ((fullSubcomplex C P : SSet.{u}).δ 0 (⟨c₀, hmem⟩ : (fullSubcomplex C P : SSet.{u}) _⦋1⦌)) :=
      Edge.mk ⟨c₀, hmem⟩ (Subtype.ext hc₀s) rfl
    have hc' : IsCoCartesianEdge (restrictTo q P) c'.edge :=
      isCoCartesianEdge_fullSubcomplex_ι_comp q P _ hc₀c
    obtain ⟨d', hd'⟩ := TwoCells.exists_homMk_eq
      (E := (fullSubcomplex C P : SSet.{u})) (HomotopyCategory.homMk e'.toTruncated ≫
      HomotopyCategory.homMk c'.toTruncated)
    obtain ⟨sd'⟩ := (TwoCells.nonempty_compStruct_iff e' c' d').2 hd'.symm
    have hd'c : IsCoCartesianEdge (restrictTo q P) d'.edge :=
      (congrArg (IsCoCartesianEdge _) sd'.d₁).mp (IsCoCartesianEdge.long_of_triangle
        (p := restrictTo q P) ‹_› sd'.simplex ((congrArg (IsCoCartesianEdge _) sd'.d₂).mpr hc₀)
        ((congrArg (IsCoCartesianEdge _) sd'.d₀).mpr hc'))
    obtain ⟨rc, hrc⟩ := TwoCells.exists_homMk_eq
      (E := (fullSubcomplex C P : SSet.{u})) (HomotopyCategory.homMk r.toTruncated ≫
      HomotopyCategory.homMk c.toTruncated)
    obtain ⟨src⟩ := (TwoCells.nonempty_compStruct_iff r c rc).2 hrc.symm
    have hz : (restrictTo q P).app _ ((fullSubcomplex C P : SSet.{u}).δ 0 (⟨c₀, hmem⟩ : (fullSubcomplex C P : SSet.{u}) _⦋1⦌)) =
        (restrictTo q P).app _ z := by
      change q.app _ (C.δ 0 c₀) = q.app _ z.1
      rw [δ_naturality_apply, hc₀p, ← hpc, ← δ_naturality_apply]
      exact congrArg (fun w => q.app _ (Subtype.val w)) c.tgt_eq
    have hφi : arrowBelow (restrictTo q P) c' ≫ eqToHom (congrArg nerveEquiv hz) =
        arrowBelow (restrictTo q P) rc := by
      rw [← arrowBelow_comp src, hr]
      exact homEquiv_eqToHom_square (c'.map _) (c.map _) hy' hz (hc₀p.trans hpc.symm)
    obtain ⟨ri, hri', ⟨sri⟩⟩ := IsCoCartesianEdge.exists_comp_eq (e := c') hc' rc _ hφi
    have e₂ := (TwoCells.nonempty_compStruct_iff c' ri rc).1 ⟨sri⟩
    have hinv := IsCoCartesianEdge.isInvertibleEdge_of_square (p := restrictTo q P) (e := d') hd'c
      (e' := d) hd (l := Edge.id x) (r := ri) rfl hz.symm (arrowBelow_id x) hri'
      (by rw [hd', Category.assoc, e₂, hrc, reassoc_of% e₁,
            (TwoCells.nonempty_compStruct_iff e c d).1 ⟨sd⟩]
          exact ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans
            (Category.id_comp _)).symm)
      ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩
    refine ⟨_, _, c'.map (fullSubcomplex C P).ι, c.map (fullSubcomplex C P).ι,
      ri.map (fullSubcomplex C P).ι, hc₀c, hc, hc₀p, hpc, ?_, ?_, ?_⟩
    · exact (edge_eq_σ_of_homEquiv_eq_eqToHom (ri.map (restrictTo q P)) hz hri').trans
        (congrArg (NFin.{u}.σ 0) ((δ_naturality_apply q 0 c₀).trans
          ((congrArg _ hc₀p).trans (NFin.rho n i).tgt_eq)))
    · rw [(TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨sri.map (fullSubcomplex C P).ι⟩,
        (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨src.map (fullSubcomplex C P).ι⟩]
    · obtain ⟨I⟩ := hinv
      exact (isInvertibleEdge_iff_isIso_homMk _).1 ⟨I.map (fullSubcomplex C P).ι⟩
  refine (congrArg (IsCoCartesianEdge _) sr.d₁).mp ?_
  refine IsCoCartesianEdge.long_of_triangle (p := restrictTo q P) ‹_› sr.simplex
    ((congrArg (IsCoCartesianEdge _) sr.d₂).mpr hc₀)
    ((congrArg (IsCoCartesianEdge _) sr.d₀).mpr ?_)
  exact isCoCartesianEdge_restrictTo_of_isInvertibleEdge r hri

end HasUnitalLifts

end InfinityCat
