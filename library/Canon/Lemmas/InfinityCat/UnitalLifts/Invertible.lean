import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic

/-!
# Invertible edges between objects of a set with unital lifts

The objects over `{*}` form a contractible space, so every edge between them over the degenerate
edge is invertible.  In a family of coCartesian edges over a fixed arrow invertibility passes from
the sources to the targets.

## Main results

* `InfinityCat.HasUnitalLifts.isInvertibleEdge_zero`: edges over `{*}` are invertible.
* `InfinityCat.isInvertibleEdge_app_of_family`: invertibility at the targets.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge homMk_square)

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {P : Set (C _⦋0⦌)}

/-- A `2`-simplex between objects of `P` gives a composition in the full subcategory on `P`. -/
theorem nonempty_compStruct_fullSubcomplex {x y z : (fullSubcomplex C P : SSet.{u}) _⦋0⦌}
    {e : Edge x y} {r : Edge y z} {d : Edge x z}
    (s : Edge.CompStruct (e.map (fullSubcomplex C P).ι) (r.map (fullSubcomplex C P).ι)
      (d.map (fullSubcomplex C P).ι)) : Nonempty (Edge.CompStruct e r d) :=
  ⟨Edge.CompStruct.mk ⟨s.simplex, CoherentNerve.mem_fullSubcomplex_of_δ_two_of_δ_zero P _
      (s.d₂ ▸ e.edge.2) (s.d₀ ▸ r.edge.2)⟩ (Subtype.ext s.d₂) (Subtype.ext s.d₀)
    (Subtype.ext s.d₁)⟩

/-- An edge between objects of `P` that is invertible in `C` is invertible among them. -/
theorem isInvertibleEdge_restrict [Quasicategory C] {e : (fullSubcomplex C P : SSet.{u}) _⦋1⦌}
    (he : C.IsInvertibleEdge e.1) : (fullSubcomplex C P : SSet.{u}).IsInvertibleEdge e :=
  (isInvertibleEdge_iff_edge (Edge.mk' e)).1
    (isInvertibleEdge_fullSubcomplex e ((isInvertibleEdge_iff_edge (Edge.mk' e.1)).2 he))

namespace HasUnitalLifts

/-- An edge between objects over `{*}` lying over the degenerate edge has a one-sided inverse. -/
theorem exists_right_inverse [Quasicategory C] (h : HasUnitalLifts q P) {a b : C _⦋0⦌}
    (e : Edge a b) (he : q.app _ e.edge = NFin.{u}.σ 0 (NFin.pt 0)) :
    ∃ g : Edge b a, q.app _ g.edge = NFin.{u}.σ 0 (NFin.pt 0) ∧
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk g.toTruncated = 𝟙 _ := by
  have hmem : ∀ x : C _⦋1⦌, q.app _ x = NFin.{u}.σ 0 (NFin.pt 0) →
      x ∈ (fibre q (NFin.pt 0)).obj (op ⦋1⦌) := fun x hx =>
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, hx.symm⟩
  have ha : q.app _ a = NFin.pt 0 := by
    rw [← e.src_eq, δ_naturality_apply, he]
    exact δ_comp_σ_succ_apply (0 : Fin 1) _
  have hid : q.app _ (Edge.id a).edge = NFin.{u}.σ 0 (NFin.pt 0) :=
    (σ_naturality_apply q 0 a).trans (congrArg _ ha)
  obtain ⟨σ₀, h₀₁, h₀₂⟩ := exists_horn_two_zero (X := (fibre q (NFin.pt 0) : SSet.{u}))
    ⟨e.edge, hmem _ he⟩ ⟨(Edge.id a).edge, hmem _ hid⟩
    (Subtype.ext ((Edge.id a).src_eq.trans e.src_eq.symm))
  obtain ⟨σ, hσ⟩ := h.zero_extension Λ[2, 0].ι inferInstance σ₀
  let s : (fibre q (NFin.pt 0) : SSet.{u}) _⦋2⦌ := SSet.yonedaEquiv σ
  have h₂ : C.δ 2 s.1 = e.edge := by
    refine congrArg Subtype.val (SSet.yonedaEquiv.symm.injective (?_ : SSet.yonedaEquiv.symm
      ((fibre q (NFin.pt 0) : SSet.{u}).δ 2 s) =
        SSet.yonedaEquiv.symm (⟨e.edge, hmem _ he⟩ : (fibre q (NFin.pt 0) : SSet.{u}) _⦋1⦌)))
    rw [← h₀₁, ← hσ, horn.ι_ι_assoc]
    exact (congrArg SSet.yonedaEquiv.symm (stdSimplex.yonedaEquiv_δ_comp σ 2).symm).trans
      (SSet.yonedaEquiv.symm_apply_apply _)
  have h₁ : C.δ 1 s.1 = (Edge.id a).edge := by
    refine congrArg Subtype.val (SSet.yonedaEquiv.symm.injective (?_ : SSet.yonedaEquiv.symm
      ((fibre q (NFin.pt 0) : SSet.{u}).δ 1 s) = SSet.yonedaEquiv.symm
        (⟨(Edge.id a).edge, hmem _ hid⟩ : (fibre q (NFin.pt 0) : SSet.{u}) _⦋1⦌)))
    rw [← h₀₂, ← hσ, horn.ι_ι_assoc]
    exact (congrArg SSet.yonedaEquiv.symm (stdSimplex.yonedaEquiv_δ_comp σ 1).symm).trans
      (SSet.yonedaEquiv.symm_apply_apply _)
  let g : Edge b a := Edge.mk (C.δ 0 s.1)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) s.1).symm.trans
      ((congrArg _ h₂).trans e.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl s.1).symm.trans
      ((congrArg _ h₁).trans (Edge.id a).tgt_eq))
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1
      (((fibre q (NFin.pt 0) : SSet.{u}).δ 0 s).2)
    exact hf.symm.trans (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => NFin.{u}.map r.op (NFin.pt 0))
      (Subsingleton.elim f (SimplexCategory.σ 0)))
  · exact ((TwoCells.nonempty_compStruct_iff e g (Edge.id a)).1
      ⟨Edge.CompStruct.mk s.1 h₂ rfl h₁⟩).trans (HomotopyCategory.homMk_id _)

/-- An edge between objects over `{*}` lying over the degenerate edge is invertible. -/
theorem isInvertibleEdge_zero [Quasicategory C] (h : HasUnitalLifts q P) {a b : C _⦋0⦌}
    (e : Edge a b) (he : q.app _ e.edge = NFin.{u}.σ 0 (NFin.pt 0)) :
    C.IsInvertibleEdge e.edge := by
  obtain ⟨g, hg, eg⟩ := h.exists_right_inverse e he
  obtain ⟨e', -, ge⟩ := h.exists_right_inverse g hg
  refine (isInvertibleEdge_iff_isIso_homMk e).2 ⟨HomotopyCategory.homMk g.toTruncated, eg, ?_⟩
  have : HomotopyCategory.homMk e'.toTruncated = HomotopyCategory.homMk e.toTruncated := by
    rw [← Category.id_comp (HomotopyCategory.homMk e'.toTruncated), ← eg, Category.assoc, ge,
      Category.comp_id]
  rw [← this, ge]

end HasUnitalLifts

/-- In a family over an arrow of edges coCartesian relative to `P`, the values at the target of an
edge of parameters are invertible as soon as those at the source are. -/
theorem isInvertibleEdge_app_of_family [Quasicategory C] {J L : SSet.{u}} {f : J ⟶ NFin.{u}}
    (F : J ⊗ L ⟶ (fullSubcomplex C P : SSet.{u})) (hF : F ≫ restrictTo q P = fst J L ≫ f)
    {a b : J _⦋0⦌} (φ : Edge a b) {s t : L _⦋0⦌} (ε : Edge s t)
    (hs : IsCoCartesianEdge (restrictTo q P) (F.app _ (φ.edge, (Edge.id s).edge)))
    (ht : IsCoCartesianEdge (restrictTo q P) (F.app _ (φ.edge, (Edge.id t).edge)))
    (hl : C.IsInvertibleEdge (F.app _ ((Edge.id a).edge, ε.edge)).1) :
    C.IsInvertibleEdge (F.app _ ((Edge.id b).edge, ε.edge)).1 := by
  have hFa : ∀ {d : SimplexCategoryᵒᵖ} (z : J.obj d) (l : L.obj d),
      (restrictTo q P).app d (F.app d (z, l)) = f.app d z := fun {d} z l =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hF d) ((z, l) : (J ⊗ L).obj d)
  have key : ∀ c : J _⦋0⦌,
      arrowBelow (restrictTo q P) ((pairEdge (Edge.id c) ε).map F) =
        eqToHom (congrArg nerveEquiv ((hFa c s).trans (hFa c t).symm)) := fun c => by
    refine homEquiv_eq_eqToHom_of_degenerate _ ((hFa c s).trans (hFa c t).symm) ?_
    refine (hFa _ _).trans ?_
    rw [show (restrictTo q P).app _ (F.app _ (c, s)) = f.app _ c from hFa c s]
    exact σ_naturality_apply f 0 c
  obtain ⟨I⟩ := IsCoCartesianEdge.isInvertibleEdge_of_square (p := restrictTo q P)
    (e := (pairEdge φ (Edge.id s)).map F) hs (e' := (pairEdge φ (Edge.id t)).map F) ht
    (l := (pairEdge (Edge.id a) ε).map F) (r := (pairEdge (Edge.id b) ε).map F)
    ((hFa a t).trans (hFa a s).symm) ((hFa b t).trans (hFa b s).symm) (key a) (key b)
    (homMk_square F φ ε) (isInvertibleEdge_restrict hl)
  exact ⟨(I.map (fullSubcomplex C P).ι).ofEq rfl⟩

end InfinityCat
