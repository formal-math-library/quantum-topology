import Canon.Lemmas.InfinityCat.AssociatedInvertible
import Canon.Lemmas.InfinityCat.MarkedDescent.ValuedSections
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverValues

/-!
# Restriction that detects invertible morphisms of sections

A morphism of coCartesian sections is invertible at the start of an edge of the base if it is so
at its end and transport along the edge detects this on the objects concerned.  So restriction to
a part of the base that such edges reach from every vertex is conservative on those sections.

## Main results

* `InfinityCat.IsAssociatedFunctor.isInvertibleEdge_map_of_isCoCartesianEdge`.
* `InfinityCat.MarkedPair.isInvertibleEdge_of_restriction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.LocalizationExistence (pairEdge homMk_square isInvertibleEdge_app)

noncomputable section

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

open Truncated.HomotopyCategory in
/-- An edge of a fibre whose composite with a coCartesian edge over an arrow is coCartesian is
inverted by every functor associated to the arrow. -/
theorem IsAssociatedFunctor.isInvertibleEdge_map_of_isCoCartesianEdge [Quasicategory S]
    (hp : IsCoCartesianFibration p) {s t : S _⦋0⦌} {f : SSet.Edge s t}
    {F : (fibre p s : SSet.{u}) ⟶ fibre p t} (hF : IsAssociatedFunctor p f F)
    {x y : (fibre p s : SSet.{u}) _⦋0⦌} (L : SSet.Edge x y)
    {a b c : X _⦋0⦌} {l : SSet.Edge a b} {e : SSet.Edge b c} {g : SSet.Edge a c}
    (hl : l.edge = L.edge.1) (he : IsCoCartesianEdge p e.edge) (pe : p.app _ e.edge = f.edge)
    (hg : Nonempty (SSet.Edge.CompStruct l e g)) (hgc : IsCoCartesianEdge p g.edge) :
    IsInvertibleEdge (L.map F) := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨h, ⟨hhp, hc⟩, h₀, h₁⟩ := hF
  let A : SSet.{u} := fibre p s
  let q : SSet.Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) := SSet.Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1]))
    (by apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; rfl)
    (by apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; rfl)
  let L₀ := (pairEdge L (SSet.Edge.id (stdSimplex.obj₀Equiv.symm 0))).map h
  let L₁ := (pairEdge L (SSet.Edge.id (stdSimplex.obj₀Equiv.symm 1))).map h
  let side := fun z : A _⦋0⦌ => (pairEdge (SSet.Edge.id z) q).map h
  have end₀ : L₀.edge = L.edge.1 := by
    refine Eq.trans ?_ (congrArg (fun φ : A ⟶ X => φ.app _ L.edge) h₀)
    exact congrArg (h.app _) (Prod.ext rfl (const_app_one (K := Δ[1]) _ L.edge).symm)
  have end₁ : L₁.edge = (F.app _ L.edge).1 := by
    refine Eq.trans ?_ (congrArg (fun φ : A ⟶ X => φ.app _ L.edge) h₁)
    exact congrArg (h.app _) (Prod.ext rfl (const_app_one (K := Δ[1]) _ L.edge).symm)
  have hside : ∀ z : A _⦋0⦌, IsCoCartesianEdge p (side z).edge ∧
      p.app _ (side z).edge = f.edge := fun z => by
    refine ⟨?_, ?_⟩
    · have := hc z
      rwa [component_eq_app_σ] at this
    · refine (congrArg (fun φ : A ⊗ Δ[1] ⟶ S => φ.app _ (pairEdge (SSet.Edge.id z) q).edge)
        hhp).trans ?_
      exact (SSet.yonedaEquiv_comp (𝟙 Δ[1]) (SSet.yonedaEquiv.symm f.edge)).symm.trans
        (by rw [Category.id_comp, Equiv.apply_symm_apply])
  obtain rfl : h.app _ (x, stdSimplex.obj₀Equiv.symm 0) = a :=
    L₀.src_eq.symm.trans ((congrArg _ (end₀.trans hl.symm)).trans l.src_eq)
  obtain rfl : h.app _ (y, stdSimplex.obj₀Equiv.symm 0) = b :=
    L₀.tgt_eq.symm.trans ((congrArg _ (end₀.trans hl.symm)).trans l.tgt_eq)
  obtain rfl : l = L₀ := SSet.Edge.ext (hl.trans end₀.symm)
  obtain ⟨σ, hσ₂, hσ₁, hσp⟩ := (hside y).1.exists_two_simplex e.edge
    (e.src_eq.trans (side y).src_eq.symm) (S.σ 1 (p.app _ (side y).edge))
    (S.δ_comp_σ_succ_apply (1 : Fin 2) _)
    ((S.δ_comp_σ_self_apply (1 : Fin 2) _).trans ((hside y).2.trans pe.symm))
  have hk₁ : X.δ 1 (X.δ 0 σ) = h.app _ (y, stdSimplex.obj₀Equiv.symm 1) :=
    ((X.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
      (congrArg (X.δ 0) hσ₂)).trans (side y).tgt_eq
  have hk₀ : X.δ 0 (X.δ 0 σ) = c :=
    ((X.δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans (congrArg (X.δ 0) hσ₁)).trans e.tgt_eq
  let k := SSet.Edge.mk (X.δ 0 σ) hk₁ hk₀
  have hk : IsCoCartesianEdge p k.edge :=
    IsCoCartesianEdge.second_of_triangle hp.1 σ (hσ₂.symm ▸ (hside y).1) (hσ₁.symm ▸ he)
  have hkd : p.app _ k.edge = S.σ 0 t := by
    refine (δ_naturality_apply p 0 σ).trans ((congrArg (S.δ 0) hσp).trans ?_)
    refine (S.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (by decide) _).trans ?_
    exact congrArg (S.σ 0) ((congrArg (S.δ 0) (hside y).2).trans f.tgt_eq)
  obtain ⟨I⟩ := hk.invStruct_of_degenerate hkd
  obtain ⟨I'⟩ : Nonempty k.InvStruct := ⟨I.ofEq rfl⟩
  have hske : homMk (side y).toTruncated ≫ homMk k.toTruncated = homMk e.toTruncated :=
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk σ hσ₂ rfl hσ₁⟩
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (homMk (side x).toTruncated ≫ homMk L₁.toTruncated)
  obtain ⟨υ⟩ := (TwoCells.nonempty_compStruct_iff d k g).2 (by
    rw [hd, ← homMk_square h L q, Category.assoc, hske]
    exact (TwoCells.nonempty_compStruct_iff _ _ _).1 hg)
  have hdc : IsCoCartesianEdge p d.edge := by
    obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff g I'.inv d).2 (by
      rw [← (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨υ⟩, Category.assoc,
        (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨I'.homInvId⟩]
      exact (congrArg (_ ≫ ·) (homMk_id _)).trans (Category.comp_id _))
    have := IsCoCartesianEdge.long_of_triangle hp.1 τ.simplex (τ.d₂.symm ▸ hgc)
      (τ.d₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hp.1 I'.inv
        ((isInvertibleEdge_iff_edge _).1 ⟨k, k, ⟨I'.invHomId⟩, ⟨I'.homInvId⟩⟩))
    rwa [τ.d₁] at this
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff (side x) L₁ d).2 hd.symm
  have hL₁ : IsCoCartesianEdge p (F.app _ L.edge).1 := by
    have := IsCoCartesianEdge.second_of_triangle hp.1 τ.simplex (τ.d₂.symm ▸ (hside x).1)
      (τ.d₁.symm ▸ hdc)
    rwa [τ.d₀, end₁] at this
  obtain ⟨J⟩ := IsCoCartesianEdge.invStruct_fibre (L.map F) hL₁
  exact isInvertibleEdge_of_invStruct J

namespace MarkedPair

variable {E K T : SSet.{u}} {q : E ⟶ S} {v : K ⟶ S} [Quasicategory S]

/-- **Restriction detects invertibility** of morphisms of sections with values in `Q` when from
every vertex an edge leads to the part, along which transport does so on `Q`. -/
theorem isInvertibleEdge_of_restriction (hq : IsCoCartesianFibration q) (z : T ⟶ K)
    (Q : K _⦋0⦌ → Set (E _⦋0⦌))
    (hQ : ∀ y : K _⦋0⦌, ∃ (w : T _⦋0⦌) (α : Edge y (z.app _ w)),
      ∀ F, IsAssociatedFunctor q (α.map v) F →
        ∀ {p p' : (fibre q (v.app _ y) : SSet.{u}) _⦋0⦌} (l : Edge p p'),
          p.1 ∈ Q y → p'.1 ∈ Q y → IsInvertibleEdge (l.map F) → IsInvertibleEdge l)
    {u : T ⟶ S} (h : z ≫ v = u) {a b : (sectionsOver q v) _⦋0⦌} (e : Edge a b)
    (ha : ∀ y, (InfinityCat.sectionsAt.value q _ _ a).app _ y ∈ Q y)
    (hb : ∀ y, (InfinityCat.sectionsAt.value q _ _ b).app _ y ∈ Q y)
    (he : IsInvertibleEdge (e.map (restriction q z h))) : IsInvertibleEdge e := by
  subst h
  have := hq.1
  have : Quasicategory E := quasicategory_of_innerFibration q
  refine isInvertibleEdge_sectionsOver hq.1 e fun y => ?_
  obtain ⟨w, α, hα⟩ := hQ y
  obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor (α.map v)
  refine hα F hF _ ?_ ?_ ?_
  · rw [sectionsOverValue_app_val]
    exact ha y
  · rw [sectionsOverValue_app_val]
    exact hb y
  let Φ := sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)
  let l := ((pairEdge (Edge.id y) e).map Φ)
  let l' := ((pairEdge (Edge.id (z.app _ w)) e).map Φ)
  have hval : ∀ c, (e.map (sectionsOverValue q v c)).edge.1 =
      ((pairEdge (Edge.id c) e).map Φ).edge := fun c => by
    change (sectionsOverValue q v c ≫ (fibre q _).ι).app _ e.edge = _
    rw [sectionsOverValue, Subcomplex.lift_ι, NatTrans.comp_app_apply]
    refine Eq.trans ?_ (congrArg (fun φ : K ⊗ sectionsOver q v ⟶ E =>
      φ.app (op ⦋1⦌) (pairEdge (Edge.id c) e).edge) (sectionFamily_eq_family q _ _).symm)
    exact congrArg (fun r => (InfinityCat.sectionsAt.family q (fst K Δ[0] ≫ v)
      (stdSimplex.obj₀Equiv.symm 0)).app (op ⦋1⦌) r)
      (Prod.ext ((congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op c) (Subsingleton.elim _ _))) rfl)
  have hl' : IsInvertibleEdge l' := by
    refine isInvertibleEdge_of_edge_eq ?_ (((he.map (sectionsOverValue q (z ≫ v) w))).map
      (fibre q ((z ≫ v).app _ w)).ι)
    refine ((hval _).symm.trans ?_).symm
    exact congrArg (fun φ : sectionsOver q v ⟶ E => φ.app (op ⦋1⦌) e.edge)
      (restriction_comp_sectionsOverValue_ι z w).symm
  have hside : ∀ c : (sectionsOver q v) _⦋0⦌,
      IsCoCartesianEdge q ((pairEdge α (Edge.id c)).map Φ).edge :=
    fun c => isCoCartesianEdge_sectionFamily α.edge c
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk
    ((pairEdge α (Edge.id a)).map Φ).toTruncated ≫
      Truncated.HomotopyCategory.homMk l'.toTruncated)
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff _ l' g).2 hg.symm
  have hgc : IsCoCartesianEdge q g.edge := by
    have := IsCoCartesianEdge.long_of_triangle hq.1 τ.simplex (τ.d₂.symm ▸ hside a)
      (τ.d₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hq.1 l' ((isInvertibleEdge_iff_edge _).1 hl'))
    rwa [τ.d₁] at this
  refine hF.isInvertibleEdge_map_of_isCoCartesianEdge hq (e.map (sectionsOverValue q v y))
    (l := l) (e := (pairEdge α (Edge.id b)).map Φ) (g := g) (hval y).symm (hside b) ?_ ?_ hgc
  · exact (congrArg (fun φ : K ⊗ (sectionsOver q v) ⟶ S => φ.app (op ⦋1⦌)
      (pairEdge α (Edge.id b)).edge) sectionFamily_comp).trans
        (congrArg (fun φ : K ⟶ S => φ.app (op ⦋1⦌) α.edge) (baseAt_fst v))
  · refine (TwoCells.nonempty_compStruct_iff _ _ _).2 (Eq.trans ?_ hg.symm)
    exact (homMk_square Φ α e).symm

end MarkedPair

end InfinityCat
