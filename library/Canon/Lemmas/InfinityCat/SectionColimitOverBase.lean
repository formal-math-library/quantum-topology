import Canon.Lemmas.InfinityCat.RelativeColimitOverBase
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Colimits of sections over a fibrewise projection

Let `r : M ⟶ A` be an isofibration over the nerve of a category that preserves coCartesian
edges, both sides coCartesian over it.  Given a class of cones over `A` that are colimits relative
to `r` and are kept by transports, with one on every diagram, the sections of `r` over a map
`u : K ⟶ A` that send given edges with coCartesian image to coCartesian edges have colimits,
computed vertex by vertex by cones of the class (Lurie, *Higher algebra*, Proposition 3.2.3.1 and
Corollary 4.2.3.5).

## Main results

* `InfinityCat.exists_isColimitCocone_fullSections_over`: the colimits.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A M K L : SSet.{u}} {D : Type u} [Category.{0} D] {p : A ⟶ nerve D} {r : M ⟶ A}
  {u : K ⟶ A} {P : Set (((ihom K).obj M) _⦋0⦌)} {E : Set (K _⦋1⦌)}

open relativeCones in
/-- **Colimits of sections sending given edges to coCartesian edges** exist over a fibrewise
projection, and the cone at each vertex is in the class. -/
theorem exists_isColimitCocone_fullSections_over (hr : IsIsofibration r)
    (hp : IsCoCartesianFibration p) (hrp : IsCoCartesianFibration (r ≫ p))
    (hmap : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (G : (relativeCones r L) _⦋0⦌ → Prop) (hG : ∀ z, G z → IsInitialOver (toDiagrams r L) z)
    (hT : ∀ (z z' : (relativeCones r L) _⦋0⦌) (e : Edge z z'),
      IsTransportEdge p e.edge → G z → G z')
    (hw : ∀ w : (relativeDiagrams r L) _⦋0⦌, ∃ z, (toDiagrams r L).app _ z = w ∧ G z)
    (hu : ∀ e ∈ E, IsCoCartesianEdge p (u.app _ e))
    (hP : ∀ v ∈ (sections r u).obj (op ⦋0⦌), (v ∈ P ↔
      ∀ e ∈ E, IsCoCartesianEdge (r ≫ p) (((homVertexEquiv K M).symm v).app _ e)))
    (d : L ⟶ (fullSections r u P : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (fullSections r u P : SSet.{u}))
      (x : (fullSections r u P : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = d ∧ IsColimitCocone h x ∧ ∀ k : K _⦋0⦌, ∃ z, G z ∧
        coneAt z = lift (SSet.const k) (𝟙 _) ≫
          MonoidalClosed.uncurry (h ≫ (fullSections r u P).ι) ∧
        apexAt z = ((homVertexEquiv K M).symm x.1).app _ k := by
  have := hr.2.1
  have := hr.2.2.1
  have := hr.1
  let inc : (fullSections r u P : SSet.{u}) ⟶ (sections r u : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left
  obtain ⟨h, x, c, hd, hh, hdg, hcx, hc⟩ := exists_isColimitCocone_sections_of G hG (d ≫ inc)
    fun d' _ _ k => hw (d'.app _ k)
  have hiff := fun w => isCoCartesianEdge_comp_iff_of_preserves (p := p) hr hmap w
  have hbase : (homVertexEquiv K M).symm x.1 ≫ r = u := by
    rw [← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 x.2,
      Equiv.symm_apply_apply]
  have hxP : x.1 ∈ P := by
    refine (hP x.1 x.2).2 fun e he => ?_
    have hue := hu e he
    let c' : Δ[1] ⟶ relativeCones r L := SSet.yonedaEquiv.symm e ≫ c
    have hbe : SSet.yonedaEquiv (relativeDiagrams.base (c' ≫ toDiagrams r L)) = u.app _ e := by
      rw [base_comp_toDiagrams, apex, Category.assoc, Category.assoc]
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm e ≫ apex c ≫ r) = _
      rw [hcx, hbase, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    obtain ⟨c₁, hc₁, hc₁d, hc₁p⟩ := exists_isCoCartesianPath_of_lifts (c' ≫ toDiagrams r L)
      (fun y hy => by
        obtain ⟨f, hf₁, hfr, hf, -⟩ := exists_isCoCartesianEdge_lift_over (p := p) hr hp hrp hmap y
          _ (by rw [hy, ← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]) (hbe.symm ▸ hue)
        exact ⟨f, hf₁, hf, hfr⟩)
      (c'.app _ (stdSimplex.obj₀Equiv.symm 0)) rfl (fun l => by
        have hdl : (d.app _ l).1 ∈ P := (vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2
        have hm := ((hiff _).1 ((hP _ (d.app _ l).2.1).1 hdl e he)).1
        rw [show (d.app _ l).1 = ((d ≫ inc) ≫ (sections r u).ι).app _ l from rfl,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, ← SSet.yonedaEquiv.apply_symm_apply e,
          ← SSet.yonedaEquiv_comp] at hm
        convert hm using 2
        rw [Category.assoc, relativeDiagrams.diagram_natural, hdg]
        ext m t
        rfl)
    have ht : IsTransportEdge p (SSet.yonedaEquiv c₁) := by
      refine ⟨by rwa [Equiv.symm_apply_apply], ?_⟩
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc]
      change IsCoCartesianEdge p (SSet.yonedaEquiv (apex c₁ ≫ r))
      rwa [← base_comp_toDiagrams, hc₁d, hbe]
    have hgood₀ : G (c'.app _ (stdSimplex.obj₀Equiv.symm 0)) := (hc _).2
    have hgood₁ : G (c₁.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
      refine hT _ _ (Edge.mk (SSet.yonedaEquiv c₁) ?_ ?_) ht (hc₁.symm ▸ hgood₀)
      · rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
      · rw [← yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]
    have hx := isCoCartesianEdge_apex_of_isInitialOver c₁ c' hc₁ hc₁d hc₁p.1 (hG _ hgood₀)
      (hG _ hgood₁) (hG _ (hc _).2)
    refine (hiff _).2 ⟨?_, ?_⟩
    · rw [← hcx, ← SSet.yonedaEquiv.apply_symm_apply e, ← SSet.yonedaEquiv_comp]
      rwa [apex, Category.assoc] at hx
    · exact (congrArg (fun φ : K ⟶ A => φ.app _ e) hbase).symm ▸ hue
  obtain ⟨hx₁, -⟩ := id hh
  have hhP : ∀ b, h.app _ b ∈ Subtype.val ⁻¹' P := by
    rintro ⟨l, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun φ : L ⟶ (sections r u : SSet.{u}) => (φ.app _ l).1 ∈ P) hd).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2)
    · refine (congrArg (fun φ : L ⟶ (sections r u : SSet.{u}) => (φ.app _ l).1 ∈ P) hx₁).mpr ?_
      rw [const_app_vertex]
      exact hxP
  let Q : Set ((sections r u : SSet.{u}) _⦋0⦌) := Subtype.val ⁻¹' P
  let iso : (fullSubcomplex (sections r u : SSet.{u}) Q : SSet.{u}) ≅ fullSections r u P :=
    { hom := Subcomplex.lift ((fullSubcomplex _ Q).ι ≫ (sections r u).ι) (by
        rintro m _ ⟨y, rfl⟩
        exact ⟨y.1.2, fun f => y.2 f⟩)
      inv := Subcomplex.lift inc (by
        rintro m _ ⟨y, rfl⟩
        exact fun f => y.2.2 f) }
  let hQ : L ⊗ Δ[1] ⟶ (fullSubcomplex (sections r u : SSet.{u}) Q : SSet.{u}) :=
    Subcomplex.lift h (range_le_fullSubcomplex h hhP)
  let xQ : (fullSubcomplex (sections r u : SSet.{u}) Q : SSet.{u}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hxP⟩
  refine ⟨hQ ≫ iso.hom, iso.hom.app _ xQ, ?_,
    (isColimitCocone_of_comp_fullSubcomplex_ι hQ xQ hh).comp_iso iso,
    fun k => ⟨c.app _ k, (hc k).2, (hc k).1.trans rfl, ?_⟩⟩
  · ext m l
    exact Subtype.ext (congrArg (fun φ : L ⟶ (sections r u : SSet.{u}) => (φ.app m l).1) hd)
  · exact congrArg (fun φ : K ⟶ M => φ.app _ k) hcx

end InfinityCat
