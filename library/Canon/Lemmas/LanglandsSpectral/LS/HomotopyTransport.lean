import Canon.Lemmas.HigherCat.LoopClasses
import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.RelativeFibre

/-!
# Transport between the homotopy categories of the fibres of a left fibration

An edge of the base of a left fibration gives two values of the maps over it, the first a weak
equivalence, so a functor from the homotopy category of the fibre over its start to that over its
end.  Up to isomorphism it depends on the class of the edge alone, is the identity on identities
and takes composites to composites; on objects it is the relation of transport.

## Main definitions and results

* `LanglandsSpectral.IsTransport a Φ`: the functor `Φ` is the transport along the class `a`.
* `LanglandsSpectral.IsTransport.nonempty_iso_comp`, `LanglandsSpectral.isTransport_id`.
* `LanglandsSpectral.IsTransport.transports_iff`: the functor on objects.
* `LanglandsSpectral.IsTransport.full_of_split`, `LanglandsSpectral.IsTransport.faithful_of_split`:
  transport along a class with a section.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
open CartesianMonoidalCategory
open HigherCat (hoMap hoVertex edgeHom)
open SSet (overFibreMap leftFibrations hoObj edgeClass)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

section Maps

variable {X Y Z : SSet.{u}}

/-- The functor of homotopy categories of a composite. -/
theorem hoMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) : hoMap (f ≫ g) = hoMap f ⋙ hoMap g :=
  HomotopyCategory.functor_ext (fun _ ↦ rfl) fun _ _ _ ↦
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A weak equivalence of Kan complexes is an equivalence of homotopy categories. -/
theorem isEquivalence_hoMap [SSet.KanComplex X] [SSet.KanComplex Y] {f : X ⟶ Y}
    (h : HigherCat.IsWeakEquivalence f) : (hoMap f).IsEquivalence :=
  isEquivalence_hoFunctor_map ((SSet.isEquivalence_iff_isWeakEquivalence f).2 h)

/-- In the homotopy category of a Kan complex every morphism is an isomorphism. -/
theorem isIso_hom [SSet.KanComplex X] {a b : ((SSet.truncation 2).obj X).HomotopyCategory}
    (m : a ⟶ b) : IsIso m := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective a
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective b
  exact HigherCat.isIso_of_kanComplex m

/-- Vertices of a Kan complex are in one component exactly when they are joined in the homotopy
category. -/
theorem π₀_mk_eq_iff_nonempty_hom [SSet.KanComplex X] {x y : X _⦋0⦌} :
    SSet.π₀.mk x = SSet.π₀.mk y ↔ Nonempty (hoVertex x ⟶ hoVertex y) := by
  refine ⟨fun h ↦ ?_, fun ⟨m⟩ ↦ ?_⟩
  · obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
    exact ⟨edgeHom e⟩
  · obtain ⟨e, -⟩ := InfinityCat.TwoCells.exists_homMk_eq m
    exact SSet.π₀.sound e

end Maps

section Groupoid

variable {C D E : Type*} [Category C] [Category D] [Category E] {F : C ⥤ D} {S : E ⥤ C}

/-- A functor of groupoids that reflects connectedness and has a section up to an equivalence is
full. -/
theorem full_of_section (hC : ∀ {x y : C} (f : x ⟶ y), IsIso f) [(S ⋙ F).Full] [(S ⋙ F).EssSurj]
    (hF : ∀ x y : C, (F.obj x ⟶ F.obj y) → Nonempty (x ⟶ y)) : F.Full where
  map_surjective {x y} α := by
    obtain ⟨c⟩ := hF _ x ((S ⋙ F).objObjPreimageIso (F.obj x)).hom
    obtain ⟨c'⟩ := hF _ y ((S ⋙ F).objObjPreimageIso (F.obj y)).hom
    have := hC c
    have := hC c'
    obtain ⟨γ, hγ⟩ := (S ⋙ F).map_surjective (F.map c ≫ α ≫ inv (F.map c'))
    exact ⟨inv c ≫ S.map γ ≫ c', by
      simp [show F.map (S.map γ) = F.map c ≫ α ≫ inv (F.map c') from hγ]⟩

/-- A functor of groupoids that reflects connectedness and has a full section up to an
equivalence is faithful. -/
theorem faithful_of_section (hC : ∀ {x y : C} (f : x ⟶ y), IsIso f) [S.Full]
    [(S ⋙ F).Faithful] [(S ⋙ F).EssSurj]
    (hF : ∀ x y : C, (F.obj x ⟶ F.obj y) → Nonempty (x ⟶ y)) : F.Faithful where
  map_injective {x y f g} hfg := by
    obtain ⟨c⟩ := hF _ x ((S ⋙ F).objObjPreimageIso (F.obj x)).hom
    obtain ⟨c'⟩ := hF _ y ((S ⋙ F).objObjPreimageIso (F.obj y)).hom
    have := hC c
    have := hC c'
    obtain ⟨f₀, hf⟩ := S.map_surjective (c ≫ f ≫ inv c')
    obtain ⟨g₀, hg⟩ := S.map_surjective (c ≫ g ≫ inv c')
    have h : f₀ = g₀ := (S ⋙ F).map_injective (by simp [hf, hg, hfg])
    subst h
    simpa only [cancel_epi, cancel_mono] using hf.symm.trans hg

/-- A composite with an equivalence is injective on isomorphism classes in the first functor. -/
theorem nonempty_hom_of_comp {G : D ⥤ E} [(F ⋙ G).Full] {x y : C}
    (m : F.obj x ⟶ F.obj y) : Nonempty (x ⟶ y) :=
  ⟨(F ⋙ G).preimage (G.map m)⟩

/-- Functors that agree after an equivalence are isomorphic. -/
theorem nonempty_iso_of_comp (F : C ⥤ D) [F.IsEquivalence]
    {G H : D ⥤ E} (i : F ⋙ G ≅ F ⋙ H) : Nonempty (G ≅ H) :=
  ⟨(Functor.leftUnitor G).symm ≪≫ Functor.isoWhiskerRight F.asEquivalence.counitIso.symm G ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F.inv i ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight F.asEquivalence.counitIso H ≪≫
    Functor.leftUnitor H⟩

end Groupoid

/-! ### The transport -/

variable {B : SSet.{u}} {W : Over B} {u v w : B _⦋0⦌}

/-- The homotopy category of a fibre. -/
abbrev FibreHo (W : Over B) (u : B _⦋0⦌) : Type u :=
  ((SSet.truncation 2).obj (pullback W.hom (SSet.const (X := Δ[0]) u))).HomotopyCategory

/-- The start of an edge as a map out of the interval. -/
theorem edge_app_zero (e : SSet.Edge u v) :
    (SSet.yonedaEquiv.symm e.edge).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = u :=
  (SSet.yonedaEquiv_symm_edge_app e).1

/-- The end of an edge as a map out of the interval. -/
theorem edge_app_one (e : SSet.Edge u v) :
    (SSet.yonedaEquiv.symm e.edge).app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = v :=
  (SSet.yonedaEquiv_symm_edge_app e).2

/-- The functor is the transport along the edge: it takes values at the start of the maps over the
edge to their values at its end. -/
def IsEdgeTransport (W : Over B) (e : SSet.Edge u v) (Φ : FibreHo W u ⥤ FibreHo W v) : Prop :=
  Nonempty (hoMap (mapOver.evalTo W.hom (edge_app_zero e)) ⋙ Φ ≅
    hoMap (mapOver.evalTo W.hom (edge_app_one e)))

/-- The functor is the transport along the class of edges. -/
def IsTransport (a : hoObj u ⟶ hoObj v) (Φ : FibreHo W u ⥤ FibreHo W v) : Prop :=
  ∃ e : SSet.Edge u v, edgeClass e = a ∧ IsEdgeTransport W e Φ

section Diagram

variable {K : SSet.{u}} (p : K ⟶ B) {v₀ v₁ : K _⦋0⦌} (a : SSet.Edge v₀ v₁) (h₀ : p.app _ v₀ = u)
  (h₁ : p.app _ v₁ = v)

/-- An edge of a diagram, as an edge between given points of the base. -/
abbrev diagramEdge : SSet.Edge u v :=
  (a.map p).ofEq h₀ h₁

/-- Transport along the image of an edge of a diagram takes the values at its start to those at
its end. -/
theorem IsEdgeTransport.nonempty_iso_diagram {Φ : FibreHo W u ⥤ FibreHo W v}
    (h : IsEdgeTransport W (diagramEdge p a h₀ h₁) Φ) :
    Nonempty (hoMap (mapOver.evalTo W.hom h₀) ⋙ Φ ≅ hoMap (mapOver.evalTo W.hom h₁)) := by
  obtain ⟨i⟩ := h
  let g := SSet.yonedaEquiv.symm a.edge
  have hg : g ≫ p = SSet.yonedaEquiv.symm (diagramEdge p a h₀ h₁).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  rw [← mapOver.precomp_evalTo W.hom g hg (edge_app_zero a) h₀ (edge_app_zero _),
    ← mapOver.precomp_evalTo W.hom g hg (edge_app_one a) h₁ (edge_app_one _), hoMap_comp,
    hoMap_comp]
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i⟩

/-- A point over a diagram gives transport along each of its edges. -/
theorem transports_evalTo (z : (mapOver p W.hom) _⦋0⦌) :
    Transports (edgeClass (diagramEdge p a h₀ h₁)) ((mapOver.evalTo W.hom h₀).app _ z)
      ((mapOver.evalTo W.hom h₁).app _ z) := by
  let ε := ((SSet.Edge.mk (X := K ⊗ mapOver p W.hom) (a.edge, (mapOver p W.hom).σ 0 z)
    (Prod.ext a.src_eq (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) z))
    (Prod.ext a.tgt_eq (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) z))) :
      SSet.Edge (v₀, z) (v₁, z)).map (mapOver.ev p W.hom)
  have hev : ∀ {b : B _⦋0⦌} {x : K _⦋0⦌} (hx : p.app _ x = b),
      (mapOver.ev p W.hom).app _ (x, z) =
        (pullback.fst _ _ : _ ⟶ W.left).app _ ((mapOver.evalTo W.hom hx).app _ z) := by
    intro b x hx
    have h : mapOver.evalTo W.hom hx ≫ pullback.fst _ _ =
        CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫ mapOver.ev p W.hom := by
      simp only [mapOver.evalTo, mapOver.pointIso, Category.assoc, pullback.lift_fst]
      rfl
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) z).symm
    change (mapOver.ev p W.hom).app _ (x, z) =
      (mapOver.ev p W.hom).app _ ((SSet.const x).app _ z, z)
    rw [SSet.const_app_vertex]
  refine Transports.of_edge _ (ε.ofEq (hev h₀) (hev h₁)) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (mapOver.ev_comp p W.hom) (op ⦋1⦌))
    ((a.edge, (mapOver p W.hom).σ 0 z) : (K ⊗ mapOver p W.hom : SSet.{u}) _⦋1⦌)

end Diagram

variable (hW : leftFibrations W.hom)

include hW

/-- The value at the start of the maps over an edge is an equivalence of homotopy categories. -/
theorem isEquivalence_hoMap_evalTo_zero (e : SSet.Edge u v) :
    (hoMap (mapOver.evalTo W.hom (edge_app_zero e))).IsEquivalence :=
  have := hW.kanComplex_mapOver (SSet.yonedaEquiv.symm e.edge)
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW u
  isEquivalence_hoMap (mapOver.isWeakEquivalence_evalTo hW _ (leftAnodyne_vertexZero 1))

/-- Every edge has a transport. -/
theorem exists_isEdgeTransport (e : SSet.Edge u v) : ∃ Φ, IsEdgeTransport W e Φ :=
  have := isEquivalence_hoMap_evalTo_zero hW e
  ⟨_ ⋙ hoMap (mapOver.evalTo W.hom (edge_app_one e)), ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (hoMap (mapOver.evalTo W.hom
      (edge_app_zero e))).asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _⟩⟩

/-- The transport along a degenerate edge is the identity. -/
theorem isEdgeTransport_id (u : B _⦋0⦌) : IsEdgeTransport W (SSet.Edge.id u) (𝟭 _) := by
  let j : (Δ[1] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hj : j ≫ SSet.const u = SSet.yonedaEquiv.symm (SSet.Edge.id u).edge := by
    rw [SSet.comp_const]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.Edge.id_edge]
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ ↦ B.map g.op u) (Subsingleton.elim _ _)
  have ho : (SSet.const (X := Δ[0]) u).app _ o = u := SSet.const_app_vertex _ _
  have hp : ∀ x, j.app _ x = o := fun x ↦ HigherCat.eq_of_point _ _
  have := hW.kanComplex_mapOver (SSet.const (X := Δ[0]) u)
  have := hW.kanComplex_mapOver (SSet.yonedaEquiv.symm (SSet.Edge.id u).edge)
  have := isEquivalence_hoMap (mapOver.isWeakEquivalence_precomp_of_vertex hW j hj
    (hp (SSet.stdSimplex.obj₀Equiv.symm 0)) (leftAnodyne_vertexZero 0) (leftAnodyne_vertexZero 1))
  have h : ∀ {x} (hx : (SSet.yonedaEquiv.symm (SSet.Edge.id u).edge).app _ x = u),
      hoMap (mapOver.precomp j hj W.hom) ⋙ hoMap (mapOver.evalTo W.hom hx) =
        hoMap (mapOver.evalTo W.hom ho) := fun {x} hx ↦ by
    rw [← hoMap_comp, mapOver.precomp_evalTo W.hom j hj (hp x) ho hx]
  obtain ⟨i⟩ := nonempty_iso_of_comp _
    (eqToIso ((h (edge_app_zero (SSet.Edge.id u))).trans (h (edge_app_one _)).symm))
  exact ⟨Functor.rightUnitor _ ≪≫ i⟩

/-- Transports along the sides of a triangle compose. -/
theorem IsEdgeTransport.nonempty_iso_comp {e : SSet.Edge u v} {f : SSet.Edge v w}
    {g : SSet.Edge u w} (σ : SSet.Edge.CompStruct e f g) {Φ : FibreHo W u ⥤ FibreHo W v}
    {Ψ : FibreHo W v ⥤ FibreHo W w} {χ : FibreHo W u ⥤ FibreHo W w}
    (hΦ : IsEdgeTransport W e Φ) (hΨ : IsEdgeTransport W f Ψ) (hχ : IsEdgeTransport W g χ) :
    Nonempty (Φ ⋙ Ψ ≅ χ) := by
  let p : Δ[2] ⟶ B := SSet.yonedaEquiv.symm σ.simplex
  have hs : ∀ i, p.app _ (SSet.yonedaEquiv (SSet.stdSimplex.δ i)) = B.δ i σ.simplex := fun i ↦ by
    rw [← SSet.yonedaEquiv_comp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
  let v₀ : (Δ[2] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[2] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  let v₂ : (Δ[2] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 2
  let a : SSet.Edge v₀ v₁ := SSet.Edge.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ 2))
    (SSet.stdSimplex.ext _ _ fun c ↦ by fin_cases c; rfl)
    (SSet.stdSimplex.ext _ _ fun c ↦ by fin_cases c; rfl)
  let b : SSet.Edge v₁ v₂ := SSet.Edge.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ 0))
    (SSet.stdSimplex.ext _ _ fun c ↦ by fin_cases c; rfl)
    (SSet.stdSimplex.ext _ _ fun c ↦ by fin_cases c; rfl)
  let c : SSet.Edge v₀ v₂ := SSet.Edge.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ 1))
    (SSet.stdSimplex.ext _ _ fun c ↦ by fin_cases c; rfl)
    (SSet.stdSimplex.ext _ _ fun c ↦ by fin_cases c; rfl)
  have h₀ : p.app _ v₀ = u := (a.map p).src_eq.symm.trans
    ((congrArg (B.δ 1) ((hs 2).trans σ.d₂)).trans e.src_eq)
  have h₁ : p.app _ v₁ = v := (a.map p).tgt_eq.symm.trans
    ((congrArg (B.δ 0) ((hs 2).trans σ.d₂)).trans e.tgt_eq)
  have h₂ : p.app _ v₂ = w := (b.map p).tgt_eq.symm.trans
    ((congrArg (B.δ 0) ((hs 0).trans σ.d₀)).trans f.tgt_eq)
  rw [show e = diagramEdge p a h₀ h₁ from SSet.Edge.ext ((hs 2).trans σ.d₂).symm] at hΦ
  rw [show f = diagramEdge p b h₁ h₂ from SSet.Edge.ext ((hs 0).trans σ.d₀).symm] at hΨ
  rw [show g = diagramEdge p c h₀ h₂ from SSet.Edge.ext ((hs 1).trans σ.d₁).symm] at hχ
  obtain ⟨i⟩ := hΦ.nonempty_iso_diagram
  obtain ⟨i'⟩ := hΨ.nonempty_iso_diagram
  obtain ⟨i''⟩ := hχ.nonempty_iso_diagram
  have := hW.kanComplex_mapOver p
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW u
  have := isEquivalence_hoMap (mapOver.isWeakEquivalence_evalTo hW h₀ (leftAnodyne_vertexZero 2))
  exact nonempty_iso_of_comp (hoMap (mapOver.evalTo W.hom h₀))
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i Ψ ≪≫ i' ≪≫ i''.symm)

variable [SSet.Quasicategory B]

/-- **Transport depends on the class alone.** -/
theorem IsTransport.isEdgeTransport {e : SSet.Edge u v} {a : hoObj u ⟶ hoObj v}
    {Φ : FibreHo W u ⥤ FibreHo W v} (h : IsTransport a Φ) (he : edgeClass e = a) :
    IsEdgeTransport W e Φ := by
  obtain ⟨e', he', hΦ⟩ := h
  obtain ⟨Ψ, hΨ⟩ := exists_isEdgeTransport hW e
  obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff e' (SSet.Edge.id v) e).2
    ((congrArg₂ (· ≫ ·) he' (HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans he.symm))
  obtain ⟨i⟩ := hΦ.nonempty_iso_comp hW σ (isEdgeTransport_id hW v) hΨ
  obtain ⟨j⟩ := hΨ
  exact ⟨Functor.isoWhiskerLeft _ ((Functor.rightUnitor Φ).symm ≪≫ i) ≪≫ j⟩

/-- Every class has a transport. -/
theorem exists_isTransport (a : hoObj u ⟶ hoObj v) :
    ∃ Φ : FibreHo W u ⥤ FibreHo W v, IsTransport a Φ := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨Φ, hΦ⟩ := exists_isEdgeTransport hW e
  exact ⟨Φ, e, rfl, hΦ⟩

omit [SSet.Quasicategory B] in
/-- The transport along an identity is the identity. -/
theorem isTransport_id (u : B _⦋0⦌) : IsTransport (W := W) (𝟙 (hoObj u)) (𝟭 _) :=
  ⟨_, HomotopyCategory.homMk_id _, isEdgeTransport_id hW u⟩

/-- **Transports compose.** -/
theorem IsTransport.nonempty_iso_comp {a : hoObj u ⟶ hoObj v} {b : hoObj v ⟶ hoObj w}
    {Φ : FibreHo W u ⥤ FibreHo W v} {Ψ : FibreHo W v ⥤ FibreHo W w}
    {χ : FibreHo W u ⥤ FibreHo W w} (hΦ : IsTransport a Φ) (hΨ : IsTransport b Ψ)
    {c : hoObj u ⟶ hoObj w} (hχ : IsTransport c χ) (h : a ≫ b = c) :
    Nonempty (Φ ⋙ Ψ ≅ χ) := by
  obtain ⟨e, rfl, he⟩ := hΦ
  obtain ⟨f, rfl, hf⟩ := hΨ
  obtain ⟨g, rfl, hg⟩ := hχ
  obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff e f g).2 h
  exact he.nonempty_iso_comp hW σ hf hg

/-- The transport along an isomorphism is an equivalence. -/
theorem IsTransport.isEquivalence {a : hoObj u ⟶ hoObj v} [IsIso a]
    {Φ : FibreHo W u ⥤ FibreHo W v} (h : IsTransport a Φ) : Φ.IsEquivalence := by
  obtain ⟨Ψ, hΨ⟩ := exists_isTransport hW (inv a)
  obtain ⟨i⟩ := h.nonempty_iso_comp hW hΨ (isTransport_id hW u) (IsIso.hom_inv_id a)
  obtain ⟨j⟩ := hΨ.nonempty_iso_comp hW h (isTransport_id hW v) (IsIso.inv_hom_id a)
  exact Functor.IsEquivalence.mk' Ψ i.symm j

/-- Transport along the class of an edge of a diagram takes values to values. -/
theorem IsTransport.nonempty_iso_diagram {K : SSet.{u}} (p : K ⟶ B) {v₀ v₁ : K _⦋0⦌}
    (a : SSet.Edge v₀ v₁) (h₀ : p.app _ v₀ = u) (h₁ : p.app _ v₁ = v)
    {Φ : FibreHo W u ⥤ FibreHo W v}
    (h : IsTransport (edgeClass (diagramEdge p a h₀ h₁)) Φ) :
    Nonempty (hoMap (mapOver.evalTo W.hom h₀) ⋙ Φ ≅ hoMap (mapOver.evalTo W.hom h₁)) :=
  (h.isEdgeTransport hW rfl).nonempty_iso_diagram p a h₀ h₁

/-- A point over a class of edges: its value at the start is in a given component. -/
theorem exists_mapOver_point (e : SSet.Edge u v)
    (x : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌) :
    ∃ z : (mapOver (SSet.yonedaEquiv.symm e.edge) W.hom) _⦋0⦌,
      SSet.π₀.mk ((mapOver.evalTo W.hom (edge_app_zero e)).app _ z) = SSet.π₀.mk x ∧
        Transports (edgeClass e) x ((mapOver.evalTo W.hom (edge_app_one e)).app _ z) := by
  have := hW.kanComplex_mapOver (SSet.yonedaEquiv.symm e.edge)
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW u
  obtain ⟨z, hz⟩ := (mapOver.isWeakEquivalence_evalTo hW (edge_app_zero e)
    (leftAnodyne_vertexZero 1)).bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  refine ⟨z, hz, ?_⟩
  let a : SSet.Edge (X := Δ[1]) (SSet.stdSimplex.obj₀Equiv.symm 0)
      (SSet.stdSimplex.obj₀Equiv.symm 1) :=
    SSet.Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1]))
      (SSet.stdSimplex.ext _ _ fun c ↦ by fin_cases c; rfl)
      (SSet.stdSimplex.ext _ _ fun c ↦ by fin_cases c; rfl)
  have he : diagramEdge (SSet.yonedaEquiv.symm e.edge) a (edge_app_zero e) (edge_app_one e) = e :=
    SSet.Edge.ext ((SSet.yonedaEquiv_comp (𝟙 Δ[1]) (SSet.yonedaEquiv.symm e.edge)).symm.trans
      (by rw [Category.id_comp, Equiv.apply_symm_apply]))
  have ht := transports_evalTo (W := W) _ a (edge_app_zero e) (edge_app_one e) z
  rw [he] at ht
  exact ht.congr hW hz rfl

/-- **Transport on objects.** -/
theorem IsTransport.transports_iff {a : hoObj u ⟶ hoObj v} {Φ : FibreHo W u ⥤ FibreHo W v}
    (h : IsTransport a Φ) {x : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌}
    {y : (pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌} :
    Transports a x y ↔ Nonempty (Φ.obj (hoVertex x) ⟶ hoVertex y) := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨i⟩ := h.isEdgeTransport hW rfl
  obtain ⟨z, hz, ht⟩ := exists_mapOver_point hW e x
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW u
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW v
  obtain ⟨c⟩ := π₀_mk_eq_iff_nonempty_hom.1 hz
  have := isIso_hom c
  let m : Φ.obj (hoVertex x) ⟶ hoVertex ((mapOver.evalTo W.hom (edge_app_one e)).app _ z) :=
    Φ.map (inv c) ≫ i.hom.app (hoVertex z)
  refine ⟨fun hxy ↦ ?_, fun ⟨n⟩ ↦ ?_⟩
  · obtain ⟨n⟩ := π₀_mk_eq_iff_nonempty_hom.1 (ht.π₀_mk_eq hW hxy)
    exact ⟨m ≫ n⟩
  · have := isIso_hom m
    exact ht.congr hW rfl (π₀_mk_eq_iff_nonempty_hom.2 ⟨inv m ≫ n⟩)

/-- A transport reflects connectedness when the points transported to one component are in one
component. -/
theorem IsTransport.nonempty_hom {a : hoObj u ⟶ hoObj v} {Φ : FibreHo W u ⥤ FibreHo W v}
    (h : IsTransport a Φ)
    (hinj : ∀ (x x' : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌) y,
      Transports a x y → Transports a x' y → SSet.π₀.mk x = SSet.π₀.mk x')
    (X X' : FibreHo W u) (m : Φ.obj X ⟶ Φ.obj X') : Nonempty (X ⟶ X') := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
  obtain ⟨x', rfl⟩ := HomotopyCategory.mk_surjective X'
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW u
  obtain ⟨y, hy⟩ := HomotopyCategory.mk_surjective (Φ.obj (hoVertex x'))
  exact π₀_mk_eq_iff_nonempty_hom.1 (hinj x x' y
    ((h.transports_iff hW).2 ⟨m ≫ eqToHom hy.symm⟩) ((h.transports_iff hW).2 ⟨eqToHom hy.symm⟩))

/-- **A class with a section is full** when the points transported to one component are in one
component. -/
theorem IsTransport.full_of_split {a : hoObj u ⟶ hoObj v} {Φ : FibreHo W u ⥤ FibreHo W v}
    (h : IsTransport a Φ) {s : hoObj w ⟶ hoObj u} [IsIso (s ≫ a)]
    (hinj : ∀ (x x' : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌) y,
      Transports a x y → Transports a x' y → SSet.π₀.mk x = SSet.π₀.mk x') : Φ.Full := by
  obtain ⟨S, hS⟩ := exists_isTransport hW s
  obtain ⟨χ, hχ⟩ := exists_isTransport hW (s ≫ a)
  obtain ⟨i⟩ := hS.nonempty_iso_comp hW h hχ rfl
  have := hχ.isEquivalence hW
  have : (S ⋙ Φ).IsEquivalence := Functor.isEquivalence_of_iso i.symm
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW u
  exact full_of_section (S := S) (fun f ↦ isIso_hom f) fun x y ↦ h.nonempty_hom hW hinj x y

/-- **A class with a full section is faithful** when the points transported to one component are
in one component. -/
theorem IsTransport.faithful_of_split {a : hoObj u ⟶ hoObj v} {Φ : FibreHo W u ⥤ FibreHo W v}
    (h : IsTransport a Φ) {s : hoObj w ⟶ hoObj u} [IsIso (s ≫ a)]
    {S : FibreHo W w ⥤ FibreHo W u} (hS : IsTransport s S) [S.Full]
    (hinj : ∀ (x x' : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌) y,
      Transports a x y → Transports a x' y → SSet.π₀.mk x = SSet.π₀.mk x') : Φ.Faithful := by
  obtain ⟨χ, hχ⟩ := exists_isTransport hW (s ≫ a)
  obtain ⟨i⟩ := hS.nonempty_iso_comp hW h hχ rfl
  have := hχ.isEquivalence hW
  have : (S ⋙ Φ).IsEquivalence := Functor.isEquivalence_of_iso i.symm
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW u
  exact faithful_of_section (S := S) (fun f ↦ isIso_hom f) fun x y ↦ h.nonempty_hom hW hinj x y

end LanglandsSpectral

end
