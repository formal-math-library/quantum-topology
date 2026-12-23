import Canon.InfinityCat.CatInfty
import Canon.Lemmas.InfinityCat.CatLimits.ConeLegCylinder
import Canon.Lemmas.InfinityCat.CatLimits.FullPartLimits
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Straightening.ConsequenceFibres
import Canon.Lemmas.InfinityCat.Straightening.Point

/-!
# Limits and colimits of infinity-categories are unique up to equivalence

In a quasicategory the apexes of two limits of a diagram are joined by an invertible edge that
carries the legs of the one to those of the other, and dually for colimits (Lurie, *Higher topos
theory*, Proposition 1.2.12.9).  In the infinity-category of infinity-categories a triangle is a
natural equivalence of the functor of its long side with the composite of those of the short
sides, and the functor of an invertible edge is an equivalence.

## Main results

* `InfinityCat.CatTransfer.areNaturallyEquivalent_functor_compStruct`
* `InfinityCat.CatTransfer.isEquivalence_functor`
* `InfinityCat.CatTransfer.exists_edge_of_diagramLimit`,
  `InfinityCat.CatTransfer.exists_edge_of_diagramColimit`
* `InfinityCat.CatTransfer.exists_isEquivalence_limit_legs`,
  `InfinityCat.CatTransfer.exists_isEquivalence_colimit_legs`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
open Opposite Limits
open SSet (yonedaEquiv yonedaEquiv_comp)

namespace InfinityCat.CatTransfer

section Functors

variable {X Y : CatObj.{u}}

/-- An edge of a mapping space joins the vertices of naturally equivalent maps. -/
theorem areNaturallyEquivalent_of_edge {f g : X ⟶ Y} (e : (sHom X Y) _⦋1⦌)
    (h₁ : (sHom X Y).δ 1 e = homEquiv' X Y f) (h₀ : (sHom X Y).δ 0 e = homEquiv' X Y g) :
    AreNaturallyEquivalent (X := X.carrier) (Y := Y.carrier) f g := by
  have hv : ∀ k : X.carrier ⟶ Y.carrier,
      homEquiv' X.carrier Y.carrier k = MapEdge.mapVertex k := fun k => by
    apply Functor.functorHom_ext
    intro d p
    rfl
  let ε : Edge (X := sHom X.carrier Y.carrier) (MapEdge.mapVertex f) (MapEdge.mapVertex g) :=
    Edge.mk e.1 ((congrArg Subtype.val h₁).trans (hv f)) ((congrArg Subtype.val h₀).trans (hv g))
  have hε : IsInvertibleEdge ε :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' e.1) rfl (isInvertibleEdge_of_edge_eq
      (ConcreteCategory.congr_hom ((sHom X.carrier Y.carrier).map_id _) _) (e.2 (𝟙 _)))
  have := (SSet.isInvertibleEdge_iff_isIso_homMk ε).1 ((isInvertibleEdge_iff_edge ε).1 hε)
  exact areNaturallyEquivalent_of_iso (asIso (Truncated.HomotopyCategory.homMk ε.toTruncated))

/-- The functor of an edge is the arrow that the edge is. -/
theorem arrowOfEdge_edge {x y : CatInfty.{u} _⦋0⦌} (e : Edge x y) :
    Straightening.arrowOfEdge (C := CatObj.{u}) e.edge =
      Arrow.mk (show (EnrichedFunctor.obj x ⟨⟨0⟩⟩ : CatObj.{u}) ⟶ EnrichedFunctor.obj y ⟨⟨0⟩⟩
        from (CatInfty.functor e).hom) := by
  obtain ⟨s, hs₁, hs₀⟩ := e
  subst hs₁ hs₀
  rfl

/-- A triangle of infinity-categories is a natural equivalence from the functor of its long side
to the composite of the functors of the short sides. -/
theorem areNaturallyEquivalent_functor_compStruct {x y z : CatInfty.{u} _⦋0⦌} {a : Edge x y}
    {b : Edge y z} {c : Edge x z} (s : Edge.CompStruct a b c) :
    AreNaturallyEquivalent (CatInfty.functor c).hom
      ((CatInfty.functor a).hom ≫ (CatInfty.functor b).hom) := by
  obtain ⟨e, he₁, he₀⟩ := Straightening.exists_edge_of_arrowOfEdge_eq (C := CatObj.{u}) s.simplex
    ((congrArg Straightening.arrowOfEdge s.d₂).trans (arrowOfEdge_edge a))
    ((congrArg Straightening.arrowOfEdge s.d₀).trans (arrowOfEdge_edge b))
    ((congrArg Straightening.arrowOfEdge s.d₁).trans (arrowOfEdge_edge c))
  exact areNaturallyEquivalent_of_edge e he₁ he₀

/-- The functor of a degenerate edge is the identity. -/
theorem functor_edgeId (x : CatInfty.{u} _⦋0⦌) :
    (CatInfty.functor (Edge.id x)).hom = 𝟙 (CatInfty.obj x).obj :=
  Arrow.mk_injective (T := CatObj.{u}) _ _ ((arrowOfEdge_edge (Edge.id x)).symm.trans
    (Straightening.arrowOfEdge_σ (C := CatObj.{u}) x))

/-- The functor of an invertible edge is an equivalence. -/
theorem isEquivalence_functor {x y : CatInfty.{u} _⦋0⦌} {e : Edge x y}
    (he : IsInvertibleEdge e) : IsEquivalence (CatInfty.functor e).hom := by
  obtain ⟨g, l, ⟨s⟩, ⟨t⟩⟩ := he
  have hx : Quasicategory (CatInfty.obj x).obj := (CatInfty.obj x).property
  have hy : Quasicategory (CatInfty.obj y).obj := (CatInfty.obj y).property
  have hg := areNaturallyEquivalent_functor_compStruct s
  have hl := areNaturallyEquivalent_functor_compStruct t
  rw [functor_edgeId] at hg hl
  refine ⟨hx, hy, (CatInfty.functor g).hom, hg, ?_⟩
  have hgl : AreNaturallyEquivalent (CatInfty.functor g).hom (CatInfty.functor l).hom := by
    have h₁ := hl.comp_right (CatInfty.functor g).hom
    have h₂ := hg.comp_left (CatInfty.functor l).hom
    rw [Category.id_comp, Category.assoc] at h₁
    rw [Category.comp_id] at h₂
    exact h₁.trans h₂.symm
  exact (hgl.comp_right (CatInfty.functor e).hom).trans hl.symm

end Functors

section Cones

variable {K X : SSet.{u}} {p : K ⟶ X}

/-- The edge of `Δ[1]` with the given ends. -/
def intervalEdge (i j : Fin 2) (h : i ≤ j) : (Δ[1] : SSet.{u}) _⦋1⦌ :=
  stdSimplex.objMk ⟨![i, j], fun a b hab => by
    fin_cases a <;> fin_cases b <;> first | (exact le_rfl) | (exact h) | (simp at hab)⟩

/-- The triangle of `Δ[1]` with the given vertices. -/
def intervalTriangle (i j l : Fin 2) (h : i ≤ j) (h' : j ≤ l) : (Δ[1] : SSet.{u}) _⦋2⦌ :=
  stdSimplex.objMk ⟨![i, j, l], fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      first | (exact le_rfl) | (exact h) | (exact h') | (exact h.trans h') | (simp at hab)⟩

/-- The faces of a triangle of `Δ[1]`. -/
theorem δ_intervalTriangle (i j l : Fin 2) (h : i ≤ j) (h' : j ≤ l) :
    (Δ[1] : SSet.{u}).δ 2 (intervalTriangle i j l h h') = intervalEdge i j h ∧
      (Δ[1] : SSet.{u}).δ 0 (intervalTriangle i j l h h') = intervalEdge j l h' ∧
        (Δ[1] : SSet.{u}).δ 1 (intervalTriangle i j l h h') = intervalEdge i l (h.trans h') := by
  refine ⟨?_, ?_, ?_⟩ <;> ext t <;> fin_cases t <;> rfl

/-- The ends of an edge of `Δ[1]`. -/
theorem δ_intervalEdge (i j : Fin 2) (h : i ≤ j) :
    (Δ[1] : SSet.{u}).δ 1 (intervalEdge i j h) = stdSimplex.obj₀Equiv.symm i ∧
      (Δ[1] : SSet.{u}).δ 0 (intervalEdge i j h) = stdSimplex.obj₀Equiv.symm j := by
  refine ⟨?_, ?_⟩ <;> ext t <;> fin_cases t <;> rfl

/-- A square gives two triangles on its diagonal. -/
theorem exists_compStruct_square (Φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) {a b c d : X _⦋0⦌}
    {e₀ : Edge a b} {e₁ : Edge b d} {f₀ : Edge a c} {f₁ : Edge c d}
    (he₀ : Φ.app _ (intervalEdge 0 1 zero_le_one, intervalEdge 0 0 le_rfl) = e₀.edge)
    (he₁ : Φ.app _ (intervalEdge 1 1 le_rfl, intervalEdge 0 1 zero_le_one) = e₁.edge)
    (hf₀ : Φ.app _ (intervalEdge 0 0 le_rfl, intervalEdge 0 1 zero_le_one) = f₀.edge)
    (hf₁ : Φ.app _ (intervalEdge 0 1 zero_le_one, intervalEdge 1 1 le_rfl) = f₁.edge) :
    ∃ g : Edge a d, Nonempty (Edge.CompStruct e₀ e₁ g) ∧ Nonempty (Edge.CompStruct f₀ f₁ g) := by
  let t₁ := intervalTriangle.{u} 0 1 1 zero_le_one le_rfl
  let t₀ := intervalTriangle.{u} 0 0 1 le_rfl zero_le_one
  obtain ⟨a₂, a₀, a₁⟩ := δ_intervalTriangle.{u} 0 1 1 zero_le_one le_rfl
  obtain ⟨b₂, b₀, b₁⟩ := δ_intervalTriangle.{u} 0 0 1 le_rfl zero_le_one
  have face : ∀ (i : Fin 3) (s t : (Δ[1] : SSet.{u}) _⦋2⦌) (s' t' : (Δ[1] : SSet.{u}) _⦋1⦌),
      (Δ[1] : SSet.{u}).δ i s = s' → (Δ[1] : SSet.{u}).δ i t = t' →
        X.δ i (Φ.app _ (s, t)) = Φ.app _ (s', t') := by
    intro i s t s' t' hs ht
    subst hs ht
    exact (δ_naturality_apply Φ i (s, t)).symm
  let g : Edge a d := Edge.mk
    (Φ.app _ (intervalEdge 0 1 zero_le_one, intervalEdge 0 1 zero_le_one))
    (by
      refine Eq.trans ?_ e₀.src_eq
      rw [← he₀]
      refine (δ_naturality_apply Φ 1 _).symm.trans (Eq.trans ?_
        (δ_naturality_apply Φ 1 (intervalEdge 0 1 zero_le_one, intervalEdge 0 0 le_rfl)))
      exact congrArg (Φ.app _) (Prod.ext rfl
        ((δ_intervalEdge 0 1 zero_le_one).1.trans (δ_intervalEdge 0 0 le_rfl).1.symm)))
    (by
      refine Eq.trans ?_ e₁.tgt_eq
      rw [← he₁]
      refine (δ_naturality_apply Φ 0 _).symm.trans (Eq.trans ?_
        (δ_naturality_apply Φ 0 (intervalEdge 1 1 le_rfl, intervalEdge 0 1 zero_le_one)))
      exact congrArg (Φ.app _) (Prod.ext
        ((δ_intervalEdge 0 1 zero_le_one).2.trans (δ_intervalEdge 1 1 le_rfl).2.symm) rfl))
  exact ⟨g,
    ⟨Edge.CompStruct.mk (Φ.app _ (t₁, t₀)) ((face 2 _ _ _ _ a₂ b₂).trans he₀)
      ((face 0 _ _ _ _ a₀ b₀).trans he₁) (face 1 _ _ _ _ a₁ b₁)⟩,
    ⟨Edge.CompStruct.mk (Φ.app _ (t₀, t₁)) ((face 2 _ _ _ _ b₂ a₂).trans hf₀)
      ((face 0 _ _ _ _ b₀ a₀).trans hf₁) (face 1 _ _ _ _ b₁ a₁)⟩⟩

/-- The edge from `0` to `1` is the identity simplex. -/
theorem intervalEdge_zero_one :
    intervalEdge.{u} 0 1 zero_le_one = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) :=
  by ext t; fin_cases t <;> rfl

/-- A degenerate edge of the interval. -/
theorem intervalEdge_self (i : Fin 2) :
    intervalEdge.{u} i i le_rfl = (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i) :=
  by ext t; fin_cases t <;> rfl


/-- The value of the map of an edge at the ends of the interval. -/
theorem symm_app_vertex {W : SSet.{u}} {x y : W _⦋0⦌} (a : Edge x y) :
    (yonedaEquiv.symm a.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = x ∧
      (yonedaEquiv.symm a.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = y := by
  have h : (yonedaEquiv.symm a.edge).app (op ⦋1⦌) (intervalEdge 0 1 zero_le_one) = a.edge := by
    rw [intervalEdge_zero_one]
    exact yonedaEquiv.apply_symm_apply a.edge
  obtain ⟨h₁, h₀⟩ := δ_intervalEdge.{u} 0 1 zero_le_one
  refine ⟨?_, ?_⟩
  · rw [← h₁]
    exact (δ_naturality_apply (yonedaEquiv.symm a.edge) 1 _).trans
      ((congrArg _ h).trans a.src_eq)
  · rw [← h₀]
    exact (δ_naturality_apply (yonedaEquiv.symm a.edge) 0 _).trans
      ((congrArg _ h).trans a.tgt_eq)

/-- The map of an edge restricted to an end of the interval is the map of that end. -/
theorem const_comp_symm {W : SSet.{u}} {x : W _⦋0⦌} (f : Δ[1] ⟶ W) (i : Fin 2)
    (h : f.app _ (stdSimplex.obj₀Equiv.symm i) = x) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ f =
      yonedaEquiv.symm x := by
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← h]
  exact congrArg (f.app _) (const_app_zero (stdSimplex.obj₀Equiv.symm i) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))

/-- A constant map sends every edge to the degenerate edge of its value. -/
theorem const_app_one {A W : SSet.{u}} (x : W _⦋0⦌) (z : A _⦋1⦌) :
    (SSet.const x : A ⟶ W).app (op ⦋1⦌) z = W.σ 0 x :=
  congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => W.map θ.op x) (Subsingleton.elim _ _)

/-- The side of a square of legs over an end of the interval. -/
theorem app_side (H : ((Δ[1] : SSet.{u}) ⊗ K) ⊗ Δ[1] ⟶ X) (i : Fin 2) (k : K _⦋0⦌)
    (z : (Δ[1] : SSet.{u}) _⦋1⦌) :
    (lift (lift (fst Δ[1] Δ[1]) (SSet.const k)) (snd Δ[1] Δ[1]) ≫ H).app (op ⦋1⦌)
        ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i), z) =
      (((const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ K) ▷ Δ[1] ≫ H).app
        (op ⦋1⦌) (((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), K.σ 0 k), z) :=
  congrArg (H.app _) (Prod.ext (Prod.ext (const_app_one (A := Δ[0]) (stdSimplex.obj₀Equiv.symm i)
    ((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))).symm
      (const_app_one (A := (Δ[1] : SSet.{u}) ⊗ Δ[1]) k
        ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i), z))) rfl)

/-- The side of a square of legs of cocones over an end of the interval. -/
theorem app_side_cocone (H : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ X) (i : Fin 2) (k : K _⦋0⦌)
    (z : (Δ[1] : SSet.{u}) _⦋1⦌) :
    (lift (lift (SSet.const k) (snd Δ[1] Δ[1])) (fst Δ[1] Δ[1]) ≫ H).app (op ⦋1⦌)
        (z, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i)) =
      ((K ◁ (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ▷ Δ[1] ≫ H).app
        (op ⦋1⦌) ((K.σ 0 k, (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)), z) :=
  congrArg (H.app _) (Prod.ext (Prod.ext (const_app_one (A := (Δ[1] : SSet.{u}) ⊗ Δ[1]) k
    (z, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i))) (const_app_one (A := Δ[0])
      (stdSimplex.obj₀Equiv.symm i) ((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))).symm) rfl)

/-- The leg of a cocone is the value of its cylinder over the point. -/
theorem coconeLeg_edge_cylinder (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    (coconeLeg c k).edge = (SSet.coconeSpaceCylinder (yonedaEquiv.symm c)).app (op ⦋1⦌)
      ((K.σ 0 k, (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
  rw [SSet.coconeLeg_edge, SSet.coconeHomotopy_app, SSet.coconeCylinder, SSet.coconeSpaceCylinder]
  generalize MonoidalClosed.uncurry (MonoidalClosed.uncurry
    (yonedaEquiv.symm c ≫ pullback.fst _ _)) = U
  exact congrArg (U.app _) (Prod.ext rfl (Prod.ext rfl
    (const_app_one (A := K ⊗ (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (K.σ 0 k, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))))

variable [Quasicategory X]

omit [Quasicategory X] in
/-- An edge of cones gives, at each vertex, two triangles. -/
theorem exists_compStruct_coneLeg {c c' : ConeOver p} (a : Edge c c') (k : K _⦋0⦌) :
    ∃ d : Edge (SSet.coneApex c) (p.app _ k),
      Nonempty (Edge.CompStruct (a.map (pullback.snd _ _)) (coneLeg c' k) d) ∧
        Nonempty (Edge.CompStruct (coneLeg c k) (Edge.id _) d) := by
  let f : (Δ[1] : SSet.{u}) ⟶ coneSpace p := yonedaEquiv.symm a.edge
  let H := SSet.coneSpaceCylinder f
  let Φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    lift (lift (fst _ _) (SSet.const k)) (snd _ _) ≫ H
  have hleg : ∀ (i : Fin 2) (e : ConeOver p), f.app _ (stdSimplex.obj₀Equiv.symm i) = e →
      Φ.app _ (intervalEdge i i le_rfl, intervalEdge 0 1 zero_le_one) = (coneLeg e k).edge := by
    intro i e he
    rw [coneLeg_edge, ← const_comp_symm f i he, SSet.coneSpaceCylinder_comp, intervalEdge_self,
      intervalEdge_zero_one]
    exact app_side H i k _
  refine exists_compStruct_square Φ ?_ (hleg 1 c' (symm_app_vertex a).2)
    (hleg 0 c (symm_app_vertex a).1) ?_
  · rw [intervalEdge_zero_one, intervalEdge_self]
    exact (congrArg (fun g => g.app (op ⦋1⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), (SSet.const k : Δ[1] ⟶ K).app _
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) (SSet.ι₀_coneSpaceCylinder f)).trans
      (congrArg ((pullback.snd _ _ : coneSpace p ⟶ X).app _)
        (yonedaEquiv.apply_symm_apply a.edge))
  · rw [intervalEdge_zero_one, intervalEdge_self]
    exact (congrArg (fun g => g.app (op ⦋1⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), (SSet.const k : Δ[1] ⟶ K).app _
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) (SSet.ι₁_coneSpaceCylinder f)).trans
      ((congrArg (p.app _) (const_app_one (A := (Δ[1] : SSet.{u})) k
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))).trans (σ_naturality_apply p 0 k))

/-- Any two limits of a diagram are joined by an invertible edge that carries the projections of
the one to those of the other. -/
theorem exists_edge_of_diagramLimit (c c' : DiagramLimit p) :
    ∃ a : Edge c.apex c'.apex, IsInvertibleEdge a ∧ ∀ k : K _⦋0⦌, ∃ d : Edge c.apex (p.app _ k),
      Nonempty (Edge.CompStruct a (c'.leg k) d) ∧
        Nonempty (Edge.CompStruct (c.leg k) (Edge.id _) d) := by
  have := quasicategory_coneSpace p
  have h := (isStronglyFinal_iff_isHomTerminal c.1).2 c.2
  have h' := (isStronglyFinal_iff_isHomTerminal c'.1).2 c'.2
  obtain ⟨a⟩ := h'.nonempty_edge c.1
  exact ⟨a.map (pullback.snd _ _), (h.isInvertibleEdge h' a).map _, exists_compStruct_coneLeg a⟩

omit [Quasicategory X] in
/-- An edge of cocones gives, at each vertex, two triangles. -/
theorem exists_compStruct_coconeLeg {c c' : (coconeSpace p) _⦋0⦌} (a : Edge c c') (k : K _⦋0⦌) :
    ∃ d : Edge (p.app _ k) (SSet.coconeApex c'),
      Nonempty (Edge.CompStruct (coconeLeg c k) (a.map (pullback.snd _ _)) d) ∧
        Nonempty (Edge.CompStruct (Edge.id _) (coconeLeg c' k) d) := by
  let f : (Δ[1] : SSet.{u}) ⟶ coconeSpace p := yonedaEquiv.symm a.edge
  let H := SSet.coconeSpaceCylinder f
  let Φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    lift (lift (SSet.const k) (snd _ _)) (fst _ _) ≫ H
  have hleg : ∀ (i : Fin 2) (e : (coconeSpace p) _⦋0⦌),
      f.app _ (stdSimplex.obj₀Equiv.symm i) = e →
      Φ.app _ (intervalEdge 0 1 zero_le_one, intervalEdge i i le_rfl) = (coconeLeg e k).edge := by
    intro i e he
    rw [coconeLeg_edge_cylinder, ← const_comp_symm f i he, SSet.coconeSpaceCylinder_comp,
      intervalEdge_self, intervalEdge_zero_one]
    exact app_side_cocone H i k _
  refine exists_compStruct_square Φ (hleg 0 c (symm_app_vertex a).1) ?_ ?_
    (hleg 1 c' (symm_app_vertex a).2)
  · rw [intervalEdge_zero_one, intervalEdge_self]
    exact (congrArg (fun g => g.app (op ⦋1⦌)
        ((SSet.const k : Δ[1] ⟶ K).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
          stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) (SSet.ι₁_coconeSpaceCylinder f)).trans
      (congrArg ((pullback.snd _ _ : coconeSpace p ⟶ X).app _)
        (yonedaEquiv.apply_symm_apply a.edge))
  · rw [intervalEdge_zero_one, intervalEdge_self]
    exact (congrArg (fun g => g.app (op ⦋1⦌)
        ((SSet.const k : Δ[1] ⟶ K).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
          stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) (SSet.ι₀_coconeSpaceCylinder f)).trans
      ((congrArg (p.app _) (const_app_one (A := (Δ[1] : SSet.{u})) k
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))).trans (σ_naturality_apply p 0 k))

/-- Any two colimits of a diagram are joined by an invertible edge that carries the structure
maps of the one to those of the other. -/
theorem exists_edge_of_diagramColimit (c c' : DiagramColimit p) :
    ∃ a : Edge c.apex c'.apex, IsInvertibleEdge a ∧ ∀ k : K _⦋0⦌, ∃ d : Edge (p.app _ k) c'.apex,
      Nonempty (Edge.CompStruct (c.leg k) a d) ∧
        Nonempty (Edge.CompStruct (Edge.id _) (c'.leg k) d) := by
  have := quasicategory_coconeSpace p
  have h := isStronglyInitial_of_isHomInitial c.2
  have h' := isStronglyInitial_of_isHomInitial c'.2
  obtain ⟨a⟩ := h.nonempty_edge c'.1
  exact ⟨a.map (pullback.snd _ _), (h.isInvertibleEdge h' a).map _, exists_compStruct_coconeLeg a⟩

end Cones

section InfinityCategories

variable {L : SSet.{u + 1}} {p : L ⟶ CatInfty.{u}}

/-- The limit objects of two limits of a diagram of infinity-categories are equivalent,
compatibly with the projections. -/
theorem exists_isEquivalence_limit_legs (c c' : DiagramLimit p) :
    ∃ a : (CatInfty.obj c.apex).obj ⟶ (CatInfty.obj c'.apex).obj,
      IsEquivalence a ∧ ∀ k : L _⦋0⦌,
        AreNaturallyEquivalent (a ≫ (CatInfty.functor (c'.leg k)).hom)
          (CatInfty.functor (c.leg k)).hom := by
  have := Straightening.quasicategory_catInfty.{u}
  obtain ⟨a, ha, hk⟩ := exists_edge_of_diagramLimit c c'
  refine ⟨(CatInfty.functor a).hom, isEquivalence_functor ha, fun k => ?_⟩
  obtain ⟨d, ⟨s⟩, ⟨t⟩⟩ := hk k
  have hq : Quasicategory (CatInfty.obj (p.app _ k)).obj := (CatInfty.obj _).property
  have ht := areNaturallyEquivalent_functor_compStruct t
  rw [functor_edgeId, Category.comp_id] at ht
  exact (areNaturallyEquivalent_functor_compStruct s).symm.trans ht

/-- The colimit objects of two colimits of a diagram of infinity-categories are equivalent,
compatibly with the structure maps. -/
theorem exists_isEquivalence_colimit_legs (c c' : DiagramColimit p) :
    ∃ a : (CatInfty.obj c.apex).obj ⟶ (CatInfty.obj c'.apex).obj,
      IsEquivalence a ∧ ∀ k : L _⦋0⦌,
        AreNaturallyEquivalent ((CatInfty.functor (c.leg k)).hom ≫ a)
          (CatInfty.functor (c'.leg k)).hom := by
  have := Straightening.quasicategory_catInfty.{u}
  obtain ⟨a, ha, hk⟩ := exists_edge_of_diagramColimit c c'
  refine ⟨(CatInfty.functor a).hom, isEquivalence_functor ha, fun k => ?_⟩
  obtain ⟨d, ⟨s⟩, ⟨t⟩⟩ := hk k
  have hq : Quasicategory (CatInfty.obj c'.apex).obj := (CatInfty.obj _).property
  have ht := areNaturallyEquivalent_functor_compStruct t
  rw [functor_edgeId, Category.id_comp] at ht
  exact (areNaturallyEquivalent_functor_compStruct s).symm.trans ht

end InfinityCategories

end InfinityCat.CatTransfer
