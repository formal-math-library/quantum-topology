import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CartesianFunctorEdge
import Canon.Lemmas.InfinityCat.CoCartesianClasses
import Canon.Lemmas.InfinityCat.FibreTriangles
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionsInFunctors
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionsRestrictionHom

/-!
# Morphisms into sections joined by a Cartesian edge to a restricted section

Let `F ⊣ U` be an adjunction between `C` and `D`, where `D` has an initial object `d₀`, and let
`q : E ⟶ S` be a coCartesian fibration with a family `g` of maps from the nerve of `C` to `S`.
Suppose a section `Y` over `C` is joined, over the unit, by Cartesian edges to the restriction
along `F` of a section `G` over `D`.  Then a morphism `X ⟶ Y` of sections is the same as a
morphism from the value of `X` at `U d₀` to the value of `G` at `d₀`: it is evaluated at `U d₀` and
composed with the composite `κ` of the Cartesian edge there and the map of `G` along the counit.

## Main results

* `InfinityCat.sectionsAt.bijective_map_evalAt_comp_of_cartesian`: the bijection.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory mapHomotopyCategory_homMk)

noncomputable section

namespace InfinityCat

namespace sectionsAt

variable {K B E T : SSet.{u}} {q : E ⟶ B} {G : K ⊗ T ⟶ B} {t : T _⦋0⦌}

/-- The value of evaluation at a vertex is the value of the section there. -/
theorem evalAt_app_vertex (k : K _⦋0⦌) (a : (sectionsAt q G t : SSet.{u}) _⦋0⦌) :
    ((evalAt q G t k).app _ a).1 = (value q G t a).app _ k := by
  refine congrArg ((family q G t).app _) (Prod.ext ?_ ?_)
  · exact (congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => K.map φ.op k) (Subsingleton.elim _ (𝟙 _))).trans
      (K.map_id_apply _ k)
  · exact ((congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => (sectionsAt q G t : SSet.{u}).map φ.op a)
      (Subsingleton.elim _ (𝟙 _))).trans ((sectionsAt q G t : SSet.{u}).map_id_apply _ a)).symm

/-- The value of evaluation at an edge is the family on that edge over the vertex. -/
theorem evalAt_app_edge (k : K _⦋0⦌) (e : (sectionsAt q G t : SSet.{u}) _⦋1⦌) :
    ((evalAt q G t k).app _ e).1 = (family q G t).app _ (K.σ 0 k, e) :=
  congrArg (fun z => (family q G t).app _ (z, e))
    (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => K.map φ.op k) (Subsingleton.elim _ _))

/-- The lift of a section is the vertex of its map. -/
theorem toFunctors_app_vertex (a : (sectionsAt q G t : SSet.{u}) _⦋0⦌) :
    ((toFunctors q G t).app _ a).1 = homVertexEquiv K E (value q G t a) :=
  (Equiv.symm_apply_eq _).1 (homVertexEquiv_symm_toFunctors a)

variable {K' : SSet.{u}}

/-- The lift of a restricted edge, evaluated at a vertex, is the family over the image vertex. -/
theorem evalVertex_toFunctors_restrict (a : K' ⟶ K) (k : K' _⦋0⦌)
    (e : (sectionsAt q G t : SSet.{u}) _⦋1⦌) :
    (evalVertex E k).app _ ((toFunctors q (a ▷ T ≫ G) t).app _
        ((fibreMap (coCartesianSectionsRestrict q G a)
          (coCartesianSectionsRestrict_proj q G a) t).app _ e)).1 =
      (family q G t).app _ (K.σ 0 (a.app _ k), e) := by
  refine Eq.trans (b := (family q G t).app _
    (a.app _ (K'.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k), e)) rfl ?_
  refine congrArg (fun z => (family q G t).app _ (z, e)) ?_
  exact (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => a.app _ (K'.map φ.op k)) (Subsingleton.elim _ _)).trans
    (σ_naturality_apply a 0 k)

end sectionsAt

/-- A function is bijective when it corresponds, through an injection and a surjection to one
type, to a bijection. -/
theorem bijective_of_correspondence {α β γ δ : Type*} {f : α → β} (hf : f.Injective)
    {ψ : γ → β} (hψ : ψ.Surjective) {ev : γ → δ} (hev : ev.Bijective) {G : α → δ}
    (h : ∀ c, ∃ a, f a = ψ c ∧ G a = ev c) : G.Bijective := by
  have hc : ∀ a, ∃ c, f a = ψ c ∧ G a = ev c := fun a => by
    obtain ⟨c, hc⟩ := hψ (f a)
    obtain ⟨a', ha', hG⟩ := h c
    obtain rfl := hf (ha'.trans hc)
    exact ⟨c, hc.symm, hG⟩
  refine ⟨fun a a' e => ?_, fun d => ?_⟩
  · obtain ⟨c, h₁, h₂⟩ := hc a
    obtain ⟨c', h₁', h₂'⟩ := hc a'
    obtain rfl : c = c' := hev.1 (h₂.symm.trans (e.trans h₂'))
    exact hf (h₁.trans h₁'.symm)
  · obtain ⟨c, rfl⟩ := hev.2 d
    obtain ⟨a, -, ha⟩ := h c
    exact ⟨a, ha⟩

section Cartesian

open sectionsAt TwoCells

variable {S E Z : SSet.{max u v}} [Quasicategory S] [Quasicategory Z] {q : E ⟶ S}
  {C D : Type u} [Category.{v} C] [Category.{v} D] {F : C ⥤ D} {U : D ⥤ C}

omit [Quasicategory Z] in
/-- A morphism of sections over `C` that corresponds, through the Cartesian edge over a homotopy
`h`, to a morphism `r` over `D` has at `a₀` the composite `r` with `κ`. -/
theorem sectionsAt.homMk_evalAt_comp_eq [InnerFibration q]
    (g : nerve C ⊗ Z ⟶ S) (t : Z _⦋0⦌) (h : nerve C ⊗ Δ[1] ⟶ nerve C) {d : D}
    (X Y : (sectionsAt q g t : SSet.{max u v}) _⦋0⦌)
    (G : (sectionsAt q (nerveMap U ▷ Z ≫ g) t : SSet.{max u v}) _⦋0⦌)
    (b : nerve C ⊗ Δ[1] ⟶ E)
    (κ : Edge (X := (InfinityCat.fibre q
        ((base g t).app _ ((nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d))) : SSet.{max u v}))
      ((evalAt q g t ((nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d))).app _ Y)
      ((evalAt q (nerveMap U ▷ Z ≫ g) t (nerveEquiv.symm d)).app _ G))
    (σ : E _⦋2⦌) (T : (nerve C) _⦋2⦌) (ε : (nerve D) _⦋1⦌)
    (hσ : q.app _ σ = (base g t).app _ T)
    (hσ₂ : E.δ 2 σ = SSet.yonedaEquiv
      (lift (SSet.const ((nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d))) (𝟙 Δ[1]) ≫ b))
    (hσ₀ : E.δ 0 σ = (value q (nerveMap U ▷ Z ≫ g) t G).app _ ε) (hσ₁ : E.δ 1 σ = κ.edge.1)
    (hT₂ : (nerve C).δ 2 T = SSet.yonedaEquiv
      (lift (SSet.const ((nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d))) (𝟙 Δ[1]) ≫ h))
    (hT₀ : (nerve C).δ 0 T = (nerveMap U).app _ ε)
    (hT₁ : (nerve C).δ 1 T = (nerve C).σ 0 ((nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d)))
    (hε₁ : (nerve D).δ 1 ε =
      (nerveMap F).app (op ⦋0⦌) ((nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d)))
    (hε₀ : (nerve D).δ 0 ε = nerveEquiv.symm d) (e : Edge X Y)
    (r : Edge ((fibreMap (coCartesianSectionsRestrict q g (nerveMap U))
      (coCartesianSectionsRestrict_proj q g _) t).app _ X) G)
    (v w : ((ihom (nerve C)).obj E) _⦋2⦌)
    (hv : ((ihom (nerve C)).map q).app _ v =
      ((ihom (nerve C)).obj S).σ 0 (funSimplex (h ≫ base g t)))
    (hw : ((ihom (nerve C)).map q).app _ w =
      ((ihom (nerve C)).obj S).σ 1 (funSimplex (h ≫ base g t)))
    (hv₂ : ((ihom (nerve C)).obj E).δ 2 v = ((toFunctors q g t).app _ e.edge).1)
    (hv₀ : ((ihom (nerve C)).obj E).δ 0 v = funSimplex b)
    (hw₂ : ((ihom (nerve C)).obj E).δ 2 w = funSimplex (h ≫ value q g t X))
    (hw₀ : ((ihom (nerve C)).obj E).δ 0 w =
      ((toFunctors q (nerveMap F ▷ Z ≫ nerveMap U ▷ Z ≫ g) t).app _
        ((fibreMap (coCartesianSectionsRestrict q (nerveMap U ▷ Z ≫ g) (nerveMap F))
          (coCartesianSectionsRestrict_proj q _ _) t).app _ r.edge)).1)
    (hvw : ((ihom (nerve C)).obj E).δ 1 v = ((ihom (nerve C)).obj E).δ 1 w) :
    HomotopyCategory.homMk
        (e.map (evalAt q g t ((nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d)))).toTruncated ≫
          HomotopyCategory.homMk κ.toTruncated =
      HomotopyCategory.homMk
        (r.map (evalAt q (nerveMap U ▷ Z ≫ g) t (nerveEquiv.symm d))).toTruncated := by
  let a₀ := (nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d)
  let d₀' : (nerve D) _⦋0⦌ := nerveEquiv.symm d
  let g' := nerveMap U ▷ Z ≫ g
  let β := base g t
  let p := (ihom (nerve C)).map q
  let X' := (fibreMap (coCartesianSectionsRestrict q g (nerveMap U))
    (coCartesianSectionsRestrict_proj q g _) t).app _ X
  let ev := evalVertex E a₀
  let L := family q g' t
  have hLv : ∀ (A : (sectionsAt q g' t : SSet.{max u v}) _⦋0⦌) (x : (nerve D) _⦋1⦌),
      (value q g' t A).app _ x = L.app _ (x, (sectionsAt q g' t : SSet.{max u v}).σ 0 A) :=
    fun A x => congrArg (L.app _) (Prod.ext rfl (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ =>
      (sectionsAt q g' t : SSet.{max u v}).map φ.op A) (Subsingleton.elim _ _)))
  let ηC := SSet.yonedaEquiv (lift (SSet.const a₀) (𝟙 Δ[1]) ≫ h)
  have evp : ∀ (z : ((ihom (nerve C)).obj E) _⦋2⦌) (i : Fin 2),
      p.app _ z = ((ihom (nerve C)).obj S).σ i (funSimplex (h ≫ base g t)) →
        q.app _ (ev.app _ z) = β.app _ ((nerve C).σ i ηC) := fun z i hz => by
    refine ((congrArg (fun φ => φ.app _ z) (map_evalVertex q a₀)).symm.trans
      (congrArg ((evalVertex S a₀).app _) hz)).trans ?_
    exact (σ_naturality_apply (evalVertex S a₀) i (funSimplex (h ≫ base g t))).trans
      (σ_naturality_apply β i ηC).symm
  refine homMk_comp_eq_of_family β (nerveMap U) L (by exact family_comp)
    (e.map (evalAt q g t a₀)) κ (r.map (evalAt q g' t d₀')) (ev.app _ v) (ev.app _ w) σ
    ((value q g t X).app _ T) ηC T ε r.edge (evp v 0 hv) (evp w 1 hw) hσ
    (congrArg (fun φ => φ.app _ T) (value_comp X)) hT₂ hT₁ hT₀ ?_ ?_ ?_ hσ₁ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← δ_naturality_apply, hv₂]
    rfl
  · rw [← δ_naturality_apply, ← δ_naturality_apply, hvw]
  · rw [hσ₂, ← δ_naturality_apply, hv₀]
    rfl
  · rw [← δ_naturality_apply, ← δ_naturality_apply, hT₂, hw₂]
    rfl
  · rw [← δ_naturality_apply, hT₁, σ_naturality_apply]
    exact congrArg (E.σ 0) (evalAt_app_vertex a₀ X).symm
  · rw [← δ_naturality_apply, hw₀, hε₁]
    exact evalVertex_toFunctors_restrict (nerveMap F) a₀ r.edge
  · rw [hσ₀, hLv G ε]
    exact congrArg (fun z => L.app _ (ε, (sectionsAt q g' t : SSet.{max u v}).σ 0 z))
      r.tgt_eq.symm
  · rw [← δ_naturality_apply, hT₀]
    exact (hLv X' ε).trans (congrArg
      (fun z => L.app _ (ε, (sectionsAt q g' t : SSet.{max u v}).σ 0 z)) r.src_eq.symm)
  · rw [hε₀]
    exact evalAt_app_edge d₀' r.edge

/-- **Morphisms into a section with a Cartesian edge over the unit** are the morphisms of the
fibre at `U d₀`, by evaluation followed by `κ`. -/
theorem sectionsAt.bijective_map_evalAt_comp_of_cartesian (hq : IsCoCartesianFibration q)
    (adj : F ⊣ U) {d₀ : D} (hd : Limits.IsInitial d₀) (g : nerve C ⊗ Z ⟶ S) (t : Z _⦋0⦌)
    (X Y : (sectionsAt q g t : SSet.{max u v}) _⦋0⦌)
    (G : (sectionsAt q (nerveMap U ▷ Z ≫ g) t : SSet.{max u v}) _⦋0⦌)
    (b : nerve C ⊗ Δ[1] ⟶ E) (hb₀ : ι₀ ≫ b = value q g t Y)
    (hb₁ : ι₁ ≫ b = nerveMap F ≫ value q (nerveMap U ▷ Z ≫ g) t G)
    (hbq : b ≫ q = nerveHomotopy adj.unit ≫ base g t)
    (hb : ∀ a, IsCoCartesianEdge (opFunctor.map q)
      (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ b))))
    (κ : Edge (X := (InfinityCat.fibre q
        ((base g t).app _ ((nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d₀))) : SSet.{max u v}))
      ((evalAt q g t ((nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d₀))).app _ Y)
      ((evalAt q (nerveMap U ▷ Z ≫ g) t (nerveEquiv.symm d₀)).app _ G))
    (σ : E _⦋2⦌) (T : (nerve C) _⦋2⦌) (ε : (nerve D) _⦋1⦌)
    (hσ : q.app _ σ = (base g t).app _ T)
    (hσ₂ : E.δ 2 σ = SSet.yonedaEquiv
      (lift (SSet.const ((nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d₀))) (𝟙 Δ[1]) ≫ b))
    (hσ₀ : E.δ 0 σ = (value q (nerveMap U ▷ Z ≫ g) t G).app _ ε) (hσ₁ : E.δ 1 σ = κ.edge.1)
    (hT₂ : (nerve C).δ 2 T = SSet.yonedaEquiv
      (lift (SSet.const ((nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d₀))) (𝟙 Δ[1]) ≫
        nerveHomotopy adj.unit))
    (hT₀ : (nerve C).δ 0 T = (nerveMap U).app _ ε)
    (hT₁ : (nerve C).δ 1 T = (nerve C).σ 0 ((nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d₀)))
    (hε₁ : (nerve D).δ 1 ε = (nerveMap F).app (op ⦋0⦌) ((nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d₀)))
    (hε₀ : (nerve D).δ 0 ε = nerveEquiv.symm d₀) :
    Function.Bijective fun f : HomotopyCategory.mk (V := (truncation 2).obj
        (sectionsAt q g t : SSet.{max u v})) X ⟶ HomotopyCategory.mk Y =>
      (mapHomotopyCategory ((truncation 2).map
          (evalAt q g t ((nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d₀))))).map f ≫
        HomotopyCategory.homMk κ.toTruncated := by
  have := hq.1
  let a₀ := (nerveMap U).app (op ⦋0⦌) (nerveEquiv.symm d₀)
  let d₀' : (nerve D) _⦋0⦌ := nerveEquiv.symm d₀
  let h := nerveHomotopy adj.unit
  let β := base g t
  let g' := nerveMap U ▷ Z ≫ g
  let g'' := nerveMap F ▷ Z ≫ g'
  let p := (ihom (nerve C)).map q
  let X' := (fibreMap (coCartesianSectionsRestrict q g (nerveMap U))
    (coCartesianSectionsRestrict_proj q g _) t).app _ X
  let R := fibreMap (coCartesianSectionsRestrict q g' (nerveMap F))
    (coCartesianSectionsRestrict_proj q g' _) t
  let Tg := toFunctors q g t
  let Tg'' := toFunctors q g'' t
  have : Quasicategory (sectionsAt q g t : SSet.{max u v}) :=
    have := (hq.isCoCartesianFibration_familiesProj (g := g)).1
    quasicategory_fibre _ t
  have : Quasicategory (sectionsAt q g' t : SSet.{max u v}) :=
    have := (hq.isCoCartesianFibration_familiesProj (g := g')).1
    quasicategory_fibre _ t
  have : Quasicategory (sectionsAt q g'' t : SSet.{max u v}) :=
    have := (hq.isCoCartesianFibration_familiesProj (g := g'')).1
    quasicategory_fibre _ t
  have : Quasicategory (InfinityCat.fibre p (homVertexEquiv _ S β) : SSet.{max u v}) :=
    quasicategory_fibre _ _
  have : Quasicategory (InfinityCat.fibre p (homVertexEquiv _ S (base g'' t)) : SSet.{max u v}) :=
    quasicategory_fibre _ _
  have h₀ : ι₀ ≫ h ≫ β = β := by
    rw [ι₀_nerveHomotopy_assoc]
    rfl
  have h₁ : ι₁ ≫ h ≫ β = base g'' t := by
    rw [ι₁_nerveHomotopy_assoc]
    rfl
  have c₀ : ι₀ ≫ h ≫ value q g t X = value q g t X := by
    rw [ι₀_nerveHomotopy_assoc]
    rfl
  have c₁ : ι₁ ≫ h ≫ value q g t X = value q g'' t (R.app _ X') := by
    rw [ι₁_nerveHomotopy_assoc]
    rfl
  let η : Edge (homVertexEquiv _ S β) (homVertexEquiv _ S (base g'' t)) :=
    Edge.mk (funSimplex (h ≫ β)) (MapEdge.mapEdge (h ≫ β) h₀ h₁).src_eq
      (MapEdge.mapEdge (h ≫ β) h₀ h₁).tgt_eq
  let c : Edge (Tg.app _ X).1 (Tg''.app _ (R.app _ X')).1 :=
    Edge.mk (funSimplex (h ≫ value q g t X))
      ((MapEdge.mapEdge (h ≫ value q g t X) c₀ c₁).src_eq.trans (toFunctors_app_vertex X).symm)
      ((MapEdge.mapEdge (h ≫ value q g t X) c₀ c₁).tgt_eq.trans
        (toFunctors_app_vertex (R.app _ X')).symm)
  let bb : Edge (Tg.app _ Y).1 (Tg''.app _ (R.app _ G)).1 :=
    Edge.mk (funSimplex b)
      ((MapEdge.mapEdge b hb₀ hb₁).src_eq.trans (toFunctors_app_vertex Y).symm)
      ((MapEdge.mapEdge b hb₀ hb₁).tgt_eq.trans (toFunctors_app_vertex (R.app _ G)).symm)
  have hcp : p.app _ c.edge = η.edge := congrArg funSimplex
    ((Category.assoc _ _ _).trans (congrArg (h ≫ ·) (value_comp X)))
  have hbp : p.app _ bb.edge = η.edge := congrArg funSimplex hbq
  have hc : IsCoCartesianEdge p c.edge := isCoCartesianEdge_ihom_map hq.1 _ fun a =>
    isCoCartesianEdge_value X (h.app _ ((nerve C).σ 0 a, stdSimplex.objEquiv.symm (𝟙 _)))
  have hbc : IsCoCartesianEdge (opFunctor.map p) (opObjEquiv.symm bb.edge) :=
    isCoCartesianEdge_op_ihom_map SSet.JoyalHorn.innerFibration_op _ fun a => by
      refine cast (congrArg (fun z => IsCoCartesianEdge (opFunctor.map q) (opObjEquiv.symm z)) ?_)
        (hb a)
      exact congrArg (fun z => b.app _ (z, stdSimplex.objEquiv.symm (𝟙 _)))
        (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve C).map φ.op a) (Subsingleton.elim _ _))
  obtain ⟨Φ, hΦ⟩ := exists_equiv_fibre_hom_of_coCartesian_cartesian η c bb hc hbc hcp hbp
  have hT := bijective_map_toFunctors (q := q) (G := g) (t := t) X Y
  have hT'' := bijective_map_toFunctors (q := q) (G := g'') (t := t) (R.app _ X') (R.app _ G)
  have hR := bijective_map_fibreMap_restrict_of_adjunction hq adj g' t X' G
  have hev := sectionsAt.bijective_map_evalAt_of_isInitial hq hd g' t X' G
  have key : ∀ r : Edge X' G, ∃ e : Edge X Y,
      Φ (HomotopyCategory.homMk (e.map Tg).toTruncated) =
          HomotopyCategory.homMk ((r.map R).map Tg'').toTruncated ∧
        HomotopyCategory.homMk (e.map (evalAt q g t a₀)).toTruncated ≫
            HomotopyCategory.homMk κ.toTruncated =
          HomotopyCategory.homMk (r.map (evalAt q g' t d₀')).toTruncated := by
    intro r
    obtain ⟨m, v, w, hv₂, hv₀, hv, hw₂, hw₀, hw, hvw⟩ :=
      exists_triangles_of_cartesian η c bb hbc hcp hbp ((r.map R).map Tg'')
    obtain ⟨e₁, he₁⟩ := mem_range_toFunctors m.edge fun i => by
      obtain ⟨j, rfl⟩ : ∃ j, i = SimplexCategory.const ⦋0⦌ ⦋1⦌ j :=
        ⟨_, SimplexCategory.eq_const_of_zero i⟩
      fin_cases j
      · exact ⟨X, m.src_eq.symm.trans (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ =>
          (InfinityCat.fibre p _ : SSet.{max u v}).map θ.op m.edge)
            SimplexCategory.δ_one_eq_const)⟩
      · exact ⟨Y, m.tgt_eq.symm.trans (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ =>
          (InfinityCat.fibre p _ : SSet.{max u v}).map θ.op m.edge)
            SimplexCategory.δ_zero_eq_const)⟩
    have hinj : Function.Injective (Tg.app (op ⦋0⦌)) := (mono_iff_injective _).1 inferInstance
    let e : Edge X Y := Edge.mk e₁
      (hinj (by rw [δ_naturality_apply, he₁]; exact m.src_eq))
      (hinj (by rw [δ_naturality_apply, he₁]; exact m.tgt_eq))
    replace hv₂ := hv₂.trans (congrArg Subtype.val he₁.symm)
    refine ⟨e, hΦ _ _ (Edge.mk (((ihom _).obj E).δ 1 v) ?_ ?_)
      ⟨Edge.CompStruct.mk v hv₂ hv₀ rfl, hv⟩ ⟨Edge.CompStruct.mk w hw₂ hw₀ hvw.symm, hw⟩, ?_⟩
    · exact (δ_comp_δ_apply (S := (ihom (nerve C)).obj E) (i := (1 : Fin 2)) (j := (1 : Fin 2))
        le_rfl v).symm.trans ((congrArg _ hv₂).trans (congrArg Subtype.val (e.map Tg).src_eq))
    · exact (δ_comp_δ_apply (S := (ihom (nerve C)).obj E) (i := (0 : Fin 2)) (j := (0 : Fin 2))
        le_rfl v).trans ((congrArg _ hv₀).trans bb.tgt_eq)
    exact homMk_evalAt_comp_eq (F := F) (U := U) g t h X Y G b κ σ T ε hσ hσ₂ hσ₀ hσ₁ hT₂ hT₀ hT₁
      hε₁ hε₀ e r v w hv hw hv₂ hv₀ hw₂ hw₀ hvw
  refine bijective_of_correspondence hT.1 (Φ.symm.bijective.comp (hT''.comp hR)).2 hev fun c' => ?_
  obtain ⟨r, rfl⟩ := TwoCells.exists_homMk_eq (E := (sectionsAt q g' t : SSet.{max u v})) c'
  obtain ⟨e, he, he'⟩ := key r
  exact ⟨HomotopyCategory.homMk e.toTruncated,
    (mapHomotopyCategory_homMk _ e.toTruncated).trans ((Φ.eq_symm_apply.2 he).trans
      (congrArg Φ.symm ((congrArg _ (mapHomotopyCategory_homMk _ r.toTruncated)).trans
        (mapHomotopyCategory_homMk _ _)).symm)),
    ((congrArg (· ≫ _) (mapHomotopyCategory_homMk _ e.toTruncated)).trans he').trans
      (mapHomotopyCategory_homMk _ r.toTruncated).symm⟩

end Cartesian

end InfinityCat
