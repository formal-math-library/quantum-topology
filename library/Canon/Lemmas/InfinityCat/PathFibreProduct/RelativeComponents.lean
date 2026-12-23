import Canon.Lemmas.HigherCat.ConnectedLegsComponents
import Canon.Lemmas.HigherCat.SquareLoopsBasePoint
import Canon.Lemmas.InfinityCat.PathFibreProduct.RelativeFibre
import Canon.Lemmas.InfinityCat.RigidCospan

/-!
# Components of relative fibres of fibre products by paths

Over a point with constant path the relative fibre of a fibre product by paths is the homotopy
fibre product of the relative fibres of its factors.  So it is connected when those are and the
relative fibre of the target has connected loops, and in that case of connected loops its
components are compatible pairs.  On the end of a rigidified cospan, where the relative fibres of
the factors are connected, its components are the cokernel of the two maps of relative fibres at
the apex, when the classes at the apex of the target add as loops compose.

## Main results

* `InfinityCat.pathFibreProduct.subsingleton_π₀_relFibre`,
  `InfinityCat.pathFibreProduct.nonempty_relFibre`,
  `InfinityCat.pathFibreProduct.bijective_π₀_relFibre_legs`.
* `InfinityCat.CospanShape.subsingleton_π₀_loops_end`: loops at the end by components at the apex.
* `InfinityCat.CospanShape.exists_π₀_pieceFibre_pathFibreProduct_equiv_quotient`: the cokernel.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet (leftFibrations overFibreMap)
open scoped SSet.modelCategoryQuillen
open HigherCat (hoPullback hoVertex hoMap edgeHom pathClass π₀LoopClass loopAt)

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B S : SSet.{u}} {X U V : Over B} {f : X ⟶ V} {g : U ⟶ V} {p : S ⟶ B} {b : B _⦋0⦌}
  {v : S _⦋0⦌} (hv : p.app _ v = b)
  {x : Δ[0] ⟶ pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) b)}
  {x₁ : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) b)}
  {x₂ : Δ[0] ⟶ pullback U.hom (SSet.const (X := Δ[0]) b)}
  (hX : leftFibrations X.hom) (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)

section General

variable (hx₁ : x ≫ overFibreMap (fst f g) b = x₁) (hx₂ : x ≫ overFibreMap (snd f g) b = x₂)
  {y₁ y₂ : Δ[0] ⟶ pullback V.hom (SSet.const (X := Δ[0]) b)}
  (hy₁ : x₁ ≫ overFibreMap f b = y₁) (hy₂ : x₂ ≫ overFibreMap g b = y₂)

include hX hU hV hx₁ hx₂ hy₁ hy₂

/-- A point, from points of the factors over a connected relative fibre. -/
theorem nonempty_relFibre [Subsingleton (SSet.π₀ (relFibre hv V y₂))]
    (z₁ : (relFibre hv X x₁) _⦋0⦌) (z₂ : (relFibre hv U x₂) _⦋0⦌) :
    Nonempty ((relFibre hv (pathFibreProduct f g) x) _⦋0⦌) := by
  have := relFibre.kanComplex hv y₂ hV
  obtain ⟨τ, -, e, he, -⟩ :=
    exists_relFibreHoPullback_transport hv hx₁ hx₂ hX hU hV hy₁ hy₂
  obtain ⟨a⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ (Subsingleton.elim
    (SSet.π₀.mk ((relFibre.mapTo hv f hy₁ ≫ τ).app _ z₁))
    (SSet.π₀.mk ((relFibre.mapTo hv g hy₂).app _ z₂)))
  obtain ⟨w, -⟩ := HigherCat.exists_pathClass_eq (edgeHom a)
  obtain ⟨s, -⟩ := he.bijective_mapπ₀.2 (SSet.π₀.mk w)
  exact ⟨(SSet.π₀.mk_surjective s).choose⟩

/-- **Connected factors and connected loops give a connected relative fibre.** -/
theorem subsingleton_π₀_relFibre [Subsingleton (SSet.π₀ (relFibre hv X x₁))]
    [Subsingleton (SSet.π₀ (relFibre hv U x₂))]
    (h : ∀ z : Δ[0] ⟶ relFibre hv V y₂, Subsingleton (SSet.π₀ (hoPullback z z))) :
    Subsingleton (SSet.π₀ (relFibre hv (pathFibreProduct f g) x)) := by
  have := relFibre.kanComplex hv x₁ hX
  have := relFibre.kanComplex hv x₂ hU
  have := relFibre.kanComplex hv y₂ hV
  obtain ⟨τ, -, e, he, -⟩ :=
    exists_relFibreHoPullback_transport hv hx₁ hx₂ hX hU hV hy₁ hy₂
  have := HigherCat.subsingleton_π₀_hoPullback (relFibre.mapTo hv f hy₁ ≫ τ)
    (relFibre.mapTo hv g hy₂) fun z => h _
  exact he.bijective_mapπ₀.1.subsingleton

end General

variable {y : Δ[0] ⟶ pullback V.hom (SSet.const (X := Δ[0]) b)}
  (h₁ : x₁ ≫ overFibreMap f b = y) (h₂ : x₂ ≫ overFibreMap g b = y)
  (hx : x ≫ toFibreHoPullback f g b = hoPullback.lift (h₁.trans h₂.symm))

include hx

/-- The components over a point with constant path, with their projections. -/
theorem exists_equiv_π₀_relFibre :
    ∃ e : SSet.π₀ (relFibre hv (pathFibreProduct f g) x) ≃
        SSet.π₀ (hoPullback (relFibre.mapTo hv f h₁) (relFibre.mapTo hv g h₂)),
      (∀ s, SSet.mapπ₀ (hoPullback.fst _ _) (e s) =
        SSet.mapπ₀ (relFibre.mapTo hv (fst f g) (projections_of_constantPath h₁ h₂ hx).1) s) ∧
      ∀ s, SSet.mapπ₀ (hoPullback.snd _ _) (e s) =
        SSet.mapπ₀ (relFibre.mapTo hv (snd f g) (projections_of_constantPath h₁ h₂ hx).2.1) s := by
  obtain ⟨hx₁, hx₂, hp⟩ := projections_of_constantPath h₁ h₂ hx
  obtain ⟨e, he₁, he₂⟩ := exists_relFibreHoPullback_of_constantPath hv hx₁ hx₂ h₁ h₂ hp
  exact ⟨Equiv.ofBijective _ (HigherCat.isWeakEquivalence_of_isIso e.hom).bijective_mapπ₀,
    fun s => (SSet.mapπ₀_comp_apply e.hom _ s).symm.trans (by rw [he₁]),
    fun s => (SSet.mapπ₀_comp_apply e.hom _ s).symm.trans (by rw [he₂])⟩

include hX hU hV

/-- **Connected loops: the components are the compatible pairs.** -/
theorem bijective_π₀_relFibre_legs
    (h : ∀ z : Δ[0] ⟶ relFibre hv X x₁, Subsingleton (SSet.π₀ (hoPullback
      (z ≫ relFibre.mapTo hv f h₁) (z ≫ relFibre.mapTo hv f h₁)))) :
    (∀ s, SSet.mapπ₀ (relFibre.mapTo hv f h₁)
        (SSet.mapπ₀ (relFibre.mapTo hv (fst f g) (projections_of_constantPath h₁ h₂ hx).1) s) =
      SSet.mapπ₀ (relFibre.mapTo hv g h₂)
        (SSet.mapπ₀ (relFibre.mapTo hv (snd f g) (projections_of_constantPath h₁ h₂ hx).2.1) s)) ∧
    Function.Injective (fun s =>
      (SSet.mapπ₀ (relFibre.mapTo hv (fst f g) (projections_of_constantPath h₁ h₂ hx).1) s,
        SSet.mapπ₀ (relFibre.mapTo hv (snd f g) (projections_of_constantPath h₁ h₂ hx).2.1) s)) ∧
    ∀ s₁ s₂, SSet.mapπ₀ (relFibre.mapTo hv f h₁) s₁ = SSet.mapπ₀ (relFibre.mapTo hv g h₂) s₂ →
      ∃ s, SSet.mapπ₀ (relFibre.mapTo hv (fst f g) (projections_of_constantPath h₁ h₂ hx).1) s = s₁ ∧
        SSet.mapπ₀ (relFibre.mapTo hv (snd f g) (projections_of_constantPath h₁ h₂ hx).2.1) s = s₂ := by
  have := relFibre.kanComplex hv x₁ hX
  have := relFibre.kanComplex hv x₂ hU
  have := relFibre.kanComplex hv y hV
  obtain ⟨Φ, e₁, e₂⟩ := exists_equiv_π₀_relFibre hv h₁ h₂ hx
  have hL := HigherCat.bijective_π₀_hoPullback_legs (a := relFibre.mapTo hv f h₁)
    (b := relFibre.mapTo hv g h₂) h
  refine ⟨fun s => ?_, fun s t hst => Φ.injective (hL.1 (Subtype.ext ?_)), fun s₁ s₂ hs => ?_⟩
  · rw [← e₁, ← e₂]
    obtain ⟨q, hq⟩ := SSet.π₀.mk_surjective (Φ s)
    rw [← hq]
    exact SSet.π₀.sound (HigherCat.pathEdge _ _ q)
  · change (_, _) = (_, _)
    rw [e₁, e₁, e₂, e₂]
    exact hst
  · obtain ⟨t, ht⟩ := hL.2 ⟨(s₁, s₂), hs⟩
    obtain ⟨s, rfl⟩ := Φ.surjective t
    have ht' := congrArg Subtype.val ht
    exact ⟨s, (e₁ s).symm.trans (congrArg Prod.fst ht'), (e₂ s).symm.trans (congrArg Prod.snd ht')⟩

end InfinityCat.pathFibreProduct

namespace InfinityCat.CospanShape

variable {I : Type} [SmallCategory I] (c : CospanShape I) {B : SSet.{u}}
  {d : nerve (AsSmall.{u} I) ⟶ B} {b : B _⦋0⦌}
  (hb : d.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj c.star)) = b)

/-- The conditions on a left fibration under which the apex has the loops of the end. -/
structure HasLoopsAtEnd (F : Over B) : Prop where
  leftFibration : leftFibrations F.hom
  isLocal : c.toCospanLegs.IsLocal d F
  left : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
    (p := (objectSubcomplex.{u} c.P).ι ≫ d) (v := objectVertex c.star_mem.1) hb)
  right : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
    (p := (objectSubcomplex.{u} c.Q).ι ≫ d) (v := objectVertex c.star_mem.2) hb)

variable [Quiver.IsThin I] {F F' : Over B} {x : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) b)}
  {x' : Δ[0] ⟶ pullback F'.hom (SSet.const (X := Δ[0]) b)}

/-- The class of the loop at the end of a component at the apex. -/
def endLoopClass (hF : c.HasLoopsAtEnd hb F) (z : Δ[0] ⟶ relFibre hb F x)
    (s : SSet.π₀ (c.pieceFibre hb c.star_mem_A F x)) :
    hoVertex (SSet.yonedaEquiv (z ≫ c.toPiece hb x c.star_mem_E)) ⟶
      hoVertex (SSet.yonedaEquiv (z ≫ c.toPiece hb x c.star_mem_E)) :=
  π₀LoopClass _ _ (c.loopsEquiv hb x hF.leftFibration hF.isLocal hF.left hF.right z s)

/-- The classes of loops at the end are those of components at the apex. -/
theorem bijective_endLoopClass (hF : c.HasLoopsAtEnd hb F) (z : Δ[0] ⟶ relFibre hb F x) :
    Function.Bijective (c.endLoopClass hb hF z) :=
  have := relFibre.kanComplex (p := (objectSubcomplex.{u} c.E).ι ≫ d)
    (v := objectVertex c.star_mem_E) hb x hF.leftFibration
  (HigherCat.bijective_π₀LoopClass (z ≫ c.toPiece hb x c.star_mem_E)
    (z ≫ c.toPiece hb x c.star_mem_E)).comp (Equiv.bijective _)

/-- **One component at the apex and at the end: connected loops at the end.** -/
theorem subsingleton_π₀_loops_end (hF : c.HasLoopsAtEnd hb F) (z : Δ[0] ⟶ relFibre hb F x)
    [Subsingleton (SSet.π₀ (c.pieceFibre hb c.star_mem_A F x))]
    [Subsingleton (SSet.π₀ (c.pieceFibre hb c.star_mem_E F x))]
    (q : Δ[0] ⟶ c.pieceFibre hb c.star_mem_E F x) : Subsingleton (SSet.π₀ (hoPullback q q)) :=
  have := relFibre.kanComplex (p := (objectSubcomplex.{u} c.E).ι ≫ d)
    (v := objectVertex c.star_mem_E) hb x hF.leftFibration
  HigherCat.subsingleton_π₀_loops_congr (Subsingleton.elim _ _)
    (c.loopsEquiv hb x hF.leftFibration hF.isLocal hF.left hF.right z).symm.subsingleton

omit [Quiver.IsThin I] in
/-- Maps over a given image commute with restriction to parts, at a point. -/
theorem yonedaEquiv_toPiece_mapTo (φ : F ⟶ F') (h : x ≫ overFibreMap φ b = x') {S : Set I}
    (hS : c.star ∈ S) (z : Δ[0] ⟶ relFibre hb F x) :
    (relFibre.mapTo (p := (objectSubcomplex.{u} S).ι ≫ d) (v := objectVertex hS) hb φ h).app _
        (SSet.yonedaEquiv (z ≫ c.toPiece hb x hS)) =
      SSet.yonedaEquiv ((z ≫ relFibre.mapTo hb φ h) ≫ c.toPiece hb x' hS) := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc]
  exact congrArg (fun ψ => SSet.yonedaEquiv (z ≫ ψ))
    (relFibre.mapTo_restrict hb φ h (objectSubcomplex.{u} S).ι rfl rfl hb).symm

/-- **Classes of loops at the end are natural.** -/
theorem endLoopClass_mapTo (hF : c.HasLoopsAtEnd hb F) (hF' : c.HasLoopsAtEnd hb F') (φ : F ⟶ F')
    (h : x ≫ overFibreMap φ b = x') (z : Δ[0] ⟶ relFibre hb F x)
    (s : SSet.π₀ (c.pieceFibre hb c.star_mem_A F x)) :
    loopAt (c.yonedaEquiv_toPiece_mapTo hb φ h c.star_mem_E z)
        (c.yonedaEquiv_toPiece_mapTo hb φ h c.star_mem_E z)
        ((hoMap (relFibre.mapTo (p := (objectSubcomplex.{u} c.E).ι ≫ d)
          (v := objectVertex c.star_mem_E) hb φ h)).map (c.endLoopClass hb hF z s)) =
      c.endLoopClass hb hF' (z ≫ relFibre.mapTo hb φ h) (SSet.mapπ₀ (relFibre.mapTo
        (p := (objectSubcomplex.{u} c.A).ι ≫ d) (v := objectVertex c.star_mem_A) hb φ h) s) := by
  subst h
  have key : ∀ {M M' : SSet.{u}} (γ : M ⟶ M') (q : Δ[0] ⟶ M) (q' : Δ[0] ⟶ M')
      (h : q ≫ γ = 𝟙 Δ[0] ≫ q') (e : γ.app _ (SSet.yonedaEquiv q) = SSet.yonedaEquiv q')
      (t : SSet.π₀ (hoPullback q q)),
      π₀LoopClass q' q' (SSet.mapπ₀ (hoPullback.map (𝟙 _) (𝟙 _) γ h h) t) =
        loopAt e e ((hoMap γ).map (π₀LoopClass q q t)) := by
    intro M M' γ q q' h e t
    obtain rfl : q ≫ γ = q' := h.trans (Category.id_comp q')
    refine (HigherCat.π₀LoopClass_mapπ₀ γ t).trans ?_
    symm
    exact (Category.id_comp _).trans (Category.comp_id _)
  refine ((congrArg (π₀LoopClass _ _) (c.loopsEquiv_map hb x hF.leftFibration hF.isLocal hF.left
    hF.right hF'.leftFibration hF'.isLocal hF'.left hF'.right φ z s
    (by
      simp only [Category.assoc, Category.id_comp]
      exact congrArg (z ≫ ·) (relFibre.map_restrict hb x φ _ rfl rfl hb).symm))).trans
    (key _ _ _ _ _ _)).symm

/-- **Change of the point**: classes of loops at the end are conjugate by the image of a path. -/
theorem endLoopClass_comp_edge (hF : c.HasLoopsAtEnd hb F) {z z' : Δ[0] ⟶ relFibre hb F x}
    (D : SSet.Edge (SSet.yonedaEquiv z) (SSet.yonedaEquiv z'))
    (s : SSet.π₀ (c.pieceFibre hb c.star_mem_A F x)) :
    c.endLoopClass hb hF z s ≫ edgeHom ((D.map (c.toPiece hb x c.star_mem_E)).ofEq
        (SSet.yonedaEquiv_comp _ _).symm (SSet.yonedaEquiv_comp _ _).symm) =
      edgeHom ((D.map (c.toPiece hb x c.star_mem_E)).ofEq
          (SSet.yonedaEquiv_comp _ _).symm (SSet.yonedaEquiv_comp _ _).symm) ≫
        c.endLoopClass hb hF z' s := by
  have : SSet.KanComplex (c.pieceFibre hb c.star_mem.1 F x) :=
    relFibre.kanComplex _ x hF.leftFibration
  have : SSet.KanComplex (c.pieceFibre hb c.star_mem.2 F x) :=
    relFibre.kanComplex _ x hF.leftFibration
  have : SSet.KanComplex (c.pieceFibre hb c.star_mem_E F x) :=
    relFibre.kanComplex _ x hF.leftFibration
  obtain ⟨m, rfl⟩ := (c.isWeakEquivalence_toPiece_A hb x hF.leftFibration).bijective_mapπ₀.2 s
  rw [endLoopClass, endLoopClass, loopsEquiv_toPiece, loopsEquiv_toPiece]
  have key : ∀ {A L R M : SSet.{u}} [SSet.KanComplex L] [SSet.KanComplex R] [SSet.KanComplex M]
      {a : A ⟶ L} {a' : A ⟶ R} {f : L ⟶ M} {f' : R ⟶ M} (w : a ≫ f = a' ≫ f')
      (hw : HigherCat.IsWeakEquivalence (hoPullback.lift w))
      (hL : HigherCat.IsWeakEquivalence (toUnit L)) (hR : HigherCat.IsWeakEquivalence (toUnit R))
      {r : A ⟶ M} (hr : a ≫ f = r) (z z' : Δ[0] ⟶ A)
      (D : SSet.Edge (SSet.yonedaEquiv z) (SSet.yonedaEquiv z')) (t : SSet.π₀ A),
      π₀LoopClass _ _ (HigherCat.squareLoopsEquiv w hw hL hR z (q := z ≫ r)
          (congrArg (z ≫ ·) hr) t) ≫
          edgeHom ((D.map r).ofEq (SSet.yonedaEquiv_comp _ _).symm
            (SSet.yonedaEquiv_comp _ _).symm) =
        edgeHom ((D.map r).ofEq (SSet.yonedaEquiv_comp _ _).symm
            (SSet.yonedaEquiv_comp _ _).symm) ≫
          π₀LoopClass _ _ (HigherCat.squareLoopsEquiv w hw hL hR z' (q := z' ≫ r)
            (congrArg (z' ≫ ·) hr) t) := by
    intro A L R M _ _ _ a a' f f' w hw hL hR r hr z z' D t
    subst hr
    exact HigherCat.π₀LoopClass_squareLoopsEquiv_comp w hw hL hR z z' D t
  exact key _ _ _ _ (c.toPiece_pieceIncl hb x c.star_mem_E _) z z' D m

section Quotient

variable {X U V : Over B} {f : X ⟶ V} {g : U ⟶ V}
  {w : Δ[0] ⟶ pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) b)}
  {x₁ : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) b)}
  {x₂ : Δ[0] ⟶ pullback U.hom (SSet.const (X := Δ[0]) b)}
  {y : Δ[0] ⟶ pullback V.hom (SSet.const (X := Δ[0]) b)}
  (h₁ : x₁ ≫ overFibreMap f b = y) (h₂ : x₂ ≫ overFibreMap g b = y)
  (hw : w ≫ pathFibreProduct.toFibreHoPullback f g b = hoPullback.lift (h₁.trans h₂.symm))
  (hX : c.HasLoopsAtEnd hb X) (hU : c.HasLoopsAtEnd hb U) (hV : c.HasLoopsAtEnd hb V)
  (z₁ : Δ[0] ⟶ relFibre hb X x₁) (z₂ : Δ[0] ⟶ relFibre hb U x₂)
  (hz : SSet.π₀.mk (SSet.yonedaEquiv (z₁ ≫ relFibre.mapTo hb f h₁)) =
    SSet.π₀.mk (SSet.yonedaEquiv (z₂ ≫ relFibre.mapTo hb g h₂)))
  {G : Type v} [AddCommGroup G] (φ : SSet.π₀ (c.pieceFibre hb c.star_mem_A V y) → G)
  (hφ : Function.Bijective φ)
  (hadd : ∀ s t u, c.endLoopClass hb hV (z₁ ≫ relFibre.mapTo hb f h₁) s ≫
      c.endLoopClass hb hV (z₁ ≫ relFibre.mapTo hb f h₁) t =
    c.endLoopClass hb hV (z₁ ≫ relFibre.mapTo hb f h₁) u → φ u = φ s + φ t)
  (SA SB : AddSubgroup G)
  (hSA : ∀ a, a ∈ SA ↔ ∃ s, φ (SSet.mapπ₀ (relFibre.mapTo (p := (objectSubcomplex.{u} c.A).ι ≫ d)
    (v := objectVertex c.star_mem_A) hb f h₁) s) = a)
  (hSB : ∀ a, a ∈ SB ↔ ∃ s, φ (SSet.mapπ₀ (relFibre.mapTo (p := (objectSubcomplex.{u} c.A).ι ≫ d)
    (v := objectVertex c.star_mem_A) hb g h₂) s) = a)

include hw hX hU hV hz hφ hadd hSA hSB

/-- **Connected factors: the components at the end are the cokernel of the classes at the
apex.** -/
theorem exists_π₀_pieceFibre_pathFibreProduct_equiv_quotient
    [Subsingleton (SSet.π₀ (c.pieceFibre hb c.star_mem_E X x₁))]
    [Subsingleton (SSet.π₀ (c.pieceFibre hb c.star_mem_E U x₂))] :
    Nonempty (SSet.π₀ (c.pieceFibre hb c.star_mem_E (pathFibreProduct f g) w) ≃ G ⧸ (SA ⊔ SB)) := by
  have : SSet.KanComplex (c.pieceFibre hb c.star_mem_E X x₁) :=
    relFibre.kanComplex _ x₁ hX.leftFibration
  have : SSet.KanComplex (c.pieceFibre hb c.star_mem_E U x₂) :=
    relFibre.kanComplex _ x₂ hU.leftFibration
  have : SSet.KanComplex (c.pieceFibre hb c.star_mem_E V y) :=
    relFibre.kanComplex _ y hV.leftFibration
  have := relFibre.kanComplex hb y hV.leftFibration
  obtain ⟨D⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ hz.symm
  let e₁ := c.yonedaEquiv_toPiece_mapTo hb f h₁ c.star_mem_E z₁
  let e₂ := c.yonedaEquiv_toPiece_mapTo hb g h₂ c.star_mem_E z₂
  let m := loopAt e₂.symm e₁.symm (edgeHom ((D.map (c.toPiece hb y c.star_mem_E)).ofEq
    (SSet.yonedaEquiv_comp _ _).symm (SSet.yonedaEquiv_comp _ _).symm))
  let Φ := fun s => loopAt e₁.symm e₁.symm (c.endLoopClass hb hV (z₁ ≫ relFibre.mapTo hb f h₁) s)
  have hΦ : Function.Bijective Φ :=
    (HigherCat.bijective_loopAt e₁.symm e₁.symm).comp (c.bijective_endLoopClass hb hV _)
  let θ := φ ∘ (Equiv.ofBijective Φ hΦ).symm
  have hθΦ : ∀ s, θ (Φ s) = φ s := fun s =>
    congrArg φ ((Equiv.ofBijective Φ hΦ).symm_apply_apply s)
  have back : ∀ {M : SSet.{u}} {p q p' q' : M _⦋0⦌} (hp : p = p') (hq : q = q')
      (l : hoVertex p ⟶ hoVertex q), loopAt hp.symm hq.symm (loopAt hp hq l) = l := by
    intro M p q p' q' hp hq l
    subst hp hq
    simp [loopAt]
  have hadd' : ∀ l n, θ (l ≫ n) = θ l + θ n := by
    intro l n
    obtain ⟨s, rfl⟩ := hΦ.2 l
    obtain ⟨t, rfl⟩ := hΦ.2 n
    obtain ⟨u, hu⟩ := hΦ.2 (Φ s ≫ Φ t)
    rw [← hu, hθΦ, hθΦ, hθΦ]
    exact hadd s t u ((HigherCat.bijective_loopAt e₁.symm e₁.symm).1
      ((HigherCat.loopAt_comp e₁.symm e₁.symm e₁.symm _ _).trans hu.symm))
  have hA : ∀ s, HigherCat.imageHom (relFibre.mapTo (p := (objectSubcomplex.{u} c.E).ι ≫ d)
      (v := objectVertex c.star_mem_E) hb f h₁) (c.endLoopClass hb hX z₁ s) =
      Φ (SSet.mapπ₀ (relFibre.mapTo (p := (objectSubcomplex.{u} c.A).ι ≫ d)
        (v := objectVertex c.star_mem_A) hb f h₁) s) := fun s =>
    (back e₁ e₁ _).symm.trans
      (congrArg (loopAt e₁.symm e₁.symm) (c.endLoopClass_mapTo hb hX hV f h₁ z₁ s))
  have hB : ∀ s, HigherCat.imageHom (relFibre.mapTo (p := (objectSubcomplex.{u} c.E).ι ≫ d)
        (v := objectVertex c.star_mem_E) hb g h₂) (c.endLoopClass hb hU z₂ s) ≫ m =
      m ≫ Φ (SSet.mapπ₀ (relFibre.mapTo (p := (objectSubcomplex.{u} c.A).ι ≫ d)
        (v := objectVertex c.star_mem_A) hb g h₂) s) := fun s => by
    refine (congrArg (· ≫ m) ((back e₂ e₂ _).symm.trans
      (congrArg (loopAt e₂.symm e₂.symm) (c.endLoopClass_mapTo hb hU hV g h₂ z₂ s)))).trans ?_
    exact (HigherCat.loopAt_comp _ _ _ _ _).symm.trans
      ((congrArg (loopAt e₂.symm e₁.symm) (c.endLoopClass_comp_edge hb hV D _)).trans
        (HigherCat.loopAt_comp _ _ _ _ _))
  obtain ⟨E, -⟩ := HigherCat.exists_π₀_hoPullback_equiv_quotient m θ
    (hφ.comp (Equiv.bijective _)) hadd' SA SB
    (fun a => (hSA a).trans
      ⟨fun ⟨s, hs⟩ => ⟨_, (congrArg θ (hA s)).trans ((hθΦ _).trans hs)⟩, fun ⟨α, hα⟩ => by
        obtain ⟨s, rfl⟩ := (c.bijective_endLoopClass hb hX z₁).2 α
        exact ⟨s, ((congrArg θ (hA s)).trans (hθΦ _)).symm.trans hα⟩⟩)
    (fun a => (hSB a).trans
      ⟨fun ⟨s, hs⟩ => ⟨_, _, hB s, (hθΦ _).trans hs⟩, fun ⟨β, l, hl, hla⟩ => by
        obtain ⟨s, rfl⟩ := (c.bijective_endLoopClass hb hU z₂).2 β
        have := HigherCat.isIso_of_kanComplex m
        obtain rfl := (cancel_epi m).1 (hl.symm.trans (hB s))
        exact ⟨s, (hθΦ _).symm.trans hla⟩⟩)
  obtain ⟨e, -⟩ := pathFibreProduct.exists_equiv_π₀_relFibre _ h₁ h₂ hw
  exact ⟨e.trans E⟩

end Quotient

end InfinityCat.CospanShape

end
