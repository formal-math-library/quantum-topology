import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# CoCartesian edges relative to a full subcategory

Let `p : X ⟶ N(D)` be a map from a quasicategory and `P` a set of objects of `X`.  An edge
between objects of `P` can be coCartesian for `p` restricted to `P` without being coCartesian
for `p`; it is coCartesian for `p` as soon as `p` itself has a coCartesian edge over the same
arrow, with the same source and with target in `P`, for such edges are unique up to an
invertible edge.

## Main results

* `InfinityCat.isCoCartesianEdge_app_ι_of_lift`: the criterion above.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

variable {X : SSet.{u}} {D : Type u} [Category.{0} D] {p : X ⟶ nerve D} {P : Set (X _⦋0⦌)}

/-- A degenerate edge of a nerve is the arrow of an equality. -/
theorem homEquiv_eq_eqToHom_of_degenerate {x y : (nerve D) _⦋0⦌} (e : Edge x y) (h : x = y)
    (he : e.edge = (nerve D).σ 0 x) : nerve.homEquiv e = eqToHom (congrArg nerveEquiv h) := by
  subst h
  obtain rfl : e = Edge.id x := Edge.ext he
  exact nerve.homEquiv_id x

/-- An edge of a nerve whose arrow is that of an equality is degenerate. -/
theorem edge_eq_σ_of_homEquiv_eq_eqToHom {x y : (nerve D) _⦋0⦌} (e : Edge x y) (h : x = y)
    (he : nerve.homEquiv e = eqToHom (congrArg nerveEquiv h)) : e.edge = (nerve D).σ 0 x := by
  subst h
  exact congrArg Edge.edge (nerve.homEquiv.injective (he.trans (nerve.homEquiv_id x).symm))

/-- The same edge of a nerve read between equal vertices has the same arrow up to the equalities. -/
theorem homEquiv_eqToHom_square {x x' y y' : (nerve D) _⦋0⦌} (e : Edge x y) (e' : Edge x' y')
    (h₀ : x = x') (h : y = y') (he : e.edge = e'.edge) :
    nerve.homEquiv e ≫ eqToHom (congrArg nerveEquiv h) =
      eqToHom (congrArg nerveEquiv h₀) ≫ nerve.homEquiv e' := by
  subst h₀ h
  rw [Edge.ext he]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The restriction of a map to the nerve of a category to a full subcategory of a quasicategory
is an inner fibration. -/
theorem innerFibration_fullSubcomplex_ι_comp [Quasicategory X] :
    InnerFibration ((fullSubcomplex X P).ι ≫ p) :=
  innerFibration_of_quasicategory_nerve _

/-- A coCartesian edge for the restriction of `p` to the objects in `P` is coCartesian for `p` as
soon as some `p`-coCartesian edge over the same arrow with the same source has its target in
`P`. -/
theorem isCoCartesianEdge_app_ι_of_lift [Quasicategory X]
    {e : (fullSubcomplex X P : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge ((fullSubcomplex X P).ι ≫ p) e) {e₀ : X _⦋1⦌}
    (hsrc : X.δ 1 e₀ = X.δ 1 e.1) (hp : p.app _ e₀ = p.app _ e.1) (h₀ : IsCoCartesianEdge p e₀)
    (hmem : X.δ 0 e₀ ∈ P) : IsCoCartesianEdge p e.1 := by
  have := innerFibration_fullSubcomplex_ι_comp (p := p) (P := P)
  have hG : e₀ ∈ (fullSubcomplex X P).obj (op ⦋1⦌) := mem_fullSubcomplex_of_edge (Edge.mk' e₀)
    (hsrc.symm ▸ (vertex_mem_fullSubcomplex_iff _).1 ((fullSubcomplex X P : SSet.{u}).δ 1 e).2)
    hmem
  let e' : (fullSubcomplex X P : SSet.{u}) _⦋1⦌ := ⟨e₀, hG⟩
  have he' : IsCoCartesianEdge ((fullSubcomplex X P).ι ≫ p) e' :=
    isCoCartesianEdge_fullSubcomplex_ι_comp p P e' h₀
  obtain ⟨σ, h₂, h₁, hσ⟩ := he'.exists_two_simplex e (Subtype.ext hsrc.symm)
    ((nerve D).σ 1 (p.app _ e₀)) (δ_comp_σ_succ_apply (i := 1) (p.app _ e₀))
    ((δ_comp_σ_self_apply (i := 1) (p.app _ e₀)).trans hp)
  refine (congrArg (IsCoCartesianEdge p) (congrArg Subtype.val h₁)).mp ?_
  refine IsCoCartesianEdge.long_of_triangle (innerFibration_of_quasicategory_nerve p) σ.1
    ((congrArg (IsCoCartesianEdge p) (congrArg Subtype.val h₂)).mpr h₀) ?_
  -- the comparison between the targets is invertible
  let a := (fullSubcomplex X P : SSet.{u}).δ 1 e
  let b := (fullSubcomplex X P : SSet.{u}).δ 0 e'
  let b' := (fullSubcomplex X P : SSet.{u}).δ 0 e
  let r : Edge b b' := Edge.mk ((fullSubcomplex X P : SSet.{u}).δ 0 σ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
      (congrArg _ h₂))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans (congrArg _ h₁))
  let f : Edge a b := Edge.mk e' (Subtype.ext hsrc) rfl
  let g : Edge a b' := Edge.mk' e
  have st : Edge.CompStruct f r g := Edge.CompStruct.mk σ h₂ rfl h₁
  have hb : ((fullSubcomplex X P).ι ≫ p).app _ b' = ((fullSubcomplex X P).ι ≫ p).app _ b := by
    change p.app _ (X.δ 0 e.1) = p.app _ (X.δ 0 e₀)
    rw [δ_naturality_apply, δ_naturality_apply, hp]
  have hr : r.edge.1 = X.δ 0 σ.1 := rfl
  have key := IsCoCartesianEdge.isInvertibleEdge_of_square (e := f) he' (e' := g) he
    (l := Edge.id a) (r := r) rfl hb ?_ ?_ ?_ ⟨(Edge.InvStruct.invStructId a).ofEq rfl⟩
  · obtain ⟨I⟩ := key
    exact isCoCartesianEdge_of_isInvertibleEdge (innerFibration_of_quasicategory_nerve p)
      (r.map (fullSubcomplex X P).ι) ⟨I.map _⟩
  · exact arrowBelow_id a
  · refine homEquiv_eq_eqToHom_of_degenerate _ hb.symm ?_
    change p.app _ (X.δ 0 σ.1) = (nerve D).σ 0 (p.app _ (X.δ 0 e₀))
    rw [δ_naturality_apply, show p.app _ σ.1 = (nerve D).σ 1 (p.app _ e₀) from hσ,
      δ_naturality_apply]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _
  · refine ((TwoCells.nonempty_compStruct_iff f r g).1 ⟨st⟩).trans ?_
    exact ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.id_comp _)).symm

end InfinityCat
