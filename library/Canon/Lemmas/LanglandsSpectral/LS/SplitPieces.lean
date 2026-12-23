import Canon.Lemmas.DerivedGeometry.Postnikov.SplitCorners
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitShape
import Canon.Lemmas.LanglandsSpectral.LS.ConnectedRelativeFibres
import Canon.Lemmas.LanglandsSpectral.LS.SplitTransport

/-!
# The pieces of the square of a split extension

On the square of `T ⊕ N[j]` with `T` as terminal vertex the piece at the apex is the projection of
`T ⊕ N[j]` and the piece at the end is, up to an isomorphism, that of `T ⊕ N[j + 1]`.  So the
relative fibres on the two pieces are connected where deformations are, and conversely deformations
are connected one degree up when those on the piece at the end are.

## Main definitions

* `LanglandsSpectral.splitClass`: the class of the projection to `T`.

## Main results

* `LanglandsSpectral.InjectiveOnShift.connected_pieceFibre_apex`
* `LanglandsSpectral.InjectiveOnShift.connected_pieceFibre_end`
* `LanglandsSpectral.InjectiveOnShift.of_connected_pieceFibre_end`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap)
open SSet (leftFibrations hoObj edgeClass)

namespace LanglandsSpectral

/-- The class of an edge between equal ends. -/
theorem edgeClass_ofEq {X : SSet.{u}} {a b a' b' : X _⦋0⦌} (e : SSet.Edge a b) (p : a = a')
    (q : b = b') :
    edgeClass (e.ofEq p q) =
      eqToHom (congrArg hoObj p.symm) ≫ edgeClass e ≫ eqToHom (congrArg hoObj q) := by
  subst p q
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Relative fibres at the end of an edge from a least vertex are nonempty when its class has a
section. -/
theorem nonempty_relFibre_of_section {B : SSet.{u}} [SSet.Quasicategory B] {W : Over B}
    (hW : leftFibrations W.hom) {K : SSet.{u}} (p : K ⟶ B) {m v : K _⦋0⦌} (e : SSet.Edge m v)
    (hm : SSet.leftAnodyne (SSet.const m : (Δ[0] : SSet.{u}) ⟶ K))
    {b₀ b : B _⦋0⦌} (h₀ : p.app _ m = b₀) (hv : p.app _ v = b) {a : hoObj b₀ ⟶ hoObj b}
    (ha : edgeClass (diagramEdge p e h₀ hv) = a) {s : hoObj b ⟶ hoObj b₀} (hs : s ≫ a = 𝟙 _)
    (x : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) b)) :
    Nonempty ((relFibre hv W x) _⦋0⦌) := by
  have := hW.kanComplex_mapOver p
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b₀
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b
  have := mapOver.fibration_evalTo hW hv
  refine nonempty_fibre_of_surjective _ x fun r => ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective r
  obtain ⟨x₀, hx₀⟩ := Transports.exists_right hW s y
  obtain ⟨t, ht⟩ :=
    (mapOver.isWeakEquivalence_evalTo hW h₀ hm).bijective_mapπ₀.2 (SSet.π₀.mk x₀)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective t
  rw [SSet.mapπ₀_mk] at ht
  refine ⟨SSet.π₀.mk z, ?_⟩
  rw [SSet.mapπ₀_mk]
  have hz : Transports a ((mapOver.evalTo W.hom h₀).app _ z)
      ((mapOver.evalTo W.hom hv).app _ z) := ha ▸ transports_evalTo p e h₀ hv z
  exact ((transports_id_iff hW).1 (hs ▸ hx₀.trans hW (hz.congr hW ht rfl))).symm

/-- Connected relative fibres at the end of an edge from a least vertex make transport along its
class injective. -/
theorem injective_transports_of_connected {B : SSet.{u}} [SSet.Quasicategory B] {W : Over B}
    (hW : leftFibrations W.hom) {K : SSet.{u}} (p : K ⟶ B) {m v : K _⦋0⦌} (e : SSet.Edge m v)
    (hm : SSet.leftAnodyne (SSet.const m : (Δ[0] : SSet.{u}) ⟶ K))
    {b₀ b : B _⦋0⦌} (h₀ : p.app _ m = b₀) (hv : p.app _ v = b) {a : hoObj b₀ ⟶ hoObj b}
    (ha : edgeClass (diagramEdge p e h₀ hv) = a)
    (hconn : ∀ x : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) b),
      Subsingleton (SSet.π₀ (relFibre hv W x))) :
    ∀ x x' y, Transports (W := W) a x y → Transports a x' y →
      SSet.π₀.mk x = SSet.π₀.mk x' := by
  intro x x' y h h'
  have := hW.kanComplex_mapOver p
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b₀
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b
  have := mapOver.fibration_evalTo hW hv
  have hw := mapOver.isWeakEquivalence_evalTo hW h₀ hm
  let E := mapOver.evalTo W.hom hv
  let w : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) b) := SSet.yonedaEquiv.symm y
  have key : ∀ x, Transports a x y → ∃ r : (pullback E w) _⦋0⦌,
      SSet.π₀.mk ((mapOver.evalTo W.hom h₀).app _ ((pullback.fst E w).app _ r)) =
        SSet.π₀.mk x := by
    intro x hx
    obtain ⟨t, ht⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk x)
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective t
    rw [SSet.mapπ₀_mk] at ht
    have hz : Transports a ((mapOver.evalTo W.hom h₀).app _ z) (E.app _ z) :=
      ha ▸ transports_evalTo p e h₀ hv z
    obtain ⟨d⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ ((hz.congr hW ht rfl).π₀_mk_eq hW hx)
    obtain ⟨c, hc₁, hc⟩ := FusionFieldTheory.exists_edge_lift E d.edge z d.src_eq.symm
    obtain ⟨r, hr⟩ := exists_fibre_point_of_eq E w ((mapOver p W.hom).δ 0 c) (by
      rw [SSet.δ_naturality_apply, hc, d.tgt_eq]
      exact (Equiv.apply_symm_apply SSet.yonedaEquiv y).symm)
    refine ⟨r, ?_⟩
    rw [hr, ← ht]
    exact ((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀ _)
      (SSet.π₀.sound (SSet.Edge.mk c hc₁ rfl)).symm)).trans (SSet.mapπ₀_mk _ _)
  obtain ⟨r, hr⟩ := key x h
  obtain ⟨r', hr'⟩ := key x' h'
  rw [← hr, ← hr']
  have e := congrArg (SSet.mapπ₀ (mapOver.evalTo W.hom h₀))
    (congrArg (SSet.mapπ₀ (pullback.fst E w)) ((hconn w).elim (SSet.π₀.mk r) (SSet.π₀.mk r')))
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e

variable {k : Type u} [CommRing k] [Algebra ℚ k] (T : Type u) [CommRing T] [Algebra k T]
  (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
  [IsScalarTower k T N]

omit [Algebra ℚ k] in
/-- The algebra `T` is discrete. -/
theorem ofAlgebra_connective :
    ∀ i < 0, (CommDGAlgCat.ofAlgebra k T).obj.deg i = ⊥ := fun _ hi =>
  (Submodule.eq_bot_iff _).2 fun _ ha => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi.ne ha

/-- The class of the projection of `T ⊕ N[j]` to `T`. -/
abbrev splitClass (j : ℤ) :
    hoObj (resolvedPoint (squareZeroShift k T N j)) ⟶
      hoObj (resolvedPoint (CommDGAlgCat.ofAlgebra k T)) :=
  resolvedClass (splitAugment k T N j)

omit [Algebra ℚ k] in
/-- The quotient by the module, followed by its identification with `T`, is the projection. -/
theorem commQuotientMap_quotientAugment (j : ℤ) :
    commQuotientMap (splitSquareZero k T N j).isDGIdeal_ann ≫ quotientAugment k T N j =
      splitAugment k T N j :=
  DerivedGeometry.hom_ext_apply fun _ => rfl

omit [Algebra ℚ k] in
/-- The projection of the base is that of the next extension. -/
theorem baseRetraction_quotientAugment (j : ℤ) :
    (splitSquareZero k T N j).baseRetraction ≫ quotientAugment k T N j =
      splitBaseMap k T N j ≫ splitAugment k T N (j + 1) := by
  refine DerivedGeometry.hom_ext_apply fun x => ?_
  obtain ⟨c, rfl⟩ := (splitSquareZero k T N j).toBase_surjective x
  exact ((add_zero _).trans rfl).symm

/-- The identification of the quotient with `T` has an invertible class. -/
theorem isIso_resolvedClass_quotientAugment (j : ℤ) :
    IsIso (resolvedClass (quotientAugment k T N j)) :=
  isIso_resolvedClass_of_bijective
    (fun i hi => splitSquareZero_quotient_discrete k T N j i hi.ne) (ofAlgebra_connective T) _
    (quotientAugment_bijective k T N j)

/-- The base map has an invertible class. -/
theorem isIso_resolvedClass_splitBaseMap (n : ℕ) :
    IsIso (resolvedClass (splitBaseMap k T N (n : ℤ))) :=
  isIso_resolvedClass_of_bijective (splitSquareZero_base_connective T N (Int.natCast_nonneg n))
    (squareZeroShift_connective k T N (Int.natCast_nonneg (n + 1))) _
    (splitBaseMap_bijective k T N n)

/-- The class of the projection has a section. -/
theorem exists_section_splitClass (j : ℤ) : ∃ s, s ≫ splitClass (k := k) T N j = 𝟙 _ := by
  have := isIso_resolvedClass_quotientAugment (k := k) T N j
  refine ⟨inv (resolvedClass (quotientAugment k T N j)) ≫ resolvedClass (splitSection k T N j), ?_⟩
  rw [splitClass, ← commQuotientMap_quotientAugment, Category.assoc, ← resolvedClass_comp,
    splitSection_commQuotientMap_assoc, IsIso.inv_hom_id]

variable {F : Over (animatedAlgebras k : SSet.{u + 1})}

/-- Connected deformations as injectivity of transport along the projection to `T`. -/
theorem InjectiveOnShift.injective_transports {j : ℤ} (h : InjectiveOnShift F j)
    (hF : leftFibrations F.hom) : ∀ x x' y, Transports (W := F) (splitClass T N j) x y →
      Transports (splitClass T N j) x' y → SSet.π₀.mk x = SSet.π₀.mk x' := by
  have := animatedAlgebras.quasicategory k
  have := isIso_resolvedClass_quotientAugment (k := k) T N j
  rw [splitClass, ← commQuotientMap_quotientAugment, resolvedClass_comp]
  exact injective_transports_comp hF (h T N) (injective_transports_of_isIso hF _)

/-- Injectivity of transport along the projection to `T` gives connected deformations. -/
theorem InjectiveOnShift.of_injective_transports {j : ℤ} (hF : leftFibrations F.hom)
    (h : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] x x' y,
      Transports (W := F) (splitClass T N j) x y → Transports (splitClass T N j) x' y →
        SSet.π₀.mk x = SSet.π₀.mk x') : InjectiveOnShift F j :=
  fun T _ _ N _ _ _ _ _ _ x x' y hx hx' => by
    have := animatedAlgebras.quasicategory k
    obtain ⟨w, hw⟩ := Transports.exists_right hF (resolvedClass (quotientAugment k T N j)) y
    have h₁ := hx.trans hF hw
    have h₂ := hx'.trans hF hw
    rw [← resolvedClass_comp, commQuotientMap_quotientAugment] at h₁ h₂
    exact h T N x x' w h₁ h₂

/-- The class of the edge from a corner to `T` inside a piece. -/
theorem edgeClass_pieceEdge (j : ℤ) {S : Set SquareOverShape} (l : WithInitial WalkingCospan)
    (hl : WithTerminal.of l ∈ S) (hs : splitShape.star ∈ S)
    {b₀ : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    (h₀ : ((objectSubcomplex.{u + 1} S).ι ≫ resolvedDiagram (splitSquareOver k T N j)).app _
      (objectVertex hl) = b₀) (hb : b₀ = resolvedPoint ((splitSquareOver k T N j).obj (.of l))) :
    edgeClass (diagramEdge ((objectSubcomplex.{u + 1} S).ι ≫
        resolvedDiagram (splitSquareOver k T N j))
      (objectEdge (WithTerminal.starTerminal.from (WithTerminal.of l)) hl hs) h₀
      (resolvedDiagram_splitSquareOver_star T N j)) =
      eqToHom (congrArg hoObj hb) ≫ resolvedClass (cornerAugment k T N j l) := by
  subst hb
  obtain ⟨p, q, h⟩ := exists_edgeClass_resolvedDiagram (splitSquareOver k T N j)
    (WithTerminal.starTerminal.from (WithTerminal.of l))
    ((objectEdge (WithTerminal.starTerminal.from (WithTerminal.of l)) hl hs).map
      (objectSubcomplex.{u + 1} S).ι) rfl
  have key : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {a a' b b' : C} (p' : a = a') (p : a' = a)
      (c : a ⟶ b) (q : b = b') (q' : b' = b),
      eqToHom p' ≫ (eqToHom p ≫ c ≫ eqToHom q) ≫ eqToHom q' = c := by
    intro C _ a a' b b' p' p c q q'
    subst p q
    simp
  refine (edgeClass_ofEq _ _ _).trans ((congrArg (fun c => eqToHom _ ≫ c ≫ eqToHom _) h).trans
    ((key _ p _ q _).trans (Category.id_comp _).symm))

/-- **Connected deformations make the piece at the apex connected.** -/
theorem InjectiveOnShift.connected_pieceFibre_apex {j : ℤ} (h : InjectiveOnShift F j)
    (hF : leftFibrations F.hom)
    (x : Δ[0] ⟶ algebraFibre F (CommDGAlgCat.ofAlgebra k T)) :
    Subsingleton (SSet.π₀ (splitShape.pieceFibre
        (resolvedDiagram_splitSquareOver_star T N j) splitShape.star_mem_A F x)) ∧
      Nonempty ((splitShape.pieceFibre
        (resolvedDiagram_splitSquareOver_star T N j) splitShape.star_mem_A F x) _⦋0⦌) := by
  have := animatedAlgebras.quasicategory k
  have := isThin_squareOverShape
  obtain ⟨s, hs⟩ := exists_section_splitClass (k := k) T N j
  refine connected_relFibre_of_split hF _
    (objectEdge (WithTerminal.starTerminal.from (WithTerminal.of WithInitial.star))
      splitShape.apex_mem_A splitShape.star_mem_A)
    (leftAnodyne_const_objectVertex _ fun i _ => splitShape.apex_le i)
    (resolvedDiagram_app _ _) (resolvedDiagram_splitSquareOver_star T N j) ?_ hs
    (h.injective_transports T N hF) x
  exact (edgeClass_pieceEdge T N j _ _ _ _ rfl).trans (Category.id_comp _)

/-- The piece at the end: its class, from that of the next extension. -/
theorem edgeClass_endEdge (n : ℕ) :
    edgeClass (diagramEdge ((objectSubcomplex.{u + 1} splitShape.E).ι ≫
        resolvedDiagram (splitSquareOver k T N (n : ℤ)))
      (objectEdge (WithTerminal.starTerminal.from
        (WithTerminal.of (WithInitial.of WalkingCospan.one))) splitShape.mid_mem_E
        splitShape.star_mem_E) (resolvedDiagram_app _ _)
      (resolvedDiagram_splitSquareOver_star T N (n : ℤ))) =
      resolvedClass (splitBaseMap k T N (n : ℤ)) ≫ splitClass T N ((n : ℤ) + 1) := by
  refine (edgeClass_pieceEdge T N _ (WithInitial.of WalkingCospan.one) _ _ _ rfl).trans
    ((Category.id_comp _).trans ?_)
  exact (congrArg resolvedClass (baseRetraction_quotientAugment T N (n : ℤ))).trans
    (resolvedClass_comp _ _)

/-- **Connected deformations one degree up make the piece at the end connected.** -/
theorem InjectiveOnShift.connected_pieceFibre_end {n : ℕ}
    (h : InjectiveOnShift F ((n : ℤ) + 1)) (hF : leftFibrations F.hom)
    (x : Δ[0] ⟶ algebraFibre F (CommDGAlgCat.ofAlgebra k T)) :
    Subsingleton (SSet.π₀ (splitShape.pieceFibre
        (resolvedDiagram_splitSquareOver_star T N (n : ℤ)) splitShape.star_mem_E F x)) ∧
      Nonempty ((splitShape.pieceFibre
        (resolvedDiagram_splitSquareOver_star T N (n : ℤ)) splitShape.star_mem_E F x) _⦋0⦌) := by
  have := animatedAlgebras.quasicategory k
  have := isThin_squareOverShape
  obtain ⟨s, hs⟩ := exists_section_splitClass (k := k) T N ((n : ℤ) + 1)
  have := isIso_resolvedClass_splitBaseMap (k := k) T N n
  have hsec : (s ≫ inv (resolvedClass (splitBaseMap k T N (n : ℤ)))) ≫
      resolvedClass (splitBaseMap k T N (n : ℤ)) ≫ splitClass T N ((n : ℤ) + 1) = 𝟙 _ := by
    rw [Category.assoc, IsIso.inv_hom_id_assoc, hs]
  have hb := injective_transports_of_isIso (W := F) hF
    (resolvedClass (splitBaseMap k T N (n : ℤ)))
  refine connected_relFibre_of_split hF _ _
    (leftAnodyne_const_objectVertex splitShape.mid_mem_E
      fun i hi => splitShape.mid_le i (splitShape.E_subset hi))
    _ _ (edgeClass_endEdge T N n) hsec
    (injective_transports_comp hF hb (h.injective_transports T N hF)) x

/-- **A connected piece at the end gives connected deformations one degree up.** -/
theorem InjectiveOnShift.of_connected_pieceFibre_end {n : ℕ} (hF : leftFibrations F.hom)
    (h : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]
      (x : Δ[0] ⟶ algebraFibre F (CommDGAlgCat.ofAlgebra k T)),
      Subsingleton (SSet.π₀ (splitShape.pieceFibre
        (resolvedDiagram_splitSquareOver_star T N (n : ℤ)) splitShape.star_mem_E F x))) :
    InjectiveOnShift F ((n : ℤ) + 1) := by
  refine .of_injective_transports hF fun T _ _ N _ _ _ _ _ _ => ?_
  have := animatedAlgebras.quasicategory k
  have := isThin_squareOverShape
  intro x x' y hx hx'
  have := isIso_resolvedClass_splitBaseMap (k := k) T N n
  let i := inv (resolvedClass (splitBaseMap k T N (n : ℤ)))
  obtain ⟨a, ha⟩ := Transports.exists_right hF i x
  obtain ⟨a', ha'⟩ := Transports.exists_right hF i x'
  have key := injective_transports_of_connected hF _ _
    (leftAnodyne_const_objectVertex splitShape.mid_mem_E
      fun l hl => splitShape.mid_le l (splitShape.E_subset hl))
    _ _ (edgeClass_endEdge T N n) (h T N) a a' y
    (ha.div' hF hx (IsIso.inv_hom_id_assoc (resolvedClass (splitBaseMap k T N (n : ℤ))) _))
    (ha'.div' hF hx' (IsIso.inv_hom_id_assoc (resolvedClass (splitBaseMap k T N (n : ℤ))) _))
  exact injective_transports_of_isIso hF i x x' a' (ha.congr hF rfl key) ha'

/-- The relative fibres on the square are nonempty: `T ⊕ N[j] → T` has a section. -/
theorem nonempty_relFibre_splitSquare (j : ℤ) (hF : leftFibrations F.hom)
    (x : Δ[0] ⟶ algebraFibre F (CommDGAlgCat.ofAlgebra k T)) :
    Nonempty ((relFibre (resolvedDiagram_splitSquareOver_star T N j) F x) _⦋0⦌) := by
  have := animatedAlgebras.quasicategory k
  have := isThin_squareOverShape
  obtain ⟨s, hs⟩ := exists_section_splitClass (k := k) T N j
  obtain ⟨z⟩ := nonempty_relFibre_of_section hF
    ((objectSubcomplex.{u + 1} splitShape.A).ι ≫ resolvedDiagram (splitSquareOver k T N j))
    (objectEdge (WithTerminal.starTerminal.from (WithTerminal.of WithInitial.star))
      splitShape.apex_mem_A splitShape.star_mem_A)
    (leftAnodyne_const_objectVertex _ fun i _ => splitShape.apex_le i)
    (resolvedDiagram_app _ _) (resolvedDiagram_splitSquareOver_star T N j)
    ((edgeClass_pieceEdge T N j _ _ _ _ rfl).trans (Category.id_comp _)) hs x
  obtain ⟨t, -⟩ := (splitShape.isWeakEquivalence_toPiece_A
    (resolvedDiagram_splitSquareOver_star T N j) x hF).bijective_mapπ₀.2 (SSet.π₀.mk z)
  exact ⟨(SSet.π₀.mk_surjective t).choose⟩

end LanglandsSpectral

end
