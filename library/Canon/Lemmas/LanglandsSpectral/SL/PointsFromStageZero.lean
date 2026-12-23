import Canon.Lemmas.DerivedGeometry.Postnikov.BaseLocality
import Canon.Lemmas.InfinityCat.CospanLifts
import Canon.Lemmas.InfinityCat.LocalSectionExtension
import Canon.Lemmas.LanglandsSpectral.ICN.PointsOverStageZero

/-!
# Points over the stage zero come from points over the algebra

Let a left fibration over animated algebras be Postnikov local, with deformations along the split
extensions `T ⊕ N[n]`, `n ≥ 2`, connected.  Every point over the base of a Postnikov square then
comes from its discrete corner, so compatible points climb the tower and extend to its limit.

## Main results

* `LanglandsSpectral.exists_transports_of_section`: points over the apex from sections on a shape.
* `LanglandsSpectral.exists_transports_postnikovMap_zero`: points over the stage zero lift.
-/

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap exists_commQuotientMap_eq)
open SSet (leftFibrations hoObj edgeClass cospanVertex)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {B : SSet.{u}} [SSet.Quasicategory B] {W : Over B}

/-- **A section on a shape gives a point over the apex** of a cone along which the fibration and
the base are local. -/
theorem exists_transports_of_section (hW : leftFibrations W.hom) {J T : SSet.{u}} (d : T ⟶ B)
    (g : J ⟶ T) (hg : SSet.IsLocalAlong (Over.homMk g : Over.mk (g ≫ d) ⟶ Over.mk d) W)
    (hg₀ : SSet.IsLocalAlong (Over.homMk g : Over.mk (g ≫ d) ⟶ Over.mk d) (Over.mk (𝟙 B)))
    (τ : J ⟶ W.left) (hτ : τ ≫ W.hom = g ≫ d) {t : T _⦋0⦌} (l : J _⦋0⦌)
    (a : SSet.Edge t (g.app _ l))
    (y : (pullback W.hom (SSet.const (X := Δ[0]) ((g ≫ d).app _ l))) _⦋0⦌)
    (hy : (pullback.fst _ _ : _ ⟶ W.left).app _ y = τ.app _ l) :
    ∃ x : (pullback W.hom (SSet.const (X := Δ[0]) (d.app _ t))) _⦋0⦌,
      Transports (edgeClass (a.map d)) x y := by
  have : SSet.Quasicategory (Over.mk (𝟙 B)).left := inferInstanceAs (SSet.Quasicategory B)
  obtain ⟨τ', hτ', hε⟩ := SSet.IsLocalAlong.exists_lift_extension (W := Over.mk (𝟙 B)) (V := W)
    (MorphismProperty.id_mem SSet.leftHornInclusions.{u}.rlp _ :
      leftFibrations (Over.mk (𝟙 B)).hom) hW (Over.homMk W.hom (Category.comp_id _)) hW hg₀ hg
    (Over.homMk d (Category.comp_id _) : Over.mk d ⟶ Over.mk (𝟙 B)) τ hτ
  have hv : ∀ v : T _⦋0⦌, W.hom.app _ (τ'.app _ v) = d.app _ v := fun v =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hτ' (op ⦋0⦌)) v
  obtain ⟨x, hx⟩ := exists_fibre_point (W := W) _ (hv t)
  obtain ⟨z, hz⟩ := exists_fibre_point (W := W) (u := (g ≫ d).app _ l) _ (hv (g.app _ l))
  have h₁ : Transports (W := W) (edgeClass (a.map d)) x z :=
    Transports.of_edge (a.map d) ((a.map τ').ofEq hx.symm hz.symm)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hτ' (op ⦋1⦌)) a.edge)
  obtain ⟨ε, hε'⟩ := hε l
  have h₂ : Transports (W := W) (𝟙 (hoObj ((g ≫ d).app _ l))) z y := by
    have h := Transports.of_edge (W := W) (x := z) (y := y) (SSet.Edge.id ((g ≫ d).app _ l))
      (ε.ofEq hz.symm hy.symm) hε'
    rwa [show edgeClass (SSet.Edge.id ((g ≫ d).app _ l)) = 𝟙 _ from
      HomotopyCategory.homMk_id _] at h
  exact ⟨x, (congrArg (fun c => Transports (W := W) c x y)
    (Category.comp_id (edgeClass (a.map d)))).mp (h₁.trans hW h₂)⟩

/-- Transports reaching every point compose. -/
theorem exists_transports_comp (hW : leftFibrations W.hom) {u v w : B _⦋0⦌}
    {a : hoObj u ⟶ hoObj v} {b : hoObj v ⟶ hoObj w} {c : hoObj u ⟶ hoObj w} (h : a ≫ b = c)
    (ha : ∀ y, ∃ x, Transports (W := W) a x y) (hb : ∀ z, ∃ y, Transports (W := W) b y z)
    (z : (pullback W.hom (SSet.const (X := Δ[0]) w)) _⦋0⦌) :
    ∃ x, Transports (W := W) c x z := by
  obtain ⟨y, hy⟩ := hb z
  obtain ⟨x, hx⟩ := ha y
  exact ⟨x, h ▸ hx.trans hW hy⟩

/-- Transport along an invertible class reaches every point. -/
theorem exists_transports_of_isIso (hW : leftFibrations W.hom) {u v : B _⦋0⦌}
    (a : hoObj u ⟶ hoObj v) [IsIso a] (y : (pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌) :
    ∃ x, Transports (W := W) a x y :=
  Transports.exists_left (W := W) hW (IsIso.inv_hom_id a) y

/-- **The leg to one foot of a cospan reaches every point** when the leg from the other does. -/
theorem exists_transports_cospanApex (hW : leftFibrations W.hom) {T : SSet.{u}} (d : T ⟶ B)
    (i : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ T)
    (hi : SSet.IsLocalAlong (Over.homMk i : Over.mk (i ≫ d) ⟶ Over.mk d) W)
    (hi₀ : SSet.IsLocalAlong (Over.homMk i : Over.mk (i ≫ d) ⟶ Over.mk d) (Over.mk (𝟙 B)))
    {t : T _⦋0⦌} (al : SSet.Edge t (i.app _ (cospanVertex WalkingCospan.left)))
    (hr : ∀ b, ∃ r, Transports (W := W) (edgeClass (cospanEdgeRight.map (i ≫ d))) r b)
    (y : (pullback W.hom
      (SSet.const (X := Δ[0]) ((i ≫ d).app _ (cospanVertex WalkingCospan.left)))) _⦋0⦌) :
    ∃ x, Transports (W := W) (edgeClass (al.map d)) x y := by
  obtain ⟨b, hb⟩ := Transports.exists_right (W := W) hW (edgeClass (cospanEdgeLeft.map (i ≫ d))) y
  obtain ⟨r, hr⟩ := hr b
  obtain ⟨δl, hδl⟩ := (transports_id_self y).div hW hb _ (Category.id_comp _)
  obtain ⟨δr, hδr⟩ := (transports_id_self r).div hW hr _ (Category.id_comp _)
  obtain ⟨τ, hτ, hτl, -⟩ := exists_lift_cospan W.hom (i ≫ d) δl.edge δr.edge hδl hδr
    (δl.tgt_eq.trans δr.tgt_eq.symm)
  refine exists_transports_of_section hW d i hi hi₀ τ hτ (cospanVertex WalkingCospan.left) al y
    (δl.src_eq.symm.trans ((congrArg (W.left.δ 1) hτl.symm).trans
      ((SSet.δ_naturality_apply τ 1 _).symm.trans
        (congrArg (τ.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))))

/-- **The apex of a tower reaches every point at the stage zero** when every step does. -/
theorem exists_transports_towerApex (hW : leftFibrations W.hom) {T : SSet.{u}} (d : T ⟶ B)
    (i : TowerSections.index.{u} ⟶ T)
    (hi : SSet.IsLocalAlong (Over.homMk i : Over.mk (i ≫ d) ⟶ Over.mk d) W)
    (hi₀ : SSet.IsLocalAlong (Over.homMk i : Over.mk (i ≫ d) ⟶ Over.mk d) (Over.mk (𝟙 B)))
    {t : T _⦋0⦌} (a₀ : SSet.Edge t (i.app _ (TowerSections.vertex 0)))
    (hs : ∀ (n : ℕ) (e : SSet.Edge ((i ≫ d).app _ (TowerSections.vertex (n + 1)))
        ((i ≫ d).app _ (TowerSections.vertex n))),
      e.edge = (i ≫ d).app _ (TowerSections.edge n) →
        ∀ y, ∃ x, Transports (W := W) (edgeClass e) x y)
    (y : (pullback W.hom (SSet.const (X := Δ[0])
      ((i ≫ d).app _ (TowerSections.vertex 0)))) _⦋0⦌) :
    ∃ x, Transports (W := W) (edgeClass (a₀.map d)) x y := by
  let e₀ := (pullback.fst _ _ : _ ⟶ W.left).app _ y
  obtain ⟨τ, hτ, hτP⟩ := TowerSections.exists_lift_of_mem hW (i ≫ d)
    (fun m => {e | m = 0 → e = e₀}) ⟨e₀, fun _ => rfl, hom_app_fst (W := W) y⟩
    (fun m _ _ _ h => absurd h (Nat.succ_ne_zero m)) fun m e _ he => by
      let f : SSet.Edge (TowerSections.vertex.{u} (m + 1)) (TowerSections.vertex m) :=
        SSet.Edge.mk (TowerSections.edge m) (TowerSections.δ₁_edge m) (TowerSections.δ₀_edge m)
      obtain ⟨q, hq⟩ := exists_fibre_point (W := W) e he
      obtain ⟨p, hp⟩ := hs m (f.map (i ≫ d)) rfl q
      obtain ⟨δ, hδ⟩ := (transports_id_self p).div hW hp _ (Category.id_comp _)
      exact ⟨δ.edge, δ.tgt_eq.trans hq, hδ⟩
  exact exists_transports_of_section hW d i hi hi₀ τ hτ (TowerSections.vertex 0) a₀ y
    (hτP 0 rfl).symm

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {V : Over (animatedAlgebras k : SSet.{u + 1})}

/-- Where deformations are connected every point over a split extension comes from its zero
section. -/
theorem exists_transports_splitSection (hV : leftFibrations V.hom) {j : ℤ}
    (h : InjectiveOnShift V j) (T : Type u) [CommRing T] [Algebra k T] (N : Type u)
    [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
    [IsScalarTower k T N] (y : (algebraFibre V (squareZeroShift k T N j)) _⦋0⦌) :
    ∃ x, Transports (W := V) (resolvedClass (splitSection k T N j)) x y := by
  have := animatedAlgebras.quasicategory k
  let p := resolvedClass (commQuotientMap (splitSquareZero k T N j).isDGIdeal_ann)
  have := isIso_resolvedClass_splitSection_quotient (k := k) T N j
  obtain ⟨t, ht⟩ := Transports.exists_right (W := V) hV p y
  obtain ⟨x, hx⟩ := exists_transports_of_isIso hV (resolvedClass (splitSection k T N j) ≫ p) t
  obtain ⟨y₀, hy₀⟩ := Transports.exists_right (W := V) hV (resolvedClass (splitSection k T N j)) x
  exact ⟨x, hy₀.congr (W := V) hV rfl (h T N y₀ y t (hy₀.div' (W := V) hV hx rfl) ht)⟩

variable {A : CommDGAlgCat.{u} k}

/-- Every point over the base of a Postnikov square comes from its discrete corner. -/
theorem exists_transports_bottom_postnikov (hV : leftFibrations V.hom)
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ) (h : InjectiveOnShift V ((n : ℤ) + 2))
    (y : (algebraFibre V (postnikovSquareZero hA n).base) _⦋0⦌) :
    ∃ x, Transports (W := V) (resolvedClass (postnikovSquareZero hA n).bottom) x y := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨T, _, _, N, _, _, _, _, _, _, g, j, hsec, -⟩ := exists_splitModel_base hA n
  have hR : ∀ i : ℤ, i < 0 →
      (commQuotient (postnikovSquareZero hA n).isDGIdeal_ann).obj.deg i = ⊥ := fun i hi =>
    (Submodule.eq_bot_iff _).2 fun q hq => by
      obtain ⟨x, hx, rfl⟩ := exists_commQuotientMap_eq hq
      rw [eq_zero_of_connective (postnikov_connective hA (n + 1)) hi hx, map_zero]
  have hQ : ∀ i : ℤ, i < 0 →
      (commQuotient (splitSquareZero k T N ((n : ℤ) + 2)).isDGIdeal_ann).obj.deg i = ⊥ :=
    fun i hi => splitSquareZero_quotient_discrete k T N _ i hi.ne
  have : IsIso (resolvedClass j.inv) := isIso_resolvedClass_iso hR hQ j.symm
  have : IsIso (resolvedClass g.hom) := isIso_resolvedClass_iso
    (squareZeroShift_connective k T N (by omega)) (postnikovSquareZero_base_connective hA n) g
  refine exists_transports_comp hV ?_ (exists_transports_of_isIso hV (resolvedClass j.inv))
    (exists_transports_comp hV (resolvedClass_comp (splitSection k T N _) g.hom).symm
      (exists_transports_splitSection hV h T N) (exists_transports_of_isIso hV _)) y
  rw [← resolvedClass_comp, hsec]
  simp

/-- Every point over a stage of the tower of a semifree algebra comes from the next stage. -/
theorem exists_transports_postnikovStep (hV : leftFibrations V.hom) (hl : IsPostnikovLocal V)
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (hsA : IsSemifree A) (n : ℕ)
    (h : InjectiveOnShift V ((n : ℤ) + 2)) (y : (algebraFibre V (postnikov hA n)) _⦋0⦌) :
    ∃ x, Transports (W := V) (resolvedClass (postnikovStep hA n)) x y := by
  have := animatedAlgebras.quasicategory k
  let S := postnikovSquareZero hA n
  let d := resolvedDiagram (coneFunctor S.squareCone)
  let i := nerveMap (shapeIncl.{u} WalkingCospan)
  have key : ∀ a r l o (_ : d.app _ squareApexVertex = a)
      (_ : d.app _ (i.app _ (cospanVertex WalkingCospan.right)) = r)
      (_ : d.app _ (i.app _ (cospanVertex WalkingCospan.left)) = l)
      (_ : d.app _ (i.app _ (cospanVertex WalkingCospan.one)) = o)
      (ca : hoObj a ⟶ hoObj l) (cR : hoObj r ⟶ hoObj o),
      (∃ (p : hoObj (d.app _ squareApexVertex) = hoObj a)
        (p' : hoObj l = hoObj (d.app _ (i.app _ (cospanVertex WalkingCospan.left)))),
          edgeClass ((squareApexEdge WalkingCospan.left).map d) = eqToHom p ≫ ca ≫ eqToHom p') →
      (∃ (p : hoObj (d.app _ (i.app _ (cospanVertex WalkingCospan.right))) = hoObj r)
        (p' : hoObj o = hoObj (d.app _ (i.app _ (cospanVertex WalkingCospan.one)))),
          edgeClass (cospanEdgeRight.map (i ≫ d)) = eqToHom p ≫ cR ≫ eqToHom p') →
      (∀ b, ∃ x, Transports (W := V) cR x b) →
      ∀ q, ∃ x, Transports (W := V) ca x q := by
    rintro _ _ _ _ rfl rfl rfl rfl ca cR ⟨_, _, ha⟩ ⟨_, _, hr⟩ hb q
    obtain rfl : ca = edgeClass ((squareApexEdge WalkingCospan.left).map d) := by
      rw [ha, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain rfl : cR = edgeClass (cospanEdgeRight.map (i ≫ d)) := by
      rw [hr, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact exists_transports_cospanApex hV d i ((hl.tower A hA hsA).2 n)
      (((isPostnikovLocal_base k).tower A hA hsA).2 n)
      (squareApexEdge WalkingCospan.left) hb q
  obtain ⟨pa, qa, ha⟩ := exists_edgeClass_resolvedDiagram (coneFunctor S.squareCone)
    (WithInitial.starInitial.to (WithInitial.of WalkingCospan.left))
    (squareApexEdge WalkingCospan.left) rfl
  obtain ⟨pr, qr, hr⟩ := exists_edgeClass_resolvedDiagram (coneFunctor S.squareCone)
    (WithInitial.incl.map WalkingCospan.Hom.inr : WithInitial.of WalkingCospan.right ⟶
      WithInitial.of WalkingCospan.one)
    (cospanEdgeRight.map i) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  have hincl := key _ _ _ _ (resolvedDiagram_app _ _)
    (squareCone_diagram_app S WalkingCospan.right) (squareCone_diagram_app S WalkingCospan.left)
    (squareCone_diagram_app S WalkingCospan.one) (resolvedClass S.incl) (resolvedClass S.bottom)
    ⟨pa, qa, ha⟩ ⟨pr, qr, hr⟩ (exists_transports_bottom_postnikov hV hA n h)
  have hquot : ∀ i : ℤ, i < 0 → (commQuotient S.isDGIdeal_ker).obj.deg i = ⊥ := fun i hi =>
    (Submodule.eq_bot_iff _).2 fun q hq => by
      obtain ⟨x, hx, rfl⟩ := exists_commQuotientMap_eq hq
      rw [eq_zero_of_connective (postnikov_connective hA (n + 1)) hi hx, map_zero]
  obtain ⟨u, hu₁, hu₂⟩ := exists_inv_resolvedClass
    (S.cover_connective (postnikov_connective hA (n + 1))) hquot S.toQuot S.toQuot_surjective
    fun a ha hda => S.exists_toQuot_primitive' ha hda
  obtain ⟨v, hv₁, hv₂⟩ := exists_inv_resolvedClass hquot (postnikov_connective hA n)
    (postnikovForget hA n) (postnikovForget_surjective hA n)
    fun a ha hda => exists_postnikovForget_primitive' hA ha hda
  have : IsIso (resolvedClass S.toQuot) := ⟨u, hu₁, hu₂⟩
  have : IsIso (resolvedClass (postnikovForget hA n)) := ⟨v, hv₁, hv₂⟩
  have : IsIso (resolvedClass (S.toQuot ≫ postnikovForget hA n)) := by
    rw [resolvedClass_comp]; infer_instance
  exact exists_transports_comp hV ((resolvedClass_comp _ _).symm.trans (congrArg resolvedClass
    ((S.incl_toQuot_assoc _).trans (commQuotientMap_postnikovForget hA n)))) hincl
    (exists_transports_of_isIso hV (resolvedClass (S.toQuot ≫ postnikovForget hA n))) y

/-- **A point over the stage zero of a semifree algebra comes from one over the algebra** where
deformations along split extensions are connected. -/
theorem exists_transports_postnikovMap_zero (hV : leftFibrations V.hom) (hl : IsPostnikovLocal V)
    (h : ∀ n : ℕ, InjectiveOnShift V ((n : ℤ) + 2)) (hA : ∀ i < 0, A.obj.deg i = ⊥)
    (hsA : IsSemifree A) (y : (algebraFibre V (postnikov hA 0)) _⦋0⦌) :
    ∃ x, Transports (W := V) (resolvedClass (postnikovMap hA 0)) x y := by
  have := animatedAlgebras.quasicategory k
  let c := postnikovCone hA
  let d := resolvedDiagram (coneFunctor c)
  let i := nerveMap (shapeIncl.{u} ℕᵒᵖ)
  let t : (nerve (AsSmall.{u + 1} (WithInitial ℕᵒᵖ))) _⦋0⦌ :=
    ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)
  have hi : ∀ n : ℕ, i.app _ (TowerSections.vertex n) =
      ComposableArrows.mk₀ (AsSmall.up.obj (WithInitial.of (op n))) :=
    fun n => nerveMap_app_mk₀ _ _
  let a₀ : SSet.Edge t (i.app _ (TowerSections.vertex 0)) :=
    (nerve.edgeMk (AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of (op 0))) :
      (AsSmall.up.obj WithInitial.star : AsSmall.{u + 1} (WithInitial ℕᵒᵖ)) ⟶
        AsSmall.up.obj (WithInitial.of (op 0)))).ofEq rfl (hi 0).symm
  have hv : ∀ n : ℕ, (i ≫ d).app _ (TowerSections.vertex n) = resolvedPoint (postnikov hA n) :=
    fun n => (congrArg (d.app _) (hi n)).trans (resolvedDiagram_app _ _)
  have hsteps : ∀ (n : ℕ) (e : SSet.Edge ((i ≫ d).app _ (TowerSections.vertex (n + 1)))
      ((i ≫ d).app _ (TowerSections.vertex n))),
      e.edge = (i ≫ d).app _ (TowerSections.edge n) →
        ∀ q, ∃ x, Transports (W := V) (edgeClass e) x q := by
    intro n e he
    have key : ∀ u v (_ : (i ≫ d).app _ (TowerSections.vertex (n + 1)) = u)
        (_ : (i ≫ d).app _ (TowerSections.vertex n) = v) (cs : hoObj u ⟶ hoObj v),
        (∃ (p : hoObj ((i ≫ d).app _ (TowerSections.vertex (n + 1))) = hoObj u)
          (q : hoObj v = hoObj ((i ≫ d).app _ (TowerSections.vertex n))),
            edgeClass e = eqToHom p ≫ cs ≫ eqToHom q) →
        (∀ q, ∃ x, Transports (W := V) cs x q) →
          ∀ q, ∃ x, Transports (W := V) (edgeClass e) x q := by
      rintro _ _ rfl rfl cs ⟨_, _, hc⟩ hf
      rw [hc, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact hf
    let f : SSet.Edge (TowerSections.vertex.{u + 1} (n + 1)) (TowerSections.vertex n) :=
      SSet.Edge.mk (TowerSections.edge n) (TowerSections.δ₁_edge n) (TowerSections.δ₀_edge n)
    have hef : e = (f.map i).map d := SSet.Edge.ext he
    obtain ⟨p, q, hc⟩ := exists_edgeClass_resolvedDiagram (coneFunctor c)
      (WithInitial.incl.map (homOfLE (Nat.le_succ n)).op : WithInitial.of (op (n + 1)) ⟶
        WithInitial.of (op n))
      (f.map i) (CategoryTheory.nerveMap_app_mk₁ _ _)
    refine key _ _ (hv _) (hv _) (resolvedClass (postnikovStep hA n)) ⟨p, q, ?_⟩
      (exists_transports_postnikovStep hV hl hA hsA n (h n))
    rw [hef]
    exact hc.trans (congrArg (fun m => eqToHom p ≫ resolvedClass m ≫ eqToHom q)
      (Functor.ofOpSequence_map_homOfLE_succ _ n))
  have key : ∀ a o (_ : d.app _ t = a) (_ : (i ≫ d).app _ (TowerSections.vertex 0) = o)
      (c₀ : hoObj a ⟶ hoObj o),
      (∃ (p : hoObj (d.app _ t) = hoObj a)
        (q : hoObj o = hoObj ((i ≫ d).app _ (TowerSections.vertex 0))),
          edgeClass (a₀.map d) = eqToHom p ≫ c₀ ≫ eqToHom q) →
      ∀ q, ∃ x, Transports (W := V) c₀ x q := by
    rintro _ _ rfl rfl c₀ ⟨_, _, hc⟩ q
    obtain rfl : c₀ = edgeClass (a₀.map d) := by
      rw [hc, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact exists_transports_towerApex hV d i (hl.tower A hA hsA).1
      ((isPostnikovLocal_base k).tower A hA hsA).1 a₀ hsteps q
  obtain ⟨p, q, hc⟩ := exists_edgeClass_resolvedDiagram (coneFunctor c)
    (WithInitial.starInitial.to (WithInitial.of (op 0))) a₀ rfl
  exact key _ _ (resolvedDiagram_app _ _) (hv 0) (resolvedClass (postnikovMap hA 0))
    ⟨p, q, hc⟩ y

end LanglandsSpectral

end
