import Canon.Lemmas.DerivedGeometry.Postnikov.SplitBaseModels
import Canon.Lemmas.LanglandsSpectral.ICN.ConeTransport
import Canon.Lemmas.LanglandsSpectral.LS.SplitTransport

/-!
# Points are determined by their images over the stage zero

When deformations along the split extensions `T ⊕ N[n]`, `n ≥ 1`, are connected in a Postnikov
local left fibration, transport along the zero sections of the bases of the Postnikov squares is
full, hence so is transport down the tower: two points over a semifree algebra with one image over
the stage `0` are in one component.

## Main results

* `LanglandsSpectral.full_isTransport_postnikovStep`
* `LanglandsSpectral.π₀_mk_eq_of_transports_postnikovMap`
-/

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap exists_commQuotientMap_eq)
open SSet (leftFibrations hoObj edgeClass cospanVertex)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- Transports along two classes, the first full and the second full, compose to a full one. -/
theorem IsTransport.full_comp {B : SSet.{u}} [SSet.Quasicategory B] {V : Over B}
    (hV : leftFibrations V.hom) {x y z : B _⦋0⦌} {a : hoObj x ⟶ hoObj y} {b : hoObj y ⟶ hoObj z}
    {c : hoObj x ⟶ hoObj z} (h : a ≫ b = c)
    (ha : ∀ Φ, IsTransport (W := V) a Φ → Φ.Full) (hb : ∀ Φ, IsTransport (W := V) b Φ → Φ.Full)
    (χ : FibreHo V x ⥤ FibreHo V z) (hχ : IsTransport c χ) : χ.Full := by
  obtain ⟨Φ, hΦ⟩ := exists_isTransport hV a
  obtain ⟨Ψ, hΨ⟩ := exists_isTransport hV b
  obtain ⟨i⟩ := hΦ.nonempty_iso_comp hV hΨ hχ h
  have := ha Φ hΦ
  have := hb Ψ hΨ
  exact Functor.Full.of_iso i

/-- Transport along an invertible class is full. -/
theorem IsTransport.full_of_isIso {B : SSet.{u}} [SSet.Quasicategory B] {V : Over B}
    (hV : leftFibrations V.hom) {x y : B _⦋0⦌} (a : hoObj x ⟶ hoObj y) [IsIso a]
    (Φ : FibreHo V x ⥤ FibreHo V y) (hΦ : IsTransport a Φ) : Φ.Full :=
  have := hΦ.isEquivalence hV
  inferInstance

/-- An isomorphism of connective algebras has an invertible class. -/
theorem isIso_resolvedClass_iso {A B : CommDGAlgCat.{u} k}
    (hA : ∀ i : ℤ, i < 0 → A.obj.deg i = ⊥) (hB : ∀ i : ℤ, i < 0 → B.obj.deg i = ⊥) (e : A ≅ B) :
    IsIso (resolvedClass e.hom) :=
  isIso_resolvedClass_of_bijective hA hB e.hom (Function.bijective_iff_has_inverse.2
    ⟨e.inv.hom.toAlgHom,
      fun x => congrArg (fun f : A ⟶ A => f.hom.toAlgHom x) e.hom_inv_id,
      fun x => congrArg (fun f : B ⟶ B => f.hom.toAlgHom x) e.inv_hom_id⟩)

/-- Transport along the zero section of `T ⊕ N[n + 2]` is full where deformations are connected. -/
theorem full_isTransport_splitSection (hW : leftFibrations W.hom) (hl : IsPostnikovLocal W)
    (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N] [Module T N]
    [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ)
    (h₀ : InjectiveOnShift W (n + 1 : ℕ)) (h₁ : InjectiveOnShift W (n + 1 + 1 : ℕ)) {j : ℤ}
    (hj : j = (n : ℤ) + 2)
    (S : FibreHo W (resolvedPoint (commQuotient (splitSquareZero k T N j).isDGIdeal_ann)) ⥤
      FibreHo W (resolvedPoint (squareZeroShift k T N j)))
    (hS : IsTransport (resolvedClass (splitSection k T N j)) S) : S.Full := by
  obtain rfl : j = ((n + 1 : ℕ) : ℤ) + 1 := by omega
  have := animatedAlgebras.quasicategory k
  let p := resolvedClass
    (commQuotientMap (splitSquareZero k T N (((n + 1 : ℕ) : ℤ) + 1)).isDGIdeal_ann)
  have := isIso_resolvedClass_splitSection_quotient (k := k) T N (((n + 1 : ℕ) : ℤ) + 1)
  obtain ⟨Φ, hΦ⟩ := exists_isTransport hW p
  have : Φ.Faithful := by
    refine InjectiveOnShift.faithful_isTransport (n + 1) h₀ ?_ hW (hl.split T N (n + 1)) hΦ
    rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 1 + 1 : ℕ) : ℤ) by omega]
    exact h₁
  obtain ⟨χ, hχ⟩ := exists_isTransport hW
    (resolvedClass (splitSection k T N (((n + 1 : ℕ) : ℤ) + 1)) ≫ p)
  have := hχ.isEquivalence hW
  obtain ⟨i⟩ := hS.nonempty_iso_comp hW hΦ hχ rfl
  exact Functor.Full.of_comp_faithful_iso i

variable {A : CommDGAlgCat.{u} k}

omit [Algebra ℚ k] in
/-- The base of a square of the Postnikov tower is connective. -/
theorem postnikovSquareZero_base_connective (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ) (i : ℤ)
    (hi : i < 0) : (postnikovSquareZero hA n).base.obj.deg i = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun q hq => by
    obtain ⟨x, hx, rfl⟩ := exists_commQuotientMap_eq hq
    exact (congrArg _ (eq_zero_of_connective
      ((postnikovSquareZero hA n).cover_connective (postnikov_connective hA (n + 1))) hi hx)).trans
      (map_zero _)

/-- Transport along the zero section of the base of a square of the tower is full. -/
theorem full_isTransport_bottom_postnikov (hW : leftFibrations W.hom) (hl : IsPostnikovLocal W)
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ) (h₀ : InjectiveOnShift W (n + 1 : ℕ))
    (h₁ : InjectiveOnShift W (n + 1 + 1 : ℕ))
    (Φ : FibreHo W (resolvedPoint (commQuotient (postnikovSquareZero hA n).isDGIdeal_ann)) ⥤
      FibreHo W (resolvedPoint (postnikovSquareZero hA n).base))
    (hΦ : IsTransport (resolvedClass (postnikovSquareZero hA n).bottom) Φ) : Φ.Full := by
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
  have hj : IsIso (resolvedClass j.inv) := isIso_resolvedClass_iso hR hQ j.symm
  have hg : IsIso (resolvedClass g.hom) := isIso_resolvedClass_iso
    (squareZeroShift_connective k T N (by omega)) (postnikovSquareZero_base_connective hA n) g
  refine IsTransport.full_comp hW ?_ (IsTransport.full_of_isIso hW (resolvedClass j.inv))
    (IsTransport.full_comp hW (resolvedClass_comp (splitSection k T N _) g.hom).symm
      (full_isTransport_splitSection hW hl T N n h₀ h₁ rfl) (IsTransport.full_of_isIso hW _)) Φ hΦ
  rw [← resolvedClass_comp, hsec]
  simp

/-- **Transport down the Postnikov tower is full** where deformations are connected. -/
theorem full_isTransport_postnikovStep (hW : leftFibrations W.hom) (hl : IsPostnikovLocal W)
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (hsA : IsSemifree A) (n : ℕ)
    (h₀ : InjectiveOnShift W (n + 1 : ℕ)) (h₁ : InjectiveOnShift W (n + 1 + 1 : ℕ))
    (χ : FibreHo W (resolvedPoint (postnikov hA (n + 1))) ⥤
      FibreHo W (resolvedPoint (postnikov hA n)))
    (hχ : IsTransport (resolvedClass (postnikovStep hA n)) χ) : χ.Full := by
  have := animatedAlgebras.quasicategory k
  let S := postnikovSquareZero hA n
  let d := resolvedDiagram (coneFunctor S.squareCone)
  let i := nerveMap (shapeIncl.{u} WalkingCospan)
  -- the leg to the cover is full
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
      (∀ Φ, IsTransport (W := W) cR Φ → Φ.Full) →
      ∀ Ψ : FibreHo W a ⥤ FibreHo W l, IsTransport ca Ψ → Ψ.Full := by
    rintro _ _ _ _ rfl rfl rfl rfl ca cR ⟨_, _, ha⟩ ⟨_, _, hr⟩ hfull Ψ hΨ
    obtain rfl : ca = edgeClass ((squareApexEdge WalkingCospan.left).map d) := by
      rw [ha, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain rfl : cR = edgeClass (cospanEdgeRight.map (i ≫ d)) := by
      rw [hr, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain ⟨Φ, hΦ⟩ := exists_isTransport hW (edgeClass (cospanEdgeRight.map (i ≫ d)))
    exact @full_isTransport_apex _ _ _ _ d i _ hW ((hl.tower A hA hsA).2 n)
      (leftAnodyne_const_asSmall WithInitial.starInitial) (squareApexEdge WalkingCospan.left) Φ hΦ
      (hfull Φ hΦ) Ψ hΨ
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
    ⟨pa, qa, ha⟩ ⟨pr, qr, hr⟩ (full_isTransport_bottom_postnikov hW hl hA n h₀ h₁)
  -- the cover is the stage below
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
  refine IsTransport.full_comp hW ?_ hincl
    (IsTransport.full_of_isIso hW (resolvedClass (S.toQuot ≫ postnikovForget hA n))) χ hχ
  exact (resolvedClass_comp _ _).symm.trans (congrArg resolvedClass
    ((S.incl_toQuot_assoc _).trans (commQuotientMap_postnikovForget hA n)))

/-- Points over a semifree algebra are determined by their images over the stage zero where
transport along every step of the tower is full. -/
theorem π₀_mk_eq_of_full_postnikovSteps (hW : leftFibrations W.hom) (hl : IsPostnikovLocal W)
    {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥) (hsA : IsSemifree A)
    (hsteps : ∀ (n : ℕ) (χ : FibreHo W (resolvedPoint (postnikov hA (n + 1))) ⥤
      FibreHo W (resolvedPoint (postnikov hA n))),
        IsTransport (resolvedClass (postnikovStep hA n)) χ → χ.Full)
    {x x' : (algebraFibre W A) _⦋0⦌}
    {y : (algebraFibre W (postnikov hA 0)) _⦋0⦌}
    (hx : Transports (resolvedClass (postnikovMap hA 0)) x y)
    (hx' : Transports (resolvedClass (postnikovMap hA 0)) x' y) :
    SSet.π₀.mk x = SSet.π₀.mk x' := by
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
  have hfull : ∀ (n : ℕ) (e : SSet.Edge ((i ≫ d).app _ (TowerSections.vertex (n + 1)))
      ((i ≫ d).app _ (TowerSections.vertex n))),
      e.edge = (i ≫ d).app _ (TowerSections.edge n) →
        ∀ Φ, IsTransport (W := W) (edgeClass e) Φ → Φ.Full := by
    intro n e he
    have key : ∀ u v (_ : (i ≫ d).app _ (TowerSections.vertex (n + 1)) = u)
        (_ : (i ≫ d).app _ (TowerSections.vertex n) = v) (cs : hoObj u ⟶ hoObj v),
        (∃ (p : hoObj ((i ≫ d).app _ (TowerSections.vertex (n + 1))) = hoObj u)
          (q : hoObj v = hoObj ((i ≫ d).app _ (TowerSections.vertex n))),
            edgeClass e = eqToHom p ≫ cs ≫ eqToHom q) →
        (∀ Φ, IsTransport (W := W) cs Φ → Φ.Full) →
          ∀ Φ, IsTransport (W := W) (edgeClass e) Φ → Φ.Full := by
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
    refine key _ _ (hv _) (hv _) (resolvedClass (postnikovStep hA n)) ⟨p, q, ?_⟩ (hsteps n)
    rw [hef]
    exact hc.trans (congrArg (fun m => eqToHom p ≫ resolvedClass m ≫ eqToHom q)
      (Functor.ofOpSequence_map_homOfLE_succ _ n))
  have key : ∀ a o (_ : d.app _ t = a) (_ : (i ≫ d).app _ (TowerSections.vertex 0) = o)
      (c₀ : hoObj a ⟶ hoObj o),
      (∃ (p : hoObj (d.app _ t) = hoObj a)
        (q : hoObj o = hoObj ((i ≫ d).app _ (TowerSections.vertex 0))),
          edgeClass (a₀.map d) = eqToHom p ≫ c₀ ≫ eqToHom q) →
      ∀ (x x' : (pullback W.hom (SSet.const (X := Δ[0]) a)) _⦋0⦌)
        (y : (pullback W.hom (SSet.const (X := Δ[0]) o)) _⦋0⦌),
        Transports c₀ x y → Transports c₀ x' y → SSet.π₀.mk x = SSet.π₀.mk x' := by
    rintro _ _ rfl rfl c₀ ⟨_, _, hc⟩ x x' y hx hx'
    obtain rfl : c₀ = edgeClass (a₀.map d) := by
      rw [hc, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact π₀_mk_eq_of_transports_tower d i hW (hl.tower A hA hsA).1
      (leftAnodyne_const_asSmall WithInitial.starInitial) a₀ hfull hx hx'
  obtain ⟨p, q, hc⟩ := exists_edgeClass_resolvedDiagram (coneFunctor c)
    (WithInitial.starInitial.to (WithInitial.of (op 0))) a₀ rfl
  exact key _ _ (resolvedDiagram_app _ _) (hv 0) (resolvedClass (postnikovMap hA 0))
    ⟨p, q, hc⟩ x x' y hx hx'

/-- **Points over a semifree algebra are determined by their images over the stage zero** where
deformations are connected. -/
theorem π₀_mk_eq_of_transports_postnikovMap (hW : leftFibrations W.hom) (hl : IsPostnikovLocal W)
    (h : ∀ n : ℕ, InjectiveOnShift W (n + 1 : ℕ)) {A : CommDGAlgCat.{u} k}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (hsA : IsSemifree A) {x x' : (algebraFibre W A) _⦋0⦌}
    {y : (algebraFibre W (postnikov hA 0)) _⦋0⦌}
    (hx : Transports (resolvedClass (postnikovMap hA 0)) x y)
    (hx' : Transports (resolvedClass (postnikovMap hA 0)) x' y) :
    SSet.π₀.mk x = SSet.π₀.mk x' :=
  π₀_mk_eq_of_full_postnikovSteps hW hl hA hsA
    (fun n => full_isTransport_postnikovStep hW hl hA hsA n (h n) (h (n + 1))) hx hx'

end LanglandsSpectral

end
