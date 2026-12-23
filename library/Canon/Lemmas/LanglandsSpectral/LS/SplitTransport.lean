import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteComparison
import Canon.Lemmas.LanglandsSpectral.LS.CospanTransport
import Canon.Lemmas.LanglandsSpectral.LS.SplitPredicates

/-!
# Transport along the projection of a split square-zero extension

Let `F` be a left fibration over animated algebras and `n` a degree at which a point over `T` has
one component of deformations over `T ⊕ N[n]`.  Then transport along the projection
`T ⊕ N[n] → T` is full on the homotopy categories of the fibres, as the zero section splits it.
When `F` is local along the square of `T ⊕ N[n]` it is moreover faithful one degree higher: the
loops of `T ⊕ N[n + 1]` come from those of `T`, since the points over `T ⊕ N[n]` are their double
cosets.

## Main results

* `LanglandsSpectral.InjectiveOnShift.full_isTransport`
* `LanglandsSpectral.InjectiveOnShift.faithful_isTransport`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap)
open SSet (leftFibrations hoObj edgeClass)

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] (T : Type u) [CommRing T] [Algebra k T]
  (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
  [IsScalarTower k T N]

/-- An endomorphism of a discrete corner given by the identity has an invertible class. -/
theorem isIso_resolvedClass_of_bijective {A B : CommDGAlgCat.{u} k}
    (hA : ∀ i : ℤ, i < 0 → A.obj.deg i = ⊥) (hB : ∀ i : ℤ, i < 0 → B.obj.deg i = ⊥) (g : A ⟶ B)
    (hg : Function.Bijective g.hom.toAlgHom) : IsIso (resolvedClass g) := by
  obtain ⟨h, h₁, h₂⟩ := exists_inv_resolvedClass hA hB g hg.2 fun a ha _ ↦ ⟨0, by
    rw [hg.1 (ha.trans (map_zero _).symm)]; exact ⟨map_zero _, map_zero _⟩⟩
  exact ⟨h, h₁, h₂⟩

/-- The zero section composed with the projection has an invertible class. -/
theorem isIso_resolvedClass_splitSection_quotient (j : ℤ) :
    IsIso (resolvedClass (splitSection k T N j) ≫
      resolvedClass (commQuotientMap (splitSquareZero k T N j).isDGIdeal_ann)) := by
  rw [← resolvedClass_comp, splitSection_commQuotientMap]
  have hQ : ∀ i : ℤ, i < 0 → (commQuotient (splitSquareZero k T N j).isDGIdeal_ann).obj.deg i = ⊥ :=
    fun i hi ↦ splitSquareZero_quotient_discrete k T N j i hi.ne
  exact isIso_resolvedClass_of_bijective hQ hQ (𝟙 _) Function.bijective_id

variable {F : Over (animatedAlgebras k : SSet.{u + 1})} {T N}

/-- **Transport along the projection is full** where deformations are connected. -/
theorem InjectiveOnShift.full_isTransport {n : ℤ} (h : InjectiveOnShift F n)
    (hF : leftFibrations F.hom)
    {Φ : FibreHo F (resolvedPoint (squareZeroShift k T N n)) ⥤
      FibreHo F (resolvedPoint (commQuotient (splitSquareZero k T N n).isDGIdeal_ann))}
    (hΦ : IsTransport (resolvedClass
      (commQuotientMap (splitSquareZero k T N n).isDGIdeal_ann)) Φ) : Φ.Full :=
  have := animatedAlgebras.quasicategory k
  have := isIso_resolvedClass_splitSection_quotient (k := k) T N n
  hΦ.full_of_split hF (s := resolvedClass (splitSection k T N n)) (h T N)

/-- The zero section of the base of the square, up to isomorphism the zero section of the next
extension, is full where deformations are connected. -/
theorem InjectiveOnShift.full_isTransport_bottom (m : ℕ) (h : InjectiveOnShift F m)
    (hF : leftFibrations F.hom)
    (hs : SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) F)
    {Φ : FibreHo F (resolvedPoint (commQuotient (splitSquareZero k T N m).isDGIdeal_ann)) ⥤
      FibreHo F (resolvedPoint (splitSquareZero k T N m).base)}
    (hΦ : IsTransport (resolvedClass (splitSquareZero k T N m).bottom) Φ) : Φ.Full := by
  have := animatedAlgebras.quasicategory k
  let S := splitSquareZero k T N (m : ℤ)
  let d := resolvedDiagram (coneFunctor S.squareCone)
  let i := nerveMap (shapeIncl.{u} WalkingCospan)
  have hQ : ∀ (j : ℤ), ∀ l : ℤ, l < 0 →
      (commQuotient (splitSquareZero k T N j).isDGIdeal_ann).obj.deg l = ⊥ :=
    fun j l hl ↦ splitSquareZero_quotient_discrete k T N j l hl.ne
  have hs' : splitSection k T N m ≫ commQuotientMap S.isDGIdeal_ann = 𝟙 _ :=
    splitSection_commQuotientMap k T N m
  -- the leg from the cover is that from the quotient up to an isomorphism
  let θ := resolvedClass (splitSection k T N m ≫ S.incl)
  have hθ : IsIso θ := by
    obtain ⟨θ₀, h₁, h₂⟩ := exists_inv_resolvedClass
      (S.cover_connective (squareZeroShift_connective k T N (Int.natCast_nonneg m))) (hQ m) S.toQuot
      S.toQuot_surjective fun a ha hda => S.exists_toQuot_primitive' ha hda
    have : IsIso (resolvedClass S.toQuot) := ⟨θ₀, h₁, h₂⟩
    have : IsIso (θ ≫ resolvedClass S.toQuot) := by
      rw [← resolvedClass_comp, Category.assoc, S.incl_toQuot]
      erw [hs']
      exact isIso_resolvedClass_of_bijective (hQ m) (hQ m) (𝟙 _) Function.bijective_id
    exact IsIso.of_isIso_comp_right θ (resolvedClass S.toQuot)
  have hbottom : splitSection k T N m ≫ S.incl ≫ S.toBase = S.bottom := by
    rw [S.incl_toBase, reassoc_of% hs']
  have hleg : θ ≫ resolvedClass S.toBase = resolvedClass S.bottom := by
    rw [← resolvedClass_comp, Category.assoc, hbottom]
  -- the way on to the next quotient
  let ρ := resolvedClass (splitBaseMap k T N m ≫
    commQuotientMap (splitSquareZero k T N ((m : ℤ) + 1)).isDGIdeal_ann)
  have hρ : IsIso (resolvedClass S.bottom ≫ ρ) := by
    rw [← resolvedClass_comp, ← hbottom, Category.assoc, Category.assoc]
    exact isIso_resolvedClass_of_bijective (hQ m) (hQ _) _ (bijective_splitQuotientStep T N (m : ℤ))
  have key : ∀ a r l o (_ : d.app _ squareApexVertex = a)
      (_ : d.app _ (i.app _ (SSet.cospanVertex WalkingCospan.right)) = r)
      (_ : d.app _ (i.app _ (SSet.cospanVertex WalkingCospan.left)) = l)
      (_ : d.app _ (i.app _ (SSet.cospanVertex WalkingCospan.one)) = o)
      (ca : hoObj a ⟶ hoObj r) (cL : hoObj l ⟶ hoObj o) (cR : hoObj r ⟶ hoObj o)
      (θ : hoObj r ⟶ hoObj l) (q : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
      (ρ : hoObj o ⟶ hoObj q),
      (∃ (p : hoObj (d.app _ squareApexVertex) = hoObj a)
        (p' : hoObj r = hoObj (d.app _ (i.app _ (SSet.cospanVertex WalkingCospan.right)))),
          edgeClass ((squareApexEdge WalkingCospan.right).map d) = eqToHom p ≫ ca ≫ eqToHom p') →
      (∃ (p : hoObj (d.app _ (i.app _ (SSet.cospanVertex WalkingCospan.left))) = hoObj l)
        (p' : hoObj o = hoObj (d.app _ (i.app _ (SSet.cospanVertex WalkingCospan.one)))),
          edgeClass (cospanEdgeLeft.map (i ≫ d)) = eqToHom p ≫ cL ≫ eqToHom p') →
      (∃ (p : hoObj (d.app _ (i.app _ (SSet.cospanVertex WalkingCospan.right))) = hoObj r)
        (p' : hoObj o = hoObj (d.app _ (i.app _ (SSet.cospanVertex WalkingCospan.one)))),
          edgeClass (cospanEdgeRight.map (i ≫ d)) = eqToHom p ≫ cR ≫ eqToHom p') →
      IsIso θ → IsIso (cR ≫ ρ) → θ ≫ cL = cR →
      (∀ (x x' : (pullback F.hom (SSet.const (X := Δ[0]) a)) _⦋0⦌) y,
        Transports ca x y → Transports ca x' y → SSet.π₀.mk x = SSet.π₀.mk x') →
      ∀ Φ : FibreHo F r ⥤ FibreHo F o, IsTransport cR Φ → Φ.Full := by
    rintro _ _ _ _ rfl rfl rfl rfl ca cL cR θ q ρ ⟨_, _, ha⟩ ⟨_, _, hl⟩ ⟨_, _, hr⟩ hθ hρ hleg
      hinj Φ hΦ
    obtain rfl : ca = edgeClass ((squareApexEdge WalkingCospan.right).map d) := by
      rw [ha, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain rfl : cL = edgeClass (cospanEdgeLeft.map (i ≫ d)) := by
      rw [hl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain rfl : cR = edgeClass (cospanEdgeRight.map (i ≫ d)) := by
      rw [hr, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact @full_isTransport_cospan _ _ F _ d i squareApexVertex hF hs
      (leftAnodyne_const_asSmall WithInitial.starInitial) (squareApexEdge WalkingCospan.right)
      hinj θ hθ hleg q ρ hρ Φ hΦ
  obtain ⟨pa, qa, ha⟩ := exists_edgeClass_resolvedDiagram (coneFunctor S.squareCone)
    (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right))
    (squareApexEdge WalkingCospan.right) rfl
  obtain ⟨pl, ql, hl⟩ := exists_edgeClass_resolvedDiagram (coneFunctor S.squareCone)
    (WithInitial.incl.map WalkingCospan.Hom.inl : WithInitial.of WalkingCospan.left ⟶
      WithInitial.of WalkingCospan.one)
    (cospanEdgeLeft.map i) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  obtain ⟨pr, qr, hr⟩ := exists_edgeClass_resolvedDiagram (coneFunctor S.squareCone)
    (WithInitial.incl.map WalkingCospan.Hom.inr : WithInitial.of WalkingCospan.right ⟶
      WithInitial.of WalkingCospan.one)
    (cospanEdgeRight.map i) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  exact key _ _ _ _ (resolvedDiagram_app _ _) (squareCone_diagram_app S WalkingCospan.right)
    (squareCone_diagram_app S WalkingCospan.left) (squareCone_diagram_app S WalkingCospan.one)
    (resolvedClass (commQuotientMap S.isDGIdeal_ann)) (resolvedClass S.toBase)
    (resolvedClass S.bottom) θ _ ρ ⟨pa, qa, ha⟩ ⟨pl, ql, hl⟩ ⟨pr, qr, hr⟩ hθ hρ hleg (h T N)
    Φ hΦ

/-- **Transport along the projection is faithful** one degree above connected deformations. -/
theorem InjectiveOnShift.faithful_isTransport (m : ℕ) (h : InjectiveOnShift F m)
    (h' : InjectiveOnShift F ((m : ℤ) + 1)) (hF : leftFibrations F.hom)
    (hs : SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) F)
    {Φ : FibreHo F (resolvedPoint (squareZeroShift k T N ((m : ℤ) + 1))) ⥤
      FibreHo F (resolvedPoint (commQuotient (splitSquareZero k T N ((m : ℤ) + 1)).isDGIdeal_ann))}
    (hΦ : IsTransport (resolvedClass
      (commQuotientMap (splitSquareZero k T N ((m : ℤ) + 1)).isDGIdeal_ann)) Φ) : Φ.Faithful := by
  have := animatedAlgebras.quasicategory k
  let S := splitSquareZero k T N (m : ℤ)
  let p := resolvedClass (commQuotientMap (splitSquareZero k T N ((m : ℤ) + 1)).isDGIdeal_ann)
  let s := resolvedClass (splitSection k T N m ≫ S.incl ≫ S.toBase ≫ splitBaseMap k T N m)
  have hsp : IsIso (s ≫ p) := by
    rw [← resolvedClass_comp, Category.assoc, Category.assoc, Category.assoc]
    exact isIso_resolvedClass_of_bijective
      (fun i hi ↦ splitSquareZero_quotient_discrete k T N m i hi.ne)
      (fun i hi ↦ splitSquareZero_quotient_discrete k T N _ i hi.ne) _
      (bijective_splitQuotientStep T N (m : ℤ))
  obtain ⟨R, hR⟩ := exists_isTransport hF (resolvedClass S.bottom)
  obtain ⟨Ψ, hΨ⟩ := exists_isTransport hF (resolvedClass (splitBaseMap k T N (m : ℤ)))
  obtain ⟨σ, hσ⟩ := exists_isTransport hF s
  have := h.full_isTransport_bottom m hF hs hR
  have := isIso_resolvedClass_of_bijective (splitSquareZero_base_connective T N
    (Int.natCast_nonneg m)) (squareZeroShift_connective k T N (Int.natCast_nonneg (m + 1)))
    (splitBaseMap k T N m) (splitBaseMap_bijective k T N m)
  have := hΨ.isEquivalence hF
  obtain ⟨i⟩ := hR.nonempty_iso_comp hF hΨ hσ (by
    rw [← resolvedClass_comp, show S.bottom = splitSection k T N m ≫ S.incl ≫ S.toBase by
      rw [S.incl_toBase, ← Category.assoc, splitSection_commQuotientMap, Category.id_comp],
      Category.assoc, Category.assoc])
  have : σ.Full := Functor.Full.of_iso i
  exact hΦ.faithful_of_split hF hσ (h' T N)

end LanglandsSpectral

end
