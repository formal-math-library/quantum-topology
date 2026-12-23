import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.Charts
import Canon.Lemmas.LanglandsStatement.LocalSystems.FirstOrderPoints

/-!
# Maps of schemes as families of maps on affine points

A map of schemes over a ring is the same as a natural family of maps on the points with values in
algebras. The two points given by a point of the first neighbourhood of the diagonal are close.

## Main results

* `AlgebraicGeometry.hom_ext_affinePoints`, `AlgebraicGeometry.exists_hom_affinePoints`.
* `AlgebraicGeometry.isClose_firstOver`: the two projections give close points.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {W Z : Over (Spec (CommRingCat.of k))}

/-- A scheme over a ring is covered by affine open subschemes over it. -/
theorem exists_affineChart (x : W.left) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S)
      (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ W),
      IsOpenImmersion j.left ∧ x ∈ Set.range j.left := by
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (TopologicalSpace.Opens.mem_top x)
  let g : CommRingCat.of k ⟶ Γ(W.left, V) :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ W.hom.appLE ⊤ V (fun _ _ => trivial)
  let _ : Algebra k Γ(W.left, V) := g.hom.toAlgebra
  have hι : hV.fromSpec ≫ W.hom = Spec.map (CommRingCat.ofHom (algebraMap k Γ(W.left, V))) := by
    change _ = Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ W.hom.appLE ⊤ V _)
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec W.hom (isAffineOpen_top _) hV _).symm
  refine ⟨Γ(W.left, V), inferInstance, inferInstance, Over.homMk hV.fromSpec hι,
    inferInstanceAs (IsOpenImmersion hV.fromSpec), ?_⟩
  change x ∈ Set.range hV.fromSpec
  rw [hV.range_fromSpec]
  exact hxV

/-- **Maps that agree on all points with values in algebras are equal.** -/
theorem hom_ext_affinePoints {m m' : W ⟶ Z}
    (h : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ W), w ≫ m = w ≫ m') : m = m' := by
  choose S _ _ j hj hx using exists_affineChart (W := W)
  let 𝒰 : W.left.OpenCover := Scheme.Cover.mkOfCovers W.left (fun x => Spec (.of (S x)))
    (fun x => (j x).left) (fun x => ⟨x, hx x⟩) hj
  exact Over.OverMorphism.ext (Scheme.Cover.hom_ext 𝒰 _ _ fun (x : W.left) =>
    congrArg Over.Hom.left (h (S x) (j x)))

/-- **A natural family of maps on points with values in algebras is a map of schemes.** -/
theorem exists_hom_affinePoints
    (F : ∀ (T : Type u) [CommRing T] [Algebra k T],
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ W) → ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Z))
    (hF : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
      (φ : T →ₐ[k] T') (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ W),
      algHomEquivSpec φ ≫ F T w = F T' (algHomEquivSpec φ ≫ w)) :
    ∃ m : W ⟶ Z, ∀ (T : Type u) [CommRing T] [Algebra k T]
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ W), w ≫ m = F T w := by
  choose S _ _ j hj hx using exists_affineChart (W := W)
  let 𝒰 : W.left.OpenCover := Scheme.Cover.mkOfCovers W.left (fun x => Spec (.of (S x)))
    (fun x => (j x).left) (fun x => ⟨x, hx x⟩) hj
  let g : ∀ x, Spec (.of (S x)) ⟶ Z.left := fun x => (F (S x) (j x)).left
  have haux : ∀ x y : W.left, pullback.fst (j x).left (j y).left ≫ g x =
      pullback.snd (j x).left (j y).left ≫ g y := fun x y => by
    let V : Over (Spec (CommRingCat.of k)) :=
      Over.mk (pullback.fst (j x).left (j y).left ≫ ((Spec (.of (S x))).asOver (Spec (.of k))).hom)
    let u₁ : V ⟶ (Spec (.of (S x))).asOver (Spec (.of k)) :=
      Over.homMk (pullback.fst (j x).left (j y).left) rfl
    let u₂ : V ⟶ (Spec (.of (S y))).asOver (Spec (.of k)) :=
      Over.homMk (pullback.snd (j x).left (j y).left) (by
        change _ = pullback.fst (j x).left (j y).left ≫ _
        rw [← Over.w (j x), ← Over.w (j y)]
        exact ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ W.hom) pullback.condition.symm)).trans (Category.assoc _ _ _))
    have hu : u₁ ≫ j x = u₂ ≫ j y := Over.OverMorphism.ext pullback.condition
    refine congrArg Over.Hom.left (hom_ext_affinePoints (W := V)
      (m := u₁ ≫ F (S x) (j x)) (m' := u₂ ≫ F (S y) (j y)) fun T _ _ w => ?_)
    obtain ⟨φ, hφ⟩ := algHomEquivSpec.surjective (w ≫ u₁)
    obtain ⟨ψ, hψ⟩ := algHomEquivSpec.surjective (w ≫ u₂)
    rw [← Category.assoc, ← Category.assoc, ← hφ, ← hψ, hF, hF, hφ, hψ, Category.assoc,
      Category.assoc, hu]
  have hcompat : ∀ x y : 𝒰.I₀, pullback.fst (𝒰.f x) (𝒰.f y) ≫ g x = pullback.snd _ _ ≫ g y :=
    haux
  let m : W ⟶ Z := Over.homMk (Scheme.Cover.glueMorphisms 𝒰 g hcompat)
    (Scheme.Cover.hom_ext 𝒰 _ _ fun (x : W.left) => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Z.hom) (Scheme.Cover.ι_glueMorphisms 𝒰 _ hcompat x)).trans
        ((Over.w (F (S x) (j x))).trans (Over.w (j x)).symm)))
  have hm : ∀ x : W.left, j x ≫ m = F (S x) (j x) := fun x =>
    Over.OverMorphism.ext (Scheme.Cover.ι_glueMorphisms 𝒰 g hcompat x)
  refine ⟨m, fun T _ _ w => hom_ext_away fun z => ?_⟩
  obtain ⟨r, hr, f, hf⟩ := DeRhamCrystal.exists_away (j (w.left z)) w z (hx _)
  exact ⟨r, hr, by rw [← Category.assoc, hF, ← hf, Category.assoc, hm, hF]⟩

/-- The ideal of the diagonal vanishes on a reduced scheme where its square does, so the two
projections agree there. -/
private theorem comp_fst_eq_comp_snd {X S Y : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [IsReduced Y]
    (g : Y ⟶ pullback f f) [QuasiCompact g] (h : (pullback.diagonal f).ker ^ 2 ≤ g.ker) :
    g ≫ pullback.fst f f = g ≫ pullback.snd f f := by
  have hle : (pullback.diagonal f).ker ≤ g.ker := fun U a ha => by
    have h' := h U (by
      rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
      exact Ideal.pow_mem_pow ha 2)
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker, map_pow] at h'
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
    exact IsNilpotent.eq_zero ⟨2, h'⟩
  rw [← IsClosedImmersion.lift_fac (pullback.diagonal f) g hle, Category.assoc, Category.assoc,
    pullback.diagonal_fst, pullback.diagonal_snd]

open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd) in
/-- **The two points of a point of the first neighbourhood of the diagonal are close.** -/
theorem isClose_firstOver {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {T : Type u}
    [CommRing T] [Algebra k T] (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X) :
    IsClose (c ≫ firstSnd X) (c ≫ firstFst X) := by
  let r : Spec (.of (T ⧸ nilradical T)) ⟶ Spec (.of T) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ k (nilradical T)).toRingHom)
  let c' : Spec (.of T) ⟶ Scheme.diagonalNeighbourhood X.hom 1 := c.left
  let γ : Spec (.of (T ⧸ nilradical T)) ⟶ pullback X.hom X.hom :=
    (r ≫ c') ≫ Scheme.diagonalNeighbourhood.ι X.hom 1
  have : _root_.IsReduced (T ⧸ nilradical T) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have : IsAffineHom (γ ≫ pullback.fst X.hom X.hom ≫ X.hom) := isAffineHom_of_isAffine _
  have : IsAffineHom γ := IsAffineHom.of_comp γ (pullback.fst X.hom X.hom ≫ X.hom)
  have h := comp_fst_eq_comp_snd X.hom γ
    ((Scheme.diagonalNeighbourhood.exists_comp_ι_eq_iff X.hom 1 γ).1 ⟨r ≫ c', rfl⟩)
  refine Over.OverMorphism.ext ?_
  change r ≫ c' ≫ Scheme.diagonalNeighbourhood.snd X.hom 1 =
    r ≫ c' ≫ Scheme.diagonalNeighbourhood.fst X.hom 1
  rw [Scheme.diagonalNeighbourhood.snd, Scheme.diagonalNeighbourhood.fst, ← Category.assoc,
    ← Category.assoc, ← Category.assoc, ← Category.assoc]
  exact h.symm

end AlgebraicGeometry
