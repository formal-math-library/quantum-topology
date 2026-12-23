import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceEdges
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LeftFibrationVertices
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Universal arrows to the ends of a slice from those to a section

Let `p : S ⟶ D` be a left fibration with a section `s` and `d₀` strongly initial in `D`.  The
arrows out of `s d₀` lie over `D` by a trivial fibration, and on them the end is naturally
equivalent to `p` followed by `s`.  So an arrow to the end of `a` is universal to the ends when
it is a universal arrow to `s` followed by the component at `a`; that component lies over an
identity and takes the image of the arrow out of `d₀` to the arrow of `a`.

## Main results

* `InfinityCat.MapEdge.homMk_map_comp_component`: naturality of the components of a homotopy.
* `InfinityCat.LeftLocalization.isUniversalArrow_sliceEnd_of_section`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace InfinityCat

namespace MapEdge

open LocalizationExistence (pairEdge homMk_square)

/-- **The components of a homotopy are natural** in the homotopy category. -/
theorem homMk_map_comp_component {K D : SSet.{u}} [Quasicategory D] {f g : K ⟶ D}
    (h : K ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) {x y : K _⦋0⦌}
    (e : SSet.Edge x y) :
    homMk (e.map f).toTruncated ≫ homMk (component h h₀ h₁ y).toTruncated =
      homMk (component h h₀ h₁ x).toTruncated ≫ homMk (e.map g).toTruncated := by
  let q : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) := Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1]))
    (by apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; rfl)
    (by apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; rfl)
  refine homMk_comp_eq_of_edge_eq (homMk_square h e q) ?_ ?_ ?_ ?_
  · refine (congrArg (fun φ : K ⟶ D => φ.app _ e.edge) h₀).symm.trans ?_
    exact congrArg (h.app _) (Prod.ext rfl (const_app_one (K := Δ[1]) _ e.edge))
  · exact component_eq_app_σ h y
  · exact component_eq_app_σ h x
  · refine (congrArg (fun φ : K ⟶ D => φ.app _ e.edge) h₁).symm.trans ?_
    exact congrArg (h.app _) (Prod.ext rfl (const_app_one (K := Δ[1]) _ e.edge))

end MapEdge

namespace LeftLocalization

open MapEdge (component)

variable {S D : SSet.{u}} [Quasicategory S] [Quasicategory D]

/-- **Universal arrows to the ends of the arrows out of the value of a section at a strongly
initial vertex** come from universal arrows to the section. -/
theorem isUniversalArrow_sliceEnd_of_section {p : S ⟶ D} (hp : leftFibrations p) {s : D ⟶ S}
    (hs : s ≫ p = 𝟙 D) {d₀ : D _⦋0⦌} (hd₀ : IsStronglyInitial d₀) {x : S _⦋0⦌}
    {a : (slice (s.app _ d₀)) _⦋0⦌} (e : SSet.Edge x ((sliceEnd (s.app _ d₀)).app _ a))
    (h : ∀ η : SSet.Edge (s.app _ (p.app _ ((sliceEnd (s.app _ d₀)).app _ a)))
        ((sliceEnd (s.app _ d₀)).app _ a),
      IsInvertibleEdge η → p.app _ η.edge = D.σ 0 (p.app _ ((sliceEnd (s.app _ d₀)).app _ a)) →
      (∀ ε : SSet.Edge d₀ (p.app _ ((sliceEnd (s.app _ d₀)).app _ a)),
        homMk (ε.map s).toTruncated ≫ homMk η.toTruncated = homMk (sliceEdge a).toTruncated) →
      ∀ e' : SSet.Edge x (s.app _ (p.app _ ((sliceEnd (s.app _ d₀)).app _ a))),
        homMk e'.toTruncated ≫ homMk η.toTruncated = homMk e.toTruncated →
          IsUniversalArrow s e') :
    IsUniversalArrow (sliceEnd (s.app _ d₀)) e := by
  let v := s.app _ d₀
  have hpv : p.app _ v = d₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) d₀
  let j : slice v ⟶ D := sliceEnd v ≫ p
  have hj : (MorphismProperty.monomorphisms SSet.{u}).rlp j := by
    change (MorphismProperty.monomorphisms SSet.{u}).rlp (sliceEnd v ≫ p)
    rw [← sliceMap_sliceEnd]
    exact MorphismProperty.comp_mem _ _ _ (rlp_sliceMap hp v)
      (rlp_sliceEnd_of_isStronglyInitial (hpv.symm ▸ hd₀))
  have : Quasicategory (slice v) := by
    have := (leftFibrations_sliceEnd v).innerFibration
    exact quasicategory_of_innerFibration (sliceEnd v)
  have hje : IsEquivalence j :=
    isEquivalence_of_trivialFibration j fun n => hj _ (MorphismProperty.monomorphisms.infer_property _)
  -- the identity is initial
  obtain ⟨i, hi, hie⟩ := exists_sliceEdge_eq (SSet.Edge.id v)
  have hji : j.app _ i = d₀ := (congrArg (p.app _) hi).trans hpv
  have hii : leftAnodyne (SSet.const i : (Δ[0] : SSet.{u}) ⟶ slice v) := by
    have h := ((leftFibrations.isStronglyInitial_app_iff_of_rlp hj i).1
      (hji.symm ▸ hd₀)).leftAnodyne
    rwa [SSet.yonedaEquiv_symm_zero] at h
  -- the homotopy from `j ≫ s` to the end, constant at the identity
  have := mono_const_vertex i
  obtain ⟨K, K₀, K₁, hK, hKi⟩ := hp.exists_homotopy_of_leftAnodyne
    (SSet.const i : (Δ[0] : SSet.{u}) ⟶ slice v) hii (j ≫ s) (sliceEnd v)
    (by rw [SSet.const_comp, SSet.const_comp]
        exact congrArg SSet.const ((congrArg (s.app _) hji).trans hi.symm))
    (by rw [Category.assoc, hs, Category.comp_id])
  have hz : ∀ z, p.app _ (component K K₀ K₁ z).edge = (SSet.Edge.id (j.app _ z)).edge := fun z => by
      change p.app _ (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ K)) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hK, lift_fst_assoc, Category.assoc,
        hs, Category.comp_id, SSet.const_comp]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => D.map φ.op _) (Subsingleton.elim _ _)
  have hη : ∀ z, IsInvertibleEdge (component K K₀ K₁ z) := fun z =>
    (isInvertibleEdge_iff_edge _).2 (hp.isInvertibleEdge_of_map
      ((hz z).symm ▸ (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id _)))
  have hKc : (component K K₀ K₁ i).edge = (SSet.Edge.id v).edge := by
    have e₁ := congrArg (fun φ => lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ φ) hKi
    simp only [lift_whiskerRight_assoc, SSet.const_comp, lift_fst_assoc] at e₁
    change SSet.yonedaEquiv (lift (SSet.const i) (𝟙 Δ[1]) ≫ K) = _
    rw [show lift (SSet.const i) (𝟙 Δ[1]) ≫ K = SSet.const v from (Eq.trans (by simp)
      (e₁.trans (congrArg SSet.const ((SSet.const_app_vertex _ _).trans (congrArg (s.app _) hji)))))]
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => S.map φ.op v) (Subsingleton.elim _ _)
  -- the triangle at `a`
  obtain ⟨ε⟩ := IsStronglyInitial.nonempty_edge
    ((leftFibrations.isStronglyInitial_app_iff_of_rlp hj i).1 (hji.symm ▸ hd₀)) a
  let ε₀ : SSet.Edge d₀ (p.app _ ((sliceEnd v).app _ a)) := (ε.map j).ofEq hji rfl
  let η := component K K₀ K₁ a
  have htri : homMk (ε₀.map s).toTruncated ≫ homMk η.toTruncated =
      homMk (sliceEdge a).toTruncated := by
    obtain ⟨s₁⟩ := nonempty_compStruct_upper ε
    obtain ⟨s₂⟩ := nonempty_compStruct_lower ε
    have key : ∀ {w y t b : S _⦋0⦌} (α : SSet.Edge v w) (β : SSet.Edge w t) (η₀ : SSet.Edge y w)
        (εF : SSet.Edge y b) (ηa : SSet.Edge b t) (σ δ : SSet.Edge v t) (ε' : SSet.Edge v b),
        w = v → y = v → α.edge = (SSet.Edge.id v).edge → η₀.edge = (SSet.Edge.id v).edge →
        εF.edge = ε'.edge → SSet.Edge.CompStruct α β δ →
        SSet.Edge.CompStruct (SSet.Edge.id v) σ δ →
        homMk εF.toTruncated ≫ homMk ηa.toTruncated = homMk η₀.toTruncated ≫ homMk β.toTruncated →
        homMk ε'.toTruncated ≫ homMk ηa.toTruncated = homMk σ.toTruncated := by
      intro w y t b α β η₀ εF ηa σ δ ε' hw hy hα hη₀ hεF c c' hsq
      subst hw hy
      obtain rfl : α = SSet.Edge.id _ := SSet.Edge.ext hα
      obtain rfl : η₀ = SSet.Edge.id _ := SSet.Edge.ext hη₀
      obtain rfl : εF = ε' := SSet.Edge.ext hεF
      have e₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨c⟩
      have e₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨c'⟩
      refine hsq.trans (e₁.trans (e₂.symm.trans ?_))
      exact (congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id
        (V := (truncation 2).obj S) v)).trans (Category.id_comp _)
    exact key _ _ _ _ _ _ _ _ hi (congrArg (s.app _) hji) hie hKc rfl s₁ s₂
      (MapEdge.homMk_map_comp_component K K₀ K₁ ε)
  -- the composite with the inverse of the component
  obtain ⟨I⟩ := (hη a).nonempty_invStruct
  have hinv : homMk I.inv.toTruncated ≫ homMk η.toTruncated = 𝟙 _ :=
    (Truncated.HomotopyCategory.homMk_comp_homMk I.invHomId.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj S) _)
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq (homMk e.toTruncated ≫ homMk I.inv.toTruncated)
  have hee : homMk e'.toTruncated ≫ homMk η.toTruncated = homMk e.toTruncated :=
    (congrArg (· ≫ homMk η.toTruncated) he').trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hinv).trans (Category.comp_id _)))
  have hu : IsUniversalArrow s e' := by
    refine h η (hη a) ((hz a).trans rfl) (fun ε₁ => ?_) e' hee
    obtain ⟨c⟩ := IsStronglyInitial.nonempty_compStruct hd₀ ε₁ (SSet.Edge.id _) ε₀
    refine Eq.trans (congrArg (· ≫ _) ?_) htri
    refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_comp_homMk (c.map s).toTruncated)
    rw [Edge.map_id]
    exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
      (V := (truncation 2).obj S) _)).trans (Category.comp_id _)).symm
  have hu' : IsUniversalArrow (j ≫ s) (d := a) e' := hu.comp_of_compStruct
    (isUniversalArrow_id_of_isHomotopyEquivalence j fun z =>
      isFullyFaithful_iff.1 hje.isFullyFaithful_mapSpace a z)
    ((Edge.map_id (j.app _ a) s).symm ▸ Edge.CompStruct.compId e')
  exact hu'.of_isInvertibleTransformation K₀ K₁
    (fun z => isInvertibleEdge_of_edge_eq (f := component K K₀ K₁ z) rfl (hη z)) (η := η) rfl hee

end LeftLocalization

end InfinityCat

end
