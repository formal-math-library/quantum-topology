import Canon.Lemmas.AffineGroup.Torsor.Model
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.FiniteType
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.TorsorFibres
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ClassifyingStageZero
import Canon.Lemmas.LanglandsSpectral.SL.SmallTorsors
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors

/-!
# A small set of points of a classifying stack reaches all of its points

The points of `pt/H` over an ordinary algebra are the torsors, a small set up to isomorphism.  A
torsor is defined over an algebra of finite type, and a map from such an algebra to `π₀` of an
animated algebra comes from an edge out of the Koszul algebra of a presentation, over which points
lift uniquely.  So the points over the Koszul algebras reach every point.

## Main results

* `LanglandsSpectral.small_π₀_fibre_discreteVertex`: points over an ordinary algebra.
* `LanglandsSpectral.exists_generators_classifyingStack`: the generators.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat CommDGAlgCat DerivedGeometry HopfAlgebra
open SSet (leftFibrations hoObj edgeClass)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A map to an object isomorphic to its source is invertible when the composite is the
identity. -/
theorem isIso_of_comp_iso_eq_id {X Y : CommAlgCat.{u} k} {f : X ⟶ Y} {i : Y ≅ X}
    (h : f ≫ i.hom = 𝟙 X) : IsIso f :=
  ⟨i.hom, h, by rw [← cancel_mono i.hom, Category.assoc, h, Category.comp_id, Category.id_comp]⟩

/-- The first coordinate of a map of fibre products at a point. -/
theorem fst_app_pullback_map {W X Y Z S T : SSet.{u + 1}} {f₁ : W ⟶ S} {f₂ : X ⟶ S} {g₁ : Y ⟶ T}
    {g₂ : Z ⟶ T} (i₁ : W ⟶ Y) (i₂ : X ⟶ Z) (i₃ : S ⟶ T) (e₁ : f₁ ≫ i₃ = i₁ ≫ g₁)
    (e₂ : f₂ ≫ i₃ = i₂ ≫ g₂) (t : (pullback f₁ f₂) _⦋0⦌) :
    (pullback.fst g₁ g₂).app _ ((pullback.map f₁ f₂ g₁ g₂ i₁ i₂ i₃ e₁ e₂).app _ t) =
      i₁.app _ ((pullback.fst f₁ f₂).app _ t) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
    (f := g₁) (g := g₂) _ _ _) (op ⦋0⦌)) t

section Torsors

variable {Y : Over (animatedAlgebras k : SSet.{u + 1})}
  (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Y)

/-- The image of a torsor lies over its algebra. -/
theorem hom_app_torsorPoint (a : LocallyTrivialTorsor k H) :
    Y.hom.app _ (ψ.left.app (op ⦋0⦌) (ComposableArrows.mk₀ a)) = discreteVertex a.base :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ψ) (op ⦋0⦌)) _).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
      ((nerveMap_app_mk₀ (LocallyTrivialTorsor.forget k H) a).trans
        (ComposableArrows.ext₀ rfl)))

/-- A map of torsors gives a transport of their images along the map of algebras. -/
theorem transports_torsorPoint {a b : LocallyTrivialTorsor k H} (f : a ⟶ b)
    {x : (pullback Y.hom (SSet.const (X := Δ[0]) (discreteVertex a.base))) _⦋0⦌}
    (hx : (pullback.fst _ _ : _ ⟶ Y.left).app _ x =
      ψ.left.app (op ⦋0⦌) (ComposableArrows.mk₀ a))
    {y : (pullback Y.hom (SSet.const (X := Δ[0]) (discreteVertex b.base))) _⦋0⦌}
    (hy : (pullback.fst _ _ : _ ⟶ Y.left).app _ y =
      ψ.left.app (op ⦋0⦌) (ComposableArrows.mk₀ b)) :
    Transports (W := Y) (edgeClass (discreteEdge f.base)) x y :=
  Transports.of_edge (W := Y) (discreteEdge f.base)
    (((nerve.edgeMk f).map ψ.left).ofEq hx.symm hy.symm)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ψ) (op ⦋1⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
        ((CategoryTheory.nerveMap_app_mk₁ (LocallyTrivialTorsor.forget k H) f).trans
          (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))))

/-- Every point over an ordinary algebra is joined to the image of a torsor when the map of
torsors is a weak equivalence on the fibre. -/
theorem exists_torsor_point (R : CommAlgCat.{u} k)
    (hψ : HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm R))
        Y.hom (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (y : (pullback Y.hom (SSet.const (X := Δ[0]) (discreteVertex R))) _⦋0⦌) :
    ∃ (T : AffineTorsor k H R) (hT : T.IsLocallyTrivial)
      (x : (pullback Y.hom (SSet.const (X := Δ[0]) (discreteVertex R))) _⦋0⦌),
      (pullback.fst _ _ : _ ⟶ Y.left).app _ x =
          ψ.left.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨R, T, hT⟩ : LocallyTrivialTorsor k H)) ∧
        SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨t, ht⟩ := hψ.bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective t
  rw [SSet.mapπ₀_mk] at ht
  obtain ⟨a, ha⟩ : ∃ a : LocallyTrivialTorsor k H,
      (pullback.fst (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm R))).app (op ⦋0⦌) t =
          (ComposableArrows.mk₀ a : (ClassicalPrestack.torsors k H).points _⦋0⦌) :=
    ⟨_, (nerveEquiv.symm_apply_apply _).symm⟩
  have hbase : a.base = R := by
    have h := InfinityCat.hom_app_fst
      (W := Over.mk (ClassicalPrestack.torsors k H).pointsProjection) t
    exact congrArg nerveEquiv ((congrArg
      ((ClassicalPrestack.torsors k H).pointsProjection.app (op ⦋0⦌)) ha.symm).trans h)
  obtain ⟨B, T, hT⟩ := a
  obtain rfl : B = R := hbase
  refine ⟨T, hT, _, ?_, ht⟩
  exact (fst_app_pullback_map ..).trans (congrArg (fun v => ψ.left.app (op ⦋0⦌) v) ha)

end Torsors

variable [CharZero k] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- **The points of a classifying stack over an ordinary algebra form a small set** up to
equivalence. -/
theorem small_π₀_fibre_discreteVertex [Algebra.FiniteType k H] (hη : IsClassifyingStack k H η)
    (R : CommAlgCat.{u} k) :
    Small.{u} (SSet.π₀ (pullback Z.obj.hom (SSet.const (X := Δ[0]) (discreteVertex R)))) := by
  have := animatedAlgebras.quasicategory k
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  obtain ⟨ψ, -, hψ⟩ := exists_torsorsMap_fibrewise (isEquivalence_toAnimated k) hη
    (isInitialOver_torsorArrows_of_finiteType hη)
  obtain ⟨D, d, hd⟩ := exists_torsorCode (k := k) (H := H) (B := R)
  have hpt : ∀ a : LocallyTrivialTorsor k H,
      ∃ x : (pullback Z.obj.hom (SSet.const (X := Δ[0]) (discreteVertex a.base))) _⦋0⦌,
        (pullback.fst _ _ : _ ⟶ Z.obj.left).app _ x =
          ψ.left.app (op ⦋0⦌) (ComposableArrows.mk₀ a) :=
    fun a => exists_fibre_point (W := Z.obj) _ (hom_app_torsorPoint ψ a)
  let S : Type u := {x : D // ∃ (T : AffineTorsor k H R) (_ : T.IsLocallyTrivial), d T = x}
  choose T₀ hT₀ hd₀ using fun s : S => s.2
  choose x₀ hx₀ using fun s : S => hpt ⟨R, T₀ s, hT₀ s⟩
  refine small_of_surjective (f := fun s : S => SSet.π₀.mk (x₀ s)) fun c => ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨T, hT, x, hx, hxy⟩ := exists_torsor_point ψ R (hψ R) y
  let s : S := ⟨d T, T, hT, rfl⟩
  obtain ⟨m⟩ := hd (T₀ s) T (hd₀ s)
  refine ⟨s, Eq.trans ?_ hxy⟩
  let f : (⟨R, T₀ s, hT₀ s⟩ : LocallyTrivialTorsor k H) ⟶ ⟨R, T, hT⟩ := ⟨𝟙 R, m⟩
  have hE : discreteEdge (𝟙 R) = SSet.Edge.id (discreteVertex R) := SSet.Edge.ext
    ((congrArg (fun e : SSet.Edge _ _ => (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) e.edge)
      (nerve.edgeMk_id R)).trans ((congrArg
        ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) (SSet.Edge.id_edge _)).trans
          ((SSet.σ_naturality_apply _ 0 _).trans (SSet.Edge.id_edge _).symm)))
  have hid : edgeClass (discreteEdge (𝟙 R)) = 𝟙 (hoObj (discreteVertex R)) :=
    (congrArg edgeClass hE).trans (HomotopyCategory.homMk_id _)
  exact (transports_id_iff (W := Z.obj) Z.property).1
    (hid ▸ transports_torsorPoint ψ f (hx₀ s) hx)

/-- **The points of a classifying stack over a Koszul algebra form a small set** up to
equivalence. -/
theorem small_π₀_fibre_koszulVertex [Algebra.FiniteType k H] (hη : IsClassifyingStack k H η)
    {ι : Type} (l : List (MvPolynomial ι k)) :
    Small.{u} (SSet.π₀ (pullback Z.obj.hom (SSet.const (X := Δ[0]) (koszulVertex l)))) := by
  have := animatedAlgebras.quasicategory k
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  obtain ⟨r, hr⟩ := exists_edge_discreteVertex (koszulVertex l) (𝟙 _)
  have hr' : IsIso (edgeMap (animatedAlgebras.piZero k) r) :=
    isIso_of_comp_iso_eq_id hr
  have := small_π₀_fibre_discreteVertex hη
    (pointRing (animatedAlgebras.piZero k) (𝟙 _) (koszulVertex l))
  choose y hy using Transports.exists_right (W := Z.obj) Z.property (edgeClass r)
  choose rep hrep using SSet.π₀.mk_surjective
    (X := pullback Z.obj.hom (SSet.const (X := Δ[0]) (koszulVertex l)))
  refine small_of_injective (f := fun c => SSet.π₀.mk (y (rep c))) fun c c' h => ?_
  refine (hrep c).symm.trans (Eq.trans ?_ (hrep c'))
  exact π₀_mk_eq_of_isIso_edgeMap hη r hr' (hy (rep c))
    ((hy (rep c')).congr (W := Z.obj) Z.property rfl h.symm)

/-- **A small set of points of a classifying stack reaches every point.** -/
theorem exists_generators_classifyingStack [Algebra.FiniteType k H]
    (hη : IsClassifyingStack k H η) :
    ∃ (ι : Type u) (u : ι → Z.points _⦋0⦌), ∀ z, ∃ i, Nonempty (SSet.Edge (u i) z) := by
  have := animatedAlgebras.quasicategory k
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  obtain ⟨ψ, -, hψ⟩ := exists_torsorsMap_fibrewise (isEquivalence_toAnimated k) hη
    (isInitialOver_torsorArrows_of_finiteType hη)
  have hsmall : ∀ x : Σ n : ℕ, List (MvPolynomial (Fin n) k),
      Small.{u} (SSet.π₀ (pullback Z.obj.hom (SSet.const (X := Δ[0]) (koszulVertex x.2)))) :=
    fun x => small_π₀_fibre_koszulVertex hη x.2
  let J := Σ x : Σ n : ℕ, List (MvPolynomial (Fin n) k),
    SSet.π₀ (pullback Z.obj.hom (SSet.const (X := Δ[0]) (koszulVertex x.2)))
  choose rep hrep using fun j : J => SSet.π₀.mk_surjective j.2
  let v : J → Z.points _⦋0⦌ := fun j => (pullback.fst _ _ : _ ⟶ Z.obj.left).app _ (rep j)
  refine ⟨Shrink.{u} J, fun i => v ((equivShrink J).symm i), fun z => ?_⟩
  obtain ⟨Y, hY⟩ := exists_fibre_point (W := Z.obj) (u := Z.proj.app _ z) z rfl
  -- the torsor under the point
  generalize Z.proj.app _ z = A at Y hY ⊢
  obtain ⟨rA, hrA⟩ := exists_edge_discreteVertex A (𝟙 _)
  have hrA' : IsIso (edgeMap (animatedAlgebras.piZero k) rA) :=
    isIso_of_comp_iso_eq_id hrA
  obtain ⟨y₀, hy₀⟩ := Transports.exists_right (W := Z.obj) Z.property (edgeClass rA) Y
  obtain ⟨T, hT, x, hx, hxy⟩ := exists_torsor_point ψ
    (pointRing (animatedAlgebras.piZero k) (𝟙 _) A) (hψ _) y₀
  -- its model over an algebra of finite type
  obtain ⟨R₀, _, _, hR₀, i₀, T₁, ⟨a₁⟩⟩ := T.exists_finiteType_model
  obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hR₀
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker p)
  have hl : ∀ q ∈ s.toList, p q = 0 := fun q hq =>
    (RingHom.mem_ker (f := p)).1 (hs ▸ Submodule.subset_span (Finset.mem_toList.1 hq))
  obtain ⟨e, he⟩ := exists_edge_koszul s.toList (isEquivalence_toAnimated k) A (i₀.comp p)
    fun q hq => (congrArg i₀ (hl q hq)).trans (map_zero i₀)
  obtain ⟨g, hg⟩ := exists_algHom_comp_eq hp (koszulClasses s.toList) fun q hq => by
    have hq' : q ∈ Submodule.span (MvPolynomial (Fin n) k) (s : Set (MvPolynomial (Fin n) k)) :=
      hs ▸ (RingHom.mem_ker (f := p)).2 hq
    exact RingHom.mem_ker.1 ((Submodule.span_le (p := RingHom.ker (koszulClasses s.toList))).2
      (fun a ha => RingHom.mem_ker.2 (koszulClasses_eq_zero _ (Finset.mem_toList.2 ha))) hq')
  let K := koszulVertex s.toList
  let θ := edgeMap (animatedAlgebras.piZero k) e
  have hθ : ∀ b, i₀ b = θ.hom (g b) := fun b => by
    obtain ⟨q, rfl⟩ := hp b
    exact ((AlgHom.congr_fun he q).symm).trans
      (congrArg θ.hom (AlgHom.congr_fun hg q).symm)
  obtain ⟨m, -, -⟩ := (T₁.baseChangeHom g).existsUnique_extend (χ := θ.hom) (χ' := i₀) hθ a₁
  let t₂ : LocallyTrivialTorsor k H :=
    ⟨pointRing (animatedAlgebras.piZero k) (𝟙 _) K, T₁.baseChange g,
      AffineTorsor.isLocallyTrivial_of_smooth _⟩
  let f : t₂ ⟶ ⟨pointRing (animatedAlgebras.piZero k) (𝟙 _) A, T, hT⟩ := ⟨θ, m⟩
  obtain ⟨x₂, hx₂⟩ := exists_fibre_point (W := Z.obj) _ (hom_app_torsorPoint ψ t₂)
  -- its point over the Koszul algebra
  obtain ⟨r, hr⟩ := exists_edge_discreteVertex K (𝟙 _)
  have hr' : IsIso (edgeMap (animatedAlgebras.piZero k) r) :=
    isIso_of_comp_iso_eq_id hr
  obtain ⟨w, hw⟩ := exists_transports_of_isIso_edgeMap hη
    ⟨koszul s.toList, isSemifree_koszul s.toList⟩ r hr' x₂
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (edgeClass r ≫ edgeClass (discreteEdge θ))
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (edgeClass e ≫ edgeClass rA)
  have hab : edgeClass r ≫ edgeClass (discreteEdge θ) = edgeClass e ≫ edgeClass rA := by
    obtain ⟨c₁⟩ := (TwoCells.nonempty_compStruct_iff r (discreteEdge θ) a).2 ha.symm
    obtain ⟨c₂⟩ := (TwoCells.nonempty_compStruct_iff e rA b).2 hb.symm
    refine ha.symm.trans ((edgeClass_eq_of_edgeMap_piZero_eq a b ?_).trans hb)
    rw [← edgeMap_comp _ c₁, ← edgeMap_comp _ c₂, ← cancel_mono (discreteRingIso _).hom,
      Category.assoc, edgeMap_discreteEdge, Category.assoc, hrA, ← Category.assoc, hr,
      Category.id_comp, Category.comp_id]
  obtain ⟨y₁, hy₁⟩ := Transports.exists_right (W := Z.obj) Z.property (edgeClass e) w
  have h₂ : Transports (W := Z.obj) (edgeClass e ≫ edgeClass rA) w y₀ :=
    (congrArg (fun c => Transports (W := Z.obj) c w y₀) hab).mp
      ((hw.trans (W := Z.obj) Z.property
        (transports_torsorPoint ψ f hx₂ hx)).congr (W := Z.obj) Z.property rfl hxy)
  have key := π₀_mk_eq_of_isIso_edgeMap hη rA hrA'
    (hy₁.div' (W := Z.obj) Z.property h₂ rfl) hy₀
  -- its generator
  let j : J := ⟨⟨n, s.toList⟩, SSet.π₀.mk w⟩
  obtain ⟨ε, -, -, -⟩ := hy₁.congr (W := Z.obj) Z.property (hrep j).symm key
  exact ⟨equivShrink J j, (congrArg (fun i => Nonempty (SSet.Edge (v i) z))
    ((equivShrink J).symm_apply_apply j)).mpr ⟨ε.ofEq rfl hY⟩⟩

end LanglandsSpectral

end
