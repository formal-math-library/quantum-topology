import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.FurtherNotions.OneMember
import Canon.Lemmas.Topology.Conical.Exhaustive

/-!
# Diagrams of embeddings into a manifold as strict cocones

A diagram of objects over a `B`-manifold `M` that consists of embeddings is an ordinary functor to
singular manifolds with an ordinary cocone to `M`, whose legs have the same images as the objects.
This holds for the pieces of a collar gluing, which is a product over the open interval.

## Main definitions and results

* `FurtherNotions.CollarCocone.manifold`, `FurtherNotions.CollarCocone.point`: the singular manifold of an
  object of the `∞`-category of `B`-manifolds, and its points.
* `FurtherNotions.CollarCocone.exists_strictCocone`: the cocone.
* `FurtherNotions.CollarCocone.exists_homeomorph`: the product structure over the open interval.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Set BManifold
open Topology.SnglrFam (SendsPoint HomSimplex IsOverPt)
open FurtherNotions.OneMember

noncomputable section

namespace FurtherNotions.CollarCocone

/-- The points in the images of an edge of families with one member. -/
theorem exists_sendsPoint_iff {X : SnglrInfty} {N : SnglrFam} (hN : N.card = 1)
    {i : Fin N.card} (a : X ⟶ N.mem i) {b : snglrTensorNerve _⦋1⦌}
    (hb : b = (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (single.map a)))
    (h : b.obj ⟨⟨1⟩⟩ = N) (x : (N.mem i).space.carrier) :
    (∃ r, SendsPoint ((CoherentNerve.underlying b).map
        (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) ≫
          eqToHom h) r ⟨i, x⟩) ↔
      x ∈ range fun z => a.1 (0, z) := by
  obtain ⟨y, rfl⟩ : ∃ y : SnglrInfty, N = SnglrFam.single y :=
    ⟨_, SnglrFam.eq_single_of_card_eq_one N hN⟩
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst hb
  have hg : (CoherentNerve.underlying ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (single.map a)))).map
        (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) ≫ eqToHom h =
          single.map a :=
    (Category.comp_id _).trans (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)
  rw [hg]
  exact ⟨fun ⟨⟨_, r⟩, _, hr⟩ => ⟨r, hr⟩, fun ⟨r, hr⟩ => ⟨⟨(0 : Fin 1), r⟩, rfl, hr⟩⟩

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌)

/-- The singular manifold of an object of the `∞`-category of `B`-manifolds. -/
def manifold : SnglrInfty :=
  (familyOf M.1).mem (uniqueMember M).default

/-- The family of a manifold over the point has one member. -/
theorem card_familyOf : (familyOf M.1).card = 1 :=
  (SnglrFam.isOverPt_of_mem M.2).card ⟨0⟩

/-- That member, as a family of its own, is the family again. -/
theorem single_manifold : single.obj (manifold M) = familyOf M.1 :=
  single_mem (card_familyOf M) _

/-- A point of the singular manifold as a point of the object. -/
def point : C((manifold M).space.carrier, Points M) :=
  ⟨fun x => ⟨(uniqueMember M).default, x⟩, continuous_sigmaMk
    (σ := fun i : Fin (familyOf M.1).card => ((familyOf M.1).mem i).space.carrier)⟩

/-- The forgetful map to families of singular manifolds. -/
abbrev toFam : mfldTensor B P ⟶ snglrTensorNerve :=
  alongMembers.toBase _ _ _

variable {M} {J : Type 1} [Category.{0} J] {d : nerve J ⟶ altSliceOver (SSet.yonedaEquiv.symm M)}

/-- Maps into the nerve of families are determined in the coherent nerve. -/
theorem ofNerve_cancel {K : SSet.{1}} {s t : K ⟶ nerve SnglrFam}
    (h : s ≫ CoherentNerve.ofNerve SnglrFam = t ≫ CoherentNerve.ofNerve SnglrFam) : s = t := by
  ext d x
  exact CoherentNerve.ofNerve_app_injective SnglrFam d
    (congrArg (fun φ : K ⟶ SimplicialNerve SnglrFam => φ.app d x) h)

/-- The value of the cocone of a diagram of objects over `M` at an index is the edge to `M` that
its object is. -/
theorem app_cocone_eq_overEdge {K : SSet.{1}} {d : K ⟶ altSliceOver (SSet.yonedaEquiv.symm M)}
    (U : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const U) (𝟙 Δ[1]) ≫ (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
        (underlying (mfldTensor.proj B P)).ι) = (overEdge M (d.app _ U)).1 := by
  refine Eq.trans ?_ (congrArg Subtype.val (?_ : (altSliceOver.cocone M).app (op ⦋1⦌)
    (d.app _ (K.σ 0 U),
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = overEdge M (d.app _ U)))
  · exact component_eq_app_σ _ U
  · let z : (Δ[0] : SSet.{1}) _⦋1⦌ :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
    have h := congrArg (fun φ : Δ[0] ⊗ Δ[1] ⟶ (underlying (mfldTensor.proj B P) : SSet.{1}) =>
      φ.app (op ⦋1⦌) (z, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
        (altSliceOver.yonedaEquiv_symm_whiskerRight_cocone M (d.app _ U))
    refine Eq.trans ?_ h
    change (altSliceOver.cocone M).app (op ⦋1⦌) (_, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      (altSliceOver.cocone M).app (op ⦋1⦌) ((SSet.yonedaEquiv.symm (d.app _ U)).app (op ⦋1⦌) z,
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    refine congrArg (fun x => (altSliceOver.cocone M).app (op ⦋1⦌)
      (x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
        ((NatTrans.naturality_apply d (SimplexCategory.σ (0 : Fin 1)).op U).trans ?_)
    exact congrArg (fun e : ⦋1⦌ ⟶ ⦋0⦌ => (altSliceOver (SSet.yonedaEquiv.symm M)).map e.op
      (d.app _ U)) (Subsingleton.elim _ _)

/-- A cocone of embeddings into a manifold ends at its family. -/
theorem ι₁_eq_of_comp_ofNerve {s : nerve J ⊗ Δ[1] ⟶ nerve SnglrFam}
    (hs : s ≫ CoherentNerve.ofNerve SnglrFam =
      ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι) ≫ toFam) :
    ι₁ ≫ s = SSet.const (nerveEquiv.symm (familyOf M.1)) := by
  have e₁ : ι₁ ≫ (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι =
      SSet.const M.1 := by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, altSliceOver.ι₁_cocone, SSet.const_comp,
      SSet.comp_const]
    rfl
  apply ofNerve_cancel
  refine (Category.assoc _ _ _).trans ((congrArg (fun t => ι₁ ≫ t) hs).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ toFam) e₁)).trans ?_
  refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
  exact congrArg SSet.const (SnglrFam.eq_ofNerve_mk₀ (toFam.app _ M.1))

/-- The edge to `M` of an index is the edge of the leg of the cocone of embeddings. -/
theorem base_overEdge_eq {pt : SnglrFam} {G : J ⥤ SnglrFam}
    {leg : G ⟶ (CategoryTheory.Functor.const _).obj pt}
    (hs : nerveHomotopy leg ≫ CoherentNerve.ofNerve SnglrFam =
      ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι) ≫ toFam)
    (U : J) :
    (overEdge M (d.app _ (nerveEquiv.symm U))).1.base =
      (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ (leg.app U)) := by
  let c : Δ[1] ⟶ nerve J ⊗ Δ[1] :=
    lift (SSet.const (nerveEquiv.symm U)) (𝟙 Δ[1])
  let h : nerve J ⊗ Δ[1] ⟶ mfldTensor B P :=
    (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι
  have h₁ : SSet.yonedaEquiv (c ≫ h) = (overEdge M (d.app _ (nerveEquiv.symm U))).1 :=
    app_cocone_eq_overEdge (d := d) (nerveEquiv.symm U)
  have h₂ : SSet.yonedaEquiv (c ≫ h ≫ toFam) = toFam.app _ (SSet.yonedaEquiv (c ≫ h)) :=
    component_comp h toFam _
  have h₃ : c ≫ h ≫ toFam = c ≫ nerveHomotopy leg ≫ CoherentNerve.ofNerve SnglrFam :=
    congrArg (fun φ => c ≫ φ) hs.symm
  have h₄ : SSet.yonedaEquiv (c ≫ nerveHomotopy leg ≫ CoherentNerve.ofNerve SnglrFam) =
      (CoherentNerve.ofNerve SnglrFam).app _ (SSet.yonedaEquiv (c ≫ nerveHomotopy leg)) :=
    component_comp (nerveHomotopy leg) (CoherentNerve.ofNerve SnglrFam) _
  refine (congrArg (fun e => toFam.app (op ⦋1⦌) e) h₁).symm.trans ?_
  refine h₂.symm.trans ((congrArg SSet.yonedaEquiv h₃).trans (h₄.trans ?_))
  exact congrArg ((CoherentNerve.ofNerve SnglrFam).app _) (component_nerveHomotopy leg U)

/-- **A diagram of embeddings into a manifold is a strict cocone.** -/
theorem exists_strictCocone
    (hd : IsByEmbeddings B ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
      (underlying (mfldTensor.proj B P)).ι)) :
    ∃ (D : J ⥤ SnglrInfty) (leg : D ⟶ (Functor.const _).obj (manifold M)),
      nerveCocone (single.mapCocone ⟨manifold M, leg⟩) ≫ CoherentNerve.ofNerve SnglrFam =
        ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι) ≫ toFam ∧
      ∀ U, range (fun x => (leg.app U).1 (0, x)) =
        point M ⁻¹' overRange M (d.app _ (nerveEquiv.symm U)) := by
  obtain ⟨s, hs⟩ := hd
  let c := (d ▷ Δ[1]) ≫ altSliceOver.cocone M
  have hb : ∀ m z, (c.app m z).1.base = (CoherentNerve.ofNerve SnglrFam).app m (s.app m z) :=
    fun m z => ((ConcreteCategory.congr_hom (congr_app hs m) z).symm :)
  obtain ⟨t, rfl⟩ := exists_comp_nerveMap_single s fun m z =>
    hb m z ▸ SnglrFam.isOverPt_of_mem (c.app m z).2
  have h₁ : ι₁ ≫ t = SSet.const (nerveEquiv.symm (manifold M)) := by
    refine single_cancel ((Category.assoc _ _ _).trans ((ι₁_eq_of_comp_ofNerve hs).trans ?_))
    exact (congrArg SSet.const (ComposableArrows.ext₀ (single_manifold M)).symm).trans
      (SSet.const_comp _ _).symm
  obtain ⟨⟨pt, leg⟩, hc, hpt⟩ := exists_nerveCocone_eq (F := functorOfNerveMap (ι₀ ≫ t)) t _
    (nerveMap_functorOfNerveMap _).symm h₁
  obtain rfl : pt = manifold M := nerveEquiv.symm.injective hpt
  have hs' : nerveCocone (single.mapCocone ⟨manifold M, leg⟩) ≫ CoherentNerve.ofNerve SnglrFam =
      ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι) ≫ toFam :=
    (congrArg (fun t => t ≫ CoherentNerve.ofNerve SnglrFam)
      ((nerveCocone_comp_nerveMap _ single).symm.trans
        (congrArg (fun t => t ≫ nerveMap single) hc))).trans hs
  refine ⟨_, leg, hs', fun U => ?_⟩
  have hU := base_overEdge_eq (leg := (single.mapCocone ⟨manifold M, leg⟩).ι) hs' U
  ext x
  exact (exists_sendsPoint_iff (card_familyOf M) (leg.app U) hU (familyOf_target M _) x).symm.trans
    (SnglrFam.exists_sendsPoint_iff _ _)

/-- The values on a diagram of embeddings of a functor `toFam ≫ Φ` that depends on the spaces of
the manifolds are those of the strict cocone of spaces. -/
theorem nerveCocone_space_comp {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]
    {Φ : snglrTensorNerve ⟶ V} {Ψ : nerve TopCat.{0} ⟶ (underlying q : SSet.{1})}
    (hΦ : nerveMap single ≫ CoherentNerve.ofNerve SnglrFam ≫ Φ =
      nerveMap space ≫ Ψ ≫ (underlying q).ι)
    {D : J ⥤ SnglrInfty} {leg : D ⟶ (Functor.const _).obj (manifold M)}
    (hs : nerveCocone (single.mapCocone ⟨manifold M, leg⟩) ≫ CoherentNerve.ofNerve SnglrFam =
      ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι) ≫ toFam) :
    (nerveCocone (space.mapCocone ⟨manifold M, leg⟩) ≫ Ψ) ≫ (underlying q).ι =
      (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫ toFam ≫ Φ := by
  refine Eq.trans ?_ (congrArg (· ≫ Φ) hs)
  rw [← nerveCocone_comp_nerveMap _ single, ← nerveCocone_comp_nerveMap _ space]
  exact congrArg (nerveCocone ⟨manifold M, leg⟩ ≫ ·) hΦ.symm

/-- A collar gluing is a product over the open interval. -/
theorem exists_homeomorph {f : C(Points M, ℝ)} (h : IsCollarGluing M f) :
    ∃ (F : Type) (_ : TopologicalSpace F)
      (e : (f.comp (point M)) ⁻¹' Ioo (-1) 1 ≃ₜ Ioo (-1 : ℝ) 1 × F),
      ∀ p, ((e p).1 : ℝ) = f.comp (point M) p.1 := by
  obtain ⟨-, j, X, φ, ψ, ⟨hφ, -⟩, -, -, hr, hl⟩ := h
  obtain rfl := (uniqueMember M).uniq j
  have hS : range φ = (f.comp (point M)) ⁻¹' Ioo (-1) 1 := Set.ext fun y =>
    ⟨fun ⟨z, hz⟩ => (Set.ext_iff.1 hr (point M y)).1 ⟨z, congrArg (point M) hz⟩, fun hy => by
      obtain ⟨z, hz⟩ := (Set.ext_iff.1 hr (point M y)).2 hy
      exact ⟨z, eq_of_heq (Sigma.mk.inj hz).2⟩⟩
  let u := hφ.toHomeomorph.trans (Homeomorph.setCongr hS)
  refine ⟨X.carrier, inferInstance, u.symm.trans (ψ.toHomeomorph.prodCongr (.refl _)),
    fun p => ?_⟩
  obtain ⟨z, rfl⟩ := u.surjective p
  refine (congrArg (fun z => (ψ z.1 : ℝ)) (u.symm_apply_apply z)).trans (hl z.1 z.2).symm

end FurtherNotions.CollarCocone

end
