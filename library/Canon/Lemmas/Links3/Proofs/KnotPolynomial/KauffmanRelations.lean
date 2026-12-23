import Canon.Lemmas.Links3.Proofs.KnotPolynomial.KauffmanSkeinModule
import Canon.Published3.Skein.KauffmanRelations

/-!
# The Kauffman skein relations of the three-sphere, by diagrams and by pictures in balls

A proof in the library writes the relations of the Kauffman skein module of the three-sphere between
links with given diagrams (`Canon.sphereKauffmanSkeinRelations`), and makes linear maps on the
module from functions that satisfy them (`Canon.SphereKauffmanSkeinModule.lift`).  The official
relations `Published3.KauffmanSkein.relations` are those of an oriented manifold, between links that
differ inside a ball, with the official maps `Published3.KauffmanSkein.lift`.  On the three-sphere
they agree.

## Main results

In the namespace `Published3.Links.KauffmanRelations`:

* `map_sphereKauffmanSkeinRelations`: the relations agree.
* `exists_lift_comp_eq`: the linear maps agree.  A function satisfies the relations between diagrams
  exactly when the function that it gives on framed links satisfies the official ones.
-/

open Skein Skein.SkeinModule Skein.KauffmanLinkModule
open kauffmanSkeinModule (toReduced)
open Published3.Links.KauffmanSkein (sphereTypeEquiv exists_linearEquiv_sphere)
open Canon.SphereKauffmanSkeinModule (linkClass)
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.KauffmanRelations

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (a x : Rˣ)

/-- The linear map from the free module on the isotopy classes of framed links to the Kauffman skein
module. -/
def ofFree : (LinkClass I M →₀ R) →ₗ[R] KauffmanSkeinModule o R a x :=
  (emptyLinkRelations o R a x).mkQ ∘ₗ (Submodule.span R (kauffmanRelators o R a x)).mkQ

/-- The kernel of the map from the free module consists of the Kauffman skein relations. -/
theorem ker_ofFree : LinearMap.ker (ofFree o R a x) = KauffmanSkein.relations o R a x := by
  have h : emptyLinkRelations o R a x =
      Submodule.map (Submodule.span R (kauffmanRelators o R a x)).mkQ (Submodule.span R
        {r | ∃ T : FramedLink I M, IsTrivialKnot o T ∧
          r = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • Finsupp.single (classOf ∅) 1 -
            (x : R) • Finsupp.single (classOf T) 1}) := by
    rw [Submodule.map_span]
    refine congrArg (Submodule.span R) (Set.ext fun r => ⟨?_, ?_⟩)
    · rintro ⟨T, hT, rfl⟩
      exact ⟨_, ⟨T, hT, rfl⟩, by rw [map_sub, map_smul, map_smul]; rfl⟩
    · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
      exact ⟨T, hT, by rw [map_sub, map_smul, map_smul]; rfl⟩
  refine Submodule.ext fun v =>
    (Submodule.Quotient.mk_eq_zero (emptyLinkRelations o R a x)).trans ?_
  show v ∈ Submodule.comap (Submodule.span R (kauffmanRelators o R a x)).mkQ
    (emptyLinkRelations o R a x) ↔ _
  rw [h, Submodule.comap_map_eq, Submodule.ker_mkQ, sup_comm, ← Submodule.span_union]
  rfl

variable {o R a x} {N : Type*} [AddCommGroup N] [Module R N]

/-- The values of a linear map on the Kauffman skein module at the classes of framed links satisfy
the relations, and the linear map is the one given by these values. -/
theorem exists_lift_eq (Φ : KauffmanSkeinModule o R a x →ₗ[R] N) {f : FramedLink I M → N}
    (hf : ∀ L, Φ (toReduced o R a x L) = f L) :
    ∃ hiso hquad htwist hempty, KauffmanSkein.lift o R a x f hiso hquad htwist hempty = Φ := by
  obtain ⟨Ψ, hΨ, hΦ⟩ : ∃ Ψ : KauffmanLinkModule o R a x →ₗ[R] N,
      (∀ L, Ψ (mk o R a x L) = f L) ∧ ∀ y, Φ (Submodule.Quotient.mk y) = Ψ y :=
    ⟨Φ ∘ₗ (emptyLinkRelations o R a x).mkQ, hf, fun _ => rfl⟩
  have hiso (L L' : FramedLink I M) (h : L.IsotopicB L') : f L = f L' := by
    rw [← hΨ, ← hΨ, mk_eq_mk_of_isotopic o R a x h]
  have hquad (Lp Lm L0 Li : FramedLink I M) (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
      f Lp + f Lm = (x : R) • (f L0 + f Li) := by
    rw [← hΨ, ← hΨ, ← hΨ, ← hΨ, ← map_add, mk_add_mk_eq o R a x h, map_smul, map_add]
  have htwist (L L' : FramedLink I M) (h : IsFramingTwist o L L') : f L' = (a : R) • f L := by
    rw [← hΨ, ← hΨ, mk_eq_smul_mk o R a x h, map_smul]
  refine ⟨hiso, hquad, htwist, fun T h => ?_, LinearMap.ext fun y => ?_⟩
  · have h0 : Ψ (((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • mk o R a x ∅ - (x : R) • mk o R a x T) =
        0 := by
      rw [← hΦ, (Submodule.Quotient.mk_eq_zero (emptyLinkRelations o R a x)).2
        (Submodule.subset_span ⟨T, h, rfl⟩)]
      exact map_zero Φ
    rw [map_sub, map_smul, map_smul, hΨ, hΨ, sub_eq_zero] at h0
    exact h0.symm
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (emptyLinkRelations o R a x) y
    refine Eq.trans ?_ (hΦ y).symm
    refine LinearMap.congr_fun (f := KauffmanSkein.liftLink o R a x f hiso hquad htwist) (g := Ψ)
      (LinearMap.ext_on_range (span_range_mk_eq_top o R a x) fun L => ?_) y
    exact ((liftFree_single R f hiso L 1).trans (one_smul R _)).trans (hΨ L).symm

end General

variable {R : Type*} [CommRing R] (a x : Rˣ)

/-- **The relations agree**: the isomorphism of the free modules on the types of unoriented framed
links takes the relations between diagrams to the official relations of the three-sphere. -/
theorem map_sphereKauffmanSkeinRelations :
    (Canon.sphereKauffmanSkeinRelations a x).map
        (Finsupp.domLCongr sphereTypeEquiv : _ ≃ₗ[R] _).toLinearMap =
      KauffmanSkein.relations (Manifold.sphereOrientation 3) R a x := by
  obtain ⟨e, he⟩ := exists_linearEquiv_sphere a x
  have h : (e : _ →ₗ[R] _) ∘ₗ (Canon.sphereKauffmanSkeinRelations a x).mkQ =
      ofFree (Manifold.sphereOrientation 3) R a x ∘ₗ
        (Finsupp.domLCongr sphereTypeEquiv : _ ≃ₗ[R] _).toLinearMap := by
    refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
    obtain ⟨F, rfl⟩ := Quot.exists_rep t
    obtain ⟨K, hK⟩ := exists_classOf (sphereTypeEquiv (linkClass F))
    refine (he F K hK.symm).trans ((congrArg (fun c => ofFree (Manifold.sphereOrientation 3) R a x
      (Finsupp.single c 1)) hK).trans ?_)
    exact congrArg (ofFree _ R a x) (Finsupp.domLCongr_single _ _ _).symm
  rw [← ker_ofFree, ← Submodule.map_comap_eq_of_surjective
    (Finsupp.domLCongr sphereTypeEquiv : _ ≃ₗ[R] _).surjective (LinearMap.ker _)]
  exact congrArg _ ((Submodule.ker_mkQ _).symm.trans
    ((LinearEquiv.ker_comp e _).symm.trans (congrArg LinearMap.ker h)))

open Canon.SphereKauffmanSkeinModule in
/-- The values of a linear map on the skein module by diagrams at the classes of framed links
satisfy the relations between diagrams, and the linear map is the one given by these values. -/
theorem exists_canonLift_eq {N : Type*} [AddCommGroup N] [Module R N]
    (Φ : Canon.SphereKauffmanSkeinModule a x →ₗ[R] N) {f : Canon.UnorientedFramedLinkType → N}
    (hf : ∀ F, Φ (mk a x F) = f (linkClass F)) :
    ∃ h₁ h₂ h₃, Canon.SphereKauffmanSkeinModule.lift (a := a) (x := x) f h₁ h₂ h₃ = Φ := by
  refine ⟨fun D c Lp Lm LA LB hp hm hA hB => ?_, fun D D' c s e L₁ L hk hs he h₁ h => ?_,
    fun D L L' h h' => ?_, ?_⟩
  · rw [← hf, ← hf, ← hf, ← hf, ← map_add, mk_skein hp hm hA hB, map_smul, map_add]
  · rw [← hf, ← hf, mk_kink hk hs he h₁ h, map_smul]
  · rw [← hf, ← hf, mk_addCircle h h', map_smul]
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_)
    obtain ⟨F, rfl⟩ := Quot.exists_rep t
    refine Eq.trans ?_ (hf F).symm
    exact (Finsupp.linearCombination_single R (1 : R) (linkClass F)).trans (one_smul R _)

open Canon.SphereKauffmanSkeinModule in
/-- **The linear maps agree**: under the isomorphism of the two skein modules of the three-sphere
the linear map given by a function on the types of unoriented framed links that satisfies the
relations between diagrams is the official one of that function.  Conversely, every function on the
framed links of the three-sphere that satisfies the official relations is obtained from such a
function. -/
theorem exists_lift_comp_eq :
    ∃ e : Canon.SphereKauffmanSkeinModule a x ≃ₗ[R]
        Skein.KauffmanSkeinModule (Manifold.sphereOrientation 3) R a x,
      (∀ (F : Canon.SpatialFramedLink) (K : Skein.FramedLink (𝓡 3) Canon.SphereThree),
        sphereTypeEquiv (linkClass F) = classOf K →
          e (Canon.SphereKauffmanSkeinModule.mk a x F) =
            toReduced (Manifold.sphereOrientation 3) R a x K) ∧
      (∀ (N : Type*) [AddCommGroup N] [Module R N] (f : Canon.UnorientedFramedLinkType → N)
        h₁ h₂ h₃, ∃ hiso hquad htwist hempty,
          KauffmanSkein.lift (Manifold.sphereOrientation 3) R a x
              (fun K => f (sphereTypeEquiv.symm (classOf K))) hiso hquad htwist hempty ∘ₗ
                (e : _ →ₗ[R] _) =
            Canon.SphereKauffmanSkeinModule.lift (a := a) (x := x) f h₁ h₂ h₃) ∧
      ∀ (N : Type*) [AddCommGroup N] [Module R N]
        (g : Skein.FramedLink (𝓡 3) Canon.SphereThree → N) hiso hquad htwist hempty,
        ∃ (f : Canon.UnorientedFramedLinkType → N) (h₁ : _) (h₂ : _) (h₃ : _),
          (∀ K, g K = f (sphereTypeEquiv.symm (classOf K))) ∧
          KauffmanSkein.lift (Manifold.sphereOrientation 3) R a x g hiso hquad htwist hempty ∘ₗ
                (e : _ →ₗ[R] _) =
            Canon.SphereKauffmanSkeinModule.lift (a := a) (x := x) f h₁ h₂ h₃ := by
  obtain ⟨e, he⟩ := exists_linearEquiv_sphere a x
  refine ⟨e, he, fun N _ _ f h₁ h₂ h₃ => ?_, fun N _ _ g hiso hquad htwist hempty => ?_⟩
  · have hf (K : Skein.FramedLink (𝓡 3) Canon.SphereThree) :
        (Canon.SphereKauffmanSkeinModule.lift f h₁ h₂ h₃ ∘ₗ e.symm.toLinearMap)
          (toReduced _ R a x K) = f (sphereTypeEquiv.symm (classOf K)) := by
      obtain ⟨F, hF⟩ : ∃ F, linkClass F = sphereTypeEquiv.symm (classOf K) := Quot.exists_rep _
      rw [← hF, ← he F K (hF ▸ Equiv.apply_symm_apply _ _), LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Canon.SphereKauffmanSkeinModule.lift_mk]
    obtain ⟨hiso, hquad, htwist, hempty, h⟩ := exists_lift_eq _ hf
    exact ⟨hiso, hquad, htwist, hempty, by
      rw [h, LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id]⟩
  · set Ψ := KauffmanSkein.lift _ R a x g hiso hquad htwist hempty ∘ₗ e.toLinearMap
    obtain ⟨f, hg, hf⟩ : ∃ f : Canon.UnorientedFramedLinkType → N,
        (∀ K, g K = f (sphereTypeEquiv.symm (classOf K))) ∧
          ∀ F, f (linkClass F) = Ψ (mk a x F) := by
      refine ⟨fun t => Quotient.lift g hiso (sphereTypeEquiv t), fun K => ?_, fun F => ?_⟩
      · exact (congrArg (Quotient.lift g hiso) (Equiv.apply_symm_apply _ (classOf K))).symm
      · obtain ⟨K, hK⟩ := exists_classOf (sphereTypeEquiv (linkClass F))
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he F K hK.symm]
        exact (congrArg (Quotient.lift g hiso) hK.symm).trans
          ((liftFree_single R g hiso K 1).trans (one_smul R _)).symm
    obtain ⟨h₁, h₂, h₃, h⟩ := exists_canonLift_eq a x Ψ fun F => (hf F).symm
    exact ⟨f, h₁, h₂, h₃, hg, h.symm⟩

end Published3.Links.KauffmanRelations
