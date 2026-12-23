/-
The state space of the standard handlebody is the skein space of every Heegaard splitting.
-/
import Canon.Bridge.Proofs.Export.TQFT.SplittingOperators
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Lemmas.Links3.Proofs.BHMV.SplittingKernel

/-!
# State spaces of handlebodies and of Heegaard splittings

Over every commutative ring and at every unit `A`, the state space of the standard handlebody of
genus `g` is the space of each Heegaard splitting of genus `g` of the three-sphere.  An orientation
preserving diffeomorphism of the open standard handlebody onto the first handlebody carries the
vector of a link to the vector of its thickened image, and the operator of a skein of the thickened
surface to the operator of the corresponding skein.

## Main results

* `Published3.Links.exists_bhmvStateSpace_equiv`: the spaces, their vectors and their operators.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Published3.Links

open Canon Skein.OtherBridge WRT

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ} (s : HeegaardSplitting oF g)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The image of the class of a skein of the standard handlebody under a diffeomorphism onto the
first handlebody of a splitting is a linear isomorphism of the state space onto the space of the
splitting, for a suitable diffeomorphism. -/
theorem exists_bhmvStateSpace_equiv_mk :
    ∃ (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
      (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
        s.lowerOrientation.toOther e)
      (Θ : bhmvStateSpace R A [g] ≃ₗ[R] BHMVSpace s R A),
      ∀ x, Θ (Submodule.mkQ _ x) = BHMVSpace.mk s R A
        (skeinModuleEquiv s.lowerOrientation finrank_euclideanSpace_fin R A
          (Canon.SkeinModule.map R A e.contMDiff e.injective he x)) := by
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let ΦL := (skeinModuleEquiv s.lowerOrientation h3 R A).toLinearMap
  have hΦL := skeinModuleEquiv_mk s.lowerOrientation h3 R A
  obtain ⟨e, σ, q, he, hσ, hσi, hσr, hq, hσo, hσe⟩ := Export.exists_standardSide s
  -- the isomorphism of skein modules carries the radical onto the kernel of the pairing
  let m : Canon.SkeinModule (standardHandlebodyOrientation [g]) R A →ₗ[R] BHMVSpace s R A :=
    (BHMVSpace.mk s R A).comp (ΦL.comp (Canon.SkeinModule.map R A e.contMDiff e.injective he))
  have hker : LinearMap.ker m = pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g]) := by
    ext x
    refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun h => ?_, fun h => ?_⟩
    · exact mem_pairingRadical_of_hopfPairing_eq_zero s ΦL hΦL he hσ hσi hσo hσe h
    · exact Export.hopfPairing_standardSide_eq_zero s ΦL hΦL
        (skeinModuleEquiv s.orientation h3 R A).toLinearMap
        (skeinModuleEquiv_mk s.orientation h3 R A) he hσ hσi hσr hq hσo hσe h
  have hsurj : Surjective m := by
    refine (Submodule.mkQ_surjective _).comp
      ((skeinModuleEquiv s.lowerOrientation h3 R A).surjective.comp fun y =>
        ⟨Canon.SkeinModule.map R A e.symm.contMDiff e.symm.injective he.symm_diffeomorph y, ?_⟩)
    refine LinearMap.congr_fun (f := (Canon.SkeinModule.map R A e.contMDiff e.injective he).comp
      (Canon.SkeinModule.map R A e.symm.contMDiff e.symm.injective he.symm_diffeomorph))
      (g := LinearMap.id) (Canon.SkeinModule.hom_ext fun L => ?_) y
    rw [LinearMap.comp_apply, Canon.SkeinModule.map_mk, Canon.SkeinModule.map_mk,
      LinearMap.id_apply, Canon.FramedLink.map_map (hgf := e.contMDiff.comp e.symm.contMDiff)
        (hgfinj := e.injective.comp e.symm.injective)
        (hgfimm := injective_mfderiv_comp e.contMDiff e.symm.contMDiff he.injective_mfderiv
          he.symm_diffeomorph.injective_mfderiv)]
    exact congrArg _ ((Canon.FramedLink.map_congr _ (funext e.apply_symm_apply)
      (hf' := contMDiff_id) (hinj' := injective_id)
      (himm' := fun x => by
        change Injective (mfderiv (𝓡 3) (𝓡 3) (id : s.lower → s.lower) x)
        rw [mfderiv_id]; exact injective_id)).trans (Canon.FramedLink.map_id_eq L))
  exact ⟨e, he, (Submodule.quotEquivOfEq _ _ hker.symm).trans (m.quotKerEquivOfSurjective hsurj),
    fun x => rfl⟩

variable [CompactSpace F] [T2Space F] [SecondCountableTopology F]

/-- **The state space of the standard handlebody is the space of the splitting.**  For every
Heegaard splitting of genus `g` of the three-sphere, every commutative ring and every unit `A`
there are an orientation preserving diffeomorphism `e` of the open standard handlebody of genus `g`
onto the first handlebody, a boundary collar `c` of the standard handlebody which `e` carries to
the collar of the splitting, and a linear isomorphism `Θ` of the state spaces such that

* `Θ` sends the vector of a link to the vector of any thickening of its image under `e`;
* `Θ` carries the operator of a skein of the surface through `c` to the operator of the
  corresponding skein through the collar of the splitting. -/
theorem exists_bhmvStateSpace_equiv :
    ∃ (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
      (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
        s.lowerOrientation.toOther e)
      (c : F × openUnitInterval → standardHandlebodyUnion [g])
      (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
        (standardHandlebodyOrientation [g]) c)
      (Θ : bhmvStateSpace R A [g] ≃ₗ[R] BHMVSpace s R A),
      (∀ q, e (c (Canon.Skein.raise q)) = s.collar (fromThickening q)) ∧
      (∀ (L : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
          (V : Skein.FramedLink (𝓡 3) s.lower),
        linkClass (L.map e.contMDiff e.injective he.injective_mfderiv) = Quotient.mk _ V →
          Θ (bhmvStateSpace.vector R A L) = BHMVSpace.ofLink s R A V) ∧
      ∀ x v, skeinOperator s R A
          (skeinAlgebraEquiv R A oF finrank_euclideanSpace_fin x) (Θ v) =
        Θ (bhmvRepresentation R A hc x v) := by
  obtain ⟨e, he, Θ, hΘ⟩ := exists_bhmvStateSpace_equiv_mk s R A
  obtain ⟨c, hc, hec⟩ := s.exists_isBoundaryCollar he
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let ΦL := (skeinModuleEquiv s.lowerOrientation h3 R A).toLinearMap
  have hΦL := skeinModuleEquiv_mk s.lowerOrientation h3 R A
  let π := (skeinAlgebraEquiv R A oF finrank_euclideanSpace_fin).toAlgHom
  have hm : ∀ K, Θ (bhmvStateSpace.vector R A K) = BHMVSpace.mk s R A
      (ΦL (Canon.SkeinModule.map R A e.contMDiff e.injective he (Canon.SkeinModule.mk _ R A K))) :=
    fun K => hΘ _
  refine ⟨e, he, c, hc, Θ, hec, fun L V h => ?_, fun x v => ?_⟩
  · rw [hm, Canon.SkeinModule.map_mk]
    exact congrArg (BHMVSpace.mk s R A) (hΦL _ V h)
  -- the operators of links
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator R A
  have key : ∀ L v, ρ (π (Canon.SkeinAlgebra.mk oF.toOther R A L)) (Θ v) =
      Θ (bhmvRepresentation R A hc (Canon.SkeinAlgebra.mk oF.toOther R A L) v) := by
    intro L
    refine LinearMap.congr_fun
      (f := (ρ (π (Canon.SkeinAlgebra.mk oF.toOther R A L))).comp Θ.toLinearMap)
      (g := Θ.toLinearMap.comp (bhmvRepresentation R A hc (Canon.SkeinAlgebra.mk oF.toOther R A L)))
      (Submodule.linearMap_qext _ (Canon.SkeinModule.hom_ext fun K => ?_))
    show ρ _ (Θ (bhmvStateSpace.vector R A K)) =
      Θ (bhmvRepresentation R A hc _ (bhmvStateSpace.vector R A K))
    obtain ⟨K', hK', hdis⟩ := hc.exists_vector_eq_disjoint (R := R) (A := A) middleHeight K
    have hL := image_map_raise_subset L
    have h : Disjoint ((L.map Canon.Skein.contMDiff_raise Canon.Skein.raise_injective
        Canon.Skein.injective_mfderiv_raise).map hc.contMDiff hc.injective
          hc.injective_mfderiv).image K'.image := by
      rw [Canon.FramedLink.image_map]
      exact hdis.symm.mono_left (image_mono (hL.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))
    rw [hK', hm, hρ, Export.skeinOperator_map_upperHalf s ΦL hΦL π
      (skeinAlgebraEquiv_mk R A oF finrank_euclideanSpace_fin) he hc hec L K' hdis h, ← hm,
      ← Canon.SkeinAlgebra.mk_map_raise L (o := oF.toOther),
      isTQFTOperator_bhmvRepresentation R A hc _ middleHeight K' hL hdis h]
  show skeinOperator s R A (π x) (Θ v) = _
  rw [← hρ]
  induction x using Canon.SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hmk r L => simp [key L v]

end Published3.Links

end
