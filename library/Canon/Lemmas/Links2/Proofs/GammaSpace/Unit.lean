import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.PicardUnit
import Canon.Lemmas.Links2.GammaAdjunction.HomEquiv
import Canon.Lemmas.Links2.Proofs.RepresentableGamma.Isomorphisms
import Canon.Published2.Spectrum.RealisationAdjunction

/-!
# The maps from a Γ-space to the coherent maps into its spectrum

The proofs on invertible field theories map a Γ-space to the Γ-space of the homotopy coherent maps
into its spectrum.  The official unit maps it to the Γ-space of the strict maps.  A strict map is a
coherent map with constant homotopies, and the maps of the proofs are the official unit followed by
this inclusion.

## Main definitions

* `Published2.Links.GammaSpace.coherentOfStrict`: the coherent family of a strict one.
* `Published2.Links.GammaSpace.strictInclusion`: the inclusion of the Γ-spaces.

## Main results

* `Published2.Links.GammaSpace.gammaUnit_eq`, `Published2.Links.GammaSpace.mappingUnit_app`: the
  maps to the coherent maps.
* `Published2.Links.GammaSpace.gammaAdjunctionEquiv_strict`,
  `Published2.Links.GammaSpace.gammaAdjunctionEquiv_omega`: the adjunctions.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismProgram CoherentSpectrumMap Published2.functionSpectrum

noncomputable section

namespace Published2.Links.GammaSpace

variable {E E' F F' : SSet.Spectrum.{u}} {L L' : SSet.{u}}

/-- A map of spectra from `E` to the function spectrum `F^L`, as a family of coherent maps from `E`
to `F` with constant homotopies. -/
def coherentOfStrict (f : E ⟶ functionSpectrum F L) : CoherentSpectrumMap E F L :=
  ofApply (fun n => (β_ _ _).hom ≫ value f n)
    (fun n => fst _ _ ≫ lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ E.σ n) ≫
      value f (n + 1))
    (fun n k κ => value_base_apply f n k κ)
    (fun _ _ _ _ _ => rfl)
    (fun n k x κ e => value_σ_apply f n k κ x e)
    (fun n k κ e _ => (congrArg (fun y => (value f (n + 1)).app k (κ, y))
      (σ_base_apply E n k e)).trans (value_base_apply f (n + 1) k κ))
    fun n k x κ _ _ he => (congrArg (fun y => (value f (n + 1)).app k (κ, y))
      (σ_boundary_apply E n k x he)).trans (value_base_apply f (n + 1) k κ)

/-- A family of coherent maps with constant homotopies is the family of the strict maps with the
same values. -/
theorem coherentOfStrict_eq {f : E ⟶ functionSpectrum F L} {c : CoherentSpectrumMap E F L}
    (h : ∀ n, (β_ _ _).hom ≫ value f n = c.app n)
    (h' : ∀ n k x (κ : L.obj k) e t, (c.homotopy n).app k (((x, κ), e), t) =
      (c.app (n + 1)).app k ((E.σ n).app k (x, e), κ)) : coherentOfStrict f = c :=
  ext_apply (fun n k x κ => congrArg (fun t => t.app k (x, κ)) (h n)) fun n k x κ e t =>
    (congrArg (fun t => t.app k ((E.σ n).app k (x, e), κ)) (h (n + 1))).trans (h' n k x κ e t).symm

/-- The coherent family of a strict family commutes with restriction along a map of parameters. -/
theorem coherentOfStrict_comp_map (f : E ⟶ functionSpectrum F L) (g : L' ⟶ L) :
    coherentOfStrict (f ≫ (functionSpectrumFunctor.obj F).map g.op) =
      (coherentOfStrict f).precomp g :=
  coherentOfStrict_eq (fun n => (congrArg (_ ≫ ·) (value_comp_map f g n)).trans (by rfl))
    fun _ _ _ _ _ _ => rfl

/-- The coherent family of a strict family commutes with maps of the target. -/
theorem coherentOfStrict_comp_app (f : E ⟶ functionSpectrum F L) (g : F ⟶ F') :
    coherentOfStrict (f ≫ (functionSpectrumFunctor.map g).app (op L)) =
      (coherentOfStrict f).postcomp g :=
  coherentOfStrict_eq (fun n => (congrArg (_ ≫ ·) (value_comp_app f g n)).trans (by rfl))
    fun _ _ _ _ _ _ => rfl

/-- The coherent family of a strict family commutes with maps of the source. -/
theorem coherentOfStrict_comp (g : E' ⟶ E) (f : E ⟶ functionSpectrum F L) :
    coherentOfStrict (g ≫ f) = source g (coherentOfStrict f) :=
  coherentOfStrict_eq (fun n => (congrArg (_ ≫ ·) (value_comp g f n)).trans (by rfl))
    fun n k x κ e _ => congrArg (fun y => (value f (n + 1)).app k (κ, y))
      (hom_σ_apply g n k x e).symm

/-- The inclusion of the Γ-space of the strict maps to a spectrum `K` into the Γ-space of the
coherent maps to `K`, naturally in `K`. -/
def strictInclusion : Published2.GammaSpace.ofSpectrum.{0} ⟶ mappingGamma where
  app K :=
    { app := fun r =>
        { app := fun k => ↾fun f => coherentOfStrict ((RepresentableGamma.spectrumIso r).hom ≫ f)
          naturality := fun k l θ => by
            ext f
            exact (congrArg coherentOfStrict (Category.assoc _ f _).symm).trans
              (coherentOfStrict_comp_map _ (SSet.stdSimplex.map θ.unop)) }
      naturality := fun r s g => by
        ext k f
        refine Eq.trans (congrArg coherentOfStrict ?_) (coherentOfStrict_comp _ _)
        exact (Category.assoc _ _ f).symm.trans ((congrArg (· ≫ f)
          (RepresentableGamma.spectrumIso_naturality g).symm).trans (Category.assoc _ _ f)) }
  naturality K K' g := by
    ext r k f
    exact (congrArg coherentOfStrict (Category.assoc _ f _).symm).trans
      (coherentOfStrict_comp_app _ g)

/-- **The map from a Γ-space to the coherent maps into its spectrum** in the proofs is the official
unit followed by the inclusion of the strict maps, for every Γ-space. -/
theorem gammaUnit_eq : gammaUnit = Published2.GammaSpace.unit ≫
    Functor.whiskerLeft deloopingSpectrumSSetFunctor strictInclusion := by
  ext A r k a
  refine (coherentOfStrict_eq (fun n => ?_) fun n l x κ e _ =>
    homotopy_zero_apply (((gammaUnit.app A).app r).app k a) n l x κ e).symm
  refine (congrArg (_ ≫ ·) ((value_comp _ _ n).trans
    (congrArg (_ ≫ ·) (GammaAdjunction.value_classifyMap a n)))).trans ?_
  ext l ⟨x, κ⟩
  obtain ⟨_ | f⟩ := x <;> rfl

/-- **The map from a Γ-space to the coherent maps into the singular complex of its spectrum** in the
proofs is the official unit, followed by the official map of its spectrum to this singular complex
and the inclusion of the strict maps, for every Γ-space `A`. -/
theorem mappingUnit_app (A : SegalGamma ⥤ SSet.{0}) : mappingUnit.app A =
    Published2.GammaSpace.unit.app A ≫ Published2.GammaSpace.ofSpectrum.map
      (RealisationAdjunction.unit.app (deloopingSpectrumSSet A)) ≫ strictInclusion.app _ :=
  (congrArg (· ≫ _) (congr_app gammaUnit_eq A)).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (strictInclusion.naturality
      (RealisationAdjunction.unit.app (deloopingSpectrumSSet A))).symm))

/-- **The adjunction between Γ-spaces and coherent maps of spectra** in the proofs is the official
adjunction on the strict maps: a map from a Γ-space `A` to the Γ-space of the strict maps to a
spectrum `K` and the map of spectra that corresponds to it under the official adjunction correspond
to each other. -/
theorem gammaAdjunctionEquiv_strict (A : SegalGamma ⥤ SSet.{0}) (K : SSet.Spectrum.{0})
    (f : A ⟶ Published2.GammaSpace.ofSpectrum.obj K) :
    gammaAdjunctionEquiv A K Δ[0] (fst _ _ ≫ f ≫ strictInclusion.app K) =
      coherentMapsSpace.ofHom (GammaAdjunction.homEquiv.symm f) := by
  have happ : ∀ n k x κ,
      ((gammaAdjunctionEquiv A K Δ[0] (fst _ _ ≫ f ≫ strictInclusion.app K)).app n).app k (x, κ) =
        ((coherentMapsSpace.ofHom (GammaAdjunction.homEquiv.symm f)).app n).app k (x, κ) := by
    rintro n k ⟨_ | x⟩ κ <;> rfl
  refine ext_apply happ fun n k x κ e t => ?_
  refine Eq.trans ?_ ((homotopy_zero_apply _ n k x κ e).trans (happ (n + 1) k _ κ))
  obtain ⟨_ | x⟩ := x <;> rfl

/-- For every Ω-spectrum `K` the adjunction between Γ-spaces and coherent maps of spectra in the
proofs is the official bijection between the maps from a Γ-space `A` to the Γ-space of the coherent
maps to `K` and the coherent maps from the spectrum of `A` to `K`. -/
theorem gammaAdjunctionEquiv_omega (A : SegalGamma ⥤ SSet.{0}) (K : SSet.Spectrum.OmegaSpectrum.{0})
    (f : A ⟶ Published2.RepresentableGamma.mapping.obj K) :
    gammaAdjunctionEquiv A K.obj (𝟙_ _) (fst _ _ ≫ f ≫ RepresentableGamma.mappingIso.inv.app K) =
      Published2.RepresentableGamma.homEquiv f := by
  refine ext_apply (fun n k x _ => ?_) fun n k x _ e t => ?_
  · obtain ⟨_ | x⟩ := x <;> rfl
  · obtain ⟨_ | x⟩ := x <;> rfl

end Published2.Links.GammaSpace
