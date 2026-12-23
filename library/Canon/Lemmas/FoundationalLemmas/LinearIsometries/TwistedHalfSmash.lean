import Canon.Lemmas.FoundationalLemmas.GeneratedSpectrum
import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse

/-!
# The twisted half-smash product exists

For a Hausdorff space `T` with a map to the space of linear isometries `U → U'` and a spectrum `X`
on `U`, the spectrum on the generators `(t, V, x)`, `x` in `X V`, placed at the level of the image
of `V` under the isometry of `t`, is the twisted half-smash product. Spaces of linear isometries
are Hausdorff, so in particular `T` may be such a space with the identity map.
-/

universe u

open CategoryTheory OnePoint Topology

noncomputable section

namespace FoundationalLemmas.LinearIsometries

open CoordinateFree FoundationalLemmas.SpectrumGenerators
open IndexingSet (mapIsometry)

variable {U U' : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

variable (U') in
/-- The colimit topology of an inner product space is finer than the norm topology. -/
theorem colimitTopology_le : colimitTopology U' ≤ (inferInstance : TopologicalSpace U') :=
  iSup_le fun _ => continuous_iff_coinduced_le.1 continuous_subtype_val

/-- The space of linear isometries between two inner product spaces is Hausdorff. -/
theorem t2Space_linearIsometrySpace : T2Space (LinearIsometrySpace U U') := by
  let _ : TopologicalSpace U' := colimitTopology U'
  let _ : TopologicalSpace U := colimitTopology U
  have : T2Space U' := t2Space_antitone (colimitTopology_le U') inferInstance
  exact T2Space.of_injective_continuous (f := LinearIsometrySpace.toContinuousMap)
    (fun f g h => congrArg LinearIsometrySpace.mk
      (LinearIsometry.ext fun x => congrArg (fun k : C(U, U') => k x) h))
    continuous_induced_dom

variable {T : Type u} [TopologicalSpace T] [T2Space T]

/-- The generators and relations of the twisted half-smash product. -/
def halfSmashGenerators (ξ : C(T, LinearIsometrySpace U U'))
    (X : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)) : SpectrumGenerators U' where
  T := T
  ι := (IndexingSet.univ : IndexingSet U)
  level t V := mapIsometry (ξ t).toLinearIsometry V
  pts V := X.space V
  isBase V x := x = X.base V
  rel p q a := p.1 = q.1 ∧ ∃ (h : p.2.1.1 ≤ q.2.1.1) (c : ↥(q.2.1.1 ⊓ p.2.1.1ᗮ)),
    q.2.2 = X.structureMap p.2.1 q.2.1 h (p.2.2, OnePoint.some c) ∧
      a = (ξ p.1).toLinearIsometry c
  rel_le := by
    rintro ⟨t, V, x⟩ ⟨t', V', x'⟩ a ⟨rfl, h, -⟩
    exact Submodule.map_mono h
  rel_mem := by
    rintro ⟨t, V, x⟩ ⟨t', V', x'⟩ a ⟨rfl, h, c, -, rfl⟩
    refine ⟨Submodule.mem_map_of_mem c.2.1, (Submodule.mem_orthogonal _ _).2 ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ((ξ t).toLinearIsometry.inner_map_map v c).trans (c.2.2 v hv)

variable {ξ : C(T, LinearIsometrySpace U U')}
  {X : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
  {Y : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U')}

/-- A twisted map is a family of values of the generators. -/
def homOfTwisted (g : TwistedHom ξ X Y) : (halfSmashGenerators ξ X).Hom Y where
  pt t V := (g.hom t).map V
  pt_base t V x hx := (congrArg ((g.hom t).map V) hx).trans ((g.hom t).map_base V)
  pt_rel {p q a} := by
    obtain ⟨t, V, x⟩ := p
    obtain ⟨t', V', x'⟩ := q
    intro hr
    obtain ⟨ht, h, c, hx, ha⟩ := id hr
    obtain rfl : t = t' := ht
    exact (congrArg ((g.hom t).map V') hx).trans
      (((g.hom t).map_structureMap V V' h (x, OnePoint.some c)).trans
        (congrArg (fun b => Y.structureMap (mapIsometry (ξ t).toLinearIsometry V)
          (mapIsometry (ξ t).toLinearIsometry V') (Submodule.map_mono h)
          ((g.hom t).map V x, OnePoint.some b)) (Subtype.ext ha.symm)))
  continuous_thom K hK V W hKW := g.continuous_thom K hK V W hKW

/-- A family of values of the generators is a twisted map. -/
def twistedOfHom (η : (halfSmashGenerators ξ X).Hom Y) : TwistedHom ξ X Y where
  hom t :=
    { map := η.pt t
      map_base := fun V => η.pt_base t V _ rfl
      map_structureMap := fun V W h p => by
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec with
        | infty =>
          refine (congrArg (η.pt t W) (X.structureMap_infty V W h x)).trans ?_
          exact (η.pt_base t W _ rfl).trans
            ((Y.pullback (ξ t).toLinearIsometry).structureMap_infty V W h _).symm
        | coe a =>
          exact η.pt_rel (p := (t, ⟨V, x⟩))
            (q := (t, ⟨W, X.structureMap V W h (x, OnePoint.some a)⟩))
            ⟨rfl, h, a, rfl, rfl⟩ }
  continuous_thom K hK V W hKW := η.continuous_thom K hK V W hKW

variable (ξ) (X₀ : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U))

/-- The twisted half-smash product of a spectrum over a Hausdorff space of parameters. -/
def twistedHalfSmash : TwistedHalfSmash ξ X₀ where
  spectrum := (halfSmashGenerators ξ X₀.obj).spectrum
  unit := twistedOfHom (halfSmashGenerators ξ X₀.obj).spectrumHom
  universal _ g :=
    ⟨(homOfTwisted g).desc,
      fun t V => ContinuousMap.ext fun x => (homOfTwisted g).desc_pt t V x,
      fun _ hφ => SpectrumGenerators.spectrum_hom_ext fun t V x =>
        (DFunLike.congr_fun (hφ t V) x).trans
          ((homOfTwisted g).desc_pt t V x).symm⟩

end FoundationalLemmas.LinearIsometries
