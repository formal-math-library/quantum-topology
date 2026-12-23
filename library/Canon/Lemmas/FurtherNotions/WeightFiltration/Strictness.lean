/-
Maps of truncated semi-simplicial smooth projective varieties are strict.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Ddc
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.SecondDifferential
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Basic
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.Comparison

/-!
# Strictness of the maps of truncated semi-simplicial varieties

The real cohomology of the realisation of a truncated semi-simplicial smooth projective variety is
that of the double complex of the singular cochains of its levels.  These are joined by natural
quasi-isomorphisms to the smooth forms, which satisfy the lemma of `d` and `d^c`.  So all maps are
strict: a pull-back that vanishes on the first levels is that of a class which does so.

## Main definitions

* `FurtherNotions.WeightFiltration.levelSpace D`: the spaces of the points of the levels of `D`.
* `FurtherNotions.WeightFiltration.levelCohomology k D n`: the map from the cohomology of the
  realisation to that of the double complex of the levels.

## Main results

* `FurtherNotions.WeightFiltration.CochainFunctor.isStrict_levelsMap`: strictness for functorial cochain
  complexes.
* `FurtherNotions.WeightFiltration.TruncationHomOver.exists_map_firstLevels_eq_zero`: strictness for the
  realisations.
-/

open AlgebraicTopology Module Module.Grassmannian

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

universe u v v' v''

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {a b a' b' : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
  {Z' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')} {g : Z' → Z} {m r : ℕ}

namespace CochainFunctor

variable {k : Type u} [CommRing k] {F : CochainFunctor.{u, v} k} {G : CochainFunctor.{u, v'} k}
  {H : CochainFunctor.{u, v''} k}

/-- Let a functorial cochain complex `F` have a natural second differential that satisfies the lemma
of `d` and `c`, and let it be joined to `H` by natural quasi-isomorphisms.  The maps of truncated
semi-simplicial varieties are strict on the cohomology of `H`. -/
theorem isStrict_levelsMap {c : ∀ S q, F.X S q →ₗ[k] F.X S (q + 1)} (hc : ∀ S, IsDdc (F.d S) (c S))
    (hmap : ∀ {S T : SmoothProjectiveVariety} {f : S.points → T.points}
      (hf : IsRegularPairMap _ _ f) q x, c S q (F.map hf q x) = F.map hf (q + 1) (c T q x))
    (φ : Hom F G) (hφ : ∀ S, IsQuasiIso (F.d S) (G.d S) (φ.f S))
    (ψ : Hom H G) (hψ : ∀ S, IsQuasiIso (H.d S) (G.d S) (ψ.f S))
    {Y : SmoothTruncation Z' m} {X : SmoothTruncation Z m} (f : TruncationHomOver g le_rfl Y X)
    (n : ℕ) : (H.levelsMap f).doubleHom.IsStrict n := by
  have h₁ (p q x) : (φ.levels Y).doubleHom.f p q ((F.levelsMap f).doubleHom.f p q x) =
      (G.levelsMap f).doubleHom.f p q ((φ.levels X).doubleHom.f p q x) :=
    funext fun i => φ.f_map (f.isRegular p i.down) q _
  have h₂ (p q x) : (ψ.levels Y).doubleHom.f p q ((H.levelsMap f).doubleHom.f p q x) =
      (G.levelsMap f).doubleHom.f p q ((ψ.levels X).doubleHom.f p q x) :=
    funext fun i => ψ.f_map (f.isRegular p i.down) q _
  rw [DoubleComplex.Hom.isStrict_iff_of_isQuasiIso (ψ.isQuasiIso_doubleHom X hψ)
    (ψ.isQuasiIso_doubleHom Y hψ) h₂, ← DoubleComplex.Hom.isStrict_iff_of_isQuasiIso
    (φ.isQuasiIso_doubleHom X hφ) (φ.isQuasiIso_doubleHom Y hφ) h₁]
  let C := (F.levels X).ddc (fun p => c (X.obj p)) (fun p => hc (X.obj p))
    fun p hp i q x => hmap (X.isRegular_face p hp i) q x
  let C' := (F.levels Y).ddc (fun p => c (Y.obj p)) (fun p => hc (Y.obj p))
    fun p hp i q x => hmap (Y.isRegular_face p hp i) q x
  exact DoubleComplex.Ddc.isStrict (C := C) (C' := C') (F.levelsMap f).doubleHom
    (fun p q x => funext fun i => (hmap (f.isRegular p i.down) q _).symm) n

end CochainFunctor

/-- The spaces of the points of the levels of a truncated semi-simplicial variety. -/
def levelSpace (D : SmoothTruncation Z m) : TruncatedSpace.{0} m where
  obj p := (D.obj p).points
  face p hp i := ⟨D.face p hp i, D.continuous_face p hp i⟩
  face_face := D.face_face

variable (k : Type) [CommRing k]

/-- The cohomology of the realisation of a truncated semi-simplicial variety as that of the double
complex of the singular cochains of the levels. -/
def levelCohomology (D : SmoothTruncation Z m) (n : ℕ) :
    singularCohomologyB k D.Realisation k n →ₗ[k]
      ((singularCochains k).levels D).doubleComplex.Cohomology n :=
  (levelSpace D).comparisonMap k k n

/-- The cohomology of the realisation is that of the double complex. -/
theorem levelCohomology_bijective (D : SmoothTruncation Z m) (n : ℕ) :
    Function.Bijective (levelCohomology k D n) :=
  (levelSpace D).comparisonMap_bijective k k n

namespace TruncationHomOver

variable {h : r ≤ m} {D : SmoothTruncation Z' r} {E : SmoothTruncation Z m}
  (f : TruncationHomOver g h D E)

/-- A map of truncated semi-simplicial varieties on the spaces of the points. -/
def levelSpaceHom : TruncatedSpace.Hom h (levelSpace D) (levelSpace E) where
  toFun p hp := ⟨f.toFun p hp, f.continuous p hp⟩
  face_toFun := f.face_toFun

/-- The cohomology of the double complexes of the levels is natural. -/
theorem levelCohomology_map (n : ℕ) (c : singularCohomologyB k E.Realisation k n) :
    levelCohomology k D n (singularCohomologyB.map k k n f.realisation c) =
      ((singularCochains k).levelsMap f).doubleHom.map n (levelCohomology k E n c) :=
  TruncatedSpace.comparisonMap_map k f.levelSpaceHom n c

end TruncationHomOver

/-- The restriction of the singular cochains to the first levels forgets the other columns. -/
theorem isTruncation_firstLevelsHom (X : SmoothTruncation Z m) (h : r ≤ m) :
    ((singularCochains k).levelsMap (firstLevelsHom X h)).doubleHom.IsTruncation r :=
  CochainLevels.Hom.isTruncation_doubleHom _ fun p hp q => by
    have h : (singularCochains k).map ((firstLevelsHom X h).isRegular p hp) q = LinearMap.id :=
      singularCochainMap_id k k q
    change Function.Bijective ((singularCochains k).map ((firstLevelsHom X _).isRegular p hp) q)
    rw [h]
    exact Function.bijective_id

variable {k} in
/-- The classes of the realisation that vanish on the first levels. -/
theorem levelCohomology_mem_vanishing_iff {D : SmoothTruncation Z m} (h : r ≤ m) {n : ℕ}
    {c : singularCohomologyB k D.Realisation k n} :
    levelCohomology k D n c ∈ ((singularCochains k).levels D).doubleComplex.vanishing n r ↔
      singularCohomologyB.map k k n (firstLevelsHom D h).realisation c = 0 := by
  rw [← (isTruncation_firstLevelsHom k D h).map_eq_zero_iff,
    ← TruncationHomOver.levelCohomology_map]
  exact (levelCohomology_bijective k _ n).1.eq_iff' (map_zero _)

/-- **Strictness.**  If the pull-back of a real class along a map of truncated semi-simplicial
smooth projective varieties vanishes on the first levels, it is the pull-back of a class that does
so. -/
theorem TruncationHomOver.exists_map_firstLevels_eq_zero {Y : SmoothTruncation Z' m}
    {X : SmoothTruncation Z m} (f : TruncationHomOver g le_rfl Y X) {i : ℕ} (h : r ≤ m)
    (c : singularCohomologyB ℝ X.Realisation ℝ i)
    (hc : singularCohomologyB.map ℝ ℝ i (firstLevelsHom Y h).realisation
      (singularCohomologyB.map ℝ ℝ i f.realisation c) = 0) :
    ∃ b, singularCohomologyB.map ℝ ℝ i (firstLevelsHom X h).realisation b = 0 ∧
      singularCohomologyB.map ℝ ℝ i f.realisation b =
        singularCohomologyB.map ℝ ℝ i f.realisation c := by
  rw [← levelCohomology_mem_vanishing_iff, f.levelCohomology_map ℝ] at hc
  obtain ⟨b, hb, hbc⟩ := CochainFunctor.isStrict_levelsMap isDdc_varietyConjDeriv
    varietyConjDeriv_map integralHom.product isQuasiIso_integralHom restrictVarietyHom
    isQuasiIso_restrictVarietyHom f i r _ hc
  obtain ⟨b, rfl⟩ := (levelCohomology_bijective ℝ X i).2 b
  refine ⟨b, (levelCohomology_mem_vanishing_iff h).1 hb, (levelCohomology_bijective ℝ Y i).1 ?_⟩
  rw [f.levelCohomology_map ℝ, f.levelCohomology_map ℝ, hbc]

end FurtherNotions.WeightFiltration
