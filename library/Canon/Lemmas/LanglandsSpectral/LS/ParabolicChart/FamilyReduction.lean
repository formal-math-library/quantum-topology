import Canon.Lemmas.ClassicalLanglands.BunG.Frames.BaseChange
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Induced
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.TorsorOfPoint

/-!
# Reductions of families of torsors on a two-chart curve

A family of torsors of a closed subgroup is the reduction of an induced family of torsors of the
group, with the same rows, and gives a pair of orbit points of it that agree on the overlap.  Such
a pair gives back a reduction, and maps of families extend to the induced ones and restrict to
the reductions of their orbit points.

## Main definitions and results

* `LanglandsSpectral.FamilyAlong`: a family of the group with a reduction to the subgroup.
* `LanglandsSpectral.exists_familyAlong`: induced families exist.
* `LanglandsSpectral.FamilyAlong.exists_hom`: maps of reductions extend.
* `LanglandsSpectral.FamilyAlong.exists_points`: the orbit points of a reduction.
* `LanglandsSpectral.OrbitChart.exists_familyReduction`: reductions of pairs of orbit points.
* `LanglandsSpectral.FamilyAlong.exists_hom_reduction`: maps restrict to reductions.
-/

noncomputable section

universe u

open TensorProduct Coalgebra RightComodule RightComodule.IsAlgebraCoaction HopfAlgebra
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R']

/-- A family of torsors of a group and a reduction of it to a subgroup. -/
structure FamilyAlong (π : H →ₐc[k] H') (T : TwoChartTorsor H C R)
    (U : TwoChartTorsor H' C R) where
  /-- The reduction over the first chart. -/
  hom₀ : HomAlong π (AlgHom.id k _) T.P₀ U.P₀
  /-- The reduction over the second chart. -/
  hom₁ : HomAlong π (AlgHom.id k _) T.P₁ U.P₁
  /-- The reduction over the overlap. -/
  hom : HomAlong π (AlgHom.id k _) T.P U.P
  comm₀ : hom.toAlgHom.comp T.ι₀.toAlgHom = U.ι₀.toAlgHom.comp hom₀.toAlgHom
  comm₁ : hom.toAlgHom.comp T.ι₁.toAlgHom = U.ι₁.toAlgHom.comp hom₁.toAlgHom

variable {π : H →ₐc[k] H'} {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)}
  {μ : H →ₗ[k] k}

/-- **Induced families exist.** -/
theorem exists_familyAlong (π : H →ₐc[k] H') (hσ : IsSelfPairing c σ)
    (hc : FDComod.IsComatrix (k := k) c) (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (U : TwoChartTorsor H' C R) :
    ∃ T : TwoChartTorsor H C R, Nonempty (FamilyAlong π T U) := by
  obtain ⟨P₀, ⟨r₀⟩⟩ := exists_induced π hσ hc hμ htop U.P₀
  obtain ⟨P₁, ⟨r₁⟩⟩ := exists_induced π hσ hc hμ htop U.P₁
  obtain ⟨P, ⟨r⟩⟩ := exists_induced π hσ hc hμ htop U.P
  obtain ⟨j₀, h₀, -⟩ := r₀.existsUnique_map hσ hc hμ htop r U.ι₀
  obtain ⟨j₁, h₁, -⟩ := r₁.existsUnique_map hσ hc hμ htop r U.ι₁
  exact ⟨⟨P₀, P₁, P, j₀, j₁⟩, ⟨⟨r₀, r₁, r, h₀, h₁⟩⟩⟩

namespace FamilyAlong

variable {T : TwoChartTorsor H C R} {U : TwoChartTorsor H' C R} (r : FamilyAlong π T U)
  {f : R →ₐ[k] R'} {T' : TwoChartTorsor H C R'} {U' : TwoChartTorsor H' C R'}
  (r' : FamilyAlong π T' U')

/-- A map of families and a map of their reductions commute with the reductions. -/
structure Commutes (h : TwoChartTorsor.Hom f T T') (h' : TwoChartTorsor.Hom f U U') : Prop where
  comp₀ : r'.hom₀.toAlgHom.comp h.map₀ = h'.map₀.comp r.hom₀.toAlgHom
  comp₁ : r'.hom₁.toAlgHom.comp h.map₁ = h'.map₁.comp r.hom₁.toAlgHom
  comp : r'.hom.toAlgHom.comp h.map = h'.map.comp r.hom.toAlgHom

/-- The map of pairs of rows of a reduction. -/
def mapPair (x : T.P₀.rows c × T.P₁.rows c) :
    (U.P₀.rows fun i j ↦ π (c i j)) × U.P₁.rows fun i j ↦ π (c i j) :=
  (r.hom₀.mapRows x.1, r.hom₁.mapRows x.2)

/-- Reductions have the same pairs of rows. -/
theorem bijective_mapPair (hc : FDComod.IsComatrix (k := k) c) :
    Function.Bijective (r.mapPair (c := c)) :=
  (r.hom₀.bijective_mapRows hc).prodMap (r.hom₁.bijective_mapRows hc)

variable {r r'} in
/-- Commuting maps give commuting maps of pairs of rows. -/
theorem Commutes.mapPair {h : TwoChartTorsor.Hom f T T'} {h' : TwoChartTorsor.Hom f U U'}
    (hh : r.Commutes r' h h') (x : T.P₀.rows c × T.P₁.rows c) :
    h'.mapPair (r.mapPair x) = r'.mapPair (h.mapPair x) :=
  Prod.ext (Subtype.ext (funext fun _ ↦ (DFunLike.congr_fun hh.comp₀ _).symm))
    (Subtype.ext (funext fun _ ↦ (DFunLike.congr_fun hh.comp₁ _).symm))

/-- The Čech map commutes with the reduction. -/
theorem cech_mapPair (m : ℤ) (x : T.P₀.rows c × T.P₁.rows c) :
    U.cech (fun i j ↦ π (c i j)) m (r.mapPair x) = r.hom.mapRows (T.cech c m x) := by
  show U.ι₀.mapRows (r.hom₀.mapRows x.1) -
      (↑(C.coord R ^ m) : R ⊗[k] C.A) • U.ι₁.mapRows (r.hom₁.mapRows x.2) =
    r.hom.mapRows (T.ι₀.mapRows x.1 - (↑(C.coord R ^ m) : R ⊗[k] C.A) • T.ι₁.mapRows x.2)
  rw [map_sub, map_smul]
  congr 1
  · exact Subtype.ext (funext fun _ ↦ (DFunLike.congr_fun r.comm₀ _).symm)
  · exact congrArg _ (Subtype.ext (funext fun _ ↦ (DFunLike.congr_fun r.comm₁ _).symm))

include r in
/-- Reductions have the same first cohomology. -/
theorem surjective_cech_iff (hc : FDComod.IsComatrix (k := k) c) (m : ℤ) :
    Function.Surjective (U.cech (fun i j ↦ π (c i j)) m) ↔ Function.Surjective (T.cech c m) := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨x', hx'⟩ := h (r.hom.mapRows y)
    obtain ⟨x, rfl⟩ := (r.bijective_mapPair hc).2 x'
    rw [cech_mapPair] at hx'
    exact ⟨x, (r.hom.bijective_mapRows hc).1 hx'⟩
  · obtain ⟨y, rfl⟩ := (r.hom.bijective_mapRows hc).2 y
    obtain ⟨x, rfl⟩ := h y
    exact ⟨r.mapPair x, r.cech_mapPair m x⟩

/-- Reductions have the same frames. -/
theorem isFrame_mapPair_iff (hc : FDComod.IsComatrix (k := k) c) (m : ℤ) {a : ℕ}
    (v : Fin a → T.P₀.rows c × T.P₁.rows c) :
    U.IsFrame (fun i j ↦ π (c i j)) m (fun i ↦ r.mapPair (v i)) ↔ T.IsFrame c m v := by
  have hmem : ∀ x, r.mapPair x ∈ U.sections (fun i j ↦ π (c i j)) m ↔ x ∈ T.sections c m :=
    fun x ↦ by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, cech_mapPair,
      map_eq_zero_iff _ (r.hom.bijective_mapRows hc).1]
  have hsum : ∀ s : Fin a → R, ∑ i, U.baseSMul _ (s i) (r.mapPair (v i)) =
      r.mapPair (∑ i, T.baseSMul c (s i) (v i)) := fun s ↦ by
    refine Prod.ext ?_ ?_ <;>
      simp [mapPair, TwoChartTorsor.baseSMul, Prod.fst_sum, Prod.snd_sum, map_sum]
  refine ⟨fun h ↦ ⟨fun i ↦ (hmem _).1 (h.mem i), fun x hx ↦ ?_⟩,
    fun h ↦ ⟨fun i ↦ (hmem _).2 (h.mem i), fun x hx ↦ ?_⟩⟩
  · obtain ⟨s, hs, huniq⟩ := h.existsUnique _ ((hmem x).2 hx)
    exact ⟨s, (r.bijective_mapPair hc).1 ((hsum s).symm.trans hs),
      fun s' hs' ↦ huniq s' ((hsum s').trans (congrArg _ hs'))⟩
  · obtain ⟨x, rfl⟩ := (r.bijective_mapPair hc).2 x
    obtain ⟨s, hs, huniq⟩ := h.existsUnique x ((hmem x).1 hx)
    exact ⟨s, (hsum s).trans (congrArg _ hs),
      fun s' hs' ↦ huniq s' ((r.bijective_mapPair hc).1 ((hsum s').symm.trans hs'))⟩

/-- **Maps of reductions extend to the families they reduce.** -/
theorem exists_hom (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (h' : TwoChartTorsor.Hom f U U') :
    ∃ h : TwoChartTorsor.Hom f T T', r.Commutes r' h h' := by
  obtain ⟨h₀, e₀, -⟩ := r.hom₀.existsUnique_map hσ hc hμ htop r'.hom₀ h'.hom₀
  obtain ⟨h₁, e₁, -⟩ := r.hom₁.existsUnique_map hσ hc hμ htop r'.hom₁ h'.hom₁
  obtain ⟨hh, e, -⟩ := r.hom.existsUnique_map hσ hc hμ htop r'.hom h'.homOverlap
  have sq₀ : hh.toAlgHom.comp T.ι₀.toAlgHom = T'.ι₀.toAlgHom.comp h₀.toAlgHom := by
    let χ := (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp ((C.res₀ R).restrictScalars k)
    refine congrArg AffineTorsor.Hom.toAlgHom (a₁ := hh.comp T.ι₀ (χ := χ) fun _ ↦ rfl)
      (a₂ := T'.ι₀.comp h₀ (χ := χ) fun b ↦ TwoChartTorsor.map_res C.i₀ f b) ?_
    refine (r.hom₀.existsUnique_map hσ hc hμ htop r'.hom
      (h'.homOverlap.comp U.ι₀ (χ := χ) fun _ ↦ rfl)).unique ?_ ?_
    · show r'.hom.toAlgHom.comp (hh.toAlgHom.comp T.ι₀.toAlgHom) =
        (h'.map.comp U.ι₀.toAlgHom).comp r.hom₀.toAlgHom
      rw [← AlgHom.comp_assoc, e, AlgHom.comp_assoc, r.comm₀, ← AlgHom.comp_assoc]
      rfl
    · show r'.hom.toAlgHom.comp (T'.ι₀.toAlgHom.comp h₀.toAlgHom) =
        (h'.map.comp U.ι₀.toAlgHom).comp r.hom₀.toAlgHom
      rw [← AlgHom.comp_assoc, r'.comm₀, AlgHom.comp_assoc, e₀, ← AlgHom.comp_assoc, h'.comm₀]
      rfl
  have sq₁ : hh.toAlgHom.comp T.ι₁.toAlgHom = T'.ι₁.toAlgHom.comp h₁.toAlgHom := by
    let χ := (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp ((C.res₁ R).restrictScalars k)
    refine congrArg AffineTorsor.Hom.toAlgHom (a₁ := hh.comp T.ι₁ (χ := χ) fun _ ↦ rfl)
      (a₂ := T'.ι₁.comp h₁ (χ := χ) fun b ↦ TwoChartTorsor.map_res C.i₁ f b) ?_
    refine (r.hom₁.existsUnique_map hσ hc hμ htop r'.hom
      (h'.homOverlap.comp U.ι₁ (χ := χ) fun _ ↦ rfl)).unique ?_ ?_
    · show r'.hom.toAlgHom.comp (hh.toAlgHom.comp T.ι₁.toAlgHom) =
        (h'.map.comp U.ι₁.toAlgHom).comp r.hom₁.toAlgHom
      rw [← AlgHom.comp_assoc, e, AlgHom.comp_assoc, r.comm₁, ← AlgHom.comp_assoc]
      rfl
    · show r'.hom.toAlgHom.comp (T'.ι₁.toAlgHom.comp h₁.toAlgHom) =
        (h'.map.comp U.ι₁.toAlgHom).comp r.hom₁.toAlgHom
      rw [← AlgHom.comp_assoc, r'.comm₁, AlgHom.comp_assoc, e₁, ← AlgHom.comp_assoc, h'.comm₁]
      rfl
  exact ⟨⟨h₀.toAlgHom, h₁.toAlgHom, hh.toAlgHom, h₀.map_algebraMap, h₁.map_algebraMap,
    hh.map_algebraMap, h₀.isEquivariant, h₁.isEquivariant, hh.isEquivariant, sq₀, sq₁⟩,
    ⟨e₀, e₁, e⟩⟩

include r in
/-- A change of parameters of a family changes the reduction. -/
theorem exists_familyAlong_hom (h : TwoChartTorsor.Hom f T T')
    (h' : TwoChartTorsor.Hom f U U') :
    ∃ r'' : FamilyAlong π T' U', r.Commutes r'' h h' := by
  let φ₀ := Algebra.TensorProduct.map f (AlgHom.id k C.A₀)
  let φ₁ := Algebra.TensorProduct.map f (AlgHom.id k C.A₁)
  let φ := Algebra.TensorProduct.map f (AlgHom.id k C.A)
  obtain ⟨e₀, he₀, -⟩ := HomAlong.existsUnique_extend h.hom₀ (χ := AlgHom.id k _) (χ' := φ₀)
    (fun _ ↦ rfl) (r.hom₀.homComp h'.hom₀ fun _ ↦ rfl)
  obtain ⟨e₁, he₁, -⟩ := HomAlong.existsUnique_extend h.hom₁ (χ := AlgHom.id k _) (χ' := φ₁)
    (fun _ ↦ rfl) (r.hom₁.homComp h'.hom₁ fun _ ↦ rfl)
  obtain ⟨e, he, -⟩ := HomAlong.existsUnique_extend h.homOverlap (χ := AlgHom.id k _) (χ' := φ)
    (fun _ ↦ rfl) (r.hom.homComp h'.homOverlap fun _ ↦ rfl)
  replace he₀ : e₀.toAlgHom.comp h.map₀ = h'.map₀.comp r.hom₀.toAlgHom := he₀
  replace he₁ : e₁.toAlgHom.comp h.map₁ = h'.map₁.comp r.hom₁.toAlgHom := he₁
  replace he : e.toAlgHom.comp h.map = h'.map.comp r.hom.toAlgHom := he
  refine ⟨⟨e₀, e₁, e, ?_, ?_⟩, ⟨he₀, he₁, he⟩⟩
  · refine algHom_ext_of_hom h.hom₀ (fun b ↦ ?_) ?_
    · simp [T'.ι₀.map_algebraMap, U'.ι₀.map_algebraMap, e₀.map_algebraMap, e.map_algebraMap]
    · show (e.toAlgHom.comp T'.ι₀.toAlgHom).comp h.map₀ =
        (U'.ι₀.toAlgHom.comp e₀.toAlgHom).comp h.map₀
      rw [AlgHom.comp_assoc, ← h.comm₀, ← AlgHom.comp_assoc, he, AlgHom.comp_assoc, r.comm₀,
        ← AlgHom.comp_assoc, h'.comm₀, AlgHom.comp_assoc, ← he₀, ← AlgHom.comp_assoc]
  · refine algHom_ext_of_hom h.hom₁ (fun b ↦ ?_) ?_
    · simp [T'.ι₁.map_algebraMap, U'.ι₁.map_algebraMap, e₁.map_algebraMap, e.map_algebraMap]
    · show (e.toAlgHom.comp T'.ι₁.toAlgHom).comp h.map₁ =
        (U'.ι₁.toAlgHom.comp e₁.toAlgHom).comp h.map₁
      rw [AlgHom.comp_assoc, ← h.comm₁, ← AlgHom.comp_assoc, he, AlgHom.comp_assoc, r.comm₁,
        ← AlgHom.comp_assoc, h'.comm₁, AlgHom.comp_assoc, ← he₁, ← AlgHom.comp_assoc]

variable (O : OrbitChart π)

/-- An equivariant map with constant values on a reduction is determined. -/
theorem eq_of_map_eq_counit {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
    {P' : AffineTorsor k H' B} (q : HomAlong π (AlgHom.id k B) P P') {ψ ψ' : O.Q →ₐ[k] P.A}
    (hψ : O.coaction.IsEquivariant P.coaction ψ.toLinearMap)
    (hψ' : O.coaction.IsEquivariant P.coaction ψ'.toLinearMap)
    (e : ∀ x : O.Q, q.toAlgHom (ψ x) = algebraMap k P'.A (counit (R := k) (x : H)))
    (e' : ∀ x : O.Q, q.toAlgHom (ψ' x) = algebraMap k P'.A (counit (R := k) (x : H))) :
    ψ = ψ' := by
  refine AlgHom.ext fun x ↦ q.injective_shearHom ?_
  have key : ∀ (χ : O.Q →ₐ[k] P.A), O.coaction.IsEquivariant P.coaction χ.toLinearMap →
      (∀ y : O.Q, q.toAlgHom (χ y) = algebraMap k P'.A (counit (R := k) (y : H))) →
      q.shearHom (χ x) = (1 : P'.A) ⊗ₜ[k] (x : H) := fun χ hχ hc ↦ by
    rw [q.shearHom_apply, ← AlgHom.toLinearMap_apply χ, ← hχ.apply]
    have h := congrArg ((counit (R := k) (A := H)).rTensor H) (O.comul_coe x)
    rw [Coalgebra.rTensor_counit_comul] at h
    have h' := congrArg (fun z ↦ (Algebra.linearMap k P'.A).rTensor H z) h
    simp only [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one] at h'
    rw [h']
    induction O.coaction.coact x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul y d => simp [hc]
  rw [key ψ hψ e, key ψ' hψ' e']

/-- **A reduction gives a pair of orbit points agreeing on the overlap.** -/
theorem exists_points :
    ∃ (ψ₀ : O.Q →ₐ[k] T.P₀.A) (ψ₁ : O.Q →ₐ[k] T.P₁.A),
      O.IsPoint T.P₀ ψ₀ ∧ O.IsPoint T.P₁ ψ₁ ∧
      T.ι₀.toAlgHom.comp ψ₀ = T.ι₁.toAlgHom.comp ψ₁ ∧
      (∀ x : O.Q, r.hom₀.toAlgHom (ψ₀ x) = algebraMap k U.P₀.A (counit (R := k) (x : H))) ∧
      ∀ x : O.Q, r.hom₁.toAlgHom (ψ₁ x) = algebraMap k U.P₁.A (counit (R := k) (x : H)) := by
  obtain ⟨ψ₀, h₀, e₀, -⟩ := O.exists_isPoint r.hom₀
  obtain ⟨ψ₁, h₁, e₁, -⟩ := O.exists_isPoint r.hom₁
  refine ⟨ψ₀, ψ₁, h₀, h₁, eq_of_map_eq_counit O r.hom (h₀.comp O T.ι₀).isEquivariant
    (h₁.comp O T.ι₁).isEquivariant (fun x ↦ ?_) (fun x ↦ ?_), e₀, e₁⟩
  · show (r.hom.toAlgHom.comp T.ι₀.toAlgHom) (ψ₀ x) = _
    rw [r.comm₀, AlgHom.comp_apply, e₀, AlgHom.commutes]
  · show (r.hom.toAlgHom.comp T.ι₁.toAlgHom) (ψ₁ x) = _
    rw [r.comm₁, AlgHom.comp_apply, e₁, AlgHom.commutes]

variable {O}

/-- **A map of families that respects orbit points restricts to their reductions.** -/
theorem exists_hom_reduction {ψ₀ : O.Q →ₐ[k] T.P₀.A} {ψ₁ : O.Q →ₐ[k] T.P₁.A}
    (hs₀ : Function.Surjective r.hom₀.toAlgHom) (hs₁ : Function.Surjective r.hom₁.toAlgHom)
    (hs : Function.Surjective r.hom.toAlgHom)
    (hk₀ : RingHom.ker r.hom₀.toAlgHom = O.pointIdeal ψ₀)
    (hk₁ : RingHom.ker r.hom₁.toAlgHom = O.pointIdeal ψ₁)
    (hk : RingHom.ker r.hom.toAlgHom = O.pointIdeal (T.ι₀.toAlgHom.comp ψ₀))
    (h : TwoChartTorsor.Hom f T T')
    (e₀ : ∀ x : O.Q, r'.hom₀.toAlgHom (h.map₀ (ψ₀ x)) =
      algebraMap k U'.P₀.A (counit (R := k) (x : H)))
    (e₁ : ∀ x : O.Q, r'.hom₁.toAlgHom (h.map₁ (ψ₁ x)) =
      algebraMap k U'.P₁.A (counit (R := k) (x : H))) :
    ∃ h' : TwoChartTorsor.Hom f U U', r.Commutes r' h h' := by
  obtain ⟨g₀, hg₀, -⟩ := O.existsUnique_map_reduction hs₀ hk₀ r'.hom₀ h.hom₀ e₀
  obtain ⟨g₁, hg₁, -⟩ := O.existsUnique_map_reduction hs₁ hk₁ r'.hom₁ h.hom₁ e₁
  obtain ⟨g, hg, -⟩ := O.existsUnique_map_reduction hs hk r'.hom h.homOverlap fun x ↦ by
    show r'.hom.toAlgHom ((h.map.comp T.ι₀.toAlgHom) (ψ₀ x)) = _
    rw [h.comm₀]
    show (r'.hom.toAlgHom.comp T'.ι₀.toAlgHom) (h.map₀ (ψ₀ x)) = _
    rw [r'.comm₀, AlgHom.comp_apply, e₀, AlgHom.commutes]
  replace hg₀ : g₀.toAlgHom.comp r.hom₀.toAlgHom = r'.hom₀.toAlgHom.comp h.map₀ := hg₀
  replace hg₁ : g₁.toAlgHom.comp r.hom₁.toAlgHom = r'.hom₁.toAlgHom.comp h.map₁ := hg₁
  replace hg : g.toAlgHom.comp r.hom.toAlgHom = r'.hom.toAlgHom.comp h.map := hg
  refine ⟨⟨g₀.toAlgHom, g₁.toAlgHom, g.toAlgHom, g₀.map_algebraMap, g₁.map_algebraMap,
    g.map_algebraMap, g₀.isEquivariant, g₁.isEquivariant, g.isEquivariant, ?_, ?_⟩,
    ⟨hg₀.symm, hg₁.symm, hg.symm⟩⟩
  · refine (AlgHom.cancel_right hs₀).1 ?_
    rw [AlgHom.comp_assoc, ← r.comm₀, ← AlgHom.comp_assoc, hg, AlgHom.comp_assoc, h.comm₀,
      ← AlgHom.comp_assoc, r'.comm₀, AlgHom.comp_assoc, ← hg₀, ← AlgHom.comp_assoc]
  · refine (AlgHom.cancel_right hs₁).1 ?_
    rw [AlgHom.comp_assoc, ← r.comm₁, ← AlgHom.comp_assoc, hg, AlgHom.comp_assoc, h.comm₁,
      ← AlgHom.comp_assoc, r'.comm₁, AlgHom.comp_assoc, ← hg₁, ← AlgHom.comp_assoc]

/-- Maps of reductions out of a surjective one are determined by the maps they restrict. -/
theorem maps_eq_of_commutes (hs₀ : Function.Surjective r.hom₀.toAlgHom)
    (hs₁ : Function.Surjective r.hom₁.toAlgHom) (hs : Function.Surjective r.hom.toAlgHom)
    {h g : TwoChartTorsor.Hom f T T'} {h' g' : TwoChartTorsor.Hom f U U'}
    (hh : r.Commutes r' h h') (hg : r.Commutes r' g g') (e₀ : h.map₀ = g.map₀)
    (e₁ : h.map₁ = g.map₁) (e : h.map = g.map) :
    h'.map₀ = g'.map₀ ∧ h'.map₁ = g'.map₁ ∧ h'.map = g'.map :=
  ⟨(AlgHom.cancel_right hs₀).1 (by rw [← hh.comp₀, ← hg.comp₀, e₀]),
    (AlgHom.cancel_right hs₁).1 (by rw [← hh.comp₁, ← hg.comp₁, e₁]),
    (AlgHom.cancel_right hs).1 (by rw [← hh.comp, ← hg.comp, e])⟩

end FamilyAlong

namespace OrbitChart

variable (O : OrbitChart π) {T : TwoChartTorsor H C R}

/-- **A pair of orbit points agreeing on the overlap gives a reduction.** -/
theorem exists_familyReduction (hπ : Function.Surjective π) {ψ₀ : O.Q →ₐ[k] T.P₀.A}
    {ψ₁ : O.Q →ₐ[k] T.P₁.A} (h₀ : O.IsPoint T.P₀ ψ₀) (h₁ : O.IsPoint T.P₁ ψ₁)
    (heq : T.ι₀.toAlgHom.comp ψ₀ = T.ι₁.toAlgHom.comp ψ₁) :
    ∃ (U : TwoChartTorsor H' C R) (r : FamilyAlong π T U),
      Function.Surjective r.hom₀.toAlgHom ∧ Function.Surjective r.hom₁.toAlgHom ∧
      Function.Surjective r.hom.toAlgHom ∧
      RingHom.ker r.hom₀.toAlgHom = O.pointIdeal ψ₀ ∧
      RingHom.ker r.hom₁.toAlgHom = O.pointIdeal ψ₁ ∧
      RingHom.ker r.hom.toAlgHom = O.pointIdeal (T.ι₀.toAlgHom.comp ψ₀) := by
  obtain ⟨P₀, r₀, s₀, k₀⟩ := h₀.exists_reduction O hπ
  obtain ⟨P₁, r₁, s₁, k₁⟩ := h₁.exists_reduction O hπ
  obtain ⟨P, r, s, k'⟩ := (h₀.comp O T.ι₀).exists_reduction O hπ
  have hv : ∀ x : O.Q, r.toAlgHom (T.ι₀.toAlgHom (ψ₀ x)) =
      algebraMap k P.A (counit (R := k) (x : H)) := fun x ↦ by
    rw [← sub_eq_zero, ← r.toAlgHom.commutes, ← map_sub]
    exact (k'.symm ▸ Ideal.subset_span ⟨x, rfl⟩ :
      T.ι₀.toAlgHom (ψ₀ x) - algebraMap k T.P.A (counit (R := k) (x : H)) ∈
        RingHom.ker r.toAlgHom)
  obtain ⟨j₀, hj₀, -⟩ := O.existsUnique_map_reduction s₀ k₀ r T.ι₀ hv
  obtain ⟨j₁, hj₁, -⟩ := O.existsUnique_map_reduction s₁ k₁ r T.ι₁ fun x ↦ by
    rw [← AlgHom.comp_apply T.ι₁.toAlgHom, ← heq]
    exact hv x
  exact ⟨⟨P₀, P₁, P, j₀, j₁⟩, ⟨r₀, r₁, r, hj₀.symm, hj₁.symm⟩, s₀, s₁, s, k₀, k₁, k'⟩

end OrbitChart

end LanglandsSpectral
