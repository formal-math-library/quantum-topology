/-
The complex points of a scheme as a complex variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Basic
import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints

/-!
# The complex points of a scheme are a complex variety

Let `X` be a scheme of finite type over `ℂ`.  A function on its complex points is regular at a point
when it is the value of a regular function of `X` on a Zariski open around the point.  The affine
opens of `X` give affine charts for these functions, and finitely many of them cover the points.

## Main definitions

* `FurtherNotions.ComplexVariety.ofScheme X`: the complex points of `X` as a complex variety.

## Main results

* `FurtherNotions.isAffineChart_pointsIn`: the chart of an affine open.
* `FurtherNotions.exists_affineChart_cover`: finitely many charts cover the complex points.
* `FurtherNotions.isOpen_ofScheme_iff`: the Zariski topology is that of the scheme.
-/

open CategoryTheory AlgebraicGeometry MvPolynomial StatementNotions.SchemePoints Topology
open AlgebraicGeometry.Scheme (ValuedPoints)

namespace FurtherNotions

variable {X : Over (Spec (CommRingCat.of ℂ))}

/-- The functions on the complex points that are regular at a point: near it they are the values of
a regular function of the scheme. -/
abbrev IsSectionAt (z : analyticPoints X → ℂ) (x : analyticPoints X) : Prop :=
  ∃ (V : X.left.Opens) (s : Γ(X.left, V)), x ∈ pointsIn V ∧
    ∀ (y : analyticPoints X) (hy : y ∈ pointsIn V), z y = evalHom y hy s

/-- The chart of an affine open whose functions are polynomials in finitely many of them. -/
theorem isAffineChart_pointsIn {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    {π : MvPolynomial (Fin n) ℂ →+* Γ(X.left, U)} (hπ : Function.Surjective π)
    (hC : π.comp C = constHom U) {f : analyticPoints X → Fin n → ℂ}
    (hf : ∀ y : pointsIn U, f y = coordinates π y) :
    IsRegularChart IsSectionAt (pointsIn U) f := by
  have hres : (pointsIn U).domRestrict f = Subtype.val ∘ chart hU hπ hC := funext hf
  have heval : ∀ (y : analyticPoints X) (hy : y ∈ pointsIn U) P,
      evalHom y hy (π P) = eval (f y) P := fun y hy P => by
    rw [hf ⟨y, hy⟩, evalHom_presentation hC ⟨y, hy⟩]
  have halg : ∀ (q t : Γ(X.left, U)) (y : analyticPoints X) (hy : y ∈ pointsIn U)
      (hq : y ∈ pointsIn (X.left.basicOpen q)),
      evalHom y hq (algebraMap _ Γ(X.left, X.left.basicOpen q) t) = evalHom y hy t :=
    fun q t y _ hq => evalHom_res (X.left.basicOpen_le q) y hq t
  refine ⟨isOpen_pointsIn U, hres ▸ Topology.IsEmbedding.subtypeVal.comp
    (chart hU hπ hC).isEmbedding, ⟨RingHom.ker π, ?_⟩, fun x hx z => ⟨?_, ?_⟩⟩
  · rw [← Set.range_domRestrict, hres, Set.range_comp, (chart hU hπ hC).range_coe, Set.image_univ,
      Subtype.range_coe]
    rfl
  · rintro ⟨V, s, hxV, hs⟩
    obtain ⟨g, hgV, hgx⟩ := hU.exists_basicOpen_le (V := V)
      ⟨basePoint x, mem_pointsIn_iff.1 hxV⟩ (mem_pointsIn_iff.1 hx)
    have := hU.isLocalization_basicOpen g
    obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj g (X.left.presheaf.map (homOfLE hgV).op s)
    obtain ⟨G, rfl⟩ := hπ g
    obtain ⟨R, rfl⟩ := hπ r
    refine ⟨R * G, G ^ (m + 1), ?_, fun y hy => ?_⟩
    · rw [map_pow, ← heval x hx]
      exact pow_ne_zero _ ((mem_pointsIn_basicOpen hU _ x hx).1 (mem_pointsIn_iff.2 hgx))
    · rw [map_pow, map_mul, ← heval y hy, ← heval y hy]
      by_cases h : evalHom y hy (π G) = 0
      · simp [h]
      · have hyG := (mem_pointsIn_basicOpen hU _ y hy).2 h
        have hr' : evalHom y (pointsIn_mono hgV hyG) s * evalHom y hy (π G) ^ m =
            evalHom y hy (π R) := by
          have := congrArg (evalHom y hyG) hr
          rwa [map_mul, map_pow, evalHom_res, halg _ _ y hy, halg _ _ y hy] at this
        rw [hs y (pointsIn_mono hgV hyG), ← hr']
        ring
  · rintro ⟨P, Q, hQ, hPQ⟩
    have := hU.isLocalization_basicOpen (π Q)
    refine ⟨X.left.basicOpen (π Q), IsLocalization.mk' _ (π P)
      (⟨π Q, Submonoid.mem_powers _⟩ : Submonoid.powers (π Q)),
      (mem_pointsIn_basicOpen hU _ x hx).2 (by rwa [heval]), fun y hy => ?_⟩
    have hyU := pointsIn_mono (X.left.basicOpen_le (π Q)) hy
    have hyQ := (mem_pointsIn_basicOpen hU _ y hyU).1 hy
    have := congrArg (evalHom y hy) (IsLocalization.mk'_spec Γ(X.left, X.left.basicOpen (π Q))
      (π P) (⟨π Q, Submonoid.mem_powers _⟩ : Submonoid.powers (π Q)))
    rw [map_mul, halg _ _ y hyU, halg _ _ y hyU, mul_comm] at this
    exact mul_left_cancel₀ hyQ (by rw [this, heval, heval, hPQ y hyU])

/-- **Finitely many affine charts cover the complex points** of a scheme of finite type. -/
theorem exists_affineChart_cover [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    ∃ C : Set (Set (analyticPoints X)), C.Finite ∧ ⋃₀ C = Set.univ ∧
      ∀ U ∈ C, ∃ (n : ℕ) (f : analyticPoints X → Fin n → ℂ), IsRegularChart IsSectionAt U f := by
  obtain ⟨k, U, hU, hcover⟩ := exists_finite_affine_cover (X := X)
  refine ⟨Set.range fun i => pointsIn (U i), Set.finite_range _, ?_, ?_⟩
  · rw [Set.sUnion_range, iUnion_pointsIn hcover]
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, π, hπ, hC⟩ := exists_presentation (hU i)
    classical
    exact ⟨n, fun y => if hy : y ∈ pointsIn (U i) then coordinates π ⟨y, hy⟩ else 0,
      isAffineChart_pointsIn (hU i) hπ hC fun y => dif_pos y.2⟩

variable (X) in
/-- **The complex points of a separated scheme of finite type are a complex variety.** -/
noncomputable def ComplexVariety.ofScheme [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] : ComplexVariety (analyticPoints X) :=
  have := t2Space_analyticPoints (X := X)
  .ofRegularAt exists_affineChart_cover

variable [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

theorem isRegularAt_ofScheme {z : analyticPoints X → ℂ} {x : analyticPoints X} :
    (ComplexVariety.ofScheme X).IsRegularAt z x ↔ IsSectionAt z x :=
  have := t2Space_analyticPoints (X := X)
  ComplexVariety.isRegularAt_ofRegularAt exists_affineChart_cover

/-- The Zariski open sets of complex points are those of the open subschemes. -/
theorem isOpen_ofScheme_iff {T : Set (analyticPoints X)} :
    IsOpen[(ComplexVariety.ofScheme X).regular.1] T ↔
      ∃ V : X.left.Opens, pointsIn V = T := by
  constructor
  · intro hT
    have key (x : T) : ∃ V : X.left.Opens, x.1 ∈ pointsIn V ∧ pointsIn V ⊆ T := by
      obtain ⟨V, s, hxV, hs⟩ := hT x x.2
      obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (mem_pointsIn_iff.1 hxV)
      let g : Γ(X.left, U) := X.left.presheaf.map (homOfLE hUV).op s
      have hg (y) (hy : y ∈ pointsIn U) : evalHom y hy g = T.indicator 1 y :=
        (evalHom_res hUV y hy s).trans (hs y (pointsIn_mono hUV hy)).symm
      refine ⟨X.left.basicOpen g, ?_, fun y hy => ?_⟩
      · rw [mem_pointsIn_basicOpen hU g _ (mem_pointsIn_iff.2 hxU), hg,
          Set.indicator_of_mem x.2]
        exact one_ne_zero
      · have hyU := pointsIn_mono (X.left.basicOpen_le g) hy
        have h := (mem_pointsIn_basicOpen hU g y hyU).1 hy
        rw [hg] at h
        exact Set.mem_of_indicator_ne_zero h
    choose V hV hVT using key
    refine ⟨⨆ x, V x, ?_⟩
    rw [pointsIn_iSup]
    exact subset_antisymm (Set.iUnion_subset hVT) fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hV _⟩
  · rintro ⟨V, rfl⟩ x hx
    exact ⟨V, 1, hx, fun y hy => by rw [map_one, Set.indicator_of_mem hy, Pi.one_apply]⟩

end FurtherNotions
