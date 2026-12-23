/-
Exchanges of a circle tube and a sphere tube in closed four-manifolds.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.SurgeryMap
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.HandleCalculus.Proofs.Stable.Stabilisation

/-!
# Exchanges of tubes in closed four-manifolds

A circle tube in a closed four-manifold `Z` and a sphere tube in `M` are exchanged by a
diffeomorphism of the complements of their cores that swaps the meridians.  Thus `M` is the
surgery of `Z` along the circle and `Z` that of `M` along the sphere, and each is determined by
the other one with its tube.

## Main definitions

* `HandleCalculus.Wall.IsCircleTube`, `HandleCalculus.Wall.IsSphereTube`: positive tubes.
* `HandleCalculus.Wall.IsExchange`: the exchange of a circle tube and a sphere tube.

## Main results

* `HandleCalculus.Wall.exists_exchange_of_sphereProductSum`: a sum with `S² × S²` is an exchange.
* `HandleCalculus.Wall.IsExchange.equiv_source`, `HandleCalculus.Wall.IsExchange.equiv_target`:
  an exchange is determined by one side.
-/

open Set Function Filter Topology Metric Module
open Manifold.CircleSurgery (circleVector retraction_smul retraction_coe)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- A closed oriented four-manifold, as a bordism from the empty three-manifold to itself. -/
abbrev ClosedFour :=
  BordismB (BordismB.ClosedOrientedManifold.empty 3) (BordismB.ClosedOrientedManifold.empty 3)

/-- The model of a tube about a circle. -/
abbrev CircleModel := EuclideanSpace ℝ (Fin 3) × Circle

/-- The model of a tube about a sphere. -/
abbrev SphereModel :=
  sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)

/-- The core of a tube about a circle. -/
def circleCore {W : ClosedFour} (T : CircleModel → W.carrier) : Set W.carrier :=
  T '' {p | p.1 = 0}

/-- The core of a tube about a sphere. -/
def sphereCore {W : ClosedFour} (F : SphereModel → W.carrier) : Set W.carrier :=
  F '' {q | q.2 = 0}

/-- A positive tube about a circle. -/
structure IsCircleTube (W : ClosedFour) (T : CircleModel → W.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T
  injective : Injective T
  preserves : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
    W.orientation T

/-- A positive tube about a sphere. -/
structure IsSphereTube (W : ClosedFour) (F : SphereModel → W.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F
  injective : Injective F
  preserves : ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
    W.orientation F

/-- The tubes `T` in `Z` and `F` in `M` are exchanged by `h`: off the cores it is a positive
diffeomorphism of `Z` onto `M` which sends `(a, θ)` to `(a / ‖a‖, ‖a‖ θ)`. -/
structure IsExchange (Z M : ClosedFour) (T : CircleModel → Z.carrier)
    (F : SphereModel → M.carrier) (h : Z.carrier → M.carrier) : Prop where
  circleTube : IsCircleTube Z T
  sphereTube : IsSphereTube M F
  isLocalDiffeomorphAt : ∀ z ∉ circleCore T, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h z
  preservesAt : ∀ z ∉ circleCore T, Z.orientation.PreservesAt M.orientation h z
  injOn : InjOn h (circleCore T)ᶜ
  image_eq : h '' (circleCore T)ᶜ = (sphereCore F)ᶜ
  map_tube : ∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle,
    h (T (a, θ)) = F (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ)

variable {Z Z' M M' : ClosedFour}

/-- A closed four-manifold has no boundary point, so a positive diffeomorphism of two of them is
an equivalence of bordisms. -/
theorem equiv_of_diffeomorph (ψ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z'.carrier)
    (hψ : Z.orientation.Preserves Z'.orientation ψ) : Z.Equiv Z' :=
  BordismB.equiv_of_boundary ψ hψ (fun x => x.elim) fun x => x.elim

/-- Every closed four-manifold connected by hypothesis and summed with `S² × S²` arises by an
exchange. -/
theorem exists_exchange_of_sphereProductSum [ConnectedSpace Z.carrier]
    (hs : BordismB.IsSphereProductSum Z M) :
    ∃ T F h, IsExchange Z M T F h := by
  obtain ⟨T, F, h, hT, hF, hloc, hinj, himg, htube, -, -⟩ := hs.exists_surgeryMap
  exact ⟨T, F, h, ⟨hT.1, hT.2.1, hT.2.2⟩, ⟨hF.1, hF.2.1, hF.2.2⟩, fun z hz => (hloc z hz).1,
    fun z hz => (hloc z hz).2, hinj, himg, htube⟩

/-- The core of a circle tube is closed. -/
theorem IsCircleTube.isClosed_core {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T) :
    IsClosed (circleCore T) := by
  have : {p : CircleModel | p.1 = 0} = ({0} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ univ := by
    ext p; simp
  rw [circleCore, this]
  exact ((isCompact_singleton.prod isCompact_univ).image
    hT.isLocalDiffeomorph.contMDiff.continuous).isClosed

/-- The core of a sphere tube is closed. -/
theorem IsSphereTube.isClosed_core {F : SphereModel → M.carrier} (hF : IsSphereTube M F) :
    IsClosed (sphereCore F) := by
  have : {q : SphereModel | q.2 = 0} = univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext q; simp
  rw [sphereCore, this]
  exact ((isCompact_univ.prod isCompact_singleton).image
    hF.isLocalDiffeomorph.contMDiff.continuous).isClosed

/-- Every unit vector of the plane is the vector of a point of the circle. -/
theorem exists_circleVector_eq {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    ∃ θ : Circle, circleVector θ = v := by
  have h : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    rw [← Manifold.CircleSurgery.norm_sq_fin_two, hv, one_pow]
  refine ⟨⟨⟨v 0, v 1⟩, ?_⟩, ?_⟩
  · rw [Submonoid.unitSphere, ← Submonoid.mem_carrier]
    simpa [Complex.norm_def, Complex.normSq_apply, ← sq] using h
  · ext i
    fin_cases i <;> simp [circleVector]

/-- The range of a circle tube is open. -/
theorem IsCircleTube.isOpen_range {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T) :
    IsOpen (range T) :=
  hT.isLocalDiffeomorph.isOpen_range

/-- A point of a circle tube is on the core exactly when its normal coordinate vanishes. -/
theorem IsCircleTube.mem_core_iff {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T)
    {p : CircleModel} : T p ∈ circleCore T ↔ p.1 = 0 :=
  hT.injective.mem_set_image

/-- A point of a sphere tube is on the core exactly when its normal coordinate vanishes. -/
theorem IsSphereTube.mem_core_iff {F : SphereModel → M.carrier} (hF : IsSphereTube M F)
    {q : SphereModel} : F q ∈ sphereCore F ↔ q.2 = 0 :=
  hF.injective.mem_set_image

namespace IsExchange

variable {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier}

/-- The exchange does not meet the core of the sphere. -/
theorem apply_notMem (e : IsExchange Z M T F h) {z : Z.carrier} (hz : z ∉ circleCore T) :
    h z ∉ sphereCore F :=
  e.image_eq.subset ⟨z, hz, rfl⟩

/-- Every point off the core of the sphere is a value of the exchange off the circle. -/
theorem exists_apply_eq (e : IsExchange Z M T F h) {y : M.carrier} (hy : y ∉ sphereCore F) :
    ∃ z, z ∉ circleCore T ∧ h z = y :=
  e.image_eq.symm.subset hy

/-- The exchange off the cores of two circle tubes with the same sphere tube extends over the
cores. -/
theorem exists_sourceMap {T' : CircleModel → Z'.carrier} {h' : Z'.carrier → M.carrier}
    (e : IsExchange Z M T F h) (e' : IsExchange Z' M T' F h') :
    ∃ f : Z.carrier → Z'.carrier, (∀ z ∉ circleCore T, f z ∉ circleCore T' ∧ h' (f z) = h z) ∧
      ∀ p, f (T p) = T' p := by
  have hex : ∀ z, ∃ w, (∀ p, T p = z → w = T' p) ∧
      (z ∉ circleCore T → w ∉ circleCore T' ∧ h' w = h z) := by
    intro z
    by_cases hz : z ∈ range T
    · obtain ⟨⟨a, θ⟩, rfl⟩ := hz
      refine ⟨T' (a, θ), fun p hp => by rw [e.circleTube.injective hp], fun hc => ?_⟩
      have ha : a ≠ 0 := fun ha => hc (e.circleTube.mem_core_iff.2 ha)
      exact ⟨fun hc' => ha (e'.circleTube.mem_core_iff.1 hc'),
        (e'.map_tube a ha θ).trans (e.map_tube a ha θ).symm⟩
    · have hc : z ∉ circleCore T := fun hc => hz (image_subset_range _ _ hc)
      obtain ⟨w, hw, hwe⟩ := e'.exists_apply_eq (e.apply_notMem hc)
      exact ⟨w, fun p hp => absurd ⟨p, hp⟩ hz, fun _ => ⟨hw, hwe⟩⟩
  choose f hf₁ hf₂ using hex
  exact ⟨f, hf₂, fun p => hf₁ _ p rfl⟩

/-- **A surgery on a sphere tube is unique**: two exchanges with the same sphere tube have
equivalent sources, by a diffeomorphism that carries one circle tube to the other. -/
theorem exists_diffeomorph_source {T' : CircleModel → Z'.carrier} {h' : Z'.carrier → M.carrier}
    (e : IsExchange Z M T F h) (e' : IsExchange Z' M T' F h') :
    ∃ ψ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z'.carrier, Z.orientation.Preserves Z'.orientation ψ ∧
      (∀ p, ψ (T p) = T' p) ∧ ∀ z ∉ circleCore T, h' (ψ z) = h z := by
  obtain ⟨f, hf, hfT⟩ := e.exists_sourceMap e'
  obtain ⟨g, hg, hgT⟩ := e'.exists_sourceMap e
  have hgf : ∀ z, g (f z) = z := fun z => by
    by_cases hz : z ∈ circleCore T
    · obtain ⟨p, -, rfl⟩ := hz
      rw [hfT, hgT]
    · exact e.injOn (hg _ (hf z hz).1).1 hz ((hg _ (hf z hz).1).2.trans (hf z hz).2)
  have hfg : ∀ z, f (g z) = z := fun z => by
    by_cases hz : z ∈ circleCore T'
    · obtain ⟨p, -, rfl⟩ := hz
      rw [hgT, hfT]
    · exact e'.injOn (hf _ (hg z hz).1).1 hz ((hf _ (hg z hz).1).2.trans (hg z hz).2)
  have hfd : ∀ z ∉ circleCore T, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f z := fun z hz => by
    have hd := e'.isLocalDiffeomorphAt _ (hf z hz).1
    have hc : ContinuousAt h z := (e.isLocalDiffeomorphAt z hz).contMDiffAt.continuousAt
    have hopen : (circleCore T')ᶜ ∈ 𝓝 (hd.localInverse (h' (f z))) := by
      rw [hd.localInverse_left_inv hd.localInverse_mem_target]
      exact e'.circleTube.isClosed_core.isOpen_compl.mem_nhds (hf z hz).1
    have h1 : ∀ᶠ y in 𝓝 (h' (f z)), hd.localInverse y ∈ (circleCore T')ᶜ :=
      hd.localInverse_contMDiffAt.continuousAt.eventually_mem hopen
    have h2 : ∀ᶠ y in 𝓝 (h' (f z)), h' (hd.localInverse y) = y :=
      hd.localInverse_eventuallyEq_right
    have h3 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ hd.localInverse (h' (f z)) :=
      hd.localInverse_isLocalDiffeomorphAt
    rw [(hf z hz).2] at h1 h2 h3
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ (e.isLocalDiffeomorphAt z hz) h3) ?_
    filter_upwards [hc.eventually h1, hc.eventually h2,
      e.circleTube.isClosed_core.isOpen_compl.mem_nhds hz] with w hw hw' hw''
    exact (e'.injOn (hf w hw'').1 hw ((hf w hw'').2.trans hw'.symm)).symm
  have hloc : ∀ z, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f z ∧
      Z.orientation.PreservesAt Z'.orientation f z := by
    intro z
    by_cases hz : z ∈ circleCore T
    · obtain ⟨p, -, rfl⟩ := hz
      have hev : f ∘ T = T' := funext hfT
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right
        (e.circleTube.isLocalDiffeomorph p)
        (show IsLocalDiffeomorphAt _ (𝓡∂ 4) ∞ (f ∘ T) p by
          rw [hev]; exact e'.circleTube.isLocalDiffeomorph p)
      exact ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (e.circleTube.preserves p)
        (by rw [hev]; exact e'.circleTube.preserves p)
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        ((e.circleTube.isLocalDiffeomorph p).contMDiffAt.mdifferentiableAt (by simp))⟩
    · have hev : h' ∘ f =ᶠ[𝓝 z] h :=
        eventually_of_mem (e.circleTube.isClosed_core.isOpen_compl.mem_nhds hz)
          fun w hw => (hf w hw).2
      have hd := e'.isLocalDiffeomorphAt _ (hf z hz).1
      have h2 := hfd z hz
      exact ⟨h2, Manifold.Orientation.PreservesAt.of_comp_left
        (e'.preservesAt _ (hf z hz).1) ((e.preservesAt z hz).congr_of_eventuallyEq hev.symm)
        (hd.contMDiffAt.mdifferentiableAt (by simp))
        (h2.contMDiffAt.mdifferentiableAt (by simp))⟩
  have hl : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ f := fun z => (hloc z).1
  refine ⟨hl.diffeomorphOfBijective
    ⟨LeftInverse.injective hgf, RightInverse.surjective hfg⟩, fun z => (hloc z).2, hfT,
    fun z hz => (hf z hz).2⟩

/-- **A surgery on a sphere tube is unique** up to equivalence of bordisms. -/
theorem equiv_source {T' : CircleModel → Z'.carrier} {h' : Z'.carrier → M.carrier}
    (e : IsExchange Z M T F h) (e' : IsExchange Z' M T' F h') : Z.Equiv Z' :=
  let ⟨ψ, hψ, _⟩ := e.exists_diffeomorph_source e'
  equiv_of_diffeomorph ψ hψ

/-- The values of two exchanges with the same circle tube give a map of the targets which carries
one sphere tube to the other. -/
theorem exists_targetMap {F' : SphereModel → M'.carrier} {h' : Z.carrier → M'.carrier}
    (e : IsExchange Z M T F h) (e' : IsExchange Z M' T F' h') :
    ∃ f : M.carrier → M'.carrier, (∀ z ∉ circleCore T, f (h z) = h' z) ∧
      ∀ q, f (F q) = F' q := by
  have hex : ∀ y, ∃ w, (∀ q, F q = y → w = F' q) ∧
      ∀ z ∉ circleCore T, h z = y → w = h' z := by
    intro y
    by_cases hy : y ∈ range F
    · obtain ⟨q, rfl⟩ := hy
      refine ⟨F' q, fun q' hq' => by rw [e.sphereTube.injective hq'], fun z hz hzq => ?_⟩
      have hq : q.2 ≠ 0 := fun hq => e.apply_notMem hz (hzq ▸ e.sphereTube.mem_core_iff.2 hq)
      obtain ⟨s, v⟩ := q
      obtain ⟨θ, hθ⟩ := exists_circleVector_eq (v := ‖v‖⁻¹ • v)
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)])
      have ha : ‖v‖ • (s : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
        simpa using ⟨hq, ne_zero_of_mem_unit_sphere s⟩
      have hv : (Schoenflies.sphereRetraction 2 (‖v‖ • (s : EuclideanSpace ℝ (Fin 3))),
          ‖‖v‖ • (s : EuclideanSpace ℝ (Fin 3))‖ • circleVector θ) = ((s, v) : SphereModel) := by
        refine Prod.ext ?_ ?_
        · exact (retraction_smul (norm_pos_iff.2 hq) (ne_zero_of_mem_unit_sphere s)).trans
            (retraction_coe s)
        · show ‖‖v‖ • (s : EuclideanSpace ℝ (Fin 3))‖ • circleVector θ = v
          rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one, hθ, smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.2 hq), one_smul]
      have hzT : z = T (‖v‖ • (s : EuclideanSpace ℝ (Fin 3)), θ) := e.injOn hz
        (fun hc => ha (e.circleTube.mem_core_iff.1 hc))
        (hzq.trans ((congrArg F hv).symm.trans (e.map_tube _ ha θ).symm))
      rw [hzT, e'.map_tube _ ha θ, hv]
    · have hc : y ∉ sphereCore F := fun hc => hy (image_subset_range _ _ hc)
      obtain ⟨z, hz, rfl⟩ := e.exists_apply_eq hc
      exact ⟨h' z, fun q hq => absurd ⟨q, hq⟩ hy, fun w hw hwz => by rw [e.injOn hw hz hwz]⟩
  choose f hf₁ hf₂ using hex
  exact ⟨f, fun z hz => hf₂ _ z hz rfl, fun q => hf₁ _ q rfl⟩

/-- **A surgery on a circle tube is unique**: two exchanges with the same circle tube have
targets related by a positive diffeomorphism that carries one sphere tube to the other. -/
theorem exists_diffeomorph_target {F' : SphereModel → M'.carrier} {h' : Z.carrier → M'.carrier}
    (e : IsExchange Z M T F h) (e' : IsExchange Z M' T F' h') :
    ∃ ψ : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M'.carrier, M.orientation.Preserves M'.orientation ψ ∧
      (∀ q, ψ (F q) = F' q) ∧ ∀ z ∉ circleCore T, ψ (h z) = h' z := by
  obtain ⟨f, hf, hfF⟩ := e.exists_targetMap e'
  obtain ⟨g, hg, hgF⟩ := e'.exists_targetMap e
  have hgf : ∀ y, g (f y) = y := fun y => by
    by_cases hy : y ∈ sphereCore F
    · obtain ⟨q, -, rfl⟩ := hy
      rw [hfF, hgF]
    · obtain ⟨z, hz, rfl⟩ := e.exists_apply_eq hy
      rw [hf z hz, hg z hz]
  have hfg : ∀ y, f (g y) = y := fun y => by
    by_cases hy : y ∈ sphereCore F'
    · obtain ⟨q, -, rfl⟩ := hy
      rw [hgF, hfF]
    · obtain ⟨z, hz, rfl⟩ := e'.exists_apply_eq hy
      rw [hg z hz, hf z hz]
  have hloc : ∀ y, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y ∧
      M.orientation.PreservesAt M'.orientation f y := by
    intro y
    by_cases hy : y ∈ sphereCore F
    · obtain ⟨q, -, rfl⟩ := hy
      have hev : f ∘ F = F' := funext hfF
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right
        (e.sphereTube.isLocalDiffeomorph q)
        (show IsLocalDiffeomorphAt _ (𝓡∂ 4) ∞ (f ∘ F) q by
          rw [hev]; exact e'.sphereTube.isLocalDiffeomorph q)
      exact ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (e.sphereTube.preserves q)
        (by rw [hev]; exact e'.sphereTube.preserves q)
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        ((e.sphereTube.isLocalDiffeomorph q).contMDiffAt.mdifferentiableAt (by simp))⟩
    · obtain ⟨z, hz, rfl⟩ := e.exists_apply_eq hy
      have hev : f ∘ h =ᶠ[𝓝 z] h' :=
        eventually_of_mem (e.circleTube.isClosed_core.isOpen_compl.mem_nhds hz) fun w hw => hf w hw
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (e.isLocalDiffeomorphAt z hz)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (e'.isLocalDiffeomorphAt z hz)
          hev.symm)
      exact ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (e.preservesAt z hz)
        ((e'.preservesAt z hz).congr_of_eventuallyEq hev.symm)
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        ((e.isLocalDiffeomorphAt z hz).contMDiffAt.mdifferentiableAt (by simp))⟩
  have hl : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ f := fun y => (hloc y).1
  exact ⟨hl.diffeomorphOfBijective
    ⟨LeftInverse.injective hgf, RightInverse.surjective hfg⟩, fun y => (hloc y).2, hfF, hf⟩

/-- A surgery on a circle tube is unique up to equivalence of bordisms. -/
theorem equiv_target {F' : SphereModel → M'.carrier} {h' : Z.carrier → M'.carrier}
    (e : IsExchange Z M T F h) (e' : IsExchange Z M' T F' h') : M.Equiv M' :=
  let ⟨ψ, hψ, _⟩ := e.exists_diffeomorph_target e'
  equiv_of_diffeomorph ψ hψ

/-- An exchange is transported by positive diffeomorphisms of its two sides. -/
theorem map (e : IsExchange Z M T F h) (φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z'.carrier)
    (hφ : Z.orientation.Preserves Z'.orientation φ)
    (ψ : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M'.carrier)
    (hψ : M.orientation.Preserves M'.orientation ψ) :
    IsExchange Z' M' (φ ∘ T) (ψ ∘ F) (ψ ∘ h ∘ φ.symm) := by
  have hcore : ∀ z', z' ∉ circleCore (φ ∘ T) → φ.symm z' ∉ circleCore T := by
    rintro z' hz' ⟨p, hp, he⟩
    exact hz' ⟨p, hp, by simp [he]⟩
  have hd : ∀ z, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) φ z := fun z =>
    φ.contMDiff.mdifferentiableAt (by simp)
  have hd' : ∀ z, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) φ.symm z := fun z =>
    φ.symm.contMDiff.mdifferentiableAt (by simp)
  have he : ∀ y, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) ψ y := fun y =>
    ψ.contMDiff.mdifferentiableAt (by simp)
  refine ⟨⟨fun p => IsLocalDiffeomorphAt.comp _ _ (e.circleTube.isLocalDiffeomorph p)
      (φ.isLocalDiffeomorph _), φ.injective.comp e.circleTube.injective, fun p =>
        Manifold.Orientation.PreservesAt.comp (hφ _) (e.circleTube.preserves p) (hd _)
          ((e.circleTube.isLocalDiffeomorph p).contMDiffAt.mdifferentiableAt (by simp))⟩,
    ⟨fun q => IsLocalDiffeomorphAt.comp _ _ (e.sphereTube.isLocalDiffeomorph q)
      (ψ.isLocalDiffeomorph _), ψ.injective.comp e.sphereTube.injective, fun q =>
        Manifold.Orientation.PreservesAt.comp (hψ _) (e.sphereTube.preserves q) (he _)
          ((e.sphereTube.isLocalDiffeomorph q).contMDiffAt.mdifferentiableAt (by simp))⟩,
    fun z' hz' => ?_, fun z' hz' => ?_, ?_, ?_, fun a ha θ => ?_⟩
  · exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (φ.symm.isLocalDiffeomorph z') (e.isLocalDiffeomorphAt _ (hcore z' hz')))
      (ψ.isLocalDiffeomorph _)
  · exact Manifold.Orientation.PreservesAt.comp (hψ _)
      (Manifold.Orientation.PreservesAt.comp (e.preservesAt _ (hcore z' hz'))
        (hφ.diffeomorph_symm z')
        ((e.isLocalDiffeomorphAt _ (hcore z' hz')).contMDiffAt.mdifferentiableAt (by simp))
        (hd' z')) (he _)
      ((IsLocalDiffeomorphAt.comp _ _ (φ.symm.isLocalDiffeomorph z')
        (e.isLocalDiffeomorphAt _ (hcore z' hz'))).contMDiffAt.mdifferentiableAt (by simp))
  · exact fun x hx y hy hxy =>
      φ.symm.injective (e.injOn (hcore x hx) (hcore y hy) (ψ.injective hxy))
  · have h1 : φ.symm '' (circleCore (φ ∘ T))ᶜ = (circleCore T)ᶜ := by
      rw [image_compl_eq (f := ⇑φ.symm) φ.symm.bijective, circleCore, circleCore, ← image_comp]
      exact congrArg compl (image_congr fun p _ => φ.symm_apply_apply (T p))
    rw [image_comp, image_comp, h1, e.image_eq, image_compl_eq (f := ⇑ψ) ψ.bijective,
      sphereCore, sphereCore, ← image_comp]
  · show ψ (h (φ.symm (φ (T (a, θ))))) = ψ (F _)
    rw [φ.symm_apply_apply, e.map_tube a ha θ]

end IsExchange

end HandleCalculus.Wall
