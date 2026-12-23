/-
The classes of flat connections with smallest stabiliser as conjugation classes of holonomies.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.ChernSimons.Prequantum.Gauge
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.CentralAction
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Holonomy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Holonomies of the connections with smallest stabiliser

At base points `x c`, one in each component of the surface, a flat connection whose stabiliser is
the group of locally constant central gauge transformations has holonomies with centraliser equal
to the centre, and two of them have the same class exactly when their holonomies are conjugate at
every base point.  A smooth family of flat connections with prescribed such holonomies stays
among these connections, as the action of the central gauge transformations on the lines does not
depend on the connection; so representations near the holonomies of a connection of the moduli
space are holonomies of connections of the moduli space.

## Main results

* `ChernSimons.mem_flatStar_of_centralLocus`: the connections through their holonomies.
* `ChernSimons.starModuli_mk_eq_iff`: classes and conjugacy.
* `ChernSimons.exists_flatStar_family`: prescribed holonomies near those of a connection.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

/-- If the holonomy at a point has central centraliser, the same holds at every point of its path
component. -/
theorem PathTransport.centraliser_eq_center_of_joined {X : Type*} [TopologicalSpace X]
    {G : Type*} [Group G] (τ : PathTransport X G) {b y : X} (hby : Joined b y)
    (h : τ.loopHom b ∈ Goldman.centralLocus (FundamentalGroup X b)ᵐᵒᵖ G) :
    Subgroup.centralizer (range (τ.loopHom y)) = Subgroup.center G := by
  refine le_antisymm (fun k hk => ?_) (Subgroup.center_le_centralizer _)
  obtain ⟨γ⟩ := hby
  have hc : τ.toFun γ * k * (τ.toFun γ)⁻¹ ∈ Subgroup.center G := by
    refine h _ (MonoidHom.ext fun a => ?_)
    obtain ⟨p, hp⟩ := PathTransport.mem_range_loopHom.1 (mem_range_self (f := τ.loopHom b) a)
    have e := Subgroup.mem_centralizer_iff.1 hk _
      (PathTransport.mem_range_loopHom.2 ⟨(γ.symm.trans p).trans γ, rfl⟩)
    simp only [map_trans, toFun_symm] at e
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hp]
    calc τ.toFun γ * k * (τ.toFun γ)⁻¹ * τ.toFun p * (τ.toFun γ * k * (τ.toFun γ)⁻¹)⁻¹
        = τ.toFun γ * (k * ((τ.toFun γ)⁻¹ * τ.toFun p * τ.toFun γ)) * k⁻¹ * (τ.toFun γ)⁻¹ := by
          group
      _ = τ.toFun p := by rw [← e]; group
  simpa [mul_assoc] using Subgroup.Normal.conj_mem inferInstance _ hc (τ.toFun γ)⁻¹

/-- A holonomy with central centraliser, as a point of the central locus. -/
theorem PathTransport.loopHom_mem_centralLocus {X : Type*} [TopologicalSpace X] {G : Type*}
    [Group G] (τ : PathTransport X G) {b : X}
    (h : Subgroup.centralizer (range (τ.loopHom b)) = Subgroup.center G) :
    τ.loopHom b ∈ Goldman.centralLocus (FundamentalGroup X b)ᵐᵒᵖ G := fun k hk => by
  rw [← h, Subgroup.mem_centralizer_iff]
  rintro _ ⟨a, rfl⟩
  exact (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun hk a)).symm

namespace ChernSimons

/-- A finite-dimensional space has a smooth map into a ball that is the identity near its
centre. -/
theorem exists_contDiff_retraction_ball {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (v₀ : V) {r : ℝ} (hr : 0 < r) :
    ∃ T : V → V, ContDiff ℝ ∞ T ∧ (∀ v, T v ∈ Metric.ball v₀ r) ∧ {v | T v = v} ∈ 𝓝 v₀ := by
  let f : ContDiffBump v₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun v => v₀ + f v • (v - v₀),
    contDiff_const.add (f.contDiff.smul (contDiff_id.sub contDiff_const)), fun v => ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg f.nonneg]
    by_cases hv : v ∈ Metric.ball v₀ (r / 2)
    · rw [Metric.mem_ball, dist_eq_norm] at hv
      nlinarith [f.le_one (x := v), f.nonneg (x := v), norm_nonneg (v - v₀)]
    · rw [f.zero_of_le_dist (le_of_not_gt hv), zero_mul]
      exact hr
  · filter_upwards [f.eventuallyEq_one] with v hv
    show v₀ + f v • (v - v₀) = v
    rw [hv, Pi.one_apply, one_smul, add_sub_cancel]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {A : P.Connection} {q : P.surface.carrier → P.bundle.E}
  {τ : PathTransport P.surface.carrier G} {C : Type} {x : C → P.surface.carrier}

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] [FiniteDimensional ℝ E]
  [IsTopologicalGroup G] in
/-- The stabiliser of a connection is the group of locally constant central gauge
transformations exactly when its holonomies at the base points lie in the central locus. -/
theorem stabiliser_eq_central_iff_centralLocus (hq : ∀ y, P.bundle.proj (q y) = y)
    (hτ : P.IsFlatTransport A q τ)
    (hloc : ∀ y, ∃ U s, y ∈ U ∧ P.IsHorizontalSection A U s)
    (hx : ∀ y, ∃ c, Joined (x c) y) :
    (∀ φ, P.IsPullback φ A A ↔ P.IsLocallyConstantCentral φ) ↔
      ∀ c, τ.loopHom (x c) ∈ Goldman.centralLocus (FundamentalGroup _ (x c))ᵐᵒᵖ G := by
  rw [SurfaceBundle.stabiliser_eq_central_iff hq hτ hloc]
  exact ⟨fun h c => τ.loopHom_mem_centralLocus (h _), fun h y =>
    τ.centraliser_eq_center_of_joined (hx y).choose_spec (h _)⟩

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- A flat connection whose holonomies at the base points lie in the central locus is a
connection of the moduli space if one connection of the moduli space exists. -/
theorem mem_flatStar_of_centralLocus (hq : ∀ y, P.bundle.proj (q y) = y)
    (hτ : P.IsFlatTransport A q τ)
    (hloc : ∀ y, ∃ U s, y ∈ U ∧ P.IsHorizontalSection A U s)
    (hflat : A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth)
    (hx : ∀ y, ∃ c, Joined (x c) y)
    (h : ∀ c, τ.loopHom (x c) ∈ Goldman.centralLocus (FundamentalGroup _ (x c))ᵐᵒᵖ G)
    (A₀ : flatStar D P) : A ∈ flatStar D P := by
  have hst := (stabiliser_eq_central_iff_centralLocus hq hτ hloc hx).2 h
  refine ⟨hflat, hst, fun φ hφ => ?_⟩
  have hc := (hst φ).1 hφ
  exact ActsTrivially.of_isLocallyConstantCentral hc
    (A₀.2.2.2 φ (hc.isPullback A₀.1)) A

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- The relation of gauge equivalence on the connections of the moduli space is an equivalence. -/
theorem equivalence_isPullback :
    Equivalence fun A A' : flatStar D P => ∃ φ, P.IsPullback φ A'.1 A.1 where
  refl A := ⟨_, SurfaceBundle.IsPullback.refl A.1⟩
  symm := fun ⟨_, h⟩ => ⟨_, h.symm⟩
  trans := fun ⟨φ, h⟩ ⟨ψ, h'⟩ =>
    ⟨SurfaceBundle.gaugeTrans ψ φ, h.trans (φ := φ) (ψ := ψ) (fun _ => rfl) h'⟩

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- **Classes and conjugacy**: two connections of the moduli space have the same class exactly
when their holonomies are conjugate at every base point. -/
theorem starModuli_mk_eq_iff (hq : ∀ y, P.bundle.proj (q y) = y)
    (hloc : ∀ A : flatStar D P, ∀ y, ∃ U s, y ∈ U ∧ P.IsHorizontalSection A.1 U s)
    (hx : ∀ y, ∃ c, Joined (x c) y) {A A' : flatStar D P}
    {τ τ' : PathTransport P.surface.carrier G} (hτ : P.IsFlatTransport A.1 q τ)
    (hτ' : P.IsFlatTransport A'.1 q τ') :
    StarModuli.mk D P A = StarModuli.mk D P A' ↔
      ∀ c, ∃ k : G, (MulAut.conj k).toMonoidHom.comp (τ.loopHom (x c)) = τ'.loopHom (x c) := by
  refine (equivalence_isPullback (D := D) (P := P)).quot_mk_eq_iff _ _ |>.trans ⟨fun h c => ?_,
    fun h => SurfaceBundle.exists_isPullback_of_conj hq hτ hτ' (hloc A) (hloc A') fun y => ?_⟩
  · obtain ⟨k, hk⟩ := (SurfaceBundle.exists_isPullback_iff hq hτ hτ' (hloc A) (hloc A')).1 h
    refine ⟨(k (x c))⁻¹, MonoidHom.ext fun a => ?_⟩
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.unop
    rw [← op_unop a, ← hp]
    show (k (x c))⁻¹ * τ.toFun p * ((k (x c))⁻¹)⁻¹ = τ'.toFun p
    rw [inv_inv, ← hk]
    rfl
  · obtain ⟨c, hc⟩ := hx y
    obtain ⟨k, hk⟩ := h c
    refine ⟨x c, hc, k⁻¹, fun p => ?_⟩
    rw [inv_inv]
    exact DFunLike.congr_fun hk (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))

variable (D) in
omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- The holonomies of the connections of the moduli space at the base points. -/
theorem exists_starHolonomy (hq : ∀ y, P.bundle.proj (q y) = y)
    (hloc : ∀ A : flatStar D P, ∀ y, ∃ U s, y ∈ U ∧ P.IsHorizontalSection A.1 U s)
    (hx : ∀ y, ∃ c, Joined (x c) y) :
    ∃ hol : flatStar D P → ∀ c, Goldman.centralLocus (FundamentalGroup _ (x c))ᵐᵒᵖ G,
      (∀ (A : flatStar D P) τ, P.IsFlatTransport A.1 q τ → ∀ c, (hol A c).1 = τ.loopHom (x c)) ∧
      ∀ A A' : flatStar D P, StarModuli.mk D P A = StarModuli.mk D P A' ↔
        ∀ c, ∃ k : G, (MulAut.conj k).toMonoidHom.comp (hol A c).1 = (hol A' c).1 := by
  choose τ hτ using fun A : flatStar D P => SurfaceBundle.exists_isFlatTransport hq (hloc A)
  refine ⟨fun A c => ⟨(τ A).loopHom (x c),
    (stabiliser_eq_central_iff_centralLocus hq (hτ A) (hloc A) hx).1 A.2.2.1 c⟩,
    fun A σ hσ c => ?_, fun A A' => starModuli_mk_eq_iff hq hloc hx (hτ A) (hτ A')⟩
  rw [hσ.unique (hτ A) hq (hloc A)]

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- **Prescribed holonomies**: a smooth family of flat connections through a connection of the
moduli space with holonomies in the central locus gives, near the parameter of that connection, a
smooth family in the moduli space with these holonomies. -/
theorem exists_flatStar_family (hq : ∀ y, P.bundle.proj (q y) = y)
    (hx : ∀ y, ∃ c, Joined (x c) y) (A₀ : flatStar D P)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {γ : V → P.Connection} {v₀ : V}
    (hflat : ∀ v, (γ v).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth)
    (hγ : P.IsSmoothFamily γ)
    (hloc : ∀ v y, ∃ U s, y ∈ U ∧ P.IsHorizontalSection (γ v) U s)
    {ρ : V → ∀ c, Goldman.centralLocus (FundamentalGroup _ (x c))ᵐᵒᵖ G}
    (hρ : ∀ᶠ v in 𝓝 v₀, ∀ τ, P.IsFlatTransport (γ v) q τ → ∀ c, τ.loopHom (x c) = (ρ v c).1) :
    ∃ (N : Set V) (γ' : V → flatStar D P), IsOpen N ∧ v₀ ∈ N ∧
      P.IsSmoothFamily (fun v => (γ' v).1) ∧ (γ' v₀).1 = γ v₀ ∧
      ∀ v ∈ N, ∀ τ, P.IsFlatTransport (γ' v).1 q τ → ∀ c, τ.loopHom (x c) = (ρ v c).1 := by
  obtain ⟨r, hr, hr₀⟩ := Metric.mem_nhds_iff.1 hρ
  obtain ⟨T, hT, hTball, hTid⟩ := exists_contDiff_retraction_ball v₀ hr
  have hmem : ∀ v, γ (T v) ∈ flatStar D P := fun v => by
    obtain ⟨τ, hτ⟩ := SurfaceBundle.exists_isFlatTransport hq (hloc (T v))
    refine mem_flatStar_of_centralLocus hq hτ (hloc _) (hflat _) hx (fun c => ?_) A₀
    rw [hr₀ (hTball v) τ hτ c]
    exact (ρ (T v) c).2
  obtain ⟨N, hN, hNo, hvN⟩ := mem_nhds_iff.1 hTid
  refine ⟨N, fun v => ⟨γ (T v), hmem v⟩, hNo, hvN,
    SurfaceBundle.IsSmoothFamily.comp hγ hT, by show γ (T v₀) = γ v₀; rw [hN hvN], fun v hv => ?_⟩
  have e : T v = v := hN hv
  show ∀ τ, P.IsFlatTransport (γ (T v)) q τ → _
  rw [e]
  exact hr₀ (e ▸ hTball v)

end ChernSimons
