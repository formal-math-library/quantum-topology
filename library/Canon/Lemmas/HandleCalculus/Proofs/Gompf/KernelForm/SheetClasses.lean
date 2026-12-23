/-
The classes of the curves of some sheets with handles, and their intersection numbers.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.DisjointDoubles
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.DoubleCrossing

/-!
# The classes of the curves of sheets with handles

Let `f : M → N` be a map of closed four-manifolds that is homotopic to a homeomorphism, and one to
one over a neighbourhood of each point off an open set `W`, except over some discs, over which there
are surfaces with handles.  Let a system of coefficients of rank one on `W` have the unit `-1` on
the small circles about the discs.  Then each curve of the handles gives a class in the kernel of
`f` over `W`: a multiple of the curve bounds, and the class is the double of such a chain and the
torus which the curve sweeps out on a turn about the surface.  Modulo two these classes span the
kernel.  Their intersection numbers are divisible by four for curves of different handles, twice a
unit modulo two for the two curves of a handle, and the number of a class with itself shows the
parity of the tube about its curve.

## Main definitions

* `HandleCalculus.Gompf.CurveClasses`: the classes, with their intersection numbers.

## Main results

* `HandleCalculus.Gompf.eventually_nonempty_curveClasses`: the classes exist, for thin tubes.
-/

open Set Function Filter Topology Metric Finsupp Canon Canon.EdgeTwist
open HandleCalculus.Wall
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Gompf

section Tubes

variable {M : ClosedFour} {Y ι : Type} [TopologicalSpace Y] {f : C(M.carrier, Y)} {W : Set Y}
  {g : ι → ℕ} {φ : ι → CellModel 2 2 → Y} {e : (Σ s, Fin (g s)) → HandleModel → M.carrier}
  (hs : ∀ s, IsHandleSheet f W (φ s) fun i => e ⟨s, i⟩)
include hs

/-- The thin tubes about the curves lie over the tubes of the sheets. -/
theorem eventually_isCurveTube_curveTube [Finite ι] : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c,
    IsCurveTube f (complexTube (φ (c.elim id id).1)) (thinCircle r (curveTube e c)) := by
  rw [eventually_all]
  rintro (⟨s, i⟩ | ⟨s, i⟩)
  exacts [(hs s).eventually_isCurveTube_firstTube i, (hs s).eventually_isCurveTube_secondTube i]

/-- Different handles are disjoint. -/
theorem disjoint_wedge (hd : Pairwise fun s t => Disjoint (range (φ s)) (range (φ t)))
    {i j : Σ s, Fin (g s)} (h : i ≠ j) {p q : Circle × Circle} (hp : p ∈ wedge) (hq : q ∈ wedge) :
    e i (p, 0) ≠ e j (q, 0) := by
  obtain ⟨s, i⟩ := i
  obtain ⟨t, j⟩ := j
  intro he
  have hr : ∀ (s : ι) (i : Fin (g s)) (p), p ∈ wedge → f (e ⟨s, i⟩ (p, 0)) ∈ range (φ s) := by
    intro s i p hp
    obtain ⟨δ, -, hn⟩ := (hs s).exists_normal
    obtain ⟨x, hx⟩ := (hn i p hp).self_of_nhds
    exact ⟨_, hx.symm⟩
  obtain rfl : s = t := by_contra fun hst => (hd hst).le_bot ⟨hr s i p hp, he ▸ hr t j q hq⟩
  exact ((hs s).disjoint (show i ≠ j from fun hij => h (hij ▸ rfl))).le_bot
    ⟨⟨p, hp, rfl⟩, ⟨q, hq, he.symm⟩⟩

/-- **Thin tubes about curves of different handles** are disjoint. -/
theorem eventually_disjoint_curveTube [Finite ι]
    (hd : Pairwise fun s t => Disjoint (range (φ s)) (range (φ t))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c c' : (Σ s, Fin (g s)) ⊕ (Σ s, Fin (g s)),
      c.elim id id ≠ c'.elim id id → Disjoint (range (thinCircle r (curveTube e c)))
        (range (thinCircle r (curveTube e c'))) := by
  have hc : ∀ c z, ∃ p ∈ wedge, curveTube e c (0, z) = e (c.elim id id) (p, 0) := by
    rintro (i | i) z
    exacts [⟨(z, 1), .inr rfl, firstTube_zero ..⟩, ⟨(1, z), .inl rfl, secondTube_zero ..⟩]
  have ht : ∀ c z, ContinuousAt (curveTube e c) (0, z) := by
    rintro (i | i) z
    · refine ContinuousAt.comp (g := e i) (f := firstTube (id : HandleModel → HandleModel)) ?_
        (isPositive_firstModel.1 _).contMDiffAt.continuousAt
      rw [firstTube_zero]
      exact ((hs i.1).isLocalDiffeomorphAt i.2 _ (.inr rfl)).contMDiffAt.continuousAt
    · refine ContinuousAt.comp (g := e i) (f := secondTube (id : HandleModel → HandleModel)) ?_
        (isPositive_secondModel.1 _).contMDiffAt.continuousAt
      rw [secondTube_zero]
      exact ((hs i.1).isLocalDiffeomorphAt i.2 _ (.inl rfl)).contMDiffAt.continuousAt
  simp only [eventually_all]
  intro c c' h
  refine eventually_disjoint_thinCircle (ht c) (ht c') fun z z' => ?_
  obtain ⟨p, hp, h1⟩ := hc c z
  obtain ⟨q, hq, h2⟩ := hc c' z'
  rw [h1, h2]
  exact disjoint_wedge hs hd h hp hq

end Tubes

section Classes

variable {M : ClosedFour} {Y : Type} [TopologicalSpace Y] {f : C(M.carrier, Y)} {W : Set Y}

/-- The core of a tube over a flat disc is contractible if the map has a left inverse. -/
theorem IsCurveTube.nullhomotopic_coreMap {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {φ : P × ℂ → Y} {T : CircleModel → M.carrier} (hT : IsCurveTube f φ T) (hφ : Continuous φ)
    {k : C(Y, M.carrier)} (hk : (k.comp f).Homotopic (.id _)) :
    hT.isCircleTube.coreMap.Nullhomotopic := by
  obtain ⟨x, c, -, hx⟩ := hT.exists_eq
  have h0 : (f.comp hT.isCircleTube.coreMap).Nullhomotopic := by
    refine ⟨φ 0, ⟨⟨⟨fun p => φ ((1 - (p.1 : ℝ)) • (x (0, p.2), 0)), hφ.comp (by fun_prop)⟩,
      fun z => ?_, fun z => ?_⟩⟩⟩
    · have h1 : turnPart 0 = 0 := rfl
      simp [IsCircleTube.coreMap, hx, h1]
    · simp
  obtain ⟨y, hy⟩ := h0.comp_right k
  exact ⟨y, (hk.comp (.refl _)).symm.trans hy⟩

/-- **Classes of the curves** of the handles `e`, in the kernel of the map over `W`. Tubes of radius
`r` about the curves are turned about the surface, a multiple of the turned curve bounds by an
element that is `1` in the quotient of the ring, and the intersection numbers are known. -/
structure CurveClasses {S R κ : Type} [CommRing S] [CommRing R] (f : C(M.carrier, Y))
    (hW : IsOpen W) (θ : EdgeTwist W S) (ψ : S →+* R) (ε : S →+* ZMod 2)
    (e : κ → HandleModel → M.carrier) (r : ℝ) where
  /-- The turned curves. -/
  turn : κ ⊕ κ → C(I × Circle, f ⁻¹' W)
  coe_turn : ∀ c q, (turn c q : M.carrier) =
    thinCircle r (curveTube e c) (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2)
  /-- The factor for which the multiples of the curves bound. -/
  factor : S
  map_factor : ψ factor = 1
  /-- The chains whose boundaries are these multiples. -/
  chain : κ ⊕ κ → TwistedChains (f ⁻¹' W) S 2
  /-- The classes. -/
  cls : κ ⊕ κ → LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2)
  isDouble : ∀ c, IsDouble (θ.comap (f.restrictPreimage W)) (turn c) factor (chain c) (cls c).1
  top_le_span : ⊤ ≤ Submodule.span R (range (kernelMapRing θ (f.restrictPreimage W) ψ 2 ∘ cls))
  exists_eq_four_mul : ∀ c c' m y x, c.elim id id ≠ c'.elim id id →
    IsDouble (θ.inv.comap (f.restrictPreimage W)) (turn c') m y x →
      ∃ n, twistedForm (hW.preimage f.continuous) rfl (cls c).1 x = 4 * n
  exists_eq_two_mul : ∀ i m y x, ψ m = 1 →
    IsDouble (θ.inv.comap (f.restrictPreimage W)) (turn (.inr i)) m y x →
      ∃ n, twistedForm (hW.preimage f.continuous) rfl (cls (.inl i)).1 x = 2 * n ∧ IsUnit (ψ n)
  exists_self_eq : ∀ c m y x, ψ m = 1 →
    IsDouble (θ.inv.comap (f.restrictPreimage W)) (turn c) m y x →
      mapCoeffs ε 2 y = mapCoeffs ε 2 (chain c) →
        ∃ n, twistedForm (hW.preimage f.continuous) rfl (cls c).1 x = 4 * n ∧
          ε n = tubeParity (curveTube e c)

end Classes

section Existence

variable {M N : ClosedFour} {ι S R : Type} [Finite ι] [CommRing S] [CommRing R]
  {f : C(M.carrier, N.carrier)} {h : M.carrier ≃ₜ N.carrier} {W Q : Set N.carrier} {g : ι → ℕ}
  {φ : ι → CellModel 2 2 → N.carrier} {e : (Σ s, Fin (g s)) → HandleModel → M.carrier}

/-- **Existence of the classes of the curves** of some sheets, for thin tubes. -/
theorem eventually_nonempty_curveClasses [ConnectedSpace M.carrier]
    (hM : ∀ z : M.carrier, ¬TurnBounds univ z) [IsDomain S] [IsNoetherianRing S]
    (hh : f.Homotopic (h : C(M.carrier, N.carrier)))
    (hs : ∀ s, IsHandleSheet f W (φ s) fun i => e ⟨s, i⟩)
    (hd : Pairwise fun s t => Disjoint (range (φ s)) (range (φ t))) (hφQ : ∀ s p, φ s p ∈ Q)
    (hf : ∀ q ∉ W, (∃ s, q ∈ range (φ s)) ∨ ∀ᶠ q' in 𝓝 q, ∃! x, f x = q') (hW : IsOpen W)
    (hQ : IsOpen Q) (hWQ : W ⊆ Q) {θ : EdgeTwist W S} {ψ : S →+* R} {η : EdgeTwist Q R}
    (hη : θ.mapRing ψ = η.comap ⟨inclusion hWQ, continuous_inclusion hWQ⟩)
    (hb : ∀ k, Bijective (pushHomology η (f.restrictPreimage Q) k)) (hψ : Surjective ψ)
    (h2 : RingHom.ker ψ = Ideal.span {2}) (h20 : (2 : S) ≠ 0)
    (hθ : ∀ s, ∀ γ : SingularSimplex W 1,
      (∀ t, (γ t : N.carrier) = complexTube (φ s) (0, Circle.exp (2 * Real.pi * t 1))) →
        θ.val γ = -1) (ε : S →+* ZMod 2) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (CurveClasses f hW θ ψ ε e r) := by
  have hε : ∀ m, ψ m = 1 → ε m = 1 := by
    intro m hm
    have h1 : m - 1 ∈ RingHom.ker ψ := by rw [RingHom.mem_ker, map_sub, hm, map_one, sub_self]
    rw [h2, Ideal.mem_span_singleton] at h1
    obtain ⟨b, hb⟩ := h1
    rw [sub_eq_iff_eq_add.1 hb, map_add, map_mul, (map_ofNat ε 2).trans CharTwo.two_eq_zero,
      zero_mul, zero_add, map_one]
  have h2ψ : ψ 2 = 0 := by
    rw [← RingHom.mem_ker, h2]
    exact Ideal.mem_span_singleton_self 2
  obtain ⟨m, hm, hbd⟩ :=
    exists_smul_eq_boundary_of_isHandleSheet hh hs hd hφQ hf hW hQ hWQ hη hb hψ h2 h20
  have hl : Surjective (pushHomology θ (f.restrictPreimage W) 2) :=
    (exists_rightInverse_of_homotopic hh hW θ (by norm_num)).elim fun l hl b => ⟨l b, hl b⟩
  have hk : ((h.symm : C(N.carrier, M.carrier)).comp f).Homotopic (.id _) := by
    have h1 : (h.symm : C(N.carrier, M.carrier)).comp h = .id _ :=
      ContinuousMap.ext h.symm_apply_apply
    exact h1 ▸ ContinuousMap.Homotopic.comp (.refl (h.symm : C(N.carrier, M.carrier))) hh
  have hφc := fun s => (hs s).continuous_complexTube
  have hφW := fun s => (hs s).complexTube_mem_iff
  have hcr := eventually_all.2 fun i : Σ s, Fin (g s) =>
    exists_twistedForm_eq_two_mul ((hs i.1).isLocalDiffeomorphAt i.2) ((hs i.1).injOn i.2)
      (f := f) (φ := ⟨_, hφc i.1⟩) hW (hφW i.1) (hθ i.1) h2ψ
  filter_upwards [eventually_isCurveTube_curveTube hs, eventually_disjoint_curveTube hs hd, hcr,
    self_mem_nhdsWithin] with r hr hdis hcr hr0
  let K (c : (Σ s, Fin (g s)) ⊕ (Σ s, Fin (g s))) : C(I × Circle, f ⁻¹' W) :=
    ((hr c).offSurface (hφW _)).comp modelTurn
  have hn (c) : ((f.restrictPreimage W).comp ((K c).curry 0)).Nullhomotopic :=
    (hr c).nullhomotopic (hφc _) (hφW _) (a := turnVector (Circle.exp (2 * Real.pi * (0 : I))))
      ((turnPart_turnVector _).trans_ne (Circle.coe_ne_zero _)) fun _ => rfl
  have key := fun c => exists_isDouble ε hM (φ := ⟨_, hφc _⟩) (K := K c) (hr c)
    ((hr c).nullhomotopic_coreMap (hφc _) hk) hk hW (hφW _) (hθ _) (fun _ => rfl)
    (hε m hm) (hbd _ (hn c)).choose_spec hl
  choose y x hx hx0 hself using key
  refine ⟨⟨K, fun _ _ => rfl, m, hm, y, fun c => ⟨x c, hx0 c⟩, hx, ?_, ?_, ?_, ?_⟩⟩
  · exact top_le_span_kernelMapRing_of_isHandleSheet hs hd hφQ hf hW hQ hWQ hη hb h2ψ hr fun c =>
      ⟨K c, m, y c, fun _ => rfl, hm, hx c⟩
  · exact fun c c' m' y' x' hne hx' => exists_twistedForm_eq_four_mul (φ := ⟨_, hφc _⟩)
      (φ' := ⟨_, hφc _⟩) (hr c) (hr c') hW (hφW _) (hφW _) (hdis c c' hne) (hθ _) (fun _ => rfl)
      (fun _ => rfl) (hx c) hx'
  · exact fun i m' y' x' hm' hx' => hcr i (hr (.inl i)) (hr (.inr i)) _ x'
      ⟨K (.inl i), m, _, fun _ => rfl, hm, hx (.inl i)⟩
      ⟨K (.inr i), m', y', fun _ => rfl, hm', hx'⟩
  · intro c m' y' x' hm' hx' hy
    obtain ⟨n, hn, hg⟩ := hself c m' y' x' hx' (hε m' hm') hy
    have h1 : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
    exact ⟨n, hn, h1 _ _ (hg.trans (tubeParity_eq_zero_iff hr0 (hr c).isCircleTube).symm)⟩

end Existence

end HandleCalculus.Gompf
