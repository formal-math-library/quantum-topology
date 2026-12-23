/-
The kernel of a map over the complement of a surface, and the curves of the handles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Double
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.FiniteKernel
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.KernelGenerators
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.KernelPairing
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SheetKernel
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SheetTubes
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.TorusClasses

/-!
# The kernel over the complement of a surface and the curves of the handles

Let `f : M → N` be a map of closed four-manifolds that is homotopic to a homeomorphism.  Let it be
one to one over a neighbourhood of each point off an open set `W`, except over some discs, over
which there are surfaces with handles.  Each curve of the handles, turned once about the surface,
gives a class over `W` if a multiple of the curve bounds.  For a system of coefficients of rank one
over a ring `S` we show that one multiple of all the curves bounds, by an element that is `1` in a
quotient of `S` by a principal ideal, and that modulo two these classes span the kernel of `f`.

## Main definitions

* `HandleCalculus.Gompf.IsTurnClass`: the class of a turned curve.
* `HandleCalculus.Gompf.curveTube`: the tubes about the curves of the handles.

## Main results

* `HandleCalculus.Gompf.exists_smul_eq_boundary_of_isHandleSheet`: multiples of the curves bound.
* `HandleCalculus.Gompf.top_le_span_kernelMapRing_of_isHandleSheet`: the classes of the curves span
  the kernel modulo two.
-/

open Set Function Filter Topology Metric Finsupp Canon Canon.EdgeTwist
open HandleCalculus.Wall (ClosedFour CircleModel thinCircle squash_zero)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Canon.EdgeTwist

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S R : Type} [CommRing S]
  [CommRing R]

/-- The unit of a contractible closed curve. -/
theorem val_comp_circleEdge_of_nullhomotopic (θ : EdgeTwist Y S) {γ : C(Circle, Y)}
    (h : γ.Nullhomotopic) : θ.val (γ.comp circleEdge) = 1 := by
  obtain ⟨y, ⟨H⟩⟩ := h
  have h1 := θ.val_mul_track (H : C(I × Circle, Y)) circleEdge
  rw [circleEdge_vertex, circleEdge_vertex, mul_comm] at h1
  have h2 := mul_left_cancel h1
  rw [show (H : C(I × Circle, Y)).curry 0 = γ from ContinuousMap.ext H.apply_zero,
    show (H : C(I × Circle, Y)).curry 1 = ContinuousMap.const _ y from
      ContinuousMap.ext H.apply_one] at h2
  exact h2.trans (θ.val_const y)

/-- **Multiples of curves that bound.**  Let the kernel of a map in the first twisted homology
vanish modulo one element of the ring.  Then one multiple of each closed curve bounds whose image is
contractible, by an element that is `1` in the quotient. -/
theorem exists_smul_circleEdge_eq_boundary [IsDomain S] {ψ : S →+* R} (hψ : Surjective ψ) {a : S}
    (ha : RingHom.ker ψ = Ideal.span {a}) (ha0 : a ≠ 0) (θ : EdgeTwist Y S) (f : C(X, Y))
    [Module.Finite S (LinearMap.ker (pushHomology θ f 1))]
    {s : θ.Homology univ 1 →ₗ[S] (θ.comap f).Homology univ 1}
    (hs : ∀ b, pushHomology θ f 1 (s b) = b)
    (h0 : ∀ x, pushHomology (θ.mapRing ψ) f 1 x = 0 → x = 0) :
    ∃ r : S, ψ r = 1 ∧ ∀ γ : C(Circle, X), (f.comp γ).Nullhomotopic →
      ∃ y, (θ.comap f).boundary 1 y = r • pushTwisted S γ 1 (single circleEdge 1) := by
  obtain ⟨r, hr, h⟩ := HandleCalculus.Gompf.exists_smul_kernel_eq_zero θ f hψ ha ha0 hs h0
  refine ⟨r, hr, fun γ hγ => ?_⟩
  have hc : ((θ.comap f).comap γ).boundary 0 (single circleEdge 1) = 0 :=
    boundary_circleEdge (θ.val_comp_circleEdge_of_nullhomotopic hγ)
  have hz : pushTwisted S γ 1 (single circleEdge 1) ∈
      relCycles (θ.comap f).boundary (twistedWithin S univ) (fun _ => ⊥) 1 :=
    ⟨twistedWithin_univ (R := S).ge trivial, by
      show (θ.comap f).boundary 0 _ = 0
      rw [← boundary_pushTwisted, hc, map_zero]⟩
  have h1 := h (relClass _ _ _ 1 ⟨_, hz⟩) ?_
  · rw [← map_smul, relClass_eq_zero] at h1
    obtain ⟨y, -, hy⟩ := h1
    exact ⟨y, (sub_eq_zero.1 hy).symm⟩
  · obtain ⟨w, hw⟩ := θ.exists_boundary_eq_of_nullhomotopic hγ (c := single circleEdge 1) hc
    refine (relClass_eq_zero ..).2 ⟨w, twistedWithin_univ (R := S).ge trivial, ?_⟩
    exact sub_eq_zero.2 ((pushTwisted_comp f γ _).symm.trans hw.symm)

end Canon.EdgeTwist

namespace HandleCalculus.Gompf

variable {M : ClosedFour} {Y P : Type} [TopologicalSpace Y] [NormedAddCommGroup P]
  {f : C(M.carrier, Y)} {W : Set Y} {φ : P × ℂ → Y} {T : CircleModel → M.carrier}

/-- The parallels of the core of a tube over a flat disc are contractible in the target. -/
theorem IsCurveTube.nullhomotopic [NormedSpace ℝ P] (hT : IsCurveTube f φ T) (hφc : Continuous φ)
    (hφ : ∀ p, φ p ∈ W ↔ p.2 ≠ 0) {a : EuclideanSpace ℝ (Fin 3)} (ha : turnPart a ≠ 0)
    {γ : C(Circle, f ⁻¹' W)} (hγ : ∀ s, (γ s : M.carrier) = T (a, s)) :
    ((f.restrictPreimage W).comp γ).Nullhomotopic := by
  obtain ⟨x, c, hc, hx⟩ := hT.exists_eq
  have h0 : ∀ y, φ (y, c a • turnPart a) ∈ W := fun y => (hφ _).2 (smul_ne_zero (hc a).ne' ha)
  refine ⟨⟨_, h0 0⟩, ⟨⟨⟨fun p => ⟨_, h0 ((1 - (p.1 : ℝ)) • x (a, p.2))⟩,
    (hφc.comp (by fun_prop)).subtype_mk _⟩, fun s => Subtype.ext ?_, fun s => Subtype.ext ?_⟩⟩⟩
  · simp [hγ, hx]
  · simp

/-- The points of a tube about a curve that lie off the surface. -/
abbrev OffSurface : Type := {p : CircleModel // turnPart p.1 ≠ 0}

/-- The part of a tube off the surface. -/
def IsCurveTube.offSurface (hT : IsCurveTube f φ T) (hφ : ∀ p, φ p ∈ W ↔ p.2 ≠ 0) :
    C(OffSurface, f ⁻¹' W) :=
  ⟨fun p => ⟨T p, (hT.map_mem_iff hφ p).2 p.2⟩,
    (hT.isCircleTube.isLocalDiffeomorph.contMDiff.continuous.comp continuous_subtype_val).subtype_mk
      _⟩

variable {S R : Type} [CommRing S] [CommRing R]

/-- A class of the open part which comes from a multiple of the core of the tube `T`, turned once
about the surface. The factor is `1` in the quotient `R` of the ring. -/
def IsTurnClass (ψ : S →+* R) (κ : EdgeTwist (f ⁻¹' W) S) (T : CircleModel → M.carrier)
    (x : κ.Homology univ 2) : Prop :=
  ∃ (K : C(I × Circle, f ⁻¹' W)) (m : S) (y : TwistedChains (f ⁻¹' W) S 2),
    (∀ q, (K q : M.carrier) = T (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2)) ∧ ψ m = 1 ∧
      IsDouble κ K m y x

section Reduction

variable {X : Type} [TopologicalSpace X] {ψ : S →+* R} {κ : EdgeTwist X S} {K : C(I × Circle, X)}
  {m : S} {y : TwistedChains X S 2} {x : κ.Homology univ 2}

/-- **The class of a turned curve modulo two** is its torus. -/
theorem _root_.Canon.EdgeTwist.IsDouble.mapRingHomology_eq (hx : IsDouble κ K m y x)
    (h2 : ψ 2 = 0) (hm : ψ m = 1) : ∃ hz, mapRingHomology κ ψ 2 x =
      relClass _ _ _ 2 ⟨(κ.mapRing ψ).prism K 1 (single circleEdge 1), hz⟩ := by
  obtain ⟨hx', rfl⟩ := hx.exists_relClass_eq
  have h : mapCoeffs ψ 2 ((2 : S) • y + κ.prism K 1 (m • single circleEdge 1)) =
      (κ.mapRing ψ).prism K 1 (single circleEdge 1) := by
    rw [map_add, map_smulₛₗ, h2, zero_smul, zero_add, mapCoeffs_prism, map_smulₛₗ, hm, one_smul]
    rw [mapCoeffs_single, map_one]
  exact ⟨⟨twistedWithin_univ (R := R).ge trivial, by
    show (κ.mapRing ψ).boundary 1 _ = 0
    rw [← h, ← boundary_mapCoeffs, show κ.boundary 1 _ = 0 from hx'.2, map_zero]⟩,
    congrArg (relClass _ _ _ 2) (Subtype.ext h)⟩

/-- The turn about the surface in the model of a tube. -/
def modelTurn : C(I × Circle, OffSurface) where
  toFun q := ⟨(turnVector (Circle.exp (2 * Real.pi * q.1)), q.2),
    (turnPart_turnVector _).trans_ne (Circle.coe_ne_zero _)⟩
  continuous_toFun := Continuous.subtype_mk (by
    have := continuous_turnVector
    have := Circle.exp.continuous
    fun_prop) _

/-- **The classes of the tube off the surface** are multiples of the torus of the core. -/
theorem range_pushHomology_le_span (κ : EdgeTwist X R) (i : C(OffSurface, X))
    (h₁ : κ.val (trackSimplex (i.comp modelTurn) 1) = 1)
    (h₂ : κ.val (((i.comp modelTurn).curry 0).comp circleEdge) = 1) {x : κ.Homology univ 2}
    (hx : ∃ hz, x = relClass _ _ _ 2 ⟨κ.prism (i.comp modelTurn) 1 (single circleEdge 1), hz⟩) :
    LinearMap.range (pushHomology κ i 2) ≤ Submodule.span R {x} := by
  rintro _ ⟨u, rfl⟩
  obtain ⟨c, hu, rfl⟩ :=
    exists_eq_prism_circleEdge (κ.comap i) (K := modelTurn) (fun _ => rfl) h₁ h₂ u
  obtain ⟨hz, rfl⟩ := hx
  refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
  rw [← map_smul]
  refine congrArg (relClass _ _ _ 2) (Subtype.ext ?_)
  show c • κ.prism _ 1 _ = pushTwisted R i 2 ((κ.comap i).prism modelTurn 1 _)
  rw [pushTwisted_prism, map_smul]

end Reduction

/-- The normal directions of a surface and a direction in it. -/
def planeLine : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.1 0, p.1 1, p.2]
  invFun a := (!₂[a 0, a 1], a 2)
  left_inv p := Prod.ext (by ext i; fin_cases i <;> rfl) rfl
  right_inv a := by ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Tori about a curve** in another tube have classes of the tube of the curve. -/
theorem IsCurveTube.range_pushHomology_le (hT : IsCurveTube f φ T) (hφ : ∀ p, φ p ∈ W ↔ p.2 ≠ 0)
    (κ : EdgeTwist (f ⁻¹' W) R) {t : Circle × EuclideanSpace ℝ (Fin 2) → M.carrier}
    (ht : Continuous t) (ht0 : ∀ c, t (c, 0) = T (0, c))
    {τ : C(Circle × {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, f ⁻¹' W)}
    (hτ : ∀ p, (τ p : M.carrier) = t (p.1, p.2)) (k : ℕ) :
    LinearMap.range (pushHomology κ τ k) ≤
      LinearMap.range (pushHomology κ (hT.offSurface hφ) k) := by
  have h0 : ∀ (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ), turnPart (planeLine (v, s)) ≠ 0 ↔ v ≠ 0 := by
    intro v s
    rw [not_iff_not]
    constructor
    · intro h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      ext i
      fin_cases i
      exacts [h1, h2]
    · rintro rfl
      rfl
  have hT' : IsOpenEmbedding fun p : (EuclideanSpace ℝ (Fin 2) × ℝ) × Circle =>
      T (planeLine p.1, p.2) :=
    (hT.isCircleTube.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
      hT.isCircleTube.injective).comp (planeLine.isOpenEmbedding.prodMap .id)
  let l : C(Circle × {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, OffSurface) :=
    ⟨fun p => ⟨(planeLine (p.2, 0), p.1), (h0 _ _).2 p.2.2⟩, by fun_prop⟩
  refine (range_pushHomology_torus_le κ hT' (fun v s c => (hT.map_mem_iff hφ _).trans (h0 v s))
    (s₀ := 0) ht (fun c => (ht0 c).trans ?_) hτ (g := (hT.offSurface hφ).comp l) fun _ => rfl).trans
    (range_pushHomology_comp_le _ _ κ)
  congr 2
  ext i
  fin_cases i <;> rfl

/-- Closed curves in the tube are contractible in every set that contains the disc. -/
theorem IsCurveTube.nullhomotopic_of_subset [NormedSpace ℝ P] (hT : IsCurveTube f φ T)
    (hφc : Continuous φ) {Q : Set Y} (hQ : range φ ⊆ Q) {l : C(Circle, CircleModel)}
    {γ : C(Circle, Q)} (hγ : ∀ z, (γ z : Y) = f (T (l z))) : γ.Nullhomotopic := by
  obtain ⟨x, c, hc, hx⟩ := hT.exists_eq
  have := continuous_turnPart
  refine ⟨⟨φ 0, hQ ⟨0, rfl⟩⟩, ⟨⟨⟨fun p => ⟨φ ((1 - (p.1 : ℝ)) • (x (l p.2), c (l p.2).1 •
    turnPart (l p.2).1)), hQ ⟨_, rfl⟩⟩, (hφc.comp (by fun_prop)).subtype_mk _⟩,
    fun s => Subtype.ext ?_, fun s => Subtype.ext ?_⟩⟩⟩
  · simp [hγ, hx]
  · simp

/-- **Turn classes span the kernel modulo two.**  Let the kernel over the quotient be generated by
the tori about closed curves on flat discs.  Then any choice of turn classes of these curves, in the
kernel over the ring, generates the kernel over the quotient. -/
theorem top_le_span_kernelMapRing [NormedSpace ℝ P] {ι : Type*} {φ : ι → P × ℂ → Y}
    {T : ι → CircleModel → M.carrier} (hT : ∀ c, IsCurveTube f (φ c) (T c))
    (hφc : ∀ c, Continuous (φ c)) (hφ : ∀ c p, φ c p ∈ W ↔ p.2 ≠ 0) {Q : Set Y} (hWQ : W ⊆ Q)
    (hφQ : ∀ c, range (φ c) ⊆ Q) {ψ : S →+* R} (h2 : ψ 2 = 0) {θ : EdgeTwist W S}
    {η : EdgeTwist Q R} (hη : η.comap ⟨inclusion hWQ, continuous_inclusion hWQ⟩ = θ.mapRing ψ)
    {t : ι → C(Circle × EuclideanSpace ℝ (Fin 2), M.carrier)}
    (ht0 : ∀ c z, t c (z, 0) = T c (0, z))
    {τ : ι → C(Circle × {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, f ⁻¹' W)}
    (hτ : ∀ c p, (τ c p : M.carrier) = t c (p.1, p.2))
    (hker : LinearMap.ker (pushHomology (θ.mapRing ψ) (f.restrictPreimage W) 2) ≤
      ⨆ c, LinearMap.range (pushHomology ((θ.mapRing ψ).comap (f.restrictPreimage W)) (τ c) 2))
    {x : ι → LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2)}
    (hx : ∀ c, IsTurnClass ψ (θ.comap (f.restrictPreimage W)) (T c) (x c).1) :
    ⊤ ≤ Submodule.span R (range (kernelMapRing θ (f.restrictPreimage W) ψ 2 ∘ x)) := by
  have key : ∀ c, LinearMap.range (pushHomology ((θ.mapRing ψ).comap (f.restrictPreimage W))
      (τ c) 2) ≤ Submodule.span R (range fun d =>
        (kernelMapRing θ (f.restrictPreimage W) ψ 2 (x d)).1) := by
    intro c
    obtain ⟨K, m, y, hK, hm, hd⟩ := hx c
    refine le_trans ?_ (Submodule.span_mono (singleton_subset_iff.2 (mem_range_self c)))
    obtain ⟨hz, hxz⟩ := hd.mapRingHomology_eq h2 hm
    have hKT : K = ((hT c).offSurface (hφ c)).comp modelTurn :=
      ContinuousMap.ext fun q => Subtype.ext (hK q)
    subst hKT
    refine ((hT c).range_pushHomology_le (hφ c) _ (t c).continuous (ht0 c) (hτ c) 2).trans
      (range_pushHomology_le_span _ _ ?_ ?_ ⟨hz, hxz⟩)
    · have h1 := η.val_comp_circleEdge_of_nullhomotopic ((hT c).nullhomotopic_of_subset (hφc c)
        (hφQ c) (l := ⟨fun z => (turnVector z, 1), continuous_turnVector.prodMk continuous_const⟩)
        (γ := ((ContinuousMap.mk (inclusion hWQ) (continuous_inclusion hWQ)).comp
          (f.restrictPreimage W)).comp (((hT c).offSurface (hφ c)).comp
            ⟨fun z => ⟨(turnVector z, 1), (turnPart_turnVector _).trans_ne (Circle.coe_ne_zero _)⟩,
              (continuous_turnVector.prodMk continuous_const).subtype_mk _⟩)) fun _ => rfl)
      rw [← hη]
      exact h1
    · have h1 := η.val_comp_circleEdge_of_nullhomotopic ((hT c).nullhomotopic_of_subset (hφc c)
        (hφQ c) (l := ⟨fun z => (turnVector (Circle.exp (2 * Real.pi * (0 : I))), z), by fun_prop⟩)
        (γ := ((ContinuousMap.mk (inclusion hWQ) (continuous_inclusion hWQ)).comp
          (f.restrictPreimage W)).comp ((((hT c).offSurface (hφ c)).comp modelTurn).curry 0))
          fun _ => rfl)
      rw [← hη]
      exact h1
  intro z _
  have h1 : z.1 ∈ Submodule.span R (range fun c =>
      (kernelMapRing θ (f.restrictPreimage W) ψ 2 (x c)).1) :=
    iSup_le key (hker z.2)
  rw [show (fun c => (kernelMapRing θ (f.restrictPreimage W) ψ 2 (x c)).1) = Subtype.val ∘
    (kernelMapRing θ (f.restrictPreimage W) ψ 2 ∘ x) from rfl, range_comp] at h1
  obtain ⟨w, hw, hwz⟩ := (Submodule.map_span (Submodule.subtype _) _).ge h1
  rwa [← Subtype.ext hwz]

section Sheets

/-- The tubes about the first and the second curves of some handles. -/
def curveTube {κ : Type*} (e : κ → HandleModel → M.carrier) : κ ⊕ κ → CircleModel → M.carrier :=
  Sum.elim (fun i => firstTube (e i)) fun i => secondTube (e i)

variable {N : ClosedFour} {f : C(M.carrier, N.carrier)} {h : M.carrier ≃ₜ N.carrier}
  {W Q : Set N.carrier} {ι : Type} {g : ι → ℕ} {φ : ι → CellModel 2 2 → N.carrier}
  {e : (Σ s, Fin (g s)) → HandleModel → M.carrier}

variable (hh : f.Homotopic (h : C(M.carrier, N.carrier)))
  (hs : ∀ s, IsHandleSheet f W (φ s) fun i => e ⟨s, i⟩)
  (hd : Pairwise fun s t => Disjoint (range (φ s)) (range (φ t))) (hφQ : ∀ s p, φ s p ∈ Q)
  (hf : ∀ q ∉ W, (∃ s, q ∈ range (φ s)) ∨ ∀ᶠ q' in 𝓝 q, ∃! x, f x = q') (hW : IsOpen W)
  (hQ : IsOpen Q) (hWQ : W ⊆ Q) {θ : EdgeTwist W S} {ψ : S →+* R} {η : EdgeTwist Q R}
  (hη : θ.mapRing ψ = η.comap ⟨inclusion hWQ, continuous_inclusion hWQ⟩)
  (hb : ∀ k, Bijective (pushHomology η (f.restrictPreimage Q) k))
include hs hd hφQ hf hW hQ hη hb

include hh in
/-- **Multiples of the curves bound.**  One multiple of each closed curve over the open set bounds
whose image is contractible, by an element that is `1` in the quotient of the ring. -/
theorem exists_smul_eq_boundary_of_isHandleSheet [IsDomain S] [IsNoetherianRing S]
    (hψ : Surjective ψ) {a : S} (ha : RingHom.ker ψ = Ideal.span {a}) (ha0 : a ≠ 0) :
    ∃ r : S, ψ r = 1 ∧ ∀ γ : C(Circle, f ⁻¹' W), ((f.restrictPreimage W).comp γ).Nullhomotopic →
      ∃ y, (θ.comap (f.restrictPreimage W)).boundary 1 y =
        r • pushTwisted S γ 1 (single circleEdge 1) := by
  have := finite_ker_pushHomology_of_isHandleSheet hW hs hf θ 1
  obtain ⟨s, hs'⟩ := exists_rightInverse_of_homotopic hh hW θ (k := 1) (by norm_num)
  exact exists_smul_circleEdge_eq_boundary hψ ha ha0 θ _ hs' fun x hx =>
    eq_zero_of_isHandleSheet hs hd hφQ hf hW hQ hWQ hb hη hx

/-- **Turn classes of the curves of the sheets span the kernel** modulo two. -/
theorem top_le_span_kernelMapRing_of_isHandleSheet (h2 : ψ 2 = 0) {r : ℝ}
    (hr : ∀ c, IsCurveTube f (complexTube (φ (c.elim id id).1)) (thinCircle r (curveTube e c)))
    {x : (Σ s, Fin (g s)) ⊕ (Σ s, Fin (g s)) →
      LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2)}
    (hx : ∀ c, IsTurnClass ψ (θ.comap (f.restrictPreimage W)) (thinCircle r (curveTube e c))
      (x c).1) :
    ⊤ ≤ Submodule.span R (range (kernelMapRing θ (f.restrictPreimage W) ψ 2 ∘ x)) := by
  obtain ⟨t, h₁, h₂, htW, hk⟩ :=
    exists_ker_pushHomology_le_of_isHandleSheet hs hd hφQ hf hW hQ hWQ hb hη
  let τ (s : ι) (j : Fin (g s) ⊕ Fin (g s)) :
      C(Circle × {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, f ⁻¹' W) :=
    ⟨fun p => ⟨t s j (p.1, p.2), (htW s j _).2 p.2.2⟩, by fun_prop⟩
  let t' : (Σ s, Fin (g s)) ⊕ (Σ s, Fin (g s)) → C(Circle × EuclideanSpace ℝ (Fin 2), M.carrier) :=
    Sum.elim (fun i => t i.1 (.inl i.2)) fun i => t i.1 (.inr i.2)
  let τ' : (Σ s, Fin (g s)) ⊕ (Σ s, Fin (g s)) →
      C(Circle × {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, f ⁻¹' W) :=
    Sum.elim (fun i => τ i.1 (.inl i.2)) fun i => τ i.1 (.inr i.2)
  have ht : ∀ c z, t' c (z, 0) = thinCircle r (curveTube e c) (0, z) := by
    rintro (i | i) z
    · simp [t', curveTube, thinCircle, squash_zero, firstTube_zero, h₁]
    · simp [t', curveTube, thinCircle, squash_zero, secondTube_zero, h₂]
  refine top_le_span_kernelMapRing hr (fun c => (hs _).continuous_complexTube)
    (fun c => (hs _).complexTube_mem_iff) hWQ (fun c => range_subset_iff.2 fun _ => hφQ _ _) h2
    hη.symm ht (τ := τ') ?_ ?_ hx
  · rintro (i | i) p <;> rfl
  · refine (hk τ fun _ _ _ => rfl).trans (iSup_le fun s => iSup_le ?_)
    rintro (i | i)
    exacts [le_iSup (fun c => LinearMap.range (pushHomology _ (τ' c) 2)) (.inl ⟨s, i⟩),
      le_iSup (fun c => LinearMap.range (pushHomology _ (τ' c) 2)) (.inr ⟨s, i⟩)]

end Sheets

end HandleCalculus.Gompf
