/-
The braid cobordism of every braid path.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.SheetPieces
import Canon.Lemmas.Lasagna.CableBraid.Reduction.RoundAnnulus
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Manifold.DiscreteCopies

/-!
# Braid cobordisms exist

For all paths of the strands of a cable in the disc that make a braid there is a braid cobordism:
one round annulus for each strand, oriented by (outwards, along the strand).  The framing may be
any field of the disc along the strands which is the constant one at both ends.

## Main definitions and results

* `Lasagna.sheetFrames`: the positive bases of the moving strands.
* `Lasagna.IsBraidDiagram`: a diagram whose ball, surface, orientation and framing are those of
  the braid.
* `Lasagna.IsBraidPath.exists_fieldDiagram`: the diagram of the strands with any such field.
* `Lasagna.IsBraidPath.exists_isBraidDiagram`: it exists.
* `Lasagna.IsBraidDiagram.isBraid`: it is a braid cobordism.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter Function

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {T : Knot.Tube L} {σ : CablePerm k}
  {γ : Strand k → ℝ → ℂ}

/-- The positive bases of the moving strands: images of pairs of vectors of positive determinant
in the radius and the angle. -/
def sheetFrames (T : Knot.Tube L) (γ : Strand k → ℝ → ℂ) :
    Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  sheetBases T γ (Icc (1 / 2 : ℝ) 1)

/-- The radius is the time: the strands of a cable are met at the first time. -/
theorem IsBraidPath.eq_of_meet (h : IsBraidPath σ γ) {a b : Strand k} {r : ℝ}
    (hr : r ∈ Icc (1 / 2 : ℝ) 1) (hi : a.1 = b.1) (e : γ a r = γ b r) : a = b :=
  h.2.2.2 a b r hr hi e

/-- The diagram is that of the moving strands: the half ball, their sheets, positive bases and
fields. -/
def IsBraidDiagram (T : Knot.Tube L) (γ : Strand k → ℝ → ℂ)
    (E : Diagram (fun _ : Unit => cable T k) (cable T k)) : Prop :=
  IsHalfBall (E.ball ()) ∧ E.surface.carrier = strandCylinders T γ ∧
    E.surface.frames = sheetFrames T γ ∧ E.surface.normal = strandCylinderField T γ

/-- The diagram of a geometric braid is its braid cobordism. -/
theorem IsBraidDiagram.isBraid {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : IsBraidDiagram T b.path E) :
    E.IsBraid T b :=
  ⟨hE.1, hE.2.1, hE.2.2.2⟩

theorem strandSheet_mem_strandCylinders (a : Strand k) {r : ℝ} (hr : r ∈ Icc (1 / 2 : ℝ) 1)
    (θ : ℝ) : strandSheet T γ a (r, θ) ∈ strandCylinders T γ :=
  ⟨a, a.direction * θ, r, hr, rfl⟩

theorem mem_strandCylinders_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ strandCylinders T γ ↔
      ∃ (a : Strand k) (r θ : ℝ), r ∈ Icc (1 / 2 : ℝ) 1 ∧ x = strandSheet T γ a (r, θ) := by
  constructor
  · rintro ⟨a, t, r, hr, rfl⟩
    refine ⟨a, r, a.direction * t, hr, ?_⟩
    rcases a.direction_eq with e | e <;> simp [strandSheet, tubeFun, e]
  · rintro ⟨a, r, θ, hr, rfl⟩
    exact strandSheet_mem_strandCylinders a hr θ

theorem mem_strandCylinderField_iff {x : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))} :
    x ∈ strandCylinderField T γ ↔ ∃ (a : Strand k) (r θ : ℝ), r ∈ Icc (1 / 2 : ℝ) 1 ∧
      x = ⟨strandSheet T γ a (r, θ), strandSheetField T γ (fun _ _ => Complex.I) a (r, θ)⟩ := by
  constructor
  · rintro ⟨a, t, r, hr, rfl⟩
    refine ⟨a, r, a.direction * t, hr, ?_⟩
    have h2 : a.direction * (a.direction * t) = t := by
      rcases a.direction_eq with e | e <;> simp [e]
    rw [radialField_parallelField]
    simp only [strandSheet, strandSheetField]
    rw [h2]
  · rintro ⟨a, r, θ, hr, rfl⟩
    exact ⟨a, a.direction * θ, r, hr, (radialField_parallelField ..).symm⟩

theorem norm_mem_of_mem_strandCylinders {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ strandCylinders T γ) : 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := by
  obtain ⟨a, r, θ, hr, rfl⟩ := mem_strandCylinders_iff.1 hx
  rw [norm_strandSheet T γ a (show 0 ≤ r by linarith [hr.1])]
  exact hr

/-- The sheets form a surface, framed by any field of the disc along them without zeros. -/
theorem IsBraidPath.exists_surface (h : IsBraidPath σ γ) (T : Knot.Tube L)
    {V : Strand k → ℝ → ℂ} (hV : ∀ a, ContDiff ℝ ∞ (V a))
    (hV0 : ∀ a, ∀ r ∈ Icc (1 / 2 : ℝ) 1, V a r ≠ 0) :
    ∃ S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)), S.carrier = strandCylinders T γ ∧
      S.frames = sheetFrames T γ ∧ S.normal = sheetVectors T γ V (Icc (1 / 2 : ℝ) 1) ∧
      S.boundary = {x | ∃ (a : Strand k) (θ : ℝ),
        x = strandSheet T γ a (1 / 2, θ) ∨ x = strandSheet T γ a (1, θ)} := by
  let P := Strand k × RoundAnnulus.Ann
  let _ : ChartedSpace (EuclideanHalfSpace 2) P :=
    Manifold.copiesChartedSpace (Strand k) (EuclideanHalfSpace 2) RoundAnnulus.Ann
  have _ : IsManifold (𝓡∂ 2) ∞ P := Manifold.isManifold_copies
  have _ : IsManifold (𝓡∂ 2) 1 P := IsManifold.of_le (n := ∞) (by simp)
  have hfst : ∀ s : P, ∀ᶠ s' in 𝓝 s, s'.1 = s.1 := fun s =>
    ((isOpen_discrete ({s.1} : Set (Strand k))).preimage continuous_fst).mem_nhds rfl
  let pt : P → ℂ := fun s => (s.2 : ℂ)
  have hpt : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ pt :=
    RoundAnnulus.contMDiff_val.comp Manifold.contMDiff_snd_copies
  have hpt0 : ∀ s, pt s ≠ 0 := fun s => RoundAnnulus.ne_zero s.2
  have hrad : ∀ s, (polarAt (pt s) (pt s)).1 ∈ Icc (1 / 2 : ℝ) 1 := fun s => by
    obtain ⟨h1, h2⟩ := RoundAnnulus.mem_iff.1 s.2.2
    constructor <;> simp only [polarAt, pt] <;> linarith
  let ι : P → EuclideanSpace ℝ (Fin 4) := fun s =>
    strandSheet T γ s.1 (polarAt (pt s) (pt s))
  let ν : P → TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) := fun s =>
    ⟨ι s, strandSheetField T γ V s.1 (polarAt (pt s) (pt s))⟩
  have heq : ∀ s, ι =ᶠ[𝓝 s] (strandSheet T γ s.1 ∘ polarAt (pt s)) ∘ pt := fun s => by
    filter_upwards [hfst s] with s' hs'
    obtain ⟨n, hn⟩ := exists_polarAt_eq (hpt0 s) (hpt0 s')
    simp only [ι, Function.comp_apply, hn, strandSheet_periodic, polarAt_self (hpt0 s'), hs']
  have heqν : ∀ s, (fun s' => (ν s').2) =ᶠ[𝓝 s]
      (strandSheetField T γ V s.1 ∘ polarAt (pt s)) ∘ pt := fun s => by
    filter_upwards [hfst s] with s' hs'
    obtain ⟨n, hn⟩ := exists_polarAt_eq (hpt0 s) (hpt0 s')
    simp only [ν, Function.comp_apply, hn, strandSheetField_periodic, polarAt_self (hpt0 s'), hs']
  have hι : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ ι := fun s =>
    (((contDiff_strandSheet T s.1 (h.1 s.1)).contDiffAt.comp _
      (contDiffAt_polarAt_self (hpt0 s))).contMDiffAt.comp s (hpt s)).congr_of_eventuallyEq (heq s)
  have hdι : ∀ s (v : TangentSpace (𝓡∂ 2) s), mfderiv (𝓡∂ 2) (𝓡 4) ι s v =
      fderiv ℝ (strandSheet T γ s.1) (polarAt (pt s) (pt s))
        (fderiv ℝ (polarAt (pt s)) (pt s) (mvfderiv (𝓡∂ 2) pt s v)) := fun s v => by
    have h1 := (((contDiff_strandSheet T s.1 (h.1 s.1)).differentiable (by simp) _).hasFDerivAt.comp
      (pt s) ((contDiffAt_polarAt_self (hpt0 s)).differentiableAt (by simp)).hasFDerivAt).hasMFDerivAt
    rw [((h1.comp s ((hpt.mdifferentiable (by simp)) s).hasMFDerivAt).congr_of_eventuallyEq
      (heq s)).mfderiv]
    rfl
  have hν : ContMDiff (𝓡∂ 2) (𝓡 4).tangent ∞ ν := fun s => by
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨hι s, ((((contDiff_strandSheetField T s.1 (h.1 s.1) (hV s.1)).contDiffAt.comp _
      (contDiffAt_polarAt_self (hpt0 s))).contMDiffAt.comp s (hpt s)).congr_of_eventuallyEq
        (heqν s)).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp; rfl)⟩
  have hpos : ∀ s, (0 : ℝ) < (polarAt (pt s) (pt s)).1 := fun s => by linarith [(hrad s).1]
  have hinj : Injective ι := fun s s' e => by
    obtain ⟨h1, h2, n, hn⟩ := strandSheet_eq T γ s.1 (hpos s) (hpos s')
      (fun hi he => h.eq_of_meet (hrad s) hi he) e
    refine Prod.ext h1 (Subtype.ext ?_)
    show pt s = pt s'
    rw [← unpolar_polarAt (hpt0 s) (hpt0 s), ← unpolar_polarAt (hpt0 s') (hpt0 s')]
    simp only [unpolar, hn, h2]
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc (n : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let φ : P → EuclideanSpace ℝ (Fin 2) := fun s => RoundAnnulus.coord s.2
  have hφ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ φ :=
    RoundAnnulus.contMDiff_coord.comp Manifold.contMDiff_snd_copies
  have hφ' : ∀ s, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) φ s) := fun s => by
    have hs := Manifold.isLocalDiffeomorphAt_snd_copies (I := 𝓡∂ 2) (k := ∞) s
    have e : mfderiv (𝓡∂ 2) (𝓡 2) φ s = (mfderiv (𝓡∂ 2) (𝓡 2) RoundAnnulus.coord s.2).comp
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) Prod.snd s) :=
      mfderiv_comp s (RoundAnnulus.contMDiff_coord.mdifferentiable (by simp) _)
        (hs.mdifferentiableAt (by simp))
    rw [e]
    exact (RoundAnnulus.bijective_mfderiv_coord s.2).comp
      (hs.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hφ1 : ContMDiff (𝓡∂ 2) (𝓡 2) 1 φ := hφ.of_le (by simp)
  have hφpt : ∀ s (v : TangentSpace (𝓡∂ 2) s), mvfderiv (𝓡∂ 2) φ s v =
      Complex.orthonormalBasisOneI.repr (mvfderiv (𝓡∂ 2) pt s v) := fun s v => by
    have h1 := (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt
      (x := pt s)).hasMFDerivAt.comp s ((hpt.mdifferentiable (by simp)) s).hasMFDerivAt
    exact DFunLike.congr_fun h1.mfderiv v
  have hd : ∀ s, Injective (mfderiv (𝓡∂ 2) (𝓡 4) ι s) := fun s u v e => by
    rw [hdι, hdι] at e
    have e1 := fderiv_polarAt_injective (hpt0 s)
      (injective_fderiv_strandSheet T s.1 (h.1 s.1) (hpos s).ne' e)
    exact (hφ' s).1 ((hφpt s u).trans ((congrArg _ e1).trans (hφpt s v).symm))
  have hne : ∀ s (w : TangentSpace (𝓡∂ 2) s),
      ν s ≠ ⟨ι s, mfderiv (𝓡∂ 2) (𝓡 4) ι s w⟩ := fun s w e => by
    have e' := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e).2
    rw [hdι] at e'
    exact strandSheetField_ne T s.1 (h.1 s.1) (hV0 s.1 _ (hrad s)) (hpos s).ne' _ e'
  have hpoint : ∀ (a : Strand k) (r θ : ℝ), r ∈ Icc (1 / 2 : ℝ) 1 →
      ∃ (s : P) (n : ℤ), s.1 = a ∧
        polarAt (pt s) (pt s) = (r, θ + n * (2 * Real.pi)) ∧ pt s = unpolar (r, θ) := by
    intro a r θ hr
    have hn : ‖unpolar (r, θ)‖ = annRadius r := norm_unpolar (by simp only; linarith [hr.1])
    have hmem : unpolar (r, θ) ∈ PlanarDomain.region RoundAnnulus.centre RoundAnnulus.holeRadius := by
      rw [RoundAnnulus.mem_iff, hn]
      unfold annRadius
      constructor <;> linarith [hr.1, hr.2]
    have hc : 0 < annRadius r := by unfold annRadius; linarith [hr.1]
    have h0 : unpolar (r, θ) ≠ 0 := norm_ne_zero_iff.1 (hn ▸ hc.ne')
    have harg : (((unpolar (r, θ)).arg : ℝ) : Real.Angle) = θ := by
      rw [show unpolar (r, θ) =
          (annRadius r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) by
        rw [unpolar, Complex.real_smul, Complex.exp_mul_I]]
      simpa using Complex.arg_mul_cos_add_sin_mul_I_coe_angle hc θ
    obtain ⟨n, hn'⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 harg
    refine ⟨(a, ⟨_, hmem⟩), n, rfl, ?_, rfl⟩
    rw [polarAt_self h0]
    refine Prod.ext ?_ (show _ = θ + n * (2 * Real.pi) by linarith)
    show (2 * ‖unpolar (r, θ)‖ + 1) / 3 = r
    rw [hn]
    unfold annRadius
    ring
  have hcar : strandCylinders T γ = range ι := by
    ext x
    rw [mem_strandCylinders_iff]
    constructor
    · rintro ⟨a, r, θ, hr, rfl⟩
      obtain ⟨s, n, rfl, hs, -⟩ := hpoint a r θ hr
      exact ⟨s, by simp only [ι, hs, strandSheet_periodic]⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, _, _, hrad s, rfl⟩
  have hnor : sheetVectors T γ V (Icc (1 / 2 : ℝ) 1) = range ν := by
    ext x
    constructor
    · rintro ⟨a, r, θ, hr, rfl⟩
      obtain ⟨s, n, rfl, hs, -⟩ := hpoint a r θ hr
      have h1 := congrArg (strandSheet T γ s.1) hs
      have h2 := congrArg (strandSheetField T γ V s.1) hs
      rw [strandSheet_periodic] at h1
      rw [strandSheetField_periodic] at h2
      exact ⟨s, by simp only [ν, ι]; rw [h1, h2]⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, _, _, hrad s, rfl⟩
  have hfr : sheetFrames T γ =
      {p | ∃ (s : P) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
          (((Manifold.Orientation.euclidean 2).comap φ hφ1 hφ').toFun s) ∧
        p = (⟨ι s, mfderiv (𝓡∂ 2) (𝓡 4) ι s (b 0)⟩,
          ⟨ι s, mfderiv (𝓡∂ 2) (𝓡 4) ι s (b 1)⟩)} := by
    have hdet : ∀ (s : P) (u v : ℂ),
        (Complex.orthonormalBasisOneI.repr u) 0 * (Complex.orthonormalBasisOneI.repr v) 1 -
          (Complex.orthonormalBasisOneI.repr u) 1 * (Complex.orthonormalBasisOneI.repr v) 0 =
          3 / 2 * ‖pt s‖ * ((fderiv ℝ (polarAt (pt s)) (pt s) u).1 *
            (fderiv ℝ (polarAt (pt s)) (pt s) v).2 -
            (fderiv ℝ (polarAt (pt s)) (pt s) u).2 *
            (fderiv ℝ (polarAt (pt s)) (pt s) v).1) := fun s u v => by
      rw [← annRadius_polarAt (pt s) (pt s), ← det_fderiv_unpolar, fderiv_unpolar_polarAt (hpt0 s),
        fderiv_unpolar_polarAt (hpt0 s)]
      simp [Complex.orthonormalBasisOneI_repr_apply]
    have h3 : ∀ s, (0 : ℝ) < 3 / 2 * ‖pt s‖ := fun s =>
      mul_pos (by norm_num) (norm_pos_iff.2 (hpt0 s))
    ext p
    constructor
    · rintro ⟨a, r, θ, u, v, hr, huv, rfl⟩
      obtain ⟨s, n, rfl, hs, -⟩ := hpoint a r θ hr
      have hu := fderiv_polarAt_unpolar (hpt0 s) u
      have hv := fderiv_polarAt_unpolar (hpt0 s) v
      obtain ⟨b, hb, hb0, hb1⟩ :=
        Manifold.Orientation.exists_comap_plane_basis hφ1 hφ' s
          (u := Complex.orthonormalBasisOneI.repr (fderiv ℝ unpolar (polarAt (pt s) (pt s)) u))
          (v := Complex.orthonormalBasisOneI.repr (fderiv ℝ unpolar (polarAt (pt s) (pt s)) v))
          (by rw [hdet s, hu, hv]; exact mul_pos (h3 s) huv)
      refine ⟨s, b, hb, ?_⟩
      rw [hφpt] at hb0 hb1
      rw [hdι, hdι, Complex.orthonormalBasisOneI.repr.injective hb0,
        Complex.orthonormalBasisOneI.repr.injective hb1, hu, hv]
      have h1 := congrArg (strandSheet T γ s.1) hs
      have h2 := congrArg (fderiv ℝ (strandSheet T γ s.1)) hs
      rw [strandSheet_periodic] at h1
      rw [fderiv_strandSheet_periodic] at h2
      simp only [ι]
      rw [h1, h2]
    · rintro ⟨s, b, hb, rfl⟩
      have h1 := (Manifold.Orientation.comap_plane_basis_iff hφ1 hφ' s b).1 hb
      rw [hφpt, hφpt, hdet s, mul_pos_iff_of_pos_left (h3 s)] at h1
      exact ⟨s.1, _, _, _, _, hrad s, h1, by rw [hdι, hdι]⟩
  refine ⟨⟨strandCylinders T γ, ι '' (𝓡∂ 2).boundary P, sheetFrames T γ,
    sheetVectors T γ V (Icc (1 / 2 : ℝ) 1),
    ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      (Manifold.Orientation.euclidean 2).comap φ hφ1 hφ', ι, ν, hι, hinj, hd, hν,
      fun _ => rfl, hne, hcar, rfl, hfr, hnor⟩⟩, rfl, rfl, rfl, ?_⟩
  have hbd : ∀ s : P, s ∈ (𝓡∂ 2).boundary P ↔
      (polarAt (pt s) (pt s)).1 = 1 / 2 ∨ (polarAt (pt s) (pt s)).1 = 1 := fun s => by
    have h1 : s ∈ (𝓡∂ 2).boundary P ↔ s.2 ∈ (𝓡∂ 2).boundary RoundAnnulus.Ann := by
      show (𝓡∂ 2).IsBoundaryPoint s ↔ (𝓡∂ 2).IsBoundaryPoint s.2
      rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
      have hx : extChartAt (𝓡∂ 2) s s = extChartAt (𝓡∂ 2) s.2 s.2 := by
        have e := (Prod.mk_right_injective s.1).extend_apply (chartAt (EuclideanHalfSpace 2) s.2)
          (fun _ => Classical.arbitrary (EuclideanHalfSpace 2)) s.2
        simp only [Prod.mk.eta] at e
        show (𝓡∂ 2) (Function.extend _ _ _ _) = (𝓡∂ 2) _
        exact congrArg (𝓡∂ 2) e
      rw [hx]
    rw [h1, RoundAnnulus.mem_boundary_iff]
    simp only [polarAt, pt]
    constructor <;> rintro (h | h) <;> first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [hbd] at hs
    refine ⟨s.1, (polarAt (pt s) (pt s)).2, ?_⟩
    rcases hs with e | e
    · exact Or.inl (congrArg (strandSheet T γ s.1) (Prod.ext e rfl))
    · exact Or.inr (congrArg (strandSheet T γ s.1) (Prod.ext e rfl))
  · rintro ⟨a, θ, rfl | rfl⟩
    · obtain ⟨s, n, rfl, hs, -⟩ := hpoint a (1 / 2) θ ⟨le_rfl, by norm_num⟩
      exact ⟨s, (hbd s).2 (Or.inl (congrArg Prod.fst hs)), by simp only [ι, hs, strandSheet_periodic]⟩
    · obtain ⟨s, n, rfl, hs, -⟩ := hpoint a 1 θ ⟨by norm_num, le_rfl⟩
      exact ⟨s, (hbd s).2 (Or.inr (congrArg Prod.fst hs)), by simp only [ι, hs, strandSheet_periodic]⟩

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **The diagram of moving strands with a field.**  Every braid path and every field of the
disc along it without zeros which is `I` at both ends give a diagram. -/
theorem IsBraidPath.exists_fieldDiagram (h : IsBraidPath σ γ) (T : Knot.Tube L)
    {V : Strand k → ℝ → ℂ} (hV : ∀ a, ContDiff ℝ ∞ (V a))
    (hV0 : ∀ a, ∀ r ∈ Icc (1 / 2 : ℝ) 1, V a r ≠ 0)
    (hVend : ∀ a, V a (1 / 2) = Complex.I ∧ V a 1 = Complex.I) :
    ∃ E : Diagram (fun _ : Unit => cable T k) (cable T k), IsHalfBall (E.ball ()) ∧
      E.surface.carrier = strandCylinders T γ ∧ E.surface.frames = sheetFrames T γ ∧
      E.surface.normal = sheetVectors T γ V (Icc (1 / 2 : ℝ) 1) := by
  obtain ⟨S, hc, hf, hn, hbd⟩ := h.exists_surface T hV hV0
  let b : Ball (Manifold.Orientation.euclidean 4) := Ball.affine 0 (1 / 2) (by norm_num)
  have hb : ∀ q, b.toFun q = (1 / 2 : ℝ) • q := fun q => by simp [b, Ball.affine]
  -- at both ends the strands are the cable
  have hend : ∀ ρ : ℝ, ρ = 1 / 2 ∨ ρ = 1 →
      {x | ∃ (a : Strand k) (θ : ℝ), x = strandSheet T γ a (ρ, θ)} =
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ρ • (q : EuclideanSpace ℝ (Fin 4))) ''
          (cable T k).carrier := by
    intro ρ hρ
    ext x
    constructor
    · rintro ⟨a, θ, rfl⟩
      obtain ⟨b, hb1, hb2⟩ : ∃ b : Strand k, b.1 = a.1 ∧ γ a ρ = b.point := by
        rcases hρ with rfl | rfl
        · exact ⟨a, rfl, (h.2.1 a).1⟩
        · exact ⟨σ.onStrands a, rfl, (h.2.1 a).2⟩
      refine ⟨strandCurve T b (b.direction * (a.direction * θ)), ⟨_, ⟨b, _, 1, one_pos, rfl⟩, rfl⟩, ?_⟩
      rcases b.direction_eq with e | e <;>
        simp [strandSheet, tubeFun, strandCurve, e, hb1, hb2]
    · rintro ⟨q, ⟨v, ⟨b, t, c, -, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨a, ha, ha'⟩ : ∃ a : Strand k, γ a ρ = b.point ∧ a.1 = b.1 := by
        rcases hρ with rfl | rfl
        · exact ⟨b, (h.2.1 b).1, rfl⟩
        · exact ⟨σ.onStrands.symm b, by simpa using (h.2.1 (σ.onStrands.symm b)).2,
            (congrArg Sigma.fst (σ.onStrands.apply_symm_apply b) :)⟩
      refine ⟨a, a.direction * (b.direction * t), ?_⟩
      rcases a.direction_eq with e | e <;>
        simp [strandSheet, tubeFun, strandCurve, e, ha, ha']
  have hdir : ∀ ρ : ℝ, ρ = 1 / 2 ∨ ρ = 1 → ∀ b : Strand k, ∃ a : Strand k, γ a ρ = b.point ∧
      a.1 = b.1 ∧ a.direction = b.direction := by
    have hd : ∀ a : Strand k, (σ.onStrands a).direction = a.direction := by
      rintro ⟨i, j | j⟩ <;> rfl
    rintro ρ (rfl | rfl) b
    · exact ⟨b, (h.2.1 b).1, rfl, rfl⟩
    · refine ⟨σ.onStrands.symm b, by simpa using (h.2.1 (σ.onStrands.symm b)).2,
        (congrArg Sigma.fst (σ.onStrands.apply_symm_apply b) :), ?_⟩
      conv_rhs => rw [← σ.onStrands.apply_symm_apply b, hd]
  have htan : ∀ (ρ c t : ℝ) (b : Strand k), tangentMap (𝓡 3) (𝓡 4)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ρ • (q : EuclideanSpace ℝ (Fin 4)))
        ⟨strandCurve T b t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T b) t (1 : ℝ)⟩ =
      ⟨ρ • (strandCurve T b t : EuclideanSpace ℝ (Fin 4)),
        c • (ρ • fderiv ℝ (tubeFun T b.1) (b.direction * t, b.point) (b.direction, 0))⟩ := by
    intro ρ c t b
    have hcurve : HasDerivAt (fun s => tubeFun T b.1 (b.direction * s, b.point))
        (fderiv ℝ (tubeFun T b.1) (b.direction * t, b.point) (b.direction, 0)) t :=
      ((contDiff_tubeFun T b.1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((by simpa using (hasDerivAt_id t).const_mul b.direction :
          HasDerivAt (fun s => b.direction * s) b.direction t).prodMk (hasDerivAt_const t b.point))
    have hg : MDifferentiableAt (𝓡 3) (𝓡 4) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ρ • (q : EuclideanSpace ℝ (Fin 4))) (strandCurve T b t) :=
      ((((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _).hasMFDerivAt.const_smul
        ρ).mdifferentiableAt
    have hs : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T b) t :=
      ((Knot.Tube.contMDiff_comp_curve (c₁ := fun t => b.direction * t) (T.contMDiff b.1)
        (contDiff_const.mul contDiff_id) contDiff_const).mdifferentiable (by simp)) t
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    change mfderiv (𝓡 3) (𝓡 4) _ (strandCurve T b t) (c • _) = _
    refine ((map_smul _ c _).trans (congrArg (c • ·) ?_))
    exact (DFunLike.congr_fun (mfderiv_comp t hg hs) (1 : ℝ)).symm.trans
      ((DFunLike.congr_fun (hcurve.const_smul ρ).hasFDerivAt.hasMFDerivAt.mfderiv (1 : ℝ)).trans
        (one_smul ℝ _))
  -- the outward vectors and the directions at both ends
  have hframe : ∀ ρ : ℝ, ρ = 1 / 2 ∨ ρ = 1 → ∀ v ∈ (cable T k).tangents,
      ∃ e : EuclideanSpace ℝ (Fin 4), 0 < inner ℝ e (v.proj : EuclideanSpace ℝ (Fin 4)) ∧
        ((⟨ρ • (v.proj : EuclideanSpace ℝ (Fin 4)), ρ • e⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
          (tangentMap (𝓡 3) (𝓡 4) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
            ρ • (q : EuclideanSpace ℝ (Fin 4))) v)) ∈ sheetFrames T γ := by
    rintro ρ hρ v ⟨b, t, c, hc, rfl⟩
    obtain ⟨a, ha, ha', hd⟩ := hdir ρ hρ b
    have hρI : ρ ∈ Icc (1 / 2 : ℝ) 1 := by rcases hρ with rfl | rfl <;> constructor <;> norm_num
    have hρ0 : 0 < ρ := hρI.1.trans_lt' (by norm_num)
    have hpt : strandSheet T γ a (ρ, t) = ρ • (strandCurve T b t : EuclideanSpace ℝ (Fin 4)) := by
      simp [strandSheet, tubeFun, strandCurve, ha, ha', hd]
    refine ⟨ρ⁻¹ • fderiv ℝ (strandSheet T γ a) (ρ, t) (1, 0), ?_, ?_⟩
    · have e := inner_fderiv_strandSheet T a (h.1 a) (ρ, t) (1, 0)
      have e' : tubeFun T a.1 (a.direction * t, γ a ρ) =
          (strandCurve T b t : EuclideanSpace ℝ (Fin 4)) := by
        simp [tubeFun, strandCurve, ha, ha', hd]
      simp only [e'] at e
      rw [real_inner_smul_left, real_inner_comm, e]
      positivity
    rw [htan]
    erw [smul_inv_smul₀ hρ0.ne']
    refine ⟨a, ρ, t, (1, 0), (0, c), hρI, by simpa using hc, ?_⟩
    rw [hpt]
    refine Prod.ext rfl (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
    show c • _ = fderiv ℝ (strandSheet T γ a) (ρ, t) (0, c)
    rw [fderiv_strandSheet T a (h.1 a), zero_smul, zero_add, zero_smul, smul_comm c ρ,
      ← map_smul, ha, ha', hd]
    simp [mul_comm]
  have hfield : ∀ ρ : ℝ, ρ = 1 / 2 ∨ ρ = 1 →
      tangentMap (𝓡 3) (𝓡 4) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ρ • (q : EuclideanSpace ℝ (Fin 4))) '' (cable T k).framing ⊆
          sheetVectors T γ V (Icc (1 / 2 : ℝ) 1) := by
    rintro ρ hρ _ ⟨v, ⟨b, t, rfl⟩, rfl⟩
    obtain ⟨a, ha, ha', -⟩ := hdir ρ hρ b
    have hρI : ρ ∈ Icc (1 / 2 : ℝ) 1 := by rcases hρ with rfl | rfl <;> constructor <;> norm_num
    have hVI : V a ρ = Complex.I := by
      rcases hρ with rfl | rfl
      exacts [(hVend a).1, (hVend a).2]
    refine ⟨a, ρ, a.direction * t, hρI, ?_⟩
    have h2 : a.direction * (a.direction * t) = t := by
      rcases a.direction_eq with e | e <;> simp [e]
    simp only [strandSheet, strandSheetField]
    rw [h2, hVI, ← radialField_parallelField, ha, ha', radialField]
    exact tangentMap_comp_at (f := Subtype.val) (g := fun y : EuclideanSpace ℝ (Fin 4) => ρ • y) _
      (differentiableAt_id.const_smul ρ).mdifferentiableAt
      (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _)
  have hbs : b.sphereMap = fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (1 / 2 : ℝ) • (q : EuclideanSpace ℝ (Fin 4)) := funext fun q => hb q
  have hss : Ball.standard.sphereMap = fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (1 : ℝ) • (q : EuclideanSpace ℝ (Fin 4)) := funext fun q => (one_smul ℝ _).symm
  have hmeet : ∀ ρ : ℝ, ρ = 1 / 2 ∨ ρ = 1 → ∀ x ∈ strandCylinders T γ, ‖x‖ = ρ →
      x ∈ (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ρ • (q : EuclideanSpace ℝ (Fin 4))) ''
        (cable T k).carrier := by
    intro ρ hρ x hx hxn
    obtain ⟨a, r, θ, hr, rfl⟩ := mem_strandCylinders_iff.1 hx
    rw [norm_strandSheet T γ a (show 0 ≤ r by linarith [hr.1])] at hxn
    rw [← hend ρ hρ]
    exact ⟨a, θ, by rw [show r = ρ from hxn]⟩
  have hsub : ∀ ρ : ℝ, ρ = 1 / 2 ∨ ρ = 1 →
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ρ • (q : EuclideanSpace ℝ (Fin 4))) ''
        (cable T k).carrier ⊆ strandCylinders T γ := by
    intro ρ hρ
    rw [← hend ρ hρ]
    rintro x ⟨a, θ, rfl⟩
    refine strandSheet_mem_strandCylinders a ?_ θ
    rcases hρ with rfl | rfl <;> constructor <;> norm_num
  have hin : S.carrier ∩ b.image = b.sphereMap '' (cable T k).carrier := by
    rw [hc, hbs]
    refine Subset.antisymm ?_ fun x hx => ⟨hsub _ (Or.inl rfl) hx, ?_⟩
    · rintro x ⟨hx, q, hq, rfl⟩
      refine hmeet _ (Or.inl rfl) _ hx (le_antisymm ?_ (norm_mem_of_mem_strandCylinders hx).1)
      rw [hb, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 hq]
    · obtain ⟨q, -, rfl⟩ := hx
      exact ⟨q, sphere_subset_closedBall q.2, hb _⟩
  refine ⟨⟨fun _ => b, S, fun _ _ hne => absurd rfl hne, fun _ => hin, fun _ => ⟨?_, ?_, ?_⟩,
    fun _ => ?_, fun x hx => mem_closedBall_zero_iff.2
      (norm_mem_of_mem_strandCylinders (hc ▸ hx)).2, ⟨?_, ?_, ?_⟩, ?_⟩, fun q _ => hb q, hc, hf, hn⟩
  · refine Subset.antisymm ((inter_subset_inter_right _ ?_).trans_eq hin)
      (subset_inter (hin ▸ inter_subset_left) (image_subset_range _ _))
    rintro _ ⟨q, rfl⟩
    exact ⟨q, sphere_subset_closedBall q.2, rfl⟩
  · intro v hv
    obtain ⟨e, he, hmem⟩ := hframe _ (Or.inl rfl) v hv
    refine ⟨e, he, ?_⟩
    have hbf : HasFDerivAt b.toFun ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _)
        (v.proj : EuclideanSpace ℝ (Fin 4)) := by
      rw [show b.toFun = fun q => (1 / 2 : ℝ) • q from funext hb]
      exact (hasFDerivAt_id (𝕜 := ℝ) (v.proj : EuclideanSpace ℝ (Fin 4))).const_smul (1 / 2 : ℝ)
    rw [hbs, hb, mfderiv_eq_fderiv, hbf.fderiv, hf]
    exact hmem
  · rw [hbs, hn]
    exact hfield _ (Or.inl rfl)
  · rintro _ ⟨q, hq, rfl⟩
    rw [mem_ball_zero_iff, hb, norm_smul]
    have := mem_closedBall_zero_iff.1 hq
    norm_num
    linarith
  · rw [hc, hss]
    refine Subset.antisymm ?_ fun x hx => ⟨hsub _ (Or.inr rfl) hx, ?_⟩
    · rintro x ⟨hx, q, rfl⟩
      exact hmeet _ (Or.inr rfl) _ hx (by simp only [one_smul]; exact norm_eq_of_mem_sphere q)
    · obtain ⟨q, -, rfl⟩ := hx
      exact ⟨q, rfl⟩
  · intro v hv
    obtain ⟨e, he, hmem⟩ := hframe _ (Or.inr rfl) v hv
    refine ⟨e, he, ?_⟩
    have hp : (⟨(1 : ℝ) • (v.proj : EuclideanSpace ℝ (Fin 4)), (1 : ℝ) • e⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
        ⟨(v.proj : EuclideanSpace ℝ (Fin 4)), e⟩ :=
      Bundle.TotalSpace.ext (one_smul ℝ _) (heq_of_eq (one_smul ℝ e))
    rw [hp] at hmem
    rw [show Ball.standard.toFun = id from rfl, mfderiv_id, hss, hf]
    exact hmem
  · rw [hss, hn]
    exact hfield _ (Or.inr rfl)
  · rw [hbd, hss, hbs, iUnion_const, ← hend 1 (Or.inr rfl), ← hend (1 / 2) (Or.inl rfl)]
    ext x
    constructor
    · rintro ⟨a, θ, e | e⟩
      · exact Or.inr ⟨a, θ, e⟩
      · exact Or.inl ⟨a, θ, e⟩
    · rintro (⟨a, θ, e⟩ | ⟨a, θ, e⟩)
      · exact ⟨a, θ, Or.inr e⟩
      · exact ⟨a, θ, Or.inl e⟩

/-- **A braid cobordism for every braid path.** -/
theorem IsBraidPath.exists_isBraidDiagram (h : IsBraidPath σ γ) (T : Knot.Tube L) :
    ∃ E : Diagram (fun _ : Unit => cable T k) (cable T k), IsBraidDiagram T γ E := by
  obtain ⟨E, hb, hc, hf, hn⟩ := h.exists_fieldDiagram T (V := fun _ _ => Complex.I)
    (fun _ => contDiff_const) (fun _ _ _ => Complex.I_ne_zero) (fun _ => ⟨rfl, rfl⟩)
  exact ⟨E, hb, hc, hf, hn.trans (Set.ext fun _ => mem_strandCylinderField_iff.symm)⟩

end Lasagna

end
