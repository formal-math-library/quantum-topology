/-
Links put together from parts, and a circle given by a curve in a chart.
-/
import Canon.Lasagna.FramedLink
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelSurface
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Parts of links

The union of two framed links with disjoint points is a framed link, and a closed curve in a
chart with a field that is nowhere a multiple of its velocity gives a framed link with one
component.  So the pictures of a crossing change with a meridian are links.

## Main results

* `Lasagna.OrientedFramedLink.exists_union`: the union.
* `Lasagna.Winding.exists_link_of_curve`: the circle.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **The union of two framed links with disjoint points.** -/
theorem OrientedFramedLink.exists_union (K K' : OrientedFramedLink I M)
    (h : Disjoint K.carrier K'.carrier) :
    ∃ U : OrientedFramedLink I M,
      U.tangents = K.tangents ∪ K'.tangents ∧ U.framing = K.framing ∪ K'.framing := by
  obtain ⟨n, L, ν, hν, hνper, hνp, hνt, hT, hF⟩ := K.exists_parametrization'
  obtain ⟨m, L', ν', hν', hνper', hνp', hνt', hT', hF'⟩ := K'.exists_parametrization'
  have hne : ∀ i j s t, L i s ≠ L' j t := fun i j s t e => by
    have h1 : L i s ∈ K.carrier := ⟨_, by rw [hT]; exact ⟨i, s, 1, one_pos, rfl⟩, rfl⟩
    have h2 : L i s ∈ K'.carrier :=
      e ▸ ⟨_, by rw [hT']; exact ⟨j, t, 1, one_pos, rfl⟩, rfl⟩
    exact Set.disjoint_left.1 h h1 h2
  let c : Fin (n + m) → ℝ → M := fun k => Fin.addCases (fun i => L i) (fun j => L' j) k
  let ξ : Fin (n + m) → ℝ → TangentBundle I M :=
    fun k => Fin.addCases (fun i => ν i) (fun j => ν' j) k
  have cl : ∀ i, c (Fin.castAdd m i) = L i := fun i => Fin.addCases_left i
  have cr : ∀ j, c (Fin.natAdd n j) = L' j := fun j => Fin.addCases_right j
  have xl : ∀ i, ξ (Fin.castAdd m i) = ν i := fun i => Fin.addCases_left i
  have xr : ∀ j, ξ (Fin.natAdd n j) = ν' j := fun j => Fin.addCases_right j
  let P : Knot.Link I M (n + m) :=
    { toFun := c
      contMDiff' := Fin.addCases (fun i => by rw [cl]; exact L.contMDiff i)
        (fun j => by rw [cr]; exact L'.contMDiff j)
      periodic' := Fin.addCases (fun i => by rw [cl]; exact L.periodic i)
        (fun j => by rw [cr]; exact L'.periodic j)
      mfderiv_ne_zero' := Fin.addCases
        (motive := fun k => ∀ t, mfderiv 𝓘(ℝ, ℝ) I (c k) t ≠ 0)
        (fun i => by rw [cl]; exact L.mfderiv_ne_zero i)
        (fun j => by rw [cr]; exact L'.mfderiv_ne_zero j)
      injective' := fun k l s t => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
          refine Fin.addCases (fun i' => ?_) (fun j' => ?_) l <;> intro e
        · rw [cl, cl] at e
          obtain ⟨rfl, hk⟩ := L.injective e
          exact ⟨rfl, hk⟩
        · rw [cl, cr] at e
          exact absurd e (hne i j' s t)
        · rw [cr, cl] at e
          exact absurd e.symm (hne i' j t s)
        · rw [cr, cr] at e
          obtain ⟨rfl, hk⟩ := L'.injective e
          exact ⟨rfl, hk⟩ }
  refine ⟨{ tangents := K.tangents ∪ K'.tangents
            framing := K.framing ∪ K'.framing
            exists_parametrization' := ⟨n + m, P, ξ, ?_, ?_, ?_, ?_, ?_, ?_⟩ }, rfl, rfl⟩
  · exact Fin.addCases (fun i => by rw [xl]; exact hν i) (fun j => by rw [xr]; exact hν' j)
  · exact Fin.addCases (fun i => by rw [xl]; exact hνper i) (fun j => by rw [xr]; exact hνper' j)
  · refine Fin.addCases (fun i t => ?_) (fun j t => ?_)
    · show (ξ _ t).proj = c _ t
      rw [xl, cl, hνp]
    · show (ξ _ t).proj = c _ t
      rw [xr, cr, hνp']
  · refine Fin.addCases (fun i t a => ?_) (fun j t a => ?_)
    · show ξ _ t ≠ ⟨c _ t, a • mfderiv 𝓘(ℝ, ℝ) I (c _) t (1 : ℝ)⟩
      rw [xl, cl]
      exact hνt i t a
    · show ξ _ t ≠ ⟨c _ t, a • mfderiv 𝓘(ℝ, ℝ) I (c _) t (1 : ℝ)⟩
      rw [xr, cr]
      exact hνt' j t a
  · rw [hT, hT']
    ext v
    constructor
    · rintro (⟨i, t, a, ha, rfl⟩ | ⟨j, t, a, ha, rfl⟩)
      · exact ⟨Fin.castAdd m i, t, a, ha, by
          show _ = (⟨c _ t, a • mfderiv 𝓘(ℝ, ℝ) I (c _) t (1 : ℝ)⟩ : TangentBundle I M)
          rw [cl]⟩
      · exact ⟨Fin.natAdd n j, t, a, ha, by
          show _ = (⟨c _ t, a • mfderiv 𝓘(ℝ, ℝ) I (c _) t (1 : ℝ)⟩ : TangentBundle I M)
          rw [cr]⟩
    · rintro ⟨k, t, a, ha, rfl⟩
      show (⟨c k t, a • mfderiv 𝓘(ℝ, ℝ) I (c k) t (1 : ℝ)⟩ : TangentBundle I M) ∈ _
      revert k
      refine Fin.addCases (fun i => ?_) (fun j => ?_)
      · rw [cl]
        exact Or.inl ⟨i, t, a, ha, rfl⟩
      · rw [cr]
        exact Or.inr ⟨j, t, a, ha, rfl⟩
  · rw [hF, hF']
    ext v
    constructor
    · rintro (⟨i, t, rfl⟩ | ⟨j, t, rfl⟩)
      · exact ⟨Fin.castAdd m i, t, by rw [xl]⟩
      · exact ⟨Fin.natAdd n j, t, by rw [xr]⟩
    · rintro ⟨k, t, rfl⟩
      revert k
      refine Fin.addCases (fun i => ?_) (fun j => ?_)
      · rw [xl]
        exact Or.inl ⟨i, t, rfl⟩
      · rw [xr]
        exact Or.inr ⟨j, t, rfl⟩

namespace Winding

open LevelSheet

/-- **A circle in a chart.**  A closed curve of the slice with a field that is nowhere a multiple
of its velocity gives through the chart a framed link with one component. -/
theorem exists_link_of_curve {q : Slice → M} (hq : ContMDiff 𝓘(ℝ, Slice) I ∞ q)
    (hinj : Injective q) (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) I q p))
    {γ w : ℝ → Slice} (hγ : ContDiff ℝ ∞ γ) (hw : ContDiff ℝ ∞ w)
    (hγp : Periodic γ (2 * Real.pi)) (hwp : Periodic w (2 * Real.pi))
    (hγd : ∀ t, deriv γ t ≠ 0) (hwd : ∀ t (c : ℝ), w t ≠ c • deriv γ t)
    (hγi : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ K : OrientedFramedLink I M,
      (∀ v, v ∈ K.tangents ↔ ∃ t, ∃ a : ℝ, 0 < a ∧
        v = tangentMap 𝓘(ℝ, Slice) I q
          (⟨γ t, a • deriv γ t⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)) ∧
      ∀ v, v ∈ K.framing ↔ ∃ t, v = tangentMap 𝓘(ℝ, Slice) I q
        (⟨γ t, w t⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) := by
  let L : Knot.Link I M 1 :=
    (Knot.Link.ofContDiff (fun _ : Fin 1 => γ) (fun _ => hγ) (fun _ => hγp) (fun _ => hγd)
      fun i j s t e => ⟨Subsingleton.elim i j, hγi s t e⟩).map q hq hinj hd
  have hvel : ∀ (i : Fin 1) t (a : ℝ),
      (⟨L i t, a • mfderiv 𝓘(ℝ, ℝ) I (L i) t (1 : ℝ)⟩ : TangentBundle I M) =
        tangentMap 𝓘(ℝ, Slice) I q (⟨γ t, a • deriv γ t⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) :=
    fun i t a => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show a • mfderiv 𝓘(ℝ, ℝ) I (q ∘ γ) t (1 : ℝ) = mfderiv 𝓘(ℝ, Slice) I q (γ t) (a • deriv γ t)
    rw [mfderiv_comp t (hq.mdifferentiable (by simp) _) (hγ.contMDiff.mdifferentiable (by simp) t),
      mfderiv_eq_fderiv]
    exact (map_smul (mfderiv 𝓘(ℝ, Slice) I q (γ t)) a (deriv γ t)).symm
  have hpair : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Slice).tangent ∞
      fun t => (⟨γ t, w t⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) := fun t =>
    Bundle.contMDiffAt_totalSpace.2 ⟨hγ.contMDiff t, by simpa using hw.contMDiff t⟩
  refine ⟨{ tangents := {v | ∃ t, ∃ a : ℝ, 0 < a ∧ v = tangentMap 𝓘(ℝ, Slice) I q
              (⟨γ t, a • deriv γ t⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)}
            framing := {v | ∃ t, v = tangentMap 𝓘(ℝ, Slice) I q
              (⟨γ t, w t⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)}
            exists_parametrization' := ⟨1, L, fun _ t => tangentMap 𝓘(ℝ, Slice) I q
              (⟨γ t, w t⟩ : TangentBundle 𝓘(ℝ, Slice) Slice),
              fun _ => (hq.contMDiff_tangentMap le_rfl).comp hpair,
              fun _ t => congrArg (tangentMap 𝓘(ℝ, Slice) I q)
                (Bundle.TotalSpace.ext (hγp t) (heq_of_eq (hwp t))),
              fun _ _ => rfl, fun i t c e => ?_, ?_, ?_⟩ }, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · rw [hvel] at e
    exact hwd t c (hd _ (eq_of_heq ((Bundle.TotalSpace.mk.injEq ..).mp e).2))
  · ext v
    constructor
    · rintro ⟨t, a, ha, rfl⟩
      exact ⟨0, t, a, ha, (hvel 0 t a).symm⟩
    · rintro ⟨i, t, a, ha, rfl⟩
      exact ⟨t, a, ha, hvel i t a⟩
  · ext v
    exact ⟨fun ⟨t, e⟩ => ⟨0, t, e⟩, fun ⟨_, t, e⟩ => ⟨t, e⟩⟩

end Winding

end Lasagna

end
