/-
The lifts to nearby twisted curves on all branch discs.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.BranchLifts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.BranchPiece

/-!
# The lifts on the branch discs

Late twisted curves near an embedded twisted curve have, on one closed disc inside each deformation
disc, lifts of the unfolded powers by parameters tending to zero, with values tending to those of
the curve.

## Main results

* `BorderedFloer.Isotopy.IsEmbeddedApproximationOn.exists_branchLifts`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedSequence Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O' : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ}

namespace IsEmbeddedApproximationOn

/-- **The lifts in the coordinates of the discs.** -/
theorem exists_branchLifts
    (hA : IsEmbeddedApproximationOn H O' J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (hO : ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → StripCover.toDisc c ∈ O')
    {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hord : ∀ i, 2 ≤ D.order i) :
    ∃ (r : ι → ℝ) (b : ℕ → ∀ i, Fin (D.order i - 1) → ℂ) (Ψ : ∀ (_ : ι) (n : ℕ), ℂ → Xn n),
      (∀ i, 0 < r i ∧ r i < (D.cut i).rIn) ∧ Tendsto b atTop (𝓝 0) ∧
      (∀ i, ∀ᶠ n in atTop, ContinuousOn (Ψ i n) (closedBall 0 (r i)) ∧
        InjOn (Ψ i n) (closedBall 0 (r i)) ∧ ∀ z ∈ closedBall (0 : ℂ) (r i),
          Ψ i n z ∉ Pmn n ∪ Ppn n ∧
            vn n (Ψ i n z) = D.value i + (z ^ D.order i + ∑ j, b n i j * z ^ (j : ℕ))) ∧
      ∀ i, ∀ z ∈ closedBall (0 : ℂ) (r i),
        Tendsto (fun a : ℕ × ℂ => un a.1 (Ψ i a.1 a.2)) (atTop ×ˢ 𝓝[closedBall 0 (r i)] z)
          (𝓝 (u ((D.disc i).symm z))) := by
  classical
  have := hA.borderedRiemannSurface
  choose ϑ R ρ hc using fun i => exists_branchCoordinate hJ hA.embedded D (hord i)
  choose r hr hrc hrs b θ hb hθ hpiece using fun i => hA.exists_branchPiece hO hJ hJn (hc i)
  set P : ∀ (_ : ι) (n : ℕ), (ℂ → Xn n) → Prop := fun i n Ψ =>
    ContinuousOn Ψ (closedBall 0 (r i)) ∧ InjOn Ψ (closedBall 0 (r i)) ∧
      ∀ z ∈ closedBall (0 : ℂ) (r i), θ i n z ∈ (ϑ i).source ∧
        Ψ z ∈ (𝓡∂ 2).interior (Xn n) ∧ Ψ z ∉ Pmn n ∪ Ppn n ∧
        vn n (Ψ z) = D.value i + (z ^ D.order i + ∑ j, b i n j * z ^ (j : ℕ)) ∧
        H.movings Pmn Ppn un vn n (Ψ z) = (chartAt ℂ (H.moving Pm Pp u v ((D.disc i).symm 0))).symm
            (ϑ i (θ i n z))
  have hne : ∀ (_ : ι) n, Nonempty (Xn n) := fun i n =>
    hA.nonempty_source n ((D.disc i).symm 0)
  set Ψ : ∀ (_ : ι) (n : ℕ), ℂ → Xn n := fun i n =>
    if h : ∃ Ψ, P i n Ψ then h.choose else fun _ => (hne i n).some
  have hΨ : ∀ i, ∀ᶠ n in atTop, P i n (Ψ i n) := fun i => (hpiece i).mono fun n hn => by
    have hex : ∃ Ψ, P i n Ψ := hn.2
    simp only [Ψ, dif_pos hex]
    exact hex.choose_spec
  refine ⟨r, fun n i => b i n, Ψ, fun i => ⟨hr i, hrc i⟩, tendsto_pi_nhds.2 hb,
    fun i => (hΨ i).mono fun n hn => ⟨hn.1, hn.2.1, fun z hz =>
      ⟨(hn.2.2 z hz).2.2.1, (hn.2.2 z hz).2.2.2.1⟩⟩, fun i z hz => ?_⟩
  set c := chartAt ℂ (H.moving Pm Pp u v ((D.disc i).symm 0))
  have hzs : z ∈ (ϑ i).source := hrs i hz
  obtain ⟨-, hu, hϑ⟩ := (hc i).value z hzs
  have hθlim : Tendsto (fun a : ℕ × ℂ => θ i a.1 a.2) (atTop ×ˢ 𝓝[closedBall 0 (r i)] z)
      (𝓝 z) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [tendsto_fst.eventually
        (Metric.tendstoUniformlyOn_iff.1 (hθ i) (ε / 2) (half_pos hε)),
      tendsto_snd.eventually (eventually_mem_nhdsWithin (a := z)),
      tendsto_snd.eventually (nhdsWithin_le_nhds (ball_mem_nhds z (half_pos hε)))]
      with a ha ham had
    refine (dist_triangle _ a.2 _).trans_lt ((add_lt_add ?_ had).trans_eq (add_halves ε))
    rw [dist_comm]
    exact ha a.2 ham
  have hval : Tendsto (fun a : ℕ × ℂ => c.symm (ϑ i (θ i a.1 a.2)))
      (atTop ×ˢ 𝓝[closedBall 0 (r i)] z) (𝓝 (H.moving Pm Pp u v ((D.disc i).symm z))) := by
    rw [show H.moving Pm Pp u v ((D.disc i).symm z) = c.symm (ϑ i z) by rw [hϑ, c.left_inv hu]]
    exact ((c.symm.continuousAt ((hc i).target_subset ((ϑ i).map_source hzs))).tendsto.comp
      ((ϑ i).continuousAt hzs).tendsto).comp hθlim
  have hev : ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝[closedBall 0 (r i)] z,
      P i a.1 (Ψ i a.1) ∧ a.2 ∈ closedBall (0 : ℂ) (r i) :=
    (tendsto_fst.eventually (hΨ i)).and
      (tendsto_snd.eventually (eventually_mem_nhdsWithin (a := z)))
  have hpoly : Tendsto (fun a : ℕ × ℂ =>
      D.value i + (a.2 ^ D.order i + ∑ j, b i a.1 j * a.2 ^ (j : ℕ)))
      (atTop ×ˢ 𝓝[closedBall 0 (r i)] z)
      (𝓝 (D.value i + (z ^ D.order i + ∑ j : Fin (D.order i - 1), 0 * z ^ (j : ℕ)))) := by
    have hz' : Tendsto (fun a : ℕ × ℂ => a.2) (atTop ×ˢ 𝓝[closedBall 0 (r i)] z) (𝓝 z) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    exact tendsto_const_nhds.add ((hz'.pow _).add (tendsto_finsetSum _ fun j _ =>
      ((tendsto_pi_nhds.1 (hb i) j).comp tendsto_fst).mul (hz'.pow _)))
  have hzt := ((hc i).value z hzs).1
  have hzP : (D.disc i).symm z ∉ Pm ∪ Pp := fun h =>
    D.inside i _ ((D.disc i).map_target hzt) (hA.isStripMap.subset_boundary h)
  have hlim := TwistedSequence.tendsto_of_movings (H := H) (Pmn := Pmn) (Ppn := Ppn) (un := un)
    (vn := vn) (q := fun a : ℕ × ℂ => Ψ i a.1 a.2) tendsto_fst
    (hev.mono fun a ha => (ha.1.2.2 a.2 ha.2).2.2.1)
    (hpoly.congr' (hev.mono fun a ha => (ha.1.2.2 a.2 ha.2).2.2.2.1.symm))
    (hval.congr' (hev.mono fun a ha => (ha.1.2.2 a.2 ha.2).2.2.2.2.symm))
  rwa [TwistedDiagram.moving_of_notMem hzP, D.eq_pow i _ ((D.disc i).map_target hzt),
    (D.disc i).right_inv hzt, show D.value i + (z ^ D.order i + ∑ j : Fin (D.order i - 1),
      0 * z ^ (j : ℕ)) = D.value i + z ^ D.order i by simp, H.twist.inv_toFun] at hlim

end IsEmbeddedApproximationOn

end BorderedFloer.Isotopy
