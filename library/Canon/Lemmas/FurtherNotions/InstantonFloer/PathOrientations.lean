/-
The two orientations along a trajectory, their signs, and the signs of bases of the tangent space.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported
import Canon.Lemmas.InstantonFloer.JoinedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.BasisSign

/-!
# Orientations along a trajectory

The determinant line of the linearised operator along a trajectory has two orientations.  If one of
them is a product of the orientations of the ends up to a sign, each of them is so with exactly one
sign, and the two signs are different.  So each basis of the tangent space has exactly one sign.

## Main results

* `InstantonFloer.Admissible.exists_sign_pathOrientation`: the signs of the two orientations.
* `InstantonFloer.Admissible.isFrameSign_iff_of_basis`: the signs of the bases.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function InstantonWeb GaugeAnalysis FurtherProofs.InstantonKnot.Official
open FloerAnalysis.Orientation (stabilise stabilise_level isFraming_stabilise_append
  relSign_stabilise_append transportSign_change_left transport_append)
open InstantonFloer.Admissible.DetOrientation
open SingularInstanton (Border)

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- Two further unknowns and equations in the first part of the first border do not change the sign
of the transport. -/
private theorem isTransportSign_stabilise_append {A : BifoldAtlas 3 I M (∅ : Set M)}
    {P : BifoldBundle A} {D : ℝ → ℝ → FramePairPath A → FramePairPath A}
    {b e c : ℝ → Border (FramePairPath A) (FramePairPath A)} {s : ℤ} (hs : s ≠ 0)
    (h : IsTransportSign P D (fun T => (b T).append (e T)) c s) :
    IsTransportSign P D (fun T => (stabilise (b T) 2).append (e T)) c s := by
  refine h.mono fun ε h => h.mono fun T h => ?_
  obtain ⟨⟨U0, hU, hl⟩, T0, hT⟩ := h.1 0 ⟨le_rfl, zero_le_one⟩
  rw [classBorder_append, ← hU, ← hT] at h ⊢
  rw [classBorder_stabilise]
  have hb := (h.isFraming hs).1
  have h1 := transportSign_change_left hl (isFraming_stabilise_append zero_mem_classForms hb 2) hb h
  rwa [relSign_stabilise_append hl zero_mem_classForms hb 2, pow_mul, neg_one_sq, one_pow,
    one_mul] at h1

variable [IsManifold I ∞ M] [I.Boundaryless] {o : Manifold.Orientation I M} {w : Set M}
  {a : FloerData o w} {d : OrientationData a} {x y : a.CriticalClass}
  {B : ℝ → FrameOneForm a.atlas} {σ : ℤ}

/-- The other orientation along a trajectory has the opposite sign. -/
private theorem gluesWithSign_neg {p p' : d.PathOrientation x B} (hp : p' ≠ p)
    (h : d.GluesWithSign x y p σ) : d.GluesWithSign x y p' (-σ) := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  obtain ⟨hσ, τ, β, hτ, hB, b, f, g, c, hb, hm, hf, hg, hc, ht⟩ := h
  obtain ⟨K, D, hK, e⟩ := exists_isSlidingFamily_top hτ.1 hB
  have hl := e ▸ hK.eventually_isLinearOn ⊤ 0
  obtain ⟨b', hb'⟩ := exists_isGivenBy p'
  obtain ⟨hm', hn⟩ := stabilise_level b 2
  have hi : b.n < (stabilise b 2).n := by omega
  have h1 := (hb.1.stabilise hl 2).negRow ⟨b.n, hi⟩
  have h2 : HasRelSign (d.rep x).bundle (pathOperator d.field a.perturbation (d.rep x).spin B
      fun _ => 0) ((stabilise b 2).negRow ⟨b.n, hi⟩) b' 1 := by
    obtain ⟨r, hr, h2⟩ := hK.exists_hasRelSign ⊤ 0 (e ▸ hb.1) (e ▸ hb'.1)
    rw [e] at h2
    obtain rfl | rfl := Int.isUnit_iff.1 hr
    · exact absurd (hb'.eq ((isGivenBy_iff hl hb).2 ⟨hb'.1, h2⟩)) hp
    · simpa using ((hb.1.hasRelSign_stabilise hl 2).negRow hl ⟨b.n, hi⟩).mul hl h1 hb.1 hb'.1 h2
  have hs (T : ℝ) : stabilise (b.transport (shift T) (shift (-T))) 2 =
      (stabilise b 2).transport (shift T) (shift (-T)) :=
    (transport_append (shift T) (shift (-T)) b ⟨2, 2, 0, 0, 1⟩).symm
  have h3 := isTransportSign_stabilise_append hσ.ne_zero ht
  simp only [hs] at h3
  choose k hk using fun T : ℝ => Border.negRow_append
    ((stabilise b 2).transport (shift T) (shift (-T))) (f.transport (shift (-T)) (shift T))
    ⟨b.n, hi⟩
  refine ⟨hσ.neg, τ, β, hτ, hB, (stabilise b 2).negRow ⟨b.n, hi⟩, f, g, c,
    (isGivenBy_iff hl hb').2 ⟨h1, h2.symm hl⟩, ?_, hf, hg, hc,
    (congrArg (IsTransportSign _ _ · _ (-σ)) (funext hk)).mpr (h3.negRow_left k)⟩
  exact hm' ▸ hm.add even_two

/-- **The signs of the two orientations** along a trajectory: if one of them has a sign, each has
exactly one, and the two signs are different. -/
theorem exists_sign_pathOrientation {p₀ : d.PathOrientation x B} (h : d.GluesWithSign x y p₀ σ) :
    ∃ s : d.PathOrientation x B ≃ ℤˣ, ∀ p σ, d.GluesWithSign x y p σ ↔ σ = s p := by
  classical
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  obtain ⟨τ, β, hτ, hB, -⟩ := h.2
  obtain ⟨σ, rfl⟩ := h.1
  obtain ⟨K, D, hK, e⟩ := exists_isSlidingFamily_top hτ.1 hB
  have hl := e ▸ hK.eventually_isLinearOn ⊤ 0
  let s (p : d.PathOrientation x B) : ℤˣ := if p = p₀ then σ else -σ
  have hs (p) : d.GluesWithSign x y p (s p) := by
    by_cases hp : p = p₀
    · simpa [s, hp] using h
    · simpa [s, hp] using gluesWithSign_neg hp h
  have hi : Injective s := fun p p' hp => by
    obtain ⟨b, hb⟩ := exists_isGivenBy p
    obtain ⟨b', hb'⟩ := exists_isGivenBy p'
    have h1 := hasRelSign_of_gluesWithSign (hs p) (hs p') hb hb'
    rw [← hp, Int.isUnit_mul_self (s p).isUnit] at h1
    exact ((isGivenBy_iff hl hb).2 ⟨hb'.1, h1⟩).eq hb'
  have hc := hK.card_detOrientation ⊤ 0
  rw [e] at hc
  refine ⟨.ofBijective s (hi.bijective_of_nat_card_le (by simp [hc])), fun p σ =>
    ⟨fun h1 => ?_, fun h1 => h1 ▸ hs p⟩⟩
  obtain ⟨b, hb⟩ := exists_isGivenBy p
  obtain ⟨ε, h2, h3⟩ := ((hasRelSign_of_gluesWithSign h1 (hs p) hb hb).and
    (hb.1.hasRelSign_self hl)).exists
  have h4 := h2.symm.trans h3
  rw [← mul_one σ, ← Int.isUnit_mul_self (s p).isUnit, ← mul_assoc, h4, one_mul]
  rfl

/-- **Another basis of the tangent space** at a trajectory has exactly one sign, the old one times
that of the determinant of the change of bases. -/
theorem isFrameSign_iff_of_basis {k : ℕ} {v v' : Fin k → FramePairPath a.atlas}
    {L : Matrix (Fin k) (Fin k) ℝ} (hL : L.det ≠ 0) (hv : ∀ j, v' j = ∑ i, L i j • v i) {σ' : ℤ}
    (h : d.IsFrameSign x y B v σ) :
    d.IsFrameSign x y B v' σ' ↔ σ' = SignType.sign L.det * σ := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  suffices ∃ σ', d.IsFrameSign x y B v' σ' from
    have ⟨_, h'⟩ := this
    ⟨fun h1 => isFrameSign_eq_mul hv h1 h, fun h1 => h1 ▸ isFrameSign_eq_mul hv h' h ▸ h'⟩
  obtain ⟨p, hp, hg⟩ := h
  obtain ⟨τ, β, hτ, hB, -⟩ := hg.2
  obtain ⟨K, D, hK, e⟩ := exists_isSlidingFamily_top hτ.1 hB
  let V := solutions a.isOriented d.field a.perturbation (d.rep x).spin hB.1
  have h0 (j) : v' j ∈ V := hv j ▸ V.sum_mem fun i _ =>
    V.smul_mem _ (show v i ∈ V from ⟨(hp.1 i).1, (hp.1 i).2.1⟩)
  obtain ⟨s, h1⟩ := exists_sign_pathOrientation hg
  suffices ∃ p' : d.PathOrientation x B, p'.IsGivenByKernel v' from
    have ⟨p', hp'⟩ := this
    ⟨s p', p', hp', (h1 p' _).2 rfl⟩
  have hl := e ▸ hK.eventually_isLinearOn ⊤ 0
  have hs := eventually_all.2 fun j => (hp.1 j).2.2
  obtain ⟨-, b, hb, hm, hn, hd⟩ := hp
  have hd' := det_eq_mul hl hs hb.1 hn hv
  have h2 (j) := And.intro (h0 j).1 (And.intro (h0 j).2 (eventually_extend_eq_zero hl hs hv j))
  obtain hL | hL := hL.lt_or_gt
  · have hk : k ≠ 0 := by
      rintro rfl
      exact zero_lt_one.not_gt (Matrix.det_isEmpty.symm.trans_lt hL)
    let i : Fin b.n := ⟨0, by omega⟩
    exact ⟨Quot.mk _ ⟨_, hb.1.negRow i⟩, h2, b.negRow i, ⟨_, rfl⟩, hm, hn, (neg_pos.2
      (hd'.trans_lt (mul_neg_of_pos_of_neg hd hL))).trans_eq (det_negRow hn v' i).symm⟩
  · exact ⟨p, h2, b, hb, hm, hn, hd' ▸ mul_pos hd hL⟩

end InstantonFloer.Admissible
