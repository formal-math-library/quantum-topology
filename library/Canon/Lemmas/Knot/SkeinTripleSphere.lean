/-
Skein triples of oriented links of the 3-sphere and of Euclidean 3-space.
-/
import Canon.Knot.SkeinTriple
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.SkeinTriple.Pictures
import Canon.Lemmas.Knot.SphereLinkProjection
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.Projections

/-!
# Skein triples in the 3-sphere and in Euclidean 3-space

The picture of a skein triple of oriented links lives in a coordinate ball.  A smooth map which
is injective on a set containing the links and the ball carries the picture to a picture of the
same kind.  For the inverse stereographic projection this carries skein triples of `ℝ³` to skein
triples of the 3-sphere, and for a stereographic projection from a point off the three links and
the ball it carries skein triples of the 3-sphere to skein triples of `ℝ³`.

## Main definitions and results

* `Knot.IsSkeinTripleIn φ L₊ L₋ L₀`: the three links show the pictures of a skein triple in the
  ball `φ`.
* `Knot.IsSkeinTripleIn.comp`: the pictures are carried along by a map which is injective on a
  set containing `L₊`, `L₀` and the ball.
* `Knot.IsSkeinTriple.toSphere`: a skein triple of `ℝ³` is a skein triple of the 3-sphere.
* `Knot.IsSkeinTriple.exists_toSphere`: a skein triple of the 3-sphere is, up to isotopy of each
  of its three links, the image of a skein triple of `ℝ³`.
* `Knot.IsTrivialKnot.toSphere`, `Knot.IsTrivialKnot.exists_toSphere`: the same for trivial
  knots.
-/

open Set Function Metric
open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']

/-! ### The pictures of a skein triple in a fixed ball -/

/-- The oriented links `Lp`, `Lm`, `L0` show the pictures of a skein triple in the ball
parametrised by `φ`: the conditions of `Knot.IsSkeinTriple` on the three links, for this `φ`. -/
def IsSkeinTripleIn {n m : ℕ} (φ : EuclideanSpace ℝ (Fin 3) → M) (Lp Lm : Link I M n)
    (L0 : Link I M m) : Prop :=
  (∃ (i j : Fin n) (a b c d : ℝ), 0 < c ∧ 0 < d ∧
    (∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp i (a + c * t) = φ (overArc t) ∧
      Lm i (a + c * t) = φ (mirrorMap (overArc t))) ∧
    ∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp j (b + d * t) = φ (underArc t) ∧
      Lm j (b + d * t) = φ (mirrorMap (underArc t))) ∧
  Lp.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall) ∧
  (∀ k s, Lp k s ∉ φ '' Skein.standardBall → Lm k s = Lp k s) ∧
  L0.carrier ∩ φ '' Skein.standardBall = φ '' (smoothingArcs ∩ Skein.standardBall) ∧
  L0.carrier \ φ '' Skein.standardBall = Lp.carrier \ φ '' Skein.standardBall ∧
  ∀ k u i s, L0 k u = Lp i s → Lp i s ∉ φ '' Skein.standardBall →
    ∃ r : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) I (L0 k) u (1 : ℝ) = r • mfderiv 𝓘(ℝ, ℝ) I (Lp i) s (1 : ℝ)

/-- Three oriented links form a skein triple exactly when they show the pictures of a skein
triple in some oriented coordinate ball. -/
theorem isSkeinTriple_iff_exists_isSkeinTripleIn {o : Manifold.Orientation I M} {n m : ℕ}
    {Lp Lm : Link I M n} {L0 : Link I M m} :
    IsSkeinTriple o Lp Lm L0 ↔
      ∃ φ : EuclideanSpace ℝ (Fin 3) → M, Skein.IsOrientedBall o φ ∧ IsSkeinTripleIn φ Lp Lm L0 :=
  Iff.rfl

/-- The carrier of a link whose components are those of `L` followed by `g` is the image under
`g` of the carrier of `L`. -/
theorem Link.carrier_eq_image_of_apply_eq {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] {k : ℕ} {L : Link I M k} {K : Link I' N k}
    {g : M → N} (h : ∀ i t, K i t = g (L i t)) : K.carrier = g '' L.carrier := by
  ext y
  simp only [Link.carrier, mem_iUnion, mem_range, mem_image]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨L i t, ⟨i, t, rfl⟩, (h i t).symm⟩
  · rintro ⟨x, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, h i t⟩

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- **The pictures of a skein triple are carried along by an embedding of a piece of the
manifold.**  Let the links `Lp`, `Lm`, `L0` show the pictures of a skein triple in the ball `φ`,
let `ψ` agree with `φ` on the standard ball, and let `g` be a smooth map which is injective on a
set containing `Lp`, `L0` and the image of the standard ball.  Then three links whose components
are those of `Lp`, `Lm`, `L0` followed by `g` show the pictures of a skein triple in the ball
`g ∘ ψ`. -/
theorem IsSkeinTripleIn.comp {n m : ℕ} {φ ψ : EuclideanSpace ℝ (Fin 3) → M} {Lp Lm : Link I M n}
    {L0 : Link I M m} (h : IsSkeinTripleIn φ Lp Lm L0) (hψ : EqOn ψ φ Skein.standardBall)
    {g : M → M'} (hg : ContMDiff I I' ∞ g) {V : Set M} (hV : InjOn g V) (hpV : Lp.carrier ⊆ V)
    (h0V : L0.carrier ⊆ V) (hBV : φ '' Skein.standardBall ⊆ V) {Kp Km : Link I' M' n}
    {K0 : Link I' M' m} (hKp : ∀ i t, Kp i t = g (Lp i t)) (hKm : ∀ i t, Km i t = g (Lm i t))
    (hK0 : ∀ i t, K0 i t = g (L0 i t)) : IsSkeinTripleIn (fun x => g (ψ x)) Kp Km K0 := by
  obtain ⟨⟨i, j, a, b, c, d, hc, hd, hov, hun⟩, e1, hout, e2, e3, hdir⟩ := h
  have hnot : ∀ y : M, g y ∉ (fun x => g (ψ x)) '' Skein.standardBall →
      y ∉ φ '' Skein.standardBall := by
    rintro y hy ⟨x, hx, rfl⟩
    exact hy ⟨x, hx, congrArg g (hψ hx)⟩
  refine ⟨⟨i, j, a, b, c, d, hc, hd, fun t ht => ?_, fun t ht => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hov t ht
    refine ⟨?_, ?_⟩
    · rw [hKp, h1]
      exact (congrArg g (hψ (overArc_mem_standardBall ht))).symm
    · rw [hKm, h2]
      exact (congrArg g (hψ (mirrorMap_mem_standardBall (overArc_mem_standardBall ht)))).symm
  · obtain ⟨h1, h2⟩ := hun t ht
    refine ⟨?_, ?_⟩
    · rw [hKp, h1]
      exact (congrArg g (hψ (underArc_mem_standardBall ht))).symm
    · rw [hKm, h2]
      exact (congrArg g (hψ (mirrorMap_mem_standardBall (underArc_mem_standardBall ht)))).symm
  · rw [Link.carrier_eq_image_of_apply_eq hKp]
    exact Skein.image_inter_image_comp_of_injOn hV hψ hpV hBV e1
  · intro k s hks
    rw [hKp] at hks
    rw [hKm, hKp, hout k s (hnot _ hks)]
  · rw [Link.carrier_eq_image_of_apply_eq hK0]
    exact Skein.image_inter_image_comp_of_injOn hV hψ h0V hBV e2
  · rw [Link.carrier_eq_image_of_apply_eq hK0, Link.carrier_eq_image_of_apply_eq hKp]
    exact Skein.image_diff_image_comp_of_injOn hV hψ h0V hpV hBV e3
  · intro k u i' s hks hnotin
    rw [hK0, hKp] at hks
    rw [hKp] at hnotin
    have hpt : L0 k u = Lp i' s :=
      hV (h0V (mem_iUnion.2 ⟨k, mem_range_self u⟩)) (hpV (mem_iUnion.2 ⟨i', mem_range_self s⟩)) hks
    obtain ⟨r, hr, hder⟩ := hdir k u i' s hpt (hnot _ hnotin)
    refine ⟨r, hr, ?_⟩
    have hK0f : (K0 k : ℝ → M') = g ∘ L0 k := funext fun t => hK0 k t
    have hKpf : (Kp i' : ℝ → M') = g ∘ Lp i' := funext fun t => hKp i' t
    have hgd : ∀ y, MDifferentiableAt I I' g y := fun y => hg.mdifferentiableAt (by simp)
    have h1 : mfderiv 𝓘(ℝ, ℝ) I' (K0 k) u (1 : ℝ) =
        mfderiv I I' g (L0 k u) (mfderiv 𝓘(ℝ, ℝ) I (L0 k) u (1 : ℝ)) := by
      rw [hK0f, mfderiv_comp u (hgd _) ((L0.contMDiff k).mdifferentiableAt (by simp))]
      rfl
    have h2 : mfderiv 𝓘(ℝ, ℝ) I' (Kp i') s (1 : ℝ) =
        mfderiv I I' g (Lp i' s) (mfderiv 𝓘(ℝ, ℝ) I (Lp i') s (1 : ℝ)) := by
      rw [hKpf, mfderiv_comp s (hgd _) ((Lp.contMDiff i').mdifferentiableAt (by simp))]
      rfl
    have key : ∀ (y y' : M) (_ : y = y') (v : E),
        (mfderiv I I' g y : E →L[ℝ] E') v = (mfderiv I I' g y' : E →L[ℝ] E') v := by
      rintro y _ rfl v
      rfl
    rw [h1, h2, hder]
    exact (key _ _ hpt _).trans (map_smul (mfderiv I I' g (Lp i' s)) r _)

/-! ### Euclidean 3-space and the 3-sphere -/

/-- **Skein triples of `ℝ³` are skein triples of the 3-sphere.**  The inverse stereographic
projection carries a skein triple of oriented links of `ℝ³`, with its standard orientation, to a
skein triple of the 3-sphere with its standard orientation. -/
theorem IsSkeinTriple.toSphere {n m : ℕ} {Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Lm L0) :
    IsSkeinTriple (Manifold.sphereOrientation 3) Lp.toSphere Lm.toSphere L0.toSphere := by
  obtain ⟨φ, hφ, hpic⟩ := isSkeinTriple_iff_exists_isSkeinTripleIn.1 h
  refine isSkeinTriple_iff_exists_isSkeinTripleIn.2 ⟨fun x => stereoInv (φ x), ?_,
    hpic.comp (ψ := φ) (fun _ _ => rfl) contMDiff_stereoInv (V := univ)
      stereoInv_injective.injOn (subset_univ _) (subset_univ _) (subset_univ _)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)⟩
  exact hφ.comp_of_preservesAt (c := id) contDiff_id
    (fun x => Manifold.Orientation.preservesAt_id _ x) (fun _ _ => rfl) contMDiff_stereoInv
    (V := univ) stereoInv_injective.injOn (fun y _ => preserves_stereoInv y) fun _ => mem_univ _

/-- **Skein triples of the 3-sphere come from `ℝ³`.**  A skein triple of oriented links of the
3-sphere, with its standard orientation, is, up to isotopy of each of its three links, the image
under the inverse stereographic projection of a skein triple of `ℝ³`: a stereographic projection
from a point off the three links and the ball carries the whole picture to `ℝ³`. -/
theorem IsSkeinTriple.exists_toSphere {n m : ℕ}
    {Kp Km : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) :
    ∃ (Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Lm L0 ∧ Kp.IsotopicB Lp.toSphere ∧
        Km.IsotopicB Lm.toSphere ∧ K0.IsotopicB L0.toSphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ, hpic⟩ := isSkeinTriple_iff_exists_isSkeinTripleIn.1 h
  obtain ⟨c, Q, hc, hco, hcid, hQ, hcQ, hQD⟩ := hφ.exists_compress
  have hDc : IsClosed (Kp.carrier ∪ Km.carrier ∪ K0.carrier) :=
    (Kp.isClosed_carrier.union Km.isClosed_carrier).union K0.isClosed_carrier
  have hCc : IsCompact (φ '' Q ∪ (Kp.carrier ∪ Km.carrier ∪ K0.carrier)) :=
    (hQ.image hφ.1.continuous).union
      ((Kp.isCompact_carrier.union Km.isCompact_carrier).union K0.isCompact_carrier)
  obtain ⟨g, V, hg, -, hCV, hV, hgo, hlink⟩ := Link.exists_projection_sphere hCc
    (hQD _ hDc (Link.interior_carrier_union_union_sphere Kp Km K0))
  have hpV : Kp.carrier ⊆ V := fun y hy => hCV (Or.inr (Or.inl (Or.inl hy)))
  have hmV : Km.carrier ⊆ V := fun y hy => hCV (Or.inr (Or.inl (Or.inr hy)))
  have h0V : K0.carrier ⊆ V := fun y hy => hCV (Or.inr (Or.inr hy))
  have hBQ : Skein.standardBall ⊆ Q := fun x hx => hcid x hx ▸ hcQ x
  have hBV : φ '' Skein.standardBall ⊆ V := fun y hy => hCV (Or.inl (image_mono hBQ hy))
  have hψ : EqOn (fun x => φ (c x)) φ Skein.standardBall := fun x hx => by
    show φ (c x) = φ x
    rw [hcid x hx]
  obtain ⟨Lp, hLp, hip⟩ := hlink n Kp hpV
  obtain ⟨Lm, hLm, him⟩ := hlink n Km hmV
  obtain ⟨L0, hL0, hi0⟩ := hlink m K0 h0V
  exact ⟨Lp, Lm, L0, isSkeinTriple_iff_exists_isSkeinTripleIn.2 ⟨fun x => g (φ (c x)),
    hφ.comp_of_preservesAt hc hco hcid hg hV hgo fun x => hCV (Or.inl ⟨c x, hcQ x, rfl⟩),
    hpic.comp hψ hg hV hpV h0V hBV hLp hLm hL0⟩, hip, him, hi0⟩

/-! ### Trivial knots -/

/-- The standard unknot lies in the standard ball. -/
theorem unknot_mem_standardBall (t : ℝ) : unknot 0 t ∈ Skein.standardBall := by
  rw [Skein.mem_standardBall_iff]
  show |Real.cos t| ≤ 3 ∧ |Real.sin t| ≤ 3 ∧ |(0 : ℝ)| ≤ 3
  exact ⟨(Real.abs_cos_le_one t).trans (by norm_num),
    (Real.abs_sin_le_one t).trans (by norm_num), by norm_num⟩

/-- The standard unknot is a trivial knot of `ℝ³`, in the ball parametrised by the identity. -/
theorem isTrivialKnot_unknot : IsTrivialKnot (Manifold.Orientation.euclidean 3) unknot :=
  ⟨id, Skein.isOrientedBall_id, fun _ => rfl⟩

/-- The inverse stereographic projection carries trivial knots of `ℝ³` to trivial knots of the
3-sphere. -/
theorem IsTrivialKnot.toSphere {T : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsTrivialKnot (Manifold.Orientation.euclidean 3) T) :
    IsTrivialKnot (Manifold.sphereOrientation 3) T.toSphere := by
  obtain ⟨φ, hφ, hT⟩ := h
  refine ⟨fun x => stereoInv (φ x), ?_, fun t => congrArg stereoInv (hT t)⟩
  exact hφ.comp_of_preservesAt (c := id) contDiff_id
    (fun x => Manifold.Orientation.preservesAt_id _ x) (fun _ _ => rfl) contMDiff_stereoInv
    (V := univ) stereoInv_injective.injOn (fun y _ => preserves_stereoInv y) fun _ => mem_univ _

/-- The standard unknot of the 3-sphere is a trivial knot. -/
theorem isTrivialKnot_unknot_toSphere :
    IsTrivialKnot (Manifold.sphereOrientation 3) unknot.toSphere :=
  isTrivialKnot_unknot.toSphere

/-- A trivial knot of the 3-sphere is isotopic to the image under the inverse stereographic
projection of a trivial knot of `ℝ³`. -/
theorem IsTrivialKnot.exists_toSphere {T : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsTrivialKnot (Manifold.sphereOrientation 3) T) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      IsTrivialKnot (Manifold.Orientation.euclidean 3) K ∧ T.IsotopicB K.toSphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ, hT⟩ := h
  obtain ⟨c, Q, hc, hco, hcid, hQ, hcQ, hQD⟩ := hφ.exists_compress
  obtain ⟨g, V, hg, -, hCV, hV, hgo, hlink⟩ := Link.exists_projection_sphere
    ((hQ.image hφ.1.continuous).union T.isCompact_carrier)
    (hQD _ T.isClosed_carrier T.interior_carrier_sphere)
  obtain ⟨K, hK, hiso⟩ := hlink 1 T fun y hy => hCV (Or.inr hy)
  refine ⟨K, ⟨fun x => g (φ (c x)), hφ.comp_of_preservesAt hc hco hcid hg hV hgo
    fun x => hCV (Or.inl ⟨c x, hcQ x, rfl⟩), fun t => ?_⟩, hiso⟩
  show K 0 t = g (φ (c (unknot 0 t)))
  rw [hK, hT, hcid _ (unknot_mem_standardBall t)]

end Knot
