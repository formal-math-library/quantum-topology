/-
The part between two necks of a host is even.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.ChangeMap
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckParity

/-!
# The parity between two necks of a host

`exists_hasParity_between`: when the changes of a host are, off a closed set in the inside of the
inner neck, those of another host which belong to a bordism with a map which is not zero, then the
part between the two necks has an even dimension.
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open InstantonKnot.Join (earlyEnd lateEnd)
open Orbifold OrbifoldSpace SingularCube SliceType

/-- A function on the place of the changes in one host is a function on the other host. -/
theorem exists_level {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y'] [T2Space Y']
    {Ψ : Circle × ℂ → Y} {Ψ' : Circle × ℂ → Y'} (hΨ : Continuous Ψ) (hΨ' : Continuous Ψ')
    (hi : Injective Ψ') (ho : IsOpenMap Ψ') {g : ℝ × Y → ℝ} (hg : Continuous g) {r : ℝ}
    (h : ∀ t x, r < ‖x.2‖ → 1 ≤ g (t, Ψ x)) : ∃ g' : ℝ × Y' → ℝ, Continuous g' ∧
      (∀ t x, g' (t, Ψ' x) = min (g (t, Ψ x)) 1) ∧ ∀ p, g' p < 1 → ∃ x, Ψ' x = p.2 := by
  let Φ (p : ℝ × Circle × ℂ) : ℝ × Y := (p.1, Ψ p.2)
  let Φ' (p : ℝ × Circle × ℂ) : ℝ × Y' := (p.1, Ψ' p.2)
  have hΦ' : Topology.IsOpenEmbedding Φ' := .of_continuous_injective_isOpenMap
    (continuous_id.prodMap hΨ') (injective_id.prodMap hi) (IsOpenMap.id.prodMap ho)
  let g' := extend Φ' (fun p => min (g (Φ p)) 1) 1
  have h1 (p) : g' (Φ' p) = min (g (Φ p)) 1 := hΦ'.injective.extend_apply _ _ _
  have h2 (p) (hp : ¬∃ q, Φ' q = p) : g' p = 1 := extend_apply' _ _ _ hp
  refine ⟨g', continuous_iff_continuousAt.2 fun p => ?_, fun t x => h1 (t, x), fun p hp => ?_⟩
  · by_cases hp : ∃ q, Φ' q = p
    · obtain ⟨q, rfl⟩ := hp
      refine hΦ'.continuousAt_iff.1 ?_
      have h3 : Continuous fun p => min (g (Φ p)) 1 :=
        (hg.comp (continuous_id.prodMap hΨ)).min continuous_const
      exact h3.continuousAt.congr (.of_forall fun p => (h1 p).symm)
    · refine continuousAt_const.congr (f := fun _ => 1) ?_
      have h3 : IsClosed (Ψ' '' {x | ‖x.2‖ ≤ r}) := by
        refine (IsCompact.image ?_ hΨ').isClosed
        have h4 := isCompact_univ.prod (s := (univ : Set Circle)) (isCompact_closedBall (0 : ℂ) r)
        convert h4 using 1
        ext x
        simp
      have h4 : p.2 ∉ Ψ' '' {x | ‖x.2‖ ≤ r} := fun ⟨x, _, hx⟩ => hp ⟨(p.1, x), Prod.ext rfl hx⟩
      filter_upwards [continuousAt_snd (h3.isOpen_compl.mem_nhds h4)] with q hq
      by_cases hq' : ∃ z, Φ' z = q
      · obtain ⟨z, rfl⟩ := hq'
        rw [h1]
        exact (min_eq_right (h _ _ (not_le.1 fun h5 => hq ⟨_, h5, rfl⟩))).symm
      · exact (h2 q hq').symm
  · by_contra h3
    refine hp.ne (h2 p fun ⟨q, hq⟩ => h3 ⟨q.2, congrArg Prod.snd hq⟩)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {Z : Type*} [TopologicalSpace Z] [OrbifoldSpace (𝓡 3) Z] {T : MetricFrame (𝓡 3) Z 3}
  {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] [T2Space Y'] [SigmaCompactSpace Y']
  {F : QuaternionBundle T} {N J : FloerSlice}
  {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {S' : InstantonKnot.MetricFrame (𝓡 3) Y' 3}
  {C : ConeStructure (𝓡 3) Y} {C' : ConeStructure (𝓡 3) Y'} {q : Z ≃ₜ Y} {q' : N.Space ≃ₜ Y'}
  {ε m a b : ℝ} {Ψ : Circle × ℂ → Y} {Ψ' : Circle × ℂ → Y'}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {D' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y')}
  {R' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D') 4}
  {G : QuaternionBundle R} {G' : QuaternionBundle R'} {e V}

/-- **Between two necks** in a host the parity is even if the changes there are those of another
host, where they belong to a bordism with a map which is not zero. -/
theorem exists_hasParity_between (hε : 0 < ε) (hm : 1 < m)
    (hV : IsPlaceMap F N.bundle q q' ε m Ψ Ψ' e V) (h : IsHost F S C q ε m Ψ)
    (h' : IsHost N.bundle S' C' q' ε m Ψ') (hG : IsHostChange F G S q ε m Ψ a b)
    (hG' : IsHostChange N.bundle G' S' q' ε m Ψ' a b) {W : Set (ℝ × (Circle × ℂ))}
    (hW : IsClosed W) (hD : ∀ t ∈ Ioo (a - 4) (b + 4), ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ ≤ m →
      (t, tonguePoint ε p) ∉ W → ∀ k l,
      (t, Ψ (tonguePoint ε p)) ∈ D.source k → (t, Ψ' (tonguePoint ε p)) ∈ D'.source l →
        IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
          (fun x => D.equation k (x.1, Ψ (tonguePoint ε x.2)))
          (fun x => D'.equation l (x.1, Ψ' (tonguePoint ε x.2))) (t, p))
    -- the bordism
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N}
    {i : OpenPartialHomeomorph X.Space (ConeManifold D')} {s s' : ℝ} (hs : s + 1 ≤ a - 4)
    (hs' : b + 4 ≤ s' - 1) (hi : i.source = univ) (hi' : i.target = Ioo s s' ×ˢ univ)
    (hX : X.bundle.AgreesAlong G'.toMetricBundle i)
    (hin : ∀ p, p.1 < 0 → (i (X.incoming () p)).1 < s + 1)
    (hout : ∀ p, 0 < p.1 → s' - 1 < (i (X.outgoing () p)).1) {f : N.homology →+ N.homology}
    (hf : X.IsMap f) (hf0 : f ≠ 0)
    -- the inner neck
    (hJ : J.IsEven) {c : OpenPartialHomeomorph (ℝ × J.Space) (ConeManifold D)} {l φ}
    (hc : IsLevelNeck G J c l φ) (hφW : ∀ p ∈ W, φ (p.1, Ψ p.2) < -1) {u u' : ℝ} (hu : a - 4 < u)
    (hu' : u' < b + 4) {r : ℝ} (hr : ∀ x ∈ place ε m, ‖x.2‖ < r) :
    ∃ O : Set (Circle × ℂ), IsOpen O ∧ place ε m ⊆ O ∧ ∀ {K : FloerSlice} (_ : K.IsEven)
      {d : OpenPartialHomeomorph (ℝ × K.Space) (ConeManifold D)} {n ψ}
      (_ : IsLevelNeck G K d n ψ), (∀ x, φ x < 1 → ψ x ≤ -1) →
      (∀ p, ψ p < 1 → p.1 ∈ Icc u u' ∧ p.2 ∈ Ψ '' O) → Nonempty J.Generator ∧
        Nonempty K.Generator ∧ ∀ {B : Bordism (Sum.elim (fun _ : Unit => J) noSlice)
          (Sum.elim noSlice fun _ : Unit => K)} {a S}, B.IsPart G ({x | 0 < φ x} ∩ {x | ψ x < 0})
            (Sum.rec (fun _ => earlyEnd c) fun k => k.elim)
            (Sum.rec (fun k => k.elim) fun _ => lateEnd d)
            (Sum.rec (fun _ p => l ((1 - p.1)⁻¹, p.2)) fun k => k.elim)
            (Sum.rec (fun k => k.elim) fun _ p => n (-(1 + p.1)⁻¹, p.2)) a S → B.HasParity 0 := by
  obtain ⟨j, U, A, hj, hU, hGj, -, hjv, -, hjs⟩ := hV.exists_isCovered hε hm h h' hG hG' hW hD
  have hΨ := h.isLocalDiffeomorph.contMDiff.continuous
  have hφ : Continuous fun p : ℝ × Y => φ p := hc.continuous
  let P : Set (ℝ × Y) := {p | p.1 ∈ Icc u u'} ∩ ({p | -1 ≤ φ p} ∩ j.sourceᶜ)
  have hP : IsCompact P := (isCompact_Icc.prod isCompact_univ).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le continuous_const hφ).inter j.open_source.isClosed_compl))
        fun p hp => ⟨hp.1, mem_univ _⟩
  refine ⟨{x | Ψ x ∉ Prod.snd '' P} ∩ {x | ‖x.2‖ < r},
    ((hP.image continuous_snd).isClosed.isOpen_compl.preimage hΨ).inter
      (isOpen_lt (by fun_prop) continuous_const), fun x hx => ⟨?_, hr x hx⟩,
    fun {K} hK {d n ψ} hd hφψ hψ => ?_⟩
  · rintro ⟨⟨t, y⟩, ⟨ht, hφ, hj⟩, rfl : y = Ψ x⟩
    exact hj (hjs t ⟨hu.trans_le ht.1, ht.2.trans_lt hu'⟩ x hx fun h1 =>
      (hφW _ h1).not_ge hφ).1
  have h1 (t x) (hx : ψ (t, Ψ x) < 1) : t ∈ Icc u u' ∧ ‖x.2‖ < r ∧ Ψ x ∉ Prod.snd '' P := by
    obtain ⟨h2, w, hw, h3⟩ := hψ _ hx
    obtain rfl := h.injective h3
    exact ⟨h2, hw.2, hw.1⟩
  have hφψ' (x) (hx : φ x < 1) : ψ x < 1 := (hφψ x hx).trans_lt (by norm_num)
  have hΨ' := h'.isLocalDiffeomorph
  obtain ⟨φ', hφ', hφv, hφr⟩ := exists_level (r := r) hΨ hΨ'.contMDiff.continuous h'.injective
    hΨ'.isOpenMap hφ fun t x hx => not_lt.1 fun h2 => (h1 t x (hφψ' _ h2)).2.1.not_gt hx
  obtain ⟨ψ', hψ', hψv, hψr⟩ := exists_level (r := r) hΨ hΨ'.contMDiff.continuous h'.injective
    hΨ'.isOpenMap (g := ψ) hd.continuous fun t x hx => not_lt.1 fun h2 => (h1 t x h2).2.1.not_gt hx
  have hψl (y) (hy : ψ' (i y) < 1) : ∃ w, i y = ((i y).1, Ψ' w) ∧ ψ ((i y).1, Ψ w) < 1 := by
    obtain ⟨w, hw⟩ := hψr _ hy
    have h2 : i y = ((i y).1, Ψ' w) := Prod.ext rfl hw.symm
    refine ⟨w, h2, ?_⟩
    rw [h2, hψv] at hy
    exact (min_lt_iff.1 hy).resolve_right (lt_irrefl 1)
  have hi'' := continuousOn_univ.1 (hi ▸ i.continuousOn)
  refine hasParity_between hJ hK hc hd hφψ hf hf0 (hj.trans hX.symm.isPositive) (fun x p q => ?_)
    (hGj.trans hX.symm.isCovered) (φ' := φ' ∘ i) (ψ' := ψ' ∘ i) (hφ'.comp hi'') (hψ'.comp hi'')
    (fun x hx hx' => ?_) (fun y hy hy' => ?_) (fun y hy => ?_) (fun p hp => ?_) fun p hp => ?_
  · exact congrArg (LinearIsometryEquiv.refl ℝ ℍ[ℝ]) (hU x p q)
  · obtain ⟨ht, w, hw, hwx⟩ := hψ x hx'
    have h2 : x ∈ j.source := by
      by_contra h2
      exact hw.1 ⟨x, ⟨ht, hx.le, h2⟩, hwx.symm⟩
    obtain ⟨w', hw', hjx⟩ := hjv x h2
    have h3 : j x ∈ i.target := by
      rw [hi', hjx]
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩
    have h4 : x = (x.1, Ψ w') := Prod.ext rfl hw'.symm
    refine ⟨⟨h2, h3⟩, ?_, ?_⟩
    · show φ' (i (i.symm (j x))) = min (φ x) 1
      rw [i.right_inv h3, hjx, hφv, ← h4]
    · show ψ' (i (i.symm (j x))) = min (ψ x) 1
      rw [i.right_inv h3, hjx, hψv, ← h4]
  · obtain ⟨w, hw, h2⟩ := hψl y hy'
    have h3 : -1 < φ ((i y).1, Ψ w) := by
      have h3 : -1 < φ' (i y) := hy
      rw [hw, hφv] at h3
      exact (lt_min_iff.1 h3).1
    refine ⟨((i y).1, Ψ w), h3, h2, ?_⟩
    have h4 : ((i y).1, Ψ w) ∈ j.source := by
      by_contra h4
      exact (h1 _ _ h2).2.2 ⟨_, ⟨(h1 _ _ h2).1, h3.le, h4⟩, rfl⟩
    obtain ⟨w', hw', hjx⟩ := hjv _ h4
    show i.symm (j ((i y).1, Ψ w)) = y
    rw [hjx, h.injective hw', ← hw, i.left_inv (hi.ge trivial)]
  · have hy : φ' (i y) < 1 := hy
    obtain ⟨w, hw⟩ := hφr _ hy
    have h2 : i y = ((i y).1, Ψ' w) := Prod.ext rfl hw.symm
    rw [h2, hφv] at hy
    show ψ' (i y) ≤ -1
    rw [h2, hψv]
    exact (min_le_left _ _).trans (hφψ _ ((min_lt_iff.1 hy).resolve_right (lt_irrefl 1)))
  · by_contra! h2
    obtain ⟨w, -, h3⟩ := hψl _ h2
    linarith [(h1 _ _ h3).1.1, hin p hp]
  · by_contra! h2
    obtain ⟨w, -, h3⟩ := hψl _ h2
    linarith [(h1 _ _ h3).1.2, hout p hp]

end FurtherProofs.SkeinTriangle
