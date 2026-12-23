/-
Automorphisms of the bundle over the complement of two tubes which have given slices round the
tubes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.RingParts
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.TubeRotor
import Canon.Lemmas.FurtherProofs.Orbifold.Join.RingCollar
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.DualParts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Generators

/-!
# Automorphisms round two tubes

The cylinder over `Y` is cut along two tubes round copies of a surface `S`.  The slices round them
are `S × S¹`.  Their automorphisms which are inner off `S × {i, -i}` are slices of automorphisms of
the bundle over the complement of the tubes, up to gauge transformations.  Indeed they are generated
by the automorphisms which are dual to `S × {i}` and `S × {-i}`, and these are slices of full turns
across one half of a tube.

## Main result

* `FurtherProofs.Orbifold.Join.exists_symmetry_tubes`
-/

open scoped Manifold Quaternion
open Set Real

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SliceType

/-- A connected three-orbifold has no more than one slice. -/
private theorem IsDivision.subsingleton {𝒮 : Type*} [SliceType 𝒮] {Y : Type} [TopologicalSpace Y]
    [PreconnectedSpace Y] [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3}
    {F : QuaternionBundle T} {ι : Type} {N : ι → 𝒮} [∀ i, Nonempty (datum (N i)).Slice]
    {y : ∀ i, (datum (N i)).Slice → Y} {m : ∀ i, (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : IsDivision N F y m) : Subsingleton ι := by
  refine ⟨fun i j => by_contra fun hij => ?_⟩
  have h1 (k l : ι) (x x') (hx : y k x = y l x') : k = l :=
    congrArg Sigma.fst (@h.bijective.1 ⟨k, x⟩ ⟨l, x'⟩ hx)
  obtain ⟨z, -, ⟨x, hx⟩, h2⟩ := isPreconnected_univ (range (y i)) (⋃ k : {k // k ≠ i}, range (y k))
    (h.isOpen_range i) (isOpen_iUnion fun k => h.isOpen_range k) (fun z _ => by
      obtain ⟨⟨k, x⟩, rfl⟩ := h.bijective.2 z
      by_cases hk : k = i
      · subst hk
        exact .inl ⟨x, rfl⟩
      · exact .inr (mem_iUnion.2 ⟨⟨k, hk⟩, x, rfl⟩))
    ((range_nonempty (y i)).imp fun z hz => ⟨trivial, hz⟩)
    ((range_nonempty (y j)).imp fun z hz => ⟨trivial, mem_iUnion.2 ⟨⟨j, Ne.symm hij⟩, hz⟩⟩)
  obtain ⟨⟨k, hk⟩, x', hx'⟩ := mem_iUnion.1 h2
  exact hk (h1 _ _ x' x (hx'.trans hx.symm))

namespace Join

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {S Y : Type}
  [TopologicalSpace S] [CompactSpace S] [OrbifoldSpace J S] [TopologicalSpace Y] [T2Space Y]
  [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3} {TS : MetricFrame J S 2}
  {G : QuaternionBundle TS} {F : QuaternionBundle T} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {ι : Type} {N : ι → FloerSlice} {y : ∀ j, (N j).Space → Y}
  {m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {ξ : S → ℍ[ℝ]} {b : ℝ}

/-- **Full turns across one half of a tube**: round this tube they are dual to one of the two copies
of the surface, and round the other tube they are trivial. -/
private theorem exists_tubeSymmetry [T2Space S] [OrbifoldSpace (𝓡 3) (S × Circle)]
    {T' : MetricFrame (𝓡 3) (S × Circle) 3} {F' : QuaternionBundle T'}
    {z : Bool → OpenPartialHomeomorph (ℝ × S) (S × Circle)} {θ : Type} {K : θ → FloerSlice}
    {k : ∀ e, (K e).Space → S × Circle} {n : ∀ e, (K e).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {o : θ → Bool}
    (hu : IsPair u) (huF : ∀ o, G.cylinder.AgreesAlong F.toMetricBundle (u o))
    (hy : IsDivision N F y m) (hξ : G.IsSmooth ξ) (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0)
    {L : Bordism (Sum.elim N noSlice) (Sum.elim N K)} {a V}
    (hL : L.IsPart F.cylinder {x | ∀ o p, tube (u o) p = x → exp π < ‖toPlane p‖}
      (Sum.rec (fun j p => (p.1 - b, y j p.2)) fun e => e.elim)
      (Sum.rec (fun j p => (p.1 + b, y j p.2))
        fun e p => tube (u (o e)) (halfPolar false (k e) (-(1 + p.1)⁻¹, p.2)))
      (Sum.rec (fun j p => m j p.2) fun e => e.elim)
      (Sum.rec (fun j p => m j p.2) fun e p => n e p.2) a V)
    {SL : ∀ e, (Sum.elim N noSlice e).Symmetry} {SL' : ∀ e, (Sum.elim N K e).Symmetry}
    (hS : ∀ j, (SL (.inl j)).group = (N j).bundle.innerOver {x | ∀ o s, u o (0, s) ≠ y j x})
    (hS' : ∀ j, (SL' (.inl j)).group = (N j).bundle.innerOver {x | ∀ o s, u o (0, s) ≠ y j x})
    (hK : ∀ e, (SL' (.inr e)).group = (K e).bundle.innerOver {x | ∀ σ s, z σ (0, s) ≠ k e x})
    (ho : Function.Injective o) (hz : ∀ σ, (z σ).source = univ)
    (hzF : ∀ σ, G.cylinder.AgreesAlong F'.toMetricBundle (z σ))
    (hz' : ∀ σ p, z σ p = (p.2, Circle.exp ((bif σ then π / 2 else -(π / 2)) - arctan p.1)))
    (hk : ∀ e x, (K e).bundle.IsCoveredAt F'.toMetricBundle (k e) (n e) x)
    (hn : ∀ e x p q, n e x (p * q) = n e x p * n e x q) (e : θ) (σ : Bool) :
    ∃ U ∈ L.symmetries SL SL', (∀ t > 1, ∀ (x : (K e).Space) q,
      n e x (U (L.outgoing (.inr e) (t, x)) q) =
        collarRotor (z σ) ξ (k e x) * n e x q * (collarRotor (z σ) ξ (k e x))⁻¹) ∧
      ∀ e' ≠ e, ∀ t > 1, (fun x : (K e').Space => U (L.outgoing (.inr e') (t, x))) = 1 := by
  have ha (x : L.Space) (s : S) : (0, u (o e) (0, s)) ≠ a x := fun h => by
    have h2 := hL.target_eq.le (a.map_source (hL.source_eq.ge (mem_univ x))) (o e) (0, 0, s) h
    have h3 : toPlane ((0, 0, s) : ℝ × ℝ × S) = 0 := rfl
    rw [h3, norm_zero] at h2
    exact (exp_pos π).not_gt h2
  obtain ⟨U, c, hU, hUr⟩ := QuaternionBundle.exists_isBundleMap_conj_of_sign (Q' := L.bundle)
    (Q := F.cylinder) (r := tubeRotor (u (o e)) σ ξ)
    (fun x => ⟨a, hL.source_eq.ge (mem_univ x), .rfl, hL.isPositive, hL.isCovered⟩) hL.map_mul
    (fun x => eventually_tubeRotor (hu.source_eq _) (huF _) hξ σ (ha x)) (norm_tubeRotor h1)
  have hU : U ∈ L.bundle.automorphisms := ⟨c, hU⟩
  have hreal {Q : Type} {f : Q → L.Space} (hf : ∀ x, tubeRotor (u (o e)) σ ξ (a (f x)) = 1) :
      (fun x => U (f x)) = 1 := by
    refine funext fun x => LinearIsometryEquiv.ext fun q => (V (f x)).injective ?_
    rw [hUr, hf]
    simp
  -- the ends over the three-orbifold
  have hN {j : ι} {f : OpenPartialHomeomorph (ℝ × (N j).Space) L.Space}
      (hf : (N j).bundle.cylinder.AgreesAlong L.bundle.toMetricBundle f) {t τ : ℝ}
      (ht : ∀ x, (t, x) ∈ f.source) (hfa : ∀ x, a (f (t, x)) = (τ, y j x))
      (hV : ∀ w ∈ (regular : Set (Cover (𝓡 3) (N j).Space)), V (f (t, proj w)) = m j (proj w)) :
      (fun x => U (f (t, x))) ∈ (N j).bundle.innerOver {x | ∀ o s, u o (0, s) ≠ y j x} := by
    have hB := QuaternionBundle.slice_mem_automorphisms hf.isCovered ht hU
    by_cases h : 0 < bif σ then τ else -τ
    · obtain ⟨v, hvs, hv, hv0, hvr⟩ := exists_collarRotor_eq (hu.source_eq (o e)) (huF _) h
      refine QuaternionBundle.innerOver_anti (fun x hx s => hv0 s ▸ hx (o e) s)
        (mem_innerOver_of_collarRotor hvs hv (ξ := bif σ then -ξ else ξ) ?_ ?_ (hy.isCoveredAt j)
          (hy.map_mul j) hB fun w hw q => ?_).1
      · cases σ
        exacts [hξ, hξ.neg]
      · cases σ
        exacts [h1, fun s => by simpa using h1 s]
      · rw [← hV w hw, hUr, hfa]
        obtain h2 | h2 := hvr ξ (y j (proj w)) <;> simp [h2]
    · rw [hreal fun x => hfa x ▸ if_neg fun h2 => h h2.2]
      exact one_mem _
  -- the ends round the tubes
  have hKa {e' : θ} {t : ℝ} (ht : 1 < t) (x : (K e').Space) : a (L.outgoing (.inr e') (t, x)) =
      tube (u (o e')) (halfPolar false (k e') (-(1 + t)⁻¹, x)) := hL.outgoing (.inr e') (t, x) ht
  have hKe {t : ℝ} (ht : 1 < t) := mem_innerOver_of_collarRotor (F := (K e).bundle)
    (U := fun x => U (L.outgoing (.inr e) (t, x))) (hz σ) (hzF σ) hξ h1 (hk e) (hn e)
    (QuaternionBundle.slice_mem_automorphisms (L.agreesAlong_outgoing (.inr e)).isCovered
      (fun x => (L.source_outgoing _).ge (show 0 < t from one_pos.trans ht)) hU) fun w hw q => by
      have h2 : V (L.outgoing (.inr e) (t, (proj w : (K e).Space))) = n e (proj w) :=
        hL.eqOn_outgoing (.inr e) (t, w) ⟨trivial, hw⟩ ht
      rw [← h2, hUr, hKa ht, tubeRotor_halfPolar (hu.source_eq _) (hz σ) (hz' σ)]
  have hK' {e' : θ} (he : e' ≠ e) {t : ℝ} (ht : 1 < t) :
      (fun x : (K e').Space => U (L.outgoing (.inr e') (t, x))) = 1 := hreal fun x => by
    rw [hKa ht]
    refine if_neg fun h2 => he (ho ?_)
    obtain ⟨q, -, h3⟩ := (u (o e)).image_source_eq_target ▸ h2.1
    exact (hu.apply_eq_iff.1 h3).1.symm
  refine ⟨U, ⟨hU, Sum.rec (fun j => ⟨1, fun t ht => ?_⟩) fun e => e.elim,
    Sum.rec (fun j => ⟨1, fun t ht => ?_⟩) fun e' => ⟨1, fun t ht => ?_⟩⟩, fun t ht => (hKe ht).2,
      fun e' he t ht => hK' he ht⟩
  · rw [hS]
    exact hN (τ := t - b) (L.agreesAlong_incoming (.inl j)) (fun x => (L.source_incoming _).ge
      (show t < 0 from ht.trans (by norm_num))) (fun x => hL.incoming (.inl j) (t, x) ht)
        fun w hw => hL.eqOn_incoming (.inl j) (t, w) ⟨trivial, hw⟩ ht
  · rw [hS']
    exact hN (τ := t + b) (L.agreesAlong_outgoing (.inl j)) (fun x => (L.source_outgoing _).ge
      (show 0 < t from one_pos.trans ht)) (fun x => hL.outgoing (.inl j) (t, x) ht)
        fun w hw => hL.eqOn_outgoing (.inl j) (t, w) ⟨trivial, hw⟩ ht
  · rw [hK]
    by_cases he : e' = e
    · subst he
      exact QuaternionBundle.innerOver_anti
        (fun x (hx : ∀ σ s, z σ (0, s) ≠ k e' x) s => hx σ s) (hKe ht).1
    · show (fun x : (K e').Space => U (L.outgoing (.inr e') (t, x))) ∈ _
      rw [hK' he ht]
      exact one_mem _

variable [ConnectedSpace S] {η : Type} [Finite η] {K : η → FloerSlice}
  {k : ∀ j, (K j).Space → S × Circle} {n : ∀ j, (K j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The automorphisms of the slices round two tubes** are slices of automorphisms of the bundle
over the complement of the tubes, up to gauge transformations. -/
theorem exists_symmetry_tubes (hu : IsPair u)
    (huF : ∀ o, G.cylinder.AgreesAlong F.toMetricBundle (u o)) (hy : IsDivision N F y m)
    (hk : IsRing K G k n) (hξ : G.IsSmooth ξ) (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0)
    {L : Bordism (Sum.elim N noSlice) (Sum.elim N (Sum.elim K K))} {a V}
    (hL : L.IsPart F.cylinder {x | ∀ o p, tube (u o) p = x → exp π < ‖toPlane p‖}
      (Sum.rec (fun j p => (p.1 - b, y j p.2)) fun e => e.elim)
      (Sum.rec (fun j p => (p.1 + b, y j p.2))
        (Sum.rec (fun j p => tube (u false) (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2)))
          fun j p => tube (u true) (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2))))
      (Sum.rec (fun j p => m j p.2) fun e => e.elim)
      (Sum.rec (fun j p => m j p.2) (Sum.rec (fun j p => n j p.2) fun j p => n j p.2)) a V)
    {SL : ∀ e, (Sum.elim N noSlice e).Symmetry}
    {SL' : ∀ e, (Sum.elim N (Sum.elim K K) e).Symmetry}
    (hS : ∀ j, (SL (.inl j)).group = (N j).bundle.innerOver {x | ∀ o s, u o (0, s) ≠ y j x})
    (hS' : ∀ j, (SL' (.inl j)).group = (N j).bundle.innerOver {x | ∀ o s, u o (0, s) ≠ y j x})
    (hK : ∀ j, (SL' (.inr (.inl j))).group =
      (K j).bundle.innerOver {x | ((k j x).2 : ℂ).re ≠ 0})
    (hK' : ∀ j, (SL' (.inr (.inr j))).group =
      (K j).bundle.innerOver {x | ((k j x).2 : ℂ).re ≠ 0})
    {w : ∀ e, (Sum.elim K K e).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hw : ∀ e, w e ∈ (SL' (.inr e)).group) :
    ∃ U ∈ L.symmetries SL SL', ∀ e, ∃ q, ∀ t > q,
      (fun x : (Sum.elim K K e).Space => U (L.outgoing (.inr e) (t, x))) * (w e)⁻¹ ∈
        (Sum.elim K K e).bundle.innerAutomorphisms := by
  have : T2Space S := .of_injective_continuous (f := fun s => u false (0, s))
    (fun s s' h => (Prod.ext_iff.1 (hu.apply_eq_iff.1 h).2).2)
    ((u false).continuousOn.comp_continuous (by fun_prop) fun s => hu.mem_source _ _)
  obtain ⟨_, T', F', hF⟩ := exists_ring TS.finrank_eq G
  obtain ⟨z, hz, hzF, hz', hz0⟩ := exists_ringPair hF
  have hkF := hk.isDivision hF
  have (j : η) : Nonempty (datum (K j)).Slice := (K j).connectedSpace.toNonempty
  have := hkF.subsingleton
  choose D hD using fun σ p => exists_forall_eq_mul_mul_inv (norm_collarRotor (w := z σ) h1 p)
  let k' : ∀ e, (Sum.elim K K e).Space → S × Circle := Sum.rec k k
  let n' : ∀ e, (Sum.elim K K e).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := Sum.rec n n
  have hK : ∀ e, (SL' (.inr e)).group =
      (Sum.elim K K e).bundle.innerOver {x | ∀ σ s, z σ (0, s) ≠ k' e x} := by
    simp only [hz0]
    exact Sum.rec hK hK'
  refine Bordism.exists_symmetry_of_le (A := fun e => {g | ∃ σ, ∀ x q,
    n' e x (g x q) = D σ (k' e x) (n' e x q)}) (fun e => ?_) (fun e g ⟨σ, hg⟩ => ?_) hw
  · have h2 (j) := hkF.innerOver_le hz.source_eq (fun
      | false, false, h => absurd rfl h
      | false, true, _ => hz.disjoint
      | true, false, _ => hz.disjoint.symm
      | true, true, h => absurd rfl h) hzF (fun σ =>
        isDualTo_of_eq_collarRotor (hz.source_eq σ) (hzF σ) hξ h1 (hD σ)) j
    rw [hK]
    exact Sum.rec h2 h2 e
  · obtain ⟨U, hU, h2, h3⟩ := exists_tubeSymmetry (θ := η ⊕ η) (K := Sum.elim K K)
      (o := Sum.isRight) (k := k') (n := n') hu huF hy hξ h1 (hL.congr rfl (fun _ _ _ => rfl)
        (Sum.rec (fun _ _ _ => rfl) (Sum.rec (fun _ _ _ => rfl) fun _ _ _ => rfl)) (fun _ _ => rfl)
          (Sum.rec (fun _ _ => rfl) (Sum.rec (fun _ _ => rfl) fun _ _ => rfl))) hS hS' hK (fun
            | .inl i, .inl j, _ => congrArg _ (Subsingleton.elim i j)
            | .inr i, .inr j, _ => congrArg _ (Subsingleton.elim i j)) hz.source_eq hzF hz'
      (Sum.rec hkF.isCoveredAt hkF.isCoveredAt) (Sum.rec hkF.map_mul hkF.map_mul) e σ
    refine ⟨U, hU, 2, two_pos, ?_, fun e' he => ?_⟩
    · have h4 : (fun x : (Sum.elim K K e).Space => U (L.outgoing (.inr e) (2, x))) = g :=
        funext fun x => LinearIsometryEquiv.ext fun q => (n' e x).injective
          ((h2 2 one_lt_two x q).trans ((hD σ _ _).symm.trans (hg x q).symm))
      rw [h4, mul_inv_cancel]
      exact one_mem _
    · rw [h3 e' he 2 one_lt_two]
      exact one_mem _

end Join

end FurtherProofs.Orbifold
