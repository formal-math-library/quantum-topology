/-
Lemmas only: guards of blocks extend to small translates of one of the families.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.WaveTriple
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.BlockGuard
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.Waves
import Canon.Lemmas.FloerAnalysis.Diagram.Face
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights

/-!
# Guards with a translate

A periodic domain of two families and a small translate of one of them is one of the two families
and a combination of the chains between the family and its translate.  Each chain has both signs and
none of them reaches the points off the bands, so a guard of the two families is one of all three
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 9.1).

## Main results

* `FurtherTheory.FloerNaturality.exists_split_blockDomains`: the split of the domains.
* `FurtherTheory.FloerNaturality.HasBlockGuard.of_waves`: the guard.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave)
open FloerTheory (mem_offCurves_of_notMem)
open scoped Manifold

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {j l o : Fin N} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {v v' : ℝ × ℝ} {Q : Set D.Surface}

/-- Sums of periodic domains of pairs of three families are multi-periodic. -/
theorem isMultiPeriodicDomain_of_blockDomains (hf : Injective ![l, j, o]) {P : D.Surface → ℤ}
    (hP : P ∈ blockDomains D {j, l, o}) :
    (D.face ![l, j, o] hf (by norm_num)).IsMultiPeriodicDomain P := by
  have hmem : ∀ a ∈ ({j, l, o} : Set (Fin N)), ∃ r : Fin 3, ![l, j, o] r = a := by
    rintro a (rfl | rfl | rfl)
    exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩]
  induction hP using AddSubgroup.closure_induction with
  | mem P hP =>
    obtain ⟨a, ha, b, hb, hab, hP⟩ := hP
    obtain ⟨r, rfl⟩ := hmem a ha
    obtain ⟨r', rfl⟩ := hmem b hb
    exact (D.face ![l, j, o] hf (by norm_num)).isMultiPeriodicDomain_of_pair
      (fun h => hab (congrArg _ h)) hP
  | zero => exact fun _ => SpinAdmissible.isPeriodicDomain_zero
  | add P P' _ _ h h' => exact fun r => SpinAdmissible.isPeriodicDomain_add (h r) (h' r)
  | neg P _ h => exact h.neg

variable (hG : IsBandFamily Q G) (hv : |v.1| + |v.2| < 1)
  (hv' : |v'.1 - v.1| + |v'.2 - v.2| < 1 - (|v.1| + |v.2|)) (hne : v ≠ v')
  (hj : D.curve j = bandCurve G v) (ho : D.curve o = bandCurve G v') (hjl : j ≠ l) (hlo : l ≠ o)
  (hjo : j ≠ o)

include hG hv hv' hne hj ho hjl hlo hjo

/-- **Domains of a block with a translate** are those of the block and chains in the bands. -/
theorem exists_split_blockDomains (hw : range D.w ⊆ Q) {P : D.Surface → ℤ}
    (hP : P ∈ blockDomains D {j, l, o}) :
    ∃ (c : Fin D.d → ℤ), ∃ ψ ∈ blockDomains D {j, l},
      ContinuousOn ψ (circleSet (D.curve l) ∪ circleSet (D.curve j))ᶜ ∧
      (∀ x ∉ ⋃ a, familySet D.curve a, (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ x) → P x = ψ x) ∧
      ∀ i t z, |z| < 1 → G i (t, z) ∉ ⋃ a, familySet D.curve a →
        P (G i (t, z)) = ψ (G i (t, z)) +
          c i * graphWeight (wave v' t - wave v t) (z - wave v t) := by
  have hf : Injective ![l, j, o] := injective_three hjl.symm hjo hlo
  have hfam : ∀ r, ![D.curve l, bandCurve G v, bandCurve G v'] r = D.curve (![l, j, o] r) := by
    intro r
    fin_cases r
    exacts [rfl, hj.symm, ho.symm]
  obtain ⟨c, ψ, hψ, hout, hin⟩ := FarFloer.Signs.exists_split_waves (φ := P) hG hv hv' hne
    (D.isCurveFamily_curve l) (by
      rw [← hj, ← ho]
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨k₁, h₁⟩ := mem_iUnion.1 hx.1.1
      obtain ⟨k₂, h₂⟩ := mem_iUnion.1 hx.1.2
      obtain ⟨k₃, h₃⟩ := mem_iUnion.1 hx.2
      exact (D.no_triple_point l j o hjl.symm hjo hlo k₁ k₂ k₃).le ⟨⟨h₁, h₂⟩, h₃⟩)
    (ho ▸ D.finite_inter hlo) fun r => by
      simp only [hfam]
      exact (isMultiPeriodicDomain_of_blockDomains hf hP).isSplit r
  have hoff : ∀ {x}, x ∉ ⋃ a, familySet D.curve a →
      ∀ r, x ∉ circleSet (![D.curve l, bandCurve G v, bandCurve G v'] r) := fun hx r h =>
    hx (mem_iUnion.2 ⟨![l, j, o] r, show _ ∈ circleSet (D.curve (![l, j, o] r)) from hfam r ▸ h⟩)
  have hP0 : ∀ m, P (D.w m) = 0 := fun m =>
    ((isMultiPeriodicDomain_of_blockDomains hf hP) 0).2.1 _ (mem_range_self m)
  rw [← hj] at hψ
  refine ⟨c, ψ, AddSubgroup.subset_closure ⟨l, Or.inr rfl, j, Or.inl rfl, hjl.symm,
    isPeriodicDomain_of_isSplit hψ ?_⟩, hψ.continuousOn, fun x hx => hout x (hoff hx),
    fun i t z hz hx => hin i t z hz (hoff hx)⟩
  rintro _ ⟨m, rfl⟩
  rw [← hout _ (hoff (D.w_notMem_familySet m)) fun i q hq e =>
    hG.notMem i q hq (e ▸ hw (mem_range_self m)), hP0]

omit hj ho hjl hlo hjo in
/-- Chains between the waves take both signs at points off all circles. -/
theorem exists_between_waves (i : Fin D.d) :
    (∃ t z, |z| < 1 ∧ G i (t, z) ∉ ⋃ a, familySet D.curve a ∧
      graphWeight (wave v' t - wave v t) (z - wave v t) = 1) ∧
    ∃ t z, |z| < 1 ∧ G i (t, z) ∉ ⋃ a, familySet D.curve a ∧
      graphWeight (wave v' t - wave v t) (z - wave v t) = -1 := by
  have hv1 : |v'.1| + |v'.2| < 1 := by
    linarith [abs_sub_abs_le_abs_sub v'.1 v.1, abs_sub_abs_le_abs_sub v'.2 v.2]
  have key : ∀ {w w' : ℝ × ℝ}, |w.1| + |w.2| < 1 → |w'.1| + |w'.2| < 1 →
      (∃ t z, wave w t < z ∧ z < wave w' t) → ∃ t z, |z| < 1 ∧
        G i (t, z) ∉ ⋃ a, familySet D.curve a ∧ wave w t < z ∧ z < wave w' t := by
    rintro w w' hw hw' ⟨t, z, h₁, h₂⟩
    set O : Set (ℝ × ℝ) := {q | wave w q.1 < q.2 ∧ q.2 < wave w' q.1}
    have hO : IsOpen O := ((isOpen_lt ((Isotopy.contDiff_wave w).continuous.comp continuous_fst)
      continuous_snd).inter (isOpen_lt continuous_snd
        ((Isotopy.contDiff_wave w').continuous.comp continuous_fst)))
    have hOs : ∀ q ∈ O, |q.2| < 1 := fun q hq => abs_lt.2
      ⟨by linarith [(abs_lt.1 ((Isotopy.abs_wave_le w q.1).trans_lt hw)).1, hq.1],
        by linarith [(abs_lt.1 ((Isotopy.abs_wave_le w' q.1).trans_lt hw')).2, hq.2]⟩
    obtain ⟨_, ⟨⟨s, y⟩, hs, rfl⟩, hsa⟩ := D.dense_compl_curves.inter_open_nonempty _
      (hG.isBandSystem.isOpen_image i O hO fun q hq => ⟨mem_univ _, abs_lt.1 (hOs q hq)⟩)
      ⟨_, (t, z), ⟨h₁, h₂⟩, rfl⟩
    exact ⟨s, y, hOs _ hs, hsa, hs.1, hs.2⟩
  obtain ⟨⟨t, z, h₁, h₂, -⟩, t', z', h₁', h₂', -⟩ :=
    FarFloer.Signs.exists_between_waves_of_margin hG hv hv1 hne
      (D.isCurveFamily_curve ⟨0, two_pos.trans_le D.two_le⟩) one_pos (empty_subset _) i
  obtain ⟨s, y, hy, hoff, h₃, h₄⟩ := key hv hv1 ⟨t, z, h₁, h₂⟩
  obtain ⟨s', y', hy', hoff', h₃', h₄'⟩ := key hv1 hv ⟨t', z', h₁', h₂'⟩
  refine ⟨⟨s, y, hy, hoff, ?_⟩, s', y', hy', hoff', ?_⟩
  · rw [graphWeight, if_pos (by linarith), if_neg (by linarith), sub_zero]
  · rw [graphWeight, if_neg (by linarith), if_pos (by linarith), zero_sub]

/-- **A guard of a block is one with a small translate**, when points off the bands see all regions
of the other families. -/
theorem HasBlockGuard.of_waves (hw : range D.w ⊆ Q) {p q : Fin N} (hp : p ≠ o) (hq : q ≠ o)
    {S : Set (D.Generator p q)} {W : Set D.Surface} (hS : HasBlockGuard D {j, l} W S) (hWQ : W ⊆ Q)
    (hW : ∀ x ∈ W, x ∉ ⋃ a, familySet D.curve a)
    (hQ : ∀ x ∉ ⋃ a ∈ {a | a ≠ o}, familySet D.curve a, ∃ y ∈ Q,
      y ∈ connectedComponentIn (⋃ a ∈ {a | a ≠ o}, familySet D.curve a)ᶜ x) :
    HasBlockGuard D {j, l, o} W S := by
  intro x hx φ m g P hP hμ hg hgW hle
  obtain ⟨c, ψ, hψ, hψc, hout, hin⟩ :=
    exists_split_blockDomains hG hv hv' hne hj ho hjl hlo hjo hw hP
  have hv1 : |v'.1| + |v'.2| < 1 := by
    linarith [abs_sub_abs_le_abs_sub v'.1 v.1, abs_sub_abs_le_abs_sub v'.2 v.2]
  have hband : ∀ y ∈ Q, ∀ i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ y := fun y hy i r hr e =>
    hG.notMem i r hr (e ▸ hy)
  have key := hS x hx φ m g ψ hψ hμ hg
    (fun y hy => by rw [← hout y (hW y hy) (hband y (hWQ hy)), hgW y hy]) fun r hr => by
    have hr' : r ∉ ⋃ a ∈ {a | a ≠ o}, familySet D.curve a := fun h =>
      hr (iUnion₂_subset_iUnion _ _ h)
    obtain ⟨y, hyQ, hy⟩ := hQ r hr'
    have hsub := connectedComponentIn_subset (⋃ a ∈ {a | a ≠ o}, familySet D.curve a)ᶜ r
    have hold : ∀ a ≠ o, ∀ z ∈ connectedComponentIn (⋃ a ∈ {a | a ≠ o}, familySet D.curve a)ᶜ r,
        z ∉ circleSet (D.curve a) := fun a ha z hz h => hsub hz (mem_iUnion₂.2 ⟨a, ha, h⟩)
    have hyoff : y ∉ ⋃ a, familySet D.curve a := fun h => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 h
      rcases eq_or_ne a o with rfl | hao
      · obtain ⟨k, hk⟩ := mem_iUnion.1 ha
        rw [ho, hG.range_bandCurve] at hk
        obtain ⟨t, rfl⟩ := hk
        exact hband _ hyQ k (t, _) ((Isotopy.abs_wave_le _ t).trans_lt hv1) rfl
      · exact hold a hao y hy ha
    have e₁ : ψ y = ψ r := eq_of_continuousOn_of_isPreconnected hψc
      isPreconnected_connectedComponentIn (fun z hz h => h.elim (hold l hlo z hz)
        (hold j hjo z hz)) hy (mem_connectedComponentIn hr')
    have hoff : ∀ z ∈ connectedComponentIn (⋃ a ∈ {a | a ≠ o}, familySet D.curve a)ᶜ r,
        z ∈ offCurves (range ∘ D.curve p) (range ∘ D.curve q) := fun z hz =>
      mem_offCurves_of_notMem (fun k h => hold p hp z hz (mem_iUnion.2 ⟨k, h⟩))
        fun k h => hold q hq z hz (mem_iUnion.2 ⟨k, h⟩)
    have e₂ : g y = g r := hg.eq_of_mem_connectedComponentIn
      (D.isCurveFamily_curve p).isClosed_range (D.isCurveFamily_curve q).isClosed_range (hoff r (mem_connectedComponentIn hr'))
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hr') hoff hy)
    have := hle y hyoff
    rwa [hout y hyoff (hband y hyQ), e₁, e₂] at this
  have hc : ∀ i, c i = 0 := fun i => by
    obtain ⟨⟨t, z, hz, h₁, h₂⟩, t', z', hz', h₁', h₂'⟩ := exists_between_waves hG hv hv' hne i
    have a₁ := hle _ h₁
    have a₂ := hle _ h₁'
    have b₁ := key _ h₁
    have b₂ := key _ h₁'
    rw [hin i t z hz h₁, h₂] at a₁
    rw [hin i t' z' hz' h₁', h₂'] at a₂
    linarith
  intro r hr
  by_cases hb : ∃ i, ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G i q = r
  · obtain ⟨i, ⟨t, z⟩, hz, rfl⟩ := hb
    rw [hin i t z hz hr, hc, zero_mul, add_zero, key _ hr]
  · push Not at hb
    rw [hout r hr hb, key r hr]

end FurtherTheory.FloerNaturality

end
