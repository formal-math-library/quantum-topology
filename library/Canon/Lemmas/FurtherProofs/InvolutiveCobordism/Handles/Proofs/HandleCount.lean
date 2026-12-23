/-
The numbers of one- and two-handles of a bordism.
-/
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.Handles.BandSelection
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.AdaptedBand
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Proofs.LowBand

/-!
# One- and two-handles by Betti numbers

Over a field, a handle of index one or two changes the alternating sum of the dimensions of the
homology of degree zero, one and two by one, with the sign of its index.  So the homology of a
bordism with such handles and of its incoming end tells the difference of their numbers.

## Main definitions

* `FurtherProofs.InvolutiveCobordism.lowEuler K A`: the alternating sum.

## Main results

* `FurtherProofs.InvolutiveCobordism.lowEuler_bandBelow`: the critical points of a band.
* `FurtherProofs.InvolutiveCobordism.lowEuler_carrier`: the handles of a bordism.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Canon
open CategoryTheory AlgebraicTopology

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

variable (K : Type) [Field K]

/-- The alternating sum of the dimensions of the homology of degree zero, one and two. -/
def lowEuler (A : Type) [TopologicalSpace A] : ℤ :=
  Module.finrank K ((singularChainComplexB K A).homology 0) -
    Module.finrank K ((singularChainComplexB K A).homology 1) +
      Module.finrank K ((singularChainComplexB K A).homology 2)

variable {X : Type} [TopologicalSpace X]

/-- **One tube.**  A tube of index one lowers the alternating sum by one, a tube of index two
raises it by one. -/
theorem lowEuler_of_tube {F : Type} [TopologicalSpace F] [ContractibleSpace F] {n : ℕ} (hn : n ≤ 1)
    {A A' : Set X} (h : A ⊆ A') (hA : IsOpen A) (e : C((Fin (n + 1) → ℝ) × F, X))
    (he : Topology.IsOpenEmbedding e) (hsub : range e ⊆ A') (hmem : ∀ p, e p ∈ A ↔ p.1 ≠ 0)
    (hdiff : A' \ A ⊆ range e)
    (hfin : ∀ k ≤ 2, Module.Finite K ((singularChainComplexB K A).homology k)) :
    (∀ k ≤ 2, Module.Finite K ((singularChainComplexB K A').homology k)) ∧
      lowEuler K A' = lowEuler K A - (-1) ^ n := by
  have hdisj : Pairwise (Disjoint on fun _ : Unit => range e) := fun _ _ hij =>
    (hij (Subsingleton.elim _ _)).elim
  have hd : A' \ A ⊆ ⋃ _ : Unit, range e := fun x hx => mem_iUnion.2 ⟨(), hdiff hx⟩
  have hz : ∀ k, k ≠ n + 1 → Subsingleton (relativeHomology K A' A h k) := fun k hk =>
    ModuleCat.subsingleton_of_isZero (relativeHomology.isZero_tubes K h (fun _ : Unit => e) hA
      (fun _ => he) (fun _ => hsub) (fun _ => hmem) hdisj hd hk)
  obtain ⟨g, hg⟩ := relativeHomology.exists_generator_tube K e he
  obtain ⟨b, -⟩ := relativeHomology.exists_basis_tubes K h (fun _ : Unit => e) hA (fun _ => he)
    (fun _ => hsub) (fun _ => hmem) hdisj hd (fun _ => g) fun _ => hg
  have hR : Module.finrank K (relativeHomology K A' A h (n + 1)) = 1 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_unit]
  have : Module.Finite K (relativeHomology K A' A h (n + 1)) := .of_basis b
  let α := fun k => (inclusionHomologyMap K A' A h k).hom
  let β := (relativeHomology.fromAbsolute K A' A h (n + 1)).hom
  let d := (relativeHomology.boundary K A' A h n).hom
  have hsurj : ∀ k, k ≠ n + 1 → Surjective (α k) := fun k hk x => by
    have := hz k hk
    exact (relativeHomology.fromAbsolute_eq_zero_iff K A' A h k x).1 (Subsingleton.elim _ _)
  have hinj : ∀ k, k ≠ n → Injective (α k) := fun k hk => by
    have := hz (k + 1) (by omega)
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨z, rfl⟩ := (relativeHomology.inclusionHomologyMap_eq_zero_iff K A' A h k y).1 hy
    rw [Subsingleton.elim z 0, map_zero]
  have hβ : LinearMap.ker β = LinearMap.range (α (n + 1)) := Submodule.ext fun x =>
    relativeHomology.fromAbsolute_eq_zero_iff K A' A h (n + 1) x
  have hdk : LinearMap.ker d = LinearMap.range β := Submodule.ext fun x =>
    relativeHomology.boundary_eq_zero_iff K A' A h n x
  have hα : LinearMap.ker (α n) = LinearMap.range d := Submodule.ext fun x =>
    relativeHomology.inclusionHomologyMap_eq_zero_iff K A' A h n x
  have hfin' : ∀ k ≤ 2, Module.Finite K ((singularChainComplexB K A').homology k) := fun k hk2 => by
    have := hfin k hk2
    by_cases hk : k = n + 1
    · subst hk
      exact ⟨Submodule.fg_of_fg_map_of_fg_inf_ker β (IsNoetherian.noetherian _)
        (by rw [top_inf_eq, hβ]; exact Module.Finite.iff_fg.1 inferInstance)⟩
    · exact .of_surjective (α k) (hsurj k hk)
  refine ⟨hfin', ?_⟩
  have := hfin n (by omega)
  have := hfin' (n + 1) (by omega)
  have e₁ := β.finrank_range_add_finrank_ker
  have e₂ := d.finrank_range_add_finrank_ker
  have e₃ := (α n).finrank_range_add_finrank_ker
  rw [hβ, LinearMap.finrank_range_of_inj (hinj (n + 1) (by omega))] at e₁
  rw [hdk, hR] at e₂
  rw [hα, LinearMap.range_eq_top.2 (hsurj n (by omega)), finrank_top] at e₃
  have e₄ : ∀ k, k ≠ n → k ≠ n + 1 → Module.finrank K ((singularChainComplexB K A).homology k) =
      Module.finrank K ((singularChainComplexB K A').homology k) := fun k h₁ h₂ =>
    (LinearEquiv.ofBijective (α k) ⟨hinj k h₁, hsurj k h₂⟩).finrank_eq
  have key : ∀ r r' : ℕ → ℕ, r' (n + 1) + r n = r (n + 1) + r' n + 1 →
      (∀ k, k ≠ n → k ≠ n + 1 → r k = r' k) →
        (r' 0 : ℤ) - r' 1 + r' 2 = r 0 - r 1 + r 2 - (-1) ^ n := fun r r' h₁ h₂ => by
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · have := h₂ 2 (by omega) (by omega)
      rw [zero_add] at h₁
      omega
    · have := h₂ 0 (by omega) (by omega)
      rw [one_add_one_eq_two] at h₁
      omega
  exact key (fun k => Module.finrank K ((singularChainComplexB K A).homology k))
    (fun k => Module.finrank K ((singularChainComplexB K A').homology k)) (by omega) e₄

/-- Homotopy equivalent spaces have the same homology over a field. -/
theorem nonempty_homology_equiv {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : ContinuousMap.HomotopyEquiv A B) (k : ℕ) :
    Nonempty ((singularChainComplexB K A).homology k ≃ₗ[K]
      (singularChainComplexB K B).homology k) := by
  have := quasiIso_singularChainMap_of_homotopyEquiv K e.toFun e fun _ => rfl
  exact ⟨(asIso (HomologicalComplex.homologyMap (singularChainMap K e.toFun) k)).toLinearEquiv⟩

/-- Spaces with homology of the same dimensions have the same alternating sum. -/
theorem lowEuler_congr {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (h : ∀ k, Module.finrank K ((singularChainComplexB K A).homology k) =
      Module.finrank K ((singularChainComplexB K B).homology k)) : lowEuler K A = lowEuler K B := by
  rw [lowEuler, lowEuler, h 0, h 1, h 2]

/-- Homotopy equivalent spaces have the same alternating sum. -/
theorem lowEuler_eq_of_homotopyEquiv {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : ContinuousMap.HomotopyEquiv A B) : lowEuler K A = lowEuler K B :=
  lowEuler_congr K fun k => (nonempty_homology_equiv K e k).some.finrank_eq

/-- Homology and cohomology over a field have the same dimension. -/
theorem finrank_homology (A : Type) [TopologicalSpace A] (k : ℕ) :
    Module.finrank K ((singularChainComplexB K A).homology k) =
      Module.finrank K (singularCohomologyB K A K k) :=
  Subspace.dual_finrank_eq.symm.trans (LinearEquiv.ofBijective _
    (singularCohomologyB.kronecker_bijective_of_field K A K k)).finrank_eq.symm

variable {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X] [T2Space X]
  [CompactSpace X] {g : X → ℝ} {O : Set X} {b c : ℝ} {V : X → EuclideanSpace ℝ (Fin n)}
  {φ : ℝ → X → X}

open FloerAnalysis in
/-- **Critical values of index one and two** change the alternating sum of the part of a band below
them by as many units as there are, with the signs of their indices. -/
theorem lowEuler_bandBelow (hband : HandleCalculus.IsHeightBand n g O b c)
    (hg : IsMorseFunction (𝓡 n) g) (hG : IsGradientLike g V) (hF : IsFlowOf φ V) {s s' : ℝ}
    (hbs : b < s) (hss' : s ≤ s') (hinj : InjOn g ({z | IsCriticalPoint (𝓡 n) g z} ∩ O))
    (hreg : ∀ q ∈ O, IsCriticalPoint (𝓡 n) g q → g q ≠ s ∧ g q ≠ s') (ι : X → ℕ)
    (hι : ∀ q ∈ O, IsCriticalPoint (𝓡 n) g q → g q ∈ Ioo s s' →
      ι q ∈ ({1, 2} : Set ℕ) ∧ HasMorseIndex n g q (ι q))
    (hfin : ∀ k ≤ 2, Module.Finite K ((singularChainComplexB K (bandBelow φ g O s)).homology k)) :
    (∀ k ≤ 2, Module.Finite K ((singularChainComplexB K (bandBelow φ g O s')).homology k)) ∧
      lowEuler K (bandBelow φ g O s') = lowEuler K (bandBelow φ g O s) +
        ∑ᶠ q ∈ {q | IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ g q ∈ Ioo s s'}, (-1) ^ ι q := by
  classical
  have hcr : {q | IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ g q ∈ Ioo s s'}.Finite :=
    hg.finite_setOf_isCriticalPoint.subset fun q hq => hq.1
  induction hN : hcr.toFinset.card using Nat.strong_induction_on generalizing s' with
  | _ N ih =>
  by_cases hne : ∃ q, IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ g q ∈ Ioo s s'
  swap
  · have e : bandBelow φ g O s' = bandBelow φ g O s := by
      refine subset_antisymm ?_ (bandBelow_mono hss')
      rw [bandBelow_eq hband hg hG hF (hbs.trans_le hss'), bandBelow_eq hband hg hG hF hbs]
      rintro x ⟨hx, hav⟩
      refine ⟨hx, fun q hq hl => hav q ⟨hq.1, hq.2.1, not_lt.1 fun hlt => hne ?_⟩ hl⟩
      exact ⟨q, hq.2.1, hq.1, hq.2.2.lt_of_ne (hreg q hq.1 hq.2.1).1.symm, hlt⟩
    rw [e, show {q | IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ g q ∈ Ioo s s'} = ∅ from
      eq_empty_iff_forall_notMem.2 fun q hq => hne ⟨q, hq⟩, finsum_mem_empty, add_zero]
    exact ⟨hfin, rfl⟩
  obtain ⟨p, hp, hmax⟩ := hcr.toFinset.exists_max_image g
    (by obtain ⟨q, hq⟩ := hne; exact ⟨q, hcr.mem_toFinset.2 hq⟩)
  obtain ⟨hpc, hpO, hps, hps'⟩ := hcr.mem_toFinset.1 hp
  -- a level between the highest value and the others
  obtain ⟨m, hsm, hmp, hbetween⟩ : ∃ m, s < m ∧ m < g p ∧
      ∀ q ∈ O, IsCriticalPoint (𝓡 n) g q → g q ∈ Icc m (g p) → q = p := by
    have h0 : ∀ᶠ m in 𝓝[<] g p, m < g p := self_mem_nhdsWithin
    have h1 : ∀ᶠ m in 𝓝[<] g p, s < m := nhdsWithin_le_nhds (eventually_gt_nhds hps)
    have h2 : ∀ᶠ m in 𝓝[<] g p, ∀ q ∈ {q | IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ g q < g p},
        g q < m :=
      (hg.finite_setOf_isCriticalPoint.subset fun q hq => hq.1).eventually_all.2
        fun q hq => nhdsWithin_le_nhds (eventually_gt_nhds hq.2.2)
    obtain ⟨m, hm0, hm1, hm2⟩ := (h0.and (h1.and h2)).exists
    refine ⟨m, hm1, hm0, fun q hqO hqc hq => by_contra fun hqp => ?_⟩
    exact (hm2 q ⟨hqc, hqO, hq.2.lt_of_ne fun e => hqp (hinj ⟨hqc, hqO⟩ ⟨hpc, hpO⟩ e)⟩).not_ge
      hq.1
  have hregm : ∀ q ∈ O, IsCriticalPoint (𝓡 n) g q → g q ≠ m := fun q hqO hqc e =>
    hmp.ne (e.symm.trans (congrArg g (hbetween q hqO hqc ⟨e.ge, e.le.trans hmp.le⟩)))
  have hins : {q | IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ g q ∈ Ioo s s'} =
      insert p {q | IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ g q ∈ Ioo s m} := by
    ext q
    constructor
    · intro hq
      by_cases hqm : g q < m
      · exact Or.inr ⟨hq.1, hq.2.1, hq.2.2.1, hqm⟩
      · exact Or.inl (hbetween q hq.2.1 hq.1 ⟨not_lt.1 hqm, hmax q (hcr.mem_toFinset.2 hq)⟩)
    · rintro (rfl | hq)
      · exact ⟨hpc, hpO, hps, hps'⟩
      · exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans (hmp.trans hps')⟩
  have hpm : p ∉ {q | IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ g q ∈ Ioo s m} := fun h =>
    h.2.2.2.not_ge hmp.le
  have hcm : {q | IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ g q ∈ Ioo s m}.Finite :=
    hcr.subset (hins ▸ subset_insert _ _)
  have hlt : hcm.toFinset.card < N := by
    rw [← hN]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨p, hp, fun h' => ?_⟩)
    · exact Finite.toFinset_subset_toFinset.2 (hins ▸ subset_insert _ _)
    · exact hpm (hcm.mem_toFinset.1 h')
  obtain ⟨hfm, hem⟩ := ih _ hlt hsm.le
    (fun q hqO hqc => ⟨(hreg q hqO hqc).1, hregm q hqO hqc⟩)
    (fun q hqO hqc hq => hι q hqO hqc ⟨hq.1, hq.2.trans (hmp.trans hps')⟩) hcm rfl
  obtain ⟨hι1, hιp⟩ := hι p hpO hpc ⟨hps, hps'⟩
  obtain ⟨i, hi, hi1⟩ : ∃ i, ι p = i + 1 ∧ i ≤ 1 := by
    rcases hι1 with h | h
    exacts [⟨0, h, zero_le_one⟩, ⟨1, h, le_rfl⟩]
  rw [hi] at hιp
  obtain ⟨e, he, -, hmem, E, -⟩ := exists_crossing_tube hband hg hG hF (hbs.trans hsm)
    (hmp.trans hps') hpO hpc ⟨hmp, hps'⟩ (fun q hq hqc hqI => by
      rcases le_or_gt (g q) (g p) with hle | hgt
      · exact hbetween q hq hqc ⟨hqI.1, hle⟩
      · refine absurd (hmax q (hcr.mem_toFinset.2 ⟨hqc, hq, hps.trans hgt, ?_⟩)) hgt.not_ge
        exact hqI.2.lt_of_ne (hreg q hq hqc).2) hιp
  obtain ⟨hf, heq⟩ := lowEuler_of_tube K hi1 subset_union_left (isOpen_bandBelow hband hg hF m) e he
    subset_union_right hmem (fun x hx => hx.1.resolve_left hx.2) hfm
  refine ⟨fun k hk => ?_, ?_⟩
  · have := hf k hk
    exact .equiv (nonempty_homology_equiv K E k).some
  · rw [← lowEuler_eq_of_homotopyEquiv K E, heq, hem, hins,
      finsum_mem_insert _ hpm hcm, hi]
    ring

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} [ConnectedSpace W.carrier]
  [Nonempty M.carrier] [Nonempty N.carrier]

open FloerAnalysis in
/-- **The handles of a bordism**, all of index one and two, change the alternating sum from the
incoming end to the bordism by as many units as there are, with the signs of their indices. -/
theorem lowEuler_carrier (F : BordismB.AdaptedMorseFunction W)
    (hF : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x ∈ ({1, 2} : Set ℕ))
    (hfin : ∀ k ≤ 2, Module.Finite K ((singularChainComplexB K M.carrier).homology k)) :
    lowEuler K W.carrier = lowEuler K M.carrier +
      ∑ᶠ x ∈ {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x},
        (-1) ^ Manifold.morseIndexB (𝓡∂ 4) F.toFun x := by
  classical
  obtain ⟨G, δ, X, _, _, _, _, _, j, g, O, hh, hB, hinj, hcr, hidx⟩ := exists_isBandCopy F
  have hδ := hh.pos
  have hδ8 := hh.le_eighth
  have hGc : Continuous G.toFun := G.contMDiff_toFun.continuous
  have hband := hB.isBand
  obtain ⟨V, hV⟩ := exists_isGradientLike_of_forall_isMorseChart hB.isMorse fun q hq =>
    let ⟨i, hi⟩ := hB.exists_index q hq; ⟨i, hi.2⟩
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hV.1
  obtain ⟨s, hbs, hsδ, ⟨e₀⟩⟩ := exists_homotopyEquiv_low hB hh hGc (half_pos hδ)
    (half_lt_self hδ) hB.isMorse.1.continuous hband (fun z _ => EventuallyEq.rfl)
    (c := 3 * δ / 4) (by linarith)
  have e₁ := fun k => (nonempty_singularCohomologyB_equiv_band hB hh hGc (half_pos hδ)
    (half_lt_self hδ) K k).some.finrank_eq
  have hbelow : ∀ s k, Nonempty ((singularChainComplexB K {x | x ∈ O ∧ g x < s}).homology k ≃ₗ[K]
      (singularChainComplexB K (bandBelow φ g O s)).homology k) := fun s k =>
    ⟨LinearEquiv.ofBijective _ (bijective_inclusion_bandBelow hband hB.isMorse hV hφ K s k)⟩
  have hO : {x | x ∈ O ∧ g x < 1 - δ / 2} = O :=
    Set.ext fun x => ⟨And.left, fun h => ⟨h, (hband.mem_Ioo x h).2⟩⟩
  -- the critical points
  have hq : ∀ q ∈ O, Manifold.IsCriticalPoint (𝓡 4) g q → ∃ x, j x = q ∧
      Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x ∧ g q ∈ Icc δ (1 - δ) := fun q hqO hqc => by
    obtain ⟨x, hx, rfl⟩ := hB.eq_image.subset hqO
    have hxG := (hB.isCriticalPoint_iff x hx).1 hqc
    have hxF := (hcr x).1 hxG
    exact ⟨x, rfl, hxF, hB.apply_eq x hxG ▸ (hidx x hxF).1⟩
  have hx : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x → j x ∈ O ∧
      Manifold.IsCriticalPoint (𝓡 4) g (j x) := fun x hx => by
    have hb := hB.mem_Ioo x ((hcr x).2 hx)
    exact ⟨hB.eq_image ▸ ⟨x, hb, rfl⟩, (hB.isCriticalPoint_iff x hb).2 ((hcr x).2 hx)⟩
  choose! ι hι using hB.exists_index
  have hιF : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x = ι (j x) := fun x hxF =>
    (hidx x hxF).2.symm.trans (hB.morseIndexB_eq x _ ((hcr x).2 hxF) (hι _ (hx x hxF).2))
  obtain ⟨-, h⟩ := lowEuler_bandBelow K hband hB.isMorse hV hφ hbs (s' := 1 - δ / 2)
    (by linarith) hinj (fun q hqO hqc => by
      obtain ⟨x, -, -, hx⟩ := hq q hqO hqc
      exact ⟨(lt_of_lt_of_le (by linarith) hx.1).ne', (lt_of_le_of_lt hx.2 (by linarith)).ne⟩) ι
    (fun q hqO hqc _ => by
      obtain ⟨x, rfl, hxF, -⟩ := hq q hqO hqc
      exact ⟨hιF x hxF ▸ hF x hxF, hι _ hqc⟩) fun k hk => by
        have := hfin k hk
        exact .equiv ((nonempty_homology_equiv K e₀ k).some.symm.trans (hbelow s k).some)
  rw [← lowEuler_congr K fun k => (hbelow _ k).some.finrank_eq,
    ← lowEuler_congr K fun k => (hbelow _ k).some.finrank_eq, hO,
    lowEuler_congr K (B := W.carrier) fun k => by rw [finrank_homology, finrank_homology, e₁],
    lowEuler_eq_of_homotopyEquiv K e₀] at h
  rw [h, show {q | IsCriticalPoint (𝓡 (3 + 1)) g q ∧ q ∈ O ∧ g q ∈ Ioo s (1 - δ / 2)} =
    j '' {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x} from ?_,
    finsum_mem_image hB.injective.injOn, finsum_mem_congr rfl fun x hx => by rw [← hιF x hx]]
  ext q
  constructor
  · rintro ⟨hqc, hqO, -⟩
    obtain ⟨x, rfl, hxF, -⟩ := hq q hqO hqc
    exact ⟨x, hxF, rfl⟩
  · rintro ⟨x, hxF, rfl⟩
    obtain ⟨-, -, -, h⟩ := hq _ (hx x hxF).1 (hx x hxF).2
    exact ⟨(hx x hxF).2, (hx x hxF).1, lt_of_lt_of_le (by linarith) h.1,
      lt_of_le_of_lt h.2 (by linarith)⟩

end FurtherProofs.InvolutiveCobordism

end
