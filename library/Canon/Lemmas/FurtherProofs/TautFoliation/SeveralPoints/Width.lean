/-
The width in degrees of the homology of a relatively graded complex.
-/
import Canon.FloerAnalysis.FilteredEquivalence
import Canon.HeegaardFloer.Holomorphic.HatComplex
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finsupp.Fintype
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The width of a relatively graded complex

The homology of a relatively graded complex has width at most `n` if two homogeneous cycles with a
common relative degree, none of which is a boundary, differ in degree by at most `n`.  Equivalent
complexes have the same width, two copies of a complex with heights that differ by one have width
one more, and a complex with no more homology than parts has width zero when every part has an odd
number of generators.

## Main definitions

* `FurtherProofs.TautFoliation.HasWidth`: the width.

## Main results

* `FurtherProofs.TautFoliation.HasWidth.of_equivalence`: equivalent complexes.
* `FurtherProofs.TautFoliation.HasWidth.copies`: several copies.
* `FurtherProofs.TautFoliation.hasWidth_zero`: little homology.
-/

open FloerAnalysis Module

noncomputable section

namespace FurtherProofs.TautFoliation

variable {G G' : Type*} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop}
  {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {deg' : G' → G' → ℤ → Prop} {n : ℤ}

/-- Two homogeneous cycles with a common relative degree, none of which is a boundary, differ in
degree by at most `n`. -/
def HasWidth (d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (deg : G → G → ℤ → Prop) (n : ℤ) : Prop :=
  ∀ (u v : G →₀ ZMod 2) (m : ℤ), d u = 0 → u ∉ LinearMap.range d → d v = 0 →
    v ∉ LinearMap.range d → (∀ x ∈ u.support, ∀ y ∈ v.support, deg x y m) → m ≤ n

/-- A generator in the image of an element is in the image of one of its generators. -/
theorem exists_mem_support (f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) {u : G →₀ ZMod 2} {y : G'}
    (hy : y ∈ (f u).support) : ∃ x ∈ u.support, y ∈ (f (Finsupp.single x 1)).support := by
  by_contra! h
  refine Finsupp.mem_support_iff.1 hy ?_
  rw [← Finsupp.sum_single u, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [← mul_one (u x), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply,
    Finsupp.notMem_support_iff.1 (h x hx), smul_zero]

/-- **Equivalent complexes have the same width.** -/
theorem HasWidth.of_equivalence {Γ : Type*} [Preorder Γ] {A : G → Γ} {A' : G' → Γ}
    (h : AreFilteredHomotopyEquivalent d deg A d' deg' A') (hw : HasWidth d deg n) :
    HasWidth d' deg' n := by
  obtain ⟨-, -, f, g, -, h', R, -, hg, hR, -, -, hf, hgd, -, hh⟩ := h
  have hcyc : ∀ u, d' u = 0 → d (g u) = 0 := fun u hu => by
    rw [← LinearMap.comp_apply, ← hgd, LinearMap.comp_apply, hu, map_zero]
  have hbound : ∀ u, d' u = 0 → u ∉ LinearMap.range d' → g u ∉ LinearMap.range d := by
    rintro u hu hn ⟨b, hb⟩
    refine hn ⟨f b - h' u, ?_⟩
    have h1 := LinearMap.congr_fun hh u
    have h2 := LinearMap.congr_fun hf b
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      hu, map_zero, add_zero] at h1 h2
    rw [map_sub, h1, ← h2, hb, sub_sub_cancel]
  intro u v m hu hun hv hvn hd
  refine hw (g u) (g v) m (hcyc u hu) (hbound u hu hun) (hcyc v hv) (hbound v hv hvn)
    fun x hx y hy => ?_
  obtain ⟨x', hx', hxx⟩ := exists_mem_support g hx
  obtain ⟨y', hy', hyy⟩ := exists_mem_support g hy
  exact (hR x x' y y' m (hg x' x hxx).1 (hg y' y hyy).1).2 (hd x' hx' y' hy')

/-- **Several copies** of a complex at heights that differ by at most one have width at most one
more. -/
theorem HasWidth.copies {B : Type*} [Finite B] (e : G × B ≃ G') (height : B → ℤ)
    (hB : ∀ b c, height b - height c ≤ 1)
    (hd : ∀ x y b, d' (Finsupp.single (e (x, b)) 1) (e (y, b)) = d (Finsupp.single x 1) y)
    (hd₀ : ∀ x y b c, b ≠ c → d' (Finsupp.single (e (x, b)) 1) (e (y, c)) = 0)
    (hdeg : ∀ x y b c m, deg' (e (x, b)) (e (y, c)) m → deg x y (m - (height b - height c)))
    (hw : HasWidth d deg n) : HasWidth d' deg' (n + 1) := by
  classical
  have := Fintype.ofFinite B
  have hinj : ∀ b, Function.Injective fun x : G => e (x, b) := fun b x y h =>
    congrArg Prod.fst (e.injective h)
  set part : B → (G' →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) := fun b =>
    Finsupp.lcomapDomain (fun x => e (x, b)) (hinj b) with hpart
  have happ : ∀ b u x, part b u x = u (e (x, b)) := fun b u x => rfl
  have hcomm : ∀ b, part b ∘ₗ d' = d ∘ₗ part b := by
    refine fun b => Finsupp.lhom_ext' fun z => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    obtain ⟨⟨x, c⟩, rfl⟩ := e.surjective z
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, happ]
    by_cases hbc : c = b
    · subst hbc
      rw [hd, show part c (Finsupp.single (e (x, c)) 1) = Finsupp.single x 1 from
        Finsupp.ext fun x' => by
          rw [happ, Finsupp.single_apply, Finsupp.single_apply, (hinj c).eq_iff]]
    · rw [hd₀ _ _ _ _ hbc, show part b (Finsupp.single (e (x, c)) 1) = 0 from
        Finsupp.ext fun x' => by
          rw [happ, Finsupp.single_eq_of_ne fun h => hbc (congrArg Prod.snd (e.injective h)).symm,
            Finsupp.zero_apply], map_zero, Finsupp.zero_apply]
  have hcyc : ∀ b u, d' u = 0 → d (part b u) = 0 := fun b u hu => by
    rw [← LinearMap.comp_apply, ← hcomm, LinearMap.comp_apply, hu, map_zero]
  have hbound : ∀ u, u ∉ LinearMap.range d' → ∃ b, part b u ∉ LinearMap.range d := by
    intro u hu
    by_contra! h
    choose w hw using h
    refine hu ⟨∑ b, Finsupp.mapDomain (fun x => e (x, b)) (w b), Finsupp.ext fun z => ?_⟩
    obtain ⟨⟨y, c⟩, rfl⟩ := e.surjective z
    rw [← happ, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, ← happ c u, ← hw c]
    congr 2
    refine Finsupp.ext fun x => ?_
    rw [happ, Finsupp.finsetSum_apply, Finset.sum_eq_single c, Finsupp.mapDomain_apply (hinj c)]
    · intro b _ hb
      refine Finsupp.mapDomain_of_notMem_range _ _ ?_
      rintro ⟨x', hx'⟩
      exact hb (congrArg Prod.snd (e.injective hx'))
    · exact fun h => absurd (Finset.mem_univ c) h
  intro u v m hu hun hv hvn hm
  obtain ⟨b, hb⟩ := hbound u hun
  obtain ⟨c, hc⟩ := hbound v hvn
  have := hw (part b u) (part c v) (m - (height b - height c)) (hcyc b u hu) hb (hcyc c v hv) hc
    fun x hx y hy => hdeg x y b c m (hm _ (by simpa [happ] using hx) _ (by simpa [happ] using hy))
  have := hB b c
  omega

open Classical in
/-- The part of an element in a set of generators goes through a map that carries the set to
another. -/
theorem filter_apply_eq {S T : Set G}
    (h : ∀ x, ∀ y ∈ (d (Finsupp.single x 1)).support, x ∈ S ↔ y ∈ T) (b : G →₀ ZMod 2) :
    (d b).filter (· ∈ T) = d (b.filter (· ∈ S)) := by
  induction b using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.filter_zero, Finsupp.filter_zero, map_zero]
  | add b c hb hc => rw [map_add, Finsupp.filter_add, hb, hc, Finsupp.filter_add, map_add]
  | single x a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.filter_smul,
      Finsupp.filter_smul, map_smul]
    congr 1
    by_cases hx : x ∈ S
    · rw [Finsupp.filter_single_of_pos _ hx, Finsupp.filter_eq_self_iff]
      exact fun y hy => (h x y (Finsupp.mem_support_iff.2 hy)).1 hx
    · rw [Finsupp.filter_single_of_neg _ hx, map_zero, Finsupp.filter_eq_zero_iff]
      exact fun y hy => by_contra fun hn => hx ((h x y (Finsupp.mem_support_iff.2 hn)).2 hy)

/-- In a part with an odd number of generators some cycle is no boundary. -/
theorem exists_cycle_of_odd [Finite G] (hdd : d ∘ₗ d = 0) {S : Set G} (hS : Odd S.ncard)
    (hd : ∀ x, ∀ y ∈ (d (Finsupp.single x 1)).support, x ∈ S ↔ y ∈ S) :
    ∃ w, d w = 0 ∧ w ∉ LinearMap.range d ∧ ∀ x ∈ w.support, x ∈ S := by
  classical
  by_contra! h
  have hmem : ∀ w ∈ Finsupp.supported (ZMod 2) (ZMod 2) S,
      d w ∈ Finsupp.supported (ZMod 2) (ZMod 2) S := fun w hw y hy => by
    obtain ⟨x, hx, hxy⟩ := exists_mem_support d hy
    exact (hd x y hxy).1 (hw hx)
  set δ := d.restrict hmem
  have hker : LinearMap.ker δ = LinearMap.range δ := by
    refine le_antisymm (fun w hw => ?_) ?_
    · have hw0 : d w = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hw)
      obtain ⟨b, hb⟩ : (w : G →₀ ZMod 2) ∈ LinearMap.range d := by
        by_contra hn
        obtain ⟨x, hx, hxS⟩ := h w hw0 hn
        exact hxS (w.2 hx)
      refine ⟨⟨b.filter (· ∈ S), fun x hx => by
        by_contra hxS
        exact Finsupp.mem_support_iff.1 hx (Finsupp.filter_apply_neg _ b hxS)⟩, Subtype.ext ?_⟩
      rw [LinearMap.coe_restrict_apply, ← filter_apply_eq hd, hb, Finsupp.filter_eq_self_iff]
      exact fun x hx => w.2 (Finsupp.mem_support_iff.2 hx)
    · rintro _ ⟨w, rfl⟩
      exact Subtype.ext (LinearMap.congr_fun hdd w)
  have hcard := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2)
    (V := Finsupp.supported (ZMod 2) (ZMod 2) S) (V₂ := Finsupp.supported (ZMod 2) (ZMod 2) S) δ
  have := Fintype.ofFinite S
  rw [hker, (Finsupp.supportedEquivFinsupp S).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hcard
  rw [← hcard] at hS
  exact Nat.not_odd_iff_even.2 ⟨_, rfl⟩ hS

/-- Cycles that are no boundaries and are told apart by projections that go through the
differential bound the homology below. -/
theorem card_add_finrank_range_le {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype ι] {d : V →ₗ[K] V} (hdd : d ∘ₗ d = 0) {c : ι → V}
    (hc : ∀ i, d (c i) = 0) (hn : ∀ i, c i ∉ LinearMap.range d) (π ρ : ι → V →ₗ[K] V)
    (hd : ∀ i, π i ∘ₗ d = d ∘ₗ ρ i) (hπ : ∀ i, π i (c i) = c i)
    (hπ₀ : ∀ i j, j ≠ i → π i (c j) = 0) :
    Fintype.card ι + finrank K (LinearMap.range d) ≤ finrank K (LinearMap.ker d) := by
  classical
  let Φ : (ι → K) × LinearMap.range d →ₗ[K] LinearMap.ker d :=
    (Fintype.linearCombination K fun i => (⟨c i, hc i⟩ : LinearMap.ker d)).coprod
      (Submodule.inclusion (LinearMap.range_le_ker_iff.2 hdd))
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 ?_
    rintro ⟨a, z, b, rfl⟩ h
    have h1 : ∑ i, a i • c i + d b = 0 := by
      simpa [Φ, Fintype.linearCombination_apply] using congrArg Subtype.val h
    have ha : a = 0 := funext fun i => by
      by_contra hi
      have h2 := congrArg (π i) h1
      rw [map_add, map_sum, Finset.sum_eq_single i, map_smul, hπ, ← LinearMap.comp_apply, hd,
        LinearMap.comp_apply, map_zero] at h2
      · refine hn i ⟨-(a i)⁻¹ • ρ i b, ?_⟩
        rw [map_smul, eq_neg_of_add_eq_zero_right h2, neg_smul_neg, inv_smul_smul₀ hi]
      · exact fun j _ hj => by rw [map_smul, hπ₀ i j hj, smul_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    subst ha
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at h1
    exact Prod.ext rfl (Subtype.ext h1)
  have := LinearMap.finrank_le_finrank_of_injective hΦ
  rwa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at this

/-- **Little homology.**  When every part has an odd number of generators and there is no more
homology than there are parts, the width is zero. -/
theorem hasWidth_zero [Finite G] {H : Type*} [Finite H] (hdd : d ∘ₗ d = 0) {lab : G → H}
    {gr : G → ℤ} (hodd : ∀ η, Odd {x | lab x = η}.ncard)
    (hdeg : ∀ x y m, deg x y m → lab x = lab y ∧ gr x - gr y = m)
    (hd : ∀ x, ∀ y ∈ (d (Finsupp.single x 1)).support, deg x y 1)
    (hH : finrank (ZMod 2) (HeegaardFloer.differentialHomology d) ≤ Nat.card H) :
    HasWidth d deg 0 := by
  classical
  have := Fintype.ofFinite H
  intro u v m hu hun hv hvn hm
  by_contra! hpos
  have hne : ∀ w, w ∉ LinearMap.range d → w.support.Nonempty := fun w hw =>
    Finsupp.support_nonempty_iff.2 fun h => hw (h ▸ zero_mem _)
  obtain ⟨x₀, hx₀⟩ := hne u hun
  obtain ⟨y₀, hy₀⟩ := hne v hvn
  choose w hw using fun η => exists_cycle_of_odd hdd (hodd η) fun x y hy => by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, (hdeg x y 1 (hd x y hy)).1]
  let c : Option H → G →₀ ZMod 2 := fun i => i.elim v fun η => if η = lab y₀ then u else w η
  let T : ℤ → Option H → Set G := fun a i => i.elim {x | lab x = lab y₀ ∧ gr x = gr y₀ + a}
    fun η => {x | lab x = η ∧ (η = lab y₀ → gr x = gr y₀ + m + a)}
  have hcT : ∀ i, ∀ x ∈ (c i).support, x ∈ T 0 i := by
    rintro (_ | η) x hx
    · obtain ⟨h1, h2⟩ := hdeg x₀ x m (hm x₀ hx₀ x hx)
      obtain ⟨h3, h4⟩ := hdeg x₀ y₀ m (hm x₀ hx₀ y₀ hy₀)
      exact ⟨h1.symm.trans h3, by omega⟩
    · by_cases h : η = lab y₀
      · simp only [c, Option.elim_some, if_pos h] at hx
        obtain ⟨h1, h2⟩ := hdeg x y₀ m (hm x hx y₀ hy₀)
        exact ⟨h1.trans h.symm, fun _ => by omega⟩
      · simp only [c, Option.elim_some, if_neg h] at hx
        exact ⟨(hw η).2.2 x hx, fun h' => absurd h' h⟩
  have hTT : ∀ i j, i ≠ j → Disjoint (T 0 i) (T 0 j) := by
    rintro (_ | η) (_ | η') hij <;> refine Set.disjoint_left.2 fun x hx hy => ?_
    · exact hij rfl
    · have := hy.2 (hy.1.symm.trans hx.1)
      have := hx.2
      omega
    · have := hx.2 (hx.1.symm.trans hy.1)
      have := hy.2
      omega
    · exact hij (congrArg some (hx.1.symm.trans hy.1))
  have hdT : ∀ i x, ∀ y ∈ (d (Finsupp.single x 1)).support, x ∈ T 1 i ↔ y ∈ T 0 i := by
    intro i x y hy
    obtain ⟨h1, h2⟩ := hdeg x y 1 (hd x y hy)
    have h3 : ∀ a, gr x = a + 1 ↔ gr y = a + 0 := fun a => by omega
    rcases i with _ | η
    · exact and_congr (by rw [h1]) (h3 _)
    · exact and_congr (by rw [h1]) (forall_congr' fun _ => h3 _)
  let cut : Set G → (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) := fun S =>
    (Finsupp.supported (ZMod 2) (ZMod 2) S).subtype ∘ₗ Finsupp.restrictDom (ZMod 2) (ZMod 2) S
  have key := card_add_finrank_range_le hdd (c := c) ?_ ?_ (fun i => cut (T 0 i))
    (fun i => cut (T 1 i)) (fun i => LinearMap.ext fun b => filter_apply_eq (hdT i) b)
    (fun i => (Finsupp.filter_eq_self_iff _ _).2 fun x hx => hcT i x (Finsupp.mem_support_iff.2 hx))
    fun i j hij => (Finsupp.filter_eq_zero_iff _ _).2 fun x hx => Finsupp.notMem_support_iff.1
      fun hx' => Set.disjoint_left.1 (hTT i j hij.symm) hx (hcT j x hx')
  · have hsum : finrank (ZMod 2) (HeegaardFloer.differentialHomology d) +
        finrank (ZMod 2) (LinearMap.range d) = finrank (ZMod 2) (LinearMap.ker d) := by
      rw [← (Submodule.comapSubtypeEquivOfLe (LinearMap.range_le_ker_iff.2 hdd)).finrank_eq]
      exact Submodule.finrank_quotient_add_finrank _
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card] at key
    omega
  · rintro (_ | η)
    · exact hv
    · by_cases h : η = lab y₀
      · simpa only [c, Option.elim_some, if_pos h] using hu
      · simpa only [c, Option.elim_some, if_neg h] using (hw η).1
  · rintro (_ | η)
    · exact hvn
    · by_cases h : η = lab y₀
      · simpa only [c, Option.elim_some, if_pos h] using hun
      · simpa only [c, Option.elim_some, if_neg h] using (hw η).2.1

end FurtherProofs.TautFoliation

end
