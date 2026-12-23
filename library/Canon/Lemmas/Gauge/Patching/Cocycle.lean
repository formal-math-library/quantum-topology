/-
Cocycles that converge with all derivatives are eventually conjugate, near compact sets, to
their limit.
-/
import Canon.Lemmas.Gauge.Patching.ManifoldConvergence
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Patching bundles with convergent transition functions

Let `U` be finitely many open sets of a manifold and let the cocycles `gn i` on them, with values
in a group of invertible elements of a finite-dimensional normed algebra that is a smooth retract
of a neighbourhood of one, tend to a cocycle `g` with all derivatives near every point of the
overlaps.  Then, on neighbourhoods `V a` of given compact sets `K a ⊆ U a`, there are functions
`h i a` in the group, tending to one with all derivatives, that eventually conjugate `gn i` to
`g`: the bundles of the cocycles are eventually isomorphic over these sets, by isomorphisms
that tend to the identity.  This is the patching step of Uhlenbeck's compactness theorem.

## Main definitions

* `GaugePatching.IsRetractGroup`: a group of invertible elements with a smooth retraction of a
  neighbourhood of one.

## Main results

* `GaugePatching.exists_conjugation_of_tendsto`: the patching.
-/

open Filter Set SmoothConvergence
open scoped Topology ContDiff Manifold Ring

namespace GaugePatching

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The set `S` is a group of invertible elements, and `r` is a smooth retraction of the open
neighbourhood `N` of one into it. -/
structure IsRetractGroup (S N : Set 𝔸) (r : 𝔸 → 𝔸) : Prop where
  isUnit : ∀ a ∈ S, IsUnit a
  one_mem : (1 : 𝔸) ∈ S
  mul_mem : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S
  inverse_mem : ∀ a ∈ S, a⁻¹ʳ ∈ S
  isOpen : IsOpen N
  one_mem_nhd : (1 : 𝔸) ∈ N
  contDiffOn : ContDiffOn ℝ ∞ r N
  mapsTo : MapsTo r N S
  eq_self : ∀ a ∈ S, a ∈ N → r a = a

variable {ι : Type*} {l : Filter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {κ : Type*}
  [FiniteDimensional ℝ 𝔸] {S N : Set 𝔸} {r : 𝔸 → 𝔸}

/-- Conjugating functions `h` of the patching on the sets `V`, for the indices in `s`. -/
def IsConjugation (I : ModelWithCorners ℝ E H) [I.Boundaryless] (l : Filter ι) (S : Set 𝔸)
    (gn : ι → κ → κ → M → 𝔸) (g : κ → κ → M → 𝔸) (s : Finset κ) (V : κ → Set M)
    (h : ι → κ → M → 𝔸) : Prop :=
  (∀ a ∈ s, ∀ x ∈ V a, TendstoNearM I l (fun i => h i a) (fun _ => 1) x) ∧
    ∀ᶠ i in l, ∀ a ∈ s, ∀ x ∈ V a, h i a x ∈ S ∧ ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (h i a) x ∧
      ∀ b ∈ s, x ∈ V b → h i a x * gn i a b x = g a b x * h i b x

/-- **Patching.**  Cocycles tending with all derivatives to a cocycle are eventually conjugate to
it near compact sets, by functions tending to one. -/
theorem exists_conjugation_of_tendsto (hS : IsRetractGroup S N r) {U : κ → Set M}
    (hU : ∀ a, IsOpen (U a)) {gn : ι → κ → κ → M → 𝔸} {g : κ → κ → M → 𝔸}
    (hconv : ∀ a b, ∀ x ∈ U a ∩ U b, TendstoNearM I l (fun i => gn i a b) (g a b) x)
    (hmem : ∀ᶠ i in l, ∀ a b, ∀ x ∈ U a ∩ U b, gn i a b x ∈ S)
    (hgmem : ∀ a b, ∀ x ∈ U a ∩ U b, g a b x ∈ S)
    (hcoc : ∀ᶠ i in l, ∀ a b c, ∀ x ∈ U a ∩ U b ∩ U c,
      gn i a b x * gn i b c x = gn i a c x)
    (hgcoc : ∀ a b c, ∀ x ∈ U a ∩ U b ∩ U c, g a b x * g b c x = g a c x)
    (s : Finset κ) (K : κ → Set M) (hK : ∀ a, IsCompact (K a)) (hKU : ∀ a, K a ⊆ U a) :
    ∃ (V : κ → Set M) (h : ι → κ → M → 𝔸), (∀ a, IsOpen (V a) ∧ K a ⊆ V a ∧ V a ⊆ U a) ∧
      IsConjugation I l S gn g s V h := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hbet : ∀ a, ∀ K', IsCompact K' → K' ⊆ U a →
      ∃ L, IsCompact L ∧ K' ⊆ interior L ∧ L ⊆ U a :=
    fun a K' hK' hKU' => exists_compact_between hK' (hU a) hKU'
  induction s using Finset.induction_on generalizing K with
  | empty =>
    exact ⟨U, fun _ _ _ => 1, fun a => ⟨hU a, hKU a, subset_rfl⟩,
      fun a ha => absurd ha (Finset.notMem_empty a),
      Eventually.of_forall fun i a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert c s hc ih =>
    choose L hL hKL hLU using fun a => hbet a (K a) (hK a) (hKU a)
    obtain ⟨V, h, hV, hconvh, hev⟩ := ih L hL hLU
    -- where the new function is prescribed
    set W : Set M := U c ∩ ⋃ b ∈ s, V b with hWdef
    have hWo : IsOpen W := (hU c).inter (isOpen_biUnion fun b _ => (hV b).1)
    let η : ι → κ → M → 𝔸 := fun i b x => g c b x * h i b x * (gn i c b x)⁻¹ʳ
    let ηW : ι → M → 𝔸 := fun i x =>
      if hx : ∃ b ∈ s, x ∈ V b then η i hx.choose x else 1
    have hunit : ∀ a b, ∀ x ∈ U a ∩ U b, IsUnit (g a b x) := fun a b x hx =>
      hS.isUnit _ (hgmem a b x hx)
    have hinv : ContDiffOn ℝ ∞ Ring.inverse {a : 𝔸 | IsUnit a} := by
      rintro a ⟨u, rfl⟩
      exact (contDiffAt_ringInverse ℝ u).contDiffWithinAt
    have hgaa : ∀ a, ∀ x ∈ U a, g a a x = 1 := fun a x hx => by
      refine (hunit a a x ⟨hx, hx⟩).mul_left_cancel ?_
      rw [mul_one]
      exact hgcoc a a a x ⟨⟨hx, hx⟩, hx⟩
    have hgnaa : ∀ᶠ i in l, ∀ a, ∀ x ∈ U a, gn i a a x = 1 := by
      filter_upwards [hmem, hcoc] with i hi hi' a x hx
      refine (hS.isUnit _ (hi a a x ⟨hx, hx⟩)).mul_left_cancel ?_
      rw [mul_one]
      exact hi' a a a x ⟨⟨hx, hx⟩, hx⟩
    have hηconv : ∀ b ∈ s, ∀ x ∈ U c ∩ V b,
        TendstoNearM I l (fun i => η i b) (fun _ => 1) x := by
      intro b hb x hx
      have hxU : x ∈ U c ∩ U b := ⟨hx.1, (hV b).2.2 hx.2⟩
      have hgc : TendstoNearM I l (fun _ => g c b) (g c b) x := by
        obtain ⟨O, hO, hxO, -, hgO⟩ := (hconv c b x hxU).exists_contMDiffOn
        exact tendstoNearM_const hO hxO hgO
      have h1 := (hgc.comp₂ (hconvh b hb x hx.2) (Φ := (· * ·)) contDiff_mul).comp₂
        ((hconv c b x hxU).comp Units.isOpen hinv (hunit c b x hxU)) (Φ := (· * ·)) contDiff_mul
      refine h1.congr (((hU c).inter (hU b)).mem_nhds hxU)
        (Eventually.of_forall fun i y _ => rfl) fun y hy => ?_
      simp only [Function.comp_apply, mul_one]
      exact (Ring.mul_inverse_cancel _ (hunit c b y hy)).symm
    -- the prescriptions agree
    have hagree : ∀ᶠ i in l, ∀ b ∈ s, ∀ d ∈ s, ∀ x ∈ U c ∩ (V b ∩ V d),
        η i b x = η i d x := by
      filter_upwards [hev, hmem, hcoc] with i hi hm hco b hb d hd x hx
      have hxb := (hV b).2.2 hx.2.1
      have hxd := (hV d).2.2 hx.2.2
      have hbd := (hi b hb x hx.2.1).2.2 d hd hx.2.2
      have hu1 := hS.isUnit _ (hm c b x ⟨hx.1, hxb⟩)
      have hu2 := hS.isUnit _ (hm b d x ⟨hxb, hxd⟩)
      have hu3 := hS.isUnit _ (hm c d x ⟨hx.1, hxd⟩)
      have hgc := hgcoc c b d x ⟨⟨hx.1, hxb⟩, hxd⟩
      have hnc := hco c b d x ⟨⟨hx.1, hxb⟩, hxd⟩
      show g c b x * h i b x * (gn i c b x)⁻¹ʳ = g c d x * h i d x * (gn i c d x)⁻¹ʳ
      refine hu3.mul_right_cancel ?_
      rw [Ring.inverse_mul_cancel_right _ _ hu3, ← hgc, ← hnc,
        mul_assoc (g c b x * h i b x), ← mul_assoc (gn i c b x)⁻¹ʳ,
        Ring.inverse_mul_cancel _ hu1, one_mul, mul_assoc, hbd, mul_assoc]
    have hηW : ∀ b ∈ s, ∀ᶠ i in l, EqOn (ηW i) (η i b) (U c ∩ V b) := by
      intro b hb
      filter_upwards [hagree] with i hi x hx
      have hex : ∃ b' ∈ s, x ∈ V b' := ⟨b, hb, hx.2⟩
      simp only [ηW, dif_pos hex]
      exact hi _ hex.choose_spec.1 b hb x ⟨hx.1, hex.choose_spec.2, hx.2⟩
    have hWconv : ∀ x ∈ W, TendstoNearM I l ηW (fun _ => 1) x := by
      rintro x ⟨hxc, hx⟩
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx
      exact (hηconv b hb x ⟨hxc, hxb⟩).congr (((hU c).inter (hV b).1).mem_nhds ⟨hxc, hxb⟩)
        (hηW b hb) fun _ _ => rfl
    -- the cut-off
    set C : Set M := L c ∩ ⋃ b ∈ s, L b with hCdef
    have hC : IsCompact C :=
      (hL c).inter (s.isCompact_biUnion fun b _ => hL b)
    have hCW : C ⊆ W := fun x hx => ⟨hLU c hx.1,
      biUnion_mono subset_rfl (fun b _ => (hV b).2.1) hx.2⟩
    obtain ⟨L₀, hL₀, hCL, hLW⟩ := exists_compact_between hC hWo hCW
    obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) I
      (isOpen_interior (s := L₀)).isClosed_compl hC.isClosed
      (disjoint_compl_left_iff_subset.2 hCL)
    let arg : ι → M → 𝔸 := fun i x => 1 + ψ x • (ηW i x - 1)
    have hargconv : ∀ x ∈ W, TendstoNearM I l arg (fun _ => 1) x := by
      intro x hx
      have h0 : TendstoNearM (F := ℝ) I l (fun _ y => ψ y) (fun y => ψ y) x :=
        tendstoNearM_const isOpen_univ (mem_univ x) ψ.contMDiff.contMDiffOn
      have h1 := h0.comp₂ (hWconv x hx) (Φ := fun (t : ℝ) (y : 𝔸) => (1 : 𝔸) + t • (y - 1))
        (contDiff_const.add (contDiff_fst.smul (contDiff_snd.sub contDiff_const)))
      exact h1.congr univ_mem (Eventually.of_forall fun i y _ => rfl) fun y _ => by simp
    have hargN : ∀ᶠ i in l, ∀ x ∈ L₀, arg i x ∈ N :=
      eventually_mem_of_isCompact hL₀ (fun x hx => hargconv x (hLW hx)) hS.isOpen
        fun x _ => hS.one_mem_nhd
    let hc' : ι → M → 𝔸 := fun i x => if x ∈ interior L₀ then r (arg i x) else 1
    have hr1 : r 1 = 1 := hS.eq_self 1 hS.one_mem hS.one_mem_nhd
    have hc'conv : ∀ x ∈ U c, TendstoNearM I l hc' (fun _ => 1) x := by
      intro x _
      by_cases hxW : x ∈ W
      · refine (((hargconv x hxW).comp hS.isOpen hS.contDiffOn hS.one_mem_nhd).congr
          (hWo.mem_nhds hxW) (Eventually.of_forall fun i y _ => ?_) fun y _ => ?_)
        · simp only [hc', Function.comp_apply]
          split_ifs with hy
          · rfl
          · simp [arg, hψ0 hy, hr1]
        · simp [hr1]
      · refine (tendstoNearM_const isOpen_univ (mem_univ x)
          (contMDiffOn_const (c := (1 : 𝔸)))).congr
          (hL₀.isClosed.isOpen_compl.mem_nhds fun hx => hxW (hLW hx))
          (Eventually.of_forall fun i y hy => ?_) fun _ _ => rfl
        exact if_neg fun hy' => hy (interior_subset hy')
    let h' : ι → κ → M → 𝔸 := fun i a => if a = c then hc' i else h i a
    have hh' : ∀ i a, a ∈ s → h' i a = h i a := fun i a ha =>
      if_neg fun hac : a = c => hc (hac ▸ ha)
    have hh'c : ∀ i, h' i c = hc' i := fun i => if_pos rfl
    refine ⟨fun a => interior (L a), h', fun a => ⟨isOpen_interior, hKL a,
      interior_subset.trans (hLU a)⟩, ?_, ?_⟩
    · intro a ha' x hx
      rcases Finset.mem_insert.1 ha' with rfl | ha
      · simp only [hh'c]
        exact hc'conv x (hLU a (interior_subset hx))
      · simp only [hh' _ a ha]
        exact hconvh a ha x ((hV a).2.1 (interior_subset hx))
    have hsm : ∀ᶠ i in l, ∀ x ∈ L c, ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (hc' i) x :=
      eventually_contMDiffAt_of_isCompact (hL c) fun x hx => hc'conv x (hLU c hx)
    have hηN : ∀ᶠ i in l, ∀ x ∈ C, ηW i x ∈ N :=
      eventually_mem_of_isCompact hC (fun x hx => hWconv x (hCW hx)) hS.isOpen
        fun x _ => hS.one_mem_nhd
    filter_upwards [hev, hmem, hcoc, hargN, hsm, hηN, hgnaa,
      (Finset.eventually_all s).2 hηW] with i hi hm hco hN hs hηi hone hηeq
    -- the new function conjugates towards every old index
    have hnew : ∀ b ∈ s, ∀ x ∈ interior (L c) ∩ interior (L b),
        hc' i x * gn i c b x = g c b x * h i b x := by
      intro b hb x hx
      have hxC : x ∈ C := ⟨interior_subset hx.1, mem_biUnion hb (interior_subset hx.2)⟩
      have hxV : x ∈ V b := (hV b).2.1 (interior_subset hx.2)
      have hxc : x ∈ U c := hLU c (interior_subset hx.1)
      have hxb : x ∈ U b := (hV b).2.2 hxV
      have hval : ηW i x = η i b x := hηeq b hb ⟨hxc, hxV⟩
      have hmemS : η i b x ∈ S :=
        hS.mul_mem _ (hS.mul_mem _ (hgmem c b x ⟨hxc, hxb⟩) _ (hi b hb x hxV).1) _
          (hS.inverse_mem _ (hm c b x ⟨hxc, hxb⟩))
      have hval' : hc' i x = η i b x := by
        simp only [hc', if_pos (hCL hxC), arg, hψ1 hxC, Pi.one_apply, one_smul,
          add_sub_cancel, hval]
        exact hS.eq_self _ hmemS (hval ▸ hηi x hxC)
      rw [hval']
      exact Ring.inverse_mul_cancel_right _ _ (hS.isUnit _ (hm c b x ⟨hxc, hxb⟩))
    intro a ha' x hx
    rcases Finset.mem_insert.1 ha' with rfl | ha
    · rw [hh'c]
      refine ⟨?_, hs x (interior_subset hx), fun b hb hxb => ?_⟩
      · simp only [hc']
        split_ifs with hy
        · exact hS.mapsTo (hN x (interior_subset hy))
        · exact hS.one_mem
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [hh'c, hone b x (hLU b (interior_subset hx)),
          hgaa b x (hLU b (interior_subset hx)), mul_one, one_mul]
      · rw [hh' i b hb]
        exact hnew b hb x ⟨hx, hxb⟩
    · rw [hh' i a ha]
      have hxV : x ∈ V a := (hV a).2.1 (interior_subset hx)
      refine ⟨(hi a ha x hxV).1, (hi a ha x hxV).2.1, fun b hb hxb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [hh'c]
        have hxa := hLU a (interior_subset hx)
        have hxc := hLU b (interior_subset hxb)
        have h1 := hnew a ha x ⟨hxb, hx⟩
        calc h i a x * gn i a b x
            = g a b x * (g b a x * h i a x) * gn i a b x := by
              rw [← mul_assoc (g a b x), hgcoc a b a x ⟨⟨hxa, hxc⟩, hxa⟩, hgaa a x hxa, one_mul]
          _ = g a b x * hc' i x * (gn i b a x * gn i a b x) := by
              rw [← h1]; simp only [mul_assoc]
          _ = g a b x * hc' i x := by
              rw [hco b a b x ⟨⟨hxc, hxa⟩, hxc⟩, hone b x hxc, mul_one]
      · rw [hh' i b hb]
        exact (hi a ha x hxV).2.2 b hb ((hV b).2.1 (interior_subset hxb))

end GaugePatching
