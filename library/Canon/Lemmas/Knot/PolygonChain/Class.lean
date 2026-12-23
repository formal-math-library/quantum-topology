/-
The isotopy class of the smooth links near a polygonal link.
-/
import Canon.Lemmas.Diagram.PolygonSmooth
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.PolygonChain.Reparam

/-!
# The smooth links of a polygonal link

Two realisations of an embedded polygonal link differ by a piecewise linear change of parameter,
so the smooth links near the realisations form one isotopy class.

## Main definitions and results

* `Knot.IsRoundedBy P L`: `L` is in the class of the polygonal link `P`.
* `Knot.IsRoundedBy.isotopic`, `Knot.exists_isRoundedBy`: the class exists and is unique.
* `Knot.IsRoundedBy.move`, `Knot.IsRoundedBy.of_move`: triangle moves keep it, in both directions.
* `Knot.IsRoundedBy.sublink`, `Knot.IsRoundedBy.of_isRotated`: sublinks and first vertices.
* `Knot.injOn_polygonPoint`: the polygons of an embedded link meet themselves nowhere.
* `Knot.isRoundedBy_ofFn`: the paths around vertex lists give the class.
-/

open scoped Manifold ContDiff

open PolyLink

namespace Knot

variable {n : ℕ}

/-- The smooth link `L` is in the class of the polygonal link `P`: the links near some realisation
of `P` are isotopic to `L`. -/
def IsRoundedBy (P : PolyLink n) (L : Link 𝓘(ℝ, R3) R3 n) : Prop :=
  ∃ B γ q, Realises P B γ q ∧ NearIso q L

namespace Realises

variable {P P' : PolyLink n} {B B' : Fin n → Set ℝ} {γ γ' : ℝ} {q q' : Fin n → ℝ → R3}

/-- The links near a realisation of an embedded polygonal link are isotopic to one link. -/
theorem exists_nearIso (h : Realises P B γ q) (hP : P.Embedded) :
    ∃ L : Link 𝓘(ℝ, R3) R3 n, NearIso q L := by
  have hinj := h.injective hP
  obtain ⟨δ, hδ, hloc⟩ : ∃ δ, 0 < δ ∧ ∀ i, LocDir (q i) δ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, one_pos, fun i => i.elim0⟩
    have hγ : 0 < γ := h.pos ⟨0, hn⟩
    exact ⟨γ / 2, half_pos hγ, fun i =>
      (h.pl i).locDir hγ h.lt_pi fun s t hst => (hinj i i s t hst).2⟩
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ => q)
    (fun i => (h.continuous i).comp continuous_snd) (fun _ => h.periodic) (fun _ => hinj)
    (half_pos hδ)
  have hρ : 0 < δ / 4 := by linarith
  have hε : 0 < c / 3 := by linarith
  obtain ⟨L, hL⟩ := Link.exists_isNear (fun i => h.continuous i) h.periodic hδ hinj hloc hρ hε
  exact ⟨L, δ / 4, hρ, c / 3, hε, fun L' hL' => Link.isotopic_of_isNear (half_pos hδ)
    (by linarith) (hfar ()) hloc (by linarith) L' L hL' hL⟩

/-- Two classes of one realisation are equal. -/
theorem isotopic_of_nearIso (h : Realises P B γ q) (hP : P.Embedded)
    {L L' : Link 𝓘(ℝ, R3) R3 n} (hL : NearIso q L) (hL' : NearIso q L') : L.IsotopicB L' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Link.isotopic_of_zero _ _
  obtain ⟨ρ, hρ, ε, hε, H⟩ := hL
  obtain ⟨ρ', hρ', ε', hε', H'⟩ := hL'
  have hγ : 0 < γ := h.pos ⟨0, hn⟩
  have hinj := h.injective hP
  obtain ⟨M, hM⟩ := Link.exists_isNear (fun i => h.continuous i) h.periodic (half_pos hγ) hinj
    (fun i => (h.pl i).locDir hγ h.lt_pi fun s t hst => (hinj i i s t hst).2)
    (lt_min hρ hρ') (lt_min hε hε')
  exact (H M (hM.mono (min_le_left _ _) (min_le_left _ _))).symm.trans
    (H' M (hM.mono (min_le_right _ _) (min_le_right _ _)))

/-- The break points of a component numbered so that the path passes its vertices in turn, from
the first one on. -/
theorem exists_enumeration (h : Realises P B γ q) {i : Fin n} (hl : 0 < (P i).length)
    (hnd : (P i).Nodup) :
    ∃ e : ℤ → ℝ, (∀ k, IsGap (B i) (e k) (e (k + 1))) ∧
      (∀ k, e (k + (P i).length) = e k + 2 * Real.pi) ∧
      (∀ k, q i (e k) = listCycle (P i) k) ∧ ∀ b ∈ B i, ∃ k, e k = b := by
  have hB := h.breaks i
  have hN : (0 : ℤ) < (P i).length := by exact_mod_cast hl
  have hedge : ∀ k : ℤ, (listCycle (P i) k, listCycle (P i) (k + 1)) ∈ edgeList (P i) := by
    intro k
    obtain ⟨r, hr, h1, h2, -⟩ := exists_listCycle_eq (P i) hl k
    rw [h1, h2, List.mem_iff_getElem]
    exact ⟨r, by rwa [length_edgeList], by simp [edgeList, List.getElem_rotate]⟩
  have hfun : ∀ (k : ℤ) (y : R3), (listCycle (P i) k, y) ∈ edgeList (P i) →
      y = listCycle (P i) (k + 1) := by
    intro k y hy
    obtain ⟨r, hr, h1, h2, -⟩ := exists_listCycle_eq (P i) hl k
    rw [h1, List.mem_iff_getElem] at hy
    obtain ⟨s, hs, he⟩ := hy
    simp only [edgeList, List.getElem_zip, List.getElem_rotate, Prod.mk.injEq] at he
    obtain rfl : s = r := (hnd.getElem_inj_iff).1 he.1
    rw [h2, ← he.2]
  choose nxt hnxtB hnxt hnxtmin using fun x => hB.exists_next x
  have hgap : ∀ x ∈ B i, IsGap (B i) x (nxt x) := fun x hx => ⟨hx, hnxtB x, hnxt x, by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy hyB
    linarith [hnxtmin x y hyB hy.1, hy.2]⟩
  obtain ⟨a₀, b₀, hg₀, hqa, -⟩ := h.edge_mem i _ (hedge 0)
  have hpow : ∀ r : ℕ, nxt^[r] a₀ ∈ B i ∧ q i (nxt^[r] a₀) = listCycle (P i) r := by
    intro r
    induction r with
    | zero => exact ⟨hg₀.1, by simpa using hqa⟩
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hnxtB _, ?_⟩
      have h1 := h.mem_edge i _ _ (hgap _ ih.1)
      rw [ih.2] at h1
      push_cast
      exact hfun r _ h1
  have hmono : StrictMono fun r : ℕ => nxt^[r] a₀ := strictMono_nat_of_lt_succ fun r => by
    rw [Function.iterate_succ_apply']
    exact hnxt _
  have hinj : ∀ r s : ℕ, q i (nxt^[r] a₀) = q i (nxt^[s] a₀) → ((P i).length : ℤ) ∣ (r : ℤ) - s := by
    intro r s hrs
    rw [(hpow r).2, (hpow s).2] at hrs
    obtain ⟨r', hr', e1, -, m, hm⟩ := exists_listCycle_eq (P i) hl r
    obtain ⟨s', hs', e2, -, m', hm'⟩ := exists_listCycle_eq (P i) hl s
    rw [e1, e2] at hrs
    obtain rfl : r' = s' := (hnd.getElem_inj_iff).1 hrs
    exact ⟨m - m', by rw [hm, hm']; ring⟩
  -- a period has as many break points as the component has vertices
  have hperN : nxt^[(P i).length] a₀ = a₀ + 2 * Real.pi := by
    have h0 : q i (nxt^[(P i).length] a₀) = q i a₀ := by
      rw [(hpow _).2, hqa]
      have := listCycle_add_length (P i) 0
      simpa using this
    obtain ⟨k, hk⟩ := h.inj_breaks i _ _ (hpow _).1 hg₀.1 h0
    have hk0 : (0 : ℝ) < k := by
      have h1 : a₀ < nxt^[(P i).length] a₀ := hmono hl
      nlinarith [Real.two_pi_pos]
    have hk1 : (1 : ℤ) ≤ k := by
      have : (0 : ℤ) < k := by exact_mod_cast hk0
      omega
    refine le_antisymm ?_ ?_
    · by_contra hcon
      push Not at hcon
      obtain ⟨j, hj⟩ : ∃ j, a₀ + 2 * Real.pi < nxt^[j] a₀ := ⟨_, hcon⟩
      classical
      have hex : ∃ j, a₀ + 2 * Real.pi ≤ nxt^[j] a₀ := ⟨j, hj.le⟩
      have hspec := Nat.find_spec hex
      have hle : Nat.find hex ≤ (P i).length := Nat.find_le hcon.le
      obtain ⟨j', hj'⟩ : ∃ j', Nat.find hex = j' + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
        rw [h0] at hspec
        simp at hspec
        linarith [Real.pi_pos]
      have hlt : nxt^[j'] a₀ < a₀ + 2 * Real.pi :=
        not_le.1 (Nat.find_min hex (by omega))
      rw [hj', Function.iterate_succ_apply'] at hspec
      have heq : nxt (nxt^[j'] a₀) = a₀ + 2 * Real.pi :=
        le_antisymm (hnxtmin _ _ (hB.add_mem _ hg₀.1) hlt) hspec
      have h1 : q i (nxt^[j' + 1] a₀) = q i (nxt^[0] a₀) := by
        rw [Function.iterate_succ_apply', heq, h.periodic i a₀, Function.iterate_zero_apply]
      obtain ⟨z, hz⟩ := hinj _ _ h1
      push_cast at hz
      have hz1 : (1 : ℤ) ≤ z := by nlinarith
      have hfin : Nat.find hex = (P i).length := by
        have : ((P i).length : ℤ) ≤ Nat.find hex := by rw [hj']; push_cast; nlinarith
        omega
      rw [← hfin, hj', Function.iterate_succ_apply', heq] at hcon
      exact lt_irrefl _ hcon
    · have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith [Real.two_pi_pos]
  refine ⟨fun k => nxt^[(k % (P i).length).toNat] a₀ +
    ((k / (P i).length : ℤ) : ℝ) * (2 * Real.pi), fun k => ?_, fun k => ?_, fun k => ?_,
    fun b hb => ?_⟩
  · have h0 := Int.emod_nonneg k hN.ne'
    have h1 := Int.emod_lt_of_pos k hN
    have h2 := Int.emod_add_mul_ediv k (P i).length
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h0
    have hg := (hgap _ (hpow r).1).shift hB (k / (P i).length)
    rw [← Function.iterate_succ_apply' nxt r a₀] at hg
    rcases (show r + 1 < (P i).length ∨ r + 1 = (P i).length by omega) with hlt | heq
    · have e2 : (k + 1) % ((P i).length : ℤ) = ((r + 1 : ℕ) : ℤ) ∧
          (k + 1) / ((P i).length : ℤ) = k / (P i).length :=
        ((Int.ediv_emod_unique hN).2 ⟨by push_cast; linarith, by positivity,
          by exact_mod_cast hlt⟩).symm
      show IsGap (B i) (nxt^[(k % (P i).length).toNat] a₀ + _)
        (nxt^[((k + 1) % (P i).length).toNat] a₀ + _)
      rw [hr, e2.1, e2.2, Int.toNat_natCast, Int.toNat_natCast]
      exact hg
    · have e2 : (k + 1) % ((P i).length : ℤ) = ((0 : ℕ) : ℤ) ∧
          (k + 1) / ((P i).length : ℤ) = k / (P i).length + 1 := by
        have : ((r : ℤ) + 1) = (P i).length := by exact_mod_cast heq
        exact ((Int.ediv_emod_unique hN).2 ⟨by linarith, le_rfl,
          by exact_mod_cast hl⟩).symm
      show IsGap (B i) (nxt^[(k % (P i).length).toNat] a₀ + _)
        (nxt^[((k + 1) % (P i).length).toNat] a₀ + _)
      rw [hr, e2.1, e2.2, Int.toNat_natCast, Int.toNat_natCast, Function.iterate_zero_apply]
      rw [Nat.succ_eq_add_one, heq, hperN] at hg
      convert hg using 1
      push_cast
      ring
  · show nxt^[((k + (P i).length) % (P i).length).toNat] a₀ + _ = _
    rw [Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hN.ne']
    push_cast
    ring
  · show q i (_ + _) = _
    rw [(h.periodic i).int_mul _ _, (hpow _).2]
    unfold listCycle
    rw [Int.toNat_of_nonneg (Int.emod_nonneg k hN.ne'), Int.emod_emod_of_dvd _ (dvd_refl _)]
  · obtain ⟨r, hr, he⟩ := List.mem_iff_getElem.1 (h.apply_mem hb)
    have h1 : q i b = q i (nxt^[r] a₀) := by rw [(hpow r).2, listCycle_natCast _ r hr, he]
    obtain ⟨k, hk⟩ := h.inj_breaks i _ _ hb (hpow r).1 h1
    refine ⟨r + k * (P i).length, ?_⟩
    have e : ((r : ℤ) + k * (P i).length) / ((P i).length : ℤ) = k ∧
        ((r : ℤ) + k * (P i).length) % ((P i).length : ℤ) = r :=
      (Int.ediv_emod_unique hN).2 ⟨by ring, by positivity, by exact_mod_cast hr⟩
    show nxt^[(((r : ℤ) + k * (P i).length) % (P i).length).toNat] a₀ + _ = _
    rw [e.1, e.2, Int.toNat_natCast]
    linarith

/-- Two realisations of a component differ by a change of parameter with bounded rates. -/
theorem exists_comp (h : Realises P B γ q) (h' : Realises P B' γ' q') {i : Fin n}
    (hl : 0 < (P i).length) (hnd : (P i).Nodup) :
    ∃ φ : ℝ → ℝ, (∀ x, φ (x + 2 * Real.pi) = φ x + 2 * Real.pi) ∧
      (∀ x y, x ≤ y → γ / (2 * Real.pi) * (y - x) ≤ φ y - φ x ∧
        φ y - φ x ≤ 2 * Real.pi / γ' * (y - x)) ∧ ∀ x, q' i x = q i (φ x) := by
  obtain ⟨e, he, heN, hqe, -⟩ := h.exists_enumeration hl hnd
  obtain ⟨e', he', heN', hqe', hsurj⟩ := h'.exists_enumeration hl hnd
  have hB := h.breaks i
  have hB' := h'.breaks i
  have hπ := Real.two_pi_pos
  have hmono' : StrictMono e' := strictMono_int_of_lt_succ fun k => (he' k).2.2.1
  obtain ⟨f, hf, hf0⟩ : ∃ f : ℝ → ℝ, (∀ k, f (e' k) = e k - e' k) ∧
      ∀ x, (¬ ∃ k, e' k = x) → f x = 0 :=
    ⟨Function.extend e' (fun k => e k - e' k) 0, fun k => hmono'.injective.extend_apply _ _ k,
      fun x hx => Function.extend_apply' _ _ _ hx⟩
  have hfper : Function.Periodic f (2 * Real.pi) := by
    intro x
    by_cases hx : ∃ k, e' k = x
    · obtain ⟨k, rfl⟩ := hx
      rw [← heN' k, hf, hf, heN, heN']
      ring
    · rw [hf0 x hx, hf0]
      rintro ⟨k, hk⟩
      refine hx ⟨k - (P i).length, ?_⟩
      have := heN' (k - (P i).length)
      rw [sub_add_cancel] at this
      linarith
  obtain ⟨τ, hτper, hτB, hτpl⟩ := hB'.exists_interpolation f hfper
  have hτk : ∀ k, τ (e' k) = e k - e' k := fun k => by rw [hτB _ (he' k).1, hf]
  -- the change of parameter is affine from one break point to the next
  have haff : ∀ k x, e' k ≤ x → x ≤ e' (k + 1) →
      x + τ x = e k + (x - e' k) / (e' (k + 1) - e' k) * (e (k + 1) - e k) := by
    intro k x h1 h2
    have hne : e' (k + 1) - e' k ≠ 0 := (sub_pos.2 (he' k).2.2.1).ne'
    rw [hτpl.2 _ _ (he' k).2.2.1 (he' k).2.2.2 x ⟨h1, h2⟩, hτk, hτk, smul_eq_mul]
    field_simp
    ring
  have hex : ∀ x, ∃ k, e' k ≤ x ∧ x < e' (k + 1) := by
    intro x
    obtain ⟨a, b, hg, ha, hb⟩ := hB'.exists_gap x
    obtain ⟨k, rfl⟩ := hsurj a hg.1
    exact ⟨k, ha, (he' k).eq_of_left hg ▸ hb⟩
  refine ⟨fun x => x + τ x, fun x => ?_, fun x y hxy => ?_, fun x => ?_⟩
  · show x + 2 * Real.pi + τ (x + 2 * Real.pi) = x + τ x + 2 * Real.pi
    rw [hτper x]
    ring
  · have key : ∀ a b : ℝ, a ≤ b → ∀ g : ℝ → ℝ,
        (∀ k s t, e' k ≤ s → s ≤ t → t ≤ e' (k + 1) → g s ≤ g t) → g a ≤ g b := by
      intro a b hab g hg
      obtain ⟨k, hk1, hk2⟩ := hex a
      obtain ⟨l, hl1, hl2⟩ := hex b
      have hkl : k ≤ l := by
        by_contra hcon
        push Not at hcon
        have : e' (l + 1) ≤ e' k := hmono'.monotone hcon
        linarith
      rcases hkl.eq_or_lt with rfl | hlt
      · exact hg k a b hk1 hab hl2.le
      · have hchain : ∀ j : ℕ, g a ≤ g (e' (k + 1 + j)) := by
          intro j
          induction j with
          | zero => simpa using hg k a _ hk1 hk2.le le_rfl
          | succ j ih =>
            refine ih.trans ?_
            push_cast
            rw [← add_assoc]
            exact hg _ _ _ le_rfl (hmono'.monotone (by omega)) le_rfl
        obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ l - (k + 1) by omega)
        have h3 := hchain j
        rw [← hj, add_sub_cancel] at h3
        exact h3.trans (hg l _ b le_rfl hl1 hl2.le)
    have hslope : ∀ k, γ / (2 * Real.pi) ≤ (e (k + 1) - e k) / (e' (k + 1) - e' k) ∧
        (e (k + 1) - e k) / (e' (k + 1) - e' k) ≤ 2 * Real.pi / γ' := by
      intro k
      have h1 := (he k).gap_le hB
      have h2 := (he k).le_two_pi hB
      have h3 := (he' k).gap_le hB'
      have h4 := (he' k).le_two_pi hB'
      constructor
      · exact div_le_div₀ (by linarith [hB.pos]) h1 (by linarith [hB'.pos]) (by linarith)
      · exact div_le_div₀ hπ.le (by linarith) hB'.pos h3
    have hdiff : ∀ k s t, e' k ≤ s → s ≤ t → t ≤ e' (k + 1) → (t + τ t) - (s + τ s) =
        (e (k + 1) - e k) / (e' (k + 1) - e' k) * (t - s) := by
      intro k s t h1 h2 h3
      rw [haff k t (h1.trans h2) h3, haff k s h1 (h2.trans h3)]
      ring
    constructor
    · have := key x y hxy (fun z => z + τ z - γ / (2 * Real.pi) * z) fun k s t h1 h2 h3 => by
        have := hdiff k s t h1 h2 h3
        nlinarith [mul_le_mul_of_nonneg_right (hslope k).1 (sub_nonneg.2 h2)]
      linarith
    · have := key x y hxy (fun z => 2 * Real.pi / γ' * z - (z + τ z)) fun k s t h1 h2 h3 => by
        have := hdiff k s t h1 h2 h3
        nlinarith [mul_le_mul_of_nonneg_right (hslope k).2 (sub_nonneg.2 h2)]
      linarith
  · obtain ⟨k, hk1, hk2⟩ := hex x
    have hpos := sub_pos.2 (he' k).2.2.1
    have hd := sub_pos.2 (he k).2.2.1
    have hu0 : 0 ≤ (x - e' k) / (e' (k + 1) - e' k) := div_nonneg (by linarith) hpos.le
    have hu1 : (x - e' k) / (e' (k + 1) - e' k) ≤ 1 := (div_le_one hpos).2 (by linarith)
    show q' i x = q i (x + τ x)
    rw [haff k x hk1 hk2.le, h.apply_of_gap (he k) (le_add_of_nonneg_right (mul_nonneg hu0 hd.le))
      (by nlinarith), h'.apply_of_gap (he' k) hk1 hk2.le, hqe, hqe, hqe', hqe',
      add_sub_cancel_left, mul_div_assoc, div_self hd.ne', mul_one]

/-- The links near one realisation are the links near every other one. -/
theorem nearIso_of_realises (h : Realises P B γ q) (h' : Realises P B' γ' q') (hP : P.Embedded)
    {L : Link 𝓘(ℝ, R3) R3 n} (hL : NearIso q' L) : NearIso q L := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ => Link.isotopic_of_zero _ _⟩
  choose φ hφ hrate hcomp using fun i =>
    h.exists_comp h' (i := i) (by have := hP.three_le i; omega) (hP.nodup i)
  have e : q' = fun i x => q i (φ i x) := funext fun i => funext fun x => hcomp i x
  rw [e] at hL
  exact hL.of_comp (fun i => h.continuous i) h.periodic
    (div_pos (h.pos ⟨0, hn⟩) Real.two_pi_pos) (fun i x y hxy => (hrate i x y hxy).1)
    (fun i x y hxy => (hrate i x y hxy).2) hφ

/-- A realisation does not see the first vertices of the components. -/
theorem of_isRotated (h : Realises P B γ q) (hr : ∀ i, (P i).IsRotated (P' i)) :
    Realises P' B γ q :=
  ⟨h.lt_pi, h.breaks, h.pl, h.periodic,
    fun i e he => h.edge_mem i e ((mem_edgeList_of_isRotated (hr i)).2 he),
    fun i a b hg => (mem_edgeList_of_isRotated (hr i)).1 (h.mem_edge i a b hg), h.inj_breaks⟩

end Realises

namespace IsRoundedBy

variable {P P' : PolyLink n} {L L' : Link 𝓘(ℝ, R3) R3 n}

/-- The class of an embedded polygonal link is one isotopy class. -/
theorem isotopic (h : IsRoundedBy P L) (h' : IsRoundedBy P L') (hP : P.Embedded) :
    L.IsotopicB L' := by
  obtain ⟨B, γ, q, hR, hL⟩ := h
  obtain ⟨B', γ', q', hR', hL'⟩ := h'
  exact hR.isotopic_of_nearIso hP hL (hR.nearIso_of_realises hR' hP hL')

/-- The class is closed under isotopy. -/
theorem trans_isotopic (h : IsRoundedBy P L) (hL : L.IsotopicB L') : IsRoundedBy P L' := by
  obtain ⟨B, γ, q, hR, hN⟩ := h
  exact ⟨B, γ, q, hR, hN.isotopic hL⟩

/-- The class does not see the first vertices. -/
theorem of_isRotated (h : IsRoundedBy P L) (hr : ∀ i, (P i).IsRotated (P' i)) :
    IsRoundedBy P' L := by
  obtain ⟨B, γ, q, hR, hN⟩ := h
  exact ⟨B, γ, q, hR.of_isRotated hr, hN⟩

/-- A triangle move keeps the class. -/
theorem move (h : IsRoundedBy P L) (hP : P.Embedded) (hm : Move P P') : IsRoundedBy P' L := by
  obtain ⟨B, γ, q, hR, hN⟩ := h
  exact hR.move hP hm hN

/-- The inverse of a triangle move keeps the class, given a realisation of the smaller link. -/
theorem of_move (h : IsRoundedBy P' L) (hP : P.Embedded) (hm : Move P P') {L₀}
    (h₀ : IsRoundedBy P L₀) : IsRoundedBy P L :=
  h₀.trans_isotopic ((h₀.move hP hm).isotopic h (hm.embedded hP))

/-- The class of a sublink is the sublink of the class. -/
theorem sublink {m : ℕ} (h : IsRoundedBy P L) (hP : P.Embedded) (f : Fin m ↪ Fin n) :
    IsRoundedBy (fun j => P (f j)) (L.sublink f) := by
  obtain ⟨B, γ, q, hR, ρ, hρ, ε, hε, H⟩ := h
  have hR' : Realises (fun j => P (f j)) (fun j => B (f j)) γ fun j => q (f j) :=
    ⟨hR.lt_pi, fun j => hR.breaks _, fun j => hR.pl _, fun j => hR.periodic _,
      fun j => hR.edge_mem _, fun j => hR.mem_edge _, fun j => hR.inj_breaks _⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨_, _, _, hR', 1, one_pos, 1, one_pos, fun _ _ => Link.isotopic_of_zero _ _⟩
  have hinj : ∀ i j s t, q (f i) s = q (f j) t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun i j s t hst => ⟨f.injective (hR.injective hP _ _ s t hst).1,
      (hR.injective hP _ _ s t hst).2⟩
  have hE : PolyLink.Embedded fun j => P (f j) :=
    hR'.embedded hinj (fun j => hP.three_le _) fun j => hP.nodup _
  obtain ⟨M₀, ρ₀, hρ₀, ε₀, hε₀, H₀⟩ := hR'.exists_nearIso hE
  have hγ : 0 < γ := hR.pos (f ⟨0, hm⟩)
  have hinjP := hR.injective hP
  obtain ⟨M, hM⟩ := Link.exists_isNear (fun i => hR.continuous i) hR.periodic (half_pos hγ) hinjP
    (fun i => (hR.pl i).locDir hγ hR.lt_pi fun s t hst => (hinjP i i s t hst).2)
    (lt_min hρ hρ₀) (lt_min hε hε₀)
  have h2 := H₀ (M.sublink f)
    ⟨fun j t => (hM.1 (f j) t).trans (min_le_right _ _), fun j x w m' hm' hmono =>
      hM.2 (f j) x w m' hm' (hmono.mono (by linarith [min_le_right ρ ρ₀])
        (by linarith [min_le_right ρ ρ₀]))⟩
  exact ⟨_, _, _, hR', ρ₀, hρ₀, ε₀, hε₀, fun L' hL' => ((H₀ L' hL').trans h2.symm).trans
    ((H M (hM.mono (min_le_left _ _) (min_le_left _ _))).sublink f)⟩

end IsRoundedBy

/-- The list of the edges of a vertex list. -/
theorem edgeList_ofFn' {m : ℕ} (v : Fin (m + 1) → R3) :
    edgeList (List.ofFn v) = List.ofFn fun r => (v r, v (r + 1)) := by
  refine List.ext_getElem (by simp [length_edgeList]) fun r h1 h2 => ?_
  simp only [edgeList, List.getElem_zip, List.getElem_rotate, List.getElem_ofFn, Prod.mk.injEq,
    true_and]
  congr 1
  simp [Fin.ext_iff, Fin.val_add]

/-- The edges of a vertex list. -/
theorem ofFn_edge {m : ℕ} (v : Fin (m + 1) → R3) (r : Fin (m + 1)) :
    (v r, v (r + 1)) ∈ edgeList (List.ofFn v) := by
  rw [edgeList_ofFn']
  exact List.mem_ofFn.2 ⟨r, rfl⟩

/-- The paths around vertex lists give the class of their polygonal link. -/
theorem isRoundedBy_ofFn {m : Fin n → ℕ} {v : (i : Fin n) → Fin (m i + 1) → R3}
    (hv : ∀ i, Function.Injective (v i)) {L : Link 𝓘(ℝ, R3) R3 n}
    (hL : NearIso (fun i => Diagram.polygonLoop (v i)) L) :
    IsRoundedBy (fun i => List.ofFn (v i)) L := by
  have hπ := Real.pi_pos
  obtain ⟨γ, hγ, hγle⟩ := exists_pos_forall_le_of_finite
    (fun i => 2 * Real.pi / ((m i : ℝ) + 1)) fun i => by positivity
  obtain ⟨γ₀, hγ₀, hγ₀le, hγ₀π⟩ : ∃ γ₀, 0 < γ₀ ∧ γ₀ ≤ γ ∧ γ₀ < Real.pi :=
    ⟨min γ (Real.pi / 2), lt_min hγ (half_pos hπ), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hπ)⟩
  have hset : ∀ i, Diagram.polygonBreaks (m i) =
      {x : ℝ | ∃ k : ℤ, x = 2 * Real.pi * k / ((m i + 1 : ℕ) : ℝ)} := by
    intro i
    ext x
    simp [Diagram.polygonBreaks, Diagram.polygonAngle, eq_comm]
  have hb : ∀ i, IsBreakSet (Diagram.polygonBreaks (m i)) γ₀ := fun i => by
    rw [hset]
    exact (isBreakSet_vertices (Nat.succ_pos _)).mono hγ₀ ((hγ₀le.trans (hγle i)).trans
      (le_of_eq (by push_cast; ring)))
  have hval : ∀ i (k : ℤ), ∃ r : Fin (m i + 1),
      Diagram.polygonLoop (v i) (Diagram.polygonAngle (m i) k) = v i r ∧
      Diagram.polygonLoop (v i) (Diagram.polygonAngle (m i) (k + 1 : ℤ)) = v i (r + 1) ∧
      ∃ z : ℤ, (k : ℤ) = r + z * ((m i : ℤ) + 1) := by
    intro i k
    refine ⟨Diagram.polygonEdgeAt (m i) k, ?_, ?_, k / ((m i : ℤ) + 1), ?_⟩
    · simp [Diagram.polygonLoop_polygonAngle, Diagram.polygonRun_eq]
    · have h1 := Diagram.polygonRun_of_floor_le (v i) (k : ℝ) (x := ((k + 1 : ℤ) : ℝ))
        (by simp) (by simp)
      rw [Diagram.polygonLoop_polygonAngle, h1]
      simp
    · have := Int.emod_add_mul_ediv k ((m i : ℤ) + 1)
      rw [Diagram.polygonEdgeAt_coe, Int.floor_intCast]
      linarith
  have hedge : ∀ i (r : Fin (m i + 1)), (v i r, v i (r + 1)) ∈ edgeList (List.ofFn (v i)) := by
    intro i r
    exact ofFn_edge (v i) r
  have hangle : ∀ i (k : ℤ), Diagram.polygonAngle (m i) k =
      2 * Real.pi * k / ((m i + 1 : ℕ) : ℝ) := fun i k => by simp [Diagram.polygonAngle]
  refine ⟨fun i => Diagram.polygonBreaks (m i), γ₀, _, ⟨hγ₀π, hb,
    fun i => (Diagram.isPLPath_polygonLoop (v i)).mono (hγ₀le.trans (hγle i)),
    fun i => Diagram.polygonLoop_periodic (v i), fun i e he => ?_, fun i a b hg => ?_,
    fun i a b ha hb' hab => ?_⟩, hL⟩
  · rw [edgeList_ofFn', List.mem_ofFn] at he
    obtain ⟨⟨r, hr'⟩, rfl⟩ := he
    have hg := isGap_vertices (N := m i + 1) (Nat.succ_pos _) (r : ℤ)
    rw [← hset, ← hangle, show (((r : ℤ) : ℝ) + 1) = (((r : ℤ) + 1 : ℤ) : ℝ) by push_cast; ring,
      ← hangle] at hg
    refine ⟨_, _, hg, ?_⟩
    obtain ⟨r', h1, h2, z, hz⟩ := hval i r
    have hz0 : z = 0 := by
      have := r'.isLt
      nlinarith
    rw [hz0, zero_mul, add_zero] at hz
    obtain rfl : r = (r' : ℕ) := by exact_mod_cast hz
    exact ⟨h1.trans rfl, h2.trans rfl⟩
  · rw [hset] at hg
    obtain ⟨k, rfl, rfl⟩ := exists_of_isGap_vertices (Nat.succ_pos _) hg
    rw [show ((k : ℝ) + 1) = ((k + 1 : ℤ) : ℝ) by push_cast; ring, ← hangle, ← hangle]
    obtain ⟨r, h1, h2, -⟩ := hval i k
    rw [h1, h2]
    exact hedge i r
  · obtain ⟨k, rfl⟩ := ha
    obtain ⟨k', rfl⟩ := hb'
    obtain ⟨r, h1, -, z, hz⟩ := hval i k
    obtain ⟨r', h1', -, z', hz'⟩ := hval i k'
    rw [h1, h1'] at hab
    obtain rfl := hv i hab
    refine ⟨z - z', ?_⟩
    have e : (k : ℝ) = k' + (z - z' : ℤ) * ((m i : ℝ) + 1) := by
      have : k = k' + (z - z') * ((m i : ℤ) + 1) := by linarith
      exact_mod_cast this
    show Diagram.polygonAngle (m i) k - Diagram.polygonAngle (m i) k' = _
    rw [e, Diagram.polygonAngle_add_int_mul]
    ring

/-- The polygons of an embedded polygonal link meet themselves nowhere. -/
theorem injOn_polygonPoint {m : Fin n → ℕ} {v : (i : Fin n) → Fin (m i + 1) → R3}
    (hv : ∀ i, Function.Injective (v i))
    (hP : PolyLink.Embedded fun i => List.ofFn (v i)) :
    Set.InjOn (Diagram.polygonPoint v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) := by
  rintro ⟨⟨i, a⟩, s⟩ ⟨-, hs⟩ ⟨⟨j, b⟩, t⟩ ⟨-, ht⟩ he
  have hmem : ∀ (i : Fin n) (a : Fin (m i + 1)),
      (v i a, v i (a + 1)) ∈ edges (fun i => List.ofFn (v i)) := fun i a => ⟨i, ofFn_edge (v i) a⟩
  simp only [Diagram.polygonPoint, Knot.polygonPath] at he
  by_cases heq : (v i a, v i (a + 1)) = (v j b, v j (b + 1))
  · have h1 := (Prod.mk.inj heq).1
    obtain rfl : i = j := by
      by_contra hij
      exact hP.disjoint i j hij (v i a) (List.mem_ofFn.2 ⟨a, rfl⟩) (by rw [h1]; exact List.mem_ofFn.2 ⟨b, rfl⟩)
    obtain rfl := hv i h1
    have hne := hP.fst_ne_snd (hmem i a)
    have : s = t := AffineMap.lineMap_injective ℝ hne he
    rw [this]
  · exfalso
    have h1 := hP.inter _ (hmem i a) _ (hmem j b) heq (AffineMap.lineMap (v i a) (v i (a + 1)) s)
      (segment_eq_image_lineMap ℝ (v i a) (v i (a + 1)) ▸ ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩)
      (he ▸ segment_eq_image_lineMap ℝ (v j b) (v j (b + 1)) ▸ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
    have hs0 : s = 0 := eq_zero_of_mem_endpoints (A := v i a) (B := v i (a + 1))
      (by rw [AffineMap.lineMap_apply_module']; exact add_comm _ _) hs.2
      (hP.fst_ne_snd (hmem i a)) h1.1
    have ht0 : t = 0 := eq_zero_of_mem_endpoints (A := v j b) (B := v j (b + 1))
      (by rw [he, AffineMap.lineMap_apply_module']; exact add_comm _ _) ht.2
      (hP.fst_ne_snd (hmem j b)) h1.2
    rw [hs0, ht0, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_zero] at he
    obtain rfl : i = j := by
      by_contra hij
      exact hP.disjoint i j hij (v i a) (List.mem_ofFn.2 ⟨a, rfl⟩) (by rw [he]; exact List.mem_ofFn.2 ⟨b, rfl⟩)
    exact heq (by rw [hv i he])

/-- Every embedded polygonal link has a class. -/
theorem exists_isRoundedBy {P : PolyLink n} (hP : P.Embedded) :
    ∃ L : Link 𝓘(ℝ, R3) R3 n, IsRoundedBy P L := by
  have hlen : ∀ i, (P i).length - 1 + 1 = (P i).length := fun i => by
    have := hP.three_le i
    omega
  let v : (i : Fin n) → Fin ((P i).length - 1 + 1) → R3 := fun i j => (P i).get (j.cast (hlen i))
  have hv : ∀ i, Function.Injective (v i) := fun i =>
    (hP.nodup i).injective_get.comp (Fin.cast_injective _)
  have hPv : (fun i => List.ofFn (v i)) = P := by
    funext i
    apply List.ext_getElem (by simp [hlen i])
    intro j hj hj'
    rw [List.getElem_ofFn]
    simp [v]
  have hinj := injOn_polygonPoint hv (hPv.symm ▸ hP)
  obtain ⟨ρ, hρ, ε, hε, H⟩ := Diagram.PD.exists_forall_isotopic_of_isNear_polygonLoop hinj
  obtain ⟨δ, hδ, hloc⟩ := Diagram.exists_locDir_polygonLoop hinj
  obtain ⟨L, hL⟩ := Link.exists_isNear
    (fun i => Diagram.continuous_polygonLoop (v i)) (fun i => Diagram.polygonLoop_periodic (v i))
    hδ (Diagram.polygonLoop_injective hinj) hloc hρ hε
  refine ⟨L, ?_⟩
  have := isRoundedBy_ofFn (v := v) hv
    ⟨ρ, hρ, ε, hε, fun L' hL' => H L' L hL' hL⟩
  rwa [hPv] at this

end Knot
