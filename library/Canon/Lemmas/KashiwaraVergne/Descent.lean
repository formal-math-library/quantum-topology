import Canon.Lemmas.KashiwaraVergne.BaseChangeTuple
import Canon.Lemmas.KashiwaraVergne.TorsorStep
import Canon.Lemmas.KashiwaraVergne.Linearisation
import Canon.Lemmas.KashiwaraVergne.LinearisationJac
import Canon.Lemmas.KashiwaraVergne.DufloCocycle
import Canon.Lemmas.StrandChord.RationalPart

/-!
# Descent of symmetric solutions of the Kashiwara–Vergne problem

A symmetric solution of the generalized Kashiwara–Vergne problem over the complex numbers gives
one over the rational numbers, hence over every field of characteristic zero.

The descent runs degree by degree. Let `ι : K → L` be an inclusion of fields with an additive
retraction `ρ : L → K`. Given a tuple `u` over `K` and a symmetric solution `exp w` over `L`
that agree up to degree `n`, the term `v` of degree `n + 1` of `w - u` satisfies three linear
equations whose right-hand sides have coefficients in `K`: the linearised first
Kashiwara–Vergne equation, the linearised closedness of the cocycle `j`, and the linearised
symmetry. Hence `g = ρ(v) - v` solves the homogeneous equations: it is an infinitesimal
symmetry of the problem, `exp w` times `exp g` is again a symmetric solution, and it agrees with
`u + ρ(v)` up to degree `n + 1`. The limit of the tuples over `K` so obtained is a symmetric
solution, since the three conditions are closed.

## Main results

* `KV.exists_descent_step`: one step of the induction.
* `KV.exists_symmetric_solution_of_retraction`: descent along a retraction of the coefficients.
* `KV.isSolution_mapTuple`, `KV.exists_symmetric_solution_of_ringHom`: change of coefficients.
* `KV.exists_symmetric_solution_of_complex`: from the complex numbers to every field of
  characteristic zero.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

section

/-- Sequences built step by step: if every state good at stage `n` has a successor good at stage
`n + 1` and related to it, there is a sequence of good states with consecutive members
related. -/
private theorem exists_seq_of_step {α : Type*} (P : ℕ → α → Prop) (R : ℕ → α → α → Prop)
    (h0 : ∃ a, P 0 a) (hstep : ∀ n a, P n a → ∃ b, P (n + 1) b ∧ R n a b) :
    ∃ f : ℕ → α, (∀ n, P n (f n)) ∧ ∀ n, R n (f n) (f (n + 1)) := by
  classical
  choose! g hg using hstep
  obtain ⟨a0, ha0⟩ := h0
  let f : ℕ → α := fun n => Nat.rec a0 (fun k a => g k a) n
  have hf : ∀ n, P n (f n) := by
    intro n
    induction n with
    | zero => exact ha0
    | succ k ih => exact (hg k _ ih).1
  exact ⟨f, hf, fun n => (hg n _ (hf n)).2⟩

variable {K L : Type*} [Field K] [Field L]

/-- A tangential derivation that vanishes on the generators is zero. -/
private theorem tupleDer_eq_zero_of_gen {n : ℕ} {a : Fin n → Ass K (Fin n)}
    (h : ∀ k, tupleDer a (gen k) = 0) : tupleDer a = 0 := by
  rw [← tupleDer_zero]
  refine tupleDer_congr fun k => ?_
  have hk := h k
  rw [tupleDer_gen] at hk
  rw [hk, Pi.zero_apply, mul_zero, zero_mul, sub_zero]

/-- Applying a retraction of the coefficients and going back fixes the value on a generator of
the tangential derivation of a tuple, if this value comes from the smaller field. -/
private theorem tupleDer_mapTuple_mapTuple_gen (ι : K →+* L) (ρ : L →+ K)
    (v : Fin 2 → Ass L (Fin 2)) (k : Fin 2) :
    tupleDer (mapTuple ι.toAddMonoidHom (mapTuple ρ v)) (gen k) =
      mapCoeff ι.toAddMonoidHom (mapCoeff ρ (tupleDer v (gen k))) := by
  rw [mapCoeff_tupleDer_gen ρ, mapCoeff_tupleDer_gen ι.toAddMonoidHom]

/-- The generators have no constant term. -/
private theorem coeff_nil_gen {X : Type*} (x : X) : coeff [] (gen x : Ass K X) = 0 :=
  mem_degreeGE_one_iff.mp (gen_mem_degreeGE_one x)

/-- A ring homomorphism of the coefficients fixes `x + y`. -/
private theorem mapCoeff_gen_add_gen (ι : K →+* L) :
    mapCoeff ι.toAddMonoidHom (gen 0 + gen 1 : Ass K (Fin 2)) = gen 0 + gen 1 := by
  rw [AddMonoidHom.map_add, Ass.mapCoeff_gen (map_one ι), Ass.mapCoeff_gen (map_one ι)]

variable [CharZero K] [CharZero L]

/-- A ring homomorphism of the coefficients fixes the Campbell–Hausdorff series. -/
private theorem mapCoeff_ch_gen (ι : K →+* L) :
    mapCoeff ι.toAddMonoidHom (ch (gen 0) (gen 1) : Ass K (Fin 2)) = ch (gen 0) (gen 1) := by
  rw [Ass.mapCoeff_ch ι (f := gen 0) (g := gen 1) (coeff_nil_gen 0) (coeff_nil_gen 1),
    Ass.mapCoeff_gen (map_one ι), Ass.mapCoeff_gen (map_one ι)]

/-- A solution has a closed cocycle, for a tuple with a proof of membership. -/
private theorem mk_chDeltaTwo_jacRep_of_isSolution' {w : Fin 2 → Ass K (Fin 2)}
    (hw : w ∈ tder K 2) (h : IsSolution ⟨w, hw⟩) : tr.mk (chDeltaTwo (jacRep w)) = 0 :=
  mk_chDeltaTwo_jacRep_of_isSolution (w := ⟨w, hw⟩) h

/-- One step of the descent: a tuple `u` over the small field and a symmetric solution `w` over
the large field that agree up to degree `n` can be corrected, `u` by a homogeneous tuple of
degree `n + 1` and `w` by an infinitesimal symmetry, so as to agree up to degree `n + 1`. -/
theorem exists_descent_step (ι : K →+* L) (ρ : L →+ K) (hρ : ∀ a, ρ (ι a) = a) {n : ℕ}
    {u : Fin 2 → Ass K (Fin 2)} {w : Fin 2 → Ass L (Fin 2)} (hu : u ∈ tder K 2)
    (hw : w ∈ tder L 2) (hsol : IsSolution ⟨w, hw⟩) (hτ : tau (tanExp w) = tanExp w)
    (h : w - mapTuple ι.toAddMonoidHom u ∈ tupleDegGE L 2 (n + 1)) :
    ∃ (u' : Fin 2 → Ass K (Fin 2)) (w' : Fin 2 → Ass L (Fin 2)) (_ : u' ∈ tder K 2)
      (hw' : w' ∈ tder L 2), IsSolution ⟨w', hw'⟩ ∧ tau (tanExp w') = tanExp w' ∧
        w' - mapTuple ι.toAddMonoidHom u' ∈ tupleDegGE L 2 (n + 2) ∧
        u' - u ∈ tupleDegGE K 2 (n + 1) := by
  have hι1 : ι.toAddMonoidHom 1 = 1 := map_one ι
  have hρι : ∀ a, ρ (ι.toAddMonoidHom a) = a := hρ
  have hu₁ : mapTuple ι.toAddMonoidHom u ∈ tder L 2 := mapTuple_mem_tder _ hu
  have hvt : homTuple (n + 1) (w - mapTuple ι.toAddMonoidHom u) ∈ tder L 2 :=
    homTuple_mem_tder (K := L) (a := w - mapTuple ι.toAddMonoidHom u)
      ((tder L 2).sub_mem hw hu₁) (n + 1)
  have hvh : homTuple (n + 1) (w - mapTuple ι.toAddMonoidHom u) ∈ tupleHom L 2 (n + 1) :=
    homTuple_mem_tupleHom (K := L) (n + 1) (w - mapTuple ι.toAddMonoidHom u)
  generalize hv : homTuple (n + 1) (w - mapTuple ι.toAddMonoidHom u) = v at hvt hvh
  have hv₀t : mapTuple ρ v ∈ tder K 2 := mapTuple_mem_tder ρ hvt
  have hv₀h : mapTuple ρ v ∈ tupleHom K 2 (n + 1) := mapTuple_mem_tupleHom ρ hvh
  have hgt : mapTuple ι.toAddMonoidHom (mapTuple ρ v) - v ∈ tder L 2 :=
    (tder L 2).sub_mem (mapTuple_mem_tder ι.toAddMonoidHom hv₀t) hvt
  have hgh : mapTuple ι.toAddMonoidHom (mapTuple ρ v) - v ∈ tupleHom L 2 (n + 1) :=
    (tupleHom L 2 (n + 1)).sub_mem (mapTuple_mem_tupleHom ι.toAddMonoidHom hv₀h) hvh
  -- the correction kills `x + y`
  have hsp : tupleDer (mapTuple ι.toAddMonoidHom (mapTuple ρ v) - v) (gen 0 + gen 1) = 0 := by
    have hL1 := tupleDer_homTuple_sub_apply_add hw hu₁ h hsol.1
    rw [hv] at hL1
    have hA : ch (gen 0) (gen 1) - tanExp (mapTuple ι.toAddMonoidHom u) (gen 0 + gen 1) =
        mapCoeff ι.toAddMonoidHom (ch (gen 0) (gen 1) - tanExp u (gen 0 + gen 1)) := by
      rw [AddMonoidHom.map_sub, mapCoeff_ch_gen, mapCoeff_tanExp, mapCoeff_gen_add_gen]
    rw [hA, ← Ass.mapCoeff_homComp] at hL1
    have e2 : tupleDer (mapTuple ι.toAddMonoidHom (mapTuple ρ v)) (gen 0 + gen 1) =
        mapCoeff ι.toAddMonoidHom (mapCoeff ρ (tupleDer v (gen 0 + gen 1))) := by
      rw [LinearMap.map_add, LinearMap.map_add, tupleDer_mapTuple_mapTuple_gen ι ρ,
        tupleDer_mapTuple_mapTuple_gen ι ρ, AddMonoidHom.map_add, AddMonoidHom.map_add]
    rw [tupleDer_sub, LinearMap.sub_apply, e2, hL1, Ass.mapCoeff_leftInverse hρι, sub_self]
  -- the correction has a closed divergence
  have hdiv : tr.mk (deltaTwo (divRep (mapTuple ι.toAddMonoidHom (mapTuple ρ v) - v))) = 0 := by
    have hL2 := mk_deltaTwo_divRep_homTuple_sub hw hu₁ h
      (mk_chDeltaTwo_jacRep_of_isSolution' hw hsol)
    rw [hv, ← mapCoeff_jacRep, ← mapCoeff_chDeltaTwo, ← Ass.mapCoeff_homComp] at hL2
    have h1 := tr.mk_mapCoeff_eq_zero ρ hL2
    rw [AddMonoidHom.map_add, Ass.mapCoeff_leftInverse hρι] at h1
    have h2 := tr.mk_mapCoeff_eq_zero ι.toAddMonoidHom h1
    rw [AddMonoidHom.map_add] at h2
    have h3 : deltaTwo (divRep (mapTuple ι.toAddMonoidHom (mapTuple ρ v) - v)) =
        mapCoeff ι.toAddMonoidHom (mapCoeff ρ (deltaTwo (divRep v))) - deltaTwo (divRep v) := by
      rw [LinearMap.map_sub, LinearMap.map_sub, ← mapCoeff_divRep, ← mapCoeff_deltaTwo,
        ← mapCoeff_divRep, ← mapCoeff_deltaTwo]
    rw [h3, LinearMap.map_sub, sub_eq_zero]
    rw [LinearMap.map_add] at h2 hL2
    exact add_right_cancel (h2.trans hL2.symm)
  -- the correction is symmetric
  have hsw : ins ![some 1, some 0] (mapTuple ι.toAddMonoidHom (mapTuple ρ v) - v) =
      mapTuple ι.toAddMonoidHom (mapTuple ρ v) - v := by
    have e1 : mapTuple ι.toAddMonoidHom (mapTuple ρ v) - v -
        ins ![some 1, some 0] (mapTuple ι.toAddMonoidHom (mapTuple ρ v) - v) =
        mapTuple ι.toAddMonoidHom (mapTuple ρ (v - ins ![some 1, some 0] v)) -
          (v - ins ![some 1, some 0] v) := by
      rw [ins_sub, mapTuple_sub, mapTuple_sub, mapTuple_ins, mapTuple_ins]
      abel
    have hz : mapTuple ι.toAddMonoidHom (mapTuple ρ v) - v -
        ins ![some 1, some 0] (mapTuple ι.toAddMonoidHom (mapTuple ρ v) - v) = 0 := by
      refine eq_zero_of_tupleDer_eq_zero ((tder L 2).sub_mem hgt (ins_mem_tder _ hgt))
        (tupleDer_eq_zero_of_gen fun k => ?_)
      have hL3 := tupleDer_homTuple_sub_swap_gen hw hu₁ h hτ k
      rw [hv] at hL3
      have hC : tau (tanExp (mapTuple ι.toAddMonoidHom u)) (gen k) -
          tanExp (mapTuple ι.toAddMonoidHom u) (gen k) =
          mapCoeff ι.toAddMonoidHom (tau (tanExp u) (gen k) - tanExp u (gen k)) := by
        rw [AddMonoidHom.map_sub, mapCoeff_tau_tanExp, mapCoeff_tanExp, Ass.mapCoeff_gen hι1]
      rw [hC, ← Ass.mapCoeff_homComp] at hL3
      rw [e1, tupleDer_sub, LinearMap.sub_apply, tupleDer_mapTuple_mapTuple_gen ι ρ, hL3,
        Ass.mapCoeff_leftInverse hρι, sub_self]
    exact (sub_eq_zero.mp hz).symm
  obtain ⟨hw', hsol', hτ'⟩ := isSolution_bch_of_special hw hgt hsol hτ (Nat.succ_le_succ
    (Nat.zero_le n)) hgh hsp hdiv hsw
  refine ⟨u + mapTuple ρ v, _, (tder K 2).add_mem hu hv₀t, hw', hsol', hτ', ?_, ?_⟩
  · -- agreement up to degree `n + 1`
    have hw1 : w ∈ tupleDegGE L 2 1 := tder_le_tupleDegGE_one 2 hw
    have hb0 : bch w 0 = w := by
      refine tanExp_injOn_tder (bch_mem_tder hw (tder L 2).zero_mem) hw ?_
      rw [tanExp_bch hw1 (tupleDegGE L 2 1).zero_mem, tanExp_zero, mul_one]
    have h1 := bch_sub_bch_mem_tupleDegGE hw hw hgt (tder L 2).zero_mem
      (Nat.succ_le_succ (Nat.zero_le n)) (by rw [sub_self]; exact (tupleDegGE L 2 _).zero_mem)
      (by rw [sub_zero]; exact tupleHom_le_tupleDegGE 2 (n + 1) hgh)
    rw [hb0, sub_self, zero_add, sub_zero] at h1
    have h2 := sub_homTuple_mem_tupleDegGE h
    rw [hv] at h2
    have h3 := (tupleDegGE L 2 (n + 1 + 1)).add_mem h1 h2
    have e : bch w (mapTuple ι.toAddMonoidHom (mapTuple ρ v) - v) - w -
        (mapTuple ι.toAddMonoidHom (mapTuple ρ v) - v) +
        (w - mapTuple ι.toAddMonoidHom u - v) =
        bch w (mapTuple ι.toAddMonoidHom (mapTuple ρ v) - v) -
          mapTuple ι.toAddMonoidHom (u + mapTuple ρ v) := by
      rw [mapTuple_add]
      abel
    rwa [e] at h3
  · rw [add_sub_cancel_left]
    exact tupleHom_le_tupleDegGE 2 (n + 1) hv₀h

/-- Descent along a retraction of the coefficients: if a field `L` has a symmetric solution of
the Kashiwara–Vergne problem, so has every subfield `K` that is a direct summand of `L` as an
additive group. -/
theorem exists_symmetric_solution_of_retraction (ι : K →+* L) (ρ : L →+ K)
    (hρ : ∀ a, ρ (ι a) = a)
    (h : ∃ w : tder L 2, IsSolution w ∧
      tau (tanExp (w : Fin 2 → Ass L (Fin 2))) = tanExp (w : Fin 2 → Ass L (Fin 2))) :
    ∃ u : tder K 2, IsSolution u ∧
      tau (tanExp (u : Fin 2 → Ass K (Fin 2))) = tanExp (u : Fin 2 → Ass K (Fin 2)) := by
  obtain ⟨⟨w, hw⟩, hsol, hτ⟩ := h
  have hι1 : ι.toAddMonoidHom 1 = 1 := map_one ι
  have hιinj : Function.Injective ι.toAddMonoidHom := ι.injective
  let P : ℕ → (Fin 2 → Ass K (Fin 2)) × (Fin 2 → Ass L (Fin 2)) → Prop := fun n p =>
    p.1 ∈ tder K 2 ∧ ∃ hw : p.2 ∈ tder L 2, IsSolution ⟨p.2, hw⟩ ∧
      tau (tanExp p.2) = tanExp p.2 ∧
      p.2 - mapTuple ι.toAddMonoidHom p.1 ∈ tupleDegGE L 2 (n + 1)
  let R : ℕ → (Fin 2 → Ass K (Fin 2)) × (Fin 2 → Ass L (Fin 2)) →
      (Fin 2 → Ass K (Fin 2)) × (Fin 2 → Ass L (Fin 2)) → Prop := fun n p q =>
    q.1 - p.1 ∈ tupleDegGE K 2 (n + 1)
  have h0 : ∃ p, P 0 p := by
    refine ⟨(0, w), (tder K 2).zero_mem, hw, hsol, hτ, ?_⟩
    have hz : mapTuple ι.toAddMonoidHom (0 : Fin 2 → Ass K (Fin 2)) = 0 := by
      funext k
      rw [mapTuple_apply, Pi.zero_apply, AddMonoidHom.map_zero, Pi.zero_apply]
    rw [hz, sub_zero]
    exact tder_le_tupleDegGE_one 2 hw
  have hstep : ∀ n p, P n p → ∃ q, P (n + 1) q ∧ R n p q := by
    rintro n ⟨u, w⟩ ⟨hu, hw, hsol, hτ, hclose⟩
    obtain ⟨u', w', hu', hw', hsol', hτ', hclose', hR⟩ :=
      exists_descent_step ι ρ hρ hu hw hsol hτ hclose
    exact ⟨(u', w'), ⟨hu', hw', hsol', hτ', hclose'⟩, hR⟩
  obtain ⟨f, hf, hR⟩ := exists_seq_of_step P R h0 hstep
  obtain ⟨u, hu⟩ := exists_tuple_limit (fun j => (f j).1) hR
  have hut : u ∈ tder K 2 := mem_tder_of_forall_sub_mem _ (fun j => (hf j).1) hu
  have hut' : mapTuple ι.toAddMonoidHom u ∈ tder L 2 := mapTuple_mem_tder _ hut
  have hclose : ∀ N, mapTuple ι.toAddMonoidHom u - (f N).2 ∈ tupleDegGE L 2 (N + 1) := by
    intro N
    obtain ⟨-, -, -, -, hc⟩ := hf N
    have h1 := mapTuple_mem_tupleDegGE ι.toAddMonoidHom (hu N)
    rw [mapTuple_sub] at h1
    have h2 := (tupleDegGE L 2 (N + 1)).sub_mem h1 hc
    have e : mapTuple ι.toAddMonoidHom u - mapTuple ι.toAddMonoidHom (f N).1 -
        ((f N).2 - mapTuple ι.toAddMonoidHom (f N).1) =
        mapTuple ι.toAddMonoidHom u - (f N).2 := by abel
    rwa [e] at h2
  -- the three conditions hold over the large field
  have hkvL : tanExp (mapTuple ι.toAddMonoidHom u) (gen 0 + gen 1) = ch (gen 0) (gen 1) :=
    tanExp_apply_add_eq_ch_of_forall hut' fun N => by
      obtain ⟨-, hwN, hsolN, -, -⟩ := hf N
      exact ⟨_, hwN, hclose N, hsolN.1⟩
  have hjL : tr.mk (chDeltaTwo (jacRep (mapTuple ι.toAddMonoidHom u))) = 0 :=
    mk_chDeltaTwo_jacRep_eq_zero_of_forall hut' fun N => by
      obtain ⟨-, hwN, hsolN, -, -⟩ := hf N
      exact ⟨_, hwN, hclose N, mk_chDeltaTwo_jacRep_of_isSolution' hwN hsolN⟩
  have hτL : tau (tanExp (mapTuple ι.toAddMonoidHom u)) = tanExp (mapTuple ι.toAddMonoidHom u) :=
    tau_tanExp_eq_of_forall hut' fun N => by
      obtain ⟨-, hwN, -, hτN, -⟩ := hf N
      exact ⟨_, hwN, hclose N, hτN⟩
  -- and descend to the small field
  have hkv : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1) := by
    apply Ass.mapCoeff_injective hιinj
    rw [mapCoeff_tanExp, mapCoeff_gen_add_gen, hkvL, mapCoeff_ch_gen]
  have hj : tr.mk (chDeltaTwo (jacRep u)) = 0 :=
    tr.mk_eq_zero_of_mk_mapCoeff hιinj (by rw [mapCoeff_chDeltaTwo, mapCoeff_jacRep]; exact hjL)
  obtain ⟨a, ha2, ha⟩ := exists_duflo_of_cocycle (β := jacRep u) hj
  refine ⟨⟨u, hut⟩, ⟨hkv, a, ha2, ?_⟩, ?_⟩
  · rw [jac_eq_mk_jacRep]
    exact ha
  · refine IsFilteredAlgHom.ext_gen (isFilteredAlgHom_tau_tanExp u) (isFilteredAlgHom_tanExp u)
      fun k => Ass.mapCoeff_injective hιinj ?_
    rw [mapCoeff_tau_tanExp, mapCoeff_tanExp, Ass.mapCoeff_gen hι1, hτL]

/-- Change of coefficients: the image of a solution is a solution, and its Duflo function is
the image of the Duflo function. -/
theorem isSolution_mapTuple (ι : K →+* L) {u : tder K 2} (hu : IsSolution u) {a : PowerSeries K}
    (ha : IsDufloFunction u a) :
    ∃ v : tder L 2, (v : Fin 2 → Ass L (Fin 2)) = mapTuple ι.toAddMonoidHom u ∧ IsSolution v ∧
      IsDufloFunction v (PowerSeries.map ι a) := by
  obtain ⟨u, hum⟩ := u
  have hι1 : ι.toAddMonoidHom 1 = 1 := map_one ι
  have hch : mapCoeff ι.toAddMonoidHom (ch (gen 0) (gen 1) : Ass K (Fin 2)) =
      ch (gen 0) (gen 1) := mapCoeff_ch_gen ι
  have hD : IsDufloFunction
      (⟨mapTuple ι.toAddMonoidHom u, mapTuple_mem_tder _ hum⟩ : tder L 2)
      (PowerSeries.map ι a) := by
    obtain ⟨ha2, ha⟩ := ha
    refine ⟨?_, ?_⟩
    · rw [PowerSeries.X_pow_dvd_iff] at ha2 ⊢
      intro m hm
      rw [PowerSeries.coeff_map, ha2 m hm, map_zero]
    · rw [jac_eq_mk_jacRep] at ha ⊢
      have h0 : tr.mk (jacRep u - (evalSeries a (gen 0) + evalSeries a (gen 1) -
          evalSeries a (ch (gen 0) (gen 1)))) = 0 := by
        rw [LinearMap.map_sub, ha, sub_self]
      have h1 := tr.mk_mapCoeff_eq_zero ι.toAddMonoidHom h0
      have hβ : mapCoeff ι.toAddMonoidHom (evalSeries a (gen 0) + evalSeries a (gen 1) -
          evalSeries a (ch (gen 0) (gen 1)) : Ass K (Fin 2)) =
          evalSeries (PowerSeries.map ι a) (gen 0) + evalSeries (PowerSeries.map ι a) (gen 1) -
            evalSeries (PowerSeries.map ι a) (ch (gen 0) (gen 1)) := by
        rw [AddMonoidHom.map_sub, AddMonoidHom.map_add, Ass.mapCoeff_evalSeries,
          Ass.mapCoeff_evalSeries, Ass.mapCoeff_evalSeries, Ass.mapCoeff_gen hι1,
          Ass.mapCoeff_gen hι1, hch]
      rw [AddMonoidHom.map_sub, hβ, mapCoeff_jacRep, LinearMap.map_sub, sub_eq_zero] at h1
      exact h1
  refine ⟨_, rfl, ⟨?_, _, hD⟩, hD⟩
  change tanExp (mapTuple ι.toAddMonoidHom u) (gen 0 + gen 1) = ch (gen 0) (gen 1)
  rw [← hch, ← show tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1) from hu.1, mapCoeff_tanExp,
    mapCoeff_gen_add_gen]

/-- Change of coefficients: a symmetric solution of the Kashiwara–Vergne problem over a field
gives one over every larger field. -/
theorem exists_symmetric_solution_of_ringHom (ι : K →+* L)
    (h : ∃ u : tder K 2, IsSolution u ∧
      tau (tanExp (u : Fin 2 → Ass K (Fin 2))) = tanExp (u : Fin 2 → Ass K (Fin 2))) :
    ∃ u : tder L 2, IsSolution u ∧
      tau (tanExp (u : Fin 2 → Ass L (Fin 2))) = tanExp (u : Fin 2 → Ass L (Fin 2)) := by
  obtain ⟨u, ⟨hkv, a, ha⟩, hτ⟩ := h
  obtain ⟨v, hv, hsol, -⟩ := isSolution_mapTuple ι ⟨hkv, a, ha⟩ ha
  have hι1 : ι.toAddMonoidHom 1 = 1 := map_one ι
  refine ⟨v, hsol, IsFilteredAlgHom.ext_gen (isFilteredAlgHom_tau_tanExp _)
    (isFilteredAlgHom_tanExp _) fun k => ?_⟩
  rw [hv, ← Ass.mapCoeff_gen hι1, ← mapCoeff_tau_tanExp, ← mapCoeff_tanExp, hτ]

end

/-- A symmetric solution of the Kashiwara–Vergne problem over the complex numbers gives one over
every field of characteristic zero. -/
theorem exists_symmetric_solution_of_complex
    (h : ∃ w : tder ℂ 2, IsSolution w ∧
      tau (tanExp (w : Fin 2 → Ass ℂ (Fin 2))) = tanExp (w : Fin 2 → Ass ℂ (Fin 2)))
    (K : Type*) [Field K] [CharZero K] :
    ∃ u : tder K 2, IsSolution u ∧
      tau (tanExp (u : Fin 2 → Ass K (Fin 2))) = tanExp (u : Fin 2 → Ass K (Fin 2)) := by
  obtain ⟨ρ, hρ⟩ := StrandChord.exists_rat_linear_form_complex
  have hQ := exists_symmetric_solution_of_retraction (algebraMap ℚ ℂ) ρ.toAddMonoidHom
    (fun a => by
      have h1 : (algebraMap ℚ ℂ) a = a • (1 : ℂ) := by
        rw [Algebra.algebraMap_eq_smul_one]
      change ρ ((algebraMap ℚ ℂ) a) = a
      rw [h1, map_smul, hρ, smul_eq_mul, mul_one]) h
  exact exists_symmetric_solution_of_ringHom (algebraMap ℚ K) hQ

end KV
