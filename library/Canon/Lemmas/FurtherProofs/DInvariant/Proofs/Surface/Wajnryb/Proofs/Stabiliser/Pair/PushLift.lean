import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.Separation.Separation
import Canon.Surface.Wajnryb.Proofs.Push.Flip
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Pair.Vertex

/-!
# Lifts of the pushes

Under a marking the words of the pushes have sided triples that fix the rim on the cut surface and
are conjugations by the loops of the pushes once the rim is filled.  The loop crossing the next
rim pushes that rim across the first side.

## Main definitions

* `FurtherProofs.DInvariant.Surface.Wajnryb.TwistMarking.pushed`: pushes with their loops.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.TwistMarking.exists_pushLift`
* `FurtherProofs.DInvariant.Surface.Wajnryb.map_pushTuple`,
  `FurtherProofs.DInvariant.Surface.Wajnryb.exists_pushHom` -/

open Canon.CharacterVariety.HandlebodyDensity

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface.Wajnryb

open FurtherProofs.DInvariant

variable {G H : Type*} [Group G] [Group H]

/-- The push words commute with homomorphisms. -/
theorem map_pushWord (f : G →* H) (x : ℕ → G) : ∀ k, f (pushWord x k) = pushWord (f ∘ x) k
  | 0 => by simp [pushWord]
  | k + 1 => by simp [pushWord, map_pushWord f x k]

/-- The tuple of the pushes commutes with homomorphisms. -/
theorem map_pushTuple (f : G →* H) (x : ℕ → G) (h : ℕ) :
    (pushTuple x h).map f = pushTuple (f ∘ x) h := by
  refine tuple_ext (fun k => ?_) fun k => ?_
  · simp only [Tuple.map, Function.comp_apply, pushTuple]
    split_ifs <;> simp [map_pushWord]
  · simp only [Tuple.map, Function.comp_apply, pushTuple, pushArc, map_list_prod, List.map_reverse,
      List.map_map]
    congr 3
    funext l
    simp [map_pushWord]

/-- The tuple of the pushes has no entries beyond the holes. -/
theorem isSupported_pushTuple (x : ℕ → G) (h : ℕ) : IsSupported h (pushTuple x h) := fun k hk =>
  ⟨if_neg (by omega), pushArc_of_le x hk⟩

/-- The loops of the holes go to the pushes by a homomorphism onto the pushes. -/
theorem exists_pushHom (x : ℕ → G) (h : ℕ) : ∃ b : PuncturedGroup h →* G,
    (puncturedTuple h).map b = pushTuple x h ∧ pushGroup (h + 1) x ≤ b.range ∧
      b.range ≤ pushGroup (h + 1) x ∧ b (puncturedRelator h) = pushRelator x h := by
  refine ⟨puncturedHom h (pushTuple x h), ?_⟩
  have hb := map_puncturedTuple (isSupported_pushTuple x h)
  set b := puncturedHom h (pushTuple x h)
  have hx : ∀ k, b ((puncturedTuple h).x k) = (pushTuple x h).x k :=
    congrFun (congrArg Tuple.x hb)
  have hs : ∀ k, b ((puncturedTuple h).s k) = pushArc x h k := congrFun (congrArg Tuple.s hb)
  refine ⟨hb, ?_, ?_, ?_⟩
  · rw [pushGroup, Subgroup.closure_le]
    rintro _ ⟨k, hk, rfl⟩
    have hk' : k < 2 * h := by simpa using hk
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · refine ⟨((puncturedTuple h).x j)⁻¹, ?_⟩
      rw [map_inv, hx]
      show (if j < h then (pushWord x (2 * j))⁻¹ else 1)⁻¹ = _
      rw [if_pos (by omega), inv_inv]
    · exact ⟨((puncturedTuple h).s (j + 1))⁻¹ * (puncturedTuple h).s j,
        by rw [map_mul, map_inv, hs, hs, pushArc_eq x (show j < h by omega), inv_mul_cancel_left]⟩
  · rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨⟨⟨k, hk⟩, c⟩, rfl⟩, rfl⟩
    have hm : ∀ i, i < 2 * h → pushWord x i ∈ pushGroup (h + 1) x := fun i hi =>
      Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩
    cases c
    · have := hx k
      simp only [puncturedTuple, hk, dite_true] at this
      rw [SetLike.mem_coe, this]
      show (if k < h then (pushWord x (2 * k))⁻¹ else 1) ∈ _
      rw [if_pos hk]
      exact inv_mem (hm _ (by omega))
    · have := hs k
      simp only [puncturedTuple, hk, dite_true] at this
      rw [SetLike.mem_coe, this]
      refine _root_.list_prod_mem fun z hz => ?_
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
      obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hl
      exact hm _ (by omega)
  · rw [puncturedRelator, pushRelator, map_mul, map_inv, map_prefixProd, map_prefixProd,
      ← Tuple.y_map, hb, ← hb]
    rfl

/-- The values of a twist on the free tuple. -/
theorem Circle.puncturedEnd_apply {h : ℕ} {σ : Surface.Wajnryb.Circle} (hσ : σ.Valid h) (n : ℤ) (k :
    ℕ) :
    Circle.puncturedEnd h σ n ((puncturedTuple h).x k) =
        (σ.act h (σ.center (puncturedTuple h) ^ n) (puncturedTuple h)).x k ∧
      Circle.puncturedEnd h σ n ((puncturedTuple h).s k) =
        (σ.act h (σ.center (puncturedTuple h) ^ n) (puncturedTuple h)).s k :=
  ⟨congrFun (congrArg Tuple.x (Circle.map_puncturedEnd hσ n)) k,
    congrFun (congrArg Tuple.s (Circle.map_puncturedEnd hσ n)) k⟩

/-- The loop of the push along the curve `k + 3`. -/
def pushLoop (h k : ℕ) : PuncturedGroup h :=
  if k % 2 = 0 then ((puncturedTuple h).x (k / 2))⁻¹
  else ((puncturedTuple h).s (k / 2 + 1))⁻¹ * (puncturedTuple h).s (k / 2)

/-- The two twists that carry a push to the next carry its loop to the next. -/
theorem puncturedEnd_pushLoop {h k : ℕ} (hk : k + 1 < 2 * h) :
    Circle.puncturedEnd h (configCircle (k + 1)) 1
        (Circle.puncturedEnd h (configCircle (k + 2)) 1 (pushLoop h k)) = pushLoop h (k + 1) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hr : (Circle.rim j).Valid h := show j < h by omega
    have hg : (Circle.gap j).Valid h := show j < h by omega
    rw [show configCircle (2 * j + 1) = .rim j by simp [configCircle],
      show configCircle (2 * j + 2) = .gap j by
        simp [configCircle, show (2 * j + 1) / 2 = j by omega]]
    simp only [pushLoop, show 2 * j % 2 = 0 by omega, show (2 * j + 1) % 2 ≠ 0 by omega,
      show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, if_true, if_false, map_inv,
      (Circle.puncturedEnd_apply hg 1 j).1, Circle.act, Circle.center, zpow_one, map_mul,
      (Circle.puncturedEnd_apply hr 1 j).1, (Circle.puncturedEnd_apply hr 1 j).2,
      (Circle.puncturedEnd_apply hr 1 (j + 1)).2, Nat.succ_ne_self]
    group
  · have hr : (Circle.rim (j + 1)).Valid h := show j + 1 < h by omega
    have hg : (Circle.gap j).Valid h := show j < h by omega
    rw [show configCircle (2 * j + 1 + 1) = .gap j by
        simp [configCircle, show (2 * j + 1) / 2 = j by omega],
      show configCircle (2 * j + 1 + 2) = .rim (j + 1) by
        simp [configCircle, show (2 * j + 2) % 2 = 0 by omega, show (2 * j + 2) / 2 = j + 1 by omega]]
    simp only [pushLoop, show (2 * j + 1) % 2 ≠ 0 by omega, show (2 * j + 1 + 1) % 2 = 0 by omega,
      show (2 * j + 1) / 2 = j by omega, show (2 * j + 1 + 1) / 2 = j + 1 by omega, if_true,
      if_false, map_inv, map_mul, (Circle.puncturedEnd_apply hr 1 j).2,
      (Circle.puncturedEnd_apply hr 1 (j + 1)).2, Circle.act, Circle.center, zpow_one,
      (Circle.puncturedEnd_apply hg 1 j).2, (Circle.puncturedEnd_apply hg 1 (j + 1)).2,
      (Circle.puncturedEnd_apply hg 1 (j + 1)).1, Nat.succ_ne_self, Ne.symm (Nat.succ_ne_self j),
      show j + 1 < h by omega, and_self]
    group

namespace TwistMarking

variable {h : ℕ} {M : Type*} [Group M] {x : ℕ → G} {φ : G →* M}
  (Mk : TwistMarking (h + 1) x φ)

/-- The lifts that fix the rim and are conjugations by the loop after filling. -/
def pushed : Subgroup ((G × CutTriple h) × PuncturedGroup h) where
  carrier := {q | q.1 ∈ Mk.lifts ∧ q.1.2.2.1 (rimLoop h) = rimLoop h ∧
    ∀ z, fillHom h (q.1.2.2.1 z) = q.2 * fillHom h z * q.2⁻¹}
  one_mem' := ⟨one_mem _, rfl, fun z => by simp⟩
  mul_mem' := by
    rintro q q' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨mul_mem h1 h1', ?_, fun z => ?_⟩
    · show q.1.2.2.1 (q'.1.2.2.1 _) = _
      rw [h2', h2]
    · show fillHom h (q.1.2.2.1 (q'.1.2.2.1 z)) = _
      rw [h3, h3', Prod.snd_mul]
      group
  inv_mem' := by
    rintro q ⟨h1, h2, h3⟩
    refine ⟨inv_mem h1, ?_, fun z => ?_⟩
    · show q.1.2.2.1.symm _ = _
      rw [MulEquiv.symm_apply_eq, h2]
    · show fillHom h (q.1.2.2.1.symm z) = q.2⁻¹ * _ * q.2⁻¹⁻¹
      have e := h3 (q.1.2.2.1.symm z)
      rw [MulEquiv.apply_symm_apply] at e
      rw [e]
      group

/-- The lift of the first push. -/
theorem exists_push_zero (hh : 2 ≤ h) : ∃ t₀ : CutTriple h, (x 0, t₀) ∈ Mk.lifts ∧
    let τ := Circle.shiftTriple (configCircle_valid (i := 1) hh (by omega)) 1 * t₀⁻¹
    ((x 3 * (x 0)⁻¹, τ), pushLoop h 0) ∈ Mk.pushed ∧
      τ.2.1 (cutTail h ((puncturedTuple h).x 0)) = cutTail h ((puncturedTuple h).x 0) ∧
      τ.2.1 (cutTail h (crossLoop h)) = (cutTail h ((puncturedTuple h).x 0))⁻¹ *
        (rimLoop h)⁻¹ * cutTail h (crossLoop h) * cutTail h ((puncturedTuple h).x 0) := by
  set P := puncturedTuple h
  set m := rimLoop h * cutTail h (P.x 0) with hm
  have hv : (Circle.upper 0 2).Valid (h + 1) := ⟨Nat.zero_le _, by omega⟩
  obtain ⟨t, ht, h1, ha, -, hfill, -⟩ := exists_upperTriple (h := h) (by omega) (-1)
  obtain ⟨mem, hΨ⟩ := Mk.twist 0 hv (Nat.zero_le _)
  have htl : ((x 0)⁻¹, t) ∈ Mk.lifts := by
    refine Mk.mem_lifts ht ?_
    rw [h1, ← surfaceAut_inv hv 1]
    exact ⟨inv_mem mem, (map_inv Mk.Ψ ⟨_, mem⟩).trans ((congrArg (·⁻¹) hΨ).trans (map_inv φ _).symm)⟩
  refine ⟨(conjTriple m⁻¹ * t)⁻¹, ?_, ?_⟩
  · simpa using inv_mem (mul_mem (Mk.one_conjTriple_mem m⁻¹) htl)
  rw [inv_inv]
  set c := Circle.shiftTriple (configCircle_valid (i := 1) hh (by omega)) 1
  intro τ
  have hr : (Circle.rim 0).Valid h := show 0 < h by omega
  have hcr : c.2.1 (rimLoop h) = rimLoop h :=
    Circle.cutAut_rimLoop (configCircle_valid (i := 1) hh (by omega)) 1
  have hcz : ∀ u, c.2.1 (cutTail h u) = cutTail h (Circle.puncturedEnd h (.rim 0) 1 u) :=
    fun u => Circle.cutAut_cutTail (configCircle_valid (i := 1) hh (by omega)) 1 u
  have hτ : ∀ z, τ.2.1 z = c.2.1 (m⁻¹ * t.2.1 z * m⁻¹⁻¹) := fun z => rfl
  have hU : ∀ z, cutHom h (t.2.1 z) = Circle.surfaceAut hv (-1) (cutHom h z) := fun z => by
    rw [← ht.1.1, h1]
  have hcen : (Circle.upper 0 2).center (universalTuple (h + 1)) = cutHom h m := by
    rw [hm, map_mul, cutHom_rimLoop, (cutHom_cutTail_tuple (h := h) (by omega)).1]
    simp [Circle.center, prefixProd_succ]
  have e0 : t.2.1 (cutTail h (P.x 0)) = m * cutTail h (P.x 0) * m⁻¹ := cutHom_injective <| by
    rw [hU, (cutHom_cutTail_tuple (h := h) (by omega)).1, (surfaceAut_apply hv (-1) 1).1]
    simp [Circle.act, hcen, P, (cutHom_cutTail_tuple (h := h) (k := 0) (by omega)).1,
      -cutHom_cutTail]
  have es : t.2.1 (cutTail h (crossLoop h)) = cutTail h (crossLoop h) * m⁻¹ :=
    cutHom_injective <| by
    rw [hU, crossLoop, map_mul, map_mul, map_inv, map_inv, map_mul, map_inv,
      (cutHom_cutTail_tuple (h := h) (k := 0) (by omega)).2,
      (cutHom_cutTail_tuple (h := h) (k := 1) (by omega)).2, (surfaceAut_apply hv (-1) 1).2,
      (surfaceAut_apply hv (-1) 2).2]
    simp [Circle.act, hcen, mul_assoc, (cutHom_cutTail_tuple (h := h) (k := 0) (by omega)).2,
      (cutHom_cutTail_tuple (h := h) (k := 1) (by omega)).2, -cutHom_cutTail]
  have hcx : c.2.1 (cutTail h (P.x 0)) = cutTail h (P.x 0) := by
    rw [hcz, (Circle.puncturedEnd_apply hr 1 0).1]; rfl
  have hcm : c.2.1 m = m := by rw [hm, map_mul, hcr, hcx]
  refine ⟨⟨?_, ?_, fun z => ?_⟩, ?_, ?_⟩
  · have := mul_mem (Mk.shiftTriple_mem_lifts (i := 1) hh (by omega)).1
      (mul_mem (Mk.one_conjTriple_mem m⁻¹) htl)
    simpa [cutFamily] using this
  · show τ.2.1 (rimLoop h) = _
    rw [hτ, ha]
    simp only [zpow_neg, zpow_one, inv_inv, ← hm, P]
    rw [show m⁻¹ * (m * rimLoop h * m⁻¹) * m = rimLoop h by group, hcr]
  · show fillHom h (τ.2.1 z) = _
    rw [hτ, show ∀ y, fillHom h (c.2.1 y) = Circle.puncturedEnd h (.rim 0) 1 (fillHom h y) from
      fun y => Circle.fillHom_cutAut (configCircle_valid (i := 1) hh (by omega)) 1 y]
    simp only [map_mul, map_inv, hfill, hm, fillHom_rimLoop, fillHom_cutTail, one_mul,
      (Circle.puncturedEnd_apply hr 1 0).1, Circle.act, pushLoop, Nat.zero_mod, Nat.zero_div,
      if_true, inv_inv, P]
    rw [show Circle.puncturedEnd h (.rim 0) 1 (Circle.puncturedEnd h (.rim 0) (-1) (fillHom h z)) =
      fillHom h z from DFunLike.congr_fun (Circle.puncturedEnd_comp_neg hr 1) _]
  · rw [hτ, e0, show m⁻¹ * (m * cutTail h (P.x 0) * m⁻¹) * m⁻¹⁻¹ = cutTail h (P.x 0) by group,
      hcx]
  · rw [hτ, es, show m⁻¹ * (cutTail h (crossLoop h) * m⁻¹) * m⁻¹⁻¹ = m⁻¹ * cutTail h (crossLoop h)
      by group, map_mul, map_inv, hcm, hcz, crossLoop, map_mul, map_inv,
      (Circle.puncturedEnd_apply hr 1 1).2, (Circle.puncturedEnd_apply hr 1 0).2]
    simp [Circle.act, Circle.center, hm, mul_assoc, P]

/-- **The pushes lift.** A homomorphism gives the triples of the pushes with their loops; the one
of the crossing loop takes the next rim across the first side. -/
theorem exists_pushLift (hh : 2 ≤ h) : ∃ L : PuncturedGroup h →* G × CutTriple h,
    (∀ v, (L v, v) ∈ Mk.pushed) ∧
      (puncturedTuple h).map ((MonoidHom.fst G (CutTriple h)).comp L) = pushTuple x h ∧
      (L (crossLoop h)).2.2.1 (cutTail h ((puncturedTuple h).x 0)) = (rimLoop h)⁻¹ *
        cutTail h (crossLoop h * (puncturedTuple h).x 0 * (crossLoop h)⁻¹) := by
  obtain ⟨t₀, ht₀, hp₀, hb₀, hc₀⟩ := Mk.exists_push_zero hh
  let X : ℕ → G × CutTriple h := fun i => (x i,
    if i = 0 then t₀ else if hi : i - 2 ≤ 2 * h then
      Circle.shiftTriple (configCircle_valid hh hi) 1 else 1)
  have hX : ∀ k, ∀ hk : k + 1 ≤ 2 * h, X (k + 3) =
      (cutFamily x (k + 1), Circle.shiftTriple (configCircle_valid (i := k + 1) hh hk) 1) :=
    fun k hk => by simp [X, cutFamily, show k + 1 ≤ 2 * h from hk]
  -- each push with its loop
  have hpush : ∀ k, k < 2 * h → (pushWord X k, pushLoop h k) ∈ Mk.pushed := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [pushWord, hX 0 (by omega)]
      simpa [X, cutFamily] using hp₀
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [pushWord, hX k (by omega), show k + 4 = k + 1 + 3 by omega, hX (k + 1) (by omega)]
      have hl1 := Mk.shiftTriple_mem_lifts (i := k + 1) hh (by omega)
      have hl2 := Mk.shiftTriple_mem_lifts (i := k + 1 + 1) hh (by omega)
      set v1 := configCircle_valid (i := k + 1) hh (show k + 1 ≤ 2 * h by omega)
      set v2 := configCircle_valid (i := k + 1 + 1) hh (show k + 1 + 1 ≤ 2 * h by omega)
      set A := (Circle.shiftTriple v1 1 : CutTriple h).2.1
      set B := (Circle.shiftTriple v2 1 : CutTriple h).2.1
      refine ⟨mul_mem (mul_mem (mul_mem hl1.1 hl2.1) h1) (inv_mem (mul_mem hl1.1 hl2.1)), ?_,
        fun z => ?_⟩
      · show A (B ((pushWord X k).2.2.1 ((A * B).symm (rimLoop h)))) = _
        rw [show (A * B).symm (rimLoop h) = rimLoop h from (MulEquiv.symm_apply_eq _).2 (by
          rw [MulAut.mul_apply]
          exact ((congrArg A (Circle.cutAut_rimLoop v2 1)).trans (Circle.cutAut_rimLoop v1 1)).symm)]
        rw [h2]
        exact (congrArg A (Circle.cutAut_rimLoop v2 1)).trans (Circle.cutAut_rimLoop v1 1)
      · show fillHom h (A (B ((pushWord X k).2.2.1 ((A * B).symm z)))) = _
        have hAB : ∀ y, fillHom h (A (B y)) = Circle.puncturedEnd h (configCircle (k + 1)) 1
            (Circle.puncturedEnd h (configCircle (k + 2)) 1 (fillHom h y)) := fun y =>
          (Circle.fillHom_cutAut v1 1 _).trans (congrArg _ (Circle.fillHom_cutAut v2 1 y))
        rw [hAB, h3, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
          puncturedEnd_pushLoop hk, ← hAB,
          show A (B ((A * B).symm z)) = z from (A * B).apply_symm_apply z]
  -- the tuple of the lifted pushes
  have hL := map_puncturedTuple (isSupported_pushTuple X h)
  set L := puncturedHom h (pushTuple X h)
  have hLs : ∀ j, L ((puncturedTuple h).s j) = pushArc X h j := congrFun (congrArg Tuple.s hL)
  refine ⟨L, fun v => ?_, ?_, ?_⟩
  · suffices L.prod (MonoidHom.id _) v ∈ Mk.pushed from this
    have hs : ∀ d j, j + d = h → L.prod (MonoidHom.id _) ((puncturedTuple h).s j) ∈ Mk.pushed := by
      intro d
      induction d with
      | zero =>
        intro j hj
        rw [(isSupported_puncturedTuple h j (by omega)).2, map_one]
        exact one_mem _
      | succ d ih =>
        intro j hj
        have e : (L.prod (MonoidHom.id _)) ((puncturedTuple h).s j) =
            L.prod (MonoidHom.id _) ((puncturedTuple h).s (j + 1)) *
              (pushWord X (2 * j + 1), pushLoop h (2 * j + 1)) := by
          simp only [MonoidHom.prod_apply, MonoidHom.id_apply, Prod.mk_mul_mk, hLs,
            pushArc_eq X (show j < h by omega), pushLoop, show (2 * j + 1) % 2 ≠ 0 by omega,
            if_false, show (2 * j + 1) / 2 = j by omega, mul_inv_cancel_left]
        rw [e]
        exact mul_mem (ih (j + 1) (by omega)) (hpush _ (by omega))
    induction v using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact one_mem _
    | of b =>
      obtain ⟨⟨j, hj⟩, c⟩ := b
      cases c
      · have e : (L.prod (MonoidHom.id _)) (FreeGroup.of ((⟨j, hj⟩ : Fin h), false)) =
            (pushWord X (2 * j), pushLoop h (2 * j))⁻¹ := by
          have hx := congrFun (congrArg Tuple.x hL) j
          simp only [Tuple.map, Function.comp_apply, pushTuple, puncturedTuple, hj, dite_true,
            if_true] at hx
          simp [hx, pushLoop, puncturedTuple, hj]
        rw [e]
        exact inv_mem (hpush _ (by omega))
      · simpa [puncturedTuple, hj] using hs (h - j) j (by omega)
    | inv_of b ih => rw [map_inv]; exact inv_mem ih
    | mul u w hu hw => rw [map_mul]; exact mul_mem hu hw
  · refine Eq.trans ?_ (map_pushTuple (MonoidHom.fst G (CutTriple h)) X h)
    rw [← hL]
    rfl
  · have e : L (crossLoop h) = pushWord X 1 := by
      rw [crossLoop, map_mul, map_inv, hLs, hLs, pushArc_eq X (show 0 < h by omega),
        inv_mul_cancel_left]
    rw [e, pushWord, hX 0 (by omega), show 0 + 4 = 1 + 3 from rfl, hX 1 (by omega)]
    set v1 := configCircle_valid (i := 1) hh (show 1 ≤ 2 * h by omega)
    set v2 := configCircle_valid (i := 1 + 1) hh (show 1 + 1 ≤ 2 * h by omega)
    set A := (Circle.shiftTriple v1 1 : CutTriple h).2.1
    set B := (Circle.shiftTriple v2 1 : CutTriple h).2.1
    set P := puncturedTuple h
    have hg : (Circle.gap 0).Valid h := show 0 < h by omega
    have hr : (Circle.rim 0).Valid h := show 0 < h by omega
    have hAB : ∀ u, A (B (cutTail h u)) = cutTail h (Circle.puncturedEnd h (.rim 0) 1
        (Circle.puncturedEnd h (.gap 0) 1 u)) := fun u =>
      (congrArg A (Circle.cutAut_cutTail v2 1 u)).trans (Circle.cutAut_cutTail v1 1 _)
    have hABr : A (B (rimLoop h)) = rimLoop h :=
      (congrArg A (Circle.cutAut_rimLoop v2 1)).trans (Circle.cutAut_rimLoop v1 1)
    have hX0 : (pushWord X 0).2.2.1 = (Circle.shiftTriple v1 1 * t₀⁻¹).2.1 := by
      rw [pushWord, hX 0 (by omega)]
      rfl
    show A (B ((pushWord X 0).2.2.1 ((A * B).symm (cutTail h (P.x 0))))) = _
    have hsym : (A * B).symm (cutTail h (P.x 0)) = cutTail h (P.x 0 * crossLoop h) := by
      rw [MulEquiv.symm_apply_eq, MulAut.mul_apply, hAB]
      simp only [crossLoop, map_mul, map_inv, (Circle.puncturedEnd_apply hg 1 0).1,
        (Circle.puncturedEnd_apply hg 1 0).2, (Circle.puncturedEnd_apply hg 1 1).2, Circle.act,
        Circle.center, zpow_one, if_true, (Circle.puncturedEnd_apply hr 1 0).1,
        (Circle.puncturedEnd_apply hr 1 0).2, (Circle.puncturedEnd_apply hr 1 1).2,
        one_ne_zero, if_false, zero_add, P]
      group
    rw [hsym, map_mul, hX0, map_mul, hb₀, hc₀]
    simp only [map_mul, map_inv, hAB, hABr, crossLoop, (Circle.puncturedEnd_apply hg 1 0).1,
      (Circle.puncturedEnd_apply hg 1 0).2, (Circle.puncturedEnd_apply hg 1 1).2, Circle.act,
      Circle.center, zpow_one, if_true, (Circle.puncturedEnd_apply hr 1 0).1,
      (Circle.puncturedEnd_apply hr 1 0).2, (Circle.puncturedEnd_apply hr 1 1).2,
      one_ne_zero, if_false, zero_add, P]
    group

end TwistMarking

end FurtherProofs.DInvariant.Surface.Wajnryb
