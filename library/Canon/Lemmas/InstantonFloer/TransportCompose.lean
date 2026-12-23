/-
Framings of a linear map: the index, and transport of signs along concatenated and reversed
families.
-/
import Canon.Lemmas.InstantonFloer.TransportUnique
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Index, concatenation and reversal for the transport of orientations

Two framings of one linear map have the same index, so a family of linear maps carries a framing
at its first end to one at its last end by at most one sign, which is `1` or `-1`, and to a
border that is no framing only by `0`.  Transport is functorial: along a concatenation of two
families the signs multiply, and along the reversed family the sign is the same with the two
framings exchanged.

## Main results

* `SingularInstanton.Border.IsFraming.index_eq`: all framings of a linear map have one index.
* `SingularInstanton.TransportSign.subsingleton`, `SingularInstanton.TransportSign.eq_sign`: a
  family has one sign for two borders.
* `SingularInstanton.TransportSign.index_eq`: a non-zero sign joins borders of one index.
* `SingularInstanton.TransportSign.trans`, `SingularInstanton.TransportSign.reverse`.
-/

namespace SingularInstanton

universe u v

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- The extended equation of a framing, with right-hand side in a finite-dimensional space `S`
of admitted ones that holds its vectors, counts the dimension of the preimage of `S`. -/
theorem Border.IsFraming.finrank_eq {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u)
    {b : Border U T} (hb : b.IsFraming D U0 T0 Q0) (S : Submodule ℝ T) [FiniteDimensional ℝ S]
    (hS : S ≤ T0) (hψ : ∀ j, b.ψ j ∈ S) :
    Module.finrank ℝ (S.comap (IsLinearMap.mk' _ hD)) + b.m = Module.finrank ℝ S + b.n := by
  obtain ⟨-, -, hadd, hsmul, hsol⟩ := hb
  set K := S.comap (IsLinearMap.mk' _ hD) with hK
  have hmem : ∀ x : K × (Fin b.m → ℝ), D ((x.1 : U0) : U) + ∑ j, x.2 j • b.ψ j ∈ S := fun x =>
    S.add_mem x.1.2 (S.sum_mem fun j _ => S.smul_mem _ (hψ j))
  let E : K × (Fin b.m → ℝ) →ₗ[ℝ] S × (Fin b.n → ℝ) :=
    { toFun := fun x => (⟨_, hmem x⟩, b.Q ((x.1 : U0) : U) + b.M.mulVec x.2)
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · have h := hD.map_add (x.1 : U0) (y.1 : U0)
          change D (((x.1 : U0) + (y.1 : U0) : U0) : U) + _ = _
          rw [h]
          change _ = (D ((x.1 : U0) : U) + ∑ j, x.2 j • b.ψ j) +
            (D ((y.1 : U0) : U) + ∑ j, y.2 j • b.ψ j)
          simp only [Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
          abel
        · change b.Q (((x.1 : U0) : U) + ((y.1 : U0) : U)) + b.M.mulVec (x.2 + y.2) = _
          rw [hadd _ (x.1 : U0).2 _ (y.1 : U0).2, Matrix.mulVec_add]
          change _ = (b.Q _ + _) + (b.Q _ + _)
          abel
      map_smul' := fun c x => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · have h := hD.map_smul c (x.1 : U0)
          change D ((c • (x.1 : U0) : U0) : U) + _ = _
          rw [h]
          simp [smul_add, Finset.smul_sum, smul_smul]
        · change b.Q (c • ((x.1 : U0) : U)) + b.M.mulVec (c • x.2) = _
          rw [hsmul c _ (x.1 : U0).2, Matrix.mulVec_smul]
          change _ = c • (b.Q _ + _)
          rw [smul_add] }
  have hbij : Function.Bijective E := by
    constructor
    · intro x y h
      have h1 := congrArg (fun w => ((w.1 : S) : T)) h
      have h2 := congrArg Prod.snd h
      obtain ⟨z, -, hz⟩ := hsol _ (hS (hmem y)) (E y).2
      have hx := hz (((x.1 : U0) : U), x.2) ⟨(x.1 : U0).2, Prod.ext h1 h2⟩
      have hy := hz (((y.1 : U0) : U), y.2) ⟨(y.1 : U0).2, rfl⟩
      have e := Prod.mk.inj (hx.trans hy.symm)
      exact Prod.ext (Subtype.ext (Subtype.ext e.1)) e.2
    · rintro ⟨w, y⟩
      obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, -⟩ := hsol w (hS w.2) y
      have h1 : D u + ∑ j, p j • b.ψ j = w := congrArg Prod.fst hx
      have hk : (⟨u, hu⟩ : U0) ∈ K := by
        show D u ∈ S
        rw [eq_sub_of_add_eq h1]
        exact S.sub_mem w.2 (S.sum_mem fun j _ => S.smul_mem _ (hψ j))
      have h2 : b.Q u + b.M.mulVec p = y := congrArg Prod.snd hx
      exact ⟨(⟨⟨u, hu⟩, hk⟩, p), Prod.ext (Subtype.ext h1) h2⟩
  let e := LinearEquiv.ofBijective E hbij
  have : FiniteDimensional ℝ (K × (Fin b.m → ℝ)) := e.symm.finiteDimensional
  have : FiniteDimensional ℝ K :=
    FiniteDimensional.of_injective (LinearMap.inl ℝ K (Fin b.m → ℝ)) LinearMap.inl_injective
  simpa [Module.finrank_prod] using e.finrank_eq

/-- All framings of a linear map have the same index. -/
theorem Border.IsFraming.index_eq {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u)
    {f g : Border U T} (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) :
    f.n + g.m = g.n + f.m := by
  let S : Submodule ℝ T := Submodule.span ℝ (Set.range f.ψ ∪ Set.range g.ψ)
  have : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))
  have hS : S ≤ T0 := Submodule.span_le.2 (Set.union_subset
    (Set.range_subset_iff.2 hf.1) (Set.range_subset_iff.2 hg.1))
  have h1 := hf.finrank_eq hD S hS fun j => Submodule.subset_span (Or.inl ⟨j, rfl⟩)
  have h2 := hg.finrank_eq hD S hS fun j => Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  omega

/-- The relative sign of two framings of a linear map is `1` or `-1`. -/
theorem isUnit_relSign {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) :
    IsUnit (relSign D (U0 : Set U) T0 Q0 f g) := by
  have h := hf.index_eq hD hg
  have h0 := relSign_ne_zero hD hf hg h
  rw [relSign, if_pos ⟨hf, hg, h⟩] at h0 ⊢
  rcases SignType.trichotomy (SignType.sign (Border.compMatrix D (U0 : Set U)
    (f.padψ (f.m + g.m)) (g.padψ (f.m + g.m)) (f.padQ (f.n + g.m)) (g.padQ (f.n + g.m))
    (f.padM (f.m + g.m) (f.n + g.m)) (g.padM (f.m + g.m) (f.n + g.m))).det) with hs | hs | hs <;>
    simp [hs] at h0 ⊢

/-- The points of a subdivision of the unit interval lie in it. -/
theorem mem_Icc_of_subdivision {N : ℕ} {r : Fin (N + 2) → ℝ} (h0 : r 0 = 0)
    (h1 : r (Fin.last (N + 1)) = 1) (hm : StrictMono r) (i : Fin (N + 2)) :
    r i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨h0 ▸ hm.monotone (Fin.zero_le i), h1 ▸ hm.monotone (Fin.le_last i)⟩

variable {D : ℝ → U → T} {f0 f1 f2 : Border U T} {s s' : ℤ}

/-- Along a family of linear maps two framings differ by the sign `1` or `-1`. -/
theorem TransportSign.isUnit (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u)
    (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s) (hf0 : f0.IsFraming (D 0) U0 T0 Q0)
    (hf1 : f1.IsFraming (D 1) U0 T0 Q0) : IsUnit s := by
  obtain ⟨-, N, r, g, h0, h1, hm, hfr, -, rfl⟩ := h
  have hr := mem_Icc_of_subdivision h0 h1 hm
  refine ((isUnit_relSign (hD 0 ⟨le_rfl, zero_le_one⟩) hf0 (hfr 0 0 ⟨?_, ?_⟩)).mul
    (IsUnit.prod_iff.2 fun i _ => isUnit_relSign (hD _ (hr _))
      (hfr _ _ ⟨hm.monotone (by simp [Fin.le_def]), le_of_eq rfl⟩)
      (hfr _ _ ⟨le_rfl, hm.monotone (by simp [Fin.le_def])⟩))).mul
    (isUnit_relSign (hD 1 ⟨zero_le_one, le_rfl⟩) (hfr _ 1 ⟨?_, ?_⟩) hf1)
  · simp [h0]
  · exact (hr _).1
  · exact (hr _).2
  · rw [Fin.succ_last, h1]

/-- A family carries a border that is no framing of its first map to any other by `0` alone. -/
theorem TransportSign.eq_zero_left (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s)
    (hf0 : ¬ f0.IsFraming (D 0) U0 T0 Q0) : s = 0 := by
  obtain ⟨-, N, r, g, -, -, -, -, -, rfl⟩ := h
  have : relSign (D 0) (U0 : Set U) T0 Q0 f0 (g 0) = 0 := by
    rw [relSign, if_neg fun hc => hf0 hc.1]
  simp [this]

/-- A family carries every border to one that is no framing of its last map by `0` alone. -/
theorem TransportSign.eq_zero_right (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s)
    (hf1 : ¬ f1.IsFraming (D 1) U0 T0 Q0) : s = 0 := by
  obtain ⟨-, N, r, g, -, -, -, -, -, rfl⟩ := h
  have : relSign (D 1) (U0 : Set U) T0 Q0 (g (Fin.last N)) f1 = 0 := by
    rw [relSign, if_neg fun hc => hf1 hc.2.1]
  simp [this]

/-- Every subdivision and every choice of intermediate borders gives the same sign: along a
family of linear maps the relation holds for at most one integer. -/
theorem TransportSign.subsingleton
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u)
    (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s)
    (h' : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s') : s = s' := by
  by_cases hf0 : f0.IsFraming (D 0) U0 T0 Q0
  · by_cases hf1 : f1.IsFraming (D 1) U0 T0 Q0
    · exact h.unique hD h' (h.isUnit hD hf0 hf1).ne_zero (h'.isUnit hD hf0 hf1).ne_zero
    · rw [h.eq_zero_right hf1, h'.eq_zero_right hf1]
  · rw [h.eq_zero_left hf0, h'.eq_zero_left hf0]

/-- A map that is linear on a submodule, with right-hand sides in a submodule, is a linear
operator in the sense of transport. -/
theorem IsLinearOn.of_isLinearMap {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u) :
    IsLinearOn D (U0 : Set U) T0 :=
  ⟨⟨U0, rfl, hD⟩, T0, rfl⟩

/-- A map that is linear on the whole space is a linear operator with everything admitted. -/
theorem IsLinearOn.univ {D : U → T} (hD : IsLinearMap ℝ D) : IsLinearOn D Set.univ Set.univ :=
  ⟨⟨⊤, rfl, fun u v => hD.map_add u v, fun c u => hD.map_smul c u⟩, ⊤, rfl⟩

/-- A linear operator on a submodule is linear there. -/
theorem IsLinearOn.isLinearMap {D : U → T} {R : Set T} (h : IsLinearOn D (U0 : Set U) R) :
    IsLinearMap ℝ fun u : U0 => D u := by
  obtain ⟨⟨E, hE, hD⟩, -⟩ := h
  obtain rfl := SetLike.coe_injective hE
  exact hD

/-- Along a path of operators two borders differ by at most one sign: it depends on no subdivision
and on no intermediate border. -/
theorem TransportSign.eq_sign {U0 : Set U} {T0 : Set T}
    (h : TransportSign D U0 T0 Q0 f0 f1 s) (h' : TransportSign D U0 T0 Q0 f0 f1 s') : s = s' := by
  obtain ⟨⟨E, rfl, -⟩, F, rfl⟩ := h.1 0 ⟨le_rfl, zero_le_one⟩
  exact h.subsingleton (fun t ht => (h.1 t ht).isLinearMap) h'

/-- A non-zero sign of transport occurs only between borders of one index. -/
theorem TransportSign.index_eq {U0 : Set U} {T0 : Set T}
    (h : TransportSign D U0 T0 Q0 f0 f1 s) (hs : s ≠ 0) : f0.n + f1.m = f1.n + f0.m := by
  obtain ⟨-, N, r, g, -, -, -, -, -, rfl⟩ := h
  simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff, relSign, ne_eq, ite_eq_right_iff,
    Classical.not_imp] at hs
  obtain ⟨⟨⟨⟨-, -, e0⟩, -⟩, hi⟩, ⟨-, -, e1⟩, -⟩ := hs
  have key : ∀ i : Fin (N + 1), f0.n + (g i).m = (g i).n + f0.m := fun i => by
    induction i using Fin.induction with
    | zero => exact e0
    | succ i ih =>
      obtain ⟨⟨-, -, e⟩, -⟩ := hi i (Finset.mem_univ i)
      omega
  have := key (Fin.last N)
  omega

/-- Along the reversed family the sign is the same, with the two framings exchanged. -/
theorem TransportSign.reverse (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u)
    (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s) :
    TransportSign (fun t => D (1 - t)) (U0 : Set U) T0 Q0 f1 f0 s := by
  obtain ⟨hl, N, r, g, h0, h1, hm, hfr, hc, rfl⟩ := h
  have hr := mem_Icc_of_subdivision h0 h1 hm
  have hmaps : ∀ i : Fin (N + 1), ∀ t ∈ Set.Icc (1 - r i.castSucc.rev) (1 - r i.succ.rev),
      1 - t ∈ Set.Icc (r i.rev.castSucc) (r i.rev.succ) := fun i t ht => by
    rw [Fin.rev_castSucc, Fin.rev_succ] at ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t ht => hl _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, N, fun i => 1 - r i.rev, fun i => g i.rev, by simp [h1], by simp [h0],
    fun i j hij => sub_lt_sub_left (hm (Fin.rev_lt_rev.2 hij)) _,
    fun i t ht => hfr _ _ (hmaps i t ht), fun i w hw y => ?_, ?_⟩
  · obtain ⟨hp, hq⟩ := hc i.rev w hw y
    exact ⟨hp.comp (continuous_const.sub continuous_id).continuousOn fun t ht => hmaps i t ht,
      fun q hqm => (hq q hqm).comp (continuous_const.sub continuous_id).continuousOn
        fun t ht => hmaps i t ht⟩
  · have hprod : ∏ i : Fin N, relSign (D (1 - (1 - r i.succ.castSucc.rev))) (U0 : Set U) T0 Q0
        (g i.castSucc.rev) (g i.succ.rev) =
        ∏ i : Fin N, relSign (D (r i.succ.castSucc)) (U0 : Set U) T0 Q0 (g i.castSucc)
          (g i.succ) := by
      rw [← Equiv.prod_comp Fin.revPerm fun i : Fin N =>
        relSign (D (r i.succ.castSucc)) (U0 : Set U) T0 Q0 (g i.castSucc) (g i.succ)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have e1 : i.succ.castSucc.rev = (i.rev : Fin N).succ.castSucc :=
        Fin.ext (by simp [Fin.val_rev]; omega)
      have e2 : i.castSucc.rev = (i.rev : Fin N).succ := Fin.rev_castSucc i
      have e3 : i.succ.rev = (i.rev : Fin N).castSucc := Fin.rev_succ i
      rw [sub_sub_cancel, e1, e2, e3, relSign_comm (hD _ (hr _))]
      rfl
    simp only [Fin.rev_zero, Fin.rev_last, sub_zero, sub_self]
    rw [hprod, relSign_comm (g := g (Fin.last N)) (hD 1 ⟨zero_le_one, le_rfl⟩),
      relSign_comm (f := g 0) (hD 0 ⟨le_rfl, zero_le_one⟩)]
    ring

/-- Along a family followed by a second one, which starts where the first ends, the signs
multiply. -/
theorem TransportSign.trans {D' : ℝ → U → T} (hD : IsLinearMap ℝ fun u : U0 => D 1 u)
    (hjoin : D' 0 = D 1) (hf1 : f1.IsFraming (D 1) U0 T0 Q0)
    (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s)
    (h' : TransportSign D' (U0 : Set U) T0 Q0 f1 f2 s') :
    TransportSign (fun t => if t ≤ 1 / 2 then D (2 * t) else D' (2 * t - 1)) (U0 : Set U) T0 Q0
      f0 f2 (s * s') := by
  obtain ⟨hl, N, r, g, h0, h1, hm, hfr, hc, rfl⟩ := h
  obtain ⟨hl', N', r', g', h0', h1', hm', hfr', hc', rfl⟩ := h'
  have hr := mem_Icc_of_subdivision h0 h1 hm
  have hr' := mem_Icc_of_subdivision h0' h1' hm'
  let E : ℝ → U → T := fun t => if t ≤ 1 / 2 then D (2 * t) else D' (2 * t - 1)
  have hEl : ∀ t, t ≤ 1 / 2 → E t = D (2 * t) := fun t ht => if_pos ht
  have hEr : ∀ t, 1 / 2 ≤ t → E t = D' (2 * t - 1) := fun t ht => by
    by_cases hle : t ≤ 1 / 2
    · obtain rfl := le_antisymm hle ht
      rw [hEl _ le_rfl]
      norm_num [hjoin]
    · exact if_neg hle
  -- the joined subdivision and borders
  let R : Fin (N + (N' + 1) + 2) → ℝ := fun i =>
    if hi : (i : ℕ) < N + 1 then r ⟨i, by omega⟩ / 2
    else (1 + r' ⟨(i : ℕ) - (N + 1), by omega⟩) / 2
  let G : Fin (N + (N' + 1) + 1) → Border U T := fun i =>
    if hi : (i : ℕ) < N + 1 then g ⟨i, hi⟩ else g' ⟨(i : ℕ) - (N + 1), by omega⟩
  have Rl : ∀ (i : Fin (N + (N' + 1) + 2)) (k : Fin (N + 2)), (i : ℕ) = k → R i = r k / 2 := by
    intro i k hik
    by_cases hi : (i : ℕ) < N + 1
    · simp only [R, dif_pos hi]
      rw [Fin.ext (a := ⟨(i : ℕ), by omega⟩) (b := k) hik]
    · have hk : k = Fin.last (N + 1) := Fin.ext (by simp; omega)
      simp only [R, dif_neg hi]
      have : (⟨(i : ℕ) - (N + 1), by omega⟩ : Fin (N' + 2)) = 0 := Fin.ext (by simp; omega)
      rw [this, hk, h0', h1]
      norm_num
  have Rr : ∀ (i : Fin (N + (N' + 1) + 2)) (k : Fin (N' + 2)), (i : ℕ) = N + 1 + k →
      R i = (1 + r' k) / 2 := by
    intro i k hik
    simp only [R, dif_neg (show ¬ (i : ℕ) < N + 1 by omega)]
    rw [Fin.ext (a := ⟨(i : ℕ) - (N + 1), by omega⟩) (b := k) (by simp; omega)]
  have Gl : ∀ (i : Fin (N + (N' + 1) + 1)) (k : Fin (N + 1)), (i : ℕ) = k → G i = g k := by
    intro i k hik
    simp only [G, dif_pos (show (i : ℕ) < N + 1 by omega)]
    rw [Fin.ext (a := ⟨(i : ℕ), by omega⟩) (b := k) hik]
  have Gr : ∀ (i : Fin (N + (N' + 1) + 1)) (k : Fin (N' + 1)), (i : ℕ) = N + 1 + k →
      G i = g' k := by
    intro i k hik
    simp only [G, dif_neg (show ¬ (i : ℕ) < N + 1 by omega)]
    rw [Fin.ext (a := ⟨(i : ℕ) - (N + 1), by omega⟩) (b := k) (by simp; omega)]
  have split : ∀ i : Fin (N + (N' + 1) + 1), (∃ k : Fin (N + 1), (i : ℕ) = k) ∨
      ∃ k : Fin (N' + 1), (i : ℕ) = N + 1 + k := fun i => by
    rcases Nat.lt_or_ge (i : ℕ) (N + 1) with hi | hi
    · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
    · exact Or.inr ⟨⟨(i : ℕ) - (N + 1), by omega⟩, by simp; omega⟩
  have hR0 : R 0 = 0 := by rw [Rl 0 0 rfl, h0, zero_div]
  have hR1 : R (Fin.last _) = 1 := by
    rw [Rr _ (Fin.last (N' + 1)) (by simp; omega), h1']
    norm_num
  have hRm : StrictMono R := Fin.strictMono_iff_lt_succ.2 fun i => by
    rcases split i with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [Rl i.castSucc k.castSucc (by simpa using hk), Rl i.succ k.succ (by simpa using hk)]
      exact div_lt_div_of_pos_right (hm Fin.castSucc_lt_succ) two_pos
    · rw [Rr i.castSucc k.castSucc (by simpa using hk),
        Rr i.succ k.succ (by simp; omega)]
      linarith [hm' (Fin.castSucc_lt_succ (i := k))]
  have hfrG : ∀ i, ∀ t ∈ Set.Icc (R i.castSucc) (R i.succ), (G i).IsFraming (E t) U0 T0 Q0 := by
    intro i t ht
    rcases split i with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [Rl i.castSucc k.castSucc (by simpa using hk), Rl i.succ k.succ (by simpa using hk)] at ht
      rw [Gl i k hk, hEl t (by linarith [ht.2, (hr k.succ).2])]
      exact hfr k _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [Rr i.castSucc k.castSucc (by simpa using hk), Rr i.succ k.succ (by simp; omega)] at ht
      rw [Gr i k hk, hEr t (by linarith [ht.1, (hr' k.castSucc).1])]
      exact hfr' k _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcG : ∀ i, ∀ w ∈ T0, ∀ y : Fin (G i).n → ℝ,
      ContinuousOn (fun t => (Border.solve (E t) U0 (G i).ψ (G i).Q (G i).M (w, y)).2)
          (Set.Icc (R i.castSucc) (R i.succ)) ∧
        ∀ q ∈ Q0, ContinuousOn (fun t => q (Border.solve (E t) U0 (G i).ψ (G i).Q (G i).M
          (w, y)).1) (Set.Icc (R i.castSucc) (R i.succ)) := by
    intro i
    rcases split i with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [Rl i.castSucc k.castSucc (by simpa using hk), Rl i.succ k.succ (by simpa using hk),
        Gl i k hk]
      intro w hw y
      have hmap : Set.MapsTo (fun t : ℝ => 2 * t) (Set.Icc (r k.castSucc / 2) (r k.succ / 2))
          (Set.Icc (r k.castSucc) (r k.succ)) := fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hE : ∀ t ∈ Set.Icc (r k.castSucc / 2) (r k.succ / 2), E t = D (2 * t) := fun t ht =>
        hEl t (by linarith [ht.2, (hr k.succ).2])
      refine ⟨((hc k w hw y).1.comp (continuous_const_mul 2).continuousOn hmap).congr
        fun t ht => ?_, fun q hq => (((hc k w hw y).2 q hq).comp
          (continuous_const_mul 2).continuousOn hmap).congr fun t ht => ?_⟩ <;>
        simp [hE t ht]
    · rw [Rr i.castSucc k.castSucc (by simpa using hk), Rr i.succ k.succ (by simp; omega),
        Gr i k hk]
      intro w hw y
      have hcont : Continuous fun t : ℝ => 2 * t - 1 := by fun_prop
      have hmap : Set.MapsTo (fun t : ℝ => 2 * t - 1)
          (Set.Icc ((1 + r' k.castSucc) / 2) ((1 + r' k.succ) / 2))
          (Set.Icc (r' k.castSucc) (r' k.succ)) := fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hE : ∀ t ∈ Set.Icc ((1 + r' k.castSucc) / 2) ((1 + r' k.succ) / 2),
          E t = D' (2 * t - 1) := fun t ht => hEr t (by linarith [ht.1, (hr' k.castSucc).1])
      refine ⟨((hc' k w hw y).1.comp hcont.continuousOn hmap).congr
        fun t ht => ?_, fun q hq => (((hc' k w hw y).2 q hq).comp
          hcont.continuousOn hmap).congr fun t ht => ?_⟩ <;>
        simp [hE t ht]
  refine ⟨fun t ht => ?_, N + (N' + 1), R, G, hR0, hR1, hRm, hfrG, hcG, ?_⟩
  · show IsLinearOn (E t) _ _
    by_cases hle : t ≤ 1 / 2
    · rw [hEl t hle]
      exact hl _ ⟨by linarith [ht.1], by linarith⟩
    · rw [hEr t (le_of_not_ge hle)]
      exact hl' _ ⟨by linarith [not_le.1 hle], by linarith [ht.2]⟩
  -- the product along the joined chain
  have hN : (g (Fin.last N)).IsFraming (D 1) U0 T0 Q0 :=
    hfr _ 1 ⟨(hr _).2, by rw [Fin.succ_last, h1]⟩
  have hN' : (g' 0).IsFraming (D 1) U0 T0 Q0 :=
    hjoin ▸ hfr' 0 0 ⟨by simp [h0'], (hr' _).1⟩
  have hmid := relSign_mul hD hN hf1 hN' (hN.index_eq hD hf1) (hf1.index_eq hD hN')
  show relSign (E 0) (U0 : Set U) T0 Q0 f0 (G 0) *
    (∏ i : Fin (N + (N' + 1)), relSign (E (R i.succ.castSucc)) (U0 : Set U) T0 Q0 (G i.castSucc) (G i.succ)) *
    relSign (E 1) (U0 : Set U) T0 Q0 (G (Fin.last _)) f2 = _
  rw [Gl 0 0 rfl, hEl 0 (by norm_num), mul_zero, Gr (Fin.last _) (Fin.last N') (by simp; omega),
    hEr 1 (by norm_num), Fin.prod_univ_add, Fin.prod_univ_succ (n := N')]
  have p1 : ∀ i : Fin N, relSign (E (R (Fin.castAdd (N' + 1) i).succ.castSucc)) (U0 : Set U) T0 Q0
      (G (Fin.castAdd (N' + 1) i).castSucc) (G (Fin.castAdd (N' + 1) i).succ) =
      relSign (D (r i.succ.castSucc)) (U0 : Set U) T0 Q0 (g i.castSucc) (g i.succ) := fun i => by
    rw [Rl _ i.succ.castSucc (by simp), Gl _ i.castSucc (by simp), Gl _ i.succ (by simp),
      hEl _ (by linarith [(hr i.succ.castSucc).2]), mul_div_cancel₀ _ two_ne_zero]
  have p2 : relSign (E (R (Fin.natAdd N (0 : Fin (N' + 1))).succ.castSucc)) (U0 : Set U) T0 Q0
      (G (Fin.natAdd N (0 : Fin (N' + 1))).castSucc) (G (Fin.natAdd N (0 : Fin (N' + 1))).succ) =
      relSign (D 1) (U0 : Set U) T0 Q0 (g (Fin.last N)) f1 *
        relSign (D 1) (U0 : Set U) T0 Q0 f1 (g' 0) := by
    rw [hmid, Rl _ (Fin.last (N + 1)) (by simp), Gl _ (Fin.last N) (by simp),
      Gr _ 0 (by simp), h1, hEl _ le_rfl]
    norm_num
  have p3 : ∀ i : Fin N', relSign (E (R (Fin.natAdd N i.succ).succ.castSucc)) (U0 : Set U) T0 Q0
      (G (Fin.natAdd N i.succ).castSucc) (G (Fin.natAdd N i.succ).succ) =
      relSign (D' (r' i.succ.castSucc)) (U0 : Set U) T0 Q0 (g' i.castSucc) (g' i.succ) := fun i => by
    rw [Rr _ i.succ.castSucc (by simp; omega), Gr _ i.castSucc (by simp; omega),
      Gr _ i.succ (by simp; omega), hEr _ (by linarith [(hr' i.succ.castSucc).1])]
    norm_num [mul_div_cancel₀]
  simp only [p1, p2, p3]
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, hjoin]
  ring

end SingularInstanton
