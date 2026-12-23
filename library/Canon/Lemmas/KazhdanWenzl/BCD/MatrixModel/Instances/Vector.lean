/-
The braiding data of the vector representations of orthogonal and symplectic type, at every
nonzero complex parameter.
-/
import Canon.Lemmas.BMW.VectorDatum
import Canon.Lemmas.KazhdanWenzl.BCD.Families
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Instances.Datum
import Mathlib.Analysis.Complex.Basic

/-!
# Matrix models of the orthogonal and the symplectic families

For every nonzero complex `q`, also for `q = ±1` and for the roots of unity, the braiding of the
vector representation is a braiding datum with the parameters of the family: the relations hold
away from `q ^ 2 = 1` by the coordinate data, and everywhere by continuity.

* `KazhdanWenzl.BraidDatum.vectorCrossing`, `vectorCup`, `vectorCap`, `vectorCharge`: the closed
  formulas, with `continuousAt_vectorCrossing` and its analogues.
* `KazhdanWenzl.BraidDatum.orth`, `KazhdanWenzl.BraidDatum.symp`: the data of the two families.
-/

namespace KazhdanWenzl

open WordArray YangBaxter Filter
open scoped Topology

universe u

section Formulas

variable {k : Type u} [Field k] (ε : ℤˣ) (n : ℕ) (q : k)

namespace BraidDatum

/-- The crossing of the vector representation. -/
def vectorCrossing : Arr k (Fin n) :=
  crossingArr fun x y u v => vectorBraiding ε n q (x, y) (u, v)

/-- The cup of the vector representation. -/
def vectorCup : Arr k (Fin n) :=
  cupArr fun i j => if i = Fin.rev j then vectorWeight ε n q j else 0

/-- The cap of the vector representation. -/
def vectorCap : Arr k (Fin n) :=
  capArr fun i j => if j = Fin.rev i then (vectorWeight ε n q i)⁻¹ else 0

/-- The charge of the vector representation. -/
def vectorCharge (i : Fin n) : k :=
  ((ε : ℤ) : k) * q ^ (-vectorRho ε n i)

variable {ε n q}

/-- The weights of the invariant vector do not vanish. -/
theorem vectorWeight_ne_zero (hq : q ≠ 0) (i : Fin n) : vectorWeight ε n q i ≠ 0 := by
  unfold vectorWeight
  split_ifs
  · exact one_ne_zero
  · exact mul_ne_zero (by rcases Int.units_eq_one_or ε with h | h <;> simp [h])
      (zpow_ne_zero _ hq)

end BraidDatum

end Formulas

section Continuity

variable {ε : ℤˣ} {n : ℕ} {t : ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A composite of continuous families of arrays is continuous. -/
theorem continuousAt_comp (m : ℕ) {f g : ℂ → Arr ℂ ι} (hf : ContinuousAt f t)
    (hg : ContinuousAt g t) : ContinuousAt (fun q => comp m (f q) (g q)) t := by
  refine continuousAt_pi.2 fun K => continuousAt_pi.2 fun L => ?_
  simp only [comp_apply]
  exact tendsto_finsetSum _ fun J _ =>
    ((continuousAt_pi.1 (continuousAt_pi.1 hf K) J).mul (continuousAt_pi.1 (continuousAt_pi.1 hg J)
      L))

omit [Fintype ι] in
/-- A continuous family of arrays with strands on the left is continuous. -/
theorem continuousAt_padL (a : ℕ) {f : ℂ → Arr ℂ ι} (hf : ContinuousAt f t) :
    ContinuousAt (fun q => padL a (f q)) t := by
  refine continuousAt_pi.2 fun K => continuousAt_pi.2 fun L => ?_
  simp only [padL, kron_apply]
  exact continuousAt_const.mul (continuousAt_pi.1 (continuousAt_pi.1 hf _) _)

omit [Fintype ι] in
/-- A continuous family of arrays with strands on the right is continuous. -/
theorem continuousAt_padR (m p : ℕ) (b : ℕ) {f : ℂ → Arr ℂ ι} (hf : ContinuousAt f t) :
    ContinuousAt (fun q => padR m p (f q) b) t := by
  refine continuousAt_pi.2 fun K => continuousAt_pi.2 fun L => ?_
  simp only [padR, kron_apply]
  exact (continuousAt_pi.1 (continuousAt_pi.1 hf _) _).mul continuousAt_const

omit [Fintype ι] [DecidableEq ι] in
/-- Two functions that are continuous at `t ≠ 0` and agree where `q ^ 2 ≠ 1` agree at `t`. -/
theorem eq_of_continuousAt {E : Type*} [TopologicalSpace E] [T2Space E] {f g : ℂ → E}
    (hf : ContinuousAt f t) (hg : ContinuousAt g t) {U : Set ℂ} (hU : U ∈ 𝓝 t)
    (h : ∀ q ∈ U, q ≠ 0 → q ^ 2 - 1 ≠ 0 → f q = g q) : f t = g t := by
  refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) (l := 𝓝[≠] t) ?_
  have hfin : ({0, 1, -1} : Set ℂ).Finite := Set.toFinite _
  filter_upwards [hfin.compl_mem_cofinite |> fun h => nhdsNE_le_cofinite t h,
    mem_nhdsWithin_of_mem_nhds hU] with q hq hqU
  refine h q hqU (fun h0 => hq (by simp [h0])) fun h0 => hq ?_
  rcases sq_eq_one_iff.1 (sub_eq_zero.1 h0) with e | e <;> simp [e]

namespace BraidDatum

/-- The weights of the invariant vector are continuous. -/
theorem continuousAt_vectorWeight (ht : t ≠ 0) (i : Fin n) :
    ContinuousAt (fun q => vectorWeight ε n q i) t := by
  unfold vectorWeight
  split_ifs
  · exact continuousAt_const
  · exact continuousAt_const.mul (continuousAt_zpow₀ _ _ (Or.inl ht))

/-- The crossing of the vector representation is continuous in the parameter. -/
theorem continuousAt_vectorCrossing (ht : t ≠ 0) :
    ContinuousAt (fun q => vectorCrossing ε n q) t := by
  refine continuousAt_pi.2 fun K => continuousAt_pi.2 fun L => ?_
  simp only [vectorCrossing, crossingArr]
  split
  · have hz : ContinuousAt (fun q : ℂ => q - q⁻¹) t := continuousAt_id.sub (continuousAt_inv₀ ht)
    simp only [vectorBraiding]
    refine ((ContinuousAt.add ?_ ?_).sub ?_)
    · split_ifs <;> first
        | exact continuousAt_const | exact continuousAt_id | exact continuousAt_inv₀ ht
    · split_ifs <;> first | exact continuousAt_const | exact hz
    · split_ifs <;> first
        | exact continuousAt_const
        | exact hz.mul ((continuousAt_vectorWeight ht _).div (continuousAt_vectorWeight ht _)
            (vectorWeight_ne_zero ht _))
  · exact continuousAt_const

/-- The cup of the vector representation is continuous in the parameter. -/
theorem continuousAt_vectorCup (ht : t ≠ 0) : ContinuousAt (fun q => vectorCup ε n q) t := by
  refine continuousAt_pi.2 fun K => continuousAt_pi.2 fun L => ?_
  simp only [vectorCup, cupArr]
  split
  · split_ifs <;> first | exact continuousAt_const | exact continuousAt_vectorWeight ht _
  · exact continuousAt_const

/-- The cap of the vector representation is continuous in the parameter. -/
theorem continuousAt_vectorCap (ht : t ≠ 0) : ContinuousAt (fun q => vectorCap ε n q) t := by
  refine continuousAt_pi.2 fun K => continuousAt_pi.2 fun L => ?_
  simp only [vectorCap, capArr]
  split
  · split_ifs <;> first
      | exact continuousAt_const
      | exact (continuousAt_vectorWeight ht _).inv₀ (vectorWeight_ne_zero ht _)
  · exact continuousAt_const

/-- The charge of the vector representation is continuous in the parameter. -/
theorem continuousAt_vectorCharge (ht : t ≠ 0) (i : Fin n) :
    ContinuousAt (fun q => vectorCharge ε n q i) t :=
  continuousAt_const.mul (continuousAt_zpow₀ _ _ (Or.inl ht))

/-- The charge of a word is continuous in the parameter. -/
theorem continuousAt_wordWeight (ht : t ≠ 0) (L : List (Fin n)) :
    ContinuousAt (fun q => wordWeight (vectorCharge ε n q) L) t := by
  induction L with
  | nil => exact continuousAt_const
  | cons i L ih =>
    simp only [wordWeight, List.map_cons, List.prod_cons] at ih ⊢
    exact (continuousAt_vectorCharge ht i).mul ih

/-- A continuous function with the values of the quantum integer. -/
theorem exists_qInt_eq (m : ℕ) : ∃ f : ℂ → ℂ,
    (∀ z : ℂˣ, f z = TubaWenzl.qInt z m) ∧ ∀ s : ℂ, s ≠ 0 → ContinuousAt f s := by
  induction m with
  | zero => exact ⟨fun _ => 0, fun _ => rfl, fun _ _ => continuousAt_const⟩
  | succ m ih =>
    obtain ⟨f, hf, hc⟩ := ih
    exact ⟨fun q => q ^ m + q⁻¹ * f q, fun z => by simp only [hf, TubaWenzl.qInt],
      fun s hs => (continuousAt_id.pow m).add ((continuousAt_inv₀ hs).mul (hc s hs))⟩

end BraidDatum

end Continuity

namespace BraidDatum

open BMW

variable {ε : ℤˣ} {n : ℕ}

/-- A relation between the tensors of the vector representation that holds for every coordinate
datum holds at every parameter, if its two sides are continuous. -/
theorem eq_of_isVector
    (hgen : ∀ q : ℂ, q ≠ 0 → q ^ 2 - 1 ≠ 0 → ∃ d : Datum ℂ ℂ (Fin n), IsVector ε n q d)
    {m : ℕ} (hm : (m : ℤ) = n - ε) {t : ℂˣ} (ht : 1 + ((ε : ℤ) : ℂ) * TubaWenzl.qInt t m ≠ 0)
    {E : Type*} [TopologicalSpace E] [T2Space E] {f g : ℂ → E} (hf : ContinuousAt f (t : ℂ))
    (hg : ContinuousAt g (t : ℂ))
    (h : ∀ (P : TubaWenzl.Param ℂ) (B : BraidDatum P (Fin n)),
      B.X = vectorCrossing ε n (P.q : ℂ) → B.C = vectorCup ε n (P.q : ℂ) →
      B.D = vectorCap ε n (P.q : ℂ) → B.μ = vectorCharge ε n (P.q : ℂ) →
      (P.r : ℂ) = ((ε : ℤ) : ℂ) * (P.q : ℂ) ^ m →
      P.d = 1 + ((ε : ℤ) : ℂ) * TubaWenzl.qInt P.q m → f P.q = g P.q) : f t = g t := by
  obtain ⟨l, hl, hlc⟩ := exists_qInt_eq m
  have hne : ∀ s : ℂ, s ≠ 0 → s ^ 2 - 1 ≠ 0 → 1 + ((ε : ℤ) : ℂ) * l s ≠ 0 → f s = g s := by
    intro s hs hs2 hd
    obtain ⟨d, hd'⟩ := hgen s hs hs2
    have hr : ((ε : ℤ) : ℂ) * s ^ m ≠ 0 :=
      mul_ne_zero (by rcases Int.units_eq_one_or ε with h | h <;> simp [h]) (pow_ne_zero _ hs)
    let P : TubaWenzl.Param ℂ :=
      { q := Units.mk0 s hs
        r := Units.mk0 _ hr
        d := 1 + ((ε : ℤ) : ℂ) * TubaWenzl.qInt (Units.mk0 s hs) m
        d_ne := by rwa [← hl (Units.mk0 s hs), Units.val_mk0]
        skein := by
          have e := TubaWenzl.qInt_mul_sub (q := Units.mk0 s hs) m
          simp only [Units.val_mk0, inv_pow] at e
          rw [Units.val_mk0, Units.val_mk0, mul_inv, intCast_units_inv, add_sub_cancel_left]
          linear_combination -((ε : ℤ) : ℂ) * e }
    have ha : d.a = (P.r : ℂ) := by
      rw [hd'.a_eq, ← hm, zpow_natCast]
      rfl
    refine h P (BraidDatum.ofDatum P d hd'.q_eq ha) ?_ ?_ ?_ ?_ rfl rfl
    · exact congrArg crossingArr (funext₂ fun x y => funext₂ fun u v => hd'.X_eq x y u v)
    · exact congrArg cupArr (funext₂ hd'.C_eq)
    · exact congrArg capArr (funext₂ hd'.D_eq)
    · exact funext hd'.μ_eq
  have hU : ContinuousAt (fun s => 1 + ((ε : ℤ) : ℂ) * l s) (t : ℂ) :=
    continuousAt_const.add (continuousAt_const.mul (hlc _ t.ne_zero))
  exact eq_of_continuousAt hf hg (hU.eventually_ne (by rwa [hl]))
    fun s hd hs hs2 => hne s hs hs2 hd

/-- The braiding datum of the vector representation at one parameter, from the coordinate data
at the nearby ones. -/
noncomputable def ofVector (P : TubaWenzl.Param ℂ)
    (hgen : ∀ q : ℂ, q ≠ 0 → q ^ 2 - 1 ≠ 0 → ∃ d : Datum ℂ ℂ (Fin n), IsVector ε n q d)
    {m : ℕ} (hm : (m : ℤ) = n - ε) (hr : (P.r : ℂ) = ((ε : ℤ) : ℂ) * (P.q : ℂ) ^ m)
    (hd : P.d = 1 + ((ε : ℤ) : ℂ) * TubaWenzl.qInt P.q m) : BraidDatum P (Fin n) where
  X := vectorCrossing ε n (P.q : ℂ)
  C := vectorCup ε n (P.q : ℂ)
  D := vectorCap ε n (P.q : ℂ)
  μ := vectorCharge ε n (P.q : ℂ)
  X_mem := crossingArr_mem _
  C_mem := cupArr_mem _
  D_mem := capArr_mem _
  loop := by
    obtain ⟨l, hl, hlc⟩ := exists_qInt_eq m
    rw [hd, ← hl]
    refine eq_of_isVector hgen hm (hd ▸ P.d_ne)
      (f := fun q => comp 2 (vectorCup ε n q) (vectorCap ε n q))
      (g := fun q => (1 + ((ε : ℤ) : ℂ) * l q) • one ℂ (Fin n) 0)
      (continuousAt_comp 2 (continuousAt_vectorCup P.q.ne_zero)
        (continuousAt_vectorCap P.q.ne_zero))
      ((continuousAt_const.add (continuousAt_const.mul (hlc _ P.q.ne_zero))).smul
        continuousAt_const) ?_
    intro Q B _ hC hD _ _ hQd
    rw [← hC, ← hD, B.loop, hQd, hl]
  quad := by
    have hX := continuousAt_vectorCrossing (ε := ε) (n := n) P.q.ne_zero
    have hi := continuousAt_inv₀ P.q.ne_zero
    have hrc : ContinuousAt (fun q : ℂ => (((ε : ℤ) : ℂ) * q ^ m)⁻¹) (P.q : ℂ) :=
      ContinuousAt.inv₀ (continuousAt_const.mul (continuousAt_id.pow m))
        (show ((ε : ℤ) : ℂ) * (P.q : ℂ) ^ m ≠ 0 from hr ▸ P.r.ne_zero)
    rw [TubaWenzl.Param.eta, hr]
    refine eq_of_isVector hgen hm (hd ▸ P.d_ne)
      (f := fun q => comp 2 (vectorCrossing ε n q) (vectorCrossing ε n q))
      (g := fun q => one ℂ (Fin n) 2 + (q - q⁻¹) • vectorCrossing ε n q -
        ((q - q⁻¹) * (((ε : ℤ) : ℂ) * q ^ m)⁻¹) • comp 0 (vectorCap ε n q) (vectorCup ε n q))
      (continuousAt_comp 2 hX hX)
      ((continuousAt_const.add ((continuousAt_id.sub hi).smul hX)).sub
        (((continuousAt_id.sub hi).mul hrc).smul (continuousAt_comp 0
          (continuousAt_vectorCap P.q.ne_zero) (continuousAt_vectorCup P.q.ne_zero)))) ?_
    intro Q B hBX hC hD _ hQr _
    rw [← hBX, ← hC, ← hD, B.quad, hQr]
    rfl
  twist_C := by
    have hC := continuousAt_vectorCup (ε := ε) (n := n) P.q.ne_zero
    have hrc : ContinuousAt (fun q : ℂ => (((ε : ℤ) : ℂ) * q ^ m)⁻¹) (P.q : ℂ) :=
      ContinuousAt.inv₀ (continuousAt_const.mul (continuousAt_id.pow m))
        (show ((ε : ℤ) : ℂ) * (P.q : ℂ) ^ m ≠ 0 from hr ▸ P.r.ne_zero)
    rw [hr]
    refine eq_of_isVector hgen hm (hd ▸ P.d_ne)
      (f := fun q => comp 2 (vectorCup ε n q) (vectorCrossing ε n q))
      (g := fun q => (((ε : ℤ) : ℂ) * q ^ m)⁻¹ • vectorCup ε n q)
      (continuousAt_comp 2 hC (continuousAt_vectorCrossing P.q.ne_zero)) (hrc.smul hC) ?_
    intro Q B hBX hBC _ _ hQr _
    rw [← hBX, ← hBC, B.twist_C, hQr]
  twist_D := by
    have hD := continuousAt_vectorCap (ε := ε) (n := n) P.q.ne_zero
    have hrc : ContinuousAt (fun q : ℂ => (((ε : ℤ) : ℂ) * q ^ m)⁻¹) (P.q : ℂ) :=
      ContinuousAt.inv₀ (continuousAt_const.mul (continuousAt_id.pow m))
        (show ((ε : ℤ) : ℂ) * (P.q : ℂ) ^ m ≠ 0 from hr ▸ P.r.ne_zero)
    rw [hr]
    refine eq_of_isVector hgen hm (hd ▸ P.d_ne)
      (f := fun q => comp 2 (vectorCrossing ε n q) (vectorCap ε n q))
      (g := fun q => (((ε : ℤ) : ℂ) * q ^ m)⁻¹ • vectorCap ε n q)
      (continuousAt_comp 2 (continuousAt_vectorCrossing P.q.ne_zero) hD) (hrc.smul hD) ?_
    intro Q B hBX _ hBD _ hQr _
    rw [← hBX, ← hBD, B.twist_D, hQr]
  braid := by
    have hX := continuousAt_vectorCrossing (ε := ε) (n := n) P.q.ne_zero
    exact eq_of_isVector hgen hm (hd ▸ P.d_ne)
      (f := fun q => comp 3 (comp 3 (padR 2 2 (vectorCrossing ε n q) 1)
        (padL 1 (vectorCrossing ε n q))) (padR 2 2 (vectorCrossing ε n q) 1))
      (g := fun q => comp 3 (comp 3 (padL 1 (vectorCrossing ε n q))
        (padR 2 2 (vectorCrossing ε n q) 1)) (padL 1 (vectorCrossing ε n q)))
      (continuousAt_comp 3 (continuousAt_comp 3 (continuousAt_padR 2 2 1 hX)
        (continuousAt_padL 1 hX)) (continuousAt_padR 2 2 1 hX))
      (continuousAt_comp 3 (continuousAt_comp 3 (continuousAt_padL 1 hX)
        (continuousAt_padR 2 2 1 hX)) (continuousAt_padL 1 hX))
      fun Q B h _ _ _ _ _ => by rw [← h]; exact B.braid
  snake₁ := eq_of_isVector hgen hm (hd ▸ P.d_ne)
    (f := fun q => comp 3 (padL 1 (vectorCup ε n q)) (padR 2 0 (vectorCap ε n q) 1))
    (g := fun _ => one ℂ (Fin n) 1)
    (continuousAt_comp 3 (continuousAt_padL 1 (continuousAt_vectorCup P.q.ne_zero))
      (continuousAt_padR 2 0 1 (continuousAt_vectorCap P.q.ne_zero)))
    continuousAt_const fun Q B _ hC hD _ _ _ => by rw [← hC, ← hD]; exact B.snake₁
  snake₂ := eq_of_isVector hgen hm (hd ▸ P.d_ne)
    (f := fun q => comp 3 (padR 0 2 (vectorCup ε n q) 1) (padL 1 (vectorCap ε n q)))
    (g := fun _ => one ℂ (Fin n) 1)
    (continuousAt_comp 3 (continuousAt_padR 0 2 1 (continuousAt_vectorCup P.q.ne_zero))
      (continuousAt_padL 1 (continuousAt_vectorCap P.q.ne_zero)))
    continuousAt_const fun Q B _ hC hD _ _ _ => by rw [← hC, ← hD]; exact B.snake₂
  slideC₁ := by
    have hX := continuousAt_vectorCrossing (ε := ε) (n := n) P.q.ne_zero
    have hC := continuousAt_vectorCup (ε := ε) (n := n) P.q.ne_zero
    exact eq_of_isVector hgen hm (hd ▸ P.d_ne)
      (f := fun q => comp 3 (comp 3 (padL 1 (vectorCup ε n q))
        (padR 2 2 (vectorCrossing ε n q) 1)) (padL 1 (vectorCrossing ε n q)))
      (g := fun q => padR 0 2 (vectorCup ε n q) 1)
      (continuousAt_comp 3 (continuousAt_comp 3 (continuousAt_padL 1 hC)
        (continuousAt_padR 2 2 1 hX)) (continuousAt_padL 1 hX))
      (continuousAt_padR 0 2 1 hC) fun Q B h h' _ _ _ _ => by rw [← h, ← h']; exact B.slideC₁
  slideC₂ := by
    have hX := continuousAt_vectorCrossing (ε := ε) (n := n) P.q.ne_zero
    have hC := continuousAt_vectorCup (ε := ε) (n := n) P.q.ne_zero
    exact eq_of_isVector hgen hm (hd ▸ P.d_ne)
      (f := fun q => comp 3 (comp 3 (padR 0 2 (vectorCup ε n q) 1)
        (padL 1 (vectorCrossing ε n q))) (padR 2 2 (vectorCrossing ε n q) 1))
      (g := fun q => padL 1 (vectorCup ε n q))
      (continuousAt_comp 3 (continuousAt_comp 3 (continuousAt_padR 0 2 1 hC)
        (continuousAt_padL 1 hX)) (continuousAt_padR 2 2 1 hX))
      (continuousAt_padL 1 hC) fun Q B h h' _ _ _ _ => by rw [← h, ← h']; exact B.slideC₂
  slideD₁ := by
    have hX := continuousAt_vectorCrossing (ε := ε) (n := n) P.q.ne_zero
    have hD := continuousAt_vectorCap (ε := ε) (n := n) P.q.ne_zero
    exact eq_of_isVector hgen hm (hd ▸ P.d_ne)
      (f := fun q => comp 3 (comp 3 (padR 2 2 (vectorCrossing ε n q) 1)
        (padL 1 (vectorCrossing ε n q))) (padR 2 0 (vectorCap ε n q) 1))
      (g := fun q => padL 1 (vectorCap ε n q))
      (continuousAt_comp 3 (continuousAt_comp 3 (continuousAt_padR 2 2 1 hX)
        (continuousAt_padL 1 hX)) (continuousAt_padR 2 0 1 hD))
      (continuousAt_padL 1 hD) fun Q B h _ h' _ _ _ => by rw [← h, ← h']; exact B.slideD₁
  slideD₂ := by
    have hX := continuousAt_vectorCrossing (ε := ε) (n := n) P.q.ne_zero
    have hD := continuousAt_vectorCap (ε := ε) (n := n) P.q.ne_zero
    exact eq_of_isVector hgen hm (hd ▸ P.d_ne)
      (f := fun q => comp 3 (comp 3 (padL 1 (vectorCrossing ε n q))
        (padR 2 2 (vectorCrossing ε n q) 1)) (padL 1 (vectorCap ε n q)))
      (g := fun q => padR 2 0 (vectorCap ε n q) 1)
      (continuousAt_comp 3 (continuousAt_comp 3 (continuousAt_padL 1 hX)
        (continuousAt_padR 2 2 1 hX)) (continuousAt_padL 1 hD))
      (continuousAt_padR 2 0 1 hD) fun Q B h _ h' _ _ _ => by rw [← h, ← h']; exact B.slideD₂
  charge i l := eq_of_isVector hgen hm (hd ▸ P.d_ne)
    (f := fun q => ∑ j, vectorCup ε n q [] [i, j] * vectorCap ε n q [l, j] [])
    (g := fun q => if i = l then vectorCharge ε n q i else 0)
    (tendsto_finsetSum _ fun j _ =>
      (continuousAt_pi.1 (continuousAt_pi.1 (continuousAt_vectorCup P.q.ne_zero) _) _).mul
        (continuousAt_pi.1 (continuousAt_pi.1 (continuousAt_vectorCap P.q.ne_zero) _) _))
    (by
      split_ifs
      · exact continuousAt_vectorCharge P.q.ne_zero i
      · exact continuousAt_const)
    fun Q B _ hC hD hμ _ _ => by rw [← hC, ← hD, ← hμ]; exact B.charge i l
  X_balanced K L := eq_of_isVector hgen hm (hd ▸ P.d_ne)
    (f := fun q => wordWeight (vectorCharge ε n q) K * vectorCrossing ε n q K L)
    (g := fun q => wordWeight (vectorCharge ε n q) L * vectorCrossing ε n q K L)
    ((continuousAt_wordWeight P.q.ne_zero K).mul
      (continuousAt_pi.1 (continuousAt_pi.1 (continuousAt_vectorCrossing P.q.ne_zero) _) _))
    ((continuousAt_wordWeight P.q.ne_zero L).mul
      (continuousAt_pi.1 (continuousAt_pi.1 (continuousAt_vectorCrossing P.q.ne_zero) _) _))
    fun Q B h _ _ hμ _ _ => by rw [← h, ← hμ]; exact B.X_balanced K L
  C_balanced K L := eq_of_isVector hgen hm (hd ▸ P.d_ne)
    (f := fun q => wordWeight (vectorCharge ε n q) K * vectorCup ε n q K L)
    (g := fun q => wordWeight (vectorCharge ε n q) L * vectorCup ε n q K L)
    ((continuousAt_wordWeight P.q.ne_zero K).mul
      (continuousAt_pi.1 (continuousAt_pi.1 (continuousAt_vectorCup P.q.ne_zero) _) _))
    ((continuousAt_wordWeight P.q.ne_zero L).mul
      (continuousAt_pi.1 (continuousAt_pi.1 (continuousAt_vectorCup P.q.ne_zero) _) _))
    fun Q B _ h _ hμ _ _ => by rw [← h, ← hμ]; exact B.C_balanced K L
  D_balanced K L := eq_of_isVector hgen hm (hd ▸ P.d_ne)
    (f := fun q => wordWeight (vectorCharge ε n q) K * vectorCap ε n q K L)
    (g := fun q => wordWeight (vectorCharge ε n q) L * vectorCap ε n q K L)
    ((continuousAt_wordWeight P.q.ne_zero K).mul
      (continuousAt_pi.1 (continuousAt_pi.1 (continuousAt_vectorCap P.q.ne_zero) _) _))
    ((continuousAt_wordWeight P.q.ne_zero L).mul
      (continuousAt_pi.1 (continuousAt_pi.1 (continuousAt_vectorCap P.q.ne_zero) _) _))
    fun Q B _ _ h hμ _ _ => by rw [← h, ← hμ]; exact B.D_balanced K L

/-- The matrix model of the parameters of the orthogonal group of `N × N` matrices, at every
nonzero parameter. -/
noncomputable def orth {N : ℕ} (hN : 1 ≤ N) (q : ℂˣ) (h : 1 + TubaWenzl.qInt q (N - 1) ≠ 0) :
    BraidDatum (TubaWenzl.Param.orth N q h) (Fin N) :=
  ofVector (ε := 1) (m := N - 1) (TubaWenzl.Param.orth N q h)
    (fun s hs hs2 => ⟨_, orthDatum_isVector ℂ s hs hs2 N⟩)
    (by rw [Units.val_one, Nat.cast_sub hN, Nat.cast_one])
    (by simp [TubaWenzl.Param.orth]) (by simp [TubaWenzl.Param.orth])

/-- The matrix model of the parameters of the symplectic group of `2N × 2N` matrices, at every
nonzero parameter. -/
noncomputable def symp (N : ℕ) (q : ℂˣ) (h : 1 - TubaWenzl.qInt q (2 * N + 1) ≠ 0) :
    BraidDatum (TubaWenzl.Param.symp N q h) (Fin (2 * N)) :=
  ofVector (ε := -1) (m := 2 * N + 1) (TubaWenzl.Param.symp N q h)
    (fun s hs hs2 => ⟨_, sympDatum_isVector ℂ s hs hs2 N⟩)
    (by simp) (by simp [TubaWenzl.Param.symp]) (by simp [TubaWenzl.Param.symp, sub_eq_add_neg])

end BraidDatum

end KazhdanWenzl
