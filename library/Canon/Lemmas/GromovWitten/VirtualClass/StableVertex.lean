/-
The chart at a vertex of a fixed map that carries a stable curve.
-/
import Canon.Lemmas.GromovWitten.BranchMap.FormContinuity
import Canon.Lemmas.GromovWitten.BranchMap.PolarContinuity
import Canon.Lemmas.GromovWitten.CurveBundle.EulerMap
import Canon.Lemmas.GromovWitten.VirtualClass.VertexChart

/-!
# The chart at a stable vertex

Let a torus fix a stable map to the sphere, and let a stable curve of genus `g` lie over `0`, with
`n` spheres attached on which the map has the degrees `μ i`.  The vectors of the chart at this
vertex are polar parts of the orders `μ i` at the nodes and a constant.  If the residues vanish,
there is one function with these polar parts for which the constant is the mean of the branch
points.

## Main definitions

* `GromovWitten.IsVertexFunction`: the functions that belong to the vectors.
* `GromovWitten.vertexBranch`: their branch divisors.
* `GromovWitten.stableVertex`: the chart.

## Main results

* `GromovWitten.existsUnique_isVertexFunction`: there is one function for every zero of the
  residues.
* `GromovWitten.mem_zeros_stableVertex`, `GromovWitten.branch_stableVertex`: the zeros and the
  branch divisors of the chart.
-/

open Set Filter Topology StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold

noncomputable section

namespace GromovWitten

/-- The power sums of translated numbers. -/
theorem powerSum_map_add (l : ℕ) (B : Multiset ℂ) (c : ℂ) : powerSum l (B.map (· + c)) =
    ∑ j ∈ Finset.range (l + 1), powerSum j B * c ^ (l - j) * l.choose j := by
  rw [powerSum_apply, Multiset.map_map]
  simp only [Function.comp_apply, add_pow, powerSum_apply, ← Multiset.sum_map_mul_right]
  exact Multiset.sum_map_sum ..

/-- The power sums of multiples. -/
theorem powerSum_map_mul (l : ℕ) (B : Multiset ℂ) (t : ℂ) :
    powerSum l (B.map (t * ·)) = t ^ l * powerSum l B := by
  rw [powerSum_apply, powerSum_apply, Multiset.map_map, ← Multiset.sum_map_mul_left]
  exact congrArg _ (Multiset.map_congr rfl fun b _ => mul_pow t b l)

variable {g n : ℕ} {μ : Fin n → ℕ}

section Function

variable {C D : StableNodalCurve g n} {z : Fin n → C.carrier → ℂ} {c : ℂ}
  {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f f' : C.carrier → ℂ}

/-- The function `f` on the curve `C` **belongs to the vector** `x` of polar parts and the constant
`c`: it has these polar parts, and `c` is the mean of its branch points. -/
structure IsVertexFunction (C : StableNodalCurve g n) (z : Fin n → C.carrier → ℂ)
    (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (c : ℂ) (f : C.carrier → ℂ) : Prop where
  isPolarFunction : IsPolarFunction C (polarParts x z) f
  sum_polarBranch : (polarBranch C x f).sum = (polarBranch C x f).card * c

open scoped Classical in
/-- The **branch divisor** of the function that belongs to a vector and a constant, empty if there
is no function with these polar parts. -/
def vertexBranch (C : StableNodalCurve g n) (z : Fin n → C.carrier → ℂ)
    (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (c : ℂ) : Multiset ℂ :=
  if h : ∃ f, IsVertexFunction C z x c f then polarBranch C x h.choose else 0

/-- There are no branch points where there is no function. -/
theorem vertexBranch_eq_zero (h : ¬ ∃ f, IsVertexFunction C z x c f) : vertexBranch C z x c = 0 :=
  dif_neg h

/-- The branch divisor has as many points as the formula of Riemann and Hurwitz says. -/
theorem IsPolarFunction.card_polarBranch (h : IsPolarFunction C (polarParts x z) f)
    (hμ : ∀ i, 0 < μ i) (hz : ∀ i, RiemannSurface.order (z i) (C.mark i) = 1) :
    (polarBranch C x f).card + 2 = 2 * g + n + ∑ i, μ i :=
  (h.hasMarkPoles_polarParts hμ hz).card_branchDivisor fun _ _ => natDegree_polarPolynomial _

/-- The centred power sum of degree zero is the number of branch points. -/
theorem IsPolarFunction.branchPowerSum_zero (h : IsPolarFunction C (polarParts x z) f)
    (hμ : ∀ i, 0 < μ i) (hz : ∀ i, RiemannSurface.order (z i) (C.mark i) = 1) :
    branchPowerSum C z x 0 = (2 * g + n + ∑ i, μ i - 2 : ℕ) := by
  have h1 := h.card_polarBranch hμ hz
  rw [h.branchPowerSum_eq, centredPowerSum, powerSum_zero, Multiset.card_map]
  exact congrArg _ (by omega)

/-- **There is one function** for every vector whose polar parts are those of a function. -/
theorem existsUnique_isVertexFunction (hg : 2 < 2 * g + n) (hμ : ∀ i, 0 < μ i)
    (hz : ∀ i, RiemannSurface.order (z i) (C.mark i) = 1)
    (h : ∃ f, IsPolarFunction C (polarParts x z) f) (c : ℂ) : ∃! f, IsVertexFunction C z x c f := by
  obtain ⟨f, hf⟩ := h
  have hsum : ∀ a : ℂ, (polarBranch C x fun y => f y + a).sum =
      (polarBranch C x f).sum + (polarBranch C x f).card * a := fun a => by
    rw [polarBranch_add, Multiset.sum_map_add, Multiset.map_id', Multiset.map_const',
      Multiset.sum_replicate, nsmul_eq_mul]
  have h0 : ((polarBranch C x f).card : ℂ) ≠ 0 := by
    have := hf.card_polarBranch hμ hz
    exact Nat.cast_ne_zero.2 (by omega)
  refine ⟨fun y => f y + (c - (polarBranch C x f).sum / (polarBranch C x f).card),
    ⟨hf.add_const _, ?_⟩, fun f' hf' => ?_⟩
  · rw [hsum, polarBranch_add, Multiset.card_map]
    field_simp
    ring
  · obtain ⟨a, ha⟩ := hf'.isPolarFunction.exists_eq_add hf
    have h1 := hf'.sum_polarBranch
    rw [funext ha, hsum, polarBranch_add, Multiset.card_map] at h1
    refine funext fun y => (ha y).trans (congrArg _ ?_)
    rw [eq_sub_iff_add_eq, ← mul_right_inj' h0, mul_add, mul_div_cancel₀ _ h0, add_comm, h1]

namespace IsVertexFunction

/-- The branch divisor in terms of any function that belongs to the vector. -/
theorem vertexBranch_eq (h : IsVertexFunction C z x c f) :
    vertexBranch C z x c = polarBranch C x f := by
  have hex : ∃ f, IsVertexFunction C z x c f := ⟨f, h⟩
  obtain ⟨a, ha⟩ := hex.choose_spec.isPolarFunction.exists_eq_add h.isPolarFunction
  have h1 := hex.choose_spec.sum_polarBranch
  rw [vertexBranch, dif_pos hex]
  rw [funext ha, polarBranch_add] at h1 ⊢
  rcases eq_or_ne (polarBranch C x f) 0 with h0 | h0
  · rw [h0, Multiset.map_zero]
  · rw [Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
      nsmul_eq_mul, Multiset.card_map, h.sum_polarBranch, add_eq_left, mul_eq_zero,
      Nat.cast_eq_zero, Multiset.card_eq_zero] at h1
    simp [h1.resolve_left h0]

/-- The power sums of the branch points in terms of the centred ones and of the constant. -/
theorem powerSum_vertexBranch (h : IsVertexFunction C z x c f) (l : ℕ) :
    powerSum l (vertexBranch C z x c) =
      ∑ j ∈ Finset.range (l + 1), branchPowerSum C z x j * c ^ (l - j) * l.choose j := by
  have h1 : (polarBranch C x f).map (· - (polarBranch C x f).sum / (polarBranch C x f).card) =
      (polarBranch C x f).map (· - c) := by
    rcases eq_or_ne (polarBranch C x f) 0 with h0 | h0
    · rw [h0, Multiset.map_zero, Multiset.map_zero]
    · rw [h.sum_polarBranch, mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.2 fun h2 => h0 (Multiset.card_eq_zero.1 h2))]
  have h2 : powerSum l (polarBranch C x f) =
      powerSum l (((polarBranch C x f).map (· - c)).map (· + c)) := by
    simp [Multiset.map_map]
  rw [h.vertexBranch_eq, h2, powerSum_map_add]
  simp only [h.isPolarFunction.branchPowerSum_eq, centredPowerSum, h1]

/-- **Scalars** multiply the branch points. -/
theorem vertexBranch_dilatePolar (h : IsVertexFunction C z x c f) (hg : 2 < 2 * g + n)
    (hμ : ∀ i, 0 < μ i) (hz : ∀ i, RiemannSurface.order (z i) (C.mark i) = 1) {k : Fin n → ℕ}
    {m : ℕ} (hm : 0 < m) (hk : ∀ i, k i * μ i = m) (t : ℂ) :
    vertexBranch C z (dilatePolar k t x) (t ^ m * c) =
      (vertexBranch C z x c).map (t ^ m * ·) := by
  obtain ⟨f', h'⟩ := (existsUnique_isVertexFunction hg hμ hz
    ⟨_, h.isPolarFunction.dilatePolar hk t⟩ (t ^ m * c)).exists
  refine eq_of_powerSum_eq ?_ fun l _ _ => ?_
  · have h1 := h.isPolarFunction.card_polarBranch hμ hz
    have h2 := h'.isPolarFunction.card_polarBranch hμ hz
    rw [Multiset.card_map, h.vertexBranch_eq, h'.vertexBranch_eq]
    omega
  rw [powerSum_map_mul, h.powerSum_vertexBranch, h'.powerSum_vertexBranch, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : branchPowerSum C z (dilatePolar k t x) j = (t ^ m) ^ j * branchPowerSum C z x j := by
    rcases j.eq_zero_or_pos with rfl | h0
    · rw [h.isPolarFunction.branchPowerSum_zero hμ hz, h'.isPolarFunction.branchPowerSum_zero hμ hz,
        pow_zero, one_mul]
    · rw [branchPowerSum_dilatePolar hk hm h0 t, pow_mul]
  rw [h1, mul_pow, ← pow_sub_mul_pow (t ^ m) (Finset.mem_range_succ_iff.1 hj)]
  ring

/-- **Only the zero vector** has no branch points but zero. -/
theorem eq_zero (h : IsVertexFunction C z x c f) (hg : 2 < 2 * g + n) (hμ : ∀ i, 0 < μ i)
    (hz : ∀ i, RiemannSurface.order (z i) (C.mark i) = 1)
    {r : ℕ} (h0 : vertexBranch C z x c = .replicate r 0) : x = 0 ∧ c = 0 := by
  rw [h.vertexBranch_eq] at h0
  have h1 := h.sum_polarBranch
  have h2 := h.isPolarFunction.card_polarBranch hμ hz
  rw [h0, Multiset.card_replicate] at h2
  rw [h0, Multiset.sum_replicate, smul_zero, Multiset.card_replicate, eq_comm, mul_eq_zero,
    Nat.cast_eq_zero] at h1
  refine ⟨eq_zero_of_branchPowerSum hμ hz h.isPolarFunction fun l hl _ => ?_,
    h1.resolve_left (by omega)⟩
  rw [h.isPolarFunction.branchPowerSum_eq, h0, centredPowerSum, Multiset.map_replicate,
    powerSum_replicate]
  simp [show l ≠ 0 by omega]

end IsVertexFunction

end Function

/-! ### The chart -/

section Chart

variable {k : Fin n → ℕ} {m r N : ℕ} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}
  {C D : StableNodalCurve g n}

/-- Isomorphisms of curves carry the functions that belong to vectors to each other. -/
theorem IsVertexFunction.comp (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N)
    (hμ : ∀ i, 0 < μ i) {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (he : IsNodalIso C D e) {v : (polarBundle g μ k).fibre C} {c : ℂ} {f : D.carrier → ℂ}
    (h : IsVertexFunction D (z D) ((polarBundle g μ k).map e he v) c f) :
    IsVertexFunction C (z C) v c (fun y => f (e.toEquiv y)) ∧
      polarBranch C v (fun y => f (e.toEquiv y)) =
        polarBranch D ((polarBundle g μ k).map e he v) f := by
  have h1 : polarBranch C v (fun y => f (e.toEquiv y)) =
      polarBranch D ((polarBundle g μ k).map e he v) f :=
    branchDivisor_comp he (fun i => (markDeriv i e).map_eq_zero_iff) _
      (h.isPolarFunction.hasMarkPoles_polarParts hμ (hz.order_mark D))
  exact ⟨⟨h.isPolarFunction.comp he (hz.mdifferentiableAt_polarParts hN he v),
    by rw [h1, h.sum_polarBranch]⟩, h1⟩

/-- Isomorphisms of curves keep the branch divisors. -/
theorem vertexBranch_map (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N)
    (hμ : ∀ i, 0 < μ i) {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (he : IsNodalIso C D e) (v : (polarBundle g μ k).fibre C) (c : ℂ) :
    vertexBranch D (z D) ((polarBundle g μ k).map e he v) c = vertexBranch C (z C) v c := by
  by_cases hex : ∃ f, IsVertexFunction D (z D) ((polarBundle g μ k).map e he v) c f
  · obtain ⟨f, hf⟩ := hex
    obtain ⟨h1, h2⟩ := hf.comp hz hN hμ he
    rw [hf.vertexBranch_eq, h1.vertexBranch_eq, h2]
  · refine (vertexBranch_eq_zero hex).trans (vertexBranch_eq_zero fun ⟨f, hf⟩ => hex ?_).symm
    rw [← (polarBundle g μ k).map_symm_map he v] at hf
    exact ⟨_, (hf.comp hz hN hμ he.symm).1⟩

/-- The residues as a continuous map from the polar bundle. -/
def residueMap (hg : 2 < 2 * g + n) (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N) (m : ℕ) :
    C((polarBundle g μ k).Total, ((hodgeBundle g n).dual.power m).Total) where
  toFun := CurveBundle.Total.map (fun _ v => polarForm hz _ v)
    fun _ _ _ he v => polarForm_map hz hN m he v
  continuous_toFun := by
    have h := (CurveBundle.Total.continuous_map_of_frames
      (V := (polarBundle g μ k).reindex (.refl _)) (V' := (hodgeBundle g n).dual.power m)
      (f := fun _ v => polarForm hz _ v)
      (hf := fun _ _ _ he v => polarForm_map hz hN m he v) hg fun F hN' =>
        hz.continuousOn_polarForm (fun i => (hN i).trans (Nat.le_succ _)) m (.refl _) F hN').comp
      ((polarBundle g μ k).reindexHomeomorph (.refl _)).continuous
    exact h.congr fun x => Quotient.inductionOn x fun _ => rfl

/-- The zeros of the residues are the vectors of polar parts of functions. -/
theorem residueMap_mem_range (hg : 2 < 2 * g + n) (hz : IsMarkCoordinates (N + 1) z)
    (hN : ∀ i, μ i ≤ N) {m : ℕ} (v : (polarBundle g μ k).fibre C) :
    residueMap hg hz hN m (.mk v) ∈ range ((hodgeBundle g n).dual.power m).zeroSection ↔
      ∃ f, IsPolarFunction C (polarParts v (z C)) f :=
  (CurveBundle.Total.mk_mem_range_zeroSection (V := (hodgeBundle g n).dual.power m)).trans
    (polarForm_eq_zero_iff hz v)

/-- The centred power sums of the branch points are continuous on the zeros of the residues. -/
theorem exists_continuousOn_branchPowerSum (hg : 2 < 2 * g + n) (hz : IsMarkCoordinates (N + 1) z)
    (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) (j : ℕ) :
    ∃ β : (polarBundle g μ k).Total → ℂ,
      ContinuousOn β {x | ∀ C v, x = .mk v → polarForm hz C v = 0} ∧
        ∀ {C} (v : (polarBundle g μ k).fibre C), (∃ f, IsPolarFunction C (polarParts v (z C)) f) →
          β (.mk v) = branchPowerSum C (z C) v j := by
  match j with
  | 0 =>
    exact ⟨fun _ => (2 * g + n + ∑ i, μ i - 2 : ℕ), continuousOn_const, fun v ⟨f, hf⟩ =>
      (hf.branchPowerSum_zero hμ (hz.order_mark _)).symm⟩
  | 1 =>
    refine ⟨fun _ => 0, continuousOn_const, fun v ⟨f, hf⟩ => ?_⟩
    rw [hf.branchPowerSum_eq, centredPowerSum, powerSum_one, Multiset.sum_map_sub,
      Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, eq_comm,
      sub_eq_zero]
    rcases eq_or_ne (polarBranch _ v f) 0 with h0 | h0
    · simp [h0]
    · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 fun h2 => h0 (Multiset.card_eq_zero.1 h2))]
  | j + 2 =>
    refine ⟨fun x => branchMap z (j + 1) x (Fin.last j), ?_, fun v _ =>
      branchMap_mk hz hN hμ v (Fin.last j)⟩
    have h := (continuousOn_branchMap hg hz hN hμ (j + 1) (.refl _)).comp
      ((polarBundle g μ k).reindexHomeomorph (.refl _)).continuous.continuousOn
      (s := {x | ∀ C v, x = .mk v → polarForm hz C v = 0}) fun x hx C v hv => by
        obtain ⟨D, w, rfl⟩ := x.exists_mk
        exact hx C v hv
    refine ((continuous_apply (Fin.last j)).comp_continuousOn h).congr fun x _ => ?_
    exact Quotient.inductionOn x fun _ => rfl

/-- The constant of a vector. -/
def vertexConstant (g : ℕ) (μ k : Fin n → ℕ) (m : ℕ) :
    C(((polarBundle g μ k).sum (.trivial g n fun _ : Unit => m)).Total, ℂ) where
  toFun := Quotient.lift (fun x => x.2.2 ()) fun x y ⟨_, _, h⟩ => by rw [← h]; rfl
  continuous_toFun := CurveBundle.Total.continuous_iff.2 fun _ _ _ =>
    ((continuous_apply (Sum.inr ())).comp continuous_snd).continuousOn

/-- There is a function for every zero of the residues. -/
theorem exists_isVertexFunction (hg : 2 < 2 * g + n) (hz : IsMarkCoordinates (N + 1) z)
    (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) {m : ℕ} {v : (polarBundle g μ k).fibre C}
    (h : residueMap hg hz hN m (.mk v) ∈ range ((hodgeBundle g n).dual.power m).zeroSection)
    (c : ℂ) : ∃ f, IsVertexFunction C (z C) v c f :=
  (existsUnique_isVertexFunction hg hμ (hz.order_mark C) ((residueMap_mem_range hg hz hN v).1 h)
    c).exists

/-- **The chart at a stable vertex.**  Its vectors are polar parts of the orders `μ i` at the marks
and a constant, which is multiplied by `t ^ m`. -/
def stableVertex (hg : 2 < 2 * g + n) (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N)
    (hμ : ∀ i, 0 < μ i) (hm : 0 < m) (hk : ∀ i, k i * μ i = m)
    (hr : r + 2 = 2 * g + n + ∑ i, μ i) : VertexChart g n m r where
  coord := (Σ i : Fin n, Unit ⊕ Fin (μ i - 1)) ⊕ Unit
  weight := Sum.elim (fun i => Sum.elim (fun _ => k i.1 * 1)
    (fun j : Fin (μ i.1 - 1) => k i.1 * (μ i.1 - (j.1 + 1))) i.2) fun _ => m
  weight_pos := by
    have hk0 : ∀ i, 0 < k i := fun i => Nat.pos_of_mul_pos_right ((hk i).symm ▸ hm)
    rintro (⟨i, _ | j⟩ | _)
    · simpa using hk0 i
    · exact Nat.mul_pos (hk0 i) (by have := j.2; simp only at this ⊢; omega)
    · exact hm
  bundle := (polarBundle g μ k).sum (.trivial g n fun _ : Unit => m)
  residue := (residueMap hg hz hN m).comp ⟨_, CurveBundle.Total.continuous_fst⟩
  proj_residue x := Quotient.inductionOn x fun _ => rfl
  residue_smul t x := by
    obtain ⟨C, v, rfl⟩ := x.exists_mk
    exact congrArg (CurveBundle.Total.mk (V := (hodgeBundle g n).dual.power m))
      (polarForm_dilate hz hk t v.1)
  branch := Quotient.lift (fun x => vertexBranch x.1 (z x.1) x.2.1 (x.2.2 ()))
    fun x y ⟨e, he, h⟩ => by
      rw [← h]
      exact (vertexBranch_map hz hN hμ he x.2.1 _).symm
  card_branch x hx := by
    obtain ⟨C, v, rfl⟩ := x.exists_mk
    obtain ⟨f, hf⟩ := exists_isVertexFunction hg hz hN hμ hx (v.2 ())
    have h := hf.isPolarFunction.card_polarBranch hμ (hz.order_mark C)
    exact (congrArg _ hf.vertexBranch_eq).trans (by omega)
  continuousOn_powerSum l := by
    choose β hβ hβv using exists_continuousOn_branchPowerSum (k := k) hg hz hN hμ
    refine ContinuousOn.congr (f := fun x => ∑ j ∈ Finset.range (l + 1),
      β j (CurveBundle.Total.fst x) * vertexConstant g μ k m x ^ (l - j) * l.choose j)
      (continuousOn_finsetSum _ fun j _ => ((((hβ j).comp
        CurveBundle.Total.continuous_fst.continuousOn ?_).mul
          ((map_continuous _).pow _).continuousOn).mul continuousOn_const)) fun x hx => ?_
    · refine fun x hx C v hv => (CurveBundle.Total.mk_mem_range_zeroSection
        (V := (hodgeBundle g n).dual.power m)).1 ?_
      exact mem_of_eq_of_mem (congrArg (residueMap hg hz hN m) hv).symm hx
    · obtain ⟨C, v, rfl⟩ := x.exists_mk
      obtain ⟨f, hf⟩ := exists_isVertexFunction hg hz hN hμ hx (v.2 ())
      refine (hf.powerSum_vertexBranch l).trans (Finset.sum_congr rfl fun j _ => ?_)
      exact congrArg (· * _ * _) (hβv j v.1 ⟨f, hf.isPolarFunction⟩).symm
  branch_smul x hx t := by
    obtain ⟨C, v, rfl⟩ := x.exists_mk
    obtain ⟨f, hf⟩ := exists_isVertexFunction hg hz hN hμ hx (v.2 ())
    exact hf.vertexBranch_dilatePolar hg hμ (hz.order_mark C) hm hk t
  eq_zero_of_branch x hx h := by
    obtain ⟨C, v, rfl⟩ := x.exists_mk
    obtain ⟨f, hf⟩ := exists_isVertexFunction hg hz hN hμ hx (v.2 ())
    obtain ⟨h1, h2⟩ := hf.eq_zero hg hμ (hz.order_mark C) h
    exact CurveBundle.Total.mk_mem_range_zeroSection.2 (Prod.ext h1 (funext fun _ => h2))
  card_coord := by
    have h : ∑ i, (1 + (μ i - 1)) = ∑ i, μ i :=
      Finset.sum_congr rfl fun i _ => by have := hμ i; omega
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_unit, Fintype.card_fin, h]
    omega

variable (hg : 2 < 2 * g + n) (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N)
  (hμ : ∀ i, 0 < μ i) (hm : 0 < m) (hk : ∀ i, k i * μ i = m) (hr : r + 2 = 2 * g + n + ∑ i, μ i)
  (v : (stableVertex hg hz hN hμ hm hk hr).bundle.fibre C)

/-- **The zeros of the residues** are the vectors to which functions belong. -/
theorem mem_zeros_stableVertex : .mk v ∈ (stableVertex hg hz hN hμ hm hk hr).zeros ↔
    ∃! f, IsVertexFunction C (z C) v.1 (v.2 ()) f :=
  (residueMap_mem_range hg hz hN v.1).trans
    ⟨fun h => existsUnique_isVertexFunction hg hμ (hz.order_mark C) h _,
      fun ⟨f, hf, _⟩ => ⟨f, hf.isPolarFunction⟩⟩

/-- **The branch divisor** of a vector is that of its function. -/
theorem branch_stableVertex {f : C.carrier → ℂ} (h : IsVertexFunction C (z C) v.1 (v.2 ()) f) :
    (stableVertex hg hz hN hμ hm hk hr).branch (.mk v) = polarBranch C v.1 f :=
  h.vertexBranch_eq

end Chart

end GromovWitten
