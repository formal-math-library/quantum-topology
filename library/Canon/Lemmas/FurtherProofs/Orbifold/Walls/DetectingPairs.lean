/-
Perturbations between the links of a cube which detect the coclosed one-forms on their slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.ExistsInside
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingWindow
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeTerms

/-!
# Detecting perturbations of a pair of links

Near the walls of two links there are perturbations which detect the coclosed one-forms on the
slices of the walls.  They are perturbations of the pair of links.

## Main result

* `FurtherProofs.Orbifold.Passage.exists_isDetecting`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold
open FurtherProofs.InstantonKnot (tailForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube

/-- **Series of functions of the time** with summable coefficients are smooth paths of summable
sequences, if the functions and all their derivatives are small. -/
private theorem exists_contDiff_path {w : ℕ → ℝ≥0} (hw : ∀ k, 0 < w k) {j : ℕ → ℕ}
    {φ : ℕ → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hb : ∀ m, ∃ K, ∀ i t, w (j i) * |iteratedDeriv m (φ i) t| ≤ K) (x : SumSpace) :
    ∃ β : ℝ → SumSpace, ContDiff ℝ ∞ β ∧ (∀ t, (∀ i, φ i t = 0) → β t = 0) ∧
      ∀ t {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (T : ℕ → V) {s : V},
        HasSum (fun i => x i • φ i t • T (j i)) s → HasSum (fun k => (β t k / w k) • T k) s := by
  let e (k : ℕ) : ℝ →ₗᵢ[ℝ] SumSpace :=
    { toLinearMap := (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 k).toLinearMap
      norm_map' := fun a => lp.norm_single (E := fun _ : ℕ => ℝ) (p := 1) zero_lt_one k a }
  have hx : Summable fun i => |x i| := by simpa using (lp.memℓp x).summable (by simp)
  choose K hK using hb
  let f (i : ℕ) (t : ℝ) : ℝ := x i * w (j i) * φ i t
  have hf (i : ℕ) : ContDiff ℝ ∞ (f i) := contDiff_const.mul (hφ i)
  have hfb (m i : ℕ) (t : ℝ) : ‖iteratedFDeriv ℝ m (e (j i) ∘ f i) t‖ ≤ |x i| * K m := by
    rw [(e (j i)).norm_iteratedFDeriv_comp_left (hf i).contDiffAt (by exact_mod_cast le_top),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    show ‖iteratedDeriv m (fun t => x i * w (j i) * φ i t) t‖ ≤ _
    rw [iteratedDeriv_const_mul_field, norm_mul, norm_mul, mul_assoc, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa using hK m i t
  have hs (t : ℝ) : HasSum (fun i => e (j i) (f i t)) (∑' i, e (j i) (f i t)) :=
    (Summable.of_norm_bounded (hx.mul_right (K 0)) fun i => by simpa using hfb 0 i t).hasSum
  refine ⟨fun t => ∑' i, e (j i) (f i t), contDiff_tsum (fun i => (e (j i)).contDiff.comp (hf i))
    (fun m _ => hx.mul_right (K m)) fun m i t _ => hfb m i t, fun t ht => ?_,
      fun t V _ _ T s h => ?_⟩
  · simp [f, ht]
  · refine ((Equiv.sigmaFiberEquiv j).hasSum_iff.2 h).sigma fun k => ?_
    have h1 := ((lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 k).hasSum (hs t)).div_const (w k : ℝ)
    have h2 : HasSum ({i | j i = k}.indicator fun i => x i * φ i t)
        ((∑' i, e (j i) (f i t)) k / w k) := by
      refine h1.congr_fun fun i => ?_
      refine Eq.trans ?_ (congrArg (· / (w k : ℝ))
        ((lp.single_apply (E := fun _ : ℕ => ℝ) 1 (j i) (f i t) k).trans
          (Pi.single_apply (j i) (f i t) k)).symm)
      by_cases hi : j i = k
      · rw [indicator_of_mem (show i ∈ {i' | j i' = k} from hi), if_pos hi.symm]
        refine eq_div_of_mul_eq (NNReal.coe_ne_zero.2 (hw k).ne') ?_
        exact hi ▸ mul_right_comm _ _ _
      · rw [indicator_of_notMem (show i ∉ {i' | j i' = k} from hi), if_neg (Ne.symm hi), zero_div]
    refine ((hasSum_subtype_iff_indicator.2 h2).smul_const (T k)).congr_fun fun ⟨i, hi⟩ => ?_
    obtain rfl : j i = k := hi
    exact smul_smul _ _ _

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

namespace WallPart.AreEarlyEnds

variable {κ : Type} {N : κ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r} {ε : κ → ℝ}
  {X : WallPart w ε} {W : X.bundle.Ends N ε} (hW : X.AreEarlyEnds (15 / 16) W) (hr : 0 < r)
include hW hr

/-- The points of early ends at small times. -/
private theorem coe_map {k : κ} {t : ℝ} (ht : t ∈ Icc (1 / 8 : ℝ) (1 / 4)) (y : (N k).Slice) :
    ((W.endAt k).map (ε k * t, y) : M) = (w k).map (ε k * (t - (r + 63 / 16)), y) := by
  rw [hW.2 k t y (by linarith [ht.1]), endPlace_of_le hr.le (by linarith [ht.2])]
  ring_nf

/-- The places of the points of early ends at small times. -/
private theorem exists_place_eq {x : X.part} (hx : W.time x ∈ Icc (1 / 8 : ℝ) (1 / 4)) :
    ∃ k, (x : M) ∈ (w k).core ∧ W.time x = r + 63 / 16 + ε k * (w k).place x := by
  obtain ⟨k, y, h1⟩ : ∃ k, ∃ y : (N k).Slice, (W.endAt k).map (ε k * W.time x, y) = x := by
    obtain ⟨k, p, hp, h1⟩ := W.isEndSystem.exists_map_eq (by linarith [hx.1] : 0 < W.time x)
    refine ⟨k, p.2, ?_⟩
    rw [← h1, W.isEndSystem.apply_map k p hp]
    exact congrArg (W.endAt k).map (Prod.ext ((mul_assoc _ _ _).symm.trans
      ((congrArg (· * p.1) (W.sign_mul_self k)).trans (one_mul _))) rfl)
  have h2 : (ε k * (W.time x - (r + 63 / 16)), y) ∈ (w k).map.source := by
    rw [(w k).source_eq]
    refine ⟨?_, mem_univ _⟩
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;> rw [h] <;> constructor <;>
      linarith [hx.1, hx.2]
  have h3 := (hW.coe_map hr hx y).symm.trans (congrArg Subtype.val h1)
  refine ⟨k, h3 ▸ (w k).target_subset ((w k).map.map_source h2), ?_⟩
  rw [← h3, (w k).place_map h2, ← mul_assoc, W.sign_mul_self]
  ring

/-- The perturbations near one of the walls are a path of perturbations of its slice. -/
private theorem exists_path {D : PerturbationSpace X.bundle SumSpace}
    (hD : ∀ x ∈ D.domain, W.time x ∈ Icc (1 / 8 : ℝ) (1 / 4)) (hDc : ∀ i x, D.coordinate i x = x i)
    {k : κ} {S : ℕ → SliceTerm (N k).bundle} {c : ℕ → ℝ≥0} (hc : ∀ i, 0 < c i) {j : ℕ → ℕ}
    {φ : ℕ → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hφs : ∀ i, tsupport (φ i) ⊆ {t | ε k * t ∈ Icc (1 / 8 : ℝ) (1 / 4)})
    (hb : ∀ m, ∃ K, ∀ i t, c (j i) * |iteratedDeriv m (φ i) t| ≤ K)
    (h : ∀ i, (W.toEnd k).IsWeightedTerm (S (j i)) (φ i) {t | 0 < ε k * t} (D.term i).toFun)
    (x : SumSpace) : ∃ β : ℝ → SumSpace, ContDiff ℝ ∞ β ∧
      (∀ a, β a ≠ 0 → a ∈ Icc (5 / 16 : ℝ) (7 / 16)) ∧ ∀ {A}, X.bundle.IsConnection A →
        ∀ {q B}, (∀ y (h : (w k).map (q, y) ∈ X.part),
          B y = tailForm 3 ℍ[ℝ] (A ⟨(w k).map (q, y), h⟩)) →
            ∀ {y} (h : (w k).map (q, y) ∈ X.part), |q| < r + 4 →
              (D.perturbation x).toFun A ⟨(w k).map (q, y), h⟩ = liftForm
                (∑' i, (β (r + 33 / 8 + ε k * q) i / c i) • (S i).toFun B y) := by
  obtain ⟨β, h1, h2, h3⟩ := exists_contDiff_path hc hφ hb x
  have h4 {t : ℝ} (ht : t ∉ Icc (1 / 8 : ℝ) (1 / 4)) : β (ε k * t) = 0 := by
    refine h2 _ fun i => image_eq_zero_of_notMem_tsupport fun hi => ht ?_
    have h5 : ε k * (ε k * t) ∈ Icc (1 / 8 : ℝ) (1 / 4) := hφs i hi
    rwa [← mul_assoc, W.sign_mul_self, one_mul] at h5
  refine ⟨fun a => β (ε k * (a - 3 / 16)),
    h1.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)), fun a ha => ?_,
      fun {A} hA {q B} hB {y} hy hq => ?_⟩
  · have h5 := not_imp_comm.1 h4 ha
    exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
  obtain ⟨t, ht⟩ : ∃ t, t = r + 33 / 8 + ε k * q - 3 / 16 := ⟨_, rfl⟩
  show _ = liftForm (∑' i, (β (ε k * (r + 33 / 8 + ε k * q - 3 / 16)) i / c i) • (S i).toFun B y)
  rw [← ht]
  by_cases ht' : t ∈ Icc (1 / 8 : ℝ) (1 / 4)
  · have h5 (y) : ((W.endAt k).map (ε k * t, y) : M) = (w k).map (q, y) := by
      rw [hW.coe_map hr ht', show t - (r + 63 / 16) = ε k * q by rw [ht]; ring, ← mul_assoc,
        W.sign_mul_self, one_mul]
    have h6 (y) (h : (w k).map (q, y) ∈ X.part) :
        ⟨(w k).map (q, y), h⟩ = (W.endAt k).map (ε k * t, y) := Subtype.ext (h5 y).symm
    have h7 : B = (W.toEnd k).slice A (ε k * t) := funext fun y => by
      have h8 := h5 y ▸ ((W.endAt k).map (ε k * t, y)).2
      rw [hB y h8, h6]
      rfl
    have h8 : 0 < ε k * (ε k * t) := by
      rw [← mul_assoc, W.sign_mul_self, one_mul]
      linarith [ht'.1]
    have h9 := (tailForm 3 ℍ[ℝ]).toContinuousLinearMap.hasSum
      (D.hasSum_toFun hA x ⟨(w k).map (q, y), hy⟩)
    have h10 := h3 (ε k * t) (fun i => (S i).toFun B y) (h9.congr_fun fun i => by
      rw [hDc, h6, h7]
      refine Eq.trans ?_ (congrArg (fun v => tailForm 3 ℍ[ℝ] (x i • v)) (h i A hA _ h8 y)).symm
      rfl)
    rw [h10.tsum_eq]
    exact PiLp.ext fun i => Fin.cases ((D.perturbation x).apply_zero _ hA) (fun _ => rfl) i
  · rw [h4 ht', (D.perturbation x).eq_zero fun hz => ht' ?_]
    · have h5 (i : ℕ) : ((0 : SumSpace) i / (c i : ℝ)) • (S i).toFun B y = 0 := by simp
      rw [tsum_congr h5, tsum_zero]
      exact PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
    · have h5 := hD _ hz
      obtain ⟨l, h6, h7⟩ := hW.exists_place_eq hr h5
      have h8 : (q, y) ∈ (w k).map.source := (w k).source_eq ▸ ⟨abs_lt.1 hq, mem_univ _⟩
      obtain rfl : l = k := by_contra fun hl => (X.isPiece.disjoint_core hl).notMem_of_mem_left h6
        ((w k).target_subset ((w k).map.map_source h8))
      rw [(w l).place_map h8] at h7
      rw [h7] at h5
      convert h5 using 1
      rw [ht]
      ring

end WallPart.AreEarlyEnds

variable {n m : ℕ} [T2Space M] {S : (Fin n → Fin (m + 2)) → FloerSlice}
  {B : Set (Fin n → Fin (m + 2))} {K : ∀ v : B, Wall F (S v).datum r} {v u : B}

/-- The slices at the walls of the ends are the given ones. -/
private theorem Passage.wallSlice_eq (p : Passage (K v) (K u)) {s : B} (hs : s = v ∨ s = u)
    (A : p.part → FormSpace) {q : ℝ} (y : (S s).Space) (h : (K s).map (q, y) ∈ p.part) :
    p.wallSlice s A q y = tailForm 3 ℍ[ℝ] (A ⟨(K s).map (q, y), h⟩) := by
  rw [wallSlice, dif_pos h, if_pos hs]
  ext i : 1
  simp [Matrix.one_apply]

/-- **Perturbations of a pair which detect** the coclosed forms on the slices of its walls. -/
theorem Passage.exists_isDetecting (p : Passage (K v) (K u)) (hr : 0 < r)
    (V : ∀ s : B, TermSpace (S s).datum) {W} (hW : p.AreEarlyEnds (15 / 16) W) :
    ∃ D : PerturbationSpace p.bundle SumSpace, D.IsDetecting W
      (Sum.rec (fun _ => range (V v).term) fun _ => range (V u).term) (1 / 16) ∧
      ∀ x : SumSpace, ∃ β α P, ContDiff ℝ ∞ β ∧ ContDiff ℝ ∞ α ∧
        (∀ a, β a ≠ 0 → a ∈ Icc (5 / 16 : ℝ) (7 / 16)) ∧
        (∀ a, α a ≠ 0 → a ∈ Icc (5 / 16 : ℝ) (7 / 16)) ∧ p.IsPairTerm V v u β α P ∧
        ∀ A, p.bundle.IsConnection A → P.toFun A = (D.perturbation x).toFun A := by
  obtain ⟨D, h1, h2, h3, h4⟩ := W.exists_isDetecting_between
    (Sum.rec (fun _ => (V v).term) fun _ => (V u).term)
    (Sum.rec (fun _ => (V v).weight) fun _ => (V u).weight)
    (R := 1 / 16) (a := 1 / 8) (b := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨D, ?_, fun x => ?_⟩
  · convert h1 using 1
    funext k
    rcases k <;> rfl
  obtain ⟨j, φ, hφ, hφs, hb, h5⟩ := h4 (.inl ())
  obtain ⟨j', φ', hφ', hφs', hb', h5'⟩ := h4 (.inr ())
  obtain ⟨β, h6, h7, h8⟩ := hW.exists_path hr h2 h3 (V v).weight_pos hφ hφs hb h5 x
  obtain ⟨α, h6', h7', h8'⟩ := hW.exists_path hr h2 h3 (V u).weight_pos hφ' hφs' hb' h5' x
  have h9 (v : B) : Continuous fun x : p.part => (K v).place x :=
    (K v).continuous_place.comp continuous_subtype_val
  have h10 : D.domain ⊆ {x | r + 33 / 8 - (K v).place x ∈ Icc (1 / 4) (3 / 4) ∨
      r + 33 / 8 + (K u).place x ∈ Icc (1 / 4) (3 / 4)} := fun x hx => by
    have h11 := h2 x hx
    obtain ⟨k | k, -, h12⟩ := hW.exists_place_eq hr h11
    · replace h12 : W.time x = r + 63 / 16 + -1 * (K v).place x := h12
      exact .inl ⟨by linarith [h11.1], by linarith [h11.2]⟩
    · replace h12 : W.time x = r + 63 / 16 + 1 * (K u).place x := h12
      exact .inr ⟨by linarith [h11.1], by linarith [h11.2]⟩
  obtain ⟨P, h11, h12⟩ := Perturbation.IsWithin.exists_isInside (P := D.perturbation x)
    ⟨h10, fun hfg _ _ => tsum_congr fun i => congrArg (_ * ·)
      (congrFun (D.isSummable.majorant_congr i (hfg.mono h10)) _)⟩
    ((isClosed_Icc.preimage (continuous_const.sub (h9 v))).union
      (isClosed_Icc.preimage (continuous_const.add (h9 u))))
  refine ⟨β, α, P, h6, h6', h7, h7', ⟨h11, fun {A} hA {q y} h hq => ?_,
    fun {A} hA {q y} h hq => ?_⟩, fun A _ => congrFun h12 A⟩
  · rw [h12]
    refine (h8 hA (p.wallSlice_eq (.inl rfl) A) h hq).trans (congrArg liftForm ?_)
    rw [TermSpace.value, zero_smul, zero_add, sub_eq_add_neg, ← neg_one_mul]
    rfl
  · rw [h12]
    refine (h8' hA (p.wallSlice_eq (.inr rfl) A) h hq).trans (congrArg liftForm ?_)
    rw [TermSpace.value, zero_smul, zero_add, show r + 33 / 8 + q = r + 33 / 8 + 1 * q by simp]
    rfl

end FurtherProofs.Orbifold
