import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Coordinates
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The invariants met by the orbits out of a linear zero

Let `Φ u` be flows depending smoothly on a parameter `u ∈ P`, all linear in a chart at `a` with
`i` rates `-1` and in a chart at `b` with `j` rates `-1`.  An orbit out of `a` crosses one of the
faces of a cube in the unstable disc, so near `b` it is the image of a face at a rational time.
The values of the tube invariant of `b` on the orbits out of `a` are thus those of countably many
maps defined in dimension `dim P + (n - i - 1)`, so they are avoided by a dense set of offsets
when this is less than `n - j`.

## Main results

* `exists_flow_eq_facePoint`: an orbit out of `a` crosses a face;
* `exists_dimH_lt_orbitValues`: the offsets met by such orbits form a set of small dimension.
-/

noncomputable section

open Set Filter Function Real Module Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology

namespace HandleCalculus.GeneralPosition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The sign named by a truth value. -/
def signValue (σ : Bool) : ℝ := if σ then 1 else -1

/-- The point of the face `k` of the cube of radius `r` in the unstable space of index `i`. -/
def facePoint (i : ℕ) (k : Fin n) (σ : Bool) (r : ℝ)
    (ξ : EuclideanSpace ℝ {l : Fin n // i ≤ (l : ℕ) ∧ l ≠ k}) : EuclideanSpace ℝ (Fin n) :=
  coordIncl _ ξ + (signValue σ * r) • EuclideanSpace.single k 1

/-- The offset which a point of the orbit out of a face has in the chart `e`. -/
def orbitValue {P : Type*} (Φ : P → ℝ → M → M) (e ea : OpenPartialHomeomorph M
    (EuclideanSpace ℝ (Fin n))) (i j : ℕ) (ra : ℝ) (k : Fin n) (σ : Bool) (τ : ℝ)
    (q : P × EuclideanSpace ℝ {l : Fin n // i ≤ (l : ℕ) ∧ l ≠ k}) :
    EuclideanSpace ℝ {l : Fin n // j ≤ (l : ℕ)} :=
  coordProj _ (tubeInvariant j (e (Φ q.1 τ (ea.symm (facePoint i k σ ra q.2)))))

variable {i j : ℕ} {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {a x : M}
  {ea : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- An orbit out of a linear zero crosses a face of a cube in the unstable disc. -/
theorem exists_flow_eq_facePoint [T2Space M] (hc : IsLinearChart X a i ea) (hF : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {r : ℝ} (hr0 : 0 < r) (hr : coordBox r ⊆ ea.target) (hx : x ≠ a)
    (hlim : Tendsto (fun t => φ t x) atBot (𝓝 a)) :
    ∃ (k : Fin n) (σ : Bool) (t : ℝ) (ξ : EuclideanSpace ℝ {l : Fin n // i ≤ (l : ℕ) ∧ l ≠ k}),
      i ≤ (k : ℕ) ∧ facePoint i k σ r ξ ∈ coordBox r ∧
        φ t x = ea.symm (facePoint i k σ r ξ) := by
  have hlim' : Tendsto (fun t => φ ((-1) * t) x) atTop (𝓝 a) := by
    refine (hlim.comp tendsto_neg_atTop_atBot).congr fun t => ?_
    simp
  obtain ⟨t₀, hs, hbox, hzero⟩ := (hc.tendsto_iff hF hX (Or.inr rfl) hr0 hr).1 hlim'
  set y := ea (φ t₀ x) with hy
  have hstab : ∀ l : Fin n, (l : ℕ) < i → y l = 0 := fun l hl =>
    hzero l (by simp [morseSign, hl])
  have hy0 : y ≠ 0 := fun h0 => hx <| by
    have hp : φ t₀ x = a := ea.injOn hs hc.mem_source (by rw [← hy, h0, hc.map_center])
    have := congrArg (φ (-t₀)) hp
    rwa [hF.neg_apply, hc.flow_center hF hX] at this
  obtain ⟨l₀, hl₀⟩ : ∃ l, y l ≠ 0 := by
    by_contra! h
    exact hy0 (by ext l; exact h l)
  obtain ⟨k, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun l => |y l|)
    ⟨l₀, Finset.mem_univ _⟩
  have hk0 : 0 < |y k| := (abs_pos.2 hl₀).trans_le (hmax l₀ (Finset.mem_univ _))
  have hik : i ≤ (k : ℕ) := not_lt.1 fun h => by simp [hstab k h] at hk0
  set s := log (r / |y k|)
  have hexp : exp s = r / |y k| := exp_log (div_pos hr0 hk0)
  set z := linFlow i s y with hz
  have hzl : ∀ l : Fin n, z l = r / |y k| * y l := fun l => by
    by_cases hl : (l : ℕ) < i
    · simp [hz, hstab l hl]
    · simp [hz, morseSign, hl, hexp]
  have hzbox : z ∈ coordBox r := fun l => by
    rw [hzl, abs_mul, abs_div, abs_abs, abs_of_pos hr0, div_mul_eq_mul_div,
      div_le_iff₀ hk0]
    exact mul_le_mul_of_nonneg_left (hmax l (Finset.mem_univ _)) hr0.le
  refine ⟨k, decide (0 < y k), s + t₀, coordProj _ z, hik, ?_⟩
  have hface : facePoint i k (decide (0 < y k)) r (coordProj _ z) = z := by
    ext l
    by_cases hlk : l = k
    · subst hlk
      rw [hzl l]
      by_cases hp : 0 < y l
      · simp [facePoint, signValue, hp, abs_of_pos hp, hp.ne']
      · have hn : y l < 0 := lt_of_le_of_ne (not_lt.1 hp) (abs_pos.1 hk0)
        simp [facePoint, signValue, hp, abs_of_neg hn]
        field_simp [hn.ne]
    · by_cases hl : (l : ℕ) < i
      · simp [facePoint, hlk, hzl l, hstab l hl, hl.not_ge]
      · simp [facePoint, hlk, not_lt.1 hl]
  rw [hface]
  refine ⟨hzbox, ?_⟩
  rw [hF.map_add, hc.flow_eq hF hX hr hs hbox hzbox]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Φ : P → ℝ → M → M} {V : P → M → EuclideanSpace ℝ (Fin n)} {U₀ : Set P} {b : M}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

omit [IsManifold (𝓡 n) ∞ M] in
/-- The values on the orbits out of `a` are continuously differentiable in parameter and face. -/
theorem contDiffAt_orbitValue
    (hsm : ∀ τ, ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞ fun q : P × M => Φ q.1 τ q.2)
    (hea : ea ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    {ra τ : ℝ} {k : Fin n} {σ : Bool}
    {q : P × EuclideanSpace ℝ {l : Fin n // i ≤ (l : ℕ) ∧ l ≠ k}}
    (h₁ : facePoint i k σ ra q.2 ∈ ea.target)
    (h₂ : Φ q.1 τ (ea.symm (facePoint i k σ ra q.2)) ∈ e.source)
    (h₃ : stablePart j (e (Φ q.1 τ (ea.symm (facePoint i k σ ra q.2)))) ≠ 0) :
    ContDiffAt ℝ 1 (orbitValue Φ e ea i j ra k σ τ) q := by
  have hface : ContDiff ℝ ∞ (facePoint i k σ ra : _ → EuclideanSpace ℝ (Fin n)) := by
    unfold facePoint
    exact (ContinuousLinearMap.contDiff _).add contDiff_const
  have h4 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ {l : Fin n // i ≤ (l : ℕ) ∧ l ≠ k}) (𝓡 n) ∞
      (fun ξ => ea.symm (facePoint i k σ ra ξ)) q.2 :=
    (contMDiffAt_symm_of_mem_maximalAtlas hea h₁).comp q.2 hface.contMDiff.contMDiffAt
  let Y := EuclideanSpace ℝ {l : Fin n // i ≤ (l : ℕ) ∧ l ≠ k}
  have h5 : ContMDiffAt 𝓘(ℝ, P × Y) (𝓡 n) ∞
      (fun p : P × Y => e (Φ p.1 τ (ea.symm (facePoint i k σ ra p.2)))) q :=
    (contMDiffAt_of_mem_maximalAtlas he h₂).comp q ((hsm τ _).comp q
      (contDiffAt_fst.contMDiffAt.prodMk (h4.comp q contDiffAt_snd.contMDiffAt)))
  have h6 : ContDiffAt ℝ ∞
      (fun p : P × Y => e (Φ p.1 τ (ea.symm (facePoint i k σ ra p.2)))) q :=
    contMDiffAt_iff_contDiffAt.1 h5
  have h8 : ContDiffAt ℝ ∞
      (fun p : P × Y => tubeInvariant j (e (Φ p.1 τ (ea.symm (facePoint i k σ ra p.2))))) q :=
    ContDiffAt.comp (g := tubeInvariant j) q (contDiffAt_tubeInvariant h₃) h6
  have h7 : ContDiffAt ℝ ∞ (orbitValue Φ e ea i j ra k σ τ) q :=
    ContDiffAt.comp (g := coordProj (n := n) fun l => j ≤ (l : ℕ)) q
      (ContinuousLinearMap.contDiff _).contDiffAt h8
  exact h7.of_le (WithTop.coe_le_coe.2 le_top)

variable [FiniteDimensional ℝ P] [T2Space M]

/-- If the parameters and the unstable sphere of `a` have together fewer dimensions than the
unstable space of `b`, the offsets met by the orbits out of `a` lie in a set of smaller Hausdorff
dimension than that space. -/
theorem exists_dimH_lt_orbitValues
    (hsm : ∀ τ, ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞ fun q : P × M => Φ q.1 τ q.2)
    (hΦ : ∀ u ∈ U₀, IsFlowOf (Φ u) (V u))
    (hV : ∀ u ∈ U₀,
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, V u x⟩ : TangentBundle (𝓡 n) M))
    (hea : ea ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hca : ∀ u ∈ U₀, IsLinearChart (V u) a i ea)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hc : ∀ u ∈ U₀, IsLinearChart (V u) b j e)
    {ra r : ℝ} (hra : 0 < ra) (hrat : coordBox ra ⊆ ea.target) (hrt : coordBox r ⊆ e.target)
    (hdim : finrank ℝ P + (n - i) ≤ n - j) :
    ∃ B : Set (EuclideanSpace ℝ {l : Fin n // j ≤ (l : ℕ)}),
      (B.Nonempty → dimH B < finrank ℝ (EuclideanSpace ℝ {l : Fin n // j ≤ (l : ℕ)})) ∧
      ∀ u ∈ U₀, ∀ y ∈ coordBox (r / 2), stablePart j y ≠ 0 → e.symm y ≠ a →
        Tendsto (fun t => Φ u t (e.symm y)) atBot (𝓝 a) →
        coordProj _ (tubeInvariant j y) ∈ B := by
  let κ := {k : Fin n // i ≤ (k : ℕ)} × Bool × ℚ
  let Y : κ → Type _ := fun c =>
    P × EuclideanSpace ℝ {l : Fin n // i ≤ (l : ℕ) ∧ l ≠ c.1.1}
  let g : ∀ c : κ, Y c → EuclideanSpace ℝ {l : Fin n // j ≤ (l : ℕ)} := fun c =>
    orbitValue Φ e ea i j ra c.1.1 c.2.1 (c.2.2 : ℝ)
  let s : ∀ c : κ, Set (Y c) := fun c => {q | facePoint i c.1.1 c.2.1 ra q.2 ∈ ea.target ∧
    Φ q.1 c.2.2 (ea.symm (facePoint i c.1.1 c.2.1 ra q.2)) ∈ e.source ∧
    stablePart j (e (Φ q.1 c.2.2 (ea.symm (facePoint i c.1.1 c.2.1 ra q.2)))) ≠ 0}
  refine ⟨⋃ c, g c '' s c, fun hne => ?_, fun u hu y hy hy0 hya hlim => ?_⟩
  · obtain ⟨_, hmem⟩ := hne
    obtain ⟨⟨⟨k₀, hk₀⟩, -⟩, -⟩ := mem_iUnion.1 hmem
    have hpos : 0 < n - j := by
      have := k₀.isLt
      omega
    rw [dimH_iUnion, finrank_coord_ge]
    refine lt_of_le_of_lt (b := ((n - j - 1 : ℕ) : ENNReal)) (iSup_le fun c =>
      (dimH_image_le_of_contDiffAt fun q hq =>
        contDiffAt_orbitValue hsm hea he hq.1 hq.2.1 hq.2.2).trans ?_)
      (by exact_mod_cast (show n - j - 1 < n - j by omega))
    have := finrank_coord_ge_ne (n := n) c.1.2
    exact_mod_cast (show finrank ℝ (Y c) ≤ n - j - 1 by
      simp only [Y, Module.finrank_prod]
      omega)
  obtain ⟨k, σ, t₁, ξ, hik, hbox, hk⟩ :=
    exists_flow_eq_facePoint (hca u hu) (hΦ u hu) (hV u hu) hra hrat hya hlim
  obtain ⟨τ, hτ₁, hτ₂⟩ := exists_rat_btwn (show -t₁ - log 2 < -t₁ + log 2 by
    linarith [log_pos one_lt_two])
  have hmem : linFlow j ((τ : ℝ) - -t₁) y ∈ coordBox r := fun l => by
    rw [linFlow_apply, abs_mul, abs_exp]
    have : exp (morseSign j l * ((τ : ℝ) - -t₁)) ≤ 2 := by
      rw [← exp_log two_pos]
      refine exp_le_exp.2 ?_
      rcases morseSign_eq_or j l with h | h <;> rw [h] <;> linarith
    nlinarith [hy l, abs_nonneg (y l), exp_pos (morseSign j l * ((τ : ℝ) - -t₁))]
  have hyr : y ∈ coordBox r := fun l =>
    (hy l).trans (by linarith [(abs_nonneg (y l)).trans (hy l)])
  have hτ : Φ u τ (ea.symm (facePoint i k σ ra ξ)) =
      e.symm (linFlow j ((τ : ℝ) - -t₁) y) := by
    rw [← hk, ← (hΦ u hu).map_add, ← (hc u hu).flow_symm (hΦ u hu) (hV u hu) hrt hyr hmem,
      sub_neg_eq_add]
  have hsrc : e (Φ u τ (ea.symm (facePoint i k σ ra ξ))) = linFlow j ((τ : ℝ) - -t₁) y := by
    rw [hτ, e.right_inv (hrt hmem)]
  refine mem_iUnion.2 ⟨(⟨k, hik⟩, σ, τ), (u, ξ), ⟨hrat hbox, ?_, ?_⟩, ?_⟩
  · show Φ u τ (ea.symm (facePoint i k σ ra ξ)) ∈ e.source
    rw [hτ]; exact e.map_target (hrt hmem)
  · show stablePart j (e (Φ u τ (ea.symm (facePoint i k σ ra ξ)))) ≠ 0
    rw [hsrc, stablePart_linFlow]
    exact smul_ne_zero (exp_pos _).ne' hy0
  · show coordProj _ (tubeInvariant j (e (Φ u τ (ea.symm (facePoint i k σ ra ξ))))) = _
    rw [hsrc, tubeInvariant_linFlow]

end HandleCalculus.GeneralPosition

end
