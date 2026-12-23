/-
Hitchin's operators from local homogeneous coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Agreement
import Canon.Lemmas.FurtherProofs.LaszloHitchin.OperatorAt
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Twists

/-!
# Hitchin's operators from local homogeneous coordinates

Operators on the global holomorphic sections of all powers of the line bundle, which near every
point are operators of order two in homogeneous coordinates, extend to all smooth sections.  The
extensions have the properties of the operators of Hitchin's connection.

## Main definitions and results

* `LaszloHitchin.IsConePatch`: homogeneous coordinates in which the given operators have order two.
* `LaszloHitchin.exists_isOperatorAt`: the operators on all smooth sections.
-/

noncomputable section

open Filter Topology Module FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

variable {T V : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup V]
  [NormedSpace ℂ V] {ι ι' : Type*} [Fintype ι] [Fintype ι']
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {hh : ∀ y, IsTeichmullerPoint (h y)}

/-- Over the open set `O` of the irreducible locus and for the parameters `y` in `W` the sections
`Z y` are homogeneous coordinates, in which the operators `D k y` on the global holomorphic sections
of all levels are operators of order two with the symbol of Hitchin's operators in the direction
`e`. -/
structure IsConePatch (h : T → SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : ∀ y, IsTeichmullerPoint (h y)) (e : T)
    (D : ℕ+ → T → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ) (W : Set T) (O : Set (IrrTotal Q))
    (Z : T → IrrTotal Q → V) (c : T → IrrTotal Q → (ι → V × V) × V) : Prop
    extends IsConeFrame h hh W O Z where
  coefficient : IsSectionFamily h hh W O c
  coneOperator_eq : ∀ y ∈ W, ∀ p ∈ O, ∀ k : ℕ+, ∀ s ∈ Q.verlindeFibre k (h y) (hh y),
    coneOperator O Z c e k (Nat.gcd n d.val) y s p = D k y s p
  symbol : ∀ y ∈ W, ∀ p ∈ O, ∀ X β,
    IsFormCovector Q (Z y) p (Q.complexStructure (h y) (hh y) (Q.projIrr p)) X β →
      ∑ j, β ((c y p).1 j).1 * β ((c y p).1 j).2 = -hitchinTensorValue
        (Q.curvatureForm (Q.projIrr p)) (Q.complexStructure (h y) (hh y) (Q.projIrr p))
        (variation Q h hh e y (Q.projIrr p)) X / 4

variable {e : T} {W W' : Set T} {O O' : Set (IrrTotal Q)} {Z Z' : T → IrrTotal Q → V}
  {c : T → IrrTotal Q → (ι → V × V) × V} {c' : T → IrrTotal Q → (ι' → V × V) × V} {l : ℕ} {y : T}
  {p : IrrTotal Q} [FiniteDimensional ℂ V]

/-- The operators keep smooth sections smooth. -/
theorem IsConeFrame.contMDiffAt_coneOperator_right [CompleteSpace T] (hF : IsConeFrame h hh W O Z)
    (hc : IsSectionFamily h hh W O c) (hy : y ∈ W) (hp : p ∈ O)
    (hV : 2 * finrank ℂ V = moduliDim g n + 2) {k : ℕ+} {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) :
    ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (coneOperator O Z c e k l y s) p :=
  ContMDiffAt.comp (f := fun p => ((y, (0 : ℝ)), p)) p
    (hF.contMDiffAt_coneOperator hc hy hp hV (s := fun _ => s) (fun _ => hs)
      (hs.1.comp contMDiff_snd) 0) (contMDiffAt_const.prodMk contMDiffAt_id)

/-- **The operators in two systems of coordinates agree** where they agree on the global holomorphic
sections of all levels. -/
theorem coneOperator_eq_of_dense [CompleteSpace T] (hF : IsConeFrame h hh W O Z)
    (hF' : IsConeFrame h hh W' O' Z') (hc : IsSectionFamily h hh W O c)
    (hc' : IsSectionFamily h hh W' O' c') (hy : y ∈ W) (hy' : y ∈ W') (hp : p ∈ O) (hp' : p ∈ O')
    (hV : 2 * finrank ℂ V = moduliDim g n + 2)
    (hcc : ∀ p ∈ O ∩ O', ∀ k : ℕ+, ∀ s ∈ Q.verlindeFibre k (h y) (hh y),
      coneOperator O Z c e k l y s p = coneOperator O' Z' c' e k l y s p)
    (hQ : Dense {p | HasCoordinates Q (h y) (hh y) p}) {k : ℕ+} {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) :
    coneOperator O Z c e k l y s p = coneOperator O' Z' c' e k l y s p := by
  by_contra hne
  have h1 := (hF.contMDiffAt_coneOperator_right (e := e) (l := l) hc hy hp hV hs).continuousAt
  have h2 := (hF'.contMDiffAt_coneOperator_right (e := e) (l := l) hc' hy' hp' hV hs).continuousAt
  have h3 : ∀ᶠ q in 𝓝 p, coneOperator O Z c e k l y s q ≠ coneOperator O' Z' c' e k l y s q ∧
      q ∈ O ∧ q ∈ O' := ((h1.ne_iff_eventually_ne h2).1 hne).and
    ((hF.isOpen_right.eventually_mem hp).and (hF'.isOpen_right.eventually_mem hp'))
  obtain ⟨q, ⟨hq, hqO, hqO'⟩, hqQ⟩ := mem_closure_iff_nhds.1 (hQ p) _ h3
  exact hq (coneOperator_eq_of_hasCoordinates hF hF' hy hy' hqO hqO' hV hV
    (hcc q ⟨hqO, hqO'⟩) hqQ k hs)

/-- The operators on all smooth sections that are given by operators in homogeneous coordinates. -/
theorem exists_forall_eq_coneOperator [CompleteSpace T] {W₀ : Set T}
    {D : ℕ+ → T → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ} (hV : 2 * finrank ℂ V = moduliDim g n + 2)
    (hP : ∀ y ∈ W₀, ∀ p : IrrTotal Q, ∃ (ι : Type) (_ : Fintype ι) (W : Set T)
      (O : Set (IrrTotal Q)) (Z : T → IrrTotal Q → V) (c : T → IrrTotal Q → (ι → V × V) × V),
        y ∈ W ∧ p ∈ O ∧ IsConePatch h hh e D W O Z c)
    (hQ : ∀ y ∈ W₀, Dense {p | HasCoordinates Q (h y) (hh y) p}) :
    ∃ U : ℕ+ → T → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ, ∀ (ι : Type) [Fintype ι] (W : Set T)
      (O : Set (IrrTotal Q)) (Z : T → IrrTotal Q → V) (c : T → IrrTotal Q → (ι → V × V) × V),
        IsConePatch h hh e D W O Z c → ∀ y ∈ W₀, y ∈ W → ∀ p ∈ O, ∀ k : ℕ+,
          ∀ s ∈ Q.smoothSections k, U k y s p = coneOperator O Z c e k (Nat.gcd n d.val) y s p := by
  classical
  choose ι hι W O Z c hW hO hP using hP
  refine ⟨fun k y s p => if hy : y ∈ W₀ then
    coneOperator (O y hy p) (Z y hy p) (c y hy p) e k (Nat.gcd n d.val) y s p else 0,
    fun ι' _ W' O' Z' c' h' y hy₀ hy p hp k s hs => ?_⟩
  beta_reduce
  rw [dif_pos hy₀]
  exact coneOperator_eq_of_dense (hP y hy₀ p).toIsConeFrame h'.toIsConeFrame
    (hP y hy₀ p).coefficient h'.coefficient (hW y hy₀ p) hy (hO y hy₀ p) hp hV
    (fun q hq k s hs => ((hP y hy₀ p).coneOperator_eq y (hW y hy₀ p) q hq.1 k s hs).trans
      (h'.coneOperator_eq y hy q hq.2 k s hs).symm) (hQ y hy₀) hs

/-- The twists by opposite characters are inverse to one another. -/
theorem isTwist_neg {χ : Fin g × Fin 2 → ZMod n} {m m' : SpecialUnitaryModuli g n d} (hn : 0 < n)
    (h : QuantumModuli.IsTwist χ m m') : QuantumModuli.IsTwist (-χ) m' m := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ρ, ρ', hρ, hρ', hχ⟩ := h
  have h0 : (specialUnitaryCentre n 0).1 = 1 := Subtype.ext (by
    show Complex.exp _ • (1 : Matrix (Fin n) (Fin n) ℂ) = 1
    simp)
  refine ⟨ρ', ρ, hρ', hρ, fun x => ?_⟩
  rw [hχ, ← mul_assoc, ← Subgroup.coe_mul, ← specialUnitaryCentre_add, Pi.neg_apply, neg_add_cancel,
    h0, one_mul]

/-- **Hitchin's operators** over an open set of parameters.  Operators on the global holomorphic
sections of all levels that have order two in local homogeneous coordinates extend to all smooth
sections, with the properties of the operators of Hitchin's connection. -/
theorem exists_isOperatorAt [CompleteSpace T] {W₀ : Set T} (hW₀ : IsOpen W₀)
    {D : ℕ+ → T → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ} (hV : 2 * finrank ℂ V = moduliDim g n + 2)
    (hP : ∀ y ∈ W₀, ∀ p : IrrTotal Q, ∃ (ι : Type) (_ : Fintype ι) (W : Set T)
      (O : Set (IrrTotal Q)) (Z : T → IrrTotal Q → V) (c : T → IrrTotal Q → (ι → V × V) × V),
        y ∈ W ∧ p ∈ O ∧ IsConePatch h hh e D W O Z c)
    (hQ : ∀ y ∈ W₀, Dense {p | HasCoordinates Q (h y) (hh y) p})
    (hJ : ∀ y m X, DifferentiableAt ℝ
      (fun τ : ℝ => Q.complexStructure (h (y + τ • e)) (hh _) m X) 0)
    (hDc : ∀ k, ∀ y ∈ W₀, ∀ s ∈ Q.verlindeFibre k (h y) (hh y),
      HasContinuousExtension (fun p : IrrTotal Q => p.1) (D k y s))
    (hDt : ∀ k, ∀ y ∈ W₀, ∀ (χ : Fin g × Fin 2 → ZMod n)
      (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
      ∀ s ∈ Q.verlindeFibre k (h y) (hh y), D k y (s ∘ Ψ.restrict) = D k y s ∘ Ψ.restrict) :
    ∃ U : ℕ+ → T → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ,
      (∀ k, ∀ y ∈ W₀, IsOperatorAt Q k (h y) (hh y) (variation Q h hh e y) (U k y)) ∧
      (∀ k, ∀ y ∈ W₀, ∀ s ∈ Q.verlindeFibre k (h y) (hh y), U k y s = D k y s) ∧
      ∀ k (s : ℝ → IrrTotal Q → ℂ), (∀ x, s x ∈ Q.smoothSections k) →
        ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
          (fun q : ℝ × IrrTotal Q => s q.1 q.2) →
        ∀ q : (T × ℝ) × IrrTotal Q, q.1.1 ∈ W₀ →
          ContMDiffAt (𝓘(ℝ, T × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
            (fun q : (T × ℝ) × IrrTotal Q => U k q.1.1 (s q.1.2) q.2) q := by
  obtain ⟨U, hU⟩ := exists_forall_eq_coneOperator hV hP hQ
  have hUD : ∀ k, ∀ y ∈ W₀, ∀ s ∈ Q.verlindeFibre k (h y) (hh y), U k y s = D k y s :=
    fun k y hy₀ s hs => funext fun p => by
      obtain ⟨ι, _, W, O, Z, c, hy, hp, h1⟩ := hP y hy₀ p
      rw [hU ι W O Z c h1 y hy₀ hy p hp k s hs.1, h1.coneOperator_eq y hy p hp k s hs]
  refine ⟨U, fun k y hy₀ => ?_, hUD, fun k s hs hss q hq₀ => ?_⟩
  · constructor
    · refine fun s hs => ⟨fun p => ?_, fun b p q hb => ?_⟩
      · obtain ⟨ι, _, W, O, Z, c, hy, hp, h1⟩ := hP y hy₀ p
        refine (h1.contMDiffAt_coneOperator_right (e := e) (l := Nat.gcd n d.val) h1.coefficient hy
          hp hV hs).congr_of_eventuallyEq ?_
        filter_upwards [h1.isOpen_right.mem_nhds hp] with p hp
        exact hU ι W O Z c h1 y hy₀ hy p hp k s hs
      · obtain ⟨ι, _, W, O, Z, c, hy, hp, h1⟩ := hP y hy₀ p
        have hq : q ∈ O := h1.mem_of_projIrr_eq p hp q
          (Subtype.ext ((Q.proj_eq_iff p.1 q.1).2 ⟨b, hb⟩)).symm
        rw [hU ι W O Z c h1 y hy₀ hy p hp k s hs, hU ι W O Z c h1 y hy₀ hy q hq k s hs,
          h1.coneOperator_of_smul h1.coefficient hy hp hV hs hb, mul_comm]
    · refine fun s hs s' hs' => funext fun p => ?_
      obtain ⟨ι, _, W, O, Z, c, hy, hp, h1⟩ := hP y hy₀ p
      rw [Pi.add_apply, hU ι W O Z c h1 y hy₀ hy p hp k s hs,
        hU ι W O Z c h1 y hy₀ hy p hp k s' hs', hU ι W O Z c h1 y hy₀ hy p hp k _ (add_mem hs hs'),
        h1.coneOperator_add hy hp hV hs hs']
    · refine fun a s hs => funext fun p => ?_
      obtain ⟨ι, _, W, O, Z, c, hy, hp, h1⟩ := hP y hy₀ p
      rw [Pi.smul_apply, hU ι W O Z c h1 y hy₀ hy p hp k s hs, hU ι W O Z c h1 y hy₀ hy p hp k _
        (Submodule.smul_mem _ a hs), h1.coneOperator_smul hy hp hV hs, smul_eq_mul]
    · intro s hs O' hO' hol p hp'
      obtain ⟨ι, _, W, O, Z, c, hy, hp, h1⟩ := hP y hy₀ p
      have h2 : U k y s =ᶠ[𝓝 p] coneOperator O Z c e k (Nat.gcd n d.val) y s := by
        filter_upwards [h1.isOpen_right.mem_nhds hp] with p hp
        exact hU ι W O Z c h1 y hy₀ hy p hp k s hs
      have h3 : Q.cov k (U k y s) p = Q.cov k (coneOperator O Z c e k (Nat.gcd n d.val) y s) p :=
        funext fun v => vcov_congr h2 v
      rw [h3]
      exact h1.satisfiesDeformationEquation_coneOperator h1.coefficient hy hp hV hs
        (by filter_upwards [hO'.mem_nhds hp'] with q hq using hol q hq) (hJ y _)
    · intro s hs
      rw [hUD k y hy₀ s hs]
      exact hDc k y hy₀ s hs
    · refine ⟨fun s hs f f' f'' hf hf' hf'' p h0 h0' h0'' => ?_, fun s hs f hf p X h0 hX => ?_⟩
      · obtain ⟨ι, _, W, O, Z, c, hy, hp, h1⟩ := hP y hy₀ p
        rw [hU ι W O Z c h1 y hy₀ hy p hp k _ (ofReal_mul_mem_smoothSections
          (isSmoothFunction_mul (isSmoothFunction_mul hf hf') hf'') hs)]
        exact h1.coneOperator_mul_mul_mul hy hp hV hs hf hf' hf'' h0 h0' h0''
      · obtain ⟨ι, _, W, O, Z, c, hy, hp, h1⟩ := hP y hy₀ p
        have h2 : (fun q => ((f (Q.projIrr q) ^ 2 : ℝ) : ℂ) * s q) ∈ Q.smoothSections k := by
          simpa only [pow_two] using ofReal_mul_mem_smoothSections (isSmoothFunction_mul hf hf) hs
        rw [hU ι W O Z c h1 y hy₀ hy p hp k _ h2]
        exact h1.coneOperator_sq_mul hy hp hV hs hf h0 hX (h1.symbol y hy p hp X)
    · refine fun χ Ψ s hs => funext fun p => ?_
      obtain ⟨ι, _, W, O, Z, c, hy, hp, h1⟩ := hP y hy₀ p
      obtain ⟨ι', _, W', O', Z', c', hy', hp', h1'⟩ := hP y hy₀ (Ψ.restrict p)
      rw [Function.comp_apply, hU ι' W' O' Z' c' h1' y hy₀ hy' _ hp' k s hs,
        hU ι W O Z c h1 y hy₀ hy p hp k _ (comp_restrict_mem_smoothSections Ψ hs),
        ← h1'.coneOperator_comp_twist Ψ c' e _ hy' hs]
      let Ψ' : Q.BundleLift (QuantumModuli.IsTwist (-χ)) :=
        symmLift (fun _ _ h => isTwist_neg Q.rank_pos h) Ψ
      refine coneOperator_eq_of_dense h1.toIsConeFrame (h1'.comp_twist Ψ) h1.coefficient
        (h1'.coefficient.comp_twist Ψ h1'.isOpen_left h1'.isOpen_right) hy hy' hp hp' hV
        (fun q hq k s hs => ?_) (hQ y hy₀) (comp_restrict_mem_smoothSections Ψ hs)
      have h2 : s ∘ Ψ.restrict.symm ∈ Q.verlindeFibre k (h y) (hh y) :=
        comp_twist_mem_verlindeFibre Ψ' hs
      have h3 : D k y (s ∘ Ψ.restrict.symm) = D k y s ∘ Ψ.restrict.symm := hDt k y hy₀ (-χ) Ψ' s hs
      have h4 := h1'.coneOperator_comp_twist Ψ c' e (Nat.gcd n d.val) hy' h2.1 q
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
        h1'.coneOperator_eq y hy' _ hq.2 k _ h2, h3, Function.comp_apply,
        Equiv.symm_apply_apply] at h4
      rw [h4, h1.coneOperator_eq y hy q hq.1 k s hs]
  · obtain ⟨⟨y, x⟩, p⟩ := q
    obtain ⟨ι, _, W, O, Z, c, hy, hp, h1⟩ := hP y hq₀ p
    refine (h1.contMDiffAt_coneOperator (e := e) (l := Nat.gcd n d.val) h1.coefficient hy hp hV hs
      hss x).congr_of_eventuallyEq ?_
    have h2 : IsOpen {q : (T × ℝ) × IrrTotal Q | q.1.1 ∈ W ∧ q.2 ∈ O} :=
      (h1.isOpen_left.preimage (continuous_fst.comp continuous_fst)).inter
        (h1.isOpen_right.preimage continuous_snd)
    filter_upwards [h2.mem_nhds (x := ((y, x), p)) ⟨hy, hp⟩, (hW₀.preimage
      (continuous_fst.comp continuous_fst)).mem_nhds (x := ((y, x), p)) hq₀] with q hq hq₀
    exact hU ι W O Z c h1 q.1.1 hq₀ hq.1 q.2 hq.2 k _ (hs q.1.2)

end LaszloHitchin
