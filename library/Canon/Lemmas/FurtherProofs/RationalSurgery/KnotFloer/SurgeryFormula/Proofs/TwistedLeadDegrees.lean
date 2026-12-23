/-
The degrees of the parts and of the leading entries of a level on the geometry.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.LeadDegrees
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelLabels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SurgeryLabels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedMeridianTriples

/-!
# The degrees at a level on the geometry

The indices of a tuple of the middle pair are the integers congruent to minus `q` times its
label, and every integer is one of some tuple.  An entry of the second map from a label into one
of its two copies has one value of `E`, so the entries from one label into one copy have one
degree, that of the classes of this `E`.  When the shifts of the labels and of the copies differ
along the seen parts by these degrees, the grading of the matched generator moved by the shift of
its label, less the grading of its generator, depends on the residue of the label alone.

## Main results

* `KnotFloer.SurgeryFormula.hasIndex_iff_surgeryLabel`: the indices of a tuple.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_hasIndex`: a tuple of each index.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.secondMap_degree`, `exists_secondMap_degree`: one
  degree from a label into a copy.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_lead_degree`: one degree for each residue.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- **The indices of a tuple** are the integers congruent to minus `q` times its label. -/
theorem hasIndex_iff_surgeryLabel {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    {d : ℕ} {a c : Fin d → Circle → S} {u : C(S, Circle)} {k₀ : Fin d} {N : ℤ}
    {H : Fin d → ℝ → ℝ} (hl : IsMeridianLift u c k₀ N H) (hc : IsCurveFamily c)
    (hu : ∀ k z, u (a k z) = 1) {q : ℕ} (y : ↥(torus (range ∘ a) ∩ torus (range ∘ c))) (j : ℤ) :
    HasIndex c H q N y.1 j ↔
      (j : ZMod N.natAbs) = -((q : ZMod N.natAbs) * surgeryLabel N.natAbs c H y.1) := by
  have hN : ∀ k, ((if k = k₀ then N else 0 : ℤ) : ZMod N.natAbs) = 0 := fun k => by
    split_ifs
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 Int.natAbs_dvd_self
    · exact Int.cast_zero
  have key : ∀ {t : Fin d → ℝ} {ℓ : ℤ},
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = y.1 →
      ∑ k, H k (t k) = ℓ * (2 * π) →
      (surgeryLabel N.natAbs c H y.1 = (ℓ : ZMod N.natAbs)) := fun {t ℓ} ht hℓ => by
    obtain ⟨e, he⟩ := mk_mem_torus_iff.1 (ht.symm ▸ y.2.1 :
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) ∈ torus (range ∘ a))
    choose i hi using fun k => Circle.exp_eq_one.1 (show Circle.exp (H k (t k)) = 1 by
      obtain ⟨z, hz⟩ := he k
      rw [(hl.isLift k).2, ← hz]
      exact hu _ z)
    have hsum : ∑ k, i k = ℓ := by
      simp only [hi, ← Finset.sum_mul] at hℓ
      exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' hℓ
    rw [← ht, surgeryLabel_eq_sum hc hl.degree hN hi, ← hsum, Int.cast_sum]
  constructor
  · rintro ⟨t, ℓ, ht, hℓ, hd⟩
    rw [key ht hℓ, eq_neg_iff_add_eq_zero, ← Int.cast_natCast q, ← Int.cast_mul, ← Int.cast_add,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natAbs_dvd.2 hd
  · intro hj
    choose t ht using fun k => Circle.exp_surjective (torusParam c y.1 k)
    have ht' : SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = y.1 := by
      simp only [ht]
      exact mk_torusParam y.2.2
    obtain ⟨ℓ, hℓ⟩ := hl.exists_turns (a := a) hu (t := t) (ht'.symm ▸ y.2.1)
    refine ⟨t, ℓ, ht', hℓ, ?_⟩
    rw [key ht' hℓ, eq_neg_iff_add_eq_zero, ← Int.cast_natCast q, ← Int.cast_mul, ← Int.cast_add,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hj
    exact Int.natAbs_dvd.1 hj

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K₀ : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K₀} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {Hb : Fin (t + 1) → ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hγ Hδ : ℝ → ℝ}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) (hM : F.IsBandLifts Hb M)
  (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ)
  (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
    (M F.μ) R Hδ)

include D hM hδ

omit [Nonempty S] in
/-- **A tuple of each index** over any generator of the cores. -/
theorem exists_hasIndex (hρ : Nonempty (Gen F.lower F.core)) (k : ℤ) :
    ∃ z : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ fractionalFamily F δ)),
      HasIndex (fractionalFamily F δ) (update (fun k s => M k (s, translateHeight s)) F.μ Hδ) q
        (n + q * m) z.1 k := by
  obtain ⟨v⟩ := hρ
  have hN := D.middleSlope_pos.ne'
  have hne : ∀ i x, x ∈ F.level F.μ i → ∀ l, x ≠ b + c + slotLevel q ε l := fun i x hx l => by
    simpa using D.level_ne_slot hx (d := c) ⟨le_rfl, D.neg.le⟩ l 0
  obtain ⟨τ, hτ, hlab⟩ := D.second.exists_generator_label translateHeight_spec.2.1 hM hδ hN
    (fun s => (translateHeight_spec.2.2 s).trans_lt (by norm_num)) hne
    (mk_mem_torus_iff.1 (by rw [mk_torusParam v.2.2]; exact v.2.1))
    (-(k : ZMod (n + q * m).natAbs))
  have hfam := (fractionalFamily_eq_update F δ).symm
  rw [hfam] at hτ
  refine ⟨⟨_, mk_mem_torus_iff.2 hτ, mk_mem_torus _ τ⟩, ?_⟩
  have hl : IsMeridianLift F.map (fractionalFamily F δ) F.μ (n + q * m)
      (update (fun k s => M k (s, translateHeight s)) F.μ Hδ) := by
    refine ⟨fun j => ?_, fun j s => ?_⟩
    · have := (IsFractionalLift.family_lifts translateHeight_spec.2.1
        translateHeight_spec.1.continuous hM hδ j).1
      rwa [hfam] at this
    · rw [(IsFractionalLift.family_lifts translateHeight_spec.2.1
        translateHeight_spec.1.continuous hM hδ j).2 s]
      rcases eq_or_ne j F.μ with rfl | hj <;> simp [*]
  have e : torusParam (fractionalFamily F δ)
      (SymmetricProductSpace.mk fun j => fractionalFamily F δ j (τ j)) = τ :=
    torusParam_mk (D.isCurveFamily 2) τ
  rw [hasIndex_iff_surgeryLabel hl (D.isCurveFamily 2) F.map_lower, surgeryLabel]
  simp only [e]
  rw [hlab, neg_neg]

variable {p : S} (hp : ∀ i, p ∉ circleSet (families F φ γ δ i))
  (Δ : MultiAnalyticData (D.quadruple p hp))
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {τ : ℝ} (hL : IsTriangleFamily (range ∘ (D.quadruple p hp).curve 0)
    (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac τ L)
  [NeZero m] {N : ℕ}
  {J₁ J₂ J₃ J₄ J₅ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {L₁ L₃ L₄ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {θ : Fin q → Gen (shiftedFamily F φ γ) (fractionalFamily F δ)}
  (h : TwistedInputs N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
    (twistedPoints F p) J₁ J₂ J₃ J₄ J₅ L₁ L L₃ L₄ Jr θ D.secondCorner)
  {wt : Gen F.lower F.core × Fin q → ZMod m}
  (hwt : ∀ v k, wt (v, k) = ((a + F.coreGrading Hb v.1 : ℤ) : ZMod m))
  {B : ℤ} (hB : HasRadiusBound F δ p N B) (hright : B + 2 * |n| < m - a - 1)
  {C : ℤ} (hC : ∀ v : Gen F.lower F.core, |F.coreGrading Hb v.1| ≤ C) (hn : n ≠ 0) {A : ℤ}
  {K : ℤ} (hlo : A - K * (n + q * m) ≤ -(q * (B + 1 + C)))
  (hhi : q * (B + |n| * (B + 2) + (m - a - 1) * (B + 1) + C + a + 1) ≤ A + K * (n + q * m))
  (hbig : |n| * (K + 1) < q * m)
  {M₂ : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ fractionalFamily F δ)) → ℤ}
  {Me : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) → ℤ}

include hγ Δ hL h hwt hB hright hC hn hlo hhi hbig

/-- **The entries into a copy have the degree of its** `E`. -/
theorem secondMap_degree {s : ℤ} (hs : s = 0 ∨ s = n + q * m) {k r : ℤ}
    (hr : IsPartDegree F.lower (fractionalFamily F δ) F.core p
      (update (fun k s => M k (s, translateHeight s)) F.μ Hδ) q (n + q * m)
      (fun V => (D.secondCorner (D.windowResidue V)).1) (secondAngles F a₀ q) M₂ Me (k + s) r)
    {x : Gen F.lower (fractionalFamily F δ)} {u : (Gen F.lower F.core × Fin q) × ZMod m} {j : ℤ}
    (hj : j < N)
    (hne : coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core
      (twistedPoints F p) L D.secondCorner) wt x u j ≠ 0)
    (hlab : levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ) x.1 = k)
    (hcopy : residueCopy u.1.2 u.2 = ((k + s : ℤ) : ZMod (q * m))) :
    Me u.1.1 = M₂ x + 2 * j + r := by
  obtain ⟨⟨v, i⟩, l⟩ := u
  rw [D.coefficientsInto_secondMap_copy hM hδ hp Δ hL (fun _ => rfl) hB hright hwt
    (hlab ▸ levelLabel_mem D.middleSlope_pos) (hlab ▸ levelLabel_cast D.middleSlope_pos) (hC v) hj
    h.triangles₂ hn hs hlo hhi hbig hcopy] at hne
  obtain ⟨T₂, h0, i₁, i₂, hi₁, hi₂, hE⟩ := exists_of_natCard_ne_zero hne
  obtain ⟨f, hmult⟩ : ∃ f : S → ℤ,
      ∀ w, w ∉ circleSet F.lower → w ∉ circleSet (fractionalFamily F δ) → w ∉ circleSet F.core →
        ∀ e, IsTriangleMultiplicity w T₂.1.1 e ↔ e = f w :=
    (HS.exists_nonneg_domain_of_mem_triangleModuli Δ hL T₂.2.2).imp fun _ h => h.2.2
  have hoff : ∀ r i, twistedPoints F p r ∉ circleSet (families F φ γ δ i) :=
    D.twistedPoints_notMem hp
  have hiff : ∀ r i, IsTriangleMultiplicity (twistedPoints F p r) T₂.1.1 i ↔
      i = f (twistedPoints F p r) :=
    fun r => hmult _ (hoff r 0) (hoff r 2) (hoff r 3)
  -- a window of the residue
  obtain ⟨u', v', huv⟩ := D.first.strands.coprime
  have hV : D.windowResidue (v' * (i : ℕ)) = i := by
    have e : n * (v' * ((i : ℕ) : ℤ)) = (i : ℕ) + -(u' * (i : ℕ)) * q := by
      linear_combination ((i : ℕ) : ℤ) * huv
    refine Fin.ext ?_
    simp only [windowResidue, e, Int.add_mul_emod_self_right]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast i.2), Int.toNat_natCast]
  generalize v' * ((i : ℕ) : ℤ) = V at hV
  subst hV
  obtain ⟨Δa, Δb, Δc, ℓ, harcs, hℓ, heq⟩ := D.exists_entry_arcs hM hγ hδ hp V v.2
    (y := x.1) T₂.1.1 (μ := 0) T₂.1.2 (f := f)
    (fun w h₁ h₂ h₃ => (hmult w (fun h => (mem_iUnion.1 h).elim h₁)
      (fun h => (mem_iUnion.1 h).elim h₂) (fun h => (mem_iUnion.1 h).elim h₃) _).2 rfl)
  have e₀ : j = f p := (hiff 0 j).1 h0
  have e₁ : i₁ = f F.wPoint := (hiff 1 i₁).1 hi₁
  have e₂ : i₂ = f F.zPoint := (hiff 2 i₂).1 hi₂
  rw [← e₁, ← e₂, add_right_comm (i₂ - i₁)] at heq
  rw [hr x v _ ℓ _ Δa Δb Δc harcs hℓ (heq.trans hE)]
  omega

variable (hleft : B < a + 1) (hA : A ≤ -(q * (1 + B + C)))
  (hA' : q * (m + B + 2 * |n| + C) ≤ A + 2 * (n + q * m))
  (g₂ : ∀ x x' (φ' : WhitneyClass (torus (range ∘ F.lower))
    (torus (range ∘ fractionalFamily F δ)) x.1 x'.1) (μ k : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ fractionalFamily F δ) φ' μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ fractionalFamily F δ) p φ' k →
        M₂ x - M₂ x' = μ - 2 * k)
  (g₃ : ∀ x x' (φ' : WhitneyClass (torus (range ∘ F.lower))
    (torus (range ∘ F.core)) x.1 x'.1) (μ k : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ' μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) p φ' k →
        Me x - Me x' = μ - 2 * k)
  (hband : ∀ (j : Fin (t + 1)) (r : ℝ × ℝ), |r.2| ≤ 1 / 2 → F.band j r ≠ p)
  (hspan : ∀ ℓ : C(Circle, S), ∃ i j : Fin (t + 1) → ℤ, ∀ f : C(S, Circle),
    Circle.degree (f.comp ℓ) =
      ∑ k, i k * Circle.degree (f.comp ⟨F.lower k, F.isCurveFamily_lower.continuous k⟩) +
        ∑ k, j k * Circle.degree (f.comp ⟨F.core k, F.isCurveFamily_core.continuous k⟩))
  (hprod : ∀ w v, v = w ∨ v = w - 1 → ∃ Δa Δb Δc,
    HasArcs (shiftedFamily F φ γ) (fractionalFamily F δ) F.core p (D.firstCorner (n * w)).1
      (D.secondCorner (D.windowResidue v)).1 (D.thirdCorner (D.windowResidue v)).1 Δa Δb Δc 0 ∧
    Δb F.μ = cornerAngles F a₀ δ₀ q m a c φ w F.μ - secondAngles F a₀ q v F.μ ∧
    Δc F.μ = coreAngles F q n m a ε (b + c) v F.μ - (b + slotLevel q ε (n * v)) -
      (m * (w - 1) : ℤ) * (2 * π))

include hleft hA hA' g₂ g₃ hband hspan hprod

/-- **One degree from a label into a copy.** -/
theorem exists_secondMap_degree (k : ℤ) (u₀ : ZMod (q * m)) :
    ∃ r, ∀ x (u : (Gen F.lower F.core × Fin q) × ZMod m), ∀ j < (N : ℤ),
      coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core
        (twistedPoints F p) L D.secondCorner) wt x u j ≠ 0 →
      levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ) x.1 = k →
      residueCopy u.1.2 u.2 = u₀ → Me u.1.1 = M₂ x + 2 * j + r := by
  have W := D.isWindowProduct (IsBandLifts.of_frame hM) hδ hγ hprod
  have h₂ : ∀ V, MeridianTriple F.lower (fractionalFamily F δ) F.core p F.μ
      (D.secondCorner (D.windowResidue V)).1 M₂ Me := fun V =>
    D.meridianTriple_second hp hband (IsBandLifts.of_frame hM) hγ hδ g₂ g₃ _
  by_cases hs : ∃ s, (s = 0 ∨ s = n + q * m) ∧ u₀ = ((k + s : ℤ) : ZMod (q * m))
  · obtain ⟨s, hs, rfl⟩ := hs
    obtain ⟨r, hr⟩ := W.exists_isPartDegree h₂ hspan (M₂ := M₂) (Me := Me) (k + s)
    exact ⟨r, fun x u j hj hne hlab hcopy => D.secondMap_degree hM hγ hδ hp Δ hL h hwt hB hright
      hC hn hlo hhi hbig hs hr hj hne hlab hcopy⟩
  · refine ⟨0, fun x u j hj hne hlab hcopy => absurd ?_ hs⟩
    obtain ⟨⟨v, i⟩, l⟩ := u
    rcases D.copy_of_secondMap hM hδ hp Δ hL (fun _ => rfl) hB hright h hwt
        (hlab ▸ levelLabel_mem D.middleSlope_pos) (hlab ▸ levelLabel_cast D.middleSlope_pos) (hC v)
        hj hleft hA hA' le_rfl le_rfl hne with ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨0, .inl rfl, by rw [← hcopy, e, add_zero]⟩
    · refine ⟨n + q * m, .inr rfl, ?_⟩
      rw [← hcopy, e, Int.cast_add, Int.cast_add, add_right_inj, left_eq_add, Int.cast_mul,
        Int.cast_natCast, Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]

variable {M₁ : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ shiftedFamily F φ γ)) → ℤ}
  (g₁ : ∀ x x' (φ' : WhitneyClass (torus (range ∘ F.lower))
    (torus (range ∘ shiftedFamily F φ γ)) x.1 x'.1) (μ k : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ shiftedFamily F φ γ) φ' μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ shiftedFamily F φ γ) p φ' k →
        M₁ x - M₁ x' = μ - 2 * k)
  {ρ : ℤ → ℤ} {ρQ : ZMod (q * m) → ℤ} {Kj : ℤ}
  (hρ : ∀ k, |k| ≤ Kj → ∀ s, (s = 0 ∨ s = n + q * m) → ∀ r,
    (∀ x (u : (Gen F.lower F.core × Fin q) × ZMod m), ∀ j < (N : ℤ),
      coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core
        (twistedPoints F p) L D.secondCorner) wt x u j ≠ 0 →
      levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ) x.1 = k →
      residueCopy u.1.2 u.2 = ((k + s : ℤ) : ZMod (q * m)) → Me u.1.1 = M₂ x + 2 * j + r) →
    r + ρQ (k + s : ℤ) = ρ k - 1)
  (hKA : A ≤ -Kj) (hKA' : Kj < A + (n + q * m))
  (hcore : Nonempty (Gen F.lower F.core))
  {X : Type*} {g : X → Gen F.lower (fractionalFamily F δ)}
  {src : X → Gen F.lower (shiftedFamily F φ γ)}
  (hsrc : ∀ x, ∃ j : ℤ, |j| ≤ Kj ∧
    DegreeAt F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) p F.μ
      (fun w => (D.firstCorner (n * w)).1) (fun w => cornerAngles F a₀ δ₀ q m a c φ w F.μ)
      (update (fun k s => M k (s, translateHeight s)) F.μ Hδ) q
      (fun w => (n + q * m) * (w - 1)) M₁ (g x).1 j (M₁ (src x)))

omit hleft hA hA' in
include g₁ hρ hKA hKA' hcore hsrc in
/-- **One degree for each residue**: the grading of a matched generator moved by the shift of its
label, less that of its generator. -/
theorem exists_lead_degree :
    ∃ d : ZMod n.natAbs → ℤ, ∀ x,
      M₂ (g x) +
          ρ (levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ) (g x).1) =
        M₁ (src x) + d (levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ)
          (g x).1 : ℤ) := by
  classical
  have W := D.isWindowProduct (IsBandLifts.of_frame hM) hδ hγ hprod
  have h₁ := D.meridianTriple_first hp hband (IsBandLifts.of_frame hM) hγ hδ g₁ g₂ hn
  have h₂ : ∀ V, MeridianTriple F.lower (fractionalFamily F δ) F.core p F.μ
      (D.secondCorner (D.windowResidue V)).1 M₂ Me := fun V =>
    D.meridianTriple_second hp hband (IsBandLifts.of_frame hM) hγ hδ g₂ g₃ _
  have h₃ : ∀ V, MeridianTriple F.lower (shiftedFamily F φ γ) F.core p F.μ
      (D.thirdCorner (D.windowResidue V)).1 M₁ Me := fun V =>
    D.meridianTriple_third hp hband (IsBandLifts.of_frame hM) hγ hδ g₁ g₃ hn _
  obtain ⟨-, hl₃, -⟩ := isMeridianLift (φ := φ) (IsBandLifts.of_frame hM) hγ hδ
  -- the index of a matched generator is its label
  choose jx hjx hdeg using hsrc
  have hlab : ∀ x, levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ)
      (g x).1 = jx x := fun x => by
    have h1 := (hasIndex_iff_surgeryLabel hl₃ (D.isCurveFamily 2) F.map_lower (g x) _).1
      (hdeg x).hasIndex
    obtain ⟨h2, h3⟩ := levelLabel_mem (q := q) (c := fractionalFamily F δ)
      (H := familyLifts F M Hδ) (A := A) (x := (g x).1) D.middleSlope_pos
    obtain ⟨h4, h5⟩ := abs_le.1 (hjx x)
    refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := n + q * m) ?_
      (abs_lt.2 ⟨by linarith, by linarith⟩))
    rw [← Int.natAbs_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub, h1,
      levelLabel_cast D.middleSlope_pos]
    rfl
  refine ⟨fun i => if h : ∃ x, ((jx x : ℤ) : ZMod n.natAbs) = i then
    M₂ (g h.choose) + ρ (jx h.choose) - M₁ (src h.choose) else 0, fun x => ?_⟩
  rw [hlab x]
  have hex : ∃ x', ((jx x' : ℤ) : ZMod n.natAbs) = ((jx x : ℤ) : ZMod n.natAbs) := ⟨x, rfl⟩
  simp only [dif_pos hex]
  set x' := hex.choose
  have hdvd : n ∣ jx x - jx x' := by
    rw [← Int.natAbs_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact hex.choose_spec
  obtain ⟨v⟩ := hcore
  have := W.lead_eq h₂ hspan h₁ h₃ (K := Kj) (ρ := ρ) v
    (fun k _ => D.exists_hasIndex hM hδ ⟨v⟩ k) (fun k r r' hk hk' hr hr' => by
      have e₁ := hρ k hk _ (.inr rfl) r fun x u j hj hne hlab hcopy =>
        D.secondMap_degree hM hγ hδ hp Δ hL h hwt hB hright hC hn hlo hhi hbig (.inr rfl) hr hj
          hne hlab hcopy
      have e₂ := hρ (k + n) hk' 0 (.inl rfl) r' fun x u j hj hne hlab hcopy =>
        D.secondMap_degree hM hγ hδ hp Δ hL h hwt hB hright hC hn hlo hhi hbig (.inl rfl)
          (by rwa [add_zero]) hj hne hlab hcopy
      rw [show ((k + (n + q * m) : ℤ) : ZMod (q * m)) = ((k + n + 0 : ℤ) : ZMod (q * m)) by
        push_cast
        rw [← Nat.cast_mul, ZMod.natCast_self]
        ring] at e₁
      linarith) (hdeg x') (hdeg x) (hjx x') (hjx x) hdvd
  linarith

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
