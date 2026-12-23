/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass
import Canon.Lemmas.KTheory.TwistingLifts
import Canon.Lemmas.FurtherProofs.PushPull.ExteriorTwisting

/-!
# Twistings that a covariant family of operators compares

Let a twisting of `Y` and one of `X` have local frames over an open cover of `Y × V`, where `Y × V`
maps to `X`.  A strongly continuous family of unitary operators that moves with these frames is an
isomorphism of the twistings over `Y × V`.  If it moves with them up to a unitary representation of
the group, the twistings become isomorphic after multiplication with one twisting of a point.

## Main results

* `FurtherProofs.PushForward.nonempty_pairing_of_covariant`: the isomorphism.
* `FurtherProofs.PushForward.exists_tubePairing`: with a representation of the group.
-/

noncomputable section

open Topology Set KTheory

namespace FurtherProofs.PushForward

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section Covariant

variable {Γ Y V Z K Q Q' : Type} [Group Γ] [TopologicalSpace Γ]
  [TopologicalSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]
  [TopologicalSpace V] [MulAction Γ V] [ContinuousSMul Γ V]
  [TopologicalSpace Z] [MulAction Γ Z] [ContinuousSMul Γ Z]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace Q] [MulAction Γ Q] [TopologicalSpace Q'] [MulAction Γ Q']

/-- **Twistings that a covariant family of operators compares are isomorphic.**  `σ` on `Y` and `τ`
on `Z` have local frames `b i`, `c i` over the members `A i` of a cover of `Y × V`. -/
theorem nonempty_pairing_of_covariant (σ : CompactOperatorBundle Γ Y K Q)
    (τ : CompactOperatorBundle Γ Z K Q') (a : EquivariantMap Γ (Y × V) Z)
    {κ : Type} {A : κ → Set (Y × V)} (hA : ∀ i, IsOpen (A i)) (hcov : ∀ y, ∃ i, y ∈ A i)
    {b : κ → Y × V → Q} (hb : ∀ i, ContinuousOn (b i) (A i))
    (hb' : ∀ i, ∀ y ∈ A i, σ.proj (b i y) = y.1)
    {c : κ → Y × V → Q'} (hc : ∀ i, ContinuousOn (c i) (A i))
    (hc' : ∀ i, ∀ y ∈ A i, τ.proj (c i y) = a.1 y)
    {Ω : κ → Y × V → unitary (K →L[ℂ] K)} (hΩ : ∀ i, IsStrongOn (Ω i) (A i))
    (h : ∀ i j (γ : Γ) y, y ∈ A i → γ • y ∈ A j → ∀ u w, σ.act (b j (γ • y)) u = γ • b i y →
      τ.act (c j (γ • y)) w = γ • c i y → ∃ e, Ω j (γ • y) * u = phase e * (w * Ω i y)) :
    Nonempty (CompactOperatorBundle.Pairing σ (trivialTwisting Γ V ℂ) (τ.pullback a)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap Γ (Y × V) (Y × V))) := by
  let ν := trivialTwisting Γ V ℂ
  have hlift : ∀ p r, ∃ i u, (σ.proj p, ν.proj r) ∈ A i ∧
      σ.act (b i (σ.proj p, ν.proj r)) u = p := fun p r => by
    obtain ⟨i, hi⟩ := hcov (σ.proj p, ν.proj r)
    obtain ⟨u, hu⟩ := σ.exists_act_eq (b i (σ.proj p, ν.proj r)) p (hb' i _ hi)
    exact ⟨i, u, hi, hu⟩
  have hkey : ∀ i j (γ : Γ) y, y ∈ A i → γ • y ∈ A j → ∀ u u',
      σ.act (b j (γ • y)) u' = γ • σ.act (b i y) u →
      τ.act (c j (γ • y)) (Ω j (γ • y) * u') = γ • τ.act (c i y) (Ω i y * u) := by
    intro i j γ y hi hj u u' huu
    obtain ⟨r, hr⟩ := σ.exists_act_eq (b j (γ • y)) (γ • b i y)
      (by rw [hb' j _ hj, σ.proj_smul, hb' i _ hi]; rfl)
    obtain ⟨t, ht⟩ := τ.exists_act_eq (c j (γ • y)) (γ • c i y)
      (by rw [hc' j _ hj, τ.proj_smul, hc' i _ hi, a.2])
    obtain ⟨e, he⟩ := h i j γ y hi hj r t hr ht
    obtain ⟨e', rfl⟩ := σ.exists_phase_of_act_eq (huu.trans (show γ • σ.act (b i y) u =
      σ.act (b j (γ • y)) (r * u) by rw [σ.smul_act, ← hr, σ.act_mul]))
    rw [mul_phase_mul, τ.act_phase_mul, ← mul_assoc, he, mul_assoc, mul_assoc, τ.act_phase_mul,
      τ.smul_act, ← ht, τ.act_mul]
  choose ci cu hci hcu using hlift
  let z : Q × (trivialProjectiveRep Γ ℂ).Frames V → Y × V := fun q => (σ.proj q.1, ν.proj q.2)
  have hz : Continuous z :=
    (σ.continuous_proj.comp continuous_fst).prodMk (ν.continuous_proj.comp continuous_snd)
  let F : Q → (trivialProjectiveRep Γ ℂ).Frames V → Q' := fun p r =>
    τ.act (c (ci p r) (z (p, r))) (Ω (ci p r) (z (p, r)) * cu p r)
  have hF : ∀ p r i u, z (p, r) ∈ A i → σ.act (b i (z (p, r))) u = p →
      F p r = τ.act (c i (z (p, r))) (Ω i (z (p, r)) * u) := fun p r i u hi hu => by
    have h := hkey i (ci p r) 1 (z (p, r)) hi (by rw [one_smul]; exact hci p r) u (cu p r)
      (by rw [one_smul, one_smul, hu]; exact hcu p r)
    simpa only [one_smul] using h
  have hFp : ∀ p r, a.1 (z (p, r)) = τ.proj (F p r) := fun p r =>
    ((τ.proj_act _ _).trans (hc' _ _ (hci p r))).symm
  have hFact : ∀ p r (u : unitary (K →L[ℂ] K)), F (σ.act p u) r = τ.act (F p r) u :=
    fun p r u => by
    have hzu : z (σ.act p u, r) = z (p, r) := Prod.ext (σ.proj_act p u) rfl
    rw [hF (σ.act p u) r (ci p r) (cu p r * u) (by rw [hzu]; exact hci p r)
      (by rw [hzu, ← σ.act_mul]; exact congrArg (σ.act · u) (hcu p r)), hzu, ← mul_assoc,
      ← τ.act_mul]
  have hFc : Continuous fun q : Q × (trivialProjectiveRep Γ ℂ).Frames V => F q.1 q.2 := by
    refine continuous_iff_continuousAt.2 fun q₀ => ?_
    obtain ⟨i, hi⟩ := hcov (z q₀)
    obtain ⟨O, hO, hq₀, hOs, u, hu, hu'⟩ := σ.exists_act_lift_near (f := Prod.fst)
      (g := fun q => b i (z q)) ((hA i).preimage hz) continuous_fst.continuousOn
      ((hb i).comp hz.continuousOn fun q hq => hq) (fun q hq => (hb' i _ hq).symm) (y₀ := q₀) hi
    refine (ContinuousOn.congr (f := fun q => τ.act (c i (z q)) (Ω i (z q) * u q))
      (τ.continuousOn_act_of_strong (((hΩ i).comp hz.continuousOn fun q hq => hOs hq).mul hu)
        ((hc i).comp hz.continuousOn fun q hq => hOs hq)) fun q hq => ?_).continuousAt
      (hO.mem_nhds hq₀)
    exact hF q.1 q.2 i (u q) (hOs hq) (hu' q hq)
  let μ := σ.scalarPairing (V := V) (⟨ContinuousMap.id Y, fun _ _ => rfl⟩ : EquivariantMap Γ Y Y)
  refine ⟨{
    tensor := μ.tensor
    inner_tensor := μ.inner_tensor
    dense_tensor := μ.dense_tensor
    left := μ.left
    left_tensor := μ.left_tensor
    right := μ.right
    right_tensor := μ.right_tensor
    frame := fun p r => ⟨(z (p, r), F p r), hFp p r⟩
    continuous_frame := (hz.prodMk hFc).subtype_mk _
    proj_frame := fun p r => rfl
    frame_smul := fun γ p r => ?_
    frame_act_left := fun p r u => ⟨u, rfl, Subtype.ext (Prod.ext (Prod.ext (σ.proj_act p u) rfl)
      (hFact p r u))⟩
    frame_act_right := fun p r v => ?_ }⟩
  · have hγ : z (γ • p, γ • r) = γ • z (p, r) := Prod.ext (σ.proj_smul γ p) (ν.proj_smul γ r)
    refine Subtype.ext (Prod.ext hγ ?_)
    have h := hkey (ci p r) (ci (γ • p) (γ • r)) γ (z (p, r)) (hci p r)
      (by rw [← hγ]; exact hci _ _) (cu p r) (cu (γ • p) (γ • r))
      (by rw [← hγ]; exact (hcu _ _).trans (congrArg (γ • ·) (hcu p r)).symm)
    rw [← hγ] at h
    exact h
  · have hzv : z (p, ν.act r v) = z (p, r) := Prod.ext rfl (ν.proj_act r v)
    have hFv : F p (ν.act r v) = F p r := by
      rw [hF p (ν.act r v) (ci p r) (cu p r) (by rw [hzv]; exact hci p r)
        (by rw [hzv]; exact hcu p r), hzv]
    obtain ⟨w, hw, -⟩ := μ.frame_act_right ⟨(σ.proj p, p), rfl⟩ r v
    have hwF : τ.act (F p r) w = F p r := (τ.act_eq_self_iff (F p r) w).2
      ⟨CompactOperatorBundle.scalarOf v.1, hw.trans
        (Algebra.algebraMap_eq_smul_one (A := K →L[ℂ] K) (CompactOperatorBundle.scalarOf v.1))⟩
    exact ⟨w, hw, Subtype.ext (Prod.ext hzv (hFv.trans hwF.symm))⟩

end Covariant

variable {Γ Y V X K P₁ P₂ : Type} [Group Γ] [TopologicalSpace Γ]
  [TopologicalSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]
  [TopologicalSpace V] [MulAction Γ V] [ContinuousSMul Γ V]
  [TopologicalSpace X] [MulAction Γ X] [ContinuousSMul Γ X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P₁] [MulAction Γ P₁] [TopologicalSpace P₂] [MulAction Γ P₂]

/-- `α` on `Y` and `β` on `X` have local frames `s i`, `t i` over the members `A i` of a cover of
`Y × V`, and the operators `Ω i` compare them covariantly.  Then `α` and `β` become isomorphic over
`Y × V` after multiplication with one twisting of a point. -/
theorem exists_tubePairing (α : CompactOperatorBundle Γ Y K P₁) (β : CompactOperatorBundle Γ X K P₂)
    (a : EquivariantMap Γ (Y × V) X) {T : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : K × K => T q.1 q.2)).topologicalClosure = ⊤)
    (D : UnitaryProduct K K K)
    (hD : ∀ u v x y, (D.hom (u, v)).1 (T x y) = T (u.1 x) (v.1 y))
    (R : Γ →* unitary (K →L[ℂ] K)) (hR : ∀ v, Continuous fun γ => (R γ).1 v)
    {κ : Type} {A : κ → Set (Y × V)} (hA : ∀ i, IsOpen (A i)) (hcov : ∀ y, ∃ i, y ∈ A i)
    {s : κ → Y × V → P₁} (hs : ∀ i, ContinuousOn (s i) (A i))
    (hs' : ∀ i, ∀ y ∈ A i, α.proj (s i y) = y.1)
    {t : κ → Y × V → P₂} (ht : ∀ i, ContinuousOn (t i) (A i))
    (ht' : ∀ i, ∀ y ∈ A i, β.proj (t i y) = a.1 y)
    {Ω : κ → Y × V → unitary (K →L[ℂ] K)} (hΩ : ∀ i, IsStrongOn (Ω i) (A i))
    (h : ∀ i j γ y, y ∈ A i → γ • y ∈ A j → ∀ u w, α.act (s j (γ • y)) u = γ • s i y →
      β.act (t j (γ • y)) w = γ • t i y →
        ∃ e, Ω j (γ • y) * D.hom (u, R γ) = phase e * (D.hom (w, R γ) * Ω i y)) :
    ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction Γ Q₀)
      (σ₀ : CompactOperatorBundle Γ (WithTrivialAction Γ PUnit.{1}) K Q₀)
      (Q' : Type) (_ : TopologicalSpace Q') (_ : MulAction Γ Q')
      (τ' : CompactOperatorBundle Γ X K Q')
      (_ : CompactOperatorBundle.Pairing β σ₀ τ' EquivariantMap.fst)
      (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction Γ Q)
      (σ : CompactOperatorBundle Γ Y K Q)
      (_ : CompactOperatorBundle.Pairing α σ₀ σ EquivariantMap.fst),
      Nonempty (CompactOperatorBundle.Pairing σ (trivialTwisting Γ V ℂ) (τ'.pullback a)
        (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap Γ (Y × V) (Y × V))) := by
  let ρ : ProjectiveRep Γ K := ⟨R, ⟨1, by rw [map_one, one_smul]; rfl⟩,
    fun g g' => ⟨1, norm_one, by rw [map_mul, one_smul]; rfl⟩⟩
  let σ₀ : CompactOperatorBundle Γ (WithTrivialAction Γ PUnit.{1}) K (ρ.Frames _) :=
    ρ.twisting (Frame.continuous_conj_of_strong (U := R) fun v => continuousOn_univ.1
      (IsStrongOn.star (u := R) (fun w => (hR w).continuousOn) v))
  let q₀ : ρ.Frames (WithTrivialAction Γ PUnit.{1}) := (WithTrivialAction.mk PUnit.unit, Frame.one)
  have hq₀ : ∀ γ : Γ, γ • q₀ = σ₀.act q₀ (R γ) := fun γ => rfl
  let eY : Y × WithTrivialAction Γ PUnit.{1} ≃ₜ Y := Homeomorph.prodUnique _ _
  let eX : X × WithTrivialAction Γ PUnit.{1} ≃ₜ X := Homeomorph.prodUnique _ _
  let σ := D.twisting α σ₀ eY fun _ _ => rfl
  let τ' := D.twisting β σ₀ eX fun _ _ => rfl
  obtain ⟨μ⟩ := D.nonempty_pairing β σ₀ hT hd hD (f := EquivariantMap.fst) (e := eX)
    (fun _ _ => rfl) fun _ => rfl
  obtain ⟨μ'⟩ := D.nonempty_pairing α σ₀ hT hd hD (f := EquivariantMap.fst) (e := eY)
    (fun _ _ => rfl) fun _ => rfl
  refine ⟨_, inferInstance, inferInstance, σ₀, _, inferInstance, inferInstance, τ', μ, _,
    inferInstance, inferInstance, σ, μ', nonempty_pairing_of_covariant σ τ' a hA hcov
      (b := fun i y => D.triple α σ₀ (s i y) q₀ Frame.one)
      (c := fun i y => D.triple β σ₀ (t i y) q₀ Frame.one) (fun i => ?_) hs' (fun i => ?_) ht' hΩ
      fun i j γ y hi hj u w hu hw => ?_⟩
  · exact (continuous_quotient_mk'.comp ((continuous_id.prodMk
      (continuous_const (y := q₀))).prodMk continuous_const)).comp_continuousOn (hs i)
  · exact (continuous_quotient_mk'.comp ((continuous_id.prodMk
      (continuous_const (y := q₀))).prodMk continuous_const)).comp_continuousOn (ht i)
  · obtain ⟨u₀, hu₀⟩ := α.exists_act_eq (s j (γ • y)) (γ • s i y)
      (by rw [hs' j _ hj, α.proj_smul, hs' i _ hi]; rfl)
    obtain ⟨w₀, hw₀⟩ := β.exists_act_eq (t j (γ • y)) (γ • t i y)
      (by rw [ht' j _ hj, β.proj_smul, ht' i _ hi, a.2])
    obtain ⟨e₁, rfl⟩ := σ.exists_phase_of_act_eq (w := D.hom (u₀, R γ)) (hu.trans (by
      rw [UnitaryProduct.smul_triple, ← hu₀, hq₀, D.triple_act, Frame.one_conj]
      rfl))
    obtain ⟨e₂, rfl⟩ := τ'.exists_phase_of_act_eq (w := D.hom (w₀, R γ)) (hw.trans (by
      rw [UnitaryProduct.smul_triple, ← hw₀, hq₀, D.triple_act, Frame.one_conj]
      rfl))
    obtain ⟨e, he⟩ := h i j γ y hi hj u₀ w₀ hu₀ hw₀
    refine ⟨e₁ + e - e₂, ?_⟩
    rw [mul_phase_mul, he, mul_assoc (phase e₂), ← mul_assoc (phase (e₁ + e - e₂)), ← phase_add,
      sub_add_cancel, phase_add, mul_assoc]

end FurtherProofs.PushForward
