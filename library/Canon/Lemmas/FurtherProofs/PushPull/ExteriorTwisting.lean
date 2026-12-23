/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing
import Canon.Lemmas.KTheory.ChangeFibre
import Canon.Lemmas.KTheory.TensorHilbert

/-!
# Exterior products of twistings

Two twistings of the factors of a product of spaces have an exterior product, with fibres in a
Hilbert tensor product: its frames are pairs of frames of the factors and a frame of the tensor
product, modulo the unitary operators `u ⊗ v`.

## Main definitions

* `KTheory.UnitaryProduct`: the operators `u ⊗ v`.
* `KTheory.UnitaryProduct.twisting`: the exterior product.

## Main results

* `KTheory.UnitaryProduct.nonempty_pairing`, `KTheory.exists_pairing_of_tensor`: it is paired with
  the factors.
-/

open Set Topology

noncomputable section

namespace KTheory

/-- The data of an exterior product: a homomorphism `u, v ↦ u ⊗ v` of unitary groups that adds
phases and preserves strong continuity. -/
structure UnitaryProduct (H₁ H₂ H : Type) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The map of unitary groups. -/
  hom : unitary (H₁ →L[ℂ] H₁) × unitary (H₂ →L[ℂ] H₂) →* unitary (H →L[ℂ] H)
  /-- Phases are added. -/
  map_phase : ∀ a b u v, hom (phase a * u, phase b * v) = phase (a + b) * hom (u, v)
  /-- Strong continuity is kept. -/
  map_strong : ∀ {Y : Type} [TopologicalSpace Y] (u : Y → unitary (H₁ →L[ℂ] H₁))
    (v : Y → unitary (H₂ →L[ℂ] H₂)) (s : Set Y), IsStrongOn u s → IsStrongOn v s →
      IsStrongOn (fun y => hom (u y, v y)) s

namespace UnitaryProduct

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  (D : UnitaryProduct H₁ H₂ H) (τ₁ : CompactOperatorBundle G X₁ H₁ P₁)
  (τ₂ : CompactOperatorBundle G X₂ H₂ P₂)

omit [Nontrivial H₁] [Nontrivial H₂] in
/-- Operators that differ by phases act alike through the product. -/
theorem conj_hom_eq (ψ : Frame H) {u w : unitary (H₁ →L[ℂ] H₁)} {v z : unitary (H₂ →L[ℂ] H₂)}
    {a b : UnitAddCircle} (h : u = phase a * w) (h' : v = phase b * z) :
    ψ.conj (D.hom (u, v)) = ψ.conj (D.hom (w, z)) := by
  rw [h, h', D.map_phase, Frame.conj_phase_mul]

/-- Triples are identified along the homomorphism. -/
def setoid : Setoid ((P₁ × P₂) × Frame H) where
  r q r := ∃ u v, r.1 = (τ₁.act q.1.1 u, τ₂.act q.1.2 v) ∧ q.2 = r.2.conj (D.hom (u, v))
  iseqv :=
    { refl := fun q => ⟨1, 1, by rw [τ₁.act_one, τ₂.act_one], by
        rw [Prod.mk_one_one, map_one]
        exact Subtype.ext (funext fun T => by simp [Frame.conj_apply])⟩
      symm := fun {q r} ⟨u, v, h₁, h₂⟩ => ⟨star u, star v, by
          rw [h₁, τ₁.act_mul, τ₂.act_mul, Unitary.mul_star_self, Unitary.mul_star_self, τ₁.act_one,
            τ₂.act_one], by
          rw [h₂, Frame.conj_conj, ← map_mul, Prod.mk_mul_mk, Unitary.star_mul_self,
            Unitary.star_mul_self, Prod.mk_one_one, map_one]
          exact Subtype.ext (funext fun T => by simp [Frame.conj_apply])⟩
      trans := fun {p q r} ⟨u, v, h₁, h₂⟩ ⟨u', v', h₃, h₄⟩ => ⟨u * u', v * v', by
          rw [h₃, h₁, τ₁.act_mul, τ₂.act_mul], by
          rw [h₂, h₄, Frame.conj_conj, ← map_mul, Prod.mk_mul_mk]⟩ }

/-- The frames of the exterior product. -/
def Frames : Type :=
  Quotient (D.setoid τ₁ τ₂)

instance : TopologicalSpace (D.Frames τ₁ τ₂) :=
  inferInstanceAs (TopologicalSpace (Quotient (D.setoid τ₁ τ₂)))

/-- The frame of two frames and a frame of the new fibre. -/
def triple (p₁ : P₁) (p₂ : P₂) (ψ : Frame H) : D.Frames τ₁ τ₂ :=
  Quotient.mk (D.setoid τ₁ τ₂) ((p₁, p₂), ψ)

/-- Moving the old frames moves the new one by the homomorphism. -/
theorem triple_act (p₁ : P₁) (p₂ : P₂) (u : unitary (H₁ →L[ℂ] H₁)) (v : unitary (H₂ →L[ℂ] H₂))
    (ψ : Frame H) : D.triple τ₁ τ₂ (τ₁.act p₁ u) (τ₂.act p₂ v) ψ =
      D.triple τ₁ τ₂ p₁ p₂ (ψ.conj (D.hom (u, v))) :=
  (Quotient.sound (s := D.setoid τ₁ τ₂) ⟨u, v, rfl, rfl⟩).symm

/-- Every frame comes from a triple. -/
theorem exists_triple_eq (q : D.Frames τ₁ τ₂) : ∃ p₁ p₂ ψ, D.triple τ₁ τ₂ p₁ p₂ ψ = q :=
  Quotient.inductionOn (s := D.setoid τ₁ τ₂) q fun r => ⟨r.1.1, r.1.2, r.2, rfl⟩

/-- The triples map onto the frames openly. -/
theorem isOpenQuotientMap_triple :
    IsOpenQuotientMap fun r : (P₁ × P₂) × Frame H => D.triple τ₁ τ₂ r.1.1 r.1.2 r.2 := by
  refine ⟨fun q => ?_, continuous_quotient_mk', fun O hO => ?_⟩
  · obtain ⟨p₁, p₂, ψ, h⟩ := D.exists_triple_eq τ₁ τ₂ q
    exact ⟨((p₁, p₂), ψ), h⟩
  · refine isOpen_coinduced.2 ?_
    have h : (fun r : (P₁ × P₂) × Frame H => D.triple τ₁ τ₂ r.1.1 r.1.2 r.2) ⁻¹'
        ((fun r : (P₁ × P₂) × Frame H => D.triple τ₁ τ₂ r.1.1 r.1.2 r.2) '' O) =
        ⋃ (u) (v), (fun r : (P₁ × P₂) × Frame H =>
          ((τ₁.act r.1.1 u, τ₂.act r.1.2 v), r.2.conj (D.hom (star u, star v)))) ⁻¹' O := by
      ext ⟨⟨p₁, p₂⟩, ψ⟩
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨⟨⟨p₁', p₂'⟩, ψ'⟩, hO', he⟩
        obtain ⟨u, v, h₁, h₂⟩ := Quotient.exact (s := D.setoid τ₁ τ₂) he.symm
        refine ⟨u, v, ?_⟩
        dsimp only at h₁ h₂ ⊢
        rw [← h₁, h₂, Frame.conj_conj, ← map_mul, Prod.mk_mul_mk, Unitary.star_mul_self,
          Unitary.star_mul_self, Prod.mk_one_one, map_one,
          show ψ'.conj 1 = ψ' from Subtype.ext (funext fun T => by simp [Frame.conj_apply])]
        exact hO'
      · rintro ⟨u, v, huv⟩
        refine ⟨_, huv, ?_⟩
        rw [D.triple_act, Frame.conj_conj, ← map_mul, Prod.mk_mul_mk, Unitary.mul_star_self,
          Unitary.mul_star_self, Prod.mk_one_one, map_one,
          show ψ.conj 1 = ψ from Subtype.ext (funext fun T => by simp [Frame.conj_apply])]
    change IsOpen ((fun r : (P₁ × P₂) × Frame H => D.triple τ₁ τ₂ r.1.1 r.1.2 r.2) ⁻¹'
      ((fun r : (P₁ × P₂) × Frame H => D.triple τ₁ τ₂ r.1.1 r.1.2 r.2) '' O))
    rw [h]
    exact isOpen_iUnion fun u => isOpen_iUnion fun v => hO.preimage
      (((τ₁.continuous_act.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_const)).prodMk
          (τ₂.continuous_act.comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_const))).prodMk
        ((Frame.continuous_conj _).comp continuous_snd))

instance : MulAction G (D.Frames τ₁ τ₂) where
  smul g := Quotient.map (sa := D.setoid τ₁ τ₂) (sb := D.setoid τ₁ τ₂)
    (fun r => ((g • r.1.1, g • r.1.2), r.2)) fun q r ⟨u, v, h₁, h₂⟩ =>
      ⟨u, v, by rw [h₁, τ₁.smul_act, τ₂.smul_act], h₂⟩
  one_smul q := by
    obtain ⟨p₁, p₂, ψ, rfl⟩ := D.exists_triple_eq τ₁ τ₂ q
    change D.triple τ₁ τ₂ ((1 : G) • p₁) ((1 : G) • p₂) ψ = D.triple τ₁ τ₂ p₁ p₂ ψ
    rw [one_smul, one_smul]
  mul_smul g h q := by
    obtain ⟨p₁, p₂, ψ, rfl⟩ := D.exists_triple_eq τ₁ τ₂ q
    change D.triple τ₁ τ₂ ((g * h) • p₁) ((g * h) • p₂) ψ =
      D.triple τ₁ τ₂ (g • h • p₁) (g • h • p₂) ψ
    rw [mul_smul, mul_smul]

/-- The action on the frames. -/
theorem smul_triple (g : G) (p₁ : P₁) (p₂ : P₂) (ψ : Frame H) :
    g • D.triple τ₁ τ₂ p₁ p₂ ψ = D.triple τ₁ τ₂ (g • p₁) (g • p₂) ψ := rfl

variable [Nontrivial H] (e : X₁ × X₂ ≃ₜ X) (he : ∀ (g : G) q, e (g • q) = g • e q)

/-- The exterior product of two twistings, over a space that is the product of theirs. -/
def twisting : CompactOperatorBundle G X H (D.Frames τ₁ τ₂) where
  proj := Quotient.lift (s := D.setoid τ₁ τ₂) (fun r => e (τ₁.proj r.1.1, τ₂.proj r.1.2))
    fun q r ⟨u, v, h₁, _⟩ => by rw [h₁, τ₁.proj_act, τ₂.proj_act]
  continuous_proj := continuous_quot_lift _ (e.continuous.comp
    ((τ₁.continuous_proj.comp (continuous_fst.comp continuous_fst)).prodMk
      (τ₂.continuous_proj.comp (continuous_snd.comp continuous_fst))))
  act q w := Quotient.map (sa := D.setoid τ₁ τ₂) (sb := D.setoid τ₁ τ₂) (fun r => (r.1, r.2.act w))
    (fun q r ⟨u, v, h₁, h₂⟩ => ⟨u, v, h₁, by
      dsimp only
      rw [h₂]
      exact Subtype.ext (funext fun T => rfl)⟩) q
  act_one q := by
    obtain ⟨p₁, p₂, ψ, rfl⟩ := D.exists_triple_eq τ₁ τ₂ q
    exact congrArg (D.triple τ₁ τ₂ p₁ p₂) (Frame.act_one ψ)
  act_mul q u v := by
    obtain ⟨p₁, p₂, ψ, rfl⟩ := D.exists_triple_eq τ₁ τ₂ q
    exact congrArg (D.triple τ₁ τ₂ p₁ p₂) (Frame.act_mul ψ u v)
  proj_act q v := by
    obtain ⟨p₁, p₂, ψ, rfl⟩ := D.exists_triple_eq τ₁ τ₂ q
    rfl
  exists_trivialization x := by
    classical
    obtain ⟨U₁, hU₁, hx₁, φ₁, hφ₁, hφ₁'⟩ := τ₁.exists_trivialization (e.symm x).1
    obtain ⟨U₂, hU₂, hx₂, φ₂, hφ₂, hφ₂'⟩ := τ₂.exists_trivialization (e.symm x).2
    choose w₁ hw₁ using fun p : τ₁.proj ⁻¹' U₁ => Frame.exists_act_eq Frame.one (φ₁ p).2
    choose w₂ hw₂ using fun p : τ₂.proj ⁻¹' U₂ => Frame.exists_act_eq Frame.one (φ₂ p).2
    let F₀ : (P₁ × P₂) × Frame H → Frame H := fun r =>
      if h : τ₁.proj r.1.1 ∈ U₁ ∧ τ₂.proj r.1.2 ∈ U₂ then
        r.2.conj (D.hom (w₁ ⟨r.1.1, h.1⟩, w₂ ⟨r.1.2, h.2⟩)) else Frame.one
    have hF₀ : ∀ q r, (D.setoid τ₁ τ₂) q r → F₀ q = F₀ r := by
      rintro ⟨⟨p₁, p₂⟩, ψ⟩ ⟨⟨p₁', p₂'⟩, ψ'⟩ ⟨u, v, h₁, h₂⟩
      dsimp only at h₁ h₂
      obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 h₁
      subst h₂
      by_cases h : τ₁.proj p₁ ∈ U₁ ∧ τ₂.proj p₂ ∈ U₂
      · have h' : τ₁.proj (τ₁.act p₁ u) ∈ U₁ ∧ τ₂.proj (τ₂.act p₂ v) ∈ U₂ := by
          rwa [τ₁.proj_act, τ₂.proj_act]
        obtain ⟨a, ha⟩ := Frame.exists_phase_of_act_eq (ψ := (Frame.one : Frame H₁))
          (u := w₁ ⟨τ₁.act p₁ u, h'.1⟩) (w := w₁ ⟨p₁, h.1⟩ * u)
          (by rw [hw₁, hφ₁' ⟨p₁, h.1⟩ u h'.1, ← Frame.act_mul, hw₁])
        obtain ⟨b, hb⟩ := Frame.exists_phase_of_act_eq (ψ := (Frame.one : Frame H₂))
          (u := w₂ ⟨τ₂.act p₂ v, h'.2⟩) (w := w₂ ⟨p₂, h.2⟩ * v)
          (by rw [hw₂, hφ₂' ⟨p₂, h.2⟩ v h'.2, ← Frame.act_mul, hw₂])
        simp only [F₀, dif_pos h, dif_pos h']
        rw [D.conj_hom_eq ψ' ha hb, Frame.conj_conj, ← map_mul, Prod.mk_mul_mk]
      · have h' : ¬(τ₁.proj (τ₁.act p₁ u) ∈ U₁ ∧ τ₂.proj (τ₂.act p₂ v) ∈ U₂) := by
          rwa [τ₁.proj_act, τ₂.proj_act]
        simp only [F₀, dif_neg h, dif_neg h']
    let U : Set X := e.symm ⁻¹' (U₁ ×ˢ U₂)
    have hU : IsOpen U := (hU₁.prod hU₂).preimage e.symm.continuous
    let pr : D.Frames τ₁ τ₂ → X := Quotient.lift (s := D.setoid τ₁ τ₂)
      (fun r => e (τ₁.proj r.1.1, τ₂.proj r.1.2)) fun q r ⟨u, v, h₁, _⟩ => by
        rw [h₁, τ₁.proj_act, τ₂.proj_act]
    have hpr : ∀ p₁ p₂ ψ, pr (D.triple τ₁ τ₂ p₁ p₂ ψ) ∈ U ↔
        τ₁.proj p₁ ∈ U₁ ∧ τ₂.proj p₂ ∈ U₂ := fun p₁ p₂ ψ => by
      change e.symm (e (τ₁.proj p₁, τ₂.proj p₂)) ∈ U₁ ×ˢ U₂ ↔ _
      rw [e.symm_apply_apply]
      exact Iff.rfl
    let F : D.Frames τ₁ τ₂ → Frame H := Quotient.lift (s := D.setoid τ₁ τ₂) F₀ hF₀
    have hprc : Continuous pr := continuous_quot_lift _ (e.continuous.comp
      ((τ₁.continuous_proj.comp (continuous_fst.comp continuous_fst)).prodMk
        (τ₂.continuous_proj.comp (continuous_snd.comp continuous_fst))))
    have hFc : ∀ q, pr q ∈ U → ContinuousAt F q := fun q hq => by
      obtain ⟨p₁, p₂, ψ, rfl⟩ := D.exists_triple_eq τ₁ τ₂ q
      obtain ⟨hq₁, hq₂⟩ := (hpr p₁ p₂ ψ).1 hq
      refine ((D.isOpenQuotientMap_triple τ₁ τ₂).continuousAt_comp_iff (x := ((p₁, p₂), ψ))).1 ?_
      obtain ⟨O₁, hO₁, hpO₁, -, v₁, hv₁, hv₁'⟩ := Frame.exists_lift_near (H := H₁)
        (f := fun p : τ₁.proj ⁻¹' U₁ => (φ₁ p).2) (x₀ := ⟨p₁, hq₁⟩) isOpen_univ
        (continuous_snd.comp φ₁.continuous).continuousOn trivial
      obtain ⟨O₂, hO₂, hpO₂, -, v₂, hv₂, hv₂'⟩ := Frame.exists_lift_near (H := H₂)
        (f := fun p : τ₂.proj ⁻¹' U₂ => (φ₂ p).2) (x₀ := ⟨p₂, hq₂⟩) isOpen_univ
        (continuous_snd.comp φ₂.continuous).continuousOn trivial
      let N : Set ((P₁ × P₂) × Frame H) := ((Subtype.val '' O₁) ×ˢ (Subtype.val '' O₂)) ×ˢ univ
      have hN : IsOpen N :=
        ((((hU₁.preimage τ₁.continuous_proj).isOpenMap_subtype_val) O₁ hO₁).prod
          (((hU₂.preimage τ₂.continuous_proj).isOpenMap_subtype_val) O₂ hO₂)).prod isOpen_univ
      refine ContinuousOn.continuousAt ?_ (hN.mem_nhds ⟨⟨⟨_, hpO₁, rfl⟩, ⟨_, hpO₂, rfl⟩⟩, trivial⟩)
      rw [continuousOn_iff_continuous_domRestrict]
      have hm : ∀ r : N, τ₁.proj r.1.1.1 ∈ U₁ ∧ τ₂.proj r.1.1.2 ∈ U₂ := fun r => by
        obtain ⟨z, -, hz⟩ := r.2.1.1
        obtain ⟨z', -, hz'⟩ := r.2.1.2
        rw [← hz, ← hz']
        exact ⟨z.2, z'.2⟩
      have hmO₁ : ∀ r : N, (⟨r.1.1.1, (hm r).1⟩ : τ₁.proj ⁻¹' U₁) ∈ O₁ := fun r => by
        obtain ⟨z, hzO, hz⟩ := r.2.1.1
        rwa [show (⟨r.1.1.1, (hm r).1⟩ : τ₁.proj ⁻¹' U₁) = z from Subtype.ext hz.symm]
      have hmO₂ : ∀ r : N, (⟨r.1.1.2, (hm r).2⟩ : τ₂.proj ⁻¹' U₂) ∈ O₂ := fun r => by
        obtain ⟨z, hzO, hz⟩ := r.2.1.2
        rwa [show (⟨r.1.1.2, (hm r).2⟩ : τ₂.proj ⁻¹' U₂) = z from Subtype.ext hz.symm]
      have hc := Frame.continuous_conj_of_strong
        (U := fun z : O₁ × O₂ => D.hom (v₁ z.1, v₂ z.2)) fun y =>
          ((D.map_strong (fun z : O₁ × O₂ => v₁ z.1) (fun z : O₁ × O₂ => v₂ z.2) univ
            (hv₁.comp (continuous_subtype_val.comp continuous_fst).continuousOn fun z _ => z.1.2)
            (hv₂.comp (continuous_subtype_val.comp continuous_snd).continuousOn fun z _ =>
              z.2.2)).star y).comp_continuous continuous_id fun _ => trivial
      refine (hc.comp (f := fun r : N => (((⟨⟨r.1.1.1, (hm r).1⟩, hmO₁ r⟩ : O₁),
        (⟨⟨r.1.1.2, (hm r).2⟩, hmO₂ r⟩ : O₂)), r.1.2))
        ((((((continuous_fst.comp continuous_fst).comp continuous_subtype_val).subtype_mk
          _).subtype_mk _).prodMk ((((continuous_snd.comp continuous_fst).comp
            continuous_subtype_val).subtype_mk _).subtype_mk _)).prodMk
              (continuous_snd.comp continuous_subtype_val))).congr fun r => ?_
      obtain ⟨a, ha⟩ := Frame.exists_phase_of_act_eq (ψ := (Frame.one : Frame H₁))
        (u := v₁ ⟨r.1.1.1, (hm r).1⟩) (w := w₁ ⟨r.1.1.1, (hm r).1⟩) (by rw [hv₁' _ (hmO₁ r), hw₁])
      obtain ⟨b, hb⟩ := Frame.exists_phase_of_act_eq (ψ := (Frame.one : Frame H₂))
        (u := v₂ ⟨r.1.1.2, (hm r).2⟩) (w := w₂ ⟨r.1.1.2, (hm r).2⟩) (by rw [hv₂' _ (hmO₂ r), hw₂])
      change r.1.2.conj (D.hom (v₁ ⟨r.1.1.1, (hm r).1⟩, v₂ ⟨r.1.1.2, (hm r).2⟩)) = F₀ r.1
      simp only [F₀, dif_pos (hm r)]
      exact D.conj_hom_eq _ ha hb
    have hz₁ : ∀ z : U, (e.symm z.1).1 ∈ U₁ := fun z => z.2.1
    have hz₂ : ∀ z : U, (e.symm z.1).2 ∈ U₂ := fun z => z.2.2
    let b₁ : U → τ₁.proj ⁻¹' U₁ := fun z => φ₁.symm (⟨_, hz₁ z⟩, Frame.one)
    let b₂ : U → τ₂.proj ⁻¹' U₂ := fun z => φ₂.symm (⟨_, hz₂ z⟩, Frame.one)
    have hb₁ : ∀ z, τ₁.proj (b₁ z).1 = (e.symm z.1).1 := fun z => by
      rw [← hφ₁, φ₁.apply_symm_apply]
    have hb₂ : ∀ z, τ₂.proj (b₂ z).1 = (e.symm z.1).2 := fun z => by
      rw [← hφ₂, φ₂.apply_symm_apply]
    let back : U × Frame H → D.Frames τ₁ τ₂ := fun z => D.triple τ₁ τ₂ (b₁ z.1).1 (b₂ z.1).1 z.2
    have hback : ∀ z, pr (back z) = z.1 := fun z => by
      change e (τ₁.proj (b₁ z.1).1, τ₂.proj (b₂ z.1).1) = _
      rw [hb₁, hb₂, Prod.mk.eta, e.apply_symm_apply]
    have hFb : ∀ z, F (back z) = z.2 := fun z => by
      have h : τ₁.proj (b₁ z.1).1 ∈ U₁ ∧ τ₂.proj (b₂ z.1).1 ∈ U₂ := ⟨(b₁ z.1).2, (b₂ z.1).2⟩
      obtain ⟨a, ha⟩ := Frame.exists_phase_of_act_eq (ψ := (Frame.one : Frame H₁))
        (u := w₁ (b₁ z.1)) (w := 1) (by rw [hw₁, φ₁.apply_symm_apply, Frame.act_one])
      obtain ⟨b, hb⟩ := Frame.exists_phase_of_act_eq (ψ := (Frame.one : Frame H₂))
        (u := w₂ (b₂ z.1)) (w := 1) (by rw [hw₂, φ₂.apply_symm_apply, Frame.act_one])
      change F₀ _ = z.2
      simp only [F₀, dif_pos h]
      rw [D.conj_hom_eq _ ha hb, Prod.mk_one_one, map_one]
      exact Subtype.ext (funext fun T => by simp [Frame.conj_apply])
    refine ⟨U, hU, ⟨hx₁, hx₂⟩,
      { toFun := fun q => (⟨pr q.1, q.2⟩, F q.1)
        invFun := fun z => ⟨back z, show pr (back z) ∈ U by rw [hback]; exact z.1.2⟩
        left_inv := fun q => ?_
        right_inv := fun z => Prod.ext (Subtype.ext (hback z)) (hFb z)
        continuous_toFun := ((hprc.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_iff_continuousAt.2 fun q => (hFc q.1 q.2).comp
            continuous_subtype_val.continuousAt)
        continuous_invFun := Continuous.subtype_mk (continuous_quotient_mk'.comp
          (((continuous_subtype_val.comp (φ₁.symm.continuous.comp
            (((continuous_fst.comp (e.symm.continuous.comp
              (continuous_subtype_val.comp continuous_fst))).subtype_mk _).prodMk
                continuous_const))).prodMk (continuous_subtype_val.comp (φ₂.symm.continuous.comp
            (((continuous_snd.comp (e.symm.continuous.comp
              (continuous_subtype_val.comp continuous_fst))).subtype_mk _).prodMk
                continuous_const)))).prodMk continuous_snd)) _ },
      fun q => rfl, fun q v h => ?_⟩
    · obtain ⟨q, hq⟩ := q
      obtain ⟨p₁, p₂, ψ, rfl⟩ := D.exists_triple_eq τ₁ τ₂ q
      obtain ⟨hq₁, hq₂⟩ := (hpr p₁ p₂ ψ).1 hq
      refine Subtype.ext ?_
      let z : U := ⟨pr (D.triple τ₁ τ₂ p₁ p₂ ψ), hq⟩
      have hz : e.symm z.1 = (τ₁.proj p₁, τ₂.proj p₂) := e.symm_apply_apply _
      have h₁ : τ₁.act (b₁ z).1 (w₁ ⟨p₁, hq₁⟩) = p₁ := by
        have hm : τ₁.proj (b₁ z).1 = τ₁.proj p₁ := (hb₁ z).trans (congrArg Prod.fst hz)
        have hmz : τ₁.act (b₁ z).1 (w₁ ⟨p₁, hq₁⟩) ∈ τ₁.proj ⁻¹' U₁ := by
          rw [mem_preimage, τ₁.proj_act, hm]
          exact hq₁
        refine congrArg Subtype.val (φ₁.injective (a₁ := ⟨_, hmz⟩) (a₂ := ⟨p₁, hq₁⟩)
          (Prod.ext (Subtype.ext (by rw [hφ₁, hφ₁, τ₁.proj_act, hm])) ?_))
        rw [hφ₁' (b₁ z) _ hmz, φ₁.apply_symm_apply, hw₁]
      have h₂ : τ₂.act (b₂ z).1 (w₂ ⟨p₂, hq₂⟩) = p₂ := by
        have hm : τ₂.proj (b₂ z).1 = τ₂.proj p₂ := (hb₂ z).trans (congrArg Prod.snd hz)
        have hmz : τ₂.act (b₂ z).1 (w₂ ⟨p₂, hq₂⟩) ∈ τ₂.proj ⁻¹' U₂ := by
          rw [mem_preimage, τ₂.proj_act, hm]
          exact hq₂
        refine congrArg Subtype.val (φ₂.injective (a₁ := ⟨_, hmz⟩) (a₂ := ⟨p₂, hq₂⟩)
          (Prod.ext (Subtype.ext (by rw [hφ₂, hφ₂, τ₂.proj_act, hm])) ?_))
        rw [hφ₂' (b₂ z) _ hmz, φ₂.apply_symm_apply, hw₂]
      change D.triple τ₁ τ₂ (b₁ z).1 (b₂ z).1 (F₀ ((p₁, p₂), ψ)) = D.triple τ₁ τ₂ p₁ p₂ ψ
      simp only [F₀, dif_pos (show τ₁.proj p₁ ∈ U₁ ∧ τ₂.proj p₂ ∈ U₂ from ⟨hq₁, hq₂⟩)]
      rw [← D.triple_act, h₁, h₂]
    · obtain ⟨q, hq⟩ := q
      obtain ⟨p₁, p₂, ψ, rfl⟩ := D.exists_triple_eq τ₁ τ₂ q
      change F₀ ((p₁, p₂), ψ.act v) = (F₀ ((p₁, p₂), ψ)).act v
      simp only [F₀, dif_pos ((hpr p₁ p₂ ψ).1 hq)]
      exact Subtype.ext (funext fun T => rfl)
  proj_smul g q := by
    obtain ⟨p₁, p₂, ψ, rfl⟩ := D.exists_triple_eq τ₁ τ₂ q
    change e (τ₁.proj (g • p₁), τ₂.proj (g • p₂)) = g • e (τ₁.proj p₁, τ₂.proj p₂)
    rw [τ₁.proj_smul, τ₂.proj_smul, ← he]
    rfl
  smul_act g q v := by
    obtain ⟨p₁, p₂, ψ, rfl⟩ := D.exists_triple_eq τ₁ τ₂ q
    rfl
  continuous_smul := by
    refine ((IsOpenQuotientMap.id.prodMap
      (D.isOpenQuotientMap_triple τ₁ τ₂)).continuous_comp_iff).1 ?_
    exact continuous_quotient_mk'.comp
      (((τ₁.continuous_smul.comp (continuous_fst.prodMk
          (continuous_fst.comp (continuous_fst.comp continuous_snd)))).prodMk
        (τ₂.continuous_smul.comp (continuous_fst.prodMk
          (continuous_snd.comp (continuous_fst.comp continuous_snd))))).prodMk
        (continuous_snd.comp continuous_snd))

end UnitaryProduct

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]

/-- The exterior product of two twistings is paired with them. -/
theorem UnitaryProduct.nonempty_pairing (D : UnitaryProduct H₁ H₂ H)
    (τ₁ : CompactOperatorBundle G X₁ H₁ P₁) (τ₂ : CompactOperatorBundle G X₂ H₂ P₂)
    {T : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : H₁ × H₂ => T q.1 q.2)).topologicalClosure = ⊤)
    (hD : ∀ u v x y, (D.hom (u, v)).1 (T x y) = T (u.1 x) (v.1 y))
    {f : EquivariantMap G (X₁ × X₂) X} {e : X₁ × X₂ ≃ₜ X} (he : ∀ (g : G) q, e (g • q) = g • e q)
    (hf : ∀ q, f.1 q = e q) :
    Nonempty (CompactOperatorBundle.Pairing τ₁ τ₂ (D.twisting τ₁ τ₂ e he) f) := by
  obtain ⟨L, R, hL, hR⟩ := exists_tensorOperators hT hd
  have hext : ∀ {A B : H →L[ℂ] H}, (∀ x y, A (T x y) = B (T x y)) → A = B := fun h =>
    ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hd)
      (forall_mem_range.2 fun q => h q.1 q.2)
  refine ⟨
    { tensor := T
      inner_tensor := hT
      dense_tensor := hd
      left := L
      left_tensor := hL
      right := R
      right_tensor := hR
      frame := fun p q => D.triple τ₁ τ₂ p q Frame.one
      continuous_frame := continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
      proj_frame := fun p q => (hf _).symm
      frame_smul := fun g p q => rfl
      frame_act_left := fun p q u => ⟨D.hom (u, 1), hext fun x y => ?_, ?_⟩
      frame_act_right := fun p q v => ⟨D.hom (1, v), hext fun x y => ?_, ?_⟩ }⟩
  · rw [hD, hL]
    rfl
  · have h := D.triple_act τ₁ τ₂ p q u 1 Frame.one
    rw [τ₂.act_one, Frame.one_conj] at h
    exact h
  · rw [hD, hR]
    rfl
  · have h := D.triple_act τ₁ τ₂ p q 1 v Frame.one
    rw [τ₁.act_one, Frame.one_conj] at h
    exact h

/-- **The exterior product of two twistings**, with fibres in a tensor product of their Hilbert
spaces. -/
theorem exists_pairing_of_tensor (τ₁ : CompactOperatorBundle G X₁ H₁ P₁)
    (τ₂ : CompactOperatorBundle G X₂ H₂ P₂) {T : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : H₁ × H₂ => T q.1 q.2)).topologicalClosure = ⊤)
    (f : EquivariantMap G (X₁ × X₂) X) (hf : IsHomeomorph f.1) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P) (τ : CompactOperatorBundle G X H P),
      Nonempty (CompactOperatorBundle.Pairing τ₁ τ₂ τ f) := by
  obtain ⟨θ, hθ, hphase, hstrong⟩ := exists_tensorUnitary hT hd
  exact ⟨_, inferInstance, inferInstance, _, UnitaryProduct.nonempty_pairing
    ⟨θ, hphase, hstrong⟩ τ₁ τ₂ hT hd hθ (e := hf.homeomorph) f.2 fun _ => rfl⟩

end KTheory
