/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.MonodromySplitting
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Changing the fibre of a twisting

A homomorphism of unitary groups that fixes phases, with a unitary representation of the acting
group that commutes with it, changes a twisting with fibre `H` into one with fibre `H'`, as
tensoring with a representation does.  Its frames are pairs of a frame and a frame of `H'`,
modulo the homomorphism.  Monodromies are kept.

## Main results

* `KTheory.FibreChange.twisting`: the changed twisting.
* `KTheory.FibreChange.hasLoopMonodromy`: it has the same monodromies.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace KTheory

/-- Composition of conjugations of a frame. -/
theorem Frame.conj_conj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ψ : Frame H) (v w : unitary (H →L[ℂ] H)) :
    (ψ.conj v).conj w = ψ.conj (w * v) :=
  Subtype.ext (funext fun T => by simp [Frame.conj_apply, mul_assoc])

/-- The data of a change of fibre from `H` to `H'`: a homomorphism of unitary groups that fixes
phases and preserves strong continuity, and a strongly continuous representation of the group
commuting with it. -/
structure FibreChange (G H H' : Type) [Group G] [TopologicalSpace G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] where
  /-- The map of unitary groups. -/
  inner : unitary (H →L[ℂ] H) →* unitary (H' →L[ℂ] H')
  /-- The representation. -/
  outer : G →* unitary (H' →L[ℂ] H')
  /-- Phases go to phases. -/
  map_phase : ∀ θ, inner (phase θ) = phase θ
  /-- Strong continuity is kept. -/
  map_strong : ∀ {Y : Type} [TopologicalSpace Y] {u : Y → unitary (H →L[ℂ] H)} {s : Set Y},
    IsStrongOn u s → IsStrongOn (fun y => inner (u y)) s
  /-- The representation is strongly continuous. -/
  strong_outer : IsStrongOn outer univ
  /-- The two commute. -/
  commute : ∀ u g, inner u * outer g = outer g * inner u

namespace FibreChange

variable {G X H H' P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [TopologicalSpace P] [MulAction G P]
  (D : FibreChange G H H') (τ : CompactOperatorBundle G X H P)

omit [Nontrivial H] in
/-- Operators that differ by a phase act alike through the change of fibre. -/
theorem conj_inner_eq (ψ : Frame H') {u w : unitary (H →L[ℂ] H)} {θ : UnitAddCircle}
    (h : u = phase θ * w) : ψ.conj (D.inner u) = ψ.conj (D.inner w) := by
  rw [h, map_mul, D.map_phase, Frame.conj_phase_mul]

/-- Pairs are identified along the homomorphism. -/
def setoid : Setoid (P × Frame H') where
  r q r := ∃ u, r.1 = τ.act q.1 u ∧ q.2 = r.2.conj (D.inner u)
  iseqv :=
    { refl := fun q => ⟨1, (τ.act_one _).symm, by
        rw [map_one]
        exact Subtype.ext (funext fun T => by simp [Frame.conj_apply])⟩
      symm := fun {q r} ⟨u, h₁, h₂⟩ => ⟨star u, by
          rw [h₁, τ.act_mul, Unitary.mul_star_self, τ.act_one], by
          rw [h₂, Frame.conj_conj, ← map_mul, Unitary.star_mul_self, map_one]
          exact Subtype.ext (funext fun T => by simp [Frame.conj_apply])⟩
      trans := fun {p q r} ⟨u, h₁, h₂⟩ ⟨v, h₃, h₄⟩ => ⟨u * v, by rw [h₃, h₁, τ.act_mul], by
          rw [h₂, h₄, Frame.conj_conj, ← map_mul]⟩ }

/-- The frames of the changed twisting. -/
def Frames : Type :=
  Quotient (D.setoid τ)

instance : TopologicalSpace (D.Frames τ) :=
  inferInstanceAs (TopologicalSpace (Quotient (D.setoid τ)))

/-- The frame of a frame and a frame of the new fibre. -/
def pair (p : P) (ψ : Frame H') : D.Frames τ :=
  Quotient.mk (D.setoid τ) (p, ψ)

/-- Moving the old frame moves the new one by the homomorphism. -/
theorem pair_act (p : P) (u : unitary (H →L[ℂ] H)) (ψ : Frame H') :
    D.pair τ (τ.act p u) ψ = D.pair τ p (ψ.conj (D.inner u)) :=
  (Quotient.sound (s := D.setoid τ) ⟨u, rfl, rfl⟩).symm

/-- Every frame comes from a pair. -/
theorem exists_pair_eq (q : D.Frames τ) : ∃ p ψ, D.pair τ p ψ = q :=
  Quotient.inductionOn (s := D.setoid τ) q fun r => ⟨r.1, r.2, rfl⟩

/-- The pairs map onto the frames openly. -/
theorem isOpenQuotientMap_pair : IsOpenQuotientMap fun r : P × Frame H' => D.pair τ r.1 r.2 := by
  refine ⟨fun q => ?_, continuous_quotient_mk', fun O hO => ?_⟩
  · obtain ⟨p, ψ, h⟩ := D.exists_pair_eq τ q
    exact ⟨(p, ψ), h⟩
  · refine isOpen_coinduced.2 ?_
    have h : (fun r : P × Frame H' => D.pair τ r.1 r.2) ⁻¹'
        ((fun r : P × Frame H' => D.pair τ r.1 r.2) '' O) =
        ⋃ u, (fun r : P × Frame H' => (τ.act r.1 u, r.2.conj (D.inner (star u)))) ⁻¹' O := by
      ext ⟨p, ψ⟩
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨⟨p', ψ'⟩, hO', he⟩
        obtain ⟨u, h₁, h₂⟩ := Quotient.exact (s := D.setoid τ) he.symm
        refine ⟨u, ?_⟩
        dsimp only at h₁ h₂ ⊢
        rw [← h₁, h₂, Frame.conj_conj, ← map_mul, Unitary.star_mul_self, map_one,
          show ψ'.conj 1 = ψ' from Subtype.ext (funext fun T => by simp [Frame.conj_apply])]
        exact hO'
      · rintro ⟨u, hu⟩
        refine ⟨_, hu, ?_⟩
        rw [D.pair_act, Frame.conj_conj, ← map_mul, Unitary.mul_star_self, map_one,
          show ψ.conj 1 = ψ from Subtype.ext (funext fun T => by simp [Frame.conj_apply])]
    change IsOpen ((fun r : P × Frame H' => D.pair τ r.1 r.2) ⁻¹'
      ((fun r : P × Frame H' => D.pair τ r.1 r.2) '' O))
    rw [h]
    exact isOpen_iUnion fun u => hO.preimage (((τ.continuous_act).comp
      (continuous_fst.prodMk continuous_const)).prodMk
        ((Frame.continuous_conj _).comp continuous_snd))

instance : MulAction G (D.Frames τ) where
  smul g := Quotient.map (sa := D.setoid τ) (sb := D.setoid τ)
    (fun r => (g • r.1, r.2.conj (D.outer g))) fun q r ⟨u, h₁, h₂⟩ =>
      ⟨u, by rw [h₁, τ.smul_act], by
        dsimp only
        rw [h₂, Frame.conj_conj, Frame.conj_conj, D.commute]⟩
  one_smul q := by
    obtain ⟨p, ψ, rfl⟩ := D.exists_pair_eq τ q
    change D.pair τ ((1 : G) • p) (ψ.conj (D.outer 1)) = D.pair τ p ψ
    rw [one_smul, map_one,
      show ψ.conj 1 = ψ from Subtype.ext (funext fun T => by simp [Frame.conj_apply])]
  mul_smul g h q := by
    obtain ⟨p, ψ, rfl⟩ := D.exists_pair_eq τ q
    change D.pair τ ((g * h) • p) (ψ.conj (D.outer (g * h))) =
      D.pair τ (g • h • p) ((ψ.conj (D.outer h)).conj (D.outer g))
    rw [mul_smul, map_mul, Frame.conj_conj]

/-- The action on the frames. -/
theorem smul_pair (g : G) (p : P) (ψ : Frame H') :
    g • D.pair τ p ψ = D.pair τ (g • p) (ψ.conj (D.outer g)) := rfl

variable [Nontrivial H']

/-- The changed twisting. -/
def twisting : CompactOperatorBundle G X H' (D.Frames τ) where
  proj := Quotient.lift (s := D.setoid τ) (fun r => τ.proj r.1) fun q r ⟨u, h₁, _⟩ => by
    rw [h₁, τ.proj_act]
  continuous_proj := continuous_quot_lift _ (τ.continuous_proj.comp continuous_fst)
  act q v := Quotient.map (sa := D.setoid τ) (sb := D.setoid τ) (fun r => (r.1, r.2.act v))
    (fun q r ⟨u, h₁, h₂⟩ => ⟨u, h₁, by
      dsimp only
      rw [h₂]
      exact Subtype.ext (funext fun T => rfl)⟩) q
  act_one q := by
    obtain ⟨p, ψ, rfl⟩ := D.exists_pair_eq τ q
    exact congrArg (D.pair τ p) (Frame.act_one ψ)
  act_mul q u v := by
    obtain ⟨p, ψ, rfl⟩ := D.exists_pair_eq τ q
    exact congrArg (D.pair τ p) (Frame.act_mul ψ u v)
  proj_act q v := by
    obtain ⟨p, ψ, rfl⟩ := D.exists_pair_eq τ q
    rfl
  exists_trivialization x := by
    classical
    obtain ⟨U, hU, hx, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization x
    choose w hw using fun p : τ.proj ⁻¹' U => Frame.exists_act_eq Frame.one (φ p).2
    let F₀ : P × Frame H' → Frame H' := fun r =>
      if h : τ.proj r.1 ∈ U then r.2.conj (D.inner (w ⟨r.1, h⟩)) else Frame.one
    have hF₀ : ∀ q r, (D.setoid τ) q r → F₀ q = F₀ r := by
      rintro ⟨p, ψ⟩ ⟨p', ψ'⟩ ⟨u, h₁, h₂⟩
      dsimp only at h₁ h₂
      subst h₁ h₂
      by_cases h : τ.proj p ∈ U
      · have h' : τ.proj (τ.act p u) ∈ U := by rwa [τ.proj_act]
        obtain ⟨θ, hθ⟩ := Frame.exists_phase_of_act_eq (ψ := (Frame.one : Frame H))
          (u := w ⟨τ.act p u, h'⟩) (w := w ⟨p, h⟩ * u)
          (by rw [hw, hφ₂ ⟨p, h⟩ u h', ← Frame.act_mul, hw])
        simp only [F₀, dif_pos h, dif_pos h']
        rw [D.conj_inner_eq ψ' hθ, Frame.conj_conj, map_mul]
      · have h' : τ.proj (τ.act p u) ∉ U := by rwa [τ.proj_act]
        simp only [F₀, dif_neg h, dif_neg h']
    let pr : D.Frames τ → X := Quotient.lift (s := D.setoid τ) (fun r => τ.proj r.1)
      fun q r ⟨u, h₁, _⟩ => by
        rw [h₁, τ.proj_act]
    let F : D.Frames τ → Frame H' := Quotient.lift (s := D.setoid τ) F₀ hF₀
    have hprc : Continuous pr := continuous_quot_lift _ (τ.continuous_proj.comp continuous_fst)
    have hFc : ∀ q, pr q ∈ U → ContinuousAt F q := fun q hq => by
      obtain ⟨p, ψ, rfl⟩ := D.exists_pair_eq τ q
      refine ((D.isOpenQuotientMap_pair τ).continuousAt_comp_iff (x := (p, ψ))).1 ?_
      obtain ⟨O, hO, hpO, -, v, hv, hv'⟩ := Frame.exists_lift_near (H := H)
        (f := fun p : τ.proj ⁻¹' U => (φ p).2) (x₀ := ⟨p, hq⟩) isOpen_univ
        (continuous_snd.comp φ.continuous).continuousOn trivial
      let N : Set (P × Frame H') := (Subtype.val '' O) ×ˢ univ
      have hN : IsOpen N :=
        (((hU.preimage τ.continuous_proj).isOpenMap_subtype_val) O hO).prod isOpen_univ
      refine ContinuousOn.continuousAt ?_ (hN.mem_nhds ⟨⟨_, hpO, rfl⟩, trivial⟩)
      rw [continuousOn_iff_continuous_domRestrict]
      have hm : ∀ r : N, τ.proj r.1.1 ∈ U := fun r => by
        obtain ⟨z, -, hz⟩ := r.2.1
        rw [← hz]
        exact z.2
      have hmO : ∀ r : N, (⟨r.1.1, hm r⟩ : τ.proj ⁻¹' U) ∈ O := fun r => by
        obtain ⟨z, hzO, hz⟩ := r.2.1
        rwa [show (⟨r.1.1, hm r⟩ : τ.proj ⁻¹' U) = z from Subtype.ext hz.symm]
      have hc := Frame.continuous_conj_of_strong
        (U := fun z : O => D.inner (v z)) fun y => ((D.map_strong hv).star y).comp_continuous
          continuous_subtype_val fun z => z.2
      refine (hc.comp (f := fun r : N => ((⟨⟨r.1.1, hm r⟩, hmO r⟩ : O), r.1.2))
        ((((continuous_fst.comp continuous_subtype_val).subtype_mk _).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val))).congr fun r => ?_
      obtain ⟨θ, hθ⟩ := Frame.exists_phase_of_act_eq (ψ := (Frame.one : Frame H))
        (u := v ⟨r.1.1, hm r⟩) (w := w ⟨r.1.1, hm r⟩) (by rw [hv' _ (hmO r), hw])
      change r.1.2.conj (D.inner (v ⟨r.1.1, hm r⟩)) = F₀ r.1
      simp only [F₀, dif_pos (hm r)]
      exact D.conj_inner_eq _ hθ
    let back : U × Frame H' → D.Frames τ := fun z => D.pair τ (φ.symm (z.1, Frame.one)).1 z.2
    have hback : ∀ z, pr (back z) ∈ U ∧ pr (back z) = z.1 := fun z => by
      have h : τ.proj (φ.symm (z.1, Frame.one)).1 = z.1 := by
        rw [← hφ₁, φ.apply_symm_apply]
      exact ⟨(φ.symm (z.1, Frame.one)).2, h⟩
    have hFb : ∀ z, F (back z) = z.2 := fun z => by
      have h : τ.proj (φ.symm (z.1, Frame.one)).1 ∈ U := (φ.symm (z.1, Frame.one)).2
      obtain ⟨θ, hθ⟩ := Frame.exists_phase_of_act_eq (ψ := (Frame.one : Frame H))
        (u := w (φ.symm (z.1, Frame.one))) (w := 1)
        (by rw [hw, φ.apply_symm_apply, Frame.act_one])
      change F₀ _ = z.2
      simp only [F₀, dif_pos h]
      rw [D.conj_inner_eq _ hθ, map_one]
      exact Subtype.ext (funext fun T => by simp [Frame.conj_apply])
    refine ⟨U, hU, hx,
      { toFun := fun q => (⟨pr q.1, q.2⟩, F q.1)
        invFun := fun z => ⟨back z, (hback z).1⟩
        left_inv := fun q => ?_
        right_inv := fun z => Prod.ext (Subtype.ext (hback z).2) (hFb z)
        continuous_toFun := ((hprc.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_iff_continuousAt.2 fun q => (hFc q.1 q.2).comp
            continuous_subtype_val.continuousAt)
        continuous_invFun := Continuous.subtype_mk (continuous_quotient_mk'.comp
          ((continuous_subtype_val.comp (φ.symm.continuous.comp
            (continuous_fst.prodMk continuous_const))).prodMk continuous_snd)) _ },
      fun q => rfl, fun q v h => ?_⟩
    · obtain ⟨q, hq⟩ := q
      obtain ⟨p, ψ, rfl⟩ := D.exists_pair_eq τ q
      refine Subtype.ext ?_
      change D.pair τ (φ.symm (⟨τ.proj p, hq⟩, Frame.one)).1 (F₀ (p, ψ)) = D.pair τ p ψ
      simp only [F₀, dif_pos (show τ.proj p ∈ U from hq)]
      rw [← D.pair_act]
      congr 1
      set z := φ.symm ((⟨τ.proj p, hq⟩ : U), Frame.one)
      have hm : τ.proj z.1 = τ.proj p := by rw [← hφ₁, φ.apply_symm_apply]
      have hmz : τ.act z.1 (w ⟨p, hq⟩) ∈ τ.proj ⁻¹' U := by
        rw [mem_preimage, τ.proj_act, hm]
        exact hq
      refine congrArg Subtype.val (φ.injective (a₁ := ⟨_, hmz⟩) (a₂ := ⟨p, hq⟩)
        (Prod.ext (Subtype.ext (by rw [hφ₁, hφ₁, τ.proj_act, hm])) ?_))
      rw [hφ₂ z _ hmz, φ.apply_symm_apply, hw]
    · obtain ⟨q, hq⟩ := q
      obtain ⟨p, ψ, rfl⟩ := D.exists_pair_eq τ q
      change F₀ (p, ψ.act v) = (F₀ (p, ψ)).act v
      simp only [F₀, dif_pos (show τ.proj p ∈ U from hq)]
      exact Subtype.ext (funext fun T => rfl)
  proj_smul g q := by
    obtain ⟨p, ψ, rfl⟩ := D.exists_pair_eq τ q
    exact τ.proj_smul g p
  smul_act g q v := by
    obtain ⟨p, ψ, rfl⟩ := D.exists_pair_eq τ q
    exact congrArg (D.pair τ (g • p)) (Subtype.ext (funext fun T => rfl))
  continuous_smul := by
    refine ((IsOpenQuotientMap.id.prodMap (D.isOpenQuotientMap_pair τ)).continuous_comp_iff).1 ?_
    have hc := Frame.continuous_conj_of_strong (U := D.outer) fun v =>
      continuousOn_univ.1 (D.strong_outer.star v)
    exact continuous_quotient_mk'.comp ((τ.continuous_smul.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (hc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

/-- The projection of pairs in the changed twisting. -/
theorem proj_pair (p : P) (ψ : Frame H') : (D.twisting τ).proj (D.pair τ p ψ) = τ.proj p := rfl

/-- The frame of an old frame. -/
def base (p : P) : D.Frames τ :=
  D.pair τ p Frame.one

/-- Moving an old frame moves its new frame by the homomorphism. -/
theorem base_act (p : P) (u : unitary (H →L[ℂ] H)) :
    D.base τ (τ.act p u) = (D.twisting τ).act (D.base τ p) (D.inner u) := by
  rw [base, pair_act, Frame.one_conj]
  rfl

/-- The group moves an old frame and its new frame by the representation. -/
theorem smul_base (g : G) (p : P) :
    g • D.base τ p = (D.twisting τ).act (D.base τ (g • p)) (D.outer g) := by
  rw [base, smul_pair, Frame.one_conj]
  rfl

/-- **The change of fibre keeps the monodromies.** -/
theorem hasLoopMonodromy {ι : Type} [Fintype ι] {a : (ι → ℝ) → G} {γ : ℝ → X} {ℓ : ι → ℝ}
    (ha : Continuous a) (hadd : ∀ y y', a (y + y') = a y * a y')
    (hint : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1) (h : τ.HasLoopMonodromy a γ ℓ) :
    (D.twisting τ).HasLoopMonodromy a γ ℓ := by
  obtain ⟨hγ, ⟨S⟩, hS⟩ := h
  obtain ⟨w, hw⟩ := τ.exists_act_eq (S.frame 0) (S.frame 1)
    (by rw [S.proj_frame 0 (by simp), S.proj_frame 1 (by simp), hγ])
  have hA : IsStrongOn (fun q : ℝ × (ι → ℝ) => D.outer (a q.2)) (Icc 0 1 ×ˢ univ) :=
    D.strong_outer.comp (ha.comp continuous_snd).continuousOn fun _ _ => trivial
  let S' : CompactOperatorBundle.LoopSplitting (D.twisting τ) a γ :=
    { frame := fun s => D.base τ (S.frame s)
      continuous_frame := (continuous_quotient_mk'.comp
        (continuous_id.prodMk (continuous_const (y := (Frame.one : Frame H'))))).comp_continuousOn
          S.continuous_frame
      proj_frame := fun s hs => S.proj_frame s hs
      rep := fun s y => D.inner (S.rep s y) * D.outer (a y)
      continuous_rep := (D.map_strong
        (u := fun q : ℝ × (ι → ℝ) => S.rep q.1 q.2) S.continuous_rep).mul hA
      rep_add := fun s hs y y' => by
        rw [S.rep_add s hs, map_mul, hadd, map_mul]
        simp only [mul_assoc]
        rw [← mul_assoc (D.inner (S.rep s y')), D.commute, mul_assoc]
      rep_int := fun s hs m => by rw [S.rep_int s hs, hint, map_one, map_one, one_mul]
      smul_frame := fun s hs y => by
        rw [smul_base, S.smul_frame s hs, base_act, (D.twisting τ).act_mul] }
  refine CompactOperatorBundle.hasLoopMonodromy_of_splitting _ hγ S' (D.inner w) ?_ fun y => ?_
  · change D.base τ (S.frame 1) = (D.twisting τ).act (D.base τ (S.frame 0)) (D.inner w)
    rw [← hw, base_act]
  · have hu : w * S.rep 1 y =
        phase ((∑ i, ℓ i * y i : ℝ) : UnitAddCircle) * (S.rep 0 y * w) := by
      refine Subtype.ext ?_
      rw [coe_phase_mul, Submonoid.coe_mul, Submonoid.coe_mul, AddCircle.toCircle_apply_mk,
        div_one]
      exact hS S w hw.symm y
    change D.inner w * (D.inner (S.rep 1 y) * D.outer (a y)) =
      phase _ * (D.inner (S.rep 0 y) * D.outer (a y) * D.inner w)
    rw [← mul_assoc, ← map_mul, hu, map_mul, map_mul, D.map_phase]
    simp only [mul_assoc, D.commute]
    rw [← mul_assoc (D.inner (S.rep 0 y)), D.commute, mul_assoc]

end FibreChange

end KTheory
