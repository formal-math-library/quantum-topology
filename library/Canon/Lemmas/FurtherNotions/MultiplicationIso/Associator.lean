/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Pentagon
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Square

/-!
# Isomorphisms over the multiplication are associative

For a compact, simply connected group every isomorphism over the multiplication of a twisting is
compatible with the products of three elements: the two isomorphisms that it gives over
`G × G × G` differ by an invariant, strongly continuous family of unitary operators, which
satisfies the pentagon law on four factors.  The obstructions are an equivariant line bundle on
`G × G × G` and a continuous cocycle of degree four with values in the circle.

## Main results

* `FurtherNotions.MultiplicationIso.exists_associator`: the coherent family.
-/

open Set AngleCocycle KTheory
open scoped Topology

noncomputable section

namespace FurtherNotions.MultiplicationIso

variable {G H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}

/-- **The associator of an isomorphism over the multiplication, up to the pentagon law.** -/
theorem exists_natural (μ : MultiplicationIso τ)
    (T : unitary (H →L[ℂ] H) × unitary (H →L[ℂ] H) →* unitary (H →L[ℂ] H))
    (hTf : ∀ p q u v, μ.frame (τ.act p u) (τ.act q v) = τ.act (μ.frame p q) (T (u, v)))
    (hTp : ∀ a b, T (phase a, phase b) = phase (a + b))
    (hTs : ∀ {Y : Type} [TopologicalSpace Y] {u v : Y → unitary (H →L[ℂ] H)} {s : Set Y},
      IsStrongOn u s → IsStrongOn v s → IsStrongOn (fun y => T (u y, v y)) s) :
    ∃ W : P → P → P → unitary (H →L[ℂ] H),
      IsStrongOn (fun x : P × P × P => W x.1 x.2.1 x.2.2) univ ∧
      (∀ p q r, τ.act (μ.frame (μ.frame p q) r) (W p q r) = μ.frame p (μ.frame q r)) ∧
      IsNatural τ.act T W ∧ ∀ (g : G) p q r, W (g • p) (g • q) (g • r) = W p q r := by
  have hcG : CompactSpace (Conjugation G) := inferInstanceAs (CompactSpace G)
  have hscG : SimplyConnectedSpace (Conjugation G) := inferInstanceAs (SimplyConnectedSpace G)
  have hlpG : LocallyPathConnectedSpace (Conjugation G) :=
    inferInstanceAs (LocallyPathConnectedSpace G)
  have : ContinuousSMul G P := ⟨τ.continuous_smul⟩
  have h₂ : SimplyConnectedSpace (Conjugation G × Conjugation G) := SimplyConnectedSpace.prod
  have h₃ : SimplyConnectedSpace (Conjugation G × Conjugation G × Conjugation G) :=
    SimplyConnectedSpace.prod
  have hline : HasTrivialLineBundles (Conjugation G × Conjugation G × Conjugation G) := by
    have : SimplyConnectedSpace (G × G) := SimplyConnectedSpace.prod
    exact (hasTrivialLineBundles_group.prod (HasTrivialLineBundles.prod (Y := G) (V := G)
      hasTrivialLineBundles_group hasTrivialLineBundles_group) :
        HasTrivialLineBundles (G × (G × G)))
  let F := (FrameSpace.ofTwisting τ).prod ((FrameSpace.ofTwisting τ).prod
    (FrameSpace.ofTwisting τ))
  have h11 : T (1, 1) = 1 := by rw [← Prod.one_eq_mk, map_one]
  have hT : ∀ u v u' v', T (u * u', v * v') = T (u, v) * T (u', v') := fun u v u' v' => by
    rw [← map_mul, Prod.mk_mul_mk]
  let L : unitary (H →L[ℂ] H) × unitary (H →L[ℂ] H) × unitary (H →L[ℂ] H) →*
      unitary (H →L[ℂ] H) :=
    { toFun := fun k => T (T (k.1, k.2.1), k.2.2)
      map_one' := by simp only [Prod.fst_one, Prod.snd_one, h11]
      map_mul' := fun k k' => by simp only [Prod.fst_mul, Prod.snd_mul, hT] }
  let R : unitary (H →L[ℂ] H) × unitary (H →L[ℂ] H) × unitary (H →L[ℂ] H) →*
      unitary (H →L[ℂ] H) :=
    { toFun := fun k => T (k.1, T (k.2.1, k.2.2))
      map_one' := by simp only [Prod.fst_one, Prod.snd_one, h11]
      map_mul' := fun k k' => by simp only [Prod.fst_mul, Prod.snd_mul, hT] }
  have hF : F.IsCompatible L R := by
    refine ⟨fun q k h => ?_, fun h => hTs (hTs h.1 h.2.1) h.2.2, fun h => hTs h.1 (hTs h.2.1 h.2.2)⟩
    have hk : ∀ p u, τ.act p u = p → ∃ θ, u = phase θ := fun p u hu => by
      simpa using τ.exists_phase_of_act_eq (hu.trans (τ.act_one p).symm)
    obtain ⟨a, ha⟩ := hk q.1 k.1 (congrArg Prod.fst h)
    obtain ⟨b, hb⟩ := hk q.2.1 k.2.1 (congrArg (fun q => q.2.1) h)
    obtain ⟨c, hc⟩ := hk q.2.2 k.2.2 (congrArg (fun q => q.2.2) h)
    refine ⟨a + b + c, ?_, ?_⟩
    · change T (T (k.1, k.2.1), k.2.2) = _
      rw [ha, hb, hc, hTp, hTp]
    · change T (k.1, T (k.2.1, k.2.2)) = _
      rw [ha, hb, hc, hTp, hTp, add_assoc]
  have hμ : Continuous fun q : P × P => μ.frame q.1 q.2 := μ.continuous_frame
  obtain ⟨W, hW, hWf, hWk, hWg⟩ := F.exists_invariant_intertwiner (G := G) hline
    (fun g q => Prod.ext (τ.proj_smul g q.1) (Prod.ext (τ.proj_smul g q.2.1) (τ.proj_smul g q.2.2)))
    (fun g q k => Prod.ext (τ.smul_act g q.1 k.1)
      (Prod.ext (τ.smul_act g q.2.1 k.2.1) (τ.smul_act g q.2.2 k.2.2)))
    hF τ (f := fun q => μ.frame (μ.frame q.1 q.2.1) q.2.2)
    (f' := fun q => μ.frame q.1 (μ.frame q.2.1 q.2.2))
    (hμ.comp ((hμ.comp (by fun_prop : Continuous fun q : P × P × P => (q.1, q.2.1))).prodMk
      (by fun_prop)))
    (hμ.comp (continuous_fst.prodMk (hμ.comp continuous_snd)))
    (fun q => by
      rw [μ.proj_frame, μ.proj_frame, μ.proj_frame, μ.proj_frame]
      exact mul_assoc (τ.proj q.1).out (τ.proj q.2.1).out (τ.proj q.2.2).out)
    (fun q k => by
      change μ.frame (μ.frame (τ.act q.1 k.1) (τ.act q.2.1 k.2.1)) (τ.act q.2.2 k.2.2) = _
      rw [hTf, hTf]
      rfl)
    (fun q k => by
      change μ.frame (τ.act q.1 k.1) (μ.frame (τ.act q.2.1 k.2.1) (τ.act q.2.2 k.2.2)) = _
      rw [hTf, hTf]
      rfl)
    (fun g q => by
      change μ.frame (μ.frame (g • q.1) (g • q.2.1)) (g • q.2.2) = _
      rw [μ.frame_smul, μ.frame_smul])
    (fun g q => by
      change μ.frame (g • q.1) (μ.frame (g • q.2.1) (g • q.2.2)) = _
      rw [μ.frame_smul, μ.frame_smul])
  refine ⟨fun p q r => W (p, q, r), hW, fun p q r => hWf (p, q, r), fun p q r u v w => ?_,
    fun g p q r => hWg g (p, q, r)⟩
  have h := hWk (p, q, r) (u, v, w)
  change T (T (u, v), w) * W (F.act (p, q, r) (u, v, w)) = _
  rw [h, ← mul_assoc, ← mul_assoc]
  change T (T (u, v), w) * star (T (T (u, v), w)) * _ * _ = _
  rw [Unitary.mul_star_self, one_mul]
  rfl

/-- **The coherent associator of an isomorphism over the multiplication.** -/
theorem exists_associator (μ : MultiplicationIso τ) :
    ∃ W : P → P → P → unitary (H →L[ℂ] H),
      (∀ v, Continuous fun x : P × P × P => (W x.1 x.2.1 x.2.2 : H →L[ℂ] H) v) ∧
      (∀ p q r, τ.act (μ.frame (μ.frame p q) r) (W p q r) = μ.frame p (μ.frame q r)) ∧
      (∀ p q r (u v w : unitary (H →L[ℂ] H)),
        μ.left (μ.left u * μ.right v) * μ.right w *
            (W (τ.act p u) (τ.act q v) (τ.act r w) : H →L[ℂ] H) =
          W p q r * (μ.left u * μ.right (μ.left v * μ.right w))) ∧
      (∀ (g : G) p q r, W (g • p) (g • q) (g • r) = W p q r) ∧
      ∀ p q r s, μ.left (W p q r) * (W p (μ.frame q r) s : H →L[ℂ] H) * μ.right (W q r s) =
        W (μ.frame p q) r s * W p q (μ.frame r s) := by
  obtain ⟨T, hTμ, hTf, hTp, hTs⟩ := exists_square μ
  obtain ⟨W, hW, hWf, hWn, hWg⟩ := exists_natural μ T hTf hTp hTs
  have hμ : Continuous fun q : P × P => μ.frame q.1 q.2 := μ.continuous_frame
  have hex : ∀ p q s t, ∃ θ, T (W p q s, 1) * W p (μ.frame q s) t * T (1, W q s t) =
      phase θ * (W (μ.frame p q) s t * W p q (μ.frame s t)) := fun p q s t => by
    refine τ.exists_phase_of_act_eq (p := μ.frame (μ.frame (μ.frame p q) s) t) ?_
    rw [← τ.act_mul, ← τ.act_mul, ← τ.act_mul, ← hTf, hWf, τ.act_one, hWf, ← hTf, hWf, τ.act_one,
      hWf, hWf]
  choose d hd using hex
  have hdc : Continuous fun q : Unit × P × P × P × P => d q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
    have hWc : ∀ {a b c : Unit × P × P × P × P → P}, Continuous a → Continuous b → Continuous c →
        IsStrongOn (fun y => W (a y) (b y) (c y)) univ := fun ha hb hc =>
      hW.comp (ha.prodMk (hb.prodMk hc)).continuousOn fun _ _ => trivial
    have hμc : ∀ {a b : Unit × P × P × P × P → P}, Continuous a → Continuous b →
        Continuous fun y => μ.frame (a y) (b y) := fun ha hb => hμ.comp (ha.prodMk hb)
    have h₁ : Continuous fun y : Unit × P × P × P × P => y.2.1 := by fun_prop
    have h₂ : Continuous fun y : Unit × P × P × P × P => y.2.2.1 := by fun_prop
    have h₃ : Continuous fun y : Unit × P × P × P × P => y.2.2.2.1 := by fun_prop
    have h₄ : Continuous fun y : Unit × P × P × P × P => y.2.2.2.2 := by fun_prop
    exact continuousOn_univ.1 (continuousOn_phase
      (((hTs (hWc h₁ h₂ h₃) (isStrongOn_const 1 _)).mul (hWc h₁ (hμc h₂ h₃) h₄)).mul
        (hTs (isStrongOn_const 1 _) (hWc h₂ h₃ h₄)))
      ((hWc (hμc h₁ h₂) h₃ h₄).mul (hWc h₁ h₂ (hμc h₃ h₄))) fun y _ => hd _ _ _ _)
  have hdg : ∀ (g : G) p q s t, d (g • p) (g • q) (g • s) (g • t) = d p q s t := fun g p q s t => by
    have h := hd (g • p) (g • q) (g • s) (g • t)
    rw [μ.frame_smul, μ.frame_smul, μ.frame_smul, hWg, hWg, hWg, hWg, hWg, hd] at h
    exact (phase_mul_inj h).symm
  let F := (FrameSpace.ofTwisting τ).prod ((FrameSpace.ofTwisting τ).prod
    ((FrameSpace.ofTwisting τ).prod (FrameSpace.ofTwisting τ)))
  obtain ⟨D, hD, hdD⟩ := F.exists_descent (A := Unit)
    (e := fun _ q => d q.1 q.2.1 q.2.2.1 q.2.2.2) hdc
    fun _ q k => pentagon_act hTf hWn hd q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2.1 k.2.2.1 k.2.2.2
  have hdD' : ∀ p q s t, d p q s t = D () (τ.proj p, τ.proj q, τ.proj s, τ.proj t) :=
    fun p q s t => hdD () (p, q, s, t)
  have hsec : ∀ x : G, ∃ p, τ.proj p = Conjugation.mk x := fun x => by
    obtain ⟨V, -, hx, σ, -, hσ⟩ := τ.exists_section (Conjugation.mk x)
    exact ⟨_, hσ _ hx⟩
  obtain ⟨e, he, hde, heg⟩ := exists_invariant_primitive
    (d := fun a b x y => D () (Conjugation.mk a, Conjugation.mk b, Conjugation.mk x,
      Conjugation.mk y))
    (hD.comp (continuous_const.prodMk (continuous_id : Continuous (id : G × G × G × G → _))))
    (fun a b x y z => by
      obtain ⟨p, hp⟩ := hsec a
      obtain ⟨q, hq⟩ := hsec b
      obtain ⟨s, hs⟩ := hsec x
      obtain ⟨t, ht⟩ := hsec y
      obtain ⟨w, hw⟩ := hsec z
      have h := pentagon_cocycle τ.act_one hWf hWn hTp hd p q s t w
      simp only [hdD', μ.proj_frame, hp, hq, hs, ht, hw] at h
      exact h)
    (fun g a b x y => by
      obtain ⟨p, hp⟩ := hsec a
      obtain ⟨q, hq⟩ := hsec b
      obtain ⟨s, hs⟩ := hsec x
      obtain ⟨t, ht⟩ := hsec y
      have h := hdg g p q s t
      simp only [hdD', τ.proj_smul, hp, hq, hs, ht] at h
      exact h)
  let E : P → P → P → UnitAddCircle := fun p q s => e (τ.proj p).out (τ.proj q).out (τ.proj s).out
  let V : P → P → P → unitary (H →L[ℂ] H) := fun p q s => phase (-E p q s) * W p q s
  have hE : Continuous fun x : P × P × P => E x.1 x.2.1 x.2.2 :=
    he.comp ((τ.continuous_proj.comp continuous_fst).prodMk
      ((τ.continuous_proj.comp continuous_snd.fst).prodMk
        (τ.continuous_proj.comp continuous_snd.snd)))
  have hV : ∀ p q s t, T (V p q s, 1) * V p (μ.frame q s) t * T (1, V q s t) =
      V (μ.frame p q) s t * V p q (μ.frame s t) := fun p q s t => by
    have hl : ∀ θ u, T (phase θ * u, 1) = phase θ * T (u, 1) := fun θ u => by
      have h := hTp θ 0
      rw [phase_zero, add_zero] at h
      calc T (phase θ * u, 1) = T ((phase θ, 1) * (u, 1)) := by rw [Prod.mk_mul_mk, one_mul]
        _ = _ := by rw [map_mul, h]
    have hr : ∀ θ u, T (1, phase θ * u) = phase θ * T (1, u) := fun θ u => by
      have h := hTp 0 θ
      rw [phase_zero, zero_add] at h
      calc T (1, phase θ * u) = T ((1, phase θ) * (1, u)) := by rw [Prod.mk_mul_mk, one_mul]
        _ = _ := by rw [map_mul, h]
    have h := hde (τ.proj p).out (τ.proj q).out (τ.proj s).out (τ.proj t).out
    have hE₁ : E (μ.frame p q) s t =
        e ((τ.proj p).out * (τ.proj q).out) (τ.proj s).out (τ.proj t).out := by
      simp only [E, μ.proj_frame]; rfl
    have hE₂ : E p (μ.frame q s) t =
        e (τ.proj p).out ((τ.proj q).out * (τ.proj s).out) (τ.proj t).out := by
      simp only [E, μ.proj_frame]; rfl
    have hE₃ : E p q (μ.frame s t) =
        e (τ.proj p).out (τ.proj q).out ((τ.proj s).out * (τ.proj t).out) := by
      simp only [E, μ.proj_frame]; rfl
    have h' : d p q s t = E q s t - E (μ.frame p q) s t + E p (μ.frame q s) t -
        E p q (μ.frame s t) + E p q s := by
      rw [hdD', hE₁, hE₂, hE₃]
      exact h
    have hp : ∀ x y (a b : unitary (H →L[ℂ] H)),
        phase x * a * (phase y * b) = phase (x + y) * (a * b) := fun x y a b => by
      rw [mul_assoc, mul_phase_mul, ← mul_assoc, ← phase_add]
    simp only [V]
    rw [hl, hr, hp, hp, hp, hd, ← mul_assoc, ← phase_add, h']
    congr 2
    abel
  refine ⟨V, fun v => continuousOn_univ.1 (hW.phase_mul hE.neg.continuousOn v), fun p q s => ?_,
    fun p q s u v w => ?_, fun g p q s => ?_, fun p q s t => ?_⟩
  · rw [τ.act_phase_mul, hWf]
  · have h := congrArg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H)) (hWn p q s u v w)
    have hE' : E (τ.act p u) (τ.act q v) (τ.act s w) = E p q s := by simp only [E, τ.proj_act]
    simp only [Submonoid.coe_mul, hTμ] at h
    simp only [V, hE', coe_phase_mul, mul_smul_comm, smul_mul_assoc, h]
  · have hE' : E (g • p) (g • q) (g • s) = E p q s := by
      simp only [E, τ.proj_smul]
      exact heg g _ _ _
    simp only [V, hE', hWg]
  · have h := congrArg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H)) (hV p q s t)
    simpa only [Submonoid.coe_mul, hTμ, OneMemClass.coe_one, map_one, mul_one, one_mul] using h

end FurtherNotions.MultiplicationIso
