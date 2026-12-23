/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.Absorbing
import Canon.Lemmas.KTheory.PushForward.ClassPullback
import Canon.Lemmas.KTheory.PushForward.CovariantMorita
import Canon.Lemmas.KTheory.PushForward.Embedding
import Canon.Lemmas.KTheory.PushForward.MiddleExchange
import Canon.Lemmas.KTheory.PushForward.MoritaPullback
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.ConnectionTwisting

/-!
# Isomorphisms of twistings for the multiplication and the identity element

Let a compact, simply connected group act on itself by conjugation.  The exterior square of each
twisting is isomorphic to the pull-back along the multiplication, and the pull-back along the
exponential of a ball of the Lie algebra is trivial.

## Main definitions

* `KTheory.LieBall.ofThomSpace`: the Lie algebra, squeezed into a ball.

## Main results

* `KTheory.KOrientation.nonempty_moritaEquivalence_mul`: the twistings for the multiplication.
* `KTheory.Twisting.nonempty_moritaEquivalence_exp`: twistings are trivial near the identity.
* `KTheory.KOrientation.nonempty_moritaEquivalence_ofEmbedding`: their pull-backs to tubes.
-/

noncomputable section

open Topology Set AngleCocycle
open scoped Matrix.Norms.L2Operator

namespace KTheory

open CompactOperatorBundle FurtherProofs.PushForward ConjugationTwisting

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
  SemigroupAction.toSMul MulAction.toSemigroupAction

section multiplication

variable {G H₂ P₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₂] [MulAction G P₂]

/-- **The exterior square of a twisting** of a group acting on itself by conjugation is isomorphic
to its pull-back along the multiplication. -/
theorem CompactOperatorBundle.Pairing.nonempty_moritaEquivalence_mul
    {τ : Twisting G (Conjugation G)}
    {σ : CompactOperatorBundle G (Conjugation G × Conjugation G) H₂ P₂}
    (μ : Pairing τ.bundle τ.bundle σ ⟨.id _, fun _ _ => rfl⟩) :
    Nonempty (MoritaEquivalence σ (τ.bundle.pullback Conjugation.mulMap)) := by
  have : CompactSpace (Conjugation G) := inferInstanceAs (CompactSpace G)
  have : SecondCountableTopology (Conjugation G) := inferInstanceAs (SecondCountableTopology G)
  have : SimplyConnectedSpace (Conjugation G) := inferInstanceAs (SimplyConnectedSpace G)
  have : LocallyPathConnectedSpace (Conjugation G) := inferInstanceAs (LocallyPathConnectedSpace G)
  have : SimplyConnectedSpace (Conjugation G × Conjugation G) := SimplyConnectedSpace.prod
  have hline : HasTrivialLineBundles (G × (Conjugation G × Conjugation G)) :=
    hasTrivialLineBundles_group.prod (HasTrivialLineBundles.prod (Y := G) (V := G)
      hasTrivialLineBundles_group hasTrivialLineBundles_group)
  have hp : IsHomeomorph (EquivariantMap.fst : EquivariantMap G
      (WithTrivialAction G PUnit.{1} × WithTrivialAction G PUnit.{1}) _).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨K, _, _, _, _, hK, ⟨M, hM, hd⟩, -, -, M', hM', hd'⟩ :=
    exists_absorbing τ.Fibre (fun _ : Unit => τ.Fibre) fun _ => τ.Fibre
  let κ := trivialTwisting G (WithTrivialAction G PUnit.{1}) K
  let q₀ : (trivialProjectiveRep G K).Frames (WithTrivialAction G PUnit.{1}) := (default, Frame.one)
  have hq₀ : ∀ g : G, g • q₀ = q₀ := fun g => smul_trivialTwisting g q₀
  -- multiples with fibre `K`
  obtain ⟨P', _, _, τ', ⟨ν⟩⟩ := exists_pairing_of_tensor τ.bundle κ hM hd EquivariantMap.fst
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨R', _, _, σ', ⟨μ'⟩⟩ := exists_pairing_of_tensor τ' τ' hM' hd'
    (⟨.id _, fun _ _ => rfl⟩ : EquivariantMap G (Conjugation G × Conjugation G) _) IsHomeomorph.id
  obtain ⟨R, _, _, κ₂, ⟨κ'⟩⟩ := exists_pairing_of_tensor κ κ hM' hd' EquivariantMap.fst hp
  have hf : ∀ (X : Type) [TopologicalSpace X] [MulAction G X], IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (X × WithTrivialAction G PUnit.{1}) X).1 := fun _ _ _ =>
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨ν', -⟩ := Pairing.exists_middleExchange (τ₁ := τ.bundle) (τ₂ := τ.bundle) (τ₁' := τ')
    (τ₂' := τ') (g₁ := EquivariantMap.fst) (g₂ := EquivariantMap.fst) (g := EquivariantMap.fst)
    IsHomeomorph.id IsHomeomorph.id (hf _) (hf _) (hf _) (hf _) (fun _ _ _ _ => rfl) μ μ' ν ν κ'
  -- frames and their operators
  obtain ⟨ι, _, U, sc, D₀, hU, hUcov, hsc, hscp, hmove⟩ := exists_frameOperators τ'
  let f : Fin 2 → EquivariantMap G (Conjugation G × Conjugation G) (Conjugation G) :=
    ![EquivariantMap.fst, ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl⟩]
  obtain ⟨k, _, A, π, hA, hAcov, hAU, hβ⟩ := isNullFamily_mul (G := G) hU hUcov D₀.isCocycle₂
    (f 0).1 (f 1).1
  have hA₂ : ∀ i, ∀ x ∈ A i, Conjugation.mulMap.1 x ∈ U (π i 2) := fun i x hx => hAU i hx 2
  obtain ⟨θ, hθ, hθp, hθs⟩ := exists_tensorUnitary μ'.inner_tensor μ'.dense_tensor
  have hl : ∀ p q u v, μ'.frame (τ'.act p u) (τ'.act q v) = σ'.act (μ'.frame p q) (θ (u, v)) :=
    fun p q u v => by
      obtain ⟨w, hw, h⟩ := μ'.exists_frame_act p q u v
      rw [h, show w = θ (u, v) from Subtype.ext (μ'.ext_of_tensor fun x y => by
        rw [hw, mul_apply_eq_comp, hθ, μ'.right_tensor, μ'.left_tensor])]
  let D₁ := D₀.family (J := Fin 2)
    (θ.comp (MonoidHom.prod (Pi.evalMonoidHom _ 0) (Pi.evalMonoidHom _ 1)))
    (fun e u => (hθp _ _ _ _).trans (by rw [Fin.sum_univ_two]; rfl))
    (fun u s h => hθs _ _ s (h 0) (h 1)) f (fun i => ![π i 0, π i 1])
    fun i x hx => Fin.forall_fin_two.2 ⟨hAU i hx 0, hAU i hx 1⟩
  let D₂ := D₀.family (J := Unit) (Pi.evalMonoidHom _ ()) (fun e u => by simp) (fun u s h => h ())
    (fun _ => Conjugation.mulMap) (fun i _ => π i 2) fun i x hx _ => hA₂ i x hx
  choose t ht ht' ht'' using fun i => exists_pullbackSection τ' (Conjugation.mulMap (G := G))
    (hsc i) (hscp i)
  let s : k → Conjugation G × Conjugation G → R' := fun i x =>
    μ'.frame (sc (π i 0) x.1) (sc (π i 1) x.2)
  have hs : ∀ i, ContinuousOn (s i) (A i) := fun i => μ'.continuous_frame.comp_continuousOn
    (((hsc _).comp continuous_fst.continuousOn fun x hx => hAU i hx 0).prodMk
      ((hsc _).comp continuous_snd.continuousOn fun x hx => hAU i hx 1))
  have hs' : ∀ i, ∀ x ∈ A i, σ'.proj (s i x) = x := fun i x hx =>
    (μ'.proj_frame _ _).trans (Prod.ext (hscp _ _ (hAU i hx 0)) (hscp _ _ (hAU i hx 1)))
  have hs'' : ∀ i j g, ∀ x ∈ A i, g • x ∈ A j →
      σ'.act (s j (g • x)) (D₁.move i j g x) = g • s i x := fun i j g x hx hx' =>
    (hl _ _ _ _).symm.trans ((congrArg₂ μ'.frame (hmove _ _ g _ (hAU i hx 0) (hAU j hx' 0))
      (hmove _ _ g _ (hAU i hx 1) (hAU j hx' 1))).trans (μ'.frame_smul g _ _))
  have ht₁ : ∀ i j g, ∀ x ∈ A i, g • x ∈ A j →
      (τ'.pullback Conjugation.mulMap).act (t (π j 2) (g • x)) (D₂.move i j g x) =
        g • t (π i 2) x := fun i j g x hx hx' => by
    refine Subtype.ext (Prod.ext
      ((ht (π j 2) (g • x)).trans (congrArg (g • ·) (ht (π i 2) x).symm)) ?_)
    change τ'.act (t (π j 2) (g • x)).1.2 (D₀.move _ _ g (Conjugation.mulMap.1 x)) =
      g • (t (π i 2) x).1.2
    rw [ht'' _ _ (hA₂ i x hx), ht'' _ _ (hA₂ j _ hx'), Conjugation.mulMap.2]
    exact hmove _ _ g _ (hA₂ i x hx) (Conjugation.mulMap.2 g x ▸ hA₂ j _ hx')
  obtain ⟨Q₀, _, _, σ₀, B₁, _, _, α, μ₁, B₂, _, _, β, μ₂, F, hF⟩ := exists_isBundleMap_of_frames hK
    hline (x₀ := (Conjugation.mk 1, Conjugation.mk 1))
    (fun u => Prod.ext (Conjugation.smul_one_mk u) (Conjugation.smul_one_mk u)) σ'
    (τ'.pullback Conjugation.mulMap) hA hAcov D₁ D₂ (by
      convert hβ using 5 with i j l x
      simp only [D₁, D₂, FrameOperators.family, familyCocycle, Fin.sum_univ_two, Fin.sum_univ_three,
        Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val, one_smul, neg_smul,
        sub_eq_add_neg]
      rfl) hs hs' hs'' (t := fun i x => t (π i 2) x)
    (fun i => (ht' _).mono (hA₂ i)) (fun i x hx => ht _ _) ht₁
  exact nonempty_moritaEquivalence_of_multiples (q₁ := κ'.frame q₀ q₀)
    (fun g => (κ'.frame_smul g q₀ q₀).symm.trans (congrArg₂ κ'.frame (hq₀ g) (hq₀ g))) hq₀ ν'
    (ν.comap Conjugation.mulMap) μ₁ μ₂ hF hM' hd'

/-- **The twistings for the push-forward along the multiplication**: the exterior square of a
twisting is isomorphic to the pull-back of the twisting on a tube over the multiplication. -/
theorem KOrientation.nonempty_moritaEquivalence_mul {τ : Twisting G (Conjugation G)}
    {σ : CompactOperatorBundle G (Conjugation G × Conjugation G) H₂ P₂}
    (μ : Pairing τ.bundle τ.bundle σ ⟨.id _, fun _ _ => rfl⟩) {a b : ℕ}
    (O : KOrientation (Conjugation.mulMap (G := G)) a b)
    (h : ∀ v, O.tubeToBase.1 v = Conjugation.mulMap.1 ((O.normal.toBase a).1 v)) :
    Nonempty (MoritaEquivalence (σ.pullback (O.normal.toBase a))
      (τ.bundle.pullback O.tubeToBase)) := by
  obtain ⟨e⟩ := μ.nonempty_moritaEquivalence_mul
  exact ⟨e.pullbackAlong (f := O.normal.toBase a) (σ.isBundleMap_pullback _)
    ((τ.bundle.isBundleMap_pullback O.tubeToBase).lift _ _ fun v => (h v).symm)⟩

end multiplication

section embedding

variable {G V W X Y Z H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [MulAction G W]
  [ContinuousSMul G W] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {q : V → ℝ} {r : W → ℝ}
  (S : SpinorModule G V q) (T : SpinorModule G W r) {f : EquivariantMap G X Y} {a b : ℕ}
  {τ : CompactOperatorBundle G Y H P}

/-- **A twisting is trivial on a tube** that is mapped to the base through a space on which it is
trivial. -/
theorem KOrientation.nonempty_moritaEquivalence_of_trivial (O : KOrientation f a b)
    {e : EquivariantMap G Z Y} (θ : MoritaEquivalence (trivialTwisting G Z ℂ) (τ.pullback e))
    (k : EquivariantMap G (Suspended G O.normal.Total a) Z)
    (h : ∀ v, O.tubeToBase.1 v = e.1 (k.1 v)) :
    Nonempty (MoritaEquivalence ((trivialTwisting G X ℂ).pullback (O.normal.toBase a))
      (τ.pullback O.tubeToBase)) := by
  let F : (trivialTwisting G X ℂ).PullbackFrames (O.normal.toBase a) →
      (trivialProjectiveRep G ℂ).Frames Z := fun p => (k.1 p.1.1, p.1.2.2)
  have hF : IsBundleMap ((trivialTwisting G X ℂ).pullback (O.normal.toBase a))
      (trivialTwisting G Z ℂ) k.1 F :=
    { continuous_map := (k.1.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
      proj_map := fun _ => rfl
      map_act := fun _ _ => rfl
      map_smul := fun g p => by
        have h₁ : (g • p.1.2).2 = p.1.2.2 := (congrArg Prod.snd (smul_trivialTwisting g p.1.2) :)
        have h₂ : F (g • p) = (k.1 (g • p.1.1), (g • p.1.2).2) := rfl
        rw [h₂, h₁, k.2]
        exact (smul_trivialTwisting g (F p)).symm }
  exact ⟨θ.pullbackAlong hF ((τ.isBundleMap_pullback O.tubeToBase).lift _ _ fun v => (h v).symm)⟩

/-- **A twisting is trivial on a tube** that its fibre maps to the base through a space on which the
twisting is trivial. -/
theorem KOrientation.nonempty_moritaEquivalence_ofEmbedding
    {j : EquivariantMap G (Suspended G X a × V) (Suspended G Y b × W)} (hj : IsOpenEmbedding j.1)
    (h₀ : ∀ x t, (j.1 ((x, t), 0)).1.1 = f.1 x) {e : EquivariantMap G Z Y}
    (θ : MoritaEquivalence (trivialTwisting G Z ℂ) (τ.pullback e)) (k : EquivariantMap G V Z)
    (h : ∀ w, (j.1 w).1.1 = e.1 (k.1 w.2)) :
    Nonempty (MoritaEquivalence
      ((trivialTwisting G X ℂ).pullback ((ofEmbedding S T j hj h₀).normal.toBase a))
      (τ.pullback (ofEmbedding S T j hj h₀).tubeToBase)) :=
  (ofEmbedding S T j hj h₀).nonempty_moritaEquivalence_of_trivial θ
    ⟨⟨fun v => k.1 ((splitTotal X S a).1 v).2,
      k.1.continuous.comp (splitTotal X S a).1.continuous.snd⟩, fun g _ => k.2 g _⟩ fun _ => h _

end embedding

section identity

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]

/-- **Twistings near the identity element are trivial.** -/
theorem Twisting.nonempty_moritaEquivalence_exp (τ : Twisting G (Conjugation G)) {δ : ℝ}
    (hδ : 0 ≤ δ) : Nonempty (MoritaEquivalence (trivialTwisting G (LieBall G δ) ℂ)
      (τ.bundle.pullback (LieBall.exp G δ))) := by
  have : CompactSpace (Conjugation G) := inferInstanceAs (CompactSpace G)
  have : SecondCountableTopology (Conjugation G) := inferInstanceAs (SecondCountableTopology G)
  have : ContractibleSpace (LieBall G δ) :=
    (convex_closedBall (0 : lieSubmodule G) δ).contractibleSpace ⟨0, Metric.mem_closedBall_self hδ⟩
  have hline : HasTrivialLineBundles (G × LieBall G δ) := hasTrivialLineBundles_group.prod
    (hasTrivialLineBundles_of_convex (convex_closedBall _ _) (isCompact_closedBall _ _))
  have hf : ∀ (X : Type) [TopologicalSpace X] [MulAction G X], IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (X × WithTrivialAction G PUnit.{1}) X).1 := fun _ _ _ =>
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨K, _, _, _, _, hK, ⟨M, hM, hd⟩, hT, -, M', hM', hd'⟩ :=
    exists_absorbing τ.Fibre (fun _ : Unit => ℂ) fun _ => ℂ
  obtain ⟨T, hT, hdT⟩ := hT ()
  let κ := trivialTwisting G (WithTrivialAction G PUnit.{1}) K
  let q₀ : (trivialProjectiveRep G K).Frames (WithTrivialAction G PUnit.{1}) := (default, Frame.one)
  have hq₀ : ∀ g : G, g • q₀ = q₀ := fun g => smul_trivialTwisting g q₀
  obtain ⟨P', _, _, τ', ⟨ν⟩⟩ := exists_pairing_of_tensor τ.bundle κ hM hd EquivariantMap.fst (hf _)
  obtain ⟨R', _, _, σ', ⟨ν'⟩⟩ := exists_pairing_of_tensor (trivialTwisting G (LieBall G δ) ℂ) κ hT
    hdT EquivariantMap.fst (hf _)
  obtain ⟨ι, _, U, sc, D₀, hU, hUcov, hsc, hscp, hmove⟩ := exists_frameOperators τ'
  obtain ⟨k, _, A, π, hA, hAcov, hAU, hβ⟩ := isNullFamily_of_forall_hom (G := G) (L := Unit) hU
    hUcov D₀.isCocycle₂ (F := fun _ => (LieBall.exp G δ).1) (n := fun _ => -1) fun A _ Φ hΦ =>
      (Fintype.prod_unique _).trans ((congrArg (· ^ (-1 : ℤ)) ((hΦ _ _
        (LieBall.homotopic_exp (G := G) (δ := δ))).trans (map_one Φ))).trans (one_zpow _))
  have hA₂ : ∀ i, ∀ x ∈ A i, (LieBall.exp G δ).1 x ∈ U (π i ()) := fun i x hx => hAU i hx ()
  let D₁ : FrameOperators G K A := D₀.family (J := Empty) 1 (fun e u => by simp)
    (fun _ s _ => isStrongOn_const 1 s) (fun j => j.elim) (fun _ j => j.elim)
    fun _ _ _ j => j.elim
  let D₂ := D₀.family (J := Unit) (Pi.evalMonoidHom _ ()) (fun e u => by simp) (fun u s h => h ())
    (fun _ => LieBall.exp G δ) (fun i _ => π i ()) fun i x hx _ => hA₂ i x hx
  choose t ht ht' ht'' using fun i => exists_pullbackSection τ' (LieBall.exp G δ)
    (hsc i) (hscp i)
  let s : k → LieBall G δ → R' := fun i x => ν'.frame (x, Frame.one) q₀
  have hs : ∀ i, ContinuousOn (s i) (A i) := fun i => (ν'.continuous_frame.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const)).continuousOn
  have hs' : ∀ i, ∀ x ∈ A i, σ'.proj (s i x) = x := fun i x hx => ν'.proj_frame _ _
  have hs'' : ∀ i j g, ∀ x ∈ A i, g • x ∈ A j →
      σ'.act (s j (g • x)) (D₁.move i j g x) = g • s i x := fun i j g x hx hx' =>
    (σ'.act_one _).trans ((congrArg₂ ν'.frame (smul_trivialTwisting g (x, Frame.one)).symm
      (hq₀ g).symm).trans (ν'.frame_smul g _ _))
  have ht₁ : ∀ i j g, ∀ x ∈ A i, g • x ∈ A j →
      (τ'.pullback (LieBall.exp G δ)).act (t (π j ()) (g • x)) (D₂.move i j g x) =
        g • t (π i ()) x := fun i j g x hx hx' => by
    refine Subtype.ext (Prod.ext
      ((ht (π j ()) (g • x)).trans (congrArg (g • ·) (ht (π i ()) x).symm)) ?_)
    change τ'.act (t (π j ()) (g • x)).1.2 (D₀.move _ _ g ((LieBall.exp G δ).1 x)) =
      g • (t (π i ()) x).1.2
    rw [ht'' _ _ (hA₂ i x hx), ht'' _ _ (hA₂ j _ hx'), (LieBall.exp G δ).2]
    exact hmove _ _ g _ (hA₂ i x hx) ((LieBall.exp G δ).2 g x ▸ hA₂ j _ hx')
  obtain ⟨Q₀, _, _, σ₀, B₁, _, _, α, μ₁, B₂, _, _, β, μ₂, F, hF⟩ := exists_isBundleMap_of_frames hK
    hline (x₀ := LieBall.centre hδ) (LieBall.smul_centre hδ) σ' (τ'.pullback (LieBall.exp G δ)) hA
    hAcov D₁ D₂ (by
      convert hβ using 5 with i j l x
      simp only [D₁, D₂, FrameOperators.family, familyCocycle, Finset.univ_eq_empty,
        Finset.sum_empty, zero_sub, neg_smul, one_smul, Finset.sum_neg_distrib]
      rfl) hs hs' hs'' (t := fun i x => t (π i ()) x)
    (fun i => (ht' _).mono (hA₂ i)) (fun i x hx => ht _ _) ht₁
  exact nonempty_moritaEquivalence_of_multiples hq₀ hq₀ ν' (ν.comap (LieBall.exp G δ)) μ₁ μ₂ hF hM'
    hd'

variable (G) in
omit [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] in
/-- The Lie algebra times `ℝ^d`, squeezed into a ball of the Lie algebra. -/
def LieBall.ofThomSpace (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    EquivariantMap G (ThomSpace G d) (LieBall G ε) :=
  have h : Continuous fun v : ThomSpace G d => liePoint v.1 := continuous_fst
  ⟨⟨fun v => ⟨squeeze ε (liePoint v.1), mem_closedBall_zero_iff.2 (norm_squeeze_lt hε _).le⟩,
    Continuous.subtype_mk (continuous_squeeze.comp h) _⟩,
    fun u v => Subtype.ext (congrArg liePoint (adjointPoint_squeeze_smul ε u v.1))⟩

end identity

end KTheory
