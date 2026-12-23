/-
The code of a bordered diagram is unique.
-/
import Canon.Lemmas.BorderedFloer.ClosedDiagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.CodeTransport
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Rigidity
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Canon.Lemmas.Manifold3.HandlebodySurface

/-!
# Codes of one bordered diagram

Two codes of one diagram differ in the numbering of the crossings and by half turns of the charts
at the crossings other than the extra point, where the labels of the four corners are fixed.  So
the arcs, the corners in the region of the base point and the structure matrix are determined by
the diagram.

## Main results

* `FurtherTheory.BorderedCode.exists_equiv_cornerSet`: the codes correspond, and the
  corresponding corners meet.
* `FurtherTheory.BorderedCode.exists_equiv_of_isBorderedCode`: the correspondence.
* `FurtherTheory.BorderedCode.exists_equiv_typeDMatrix`: the structure matrices agree.
-/

open Set Topology Function HeegaardFloer BorderedFloer
open FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Stabilised
open BorderedFloer.CodeGluing (mem_iff_of_mem_cornerSet)

noncomputable section

namespace FurtherTheory.BorderedCode

section RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {g m m' : ℕ}
  {a : Fin g → Circle → X} {b : Fin (g + 1) → Circle → X} {l : Fin 2 → Circle → X}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → X}
  {c : Fin m → OpenPartialHomeomorph (univ : Set X) ℂ} {w : X}
  {p₀' : Fin m'} {edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4} {low' : Fin m' → Fin g ⊕ Fin 2}
  {up' : Fin m' → Fin (g + 1)} {P' : Finset (Fin m' × ZMod 4)} {pt' : Fin m' → X}
  {c' : Fin m' → OpenPartialHomeomorph (univ : Set X) ℂ} {w' : X}
  (h : IsBorderedCodeAt univ a b l p₀ edge low up P pt c w)
  (h' : IsBorderedCodeAt univ a b l p₀' edge' low' up' P' pt' c' w')
  (hsys : IsCurveSystem a b l) (hl : l 1 1 = l 0 1)

/-- The identity carries the curves to themselves. -/
theorem isCurveEmbedding_refl (a : Fin g → Circle → X) (b : Fin (g + 1) → Circle → X)
    (l : Fin 2 → Circle → X) :
    IsCurveEmbedding (OpenPartialHomeomorph.refl X) a b l a b l id id where
  subset_source := subset_univ _
  positive y := by
    rw [OpenPartialHomeomorph.refl_trans]
    exact FloerAnalysis.CodeOrientation.isPositive_chartAt y
  alpha_image i := by simp
  beta_image j := by simp
  loop_eq s u := rfl
  low_injective := injective_id
  up_injective := injective_id
  further_alpha i hi := absurd ⟨i, rfl⟩ hi
  further_beta j hj := absurd ⟨j, rfl⟩ hj
  alpha_meet i hi := absurd ⟨i, rfl⟩ hi
  beta_meet j hj := absurd ⟨j, rfl⟩ hj

include h h' hsys hl

/-- Two codes of a diagram on a Riemann surface agree, and corresponding corners meet. -/
theorem exists_equiv_cornerSet_of_riemannSurface :
    ∃ (σ : Fin m ≃ Fin m') (r : Fin m → ZMod 4),
      IsCodeEmbedding p₀ edge low up P p₀' edge' low' up' P' σ r id id ∧
      ∀ d : Fin m × ZMod 4,
        (cornerSet (c d.1) d.2 ∩ cornerSet (c' (σ d.1)) (d.2 + r d.1)).Nonempty := by
  have hf := isCurveEmbedding_refl a b l
  choose ι ρ e hι hι0 he he0 hrad hk hre him using exists_sign hf h h' hsys hl
  have hι' : ∀ p, pt' (ι p) = pt p := hι
  have hinj : Injective ι := fun p p' hp => h.1.1 (by rw [← hι', ← hι', hp])
  have hsurj : Surjective ι := fun q => by
    obtain ⟨p, hp⟩ := exists_pt_eq hf h h' (q := q) (mem_univ _)
    exact ⟨p, h'.1.1 ((hι' p).trans hp)⟩
  have hmeet : ∀ d : Fin m × ZMod 4,
      (cornerSet (c d.1) d.2 ∩ cornerSet (c' (ι d.1)) (d.2 + halfTurn (e d.1))).Nonempty := by
    intro d
    obtain ⟨z, hzs, hz⟩ := exists_mem_sector_ball d.2 (hk d.1).pos
    exact ⟨(flatChart (c d.1)).symm z, mem_image_of_mem _ hzs, _,
      mem_sector_of_signs (he d.1) (hre d.1) (him d.1) hzs hz
        (mem_ball_zero_iff.1 ((hrad d.1).transitionMap_mem (flatChart_target_eq h' _) hz)),
      (hrad d.1).symm_transitionMap hz⟩
  have h0 : ι p₀ = p₀' := (hι0 p₀).2 rfl
  have h1 : halfTurn (e p₀) = 0 := by simp [halfTurn, he0 p₀ rfl]
  -- the base points lie in one region
  have hw : region univ (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ (⋃ j, range (b j))) w' =
      region univ (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ (⋃ j, range (b j))) w := by
    obtain ⟨x, hx, hx'⟩ := hmeet (p₀, 0)
    rw [h0, h1, add_zero] at hx'
    exact (connectedComponentIn_eq (h'.2.2.2.2.2.2.1 hx')).trans
      (connectedComponentIn_eq (h.2.2.2.2.2.2.1 hx)).symm
  refine ⟨Equiv.ofBijective ι ⟨hinj, hsurj⟩, fun p => halfTurn (e p),
    { injective := hinj
      low_injective := injective_id
      up_injective := injective_id
      extra := h0
      turn_extra := h1
      turn := fun p => halfTurn_cases _
      edge_eq := edge_eq_of_startsAlong hf h h' hsys hinj fun p j η hη =>
        hη.map (hrad p) (flatChart_target_eq h p) (flatChart_target_eq h' _)
          (by rw [flatChart_symm_zero h, flatChart_symm_zero h', hι]) (hk p) (he p) (hre p) (him p)
      mem_iff := fun d => ?_
      further_mem := fun d hd => absurd (hsurj _) hd
      low_eq := fun p hp => ?_
      up_eq := fun p hp => ?_
      further_low := fun q hq => absurd (hsurj _) hq
      further_up := fun q hq => absurd (hsurj _) hq
      unique_low := fun i hi => absurd ⟨i, rfl⟩ hi
      unique_up := fun j hj => absurd ⟨j, rfl⟩ hj }, hmeet⟩
  · obtain ⟨x, hx, hx'⟩ := hmeet d
    refine (mem_iff_of_mem_cornerSet h' (cornerMap ι (fun p => halfTurn (e p)) d) hx').trans
      (Iff.trans ?_ (mem_iff_of_mem_cornerSet h d hx).symm)
    rw [hw]
  · have hne' : ι p ≠ p₀' := fun e => hp ((hι0 p).1 e)
    rw [Sum.map_id_id]
    exact hsys.eq_of_mem (h'.2.1 _ hne').1 (hι' p ▸ (h.2.1 p hp).1) (pt_mem_inter h' hne').1
  · have hne' : ι p ≠ p₀' := fun e => hp ((hι0 p).1 e)
    by_contra hup
    exact disjoint_left.1 (hsys.beta_disjoint hup) (h'.2.1 _ hne').2 (hι' p ▸ (h.2.1 p hp).2)

end RiemannSurface

variable {M : Type*} [TopologicalSpace M] {S : Set M} {g m m' n : ℕ}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {p₀' : Fin m'} {edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4} {low' : Fin m' → Fin g ⊕ Fin 2}
  {up' : Fin m' → Fin (g + 1)} {P' : Finset (Fin m' × ZMod 4)}

/-- **Two codes of a diagram on a closed surface agree**, and corresponding corners meet. -/
theorem exists_equiv_cornerSet
    (hS : Nonempty (S ≃ₜ frontier (Manifold3.handlebody n))) (hsys : IsCurveSystem a b l)
    (hl : l 1 1 = l 0 1)
    (hsub : (⋃ i, range (a i)) ∪ (⋃ s, range (l s)) ∪ (⋃ j, range (b j)) ⊆ S)
    {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M} {pt' : Fin m' → M}
    {c' : Fin m' → OpenPartialHomeomorph S ℂ} {w' : M}
    (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w)
    (h' : IsBorderedCodeAt S a b l p₀' edge' low' up' P' pt' c' w') :
    ∃ (σ : Fin m ≃ Fin m') (r : Fin m → ZMod 4),
      IsCodeEmbedding p₀ edge low up P p₀' edge' low' up' P' σ r id id ∧
      ∀ d : Fin m × ZMod 4,
        (cornerSet (c d.1) d.2 ∩ cornerSet (c' (σ d.1)) (d.2 + r d.1)).Nonempty := by
  obtain ⟨hS⟩ := hS
  obtain ⟨ψ⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard n
  obtain ⟨θ⟩ := FloerAnalysis.Diag.Hyperelliptic.exists_homeomorph_standard n
  let Φ : FloerAnalysis.Diag.Hyperelliptic.Curve n ≃ₜ S := θ.symm.trans (ψ.symm.trans hS.symm)
  have ha : ∀ i u, a i u ∈ S := fun i u => hsub (.inl (.inl (mem_iUnion.2 ⟨i, u, rfl⟩)))
  have hb : ∀ j u, b j u ∈ S := fun j u => hsub (.inr (mem_iUnion.2 ⟨j, u, rfl⟩))
  have hlS : ∀ s u, l s u ∈ S := fun s u => hsub (.inl (.inr (mem_iUnion.2 ⟨s, u, rfl⟩)))
  -- the curves on the model
  let pull : ∀ γ : Circle → M, (∀ u, γ u ∈ S) → Circle → _ := fun γ hγ u => Φ.symm ⟨γ u, hγ u⟩
  have hpull : ∀ γ hγ u, (Φ (pull γ hγ u) : M) = γ u := fun γ hγ u => by simp [pull]
  have hmem : ∀ γ hγ x, x ∈ range (pull γ hγ) ↔ (Φ x : M) ∈ range γ := fun γ hγ x =>
    ⟨fun ⟨u, hu⟩ => ⟨u, hu ▸ (hpull γ hγ u).symm⟩, fun ⟨u, hu⟩ =>
      ⟨u, Φ.injective (Subtype.ext ((hpull γ hγ u).trans hu))⟩⟩
  have hemb : ∀ γ hγ, IsEmbedding γ → IsEmbedding (pull γ hγ) := fun γ hγ he =>
    Φ.symm.isEmbedding.comp (he.codRestrict S hγ)
  have hdis : ∀ γ hγ γ' hγ', Disjoint (range γ) (range γ') →
      Disjoint (range (pull γ hγ)) (range (pull γ' hγ')) := fun γ hγ γ' hγ' hd =>
    disjoint_left.2 fun x hx hx' => disjoint_left.1 hd ((hmem γ hγ x).1 hx) ((hmem γ' hγ' x).1 hx')
  have hsys' : IsCurveSystem (fun i => pull (a i) (ha i)) (fun j => pull (b j) (hb j))
      (fun s => pull (l s) (hlS s)) :=
    { alpha := fun i => hemb _ _ (hsys.alpha i)
      beta := fun j => hemb _ _ (hsys.beta j)
      loop := fun s => hemb _ _ (hsys.loop s)
      alpha_disjoint := fun i i' hi => hdis _ _ _ _ (hsys.alpha_disjoint hi)
      beta_disjoint := fun j j' hj => hdis _ _ _ _ (hsys.beta_disjoint hj)
      alpha_loop := fun i s => hdis _ _ _ _ (hsys.alpha_loop i s)
      loop_inter := fun x hx => Φ.injective (Subtype.ext ((hsys.loop_inter
        ⟨(hmem _ _ x).1 hx.1, (hmem _ _ x).1 hx.2⟩).trans (hpull _ (hlS 0) 1).symm)) }
  obtain ⟨_, _, -, -, k⟩ := isBorderedCodeAt_pullback Φ (fun i => hmem _ (ha i))
    (fun j => hmem _ (hb j)) (fun s => hpull _ (hlS s)) hsub h
  obtain ⟨_, _, -, -, k'⟩ := isBorderedCodeAt_pullback Φ (fun i => hmem _ (ha i))
    (fun j => hmem _ (hb j)) (fun s => hpull _ (hlS s)) hsub h'
  obtain ⟨σ, r, e, hmeet⟩ := exists_equiv_cornerSet_of_riemannSurface k k' hsys'
    (congrArg Φ.symm (Subtype.ext hl))
  refine ⟨σ, r, e, fun d => ?_⟩
  obtain ⟨x, hx, hx'⟩ := hmeet d
  exact ⟨Φ x, (mem_cornerSet_pullbackChart Φ _ _ x).1 hx,
    (mem_cornerSet_pullbackChart Φ _ _ x).1 hx'⟩

variable {e : OpenPartialHomeomorph S ℂ} {z : M} (hd : IsBorderedDiagram S a b l e z)

include hd

/-- The curves of a bordered diagram keep apart. -/
theorem isCurveSystem : IsCurveSystem a b l where
  alpha i := (hd.lower.1 i).1
  beta j := (hd.upper.1 j).1
  loop s := (hd.loops.1 s).1
  alpha_disjoint := hd.lower.2
  beta_disjoint := hd.upper.2
  alpha_loop i s := (hd.loops.1 s).2.2 i
  loop_inter := hd.loops.2.1.subset

/-- They lie on the surface. -/
theorem curves_subset : (⋃ i, range (a i)) ∪ (⋃ s, range (l s)) ∪ (⋃ j, range (b j)) ⊆ S :=
  union_subset (union_subset (iUnion_subset fun i => (hd.lower.1 i).2.trans sdiff_subset)
    (iUnion_subset fun s => (hd.loops.1 s).2.1))
    (iUnion_subset fun j => (hd.upper.1 j).2.trans sdiff_subset)

/-- Two codes of a bordered diagram agree. -/
theorem exists_isCodeEmbedding (h : IsBorderedCode S a b l p₀ edge low up P)
    (h' : IsBorderedCode S a b l p₀' edge' low' up' P') :
    ∃ (σ : Fin m ≃ Fin m') (r : Fin m → ZMod 4),
      IsCodeEmbedding p₀ edge low up P p₀' edge' low' up' P' σ r id id := by
  obtain ⟨pt, c, w, h⟩ := h
  obtain ⟨pt', c', w', h'⟩ := h'
  obtain ⟨σ, r, e, -⟩ := exists_equiv_cornerSet hd.nonempty_homeomorph (isCurveSystem hd)
    hd.loops.2.2 (curves_subset hd) h h'
  exact ⟨σ, r, e⟩

/-- **The code of a bordered diagram is unique** up to the numbering of the crossings and half
turns at crossings other than the extra point: the arcs, the circles through a crossing and the
corners in the region of the base point correspond. -/
theorem exists_equiv_of_isBorderedCode (h : IsBorderedCode S a b l p₀ edge low up P)
    (h' : IsBorderedCode S a b l p₀' edge' low' up' P') :
    ∃ (σ : Fin m ≃ Fin m') (r : Fin m → ZMod 4), σ p₀ = p₀' ∧ r p₀ = 0 ∧
      (∀ p, r p = 0 ∨ r p = 2) ∧ (∀ p, p ≠ p₀ → low' (σ p) = low p ∧ up' (σ p) = up p) ∧
      (∀ d, edge' (σ d.1, d.2 + r d.1) = (σ (edge d).1, (edge d).2 + r (edge d).1)) ∧
      ∀ d, (σ d.1, d.2 + r d.1) ∈ P' ↔ d ∈ P := by
  obtain ⟨σ, r, e⟩ := exists_isCodeEmbedding hd h h'
  exact ⟨σ, r, e.extra, e.turn_extra, e.turn, fun p hp =>
    ⟨(e.low_eq p hp).trans (by rw [Sum.map_id_id, id]), e.up_eq p hp⟩, e.edge_eq, e.mem_iff⟩

/-- **The structure matrix of a bordered diagram does not depend on the code.** -/
theorem exists_equiv_typeDMatrix (h : IsBorderedCode S a b l p₀ edge low up P)
    (h' : IsBorderedCode S a b l p₀' edge' low' up' P') :
    ∃ e : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x} ≃
        {x : Finset (Fin m') // IsBorderedGenerator p₀' low' up' x},
      (∀ x, generatorIdem low' (e x).1 = generatorIdem low x.1) ∧
      ∀ x y, typeDMatrix p₀' edge' low' up' P' (e x) (e y) = typeDMatrix p₀ edge low up P x y := by
  obtain ⟨σ, r, e⟩ := exists_isCodeEmbedding hd h h'
  obtain ⟨pt, c, w, h⟩ := h
  obtain ⟨pt', c', w', h'⟩ := h'
  exact ⟨e.generatorEquiv, e.generatorIdem_generatorEquiv,
    e.typeDMatrix_apply (fun d => (h.2.2.2.2.2.1 d).1) fun d => (h'.2.2.2.2.2.1 d).1⟩

end FurtherTheory.BorderedCode
