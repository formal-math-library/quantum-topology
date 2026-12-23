/-
The two transfer forms of a crossed pair: isotropy and symmetry.
-/
import Canon.Lemmas.GordonLitherland.Colouring
import Canon.Lemmas.GordonLitherland.Isotropy
import Canon.Lemmas.GordonLitherland.Loops.Families
import Canon.Lemmas.Knot.GordonLitherland.Transfer

/-!
# Transfer numbers of the loops of a crossed pair

Transfer linking numbers depend only on the homotopy classes of the loops, so the loops can be
taken in general position.  Hence the transfer linking number of two loops of the first surface
is symmetric, and the difference of the two forms vanishes on the weighted families that link no
loop of one colour.

## Main results

* `Knot.GordonLitherland.IsCrossedPair.isTransferLinkingNumber_symm`.
* `Knot.GordonLitherland.IsCrossedPair.transfer_sum_eq_zero`.
-/

open Set Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Knot.GordonLitherland

variable {F S B C : Set E3} {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m}
  {x y : ℝ → E3}

/-- The homotopy run backwards. -/
theorem IsLoopHomotopicIn.symm (h : IsLoopHomotopicIn F x y) : IsLoopHomotopicIn F y x := by
  obtain ⟨H, hH, hF, hcl, h0, h1⟩ := h
  have hrev : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun s => H (1 - s), ?_, fun s hs => hF _ (hrev s hs), fun s hs => hcl _ (hrev s hs),
    fun t ht => by simpa using h1 ht, fun t ht => by simpa using h0 ht⟩
  exact hH.comp (f := fun q : ℝ × ℝ => (1 - q.1, q.2)) (by fun_prop)
    fun q hq => ⟨hrev _ hq.1, hq.2⟩

/-- Transfer linking numbers move along homotopies of both loops. -/
theorem IsCrossedPair.transfer_of_homotopic (h : IsCrossedPair L c F S) {x₁ y₁ : ℝ → E3}
    (hx : IsLoopIn F x) (hx₁ : IsLoopIn F x₁) (hy : IsLoopIn F y) (hy₁ : IsLoopIn F y₁)
    (hxx : IsLoopHomotopicIn F x x₁) (hyy : IsLoopHomotopicIn F y y₁) {k : ℤ}
    (hk : IsTransferLinkingNumber F x y k) : IsTransferLinkingNumber F x₁ y₁ k := by
  obtain ⟨H, hH, hm, hcl, h0, h1⟩ := hxx
  obtain ⟨H', hH', hm', hcl', h0', h1'⟩ := hyy
  exact isTransferLinkingNumber_of_homotopy_right h.isSurfaceAt_left h.isSurfaceWithEdgeAt_left
    h.isCompact_left hx₁ hy hy₁ hH' hm' hcl' h0' h1'
    (isTransferLinkingNumber_of_homotopy_left h.isSurfaceAt_left h.isSurfaceWithEdgeAt_left
      h.isCompact_left hx hx₁ hy hH hm hcl h0 h1 hk)

/-- **Symmetry.**  The transfer linking number of two loops of the first surface of a crossed
pair is symmetric. -/
theorem IsCrossedPair.isTransferLinkingNumber_symm (h : IsCrossedPair L c F S)
    (hx : IsLoopIn F x) (hy : IsLoopIn F y) {k : ℤ} (hk : IsTransferLinkingNumber F x y k) :
    IsTransferLinkingNumber F y x k := by
  obtain ⟨B, C, hc⟩ := h.exists_isColouring
  obtain ⟨a, a', b, b', ha, ha', -, -, hgen, hgen', hdisj, -, -⟩ :=
    h.exists_two_isGenericFamily (a := ![x, y]) (b := fun e : Empty => e.elim)
      (Fin.forall_fin_two.2 ⟨hx, hy⟩) (fun e => e.elim) finite_empty
  set u := a 0
  set v := a' 1
  have hu : IsLoopIn F u := (ha 0).1
  have hv : IsLoopIn F v := (ha' 1).1
  have hxu : IsLoopHomotopicIn F x u := (ha 0).2.1
  have hyv : IsLoopHomotopicIn F y v := (ha' 1).2.1
  have huX : ∀ t, u t ∈ range v → u t ∉ c.carrier := fun t ⟨s, hs⟩ hX =>
    disjoint_left.1 hdisj ⟨mem_iUnion.2 ⟨Sum.inl 0, t, rfl⟩, hX⟩
      ⟨mem_iUnion.2 ⟨Sum.inl 1, s, hs⟩, hX⟩
  have hvX : ∀ t, v t ∈ range u → v t ∉ c.carrier := fun t ⟨s, hs⟩ hX =>
    disjoint_left.1 hdisj ⟨mem_iUnion.2 ⟨Sum.inl 0, s, hs⟩, hX⟩
      ⟨mem_iUnion.2 ⟨Sum.inl 1, t, rfl⟩, hX⟩
  have hclosed : ∀ {z : ℝ → E3}, IsLoopIn F z → IsClosed (range z) := fun hz => by
    rw [← hz.periodic.image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image hz.contDiff.continuous).isClosed
  obtain ⟨nC, h1, h2, h3⟩ :=
    hc.exists_normal h.isCompact_right.isClosed h.isSurfaceAt_of_notMem.1
  have htr : ∀ {z : ℝ → E3} {t : ℝ}, IsLoopIn F z → ¬(deriv z t ∈ tangentConeAt ℝ F (z t) ∧
      deriv z t ∈ tangentConeAt ℝ S (z t)) → deriv z t ∉ tangentConeAt ℝ S (z t) := fun hz hn hS =>
    hn ⟨deriv_mem_tangentConeAt (hz.contDiff.differentiable (by simp) _) hz.mem, hS⟩
  obtain ⟨N, hN, hNp, hNn, -, hNQ, -⟩ := h.exists_nudge hc h1 h2 h3 hu (fun t => (ha 0).2.2 t)
    (fun t ht => htr hu (hgen.transversal (Sum.inl 0) t ht)) (hclosed hv) huX
  obtain ⟨N', hN', hNp', hNn', -, hNQ', -⟩ := h.exists_nudge hc h1 h2 h3 hv
    (fun t => (ha' 1).2.2 t)
    (fun t ht => htr hv (hgen'.transversal (Sum.inl 1) t ht)) (hclosed hu) hvX
  have hcommon : ∀ s t, u s = v t → N s = N' t ∧ N s ≠ 0 := fun s t e => by
    rw [hNQ s ⟨t, e.symm⟩, hNQ' t ⟨s, e⟩, e]
    refine ⟨rfl, fun h0 => ?_⟩
    have hX : v t ∈ F \ S := ⟨hv.mem t, fun hS =>
      ((h.inter_eq ▸ (⟨hv.mem t, hS⟩ : v t ∈ F ∩ S)) : v t ∈ L.carrier ∪ c.carrier).elim
        ((ha' 1).2.2 t) (hvX t ⟨s, e⟩)⟩
    simpa [h0] using (h1 _ hX).1
  obtain ⟨k', hk'⟩ := exists_isTransferLinkingNumber h.isCompact_left h.isSurfaceAt_left
    h.isSurfaceWithEdgeAt_left hv.contDiff hv.periodic hv.mem hu.contDiff hu.periodic hu.mem
  have e1 := eventually_transfer_eq_nudge_add_nudge h.isCompact_left h.isSurfaceAt_left
    h.isSurfaceWithEdgeAt_left hu hv hN hNp hNn hN' hNp' hNn' hcommon
    (h.transfer_of_homotopic hx hu hy hv hxu hyv hk)
  have e2 := eventually_transfer_eq_nudge_add_nudge h.isCompact_left h.isSurfaceAt_left
    h.isSurfaceWithEdgeAt_left hv hu hN' hNp' hNn' hN hNp hNn
    (fun t s e => ⟨(hcommon s t e.symm).1.symm, (hcommon s t e.symm).1 ▸ (hcommon s t e.symm).2⟩)
    hk'
  obtain ⟨ε, ⟨-, hε1⟩, -, hε2⟩ := (e1.and e2).exists
  rw [add_comm, ← hε2] at hε1
  exact h.transfer_of_homotopic hv hy hu hx hyv.symm hxu.symm (hε1 ▸ hk')

/-- **Isotropy.**  The difference of the two forms vanishes on weighted families that link no
loop of the colour `C`. -/
theorem IsCrossedPair.transfer_sum_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (h : IsCrossedPair L c F S) (hc : IsColouring F S B C) {x : ι → ℝ → E3} {y : κ → ℝ → E3}
    (hx : ∀ i, IsLoopIn F (x i)) (hy : ∀ k, IsLoopIn S (y k)) {p p' : ι → ℤ} {q q' : κ → ℤ}
    (hR : ∀ z, IsLoopIn C z → ∑ i, p i * curveLinkingNumber (x i) z -
      ∑ k, q k * curveLinkingNumber (y k) z = 0)
    (hR' : ∀ z, IsLoopIn C z → ∑ i, p' i * curveLinkingNumber (x i) z -
      ∑ k, q' k * curveLinkingNumber (y k) z = 0)
    {M : Matrix ι ι ℤ} (hM : IsTransferMatrix F x M) {M' : Matrix κ κ ℤ}
    (hM' : IsTransferMatrix S y M') :
    (∑ i, ∑ j, p i * p' j * M i j) - ∑ i, ∑ j, q i * q' j * M' i j = 0 := by
  obtain ⟨x₁, x₂, y₁, y₂, hx₁, hx₂, hy₁, hy₂, hgen₁, hgen₂, hdisj, -, -⟩ :=
    h.exists_two_isGenericFamily hx hy finite_empty
  refine h.transfer_sum_eq_zero_of_generic hc (fun i => (hx₁ i).1) (fun k => (hy₁ k).1)
    (fun i => (hx₂ i).1) (fun k => (hy₂ k).1) hgen₁ hgen₂
    (Sum.forall.2 ⟨fun i => (hx₁ i).2.2, fun k => (hy₁ k).2.2⟩)
    (Sum.forall.2 ⟨fun i => (hx₂ i).2.2, fun k => (hy₂ k).2.2⟩) hdisj (fun z hz => ?_)
    (fun z hz => ?_)
    (fun i j => h.transfer_of_homotopic (hx i) (hx₁ i).1 (hx j) (hx₂ j).1 (hx₁ i).2.1 (hx₂ j).2.1
      (hM i j))
    fun i j => h.swap.transfer_of_homotopic (hy i) (hy₁ i).1 (hy j) (hy₂ j).1 (hy₁ i).2.1
      (hy₂ j).2.1 (hM' i j)
  · simp only [(hx₁ _).2.1.curveLinkingNumber_eq (hx _) (hx₁ _).1 (hc.isLoopIn_compl_left hz),
      (hy₁ _).2.1.curveLinkingNumber_eq (hy _) (hy₁ _).1 (hc.isLoopIn_compl_right hz)]
    exact hR z hz
  · simp only [(hx₂ _).2.1.curveLinkingNumber_eq (hx _) (hx₂ _).1 (hc.isLoopIn_compl_left hz),
      (hy₂ _).2.1.curveLinkingNumber_eq (hy _) (hy₂ _).1 (hc.isLoopIn_compl_right hz)]
    exact hR' z hz

end Knot.GordonLitherland
