/-
A surgery in an open part of a manifold is replaced by another one with the same result there.
-/
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.FurtherTheory.NullMove.Comparison
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Replace
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Replacing a surgery in an open part

Let the surgeries on an open part `O` of a 3-manifold along two families of solid tori have a common
result, by maps which agree outside a compact set.  Then the surgeries on the whole manifold along
these families have a common result too, also if further surgeries are made outside of `O`.

## Main results

* `FurtherNotions.NullFission.exists_partMap`: the result of the surgery on the part is embedded in that
  of the whole surgery.
* `FurtherNotions.NullFission.exists_isFramedSurgery_replace`
-/

open scoped Manifold ContDiff Topology
open Set Clasper TopologicalSpace FurtherTheory.NullMove

namespace FurtherNotions.NullFission

variable {M N W : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W]
  {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {oW : Manifold.Orientation (𝓡 3) W} {O : Opens M} {ι ι₁ ι₂ : Type} {μ : ι → ℝ × ℂ → M}
  {κ : ι₁ → ℝ × ℂ → O} {f : M → N} {ν : ι ⊕ ι₁ → ℝ × ℂ → N} {ψ : O → W} {σ : ι₁ → ℝ × ℂ → W}
  {f₀ : M → N} {ν₀ : ι → ℝ × ℂ → N}

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The cores which are met in `O` are those of the solid tori in `O`. -/
theorem coe_mem_tubeCores_iff
    (hμ : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1, μ i q ∉ O) (p : O) :
    (p : M) ∈ GraphClasper.tubeCores (Sum.elim μ fun x => Subtype.val ∘ κ x) ↔
      p ∈ GraphClasper.tubeCores κ := by
  rw [tubeCores_sumElim]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · obtain ⟨i, t, e⟩ := mem_iUnion.1 h
      exact absurd (Set.mem_of_eq_of_mem e p.2) (hμ i (t, 0) ⟨trivial, by simp⟩)
    · obtain ⟨x, t, e⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨x, t, Subtype.ext e⟩
  · obtain ⟨x, t, rfl⟩ := mem_iUnion.1 h
    exact Or.inr (mem_iUnion.2 ⟨x, t, rfl⟩)

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The cores which are met outside of `O` are the others. -/
theorem mem_tubeCores_iff_of_notMem {p : M} (hp : p ∉ O) :
    p ∈ GraphClasper.tubeCores (Sum.elim μ fun x => Subtype.val ∘ κ x) ↔
      p ∈ GraphClasper.tubeCores μ := by
  rw [tubeCores_sumElim]
  refine or_iff_left fun h => hp ?_
  obtain ⟨x, t, rfl⟩ := mem_iUnion.1 h
  exact (κ x (t, 0)).2

omit [T2Space M] in
/-- The result of the surgery on an open part `O` is mapped to the result of the whole surgery, as
the two presentations say. -/
theorem exists_partMap [IsManifold (𝓡 3) 1 M]
    (h₁ : IsFramedSurgery (o.restrictOpens O) κ oW ψ σ)
    (h : IsFramedSurgery o (Sum.elim μ fun x => Subtype.val ∘ κ x) oN f ν) :
    ∃ g : W → N, (∀ p, p ∉ GraphClasper.tubeCores κ → g (ψ p) = f p) ∧
      ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, g (σ x q) = ν (.inr x) q := by
  have key : ∀ w : W, ∃ z : N, (∀ p, p ∉ GraphClasper.tubeCores κ → ψ p = w → z = f p) ∧
      ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, σ x q = w → z = ν (.inr x) q := by
    intro w
    by_cases hw : ∃ p, p ∉ GraphClasper.tubeCores κ ∧ ψ p = w
    · obtain ⟨p₀, hp₀, rfl⟩ := hw
      refine ⟨f p₀, fun p hp e => by rw [h₁.2.2.1 hp hp₀ e], fun x q hq e => ?_⟩
      obtain ⟨s, v⟩ := q
      have hv : v ≠ 0 := by
        rintro rfl
        exact h₁.2.2.2.2.2.2.2.1 x s ⟨p₀, hp₀, e.symm⟩
      have hv1 : ‖v‖ < 1 := by simpa using hq.2
      obtain ⟨-, hp₁, e1⟩ := apply_tube_of_isFramedSurgery h₁ x s hv hv1
      obtain ⟨-, -, e2⟩ := apply_tube_of_isFramedSurgery h (.inr x) s hv hv1
      rw [← e2, ← h₁.2.2.1 hp₁ hp₀ (e1.trans e)]
      rfl
    · obtain h' | ⟨x₀, q₀, hq₀, rfl⟩ := mem_or_mem_of_isFramedSurgery h₁ w
      · exact absurd h' hw
      · refine ⟨ν (.inr x₀) q₀, fun p hp e => absurd ⟨p, hp, e⟩ hw, fun x q hq e => ?_⟩
        obtain ⟨rfl, h2, h3⟩ := (h₁.2.2.2.2.2.2.1 x x₀ q hq q₀ hq₀).1 e
        exact ((h.2.2.2.2.2.2.1 _ _ q hq q₀ hq₀).2 ⟨rfl, h2, h3⟩).symm
  choose g hg1 hg2 using key
  exact ⟨g, fun p hp => hg1 (ψ p) p hp rfl, fun x q hq => hg2 (σ x q) x q hq rfl⟩

/-- The map between the results is smooth and preserves orientation. -/
theorem contMDiff_and_preserves_partMap [IsManifold (𝓡 3) 1 M]
    (hμ : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1, μ i q ∉ O)
    (h₁ : IsFramedSurgery (o.restrictOpens O) κ oW ψ σ)
    (h : IsFramedSurgery o (Sum.elim μ fun x => Subtype.val ∘ κ x) oN f ν) {g : W → N}
    (hg1 : ∀ p, p ∉ GraphClasper.tubeCores κ → g (ψ p) = f p)
    (hg2 : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, g (σ x q) = ν (.inr x) q) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ g ∧ oW.Preserves oN g := by
  have hC : IsClosed (GraphClasper.tubeCores κ) := h₁.1.isCompact_tubeCores.isClosed
  have hC' := h.1.isCompact_tubeCores.isClosed
  suffices key : ∀ y, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y ∧ oW.PreservesAt oN g y from
    ⟨fun y => (key y).1, fun y => (key y).2⟩
  intro y
  rcases mem_or_mem_of_isFramedSurgery h₁ y with ⟨p, hp, rfl⟩ | ⟨x, q, hq, rfl⟩
  · have hopen := hC.isOpen_compl.mem_nhds hp
    have hopen' := hC'.isOpen_compl.mem_nhds ((coe_mem_tubeCores_iff hμ p).not.2 hp)
    have hψ := h₁.2.1.contMDiffAt hopen
    have hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z : O => f z) p :=
      contMDiffAt_subtype_iff.2 (h.2.1.contMDiffAt hopen')
    have hev : ∀ᶠ z in 𝓝 p, g (ψ z) = f z := Filter.eventually_of_mem hopen hg1
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (ψ p) := Manifold.contMDiffAt_of_comp_eventuallyEq
      (by simp) hψ (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h₁.2.2.2.1 p hp)) hf hev
    have ho : (o.restrictOpens O).PreservesAt oN (fun z : O => f z) p :=
      Manifold.Orientation.PreservesAt.comp (h.2.2.2.1 p ((coe_mem_tubeCores_iff hμ p).not.2 hp))
        (o.restrictOpens_preserves O p)
        ((h.2.1.contMDiffAt hopen').mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    exact ⟨h1, (h₁.2.2.2.1 p hp).of_comp_right
      (ho.congr_of_eventuallyEq (hev.mono fun z hz => hz.symm)) (h1.mdifferentiableAt (by simp))
      (hψ.mdifferentiableAt (by simp))⟩
  · have hopen : (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 ∈ 𝓝 q :=
      (isOpen_univ.prod Metric.isOpen_ball).mem_nhds hq
    have hσ := (h₁.2.2.2.2.1 x).contMDiffAt hopen
    have hev : ∀ᶠ z in 𝓝 q, g (σ x z) = ν (.inr x) z := Filter.eventually_of_mem hopen (hg2 x)
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (σ x q) := Manifold.contMDiffAt_of_comp_eventuallyEq
      (by simp) hσ (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h₁.2.2.2.2.2.1 x q hq))
      ((h.2.2.2.2.1 (.inr x)).contMDiffAt hopen) hev
    exact ⟨h1, (h₁.2.2.2.2.2.1 x q hq).of_comp_right
      ((h.2.2.2.2.2.1 (.inr x) q hq).congr_of_eventuallyEq (hev.mono fun z hz => hz.symm))
      (h1.mdifferentiableAt (by simp)) (hσ.mdifferentiableAt (by simp))⟩

omit [T2Space M] in
/-- A point of the result of a surgery is the image of a point off the cores or lies on a new
core. -/
theorem mem_or_mem_core_of_isFramedSurgery (h : IsFramedSurgery o μ oN f₀ ν₀) (y : N) :
    (∃ p, p ∉ GraphClasper.tubeCores μ ∧ f₀ p = y) ∨ ∃ i s, ν₀ i (s, 0) = y := by
  rcases mem_or_mem_of_isFramedSurgery h y with h' | ⟨i, ⟨s, v⟩, hq, rfl⟩
  · exact Or.inl h'
  rcases eq_or_ne v 0 with rfl | hv
  · exact Or.inr ⟨i, s, rfl⟩
  · obtain ⟨-, hp, e⟩ := apply_tube_of_isFramedSurgery h i s hv (by simpa using hq.2)
    exact Or.inl ⟨_, hp, e⟩

omit [T2Space M] in
/-- The map between the results is injective, and its values are neither images of points outside of
`O` nor points of the new solid tori outside of `O`. -/
theorem injective_partMap [IsManifold (𝓡 3) 1 M]
    (hμ : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1, μ i q ∉ O)
    (h₁ : IsFramedSurgery (o.restrictOpens O) κ oW ψ σ)
    (h : IsFramedSurgery o (Sum.elim μ fun x => Subtype.val ∘ κ x) oN f ν) {g : W → N}
    (hg1 : ∀ p, p ∉ GraphClasper.tubeCores κ → g (ψ p) = f p)
    (hg2 : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, g (σ x q) = ν (.inr x) q) :
    Function.Injective g ∧
      (∀ w, ∀ p ∉ O, p ∉ GraphClasper.tubeCores (Sum.elim μ fun x => Subtype.val ∘ κ x) →
        g w ≠ f p) ∧
      ∀ w i, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, g w ≠ ν (.inl i) q := by
  have h0 : ∀ s : ℝ, (s, (0 : ℂ)) ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 := fun s => by simp
  have hn := fun {p : O} => (coe_mem_tubeCores_iff (κ := κ) hμ p).not.2
  refine ⟨fun w w' e => ?_, fun w p hp hp' e => ?_, fun w i q hq e => ?_⟩
  · rcases mem_or_mem_core_of_isFramedSurgery h₁ w with ⟨p, hp, rfl⟩ | ⟨x, s, rfl⟩ <;>
      rcases mem_or_mem_core_of_isFramedSurgery h₁ w' with ⟨p', hp', rfl⟩ | ⟨x', s', rfl⟩
    · rw [hg1 p hp, hg1 p' hp'] at e
      rw [Subtype.ext (h.2.2.1 (hn hp) (hn hp') e)]
    · rw [hg1 p hp, hg2 x' _ (h0 s')] at e
      exact absurd ⟨p, hn hp, e⟩ (h.2.2.2.2.2.2.2.1 (.inr x') s')
    · rw [hg1 p' hp', hg2 x _ (h0 s)] at e
      exact absurd ⟨p', hn hp', e.symm⟩ (h.2.2.2.2.2.2.2.1 (.inr x) s)
    · rw [hg2 x _ (h0 s), hg2 x' _ (h0 s')] at e
      obtain ⟨e1, e2⟩ := (h.2.2.2.2.2.2.1 _ _ _ (h0 s) _ (h0 s')).1 e
      exact (h₁.2.2.2.2.2.2.1 _ _ _ (h0 s) _ (h0 s')).2 ⟨Sum.inr_injective e1, e2⟩
  · rcases mem_or_mem_core_of_isFramedSurgery h₁ w with ⟨p', hp'', rfl⟩ | ⟨x, s, rfl⟩
    · rw [hg1 p' hp''] at e
      exact hp (h.2.2.1 (hn hp'') hp' e ▸ p'.2)
    · rw [hg2 x _ (h0 s)] at e
      exact h.2.2.2.2.2.2.2.1 (.inr x) s ⟨p, hp', e.symm⟩
  · rcases mem_or_mem_core_of_isFramedSurgery h₁ w with ⟨p, hp, rfl⟩ | ⟨x, s, rfl⟩
    · rw [hg1 p hp] at e
      obtain ⟨s, v⟩ := q
      rcases eq_or_ne v 0 with rfl | hv
      · exact h.2.2.2.2.2.2.2.1 (.inl i) s ⟨p, hn hp, e⟩
      · have hv1 : ‖v‖ < 1 := by simpa using hq.2
        obtain ⟨hv2, hp', e'⟩ := apply_tube_of_isFramedSurgery h (.inl i) s hv hv1
        refine hμ i _ ⟨trivial, ?_⟩ (h.2.2.1 (hn hp) hp' (e.trans e'.symm) ▸ p.2)
        exact mem_closedBall_zero_iff.2 (hv2.trans_lt hv1).le
    · rw [hg2 x _ (h0 s)] at e
      exact Sum.inr_ne_inl ((h.2.2.2.2.2.2.1 _ _ _ (h0 s) _ hq).1 e).1

/-- **Replacing a surgery in an open part** by one with the same result there: if the results of the
surgeries on the part `O` along `κ` and `θ` are identified by maps which agree outside a compact
set, then a result of the surgery along `κ` and solid tori `μ` outside of `O` is one of the surgery
along `θ` and `μ`, and nothing changes outside of `O`. -/
theorem exists_isFramedSurgery_replace [IsManifold (𝓡 3) 1 M] {θ : ι₂ → ℝ × ℂ → O}
    {ψ' : O → W} {σ' : ι₂ → ℝ × ℂ → W}
    (hμ : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1, μ i q ∉ O)
    (hθ : IsFramedTubes o fun x => Subtype.val ∘ θ x)
    (h₁ : IsFramedSurgery (o.restrictOpens O) κ oW ψ σ)
    (h₂ : IsFramedSurgery (o.restrictOpens O) θ oW ψ' σ') (he : ψ' =ᶠ[Filter.cocompact O] ψ)
    (h : IsFramedSurgery o (Sum.elim μ fun x => Subtype.val ∘ κ x) oN f ν) :
    ∃ f' ν', IsFramedSurgery o (Sum.elim μ fun x => Subtype.val ∘ θ x) oN f' ν' ∧
      ∀ p ∉ O, f' p = f p := by
  classical
  obtain ⟨g, hg1, hg2⟩ := exists_partMap h₁ h
  obtain ⟨hgs, hgo⟩ := contMDiff_and_preserves_partMap hμ h₁ h hg1 hg2
  obtain ⟨hgi, hgf, hgν⟩ := injective_partMap hμ h₁ h hg1 hg2
  obtain ⟨B, hB, hBe⟩ := Filter.mem_cocompact.1 he
  let f' : M → N := fun p => if hp : p ∈ O then g (ψ' ⟨p, hp⟩) else f p
  have hfO : ∀ p : O, f' p = g (ψ' p) := fun p => dif_pos p.2
  have hfn : ∀ p ∉ O, f' p = f p := fun p hp => dif_neg hp
  have hin := fun p : O => (coe_mem_tubeCores_iff (κ := θ) hμ p).not
  have hout := fun p hp => ((mem_tubeCores_iff_of_notMem (μ := μ) (κ := θ) (p := p) hp).trans
    (mem_tubeCores_iff_of_notMem (κ := κ) hp).symm).not
  have key : ∀ p ∉ GraphClasper.tubeCores (Sum.elim μ fun x => Subtype.val ∘ θ x),
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ f' p ∧ o.PreservesAt oN f' p := by
    intro p hp
    by_cases hpO : p ∈ O
    · lift p to O using hpO
      have hψ := h₂.2.1.contMDiffAt
        (h₂.1.isCompact_tubeCores.isClosed.isOpen_compl.mem_nhds ((hin p).1 hp))
      have hf' : f' ∘ (Subtype.val : O → M) = g ∘ ψ' := funext hfO
      have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f' (p : M) :=
        contMDiffAt_subtype_iff.1 (hf' ▸ (hgs _).comp p hψ : ContMDiffAt _ _ _ (f' ∘ Subtype.val) p)
      refine ⟨hs, (o.restrictOpens_preserves O p).of_comp_right (hf' ▸ (hgo _).comp
        (h₂.2.2.2.1 p ((hin p).1 hp)) (hgs.mdifferentiableAt (by simp))
        (hψ.mdifferentiableAt (by simp))) (hs.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)⟩
    · have hcl : IsClosed (Subtype.val '' (B ∪ GraphClasper.tubeCores κ) : Set M) :=
        ((hB.union h₁.1.isCompact_tubeCores).image continuous_subtype_val).isClosed
      have hev : f =ᶠ[𝓝 p] f' := Filter.eventually_of_mem
        (hcl.isOpen_compl.mem_nhds fun ⟨x, _, hx⟩ => hpO (hx ▸ x.2)) fun z hz => by
          by_cases hzO : z ∈ O
          · lift z to O using hzO
            have hz' : z ∉ B ∪ GraphClasper.tubeCores κ := fun h' => hz ⟨z, h', rfl⟩
            rw [hfO, show ψ' z = ψ z from hBe fun h' => hz' (.inl h'),
              hg1 z fun h' => hz' (.inr h')]
          · exact (hfn z hzO).symm
      have hs := h.2.1.contMDiffAt
        (h.1.isCompact_tubeCores.isClosed.isOpen_compl.mem_nhds ((hout p hpO).1 hp))
      exact ⟨hs.congr_of_eventuallyEq hev.symm,
        (h.2.2.2.1 p ((hout p hpO).1 hp)).congr_of_eventuallyEq hev⟩
  have hμt : IsFramedTubes o μ := FurtherTheory.SurgeryBracket.isFramedTubes_comp_injective h.1
    Sum.inl_injective fun _ => rfl
  refine ⟨f', Sum.elim (fun i => ν (.inl i)) fun x => g ∘ σ' x,
    ⟨FurtherTheory.SurgeryBracket.isFramedTubes_sumElim hμt hθ
      fun i x q hq q' _ e => hμ i q hq (Set.mem_of_eq_of_mem e (θ x q').2),
    fun p hp => (key p hp).1.contMDiffWithinAt, fun p hp p' hp' e => ?_, fun p hp => (key p hp).2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, hfn⟩
  · by_cases hpO : p ∈ O <;> by_cases hpO' : p' ∈ O
    · lift p to O using hpO
      lift p' to O using hpO'
      rw [hfO, hfO] at e
      rw [h₂.2.2.1 ((hin p).1 hp) ((hin p').1 hp') (hgi e)]
    · lift p to O using hpO
      rw [hfO, hfn p' hpO'] at e
      exact absurd e (hgf _ p' hpO' ((hout p' hpO').1 hp'))
    · lift p' to O using hpO'
      rw [hfO, hfn p hpO] at e
      exact absurd e.symm (hgf _ p hpO ((hout p hpO).1 hp))
    · rw [hfn p hpO, hfn p' hpO'] at e
      exact h.2.2.1 ((hout p hpO).1 hp) ((hout p' hpO').1 hp') e
  · rintro (i | x)
    · exact h.2.2.2.2.1 (.inl i)
    · exact hgs.comp_contMDiffOn (h₂.2.2.2.2.1 x)
  · rintro (i | x) q hq
    · exact h.2.2.2.2.2.1 (.inl i) q hq
    · exact (hgo _).comp (h₂.2.2.2.2.2.1 x q hq) (hgs.mdifferentiableAt (by simp))
        (((h₂.2.2.2.2.1 x).contMDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
          hq)).mdifferentiableAt (by simp))
  · rintro (i | x) (i' | x') q hq q' hq'
    · exact (h.2.2.2.2.2.2.1 (.inl i) (.inl i') q hq q' hq').trans
        (and_congr_left' (by simp))
    · exact iff_of_false (fun e => hgν _ i q hq e.symm) fun e => Sum.inl_ne_inr e.1
    · exact iff_of_false (fun e => hgν _ i' q' hq' e) fun e => Sum.inr_ne_inl e.1
    · exact (hgi.eq_iff.trans (h₂.2.2.2.2.2.2.1 x x' q hq q' hq')).trans
        (and_congr_left' Sum.inr_injective.eq_iff.symm)
  · rintro (i | x) s ⟨p, hp, e⟩ <;> by_cases hpO : p ∈ O
    · lift p to O using hpO
      rw [hfO] at e
      exact hgν _ i (s, 0) (by simp) e
    · rw [hfn p hpO] at e
      exact h.2.2.2.2.2.2.2.1 (.inl i) s ⟨p, (hout p hpO).1 hp, e⟩
    · lift p to O using hpO
      rw [hfO] at e
      exact h₂.2.2.2.2.2.2.2.1 x s ⟨p, (hin p).1 hp, hgi e⟩
    · rw [hfn p hpO] at e
      exact hgf _ p hpO ((hout p hpO).1 hp) e.symm
  · have hg : ∀ w, g w ∈ f' '' (GraphClasper.tubeCores (Sum.elim μ fun x => Subtype.val ∘ θ x))ᶜ ∪
        ⋃ y, Sum.elim (fun i => ν (.inl i)) (fun x => g ∘ σ' x) y ''
          ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := fun w => by
      rcases mem_or_mem_of_isFramedSurgery h₂ w with ⟨p, hp, rfl⟩ | ⟨x, q, hq, rfl⟩
      · exact Or.inl ⟨p, (hin p).2 hp, hfO p⟩
      · exact Or.inr (mem_iUnion.2 ⟨.inr x, q, hq, rfl⟩)
    refine eq_univ_of_forall fun y => ?_
    rcases mem_or_mem_of_isFramedSurgery h y with ⟨p, hp, rfl⟩ | ⟨i | x, q, hq, rfl⟩
    · by_cases hpO : p ∈ O
      · lift p to O using hpO
        exact hg1 p ((coe_mem_tubeCores_iff hμ p).not.1 hp) ▸ hg _
      · exact Or.inl ⟨p, (hout p hpO).2 hp, hfn p hpO⟩
    · exact Or.inr (mem_iUnion.2 ⟨.inl i, q, hq, rfl⟩)
    · exact hg2 x q hq ▸ hg _
  · rintro (i | x) t φ r hr
    · have hn : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr.1.le]
        exact hr.2.le
      exact (hfn _ (hμ i _ ⟨trivial, mem_closedBall_zero_iff.2 hn⟩)).trans
        (h.2.2.2.2.2.2.2.2.2 (.inl i) t φ r hr)
    · exact (hfO _).trans (congrArg g (h₂.2.2.2.2.2.2.2.2.2 x t φ r hr))

end FurtherNotions.NullFission
