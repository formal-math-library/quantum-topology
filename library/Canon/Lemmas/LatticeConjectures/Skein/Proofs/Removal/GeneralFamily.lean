/-
Families of loose data in general position relative to finitely many curves.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Moves
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.MoveOff

/-!
# Families in general position

A family of loose data in a chart whose two ends miss finitely many curves is changed, by loose
moves of the ends that keep off the curves, into one whose squares miss the curves at all times
and whose strands meet them only transversally in space and time: the moving squares are shrunk
towards their centres and all stages are translated by one small generic vector.

## Main definitions

* `LatticeConjectures.Removal.movedFamily`: a family moved stage by stage.

## Main results

* `LatticeConjectures.Removal.exists_generalFamily`: the family in general position.
-/

open CategoryTheory MonoidalCategory Set Function Filter MeasureTheory RibbonGraphB
open RibbonGraphB.Exists LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

/-- The translation by a vector, as a move. -/
theorem isMove_translate (c : ℝ × ℝ × ℝ) :
    IsMove fun τ (_ : ℝ) x => x + Real.smoothTransition τ • c where
  contDiff :=
    contDiff_snd.snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)
  eq_id τ hτ s x := by simp [Real.smoothTransition.zero_of_nonpos hτ]
  injective τ s := add_left_injective _
  immersion τ s x := by
    rw [fderiv_add_const, fderiv_fun_id]
    exact injective_id

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Moved

variable (F : LooseFamily C) {G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : IsMove G) {τ e : ℝ → ℝ}
  (hτ : ContDiff ℝ ∞ τ) (he : ContDiff ℝ ∞ e) (he' : MapsTo e (Icc 0 1) (Icc 0 1))

/-- The move at the stage `τ t` and the time `e t`, as one map of `t` and the point. -/
theorem contDiff_moveAlong (hG : IsMove G) (hτ : ContDiff ℝ ∞ τ) (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => G (τ p.1) (e p.1) p.2 :=
  hG.contDiff.comp ((hτ.comp contDiff_fst).prodMk ((he.comp contDiff_fst).prodMk contDiff_snd))

/-- The family that has at the time `t` the stage `e t` of a family, moved by the map of a move
at the stage `τ t` and that time. -/
def movedFamily : LooseFamily C where
  graph := F.graph
  colouring := F.colouring
  strand r p := G (τ p.1) (e p.1) (F.strand r (e p.1, p.2))
  framing r p := fderiv ℝ (fun q : ℝ × ℝ × ℝ × ℝ => G (τ q.1) (e q.1) q.2)
    (p.1, F.strand r (e p.1, p.2)) (0, F.framing r (e p.1, p.2))
  plaque c p := G (τ p.1) (e p.1) (F.plaque c (e p.1, p.2))
  strand_contDiff r := (contDiff_moveAlong hG hτ he).comp (contDiff_fst.prodMk
    ((F.strand_contDiff r).comp ((he.comp contDiff_fst).prodMk contDiff_snd)))
  framing_contDiff r := (((contDiff_moveAlong hG hτ he).fderiv_right (m := ∞) (by simp)).comp
    (contDiff_fst.prodMk ((F.strand_contDiff r).comp
      ((he.comp contDiff_fst).prodMk contDiff_snd)))).clm_apply
    (contDiff_const.prodMk ((F.framing_contDiff r).comp
      ((he.comp contDiff_fst).prodMk contDiff_snd)))
  plaque_contDiff c := (contDiff_moveAlong hG hτ he).comp (contDiff_fst.prodMk
    ((F.plaque_contDiff c).comp ((he.comp contDiff_fst).prodMk contDiff_snd)))
  isLoose t ht := by
    have h := (F.isLoose (e t) (he' ht)).move (hG.contDiff_apply (τ t) (e t))
      (hG.injective _ _) (hG.det3_pos _ _)
    simp only [← fderiv_space_slice (contDiff_moveAlong hG hτ he)]
    exact h

/-- The stages of the moved family are the moved stages. -/
theorem movedFamily_shapeAt (t : ℝ) :
    (movedFamily F hG hτ he he').shapeAt t = (F.shapeAt (e t)).move (G (τ t) (e t)) := by
  simp only [LooseFamily.shapeAt, movedFamily, Shape.move,
    ← fderiv_space_slice (contDiff_moveAlong hG hτ he)]

end Moved

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [CompleteSpace E] [IsManifold I ∞ M] in
/-- Compact neighbourhoods of the points of a family in a chart and of the points of its two ends
off the curves, and a distance to which these can be moved. -/
theorem exists_margins (F : LooseFamily C) {N Nf : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N)
    (hNfo : IsOpen Nf) (hF : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ N)
    (h0 : shapePoints (F.shapeAt 0) ⊆ Nf) (h1 : shapePoints (F.shapeAt 1) ⊆ Nf) :
    ∃ B Be : Set (ℝ × ℝ × ℝ), ∃ ε > (0 : ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ interior B) ∧
      shapePoints (F.shapeAt 0) ⊆ interior Be ∧ shapePoints (F.shapeAt 1) ⊆ interior Be ∧
      (∀ x ∈ B, ∀ v : ℝ × ℝ × ℝ, ‖v‖ ≤ ε → x + v ∈ N) ∧
      ∀ x ∈ Be, ∀ v : ℝ × ℝ × ℝ, ‖v‖ ≤ ε → x + v ∈ Nf := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set K := ⋃ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t)
  have hKc : IsCompact K := isCompact_stages F
  have hstageK : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ K := fun t ht x hx =>
    mem_biUnion ht hx
  have hKN : K ⊆ N := iUnion₂_subset hF
  set Ke := shapePoints (F.shapeAt 0) ∪ shapePoints (F.shapeAt 1) with hKe
  have hKec : IsCompact Ke :=
    (isCompact_shapePoints (F.isLoose 0 hz)).union (isCompact_shapePoints (F.isLoose 1 ho))
  have hKef : Ke ⊆ Nf := union_subset h0 h1
  obtain ⟨B, hBc, hKB, hBN⟩ := exists_compact_between hKc hN hKN
  obtain ⟨Be, hBec, hKBe, hBef⟩ := exists_compact_between hKec hNfo hKef
  obtain ⟨ε₁, hε₁, hBε⟩ := hBc.exists_cthickening_subset_open hN hBN
  obtain ⟨ε₂, hε₂, hBeε⟩ := hBec.exists_cthickening_subset_open hNfo hBef
  refine ⟨B, Be, min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht => (hstageK t ht).trans hKB,
    subset_union_left.trans hKBe, subset_union_right.trans hKBe, fun x hx v hv => ?_,
    fun x hx v hv => ?_⟩
  · exact hBε (Metric.mem_cthickening_of_dist_le _ x _ B hx (by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hv.trans (min_le_left _ _)))
  · exact hBeε (Metric.mem_cthickening_of_dist_le _ x _ Be hx (by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hv.trans (min_le_right _ _)))

omit [CompleteSpace E] [IsManifold I ∞ M] in
/-- The moving squares of a family are shrunk by a move that keeps the points of the stages in
given neighbourhoods of them and of those of the two ends. -/
theorem exists_shrinkIn (F : LooseFamily C) {B Be : Set (ℝ × ℝ × ℝ)}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ interior B)
    (hB0 : shapePoints (F.shapeAt 0) ⊆ interior Be) (hB1 : shapePoints (F.shapeAt 1) ⊆ interior Be)
    {μ : ℝ} (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    ∃ G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsMove G ∧
      (∀ c, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
        G 1 t (F.plaque c (t, q)) = F.plaque c (t, mid + μ • (q - mid))) ∧
      ∀ σ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ shapePoints (F.shapeAt t),
        G σ t x ∈ B ∧ ((t = 0 ∨ t = 1) → G σ t x ∈ Be) := by
  set Ω : Set (ℝ × ℝ × ℝ × ℝ) :=
    (univ ×ˢ interior B) ∩ ((Ioo (0 : ℝ) 1 ×ˢ univ) ∪ (univ ×ˢ interior Be)) with hΩdef
  have hΩ : IsOpen Ω := (isOpen_univ.prod isOpen_interior).inter
    ((isOpen_Ioo.prod isOpen_univ).union (isOpen_univ.prod isOpen_interior))
  obtain ⟨G, hG, hGfix, hGsq⟩ := exists_shrinkMoves (κ := F.plaque) F.plaque_contDiff
    (fun c t ht q hq => (F.isLoose t ht).plaque_immersion c q hq)
    (fun t ht c c' q hq q' hq' h => (F.isLoose t ht).plaque_injective c c' q hq q' hq' h) hΩ
    (fun c t ht q hq => by
      refine ⟨⟨mem_univ _, hB t ht (plaque_mem_shapePoints (S := F.shapeAt t) c hq)⟩, ?_⟩
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · subst h0
        exact .inr ⟨mem_univ _, hB0 (plaque_mem_shapePoints (S := F.shapeAt 0) c hq)⟩
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · subst h1
        exact .inr ⟨mem_univ _, hB1 (plaque_mem_shapePoints (S := F.shapeAt 1) c hq)⟩
      · exact .inl ⟨⟨h0, h1⟩, mem_univ _⟩) hμ
  refine ⟨G, hG, hGsq, ?_⟩
  intro σ t ht x hx
  by_cases hxΩ : (t, x) ∈ Ω
  · have h : G σ t x ∈ {y | (t, y) ∈ Ω} :=
      mem_of_isMove hG (fun y hy => hGfix σ t ht y hy) hxΩ
    refine ⟨interior_subset h.1.2, fun hend => ?_⟩
    rcases h.2 with h' | h'
    · rcases hend with rfl | rfl
      exacts [absurd h'.1.1 (lt_irrefl _), absurd h'.1.2 (lt_irrefl _)]
    · exact interior_subset h'.2
  · rw [hGfix σ t ht x hxΩ]
    refine ⟨interior_subset (hB t ht hx), fun hend => ?_⟩
    rcases hend with rfl | rfl
    exacts [interior_subset (hB0 hx), interior_subset (hB1 hx)]

omit [CompleteSpace E] in
/-- An end of a family in a chart is carried by a loose move off the curves to the same end of the
moved family, if the moves keep its points in the chart off the curves. -/
theorem exists_movedEnd {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} (hψ : IsSpaceChart o ψ N)
    {W A : Set M} (F : LooseFamily C) {G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : IsMove G)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hstage : ∀ σ, ∀ x ∈ shapePoints (F.shapeAt t₀), G σ t₀ x ∈ N ∩ ψ ⁻¹' (W \ A))
    {S : InManifold C o} (hS : S.figure = Figure.image I ψ (shapeFigure (F.shapeAt t₀))) :
    ∃ S' : InManifold C o,
      S'.figure = Figure.image I ψ (shapeFigure
          ((movedFamily F hG (τ := fun _ => 1) contDiff_const (e := id) contDiff_id
            (mapsTo_id _)).shapeAt t₀)) ∧
        IsLooseMove (W \ A) S S' := by
  set F' := movedFamily F hG (τ := fun _ => 1) contDiff_const (e := id) contDiff_id
    (mapsTo_id _)
  have hF'at : F'.shapeAt t₀ = (F.shapeAt t₀).move (G 1 t₀) :=
    movedFamily_shapeAt F hG _ _ _ t₀
  obtain ⟨S', hS'⟩ := exists_looseGraph hψ (S := F'.shapeAt t₀) (F'.isLoose t₀ ht₀) (by
    rw [hF'at, shapePoints_move]
    rintro _ ⟨x, hx, rfl⟩
    exact (hstage 1 x hx).1)
  have hm : MapsTo (fun _ : ℝ => t₀) (Icc 0 1) (Icc 0 1) := fun _ _ => ht₀
  refine ⟨S', hS', ψ, N, movedFamily F hG (τ := id) contDiff_id (e := fun _ => t₀)
    contDiff_const hm, hψ, fun σ _ => ?_, ?_, ?_⟩
  · rw [movedFamily_shapeAt, shapePoints_move]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hstage _ x hx).1
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (hstage _ x hx).2
  · rw [movedFamily_shapeAt, id_eq, LooseFamily.move_id _ (hG.eq_id _ le_rfl t₀)]
    exact hS
  · rw [movedFamily_shapeAt, hS', hF'at]
    rfl

omit [CompleteSpace E] [IsManifold I ∞ M] in
/-- A move of a family followed by a short translation keeps its points in the sets that contain
all short translates of the moved points. -/
theorem stages_thenTranslate (F : LooseFamily C) {N Nf B Be : Set (ℝ × ℝ × ℝ)} {ε : ℝ}
    (hnearN : ∀ x ∈ B, ∀ v : ℝ × ℝ × ℝ, ‖v‖ ≤ ε → x + v ∈ N)
    (hnearf : ∀ x ∈ Be, ∀ v : ℝ × ℝ × ℝ, ‖v‖ ≤ ε → x + v ∈ Nf)
    {G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hGB : ∀ σ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ shapePoints (F.shapeAt t),
      G σ t x ∈ B ∧ ((t = 0 ∨ t = 1) → G σ t x ∈ Be))
    (hε : 0 ≤ ε) {c : ℝ × ℝ × ℝ} (hcε : ‖c‖ ≤ ε) :
    ∀ σ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ shapePoints (F.shapeAt t),
      thenMove G (fun τ (_ : ℝ) x => x + Real.smoothTransition τ • c) σ t x ∈ N ∧
        ((t = 0 ∨ t = 1) →
          thenMove G (fun τ (_ : ℝ) x => x + Real.smoothTransition τ • c) σ t x ∈ Nf) := by
  intro σ t ht x hx
  rcases thenMove_cases (G := G) (isMove_translate c) σ t with ⟨σ', -, e⟩ | ⟨σ', hσ', e⟩
  · simp only [e]
    have hv : ‖(0 : ℝ × ℝ × ℝ)‖ ≤ ε := by simpa using hε
    exact ⟨add_zero (G σ' t x) ▸ hnearN _ (hGB σ' t ht x hx).1 _ hv,
      fun h => add_zero (G σ' t x) ▸ hnearf _ ((hGB σ' t ht x hx).2 h) _ hv⟩
  · have hv : ‖Real.smoothTransition σ' • c‖ ≤ ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg c) (Real.smoothTransition.le_one _)).trans hcε
    simp only [e]
    exact ⟨hnearN _ (hGB 1 t ht x hx).1 _ hv, fun h => hnearf _ ((hGB 1 t ht x hx).2 h) _ hv⟩

/-- **General position of a family.** A family of loose data in a chart with both ends off curves
can, by loose moves of its ends off the curves, be made to have all squares off the curves and to
cross them with its strands only transversally in space and time, and never with their ends. -/
theorem exists_generalFamily {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} (hψ : IsSpaceChart o ψ N)
    {W A : Set M} (hW : MapsTo ψ N W) (hU : IsOpen (W \ A)) {m : ℕ} {γ : Fin m → ℝ → M}
    (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j)) (hA : A ⊆ ⋃ j, range (γ j)) (F : LooseFamily C)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ N) {T T' : InManifold C o}
    (hTfig : T.figure = Figure.image I ψ (shapeFigure (F.shapeAt 0)))
    (hT'fig : T'.figure = Figure.image I ψ (shapeFigure (F.shapeAt 1)))
    (hT : T.support ⊆ W \ A) (hT' : T'.support ⊆ W \ A) :
    ∃ (F' : LooseFamily C) (T₀ T₁ : InManifold C o),
      (∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F'.shapeAt t) ⊆ N) ∧
      T₀.figure = Figure.image I ψ (shapeFigure (F'.shapeAt 0)) ∧
      T₁.figure = Figure.image I ψ (shapeFigure (F'.shapeAt 1)) ∧
      IsLooseMove (W \ A) T T₀ ∧ IsLooseMove (W \ A) T' T₁ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, ψ (F'.plaque c (t, q)) ∉ A) ∧
      (∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j z, γ j z = ψ (F'.strand r (t, s)) →
        LinearIndependent ℝ ![fderiv ℝ (F'.strand r) (t, s) (1, 0),
          fderiv ℝ (F'.strand r) (t, s) (0, 1), deriv (invFunOn ψ N ∘ γ j) z]) ∧
      ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ e, ψ (F'.strand r (t, level e)) ∉ A := by
  classical
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the curves read in the chart
  set O : Fin m → Set ℝ := fun j => γ j ⁻¹' (ψ '' N) with hOdef
  set a : Fin m → ℝ → ℝ × ℝ × ℝ := fun j => invFunOn ψ N ∘ γ j with hadef
  have hO : ∀ j, IsOpen (O j) := fun j => hψ.inverse.1.preimage (hγ j).continuous
  have ha : ∀ j, ContDiffOn ℝ ∞ (a j) (O j) := fun j =>
    contMDiffOn_iff_contDiffOn.1 (hψ.inverse.2.comp (hγ j).contMDiffOn Subset.rfl)
  have hcov : ∀ j z x, x ∈ N → γ j z = ψ x → z ∈ O j ∧ a j z = x := fun j z x hx h =>
    ⟨show γ j z ∈ ψ '' N by rw [h]; exact mem_image_of_mem ψ hx,
      by simp only [a, Function.comp_apply, h, hψ.injOn.leftInvOn_invFunOn hx]⟩
  set Nf := N ∩ ψ ⁻¹' (W \ A) with hNf
  have hNfo : IsOpen Nf := hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hU
  -- compact neighbourhoods of all points and of those of the two ends
  obtain ⟨B, Be, ε, hε, hKB, hB0, hB1, hnearN, hnearf⟩ := exists_margins F hψ.isOpen hNfo hF
    (fun x hx => ⟨hF 0 hz hx, hT (support_of_figure_eq hTfig ▸ mem_image_of_mem ψ hx)⟩)
    (fun x hx => ⟨hF 1 ho hx, hT' (support_of_figure_eq hT'fig ▸ mem_image_of_mem ψ hx)⟩)
  -- the centres are translated off the curves
  have hmidq : mid ∈ unitSquare := by norm_num [mid, unitSquare]
  obtain ⟨c₀, hc₀, hcentre⟩ := exists_translate_ne (g := fun c t => F.plaque c (t, mid))
    (fun c => ((F.plaque_contDiff c).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp)) hO (fun j => (ha j).differentiableOn (by simp)) 0 (half_pos hε)
  rw [sub_zero] at hc₀
  set P := ⋃ c, (fun t => F.plaque c (t, mid) + c₀) '' Icc (0 : ℝ) 1 with hP
  have hPc : IsCompact P := isCompact_iUnion fun c => isCompact_Icc.image
    (((F.plaque_contDiff c).continuous.comp (continuous_id.prodMk continuous_const)).add
      continuous_const)
  have hPf : P ⊆ Nf := by
    intro x hx
    simp only [P, mem_iUnion, mem_image] at hx
    obtain ⟨c, t, ht, rfl⟩ := hx
    have hxN : F.plaque c (t, mid) + c₀ ∈ N :=
      hnearN _ (interior_subset (hKB t ht (plaque_mem_shapePoints (S := F.shapeAt t) c hmidq)))
        _ (by linarith)
    refine ⟨hxN, hW hxN, fun hAm => ?_⟩
    obtain ⟨j, z, hz'⟩ := mem_iUnion.1 (hA hAm)
    obtain ⟨h1, h2⟩ := hcov j z _ hxN hz'
    exact hcentre c j t z h1 h2.symm
  obtain ⟨δ, hδ, hPδ⟩ := hPc.exists_cthickening_subset_open hNfo hPf
  -- the squares are shrunk
  obtain ⟨μ, hμ, hsmall⟩ := exists_small_moving_squares (κ := F.plaque)
    (fun c => (F.plaque_contDiff c).continuous) (half_pos hδ)
  obtain ⟨G, hG, hGsq, hGB⟩ := exists_shrinkIn F hKB hB0 hB1 hμ
  -- the generic translation
  set g : Fin F.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ := fun r p => G 1 p.1 (F.strand r p) with hg
  have hgd : ∀ r, ContDiff ℝ ∞ (g r) := fun r =>
    (hG.contDiff_time 1).comp (contDiff_fst.prodMk (F.strand_contDiff r))
  have hae : ∀ᵐ c : ℝ × ℝ × ℝ, ∀ r j, ∀ x, ∀ z ∈ O j, g r x + c = a j z → LinearIndependent ℝ
      ![fderiv ℝ (g r) x (1, 0), fderiv ℝ (g r) x (0, 1), deriv (a j) z] := by
    simp only [eventually_all]
    exact fun r j => ae_translate_transversal (hgd r) (hO j) (ha j)
  have hae' : ∀ᵐ c : ℝ × ℝ × ℝ, ∀ r e j, ∀ t, ∀ z ∈ O j, g r (t, level e) + c ≠ a j z := by
    simp only [eventually_all]
    exact fun r e j => ae_translate_moving_point_ne (g := fun t => g r (t, level e))
      (((hgd r).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) (hO j)
      ((ha j).differentiableOn (by simp))
  obtain ⟨c, ⟨hc, hce⟩, hcn⟩ :=
    exists_near_of_ae (hae.and hae') c₀ (lt_min (half_pos hδ) (half_pos hε))
  have hcε : ‖c‖ ≤ ε := by
    have h := norm_add_le (c - c₀) c₀
    rw [sub_add_cancel] at h
    linarith [min_le_right (δ / 2) (ε / 2)]
  set G' := thenMove G fun τ (_ : ℝ) x => x + Real.smoothTransition τ • c with hG'def
  have hG' : IsMove G' := hG.then_isMove (isMove_translate c)
  have hG'one : ∀ t x, G' 1 t x = G 1 t x + c := fun t x => by
    simp only [G', thenMove_one, Real.smoothTransition.one, one_smul]
  have hstages := stages_thenTranslate F hnearN hnearf hGB hε.le hcε
  set F' := movedFamily F hG' (τ := fun _ => 1) contDiff_const (e := id) contDiff_id
    (mapsTo_id _) with hF'def
  have hF'at : ∀ t, F'.shapeAt t = (F.shapeAt t).move (G' 1 t) := fun t =>
    movedFamily_shapeAt F hG' _ _ _ t
  obtain ⟨T₀, hT₀, hm₀⟩ := exists_movedEnd hψ F hG' hz
    (fun σ x hx => (hstages σ 0 hz x hx).2 (.inl rfl)) hTfig
  obtain ⟨T₁, hT₁, hm₁⟩ := exists_movedEnd hψ F hG' ho
    (fun σ x hx => (hstages σ 1 ho x hx).2 (.inr rfl)) hT'fig
  have hF'N : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F'.shapeAt t) ⊆ N := fun t ht => by
    rw [hF'at, shapePoints_move]
    exact image_subset_iff.2 fun x hx => (hstages 1 t ht x hx).1
  refine ⟨F', T₀, T₁, hF'N, hT₀, hT₁, hm₀, hm₁, fun t ht k q hq => ?_,
    fun r t ht s hs j z hjz => ?_, fun r t ht e hAm => ?_⟩
  · have e : F'.plaque k (t, q) = F.plaque k (t, mid + μ • (q - mid)) + c :=
      (hG'one t _).trans (congrArg (· + c) (hGsq k t ht q hq))
    refine (hPδ (Metric.mem_cthickening_of_dist_le _ (F.plaque k (t, mid) + c₀) δ _
      (mem_iUnion.2 ⟨k, ⟨t, ht, rfl⟩⟩) ?_)).2.2
    rw [dist_eq_norm, e, add_sub_add_comm]
    linarith [norm_add_le (F.plaque k (t, mid + μ • (q - mid)) - F.plaque k (t, mid)) (c - c₀),
      hsmall k t ht q hq, min_le_left (δ / 2) (ε / 2)]
  · have e : F'.strand r = fun p => g r p + c := funext fun p => hG'one p.1 _
    have hN' : F'.strand r (t, s) ∈ N :=
      hF'N t ht (strand_mem_shapePoints (S := F'.shapeAt t) r hs)
    obtain ⟨h1, h2⟩ := hcov j z _ hN' hjz
    rw [e] at h2 ⊢
    rw [fderiv_add_const]
    exact hc r j (t, s) z h1 h2.symm
  · have hN' : F'.strand r (t, level e) ∈ N :=
      hF'N t ht (strand_mem_shapePoints (S := F'.shapeAt t) r (by cases e <;> simp [level]))
    obtain ⟨j, z, hjz⟩ := mem_iUnion.1 (hA hAm)
    obtain ⟨h1, h2⟩ := hcov j z _ hN' hjz
    exact hce r e j t z h1 ((hG'one t _).symm.trans h2.symm)

end LatticeConjectures.Removal
