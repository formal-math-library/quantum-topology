/-
Extension across curves of a function of ribbon graphs that is invariant under deformations.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Moves
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.MoveOff
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Transfer

/-!
# Extension across curves

A function of ribbon graphs off finitely many curves of a region `W` which takes one value on the
two ends of every loose move in `W` whose ends miss the curves extends to a function that is
invariant under all loose moves in `W`: a graph is evaluated at a graph close to it that misses
the curves, and two such graphs are the ends of one loose move in each chart that draws them.

## Main results

* `LatticeConjectures.Removal.exists_extension`: the extension.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of data moved by a move that fixes the complement of a set stay in a set that
contains this set and the points. -/
theorem shapePoints_move_subset {S : Shape C} {G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : IsMove G) {B N : Set (ℝ × ℝ × ℝ)} (hfix : ∀ τ s, ∀ x ∉ B, G τ s x = x) (hB : B ⊆ N)
    (hS : shapePoints S ⊆ N) (τ s : ℝ) : shapePoints (S.move (G τ s)) ⊆ N := by
  rw [shapePoints_move]
  rintro _ ⟨x, hx, rfl⟩
  exact mem_of_isMove hG (fun z hz => hfix τ s z fun h => hz (hB h)) (hS hx)

/-- **Two moves at the ends of a family give a loose move.** -/
theorem exists_isLooseMove_of_moves {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}
    (hψ : IsSpaceChart o ψ N) {W : Set M} (F : LooseFamily C)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ N ∩ ψ ⁻¹' W)
    {G₀ G₁ : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG₀ : IsMove G₀) (hG₁ : IsMove G₁)
    {B₀ B₁ : Set (ℝ × ℝ × ℝ)} (hB₀ : B₀ ⊆ N ∩ ψ ⁻¹' W) (hB₁ : B₁ ⊆ N ∩ ψ ⁻¹' W)
    (hfix₀ : ∀ τ s, ∀ x ∉ B₀, G₀ τ s x = x) (hfix₁ : ∀ τ s, ∀ x ∉ B₁, G₁ τ s x = x)
    {T T' : InManifold C o}
    (h0 : T.figure = Figure.image I ψ (shapeFigure ((F.shapeAt 0).move (G₀ 1 0))))
    (h1 : T'.figure = Figure.image I ψ (shapeFigure ((F.shapeAt 1).move (G₁ 1 0)))) :
    IsLooseMove W T T' := by
  let e : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1)
  let a : ℝ → ℝ := fun t => Real.smoothTransition (1 - 3 * t)
  let b : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 2)
  have hS := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition)
  have he : ContDiff ℝ ∞ e := hS.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have ha : ContDiff ℝ ∞ a := hS.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hb : ContDiff ℝ ∞ b := hS.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have heI : ∀ t, e t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let Θ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => G₁ (b p.1) 0 (G₀ (a p.1) 0 p.2)
  have hΘ : ContDiff ℝ ∞ Θ :=
    hG₁.contDiff.comp ((hb.comp contDiff_fst).prodMk (contDiff_const.prodMk
      (hG₀.contDiff.comp ((ha.comp contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd)))))
  have het : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y],
      ContDiff ℝ ∞ fun p : ℝ × Y => (e p.1, p.2) := fun {Y} _ _ =>
    (he.comp contDiff_fst).prodMk contDiff_snd
  have hshape : ∀ t, (⟨F.graph, F.colouring, fun r s => Θ (t, F.strand r (e t, s)),
      fun r s => fderiv ℝ Θ (t, F.strand r (e t, s)) (0, F.framing r (e t, s)),
      fun c q => Θ (t, F.plaque c (e t, q))⟩ : Shape C) =
        (F.shapeAt (e t)).move fun x => Θ (t, x) := fun t => by
    refine congrArg (fun f => (⟨F.graph, F.colouring, fun r s => Θ (t, F.strand r (e t, s)), f,
      fun c q => Θ (t, F.plaque c (e t, q))⟩ : Shape C)) ?_
    funext r s
    exact (fderiv_space_slice hΘ t _ _).symm
  have hdet : ∀ t x, 0 < det3 (fderiv ℝ (fun x => Θ (t, x)) x (1, 0, 0))
      (fderiv ℝ (fun x => Θ (t, x)) x (0, 1, 0)) (fderiv ℝ (fun x => Θ (t, x)) x (0, 0, 1)) := by
    intro t x
    rw [show (fun x => Θ (t, x)) = G₁ (b t) 0 ∘ G₀ (a t) 0 from rfl,
      fderiv_comp x (hG₁.differentiableAt _ _ _) (hG₀.differentiableAt _ _ _)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map]
    exact mul_pos (hG₁.det3_pos _ _ _) (hG₀.det3_pos _ _ _)
  let F' : LooseFamily C :=
    { graph := F.graph
      colouring := F.colouring
      strand := fun r p => Θ (p.1, F.strand r (e p.1, p.2))
      framing := fun r p => fderiv ℝ Θ (p.1, F.strand r (e p.1, p.2)) (0, F.framing r (e p.1, p.2))
      plaque := fun c p => Θ (p.1, F.plaque c (e p.1, p.2))
      strand_contDiff := fun r =>
        hΘ.comp (contDiff_fst.prodMk ((F.strand_contDiff r).comp het))
      framing_contDiff := fun r => ((hΘ.fderiv_right (m := ∞) (by simp)).comp
        (contDiff_fst.prodMk ((F.strand_contDiff r).comp het))).clm_apply
          (contDiff_const.prodMk ((F.framing_contDiff r).comp het))
      plaque_contDiff := fun c =>
        hΘ.comp (contDiff_fst.prodMk ((F.plaque_contDiff c).comp het))
      isLoose := fun t _ => (hshape t).symm ▸ (F.isLoose _ (heI t)).move
        (hΘ.comp (contDiff_const.prodMk contDiff_id))
        (show Function.Injective (G₁ (b t) 0 ∘ G₀ (a t) 0) from
          (hG₁.injective _ _).comp (hG₀.injective _ _)) (hdet t) }
  have hF' : ∀ t, F'.shapeAt t = (F.shapeAt (e t)).move fun x => Θ (t, x) := hshape
  refine ⟨ψ, N, F', hψ, fun t _ => ?_, ?_, ?_⟩
  · have h : shapePoints (F'.shapeAt t) ⊆ N ∩ ψ ⁻¹' W := by
      rw [hF', shapePoints_move]
      rintro _ ⟨x, hx, rfl⟩
      exact mem_of_isMove hG₁ (fun z hz => hfix₁ _ _ z fun h => hz (hB₁ h))
        (mem_of_isMove hG₀ (fun z hz => hfix₀ _ _ z fun h => hz (hB₀ h)) (hF _ (heI t) hx))
    exact ⟨h.trans inter_subset_left, fun _ ⟨x, hx, hm⟩ => hm ▸ (h hx).2⟩
  · have e0 : (fun x => Θ (0, x)) = G₀ 1 0 := funext fun x => by
      simp only [Θ, a, b]
      rw [hG₁.eq_id _ (Real.smoothTransition.zero_of_nonpos (by norm_num)).le,
        Real.smoothTransition.one_of_one_le (by norm_num)]
    rw [hF', e0, show e 0 = 0 from Real.smoothTransition.zero_of_nonpos (by norm_num)]
    exact h0
  · have e1 : (fun x => Θ (1, x)) = G₁ 1 0 := funext fun x => by
      simp only [Θ, a, b]
      rw [hG₀.eq_id _ (Real.smoothTransition.zero_of_nonpos (by norm_num)).le,
        Real.smoothTransition.one_of_one_le (by norm_num)]
    rw [hF', e1, show e 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num)]
    exact h1

/-- The family that stays at given loose data. -/
theorem exists_constFamily {S : Shape C} (hS : S.IsLoose) :
    ∃ F : LooseFamily C, ∀ t, F.shapeAt t = S :=
  ⟨{ graph := S.graph
     colouring := S.colouring
     strand := fun r p => S.strand r p.2
     framing := fun r p => S.framing r p.2
     plaque := fun c p => S.plaque c p.2
     strand_contDiff := fun r => (hS.strand_contDiff r).comp contDiff_snd
     framing_contDiff := fun r => (hS.framing_contDiff r).comp contDiff_snd
     plaque_contDiff := fun c => (hS.plaque_contDiff c).comp contDiff_snd
     isLoose := fun _ _ => hS }, fun _ => rfl⟩

variable [CompleteSpace E] {W A : Set M} {m : ℕ} {γ : Fin m → ℝ → M} {X : Type*}

/-- A graph `T'` off `A` obtained from `T` by a move in a chart, and its value. -/
def IsNearValue (W A : Set M) (f : InManifold C o → X) (T : InManifold C o) (y : X) : Prop :=
  ∃ (ψ : ℝ × ℝ × ℝ → M) (N : Set (ℝ × ℝ × ℝ)) (S : Shape C)
    (G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (B : Set (ℝ × ℝ × ℝ)) (T' : InManifold C o),
    IsSpaceChart o ψ N ∧ S.IsLoose ∧ shapePoints S ⊆ N ∩ ψ ⁻¹' W ∧
    T.figure = Figure.image I ψ (shapeFigure S) ∧ IsMove G ∧ B ⊆ N ∩ ψ ⁻¹' W ∧
    (∀ τ s, ∀ x ∉ B, G τ s x = x) ∧
    T'.figure = Figure.image I ψ (shapeFigure (S.move (G 1 0))) ∧
    T'.support ⊆ W \ A ∧ y = f T'

variable (hW : IsOpen W) (hU : IsOpen (W \ A)) (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j))
  (hA : A ⊆ ⋃ j, range (γ j))

include hW hU hγ hA

omit hW in
/-- Data in a chart have a near value, moved inside any open set that contains their points. -/
theorem exists_nearMove {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} (hψ : IsSpaceChart o ψ N)
    {S : Shape C} (hS : S.IsLoose) {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V)
    (hVN : V ⊆ N ∩ ψ ⁻¹' W) (hSV : shapePoints S ⊆ V) :
    ∃ G B, IsMove G ∧ IsCompact B ∧ B ⊆ V ∧ (∀ τ s, ∀ x ∉ B, G τ s x = x) ∧
      shapePoints (S.move (G 1 0)) ⊆ N ∧
      ∃ T' : InManifold C o, T'.figure = Figure.image I ψ (shapeFigure (S.move (G 1 0))) ∧
        T'.support ⊆ W \ A := by
  have hSN : shapePoints S ⊆ N := fun x hx => (hVN (hSV hx)).1
  obtain ⟨G, B, hG, hB, hBV, hfix, -, hoff⟩ := exists_moveOff hψ hS hSN hU hγ hA
    (fun x hx => (hVN (hSV hx)).2) hV (fun x hx => (hVN hx).1) (fun x hx => (hVN hx).2)
    (fun x hx _ => hSV hx) fun c => .inl fun q hq => hSV (plaque_mem_shapePoints c hq)
  have hN' := shapePoints_move_subset hG hfix (fun x hx => (hVN (hBV hx)).1) hSN 1 0
  obtain ⟨T', hT'⟩ := exists_looseGraph hψ
    (hS.move (hG.contDiff_apply 1 0) (hG.injective 1 0) (hG.det3_pos 1 0)) hN'
  refine ⟨G, B, hG, hB, hBV, hfix, hN', T', hT', ?_⟩
  rw [support_of_figure_eq hT', shapePoints_move]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact hoff x hx

variable {f : InManifold C o → X}
  (hkey : ∀ T T', IsLooseMove W T T' → T.support ⊆ W \ A → T'.support ⊆ W \ A → f T = f T')

include hkey

/-- Near values do not depend on the chart and the move. -/
theorem IsNearValue.unique {T : InManifold C o} {y y' : X} (h : IsNearValue W A f T y)
    (h' : IsNearValue W A f T y') : y = y' := by
  obtain ⟨ψ, N, S, G, B, T₁, hψ, hS, hSN, hT, hG, hB, hfix, hT₁, hU₁, rfl⟩ := h
  obtain ⟨ψ', N', S', G', B', T₂, hψ', hS', hSN', hT', hG', hB', hfix', hT₂, hU₂, rfl⟩ := h'
  have hSW : IsOpen (N ∩ ψ ⁻¹' (ψ' '' N' ∩ W)) :=
    hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen (hψ'.inverse.1.inter hW)
  have hSsub : shapePoints S ⊆ N ∩ ψ ⁻¹' (ψ' '' N' ∩ W) := fun x hx => by
    refine ⟨(hSN hx).1, ?_, (hSN hx).2⟩
    have h : ψ x ∈ T.support := support_of_figure_eq hT ▸ mem_image_of_mem ψ hx
    rw [support_of_figure_eq hT'] at h
    exact image_mono (fun z hz => (hSN' hz).1) h
  obtain ⟨G₂, B₂, hG₂, hB₂c, hB₂, hfix₂, -, T₃, hT₃, hU₃⟩ := exists_nearMove hU hγ hA hψ hS
    hSW (fun x hx => ⟨hx.1, hx.2.2⟩) hSsub
  obtain ⟨R, B₃, hR, -, hB₃N, hB₃eq, hfix₃, htr⟩ := exists_transferMove hψ hψ' hG₂ hB₂c
    (fun x hx => ⟨(hB₂ hx).1, (hB₂ hx).2.1⟩) hfix₂
  have hB₃ : B₃ ⊆ N' ∩ ψ' ⁻¹' W := fun z hz => by
    refine ⟨hB₃N hz, ?_⟩
    obtain ⟨x, hx, hxz⟩ := hB₃eq ▸ mem_image_of_mem ψ' hz
    exact show ψ' z ∈ W from hxz ▸ (hB₂ hx).2.2
  have hT₃' : T₃.figure = Figure.image I ψ' (shapeFigure (S'.move (R 1 0))) :=
    hT₃.trans (htr hS hS' (fun x hx => (hSN hx).1) (fun x hx => (hSN' hx).1) (hT.symm.trans hT')
      1 0)
  obtain ⟨F, hF⟩ := exists_constFamily hS
  obtain ⟨F', hF'⟩ := exists_constFamily hS'
  exact (hkey _ _ (exists_isLooseMove_of_moves hψ F (fun t _ => (hF t).symm ▸ hSN) hG hG₂ hB
      (fun x hx => ⟨(hB₂ hx).1, (hB₂ hx).2.2⟩) hfix hfix₂ ((hF 0).symm ▸ hT₁)
      ((hF 1).symm ▸ hT₃)) hU₁ hU₃).trans
    (hkey _ _ (exists_isLooseMove_of_moves hψ' F' (fun t _ => (hF' t).symm ▸ hSN') hR hG' hB₃
      hB' hfix₃ hfix' ((hF' 0).symm ▸ hT₃') ((hF' 1).symm ▸ hT₂)) hU₃ hU₂)

/-- **Extension across curves.** A function of ribbon graphs with one value on the two ends of
every loose move in `W` with ends off `A` is, on the graphs off `A`, the restriction of a function
invariant under all loose moves in `W`. -/
theorem exists_extension :
    ∃ F : InManifold C o → X, (∀ T T', IsLooseMove W T T' → F T = F T') ∧
      ∀ T, T.support ⊆ W \ A → F T = f T := by
  classical
  refine ⟨fun T => if h : ∃ y, IsNearValue W A f T y then h.choose else f T, ?_, fun T hT => ?_⟩
  · rintro T T' ⟨ψ, N, F, hψ, hF, h0, h1⟩
    have hFN : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ N ∩ ψ ⁻¹' W := fun t ht x hx =>
      ⟨(hF t ht).1 hx, (hF t ht).2 (mem_image_of_mem ψ hx)⟩
    have hVo : IsOpen (N ∩ ψ ⁻¹' W) :=
      hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hW
    have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    obtain ⟨G₀, B₀, hG₀, -, hB₀, hfix₀, -, T₀, hT₀, hU₀⟩ := exists_nearMove hU hγ hA hψ
      (F.isLoose 0 hz) hVo Subset.rfl (hFN 0 hz)
    obtain ⟨G₁, B₁, hG₁, -, hB₁, hfix₁, -, T₁, hT₁, hU₁⟩ := exists_nearMove hU hγ hA hψ
      (F.isLoose 1 ho) hVo Subset.rfl (hFN 1 ho)
    have n0 : IsNearValue W A f T (f T₀) := ⟨ψ, N, _, G₀, B₀, T₀, hψ, F.isLoose 0 hz, hFN 0 hz,
      h0, hG₀, hB₀, hfix₀, hT₀, hU₀, rfl⟩
    have n1 : IsNearValue W A f T' (f T₁) := ⟨ψ, N, _, G₁, B₁, T₁, hψ, F.isLoose 1 ho, hFN 1 ho,
      h1, hG₁, hB₁, hfix₁, hT₁, hU₁, rfl⟩
    have e : f T₀ = f T₁ := hkey _ _
      (exists_isLooseMove_of_moves hψ F hFN hG₀ hG₁ hB₀ hB₁ hfix₀ hfix₁ hT₀ hT₁) hU₀ hU₁
    simp only [dif_pos (⟨_, n0⟩ : ∃ y, IsNearValue W A f T y),
      dif_pos (⟨_, n1⟩ : ∃ y, IsNearValue W A f T' y)]
    exact ((IsNearValue.unique hW hU hγ hA hkey (Exists.choose_spec _) n0).trans e).trans
      (IsNearValue.unique hW hU hγ hA hkey n1 (Exists.choose_spec _))
  · dsimp only
    split
    · next h =>
      obtain ⟨ψ, N, S, G, B, T', hψ, hS, hSN, hfig, -⟩ := id h.choose_spec
      refine IsNearValue.unique hW hU hγ hA hkey h.choose_spec ⟨ψ, N, S, fun _ _ x => x, ∅, T,
        hψ, hS, hSN, hfig, isMove_id, empty_subset _, fun _ _ _ _ => rfl, ?_, hT, rfl⟩
      rw [LooseFamily.move_id S fun _ => rfl]
      exact hfig
    · rfl

end LatticeConjectures.Removal
