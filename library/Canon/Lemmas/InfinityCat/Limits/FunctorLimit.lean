import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Limits.SectionLimit
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Limit cones in quasicategories of functors and in full subcategories

A full inclusion reflects cones that are final over their diagrams.  In a quasicategory `E` a
cone that is final over its diagram is final over the map from cones to diagrams, the point being
the base of a coCartesian fibration; hence a cone in the quasicategory of maps `X ⟶ E` is final
as soon as its value at every vertex of `X` is (Lurie, *Higher topos theory*, Corollary 5.1.2.3,
dualised).

## Main results

* `InfinityCat.IsFinalCone.of_isFullInclusion`: full inclusions reflect final cones.
* `InfinityCat.relativeLimitCones.isFinalOver_toDiagrams_terminalFrom`: limit cones are final over
  diagrams.
* `InfinityCat.isFinalCone_of_evalAt`: the criterion in quasicategories of functors.
* `InfinityCat.exists_isFinalCone_evalAt`: existence, vertex by vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {S X E L : SSet.{u}}

/-- A full inclusion reflects cones that are final over their diagrams. -/
theorem IsFinalCone.of_isFullInclusion {i : S ⟶ X} (hi : IsFullInclusion i)
    {h : L ⊗ Δ[1] ⟶ S} {x : S _⦋0⦌} (hh : IsFinalCone (h ≫ i) (i.app _ x)) :
    IsFinalCone h x := by
  intro n G e h₀ h₁ hG he
  obtain ⟨F, w, hF, hw, hF₀, hF₁⟩ := hh n (G ≫ i) (e ≫ i)
    (by rw [reassoc_of% h₀]) (by rw [reassoc_of% h₁])
    (by rw [← Category.assoc, hG])
    (congrArg (i.app _) he)
  have hbd : ∀ y : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun y => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  have hwi : ∀ y : (Δ[n + 1] : SSet.{u}) _⦋0⦌, ∃ s, i.app _ s = w.app _ y := fun y =>
    ⟨e.app _ ⟨y, hbd y⟩,
      (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ X => φ.app _ ⟨y, hbd y⟩) hw).symm⟩
  obtain ⟨w', hw'⟩ := hi.exists_lift w hwi
  obtain ⟨F', hF'⟩ := hi.exists_lift F fun y => by
    obtain ⟨⟨l, z⟩, t⟩ := y
    obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective t
    fin_cases j
    · obtain ⟨s, hs⟩ := hwi z
      refine ⟨s, hs.trans ?_⟩
      exact ((congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ X => φ.app _ (l, z)) hF₀).symm.trans
        (congrArg (F.app (op ⦋0⦌)) (Prod.ext rfl (const_app_vertex (X := (L ⊗ Δ[n + 1] : SSet.{u}))
          (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) (l, z)))))
    · refine ⟨(ι₁ ≫ h).app _ l, ?_⟩
      exact ((congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ X => φ.app _ (l, z)) hF₁).symm.trans
        (congrArg (F.app (op ⦋0⦌)) (Prod.ext rfl (const_app_vertex (X := (L ⊗ Δ[n + 1] : SSet.{u}))
          (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) (l, z)))))
  have := hi.mono
  refine ⟨F', w', ?_, ?_, ?_, ?_⟩ <;> rw [← cancel_mono i] <;> simp only [Category.assoc]
  · rw [hF', hF]
  · rw [hw', hw]
  · rw [hF', hw', hF₀]
  · rw [hF', hF₁]

/-- The map of a quasicategory to the point is a coCartesian fibration. -/
theorem isCoCartesianFibration_terminalFrom [Quasicategory E] :
    IsCoCartesianFibration (terminal.from E) := by
  refine ⟨(quasicategory_iff_of_isTerminal (terminal.from E) terminalIsTerminal).1 inferInstance,
    fun x f _ => ⟨E.σ 0 x, δ_comp_σ_succ_apply (i := 0) x, ?_, fun n σ₀ τ _ hσ₀ => ?_⟩⟩
  · exact SSet.yonedaEquiv.symm.injective (terminal.hom_ext _ _)
  · obtain ⟨σ, hσ, -⟩ := HomInitial.isCoCartesianEdge_degenerate (X := E) rfl n σ₀
      (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _) hσ₀
    exact ⟨σ, hσ, terminal.hom_ext _ _⟩

/-- A cone that is final over its diagram is, as a cone over the point, final over the
diagrams. -/
theorem relativeLimitCones.isFinalOver_toDiagrams_terminalFrom [Quasicategory E]
    {z : (relativeLimitCones (terminal.from E) L) _⦋0⦌}
    (hz : IsFinalCone (coneAt z) (apexAt z)) :
    IsFinalOver (toDiagrams (terminal.from E) L) z := by
  have : Quasicategory (⊤_ SSet.{u}) := by
    rw [quasicategory_iff_innerFibration, innerFibration_iff,
      Subsingleton.elim (terminal.from (⊤_ SSet.{u})) (𝟙 _)]
    exact innerFibrations.id_mem _
  refine isFinalOver_toDiagrams isCoCartesianFibration_terminalFrom z fun s h x hh hx => ?_
  refine IsFinalCone.of_isFullInclusion (i := (fibre (terminal.from E) s).ι)
    ⟨inferInstance, fun f _ => ⟨Subcomplex.lift f
      (range_le_fibre _ s f (terminal.hom_ext _ _)), Subcomplex.lift_ι _ _⟩⟩ ?_
  rw [hh, show (fibre (terminal.from E) s).ι.app _ x = apexAt z from hx]
  exact hz

/-- A cone that is final over the diagrams, as a cone over the point, is final over its
diagram. -/
theorem relativeLimitCones.isFinalCone_of_isFinalOver
    {z : (relativeLimitCones (terminal.from E) L) _⦋0⦌}
    (hz : IsFinalOver (toDiagrams (terminal.from E) L) z) :
    IsFinalCone (coneAt z) (apexAt z) := by
  intro n G e h₀ h₁ hG he
  obtain ⟨σ, hσ, hσe⟩ := relativeLimitCones.exists_hom (p := terminal.from E) G e h₀
    (terminal.hom_ext _ _)
  obtain ⟨τ, hτ, -⟩ := relativeDiagrams.exists_hom (p := terminal.from E) (L := L)
    (fst L Δ[n + 1] ≫ ι₁ ≫ coneAt z) (terminal.from _) (terminal.hom_ext _ _)
  obtain ⟨l, hl, hlτ⟩ := hz n σ τ (by
    refine relativeDiagrams.hom_ext ?_ (terminal.hom_ext _ _)
    rw [diagram_comp_toDiagrams, hσ, relativeDiagrams.diagram_natural, hτ, h₁]
    rfl) (by
    refine vertex_ext ?_ ?_
    · rw [coneAt_app, hσ, hG]
    · exact (congrArg (fun φ => φ.app _ (boundaryVertex n (Fin.last (n + 1)))) hσe).trans he)
  refine ⟨cone l, apex l, by rw [← cone_natural, hl, hσ], by rw [← hσe, ← hl]; exact
    (Category.assoc _ _ _).symm, ι₀_cone l, ?_⟩
  rw [← diagram_comp_toDiagrams, hlτ, hτ]

/-- **A cone of functors is final over its diagram if its values are.** -/
theorem isFinalCone_of_evalAt [Quasicategory E] {h : L ⊗ Δ[1] ⟶ (ihom X).obj E}
    {x : ((ihom X).obj E) _⦋0⦌}
    (hk : ∀ k : X _⦋0⦌, IsFinalCone (h ≫ SSet.evalAt E k) ((SSet.evalAt E k).app _ x)) :
    IsFinalCone h x := by
  let u₀ : X ⟶ ⊤_ SSet.{u} := terminal.from X
  let i := (sections (terminal.from E) u₀).ι
  have hall : ∀ {T : SSet.{u}} (f : T ⟶ (ihom X).obj E),
      f ≫ (ihom X).map (terminal.from E) = const (homVertexEquiv X _ u₀) := fun f => by
    refine MonoidalClosed.uncurry_injective (terminal.hom_ext _ _)
  let h' := Subcomplex.lift h (range_le_fibre ((ihom X).map (terminal.from E)) _ h (hall h))
  let x' : (sections (terminal.from E) u₀ : SSet.{u}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fibre_iff _ _ _).2 (SSet.yonedaEquiv.symm.injective
      (MonoidalClosed.uncurry_injective (terminal.hom_ext _ _)))⟩
  have : IsIso i :=
    ⟨Subcomplex.lift (𝟙 _) (range_le_fibre _ _ _ (hall _)),
      by rw [← cancel_mono i, Category.assoc]; erw [Subcomplex.lift_ι]; simp,
      Subcomplex.lift_ι _ _⟩
  have hs : IsFinalCone h' x' := isFinalCone_sections fun k z hzc hza =>
    relativeLimitCones.isFinalOver_toDiagrams_terminalFrom (by
      have hc : relativeLimitCones.coneAt z = h ≫ SSet.evalAt E k := by
        rw [hzc, Subcomplex.lift_ι, SSet.evalAt, MonoidalClosed.uncurry_eq, ← Category.assoc,
          ← Category.assoc]
        congr 1
      have hy : relativeLimitCones.apexAt z = (SSet.evalAt E k).app _ x := by
        refine hza.trans ?_
        rw [SSet.evalAt_app_eq_homOfVertex_app]
        exact congrArg (fun φ : X ⟶ E => φ.app _ k) ((Equiv.symm_apply_eq _).2
          ((diagramVertex_homOfVertex_eq x).symm.trans (by
            apply Functor.functorHom_ext
            intro _ _
            rfl)))
      rw [hc, hy]
      exact hk k)
  refine IsFinalCone.of_isFullInclusion (i := inv i) ⟨inferInstance, fun f _ =>
    ⟨f ≫ i, by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩⟩ ?_
  have e₁ : h ≫ inv i = h' := by rw [IsIso.comp_inv_eq]; exact (Subcomplex.lift_ι _ _).symm
  have e₂ : (inv i).app _ x = x' :=
    congrArg (fun φ : (sections (terminal.from E) u₀ : SSet.{u}) ⟶ _ => φ.app _ x')
      (IsIso.hom_inv_id i)
  rw [e₁, e₂]
  exact hs

/-- **Limits of functors exist vertex by vertex.** -/
theorem exists_isFinalCone_evalAt [Quasicategory E] (q : L ⟶ (ihom X).obj E)
    (hE : ∀ p : L ⟶ E, ∃ (c : L ⊗ Δ[1] ⟶ E) (y : E _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y) :
    ∃ (h : L ⊗ Δ[1] ⟶ (ihom X).obj E) (x : ((ihom X).obj E) _⦋0⦌),
      ι₁ ≫ h = q ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x ∧
        ∀ k : X _⦋0⦌, IsFinalCone (h ≫ SSet.evalAt E k) ((SSet.evalAt E k).app _ x) := by
  choose c y hc₁ hc₀ hc using hE
  let qu : L ⊗ X ⟶ E := lift (snd L X) (fst L X) ≫ MonoidalClosed.uncurry q
  have hw : ∀ w : (relativeDiagrams (terminal.from E) L) _⦋0⦌,
      ∃ z, (relativeLimitCones.toDiagrams (terminal.from E) L).app _ z = w ∧
        IsFinalOver (relativeLimitCones.toDiagrams (terminal.from E) L) z := fun w => by
    let p : L ⟶ E := lift (𝟙 L) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
      relativeDiagrams.diagram (SSet.yonedaEquiv.symm w)
    obtain ⟨g, hg, hgv⟩ := relativeLimitCones.exists_hom (p := terminal.from E)
      (fst L Δ[0] ▷ Δ[1] ≫ c p) (SSet.const (y p))
      (by rw [ι₀_comp_assoc, hc₀, SSet.comp_const, SSet.comp_const]) (terminal.hom_ext _ _)
    refine ⟨g.app _ (SSet.yonedaEquiv (𝟙 _)), ?_,
      relativeLimitCones.isFinalOver_toDiagrams_terminalFrom ?_⟩
    · have e : g ≫ relativeLimitCones.toDiagrams (terminal.from E) L = SSet.yonedaEquiv.symm w := by
        refine relativeDiagrams.hom_ext ?_ (terminal.hom_ext _ _)
        rw [relativeLimitCones.diagram_comp_toDiagrams, hg, ι₁_comp_assoc, hc₁, ← Category.assoc,
          CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
        refine Eq.trans ?_ (Category.id_comp _)
        refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      exact (congrArg (fun φ => φ.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) e).trans
        (SSet.yonedaEquiv_symm_app_id w)
    · rw [relativeLimitCones.coneAt_app, hg, ← Category.assoc, ← comp_whiskerRight, lift_fst,
        id_whiskerRight, Category.id_comp,
        show relativeLimitCones.apexAt (g.app _ (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) = y p from
          congrArg (fun φ => φ.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) hgv |>.trans
            (SSet.yonedaEquiv_const _)]
      exact hc p
  let u₀ : X ⟶ ⊤_ SSet.{u} := terminal.from X
  let i := (sections (terminal.from E) u₀).ι
  have hq : q ≫ (ihom X).map (terminal.from E) = const (homVertexEquiv X _ u₀) :=
    MonoidalClosed.uncurry_injective (terminal.hom_ext _ _)
  obtain ⟨h, x, h₁, h₀, -, hz⟩ :=
    exists_isFinalCone_sections (Subcomplex.lift q (range_le_fibre _ _ q hq)) (Q := fun _ => True)
      fun w => (hw w).imp fun _ hz => ⟨hz.1, hz.2, trivial⟩
  have hk : ∀ k : X _⦋0⦌,
      IsFinalCone ((h ≫ i) ≫ SSet.evalAt E k) ((SSet.evalAt E k).app _ (i.app _ x)) := fun k => by
    obtain ⟨z, hzc, hza, hzf, -⟩ := hz k
    have hc : relativeLimitCones.coneAt z = (h ≫ i) ≫ SSet.evalAt E k := by
      rw [hzc, SSet.evalAt, MonoidalClosed.uncurry_eq, ← Category.assoc, ← Category.assoc]
      congr 1
    have hy : relativeLimitCones.apexAt z = (SSet.evalAt E k).app _ (i.app _ x) := by
      refine hza.trans ?_
      rw [SSet.evalAt_app_eq_homOfVertex_app]
      exact congrArg (fun φ : X ⟶ E => φ.app _ k) ((Equiv.symm_apply_eq _).2
        ((diagramVertex_homOfVertex_eq _).symm.trans (by
          apply Functor.functorHom_ext
          intro _ _
          rfl)))
    rw [← hc, ← hy]
    exact relativeLimitCones.isFinalCone_of_isFinalOver hzf
  refine ⟨h ≫ i, i.app _ x, by rw [reassoc_of% h₁]; exact Subcomplex.lift_ι _ _,
    by rw [reassoc_of% h₀, const_comp], ?_, fun k => ?_⟩
  · exact isFinalCone_of_evalAt fun k => hk k
  · exact hk k

end InfinityCat
