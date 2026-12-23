import Canon.Lemmas.InfinityCat.Limits.FunctorLimit
import Canon.Lemmas.InfinityCat.PointwiseFinal
import Canon.Lemmas.InfinityCat.Stable.ExactCriterion
import Canon.Lemmas.InfinityCat.Stable.IndOfRightExact
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.StableDiagrams

/-!
# Spectrum diagrams of left exact functors

A map `e : T ⊗ W ⟶ S` out of a stable `∞`-category that carries, for each `t`, zero objects to
terminal objects and pullback squares to pullback squares is the value at `((0, 0), 1)` of a map
`k : T ⊗ W ⟶ spectrumDiagrams S`: the one obtained by following a spectrum diagram of endomaps of
`W` starting at the identity.  Its other values are `e` after right exact endomaps of `W`, so `k`
keeps whatever is tested vertex by vertex and is kept by these endomaps and by `e`.

See more: Lurie, *Higher algebra*, Proposition 1.4.2.22 and Corollary 1.4.2.23.

## Main results

* `InfinityFoundations.exists_suspensionDiagram`: the family of endomaps.
* `InfinityFoundations.exists_exactLift`: the lift.
* `InfinityFoundations.isPullbackSquare_spectrumDiagrams_of_evalAt`: pullback squares of spectrum
  diagrams are detected vertex by vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

namespace InfinityCat

variable {C D K : SSet.{u}}

/-- A zero vertex of the maps into a stable ∞-category is one at every vertex. -/
theorem isZeroVertex_evalAt_app (hC : IsStableCategory C) {v : ((ihom K).obj C) _⦋0⦌}
    (hv : IsZeroVertex ((ihom K).obj C) v) (k : K _⦋0⦌) :
    IsZeroVertex C ((SSet.evalAt C k).app _ v) := by
  have := hC.quasicategory
  obtain ⟨c, hc⟩ := hC.exists_zero
  let v₀ := homVertexEquiv K C (SSet.const c)
  have hv₀ : ∀ l, IsZeroVertex C ((SSet.evalAt C l).app _ v₀) := fun l => by
    rwa [show (SSet.evalAt C l).app _ v₀ = c from
      (evalAt_app_diagramVertex (SSet.const c) l).trans (SSet.const_app_vertex c l)]
  obtain ⟨e⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 hv.2).nonempty_edge v₀
  obtain ⟨I⟩ := (IsStronglyInitial.isInvertibleEdge
    (isStronglyInitial_of_isHomInitial (isZeroVertex_of_evalAt hv₀).1)
    (isStronglyInitial_of_isHomInitial hv.1) e).nonempty_invStruct
  have J := I.map (SSet.evalAt C k)
  exact ⟨((isStronglyInitial_of_isHomInitial (hv₀ k).1).of_invStruct J).isHomInitial,
    (isStronglyFinal_iff_isHomTerminal _).1 (((isStronglyFinal_iff_isHomTerminal _).2
      (hv₀ k).2).of_edge_from (isInvertibleEdge_of_invStruct J))⟩

/-- A right exact map of stable ∞-categories keeps zero objects. -/
theorem isZeroVertex_app_of_isRightExact (hC : IsStableCategory C) (hD : IsStableCategory D)
    {F : C ⟶ D} (hF : IsRightExact F) {z : C _⦋0⦌} (hz : IsZeroVertex C z) :
    IsZeroVertex D (F.app _ z) := by
  have := hC.quasicategory
  have := hD.quasicategory
  exact isZeroVertex_of_isStronglyInitial hD.exists_zero
    (isStronglyInitial_app_of_isRightExact hF (isStronglyInitial_of_isHomInitial hz.1))

/-- A right exact map of stable ∞-categories keeps pullback squares. -/
theorem isPullbackSquare_comp_of_isRightExact (hC : IsStableCategory C) (hD : IsStableCategory D)
    {F : C ⟶ D} (hF : IsRightExact F) (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ F))
      ((unitSquareTriangle 1 0).map (z ≫ F)) := by
  have := hC.quasicategory
  have := hD.quasicategory
  rw [isPullbackSquare_iff_isPushoutSquare_of_stable hD, isPushoutSquare_iff_squareSpan]
  rw [isPullbackSquare_iff_isPushoutSquare_of_stable hC, isPushoutSquare_iff_squareSpan] at hz
  have h := (isRightExact_iff_isColimitCocone F).1 hF _ _ _ hz
  simp only [Category.assoc] at h
  exact h

end InfinityCat

namespace InfinityFoundations

open InfinityCat (Band)

variable {S T W : SSet.{u}}

/-- **A stable ∞-category has a family of right exact endomaps that forms a spectrum diagram at
every object and starts at the identity**, the iterated suspensions. -/
theorem exists_suspensionDiagram (hW : IsStableCategory W) :
    ∃ Φ : (nerve Band.{u} ⊗ Δ[1]) ⊗ W ⟶ W,
      lift (SSet.const ((ι₁ : nerve Band.{u} ⟶ nerve Band.{u} ⊗ Δ[1]).app _
          (staircaseToBand.app _ (staircaseVertex 0)))) (𝟙 W) ≫ Φ = 𝟙 W ∧
        (∀ j, SSet.IsRightExact (lift (SSet.const j) (𝟙 W) ≫ Φ)) ∧
        ∀ w : W _⦋0⦌,
          diagramVertex (lift (𝟙 _) (SSet.const w) ≫ Φ) ∈ (spectrumDiagrams W).obj (op ⦋0⦌) := by
  have := hW.quasicategory
  have hY := InfinityCat.isStableCategory_ihom W hW
  have := hY.quasicategory
  have hfc := InfinityCat.hasFiniteColimits_of_stable hW
  obtain ⟨G, hG, hG₀⟩ := exists_spectrumDiagram_of_stable hY (diagramVertex (𝟙 W))
  let F : (nerve Band.{u} ⊗ Δ[1] : SSet.{u}) _⦋0⦌ → (W ⟶ W) := fun j =>
    homOfVertex ((homOfVertex G).app _ j)
  have hid : SSet.IsRightExact (𝟙 W) :=
    InfinityCat.isRightExact_of_map_pullbackSquares hW hW _
      (fun z hz => InfinityCat.isStronglyInitial_of_isHomInitial hz.1) fun w hw => by
        rwa [Category.comp_id]
  have hz0 : ∀ v, IsZeroVertex ((ihom W).obj W) v → SSet.IsRightExact (homOfVertex v) :=
    fun v hv => (InfinityCat.isRightExact_and_isStronglyInitial_of_values hfc fun d =>
      InfinityCat.isStronglyInitial_of_isHomInitial
        (InfinityCat.isZeroVertex_evalAt_app hW hv d).1).1
  have hF : ∀ j, SSet.IsRightExact (F j) :=
    spectrumDiagrams.value_mem hY hG {v | SSet.IsRightExact (homOfVertex v)} hz0
      (fun z h₀₁ h₁₀ hz h₀₀ => by
        rw [InfinityCat.isPushoutSquare_iff_squareSpan] at hz
        refine InfinityCat.isRightExact_of_isColimitCocone hfc hz fun l => ?_
        obtain ⟨⟨a, b⟩, hl⟩ := l
        rw [ι₀_comp_assoc, reassoc_of% InfinityCat.ι₀_squareCollapse]
        change SSet.IsRightExact (homOfVertex (z.app _ (a, b)))
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
        obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
        fin_cases i <;> fin_cases j
        · exact h₀₀
        · exact hz0 _ h₀₁
        · exact hz0 _ h₁₀
        · exact (hl.elim (fun h => Fin.zero_ne_one (h 0).symm)
            fun h => Fin.zero_ne_one (h 0).symm).elim)
      (show SSet.IsRightExact (homOfVertex _) by rwa [hG₀, homOfVertex_diagramVertex_eq])
  let Φ : (nerve Band.{u} ⊗ Δ[1]) ⊗ W ⟶ W :=
    lift (snd _ _) (fst _ _ ≫ homOfVertex G) ≫ (ihom.ev W).app W
  have hval : ∀ j, lift (SSet.const j) (𝟙 W) ≫ Φ = F j := fun j => by
    rw [show F j = lift (𝟙 W) (SSet.const ((homOfVertex G).app _ j)) ≫ (ihom.ev W).app W from
      InfinityCat.homOfVertex_eq_lift_ev _]
    simp only [Φ, comp_lift_assoc, lift_fst_assoc, lift_snd, SSet.const_comp]
  refine ⟨Φ, ?_, fun j => hval j ▸ hF j, fun w => ?_⟩
  · rw [hval]
    simp only [F]
    rw [hG₀, homOfVertex_diagramVertex_eq]
  have hx : lift (𝟙 _) (SSet.const w) ≫ Φ = homOfVertex G ≫ evalAt W w := by
    simp only [Φ, evalAt, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.comp_id,
      Category.id_comp, SSet.comp_const]
  obtain ⟨hterm, hsq⟩ := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hG
  have hz : ∀ v, IsHomTerminal ((ihom W).obj W) v → IsHomTerminal W ((evalAt W w).app _ v) :=
    fun v hv =>
      (InfinityCat.isZeroVertex_evalAt_app hW (isZeroVertex_of_isHomTerminal hY hv) w).2
  rw [spectrumDiagrams, InfinityCat.vertex_mem_fullSubcomplex_iff]
  change (∀ p, IsHomTerminal W ((homOfVertex (diagramVertex _)).app _ _)) ∧ _
  rw [homOfVertex_diagramVertex_eq, hx]
  refine ⟨fun p => hz _ (hterm p), fun n => ?_⟩
  obtain ⟨h₀₁, h₁₀, hn⟩ := hsq n
  refine ⟨hz _ h₀₁, hz _ h₁₀, ?_⟩
  rw [← Category.assoc]
  exact (InfinityCat.isPullbackSquare_iff_evalAt hW _ (fun l =>
    InfinityCat.isZeroVertex_evalAt_app hW (isZeroVertex_of_isHomTerminal hY h₀₁) l)).1 hn w

/-- **A family of left exact maps lifts to spectrum diagrams along a family of endomaps that forms
a spectrum diagram at every object.** -/
theorem exists_lift_spectrumDiagrams (hW : IsStableCategory W)
    {Φ : (nerve Band.{u} ⊗ Δ[1]) ⊗ W ⟶ W}
    (hΦ : ∀ w : W _⦋0⦌,
      diagramVertex (lift (𝟙 _) (SSet.const w) ≫ Φ) ∈ (spectrumDiagrams W).obj (op ⦋0⦌))
    (e : T ⊗ W ⟶ S)
    (hzero : ∀ (t : T _⦋0⦌) (z : W _⦋0⦌), IsZeroVertex W z →
      IsHomTerminal S (e.app _ (t, z)))
    (hpb : ∀ (t : T _⦋0⦌) (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ W),
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
        IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ lift (SSet.const t) (𝟙 W) ≫ e))
          ((unitSquareTriangle 1 0).map (z ≫ lift (SSet.const t) (𝟙 W) ≫ e))) :
    ∃ k : T ⊗ W ⟶ (spectrumDiagrams S : SSet.{u}),
      k ≫ (spectrumDiagrams S).ι =
          curry (lift (snd _ _ ≫ fst T W) (lift (fst _ _) (snd _ _ ≫ snd T W) ≫ Φ) ≫ e) ∧
        ∀ j, k ≫ (spectrumDiagrams S).ι ≫ evalAt S j =
          T ◁ (lift (SSet.const j) (𝟙 W) ≫ Φ) ≫ e := by
  let Ψ : (nerve Band.{u} ⊗ Δ[1]) ⊗ (T ⊗ W) ⟶ S :=
    lift (snd _ _ ≫ fst T W) (lift (fst _ _) (snd _ _ ≫ snd T W) ≫ Φ) ≫ e
  have hmem : ∀ x, (curry Ψ).app _ x ∈ (spectrumDiagrams S).obj (op ⦋0⦌) := by
    rintro ⟨t, w⟩
    let et : W ⟶ S := lift (SSet.const t) (𝟙 W) ≫ e
    have hx : homOfVertex ((curry Ψ).app _ (t, w)) =
        (lift (𝟙 _) (SSet.const w) ≫ Φ) ≫ et := by
      refine (homOfVertex_curry_app Ψ (t, w)).trans ?_
      simp only [Ψ, et, comp_lift_assoc, lift_fst, lift_snd_assoc, Category.comp_id,
        SSet.comp_const, Category.assoc]
      exact congrArg₂ (fun a b => lift a (lift (𝟙 _) b ≫ Φ) ≫ e)
        (SSet.const_comp _ _) (SSet.const_comp _ _)
    obtain ⟨hterm, hsq⟩ := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (hΦ w)
    rw [homOfVertex_diagramVertex_eq] at hterm hsq
    have hz : ∀ v, IsHomTerminal W v → IsHomTerminal S (et.app _ v) := fun v hv => by
      change IsHomTerminal S (e.app _ ((SSet.const (X := W) t).app _ v, v))
      rw [SSet.const_app_vertex]
      exact hzero t _ (isZeroVertex_of_isHomTerminal hW hv)
    rw [spectrumDiagrams, InfinityCat.vertex_mem_fullSubcomplex_iff]
    refine ⟨fun p => ?_, fun n => ?_⟩
    · rw [hx]
      exact hz _ (hterm p)
    obtain ⟨h₀₁, h₁₀, hn⟩ := hsq n
    rw [hx]
    refine ⟨hz _ h₀₁, hz _ h₁₀, ?_⟩
    rw [← Category.assoc]
    exact hpb t _ hn
  refine ⟨Subcomplex.lift (curry Ψ) (InfinityCat.range_le_fullSubcomplex _ fun x => ?_),
    Subcomplex.lift_ι _ _, fun j => ?_⟩
  · exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (hmem x)
  · refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ evalAt S _) (Subcomplex.lift_ι _ _))).trans ?_
    rw [InfinityCat.comp_evalAt, MonoidalClosed.uncurry_curry,
      show T ◁ (lift (SSet.const j) (𝟙 W) ≫ Φ) =
        lift (fst T W) (snd T W ≫ lift (SSet.const j) (𝟙 W) ≫ Φ) by ext <;> simp]
    simp only [Ψ, comp_lift_assoc, lift_fst, lift_snd_assoc, Category.id_comp, Category.comp_id,
      SSet.comp_const]

/-- **A family of left exact maps out of a stable ∞-category lifts to spectrum diagrams.**  The
values of the lift are the family after right exact endomaps. -/
theorem exists_exactLift (hW : IsStableCategory W) (e : T ⊗ W ⟶ S)
    (hzero : ∀ (t : T _⦋0⦌) (z : W _⦋0⦌), IsZeroVertex W z →
      IsHomTerminal S (e.app _ (t, z)))
    (hpb : ∀ (t : T _⦋0⦌) (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ W),
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
        IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ lift (SSet.const t) (𝟙 W) ≫ e))
          ((unitSquareTriangle 1 0).map (z ≫ lift (SSet.const t) (𝟙 W) ≫ e))) :
    ∃ (k : T ⊗ W ⟶ (spectrumDiagrams S : SSet.{u}))
      (F : (nerve Band.{u} ⊗ Δ[1] : SSet.{u}) _⦋0⦌ → (W ⟶ W)),
      k ≫ (spectrumDiagrams S).ι ≫ evalAt S
          ((ι₁ : nerve Band.{u} ⟶ nerve Band.{u} ⊗ Δ[1]).app _
            (staircaseToBand.app _ (staircaseVertex 0))) = e ∧
        (∀ j, SSet.IsRightExact (F j)) ∧
        ∀ j, k ≫ (spectrumDiagrams S).ι ≫ evalAt S j = T ◁ F j ≫ e := by
  obtain ⟨Φ, hΦ₀, hΦr, hΦm⟩ := exists_suspensionDiagram hW
  obtain ⟨k, -, hk⟩ := exists_lift_spectrumDiagrams hW hΦm e hzero hpb
  refine ⟨k, fun j => lift (SSet.const j) (𝟙 W) ≫ Φ, ?_, hΦr, hk⟩
  rw [hk, hΦ₀, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A square of spectrum diagrams that is a pullback square at every vertex is one. -/
theorem isPullbackSquare_spectrumDiagrams_of_evalAt [Quasicategory S]
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (spectrumDiagrams S : SSet.{u}))
    (hz : ∀ j, IsPullbackSquare
      ((unitSquareTriangle 0 1).map (z ≫ (spectrumDiagrams S).ι ≫ evalAt S j))
      ((unitSquareTriangle 1 0).map (z ≫ (spectrumDiagrams S).ι ≫ evalAt S j))) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have : Quasicategory (spectrumDiagrams S : SSet.{u}) :=
    inferInstanceAs (Quasicategory (InfinityCat.fullSubcomplex _ _ : SSet.{u}))
  rw [InfinityCat.isPullbackSquare_iff_isFinalCone]
  refine InfinityCat.IsFinalCone.of_isFullInclusion (i := (spectrumDiagrams S).ι)
    (SSet.isFullInclusion_fullSubcomplex _) (InfinityCat.isFinalCone_of_evalAt fun j => ?_)
  have h := (InfinityCat.isPullbackSquare_iff_isFinalCone _).1 (hz j)
  simp only [Category.assoc]
  exact h

end InfinityFoundations
