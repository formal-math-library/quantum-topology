import Canon.Lemmas.InfinityCat.CompactObjects.GoodDiagrams
import Canon.Lemmas.InfinityCat.CompactObjects.VertexSquares
import Canon.Lemmas.InfinityCat.Filtered.CompactCriterion
import Canon.Lemmas.InfinityCat.OverSliceRightFibration

/-!
# Compact objects and good vertices

Let `π : K ⟶ C // y` be a lift of a colimit cocone on a small filtered diagram.  If `a` is compact,
every object of the slice over `a` is a good vertex for `π`; conversely `a` is compact if this
holds for every such cocone.  Hence a small diagram of compact objects in the slice factors, up
to a homotopy, through a leg.

## Main results

* `SSet.IsCardinalCompact.isGoodDiagram`: objects over compact objects are good.
* `InfinityCat.isCardinalCompact_of_isGoodDiagram`: the converse.
* `InfinityCat.exists_factor_of_isCardinalCompact`: the factorisation.

See more: Lurie, *Higher topos theory*, Proposition 5.3.4.13.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat

namespace SSet.Eventual

variable {X X' B B' K M N : SSet.{u}} {q : X ⟶ B ⊗ K}

/-- Solvability lifts to a base change. -/
theorem Solvable.lift_of_isPullback {q' : X' ⟶ B' ⊗ K} {Φ : X' ⟶ X} {β : B' ⟶ B}
    (sq : IsPullback Φ q' q (β ▷ K)) {i : M ⟶ N} {v : N ⟶ B'} {v' : N ⟶ B} (hv : v ≫ β = v')
    {k : K _⦋0⦌} {u : M ⟶ X} (h : Solvable q i v' k u) (u' : M ⟶ X')
    (hu' : u' ≫ q' = lift (i ≫ v) (SSet.const k)) (he : u' ≫ Φ = u) : Solvable q' i v k u' := by
  subst hv
  induction h generalizing u' with
  | base w hw =>
    have e : u' = i ≫ sq.lift w (lift v (SSet.const _)) (by rw [hw, lift_whiskerRight]) :=
      sq.hom_ext (by rw [he, Category.assoc, sq.lift_fst])
        (by rw [hu', Category.assoc, sq.lift_snd, comp_lift, comp_const])
    rw [e]
    exact .base _ (sq.lift_snd _ _ _)
  | step e H hH h₀ _ ih =>
    let H' := sq.lift H (lift (fst _ _ ≫ i ≫ v) (snd _ _ ≫ e.toMap))
      (by rw [hH, lift_whiskerRight, Category.assoc, Category.assoc])
    refine .step e H' (sq.lift_snd _ _ _) (sq.hom_ext ?_ ?_) (ih (ι₁ ≫ H') ?_ ?_)
    · rw [Category.assoc, sq.lift_fst, h₀, he]
    · rw [Category.assoc, sq.lift_snd, hu', comp_lift, ι₀_fst_assoc, Edge.ι₀_snd_toMap]
    · rw [Category.assoc, sq.lift_snd, comp_lift, ι₁_fst_assoc, Edge.ι₁_snd_toMap]
    · rw [Category.assoc, sq.lift_fst]

/-- For a left fibration the problems over vertices are solvable as soon as those on boundaries
of simplices are. -/
theorem FibrewiseSolvable.of_cells (hq : leftFibrations q)
    (hcells : ∀ (b : B _⦋0⦌) (d : ℕ) (k : K _⦋0⦌) (u : (∂Δ[d] : SSet.{u}) ⟶ X),
      u ≫ q = lift (SSet.const b) (SSet.const k) →
        Solvable q ∂Δ[d].ι (SSet.const b) k u) :
    FibrewiseSolvable q := by
  intro b M N _ i _ k u hu
  let β : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b
  let q' := pullback.snd q (β ▷ K)
  have hq' : leftFibrations q' := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback q (β ▷ K)) hq
  let v : N ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from N
  let u' : M ⟶ pullback q (β ▷ K) := pullback.lift u (lift (i ≫ v) (SSet.const k))
    (by rw [hu, lift_whiskerRight, Category.assoc, comp_const, comp_const])
  have h := (solvable_of_cells hq' (i := i) (v := v) (k := k) (u := u')
    (fun d σ k z hz => by
      refine Solvable.lift_of_isPullback (IsPullback.of_hasPullback q (β ▷ K))
        (v' := SSet.const b) (comp_const σ b) ?_ z hz rfl
      refine hcells b d k _ ?_
      rw [Category.assoc, pullback.condition, reassoc_of% hz, lift_whiskerRight, Category.assoc,
        comp_const, comp_const])
    (pullback.lift_snd _ _ _)).map β (pullback.fst _ _) pullback.condition
  rwa [comp_const, pullback.lift_fst] at h

end SSet.Eventual

namespace InfinityCat

variable {C K : SSet.{u}} [Quasicategory C] {y : C _⦋0⦌}

/-- The fat slice over an object of a quasicategory is a quasicategory. -/
theorem quasicategory_altSliceOver (y : C _⦋0⦌) :
    Quasicategory (altSliceOver (yonedaEquiv.symm y)) :=
  (LiftsHomotopiesFromOne.altSliceOver_forget y).quasicategory

/-- If `a` is compact, the end `0` of the arrows out of `a` to a colimit cocone is the whole up to
weak equivalence, and so the problems over the arrows to the apex are solvable. -/
theorem fibrewiseSolvable_of_isCardinalCompact {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ)
    [∀ n, Small.{w} (K.obj n)] (hK : SSet.IsCardinalFiltered.{w} κ K) {h : K ⊗ Δ[1] ⟶ C}
    (hy : ι₁ ≫ h = SSet.const y) (hh : InfinityCat.IsColimitCocone h y) {a : C _⦋0⦌}
    (ha : SSet.IsCardinalCompact.{w} κ a) :
    Eventual.FibrewiseSolvable (Eventual.pathEnd (legProj a h) (isPullback_apexIncl a hy)) := by
  obtain ⟨c, hcyl, hapex⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h y rfl hy
  have hc : SSet.IsColimitCocone c := InfinityCat.IsColimitCocone.sset (by rwa [hcyl, hapex])
  have hw := (isWeakEquivalence_legArrows_iff a h c hcyl).1 (ha K inferInstance _ c hK hc)
  refine Eventual.fibrewiseSolvable_pathEnd (leftFibrations_comma_const_snd a _)
    (leftFibrations_comma_const_snd a _) _ (hK.exists_homotopy_const hκ) fun o => ?_
  let w₀ := (SSet.const o : (Δ[0] : SSet.{u}) ⟶ _) ▷ K ▷ Δ[1]
  have e : w₀ = 𝟙 (((Δ[0] : SSet.{u}) ⊗ K) ⊗ Δ[1]) := by
    simp only [w₀, stdSimplex.isTerminalObj₀.hom_ext (SSet.const o) (𝟙 _), id_whiskerRight]
  have : IsIso w₀ := by rw [e]; infer_instance
  have sq₀ := (IsPullback.of_hasPullback (pullback.snd (legProj a h) w₀) ι₀).paste_horiz
    (IsPullback.of_hasPullback (legProj a h) w₀)
  rw [show (ι₀ : (Δ[0] : SSet.{u}) ⊗ K ⟶ _) ≫ w₀ = ι₀ by rw [e, Category.comp_id]] at sq₀
  let i := sq₀.isoPullback
  have hi : pullback.fst (pullback.snd (legProj a h) w₀) ι₀ =
      i.hom ≫ pullback.fst (legProj a h) ι₀ ≫
        (asIso (pullback.fst (legProj a h) w₀)).symm.hom := by
    rw [reassoc_of% sq₀.isoPullback_hom_fst]
    simp
  change HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (legProj a h) w₀) ι₀)
  rw [hi]
  exact (Ulift.isWeakEquivalence_iff_higherCat _).1
    (IsWeakEquivalence.of_iso_comp_iso ((Ulift.isWeakEquivalence_iff_higherCat _).2 hw) i _)

variable [Quasicategory K] (π : K ⟶ altSliceOver (yonedaEquiv.symm y))

omit [Quasicategory C] [Quasicategory K] in
/-- The cocone of a lift to the slice over `y` ends at `y`. -/
theorem ι₁_whiskerRight_cocone :
    ι₁ ≫ π ▷ Δ[1] ≫ altSliceOver.cocone y = SSet.const y := by
  rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]

variable {π} {a : C _⦋0⦌} {g : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌}
  {b : (apexArrows a y) _⦋0⦌}

/-- A solvable problem of paths ending at the edge of `g` gives an eventually solvable problem of
maps out of `g`. -/
theorem eventuallySolvable_of_linked (hb : apexEdge a b = sliceEdge g) {d : ℕ} {k : K _⦋0⦌}
    {w : (∂Δ[d] : SSet.{u}) ⟶
      Eventual.pathSpace (legProj a (π ▷ Δ[1] ≫ altSliceOver.cocone y))}
    (hs : Eventual.Solvable (Eventual.pathEnd _ (isPullback_apexIncl a (ι₁_whiskerRight_cocone π)))
      ∂Δ[d].ι (SSet.const b) k w) :
    ∀ u : (∂Δ[d] : SSet.{u}) ⟶ sliceOver π (SSet.const g : Δ[0] ⟶ _),
      u ≫ sliceOver.proj π _ = SSet.const k →
      AreLinked (sliceEdge g) (vertexSquare u) (pathSquare a w) →
      EventuallySolvable (sliceOver.proj π _) (𝟙 K) ∂Δ[d].ι k u (SSet.const k) := by
  have := quasicategory_altSliceOver y
  induction hs with
  | @base k w₀ hw₀ =>
    intro u hu hl
    have hW := isPathSquare_pathSquare a (ι₁_whiskerRight_cocone π) hw₀
    rw [hb] at hW
    rw [pathSquare_comp] at hl
    obtain ⟨S, hS, hSu, -⟩ := exists_sliceSquare_extension hW ∂Δ[d].ι hl
    obtain ⟨f, hf, rfl⟩ := exists_vertexSquare_eq hS
    have e : ∂Δ[d].ι ≫ f = u :=
      vertexSquare_inj (by rw [Category.assoc, hf, hu, comp_const])
        (by rw [vertexSquare_comp, hSu])
    rw [← e]
    exact EventuallySolvable.of_lift (Category.comp_id _) f hf
  | @step k k' w e H hH h₀ _ ih =>
    intro u hu hl
    rw [comp_const, comp_const] at hH
    have hW := isPathSquare_pathSquare a (ι₁_whiskerRight_cocone π) hH
    rw [hb] at hW
    rw [← h₀, pathSquare_comp] at hl
    have : Mono (ι₀ : (∂Δ[d] : SSet.{u}) ⟶ _ ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst _)
    obtain ⟨S, hS, hSu, hlS⟩ := exists_sliceSquare_extension hW ι₀ hl
    obtain ⟨U, hU, rfl⟩ := exists_vertexSquare_eq hS
    refine EventuallySolvable.step sliceOver.leftFibrations_proj
      ((leftHornInclusions.{u}.rlp).id_mem K) (by rw [hu, comp_const]) (Category.comp_id _) e
      (H := snd _ _ ≫ e.toMap) (U := U) (Category.comp_id _) (Edge.ι₀_snd_toMap _ _)
      (by rw [hU, whiskerRight_snd_assoc]) ?_ ?_
    · exact vertexSquare_inj (by rw [Category.assoc, hU, hu, Edge.ι₀_snd_toMap])
        (by rw [vertexSquare_comp, hSu])
    · rw [Edge.ι₁_snd_toMap]
      refine ih (ι₁ ≫ U) (by rw [Category.assoc, hU, Edge.ι₁_snd_toMap]) ?_
      rw [vertexSquare_comp, pathSquare_comp]
      exact hlS.restrict ι₁

/-- An object of the slice over a compact object is good for a lift of a colimit cocone. -/
theorem _root_.SSet.IsCardinalCompact.isGoodDiagram {κ : Cardinal.{w}}
    (ha : SSet.IsCardinalCompact.{w} κ a) (hκ : Cardinal.aleph0 ≤ κ)
    [∀ n, Small.{w} (K.obj n)] (hK : SSet.IsCardinalFiltered.{w} κ K)
    (hh : InfinityCat.IsColimitCocone (π ▷ Δ[1] ≫ altSliceOver.cocone y) y)
    (hg : (altSliceOver.forget _).app _ g = a) :
    IsGoodDiagram π (SSet.const g : Δ[0] ⟶ altSliceOver (yonedaEquiv.symm y)) := by
  intro d k u v hu hv
  rw [Category.comp_id] at hv
  subst hv
  rw [comp_const] at hu
  obtain ⟨b, hb⟩ := exists_apexEdge_eq (sliceEdge g) ((sliceEdge_app_zero g).trans hg)
    (sliceEdge_app_one g)
  obtain ⟨W, hW, hl⟩ := exists_linked_pathSquare (isSliceSquare_vertexSquare hu)
  rw [← hb] at hW
  obtain ⟨w, rfl, hwE⟩ :=
    exists_pathEnd_of_isPathSquare a (ι₁_whiskerRight_cocone π) hW
  exact eventuallySolvable_of_linked hb
    (fibrewiseSolvable_of_isCardinalCompact hκ hK _ hh ha b _ _ ∂Δ[d].ι k w hwE) u hu hl

omit [Quasicategory K] in
/-- If the objects of the slice over `a` are good, the problems of paths over vertices are
solvable. -/
theorem fibrewiseSolvable_of_isGoodDiagram
    (hgood : ∀ g : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌,
      (altSliceOver.forget _).app _ g = a →
        IsGoodDiagram π (SSet.const g : Δ[0] ⟶ altSliceOver (yonedaEquiv.symm y))) :
    Eventual.FibrewiseSolvable (Eventual.pathEnd
      (legProj a (π ▷ Δ[1] ≫ altSliceOver.cocone y))
      (isPullback_apexIncl a (ι₁_whiskerRight_cocone π))) := by
  refine Eventual.FibrewiseSolvable.of_cells
    (Eventual.leftFibrations_pathEnd _ (leftFibrations_comma_const_snd a _)) fun b d k w hw => ?_
  -- the object of the slice with the edge of `b`
  obtain ⟨g₀, hg₀, hg₀p⟩ := exists_lift_of_cocone (z := y) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)
    (snd _ _ ≫ apexEdge a b) (by rw [ι₀_snd_assoc, const_comp, (apexEdge_app a b).1])
    (by rw [ι₁_snd_assoc, const_comp, (apexEdge_app a b).2])
  let g := yonedaEquiv g₀
  have hgc : (SSet.const g : (Δ[0] : SSet.{u}) ⟶ _) = g₀ :=
    yonedaEquiv.injective (yonedaEquiv_const _)
  have hb : apexEdge a b = sliceEdge g := by
    rw [sliceEdge, hgc, hg₀, lift_snd_assoc, Category.id_comp]
  have hga : (altSliceOver.forget _).app _ g = a := by
    rw [← sliceEdge_app_zero, ← hb, (apexEdge_app a b).1]
  have hW := isPathSquare_pathSquare a (ι₁_whiskerRight_cocone π) hw
  rw [hb] at hW
  obtain ⟨S, hS, hl⟩ := exists_linked_sliceSquare hW
  obtain ⟨u, hu, rfl⟩ := exists_vertexSquare_eq hS
  obtain ⟨k', e, H, U, hH, hH₀, hU, hU₀, f, hf, hfp⟩ :=
    hgood g hga d k u (SSet.const k) (by rw [hu, comp_const]) (Category.comp_id _)
  rw [Category.comp_id] at hH
  subst hH
  rw [whiskerRight_snd_assoc] at hU
  rw [Edge.ι₁_snd_toMap] at hfp
  -- transport the paths along the edge
  have hl₀ : AreLinked (sliceEdge g) ((ι₀ ▷ _) ▷ _ ≫ vertexSquare U) (pathSquare a w) := by
    rwa [← vertexSquare_comp, hU₀]
  have : Mono (ι₀ : (∂Δ[d] : SSet.{u}) ⟶ _ ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst _)
  obtain ⟨W, hW', hWw, hlW⟩ := exists_pathSquare_extension (isSliceSquare_vertexSquare hU) ι₀ hl₀
  rw [← hb] at hW'
  obtain ⟨Hw, rfl, hHw⟩ := exists_pathEnd_of_isPathSquare a (ι₁_whiskerRight_cocone π) hW'
  have hHw₁ : (ι₁ ≫ Hw) ≫ Eventual.pathEnd _ (isPullback_apexIncl a (ι₁_whiskerRight_cocone π)) =
      lift (SSet.const b) (SSet.const k') := by
    rw [Category.assoc, hHw, comp_lift, comp_const, Edge.ι₁_snd_toMap]
  refine .step e Hw (by rw [hHw, comp_const, comp_const])
    (path_ext a (ι₁_whiskerRight_cocone π) (v := SSet.const b) ?_ hw ?_) ?_
  · rw [Category.assoc, hHw, comp_lift, comp_const, Edge.ι₀_snd_toMap]
  · rw [pathSquare_comp, hWw]
  · -- and fill there
    have hl₁ : AreLinked (sliceEdge g) ((∂Δ[d].ι ▷ _) ▷ _ ≫ vertexSquare f)
        (pathSquare a (ι₁ ≫ Hw)) := by
      rw [← vertexSquare_comp, hf, vertexSquare_comp, pathSquare_comp]
      exact hlW.restrict ι₁
    obtain ⟨W₁, hW₁, hW₁w, -⟩ :=
      exists_pathSquare_extension (isSliceSquare_vertexSquare hfp) ∂Δ[d].ι hl₁
    rw [← hb] at hW₁
    obtain ⟨w₁, rfl, hw₁⟩ := exists_pathEnd_of_isPathSquare a (ι₁_whiskerRight_cocone π) hW₁
    have e₁ : ι₁ ≫ Hw = ∂Δ[d].ι ≫ w₁ :=
      path_ext a _ hHw₁ (by rw [Category.assoc, hw₁, comp_lift, comp_const, comp_const])
        (by rw [pathSquare_comp (j := ∂Δ[d].ι), hW₁w])
    rw [e₁]
    exact .base w₁ hw₁

omit [Quasicategory K] in
/-- An object is compact if the objects over it are good for the lifts of all colimit cocones on
small filtered diagrams. -/
theorem isCardinalCompact_of_isGoodDiagram {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ)
    (hgood : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → SSet.IsCardinalFiltered.{w} κ K →
      ∀ (y : C _⦋0⦌) (π : K ⟶ altSliceOver (yonedaEquiv.symm y)),
        InfinityCat.IsColimitCocone (π ▷ Δ[1] ≫ altSliceOver.cocone y) y →
        ∀ g : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌, (altSliceOver.forget _).app _ g = a →
          IsGoodDiagram π (SSet.const g : Δ[0] ⟶ altSliceOver (yonedaEquiv.symm y))) :
    SSet.IsCardinalCompact.{w} κ a := by
  refine isCardinalCompact_of_solvable hκ fun K hKs hK p c hc d σ k u hu => ?_
  have := hK.1
  obtain ⟨π, hπ, -⟩ := exists_lift_of_cocone p (coconeCylinder c) (ι₀_coconeCylinder c)
    (ι₁_coconeCylinder c)
  have hh := isColimitCocone_of_sset hc
  rw [← hπ] at hh
  revert u
  generalize ι₁_coconeCylinder c = hy
  revert hy
  rw [← hπ]
  intro hy u hu
  exact (fibrewiseSolvable_of_isGoodDiagram (π := π) (hgood K hKs hK _ π hh)).solvable
    (Eventual.leftFibrations_pathEnd _ (leftFibrations_comma_const_snd a _)) hu

/-- **Factorisation.**  A diagram with fewer than `κ` cells in the slice over the apex of a colimit
cocone on a small `κ`-filtered diagram, with compact objects below its vertices, is homotopic to
a constant diagram at a leg. -/
theorem exists_factor_of_isCardinalCompact {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    [∀ n, Small.{w} (K.obj n)] (hK : SSet.IsCardinalFiltered.{w} κ K)
    (hh : InfinityCat.IsColimitCocone (π ▷ Δ[1] ≫ altSliceOver.cocone y) y) {N : SSet.{u}}
    (hN : HasCardinalLT (Σ n, N.nonDegenerate n) κ) (q : N ⟶ altSliceOver (yonedaEquiv.symm y))
    (hq : ∀ j : N _⦋0⦌,
      SSet.IsCardinalCompact.{w} κ ((q ≫ altSliceOver.forget _).app _ j)) :
    ∃ (k : K _⦋0⦌) (G : N ⊗ Δ[1] ⟶ altSliceOver (yonedaEquiv.symm y)),
      ι₀ ≫ G = q ∧ ι₁ ≫ G = SSet.const (π.app _ k) := by
  have := quasicategory_altSliceOver y
  have hgood := IsGoodDiagram.of_vertices hK hκ q (fun j => by
    rw [const_comp]
    exact (hq j).isGoodDiagram hκ.aleph0_le hK hh rfl) hN
  obtain ⟨k₀, -⟩ := hK.exists_homotopy_const hκ.aleph0_le (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
    (Subcomplex.isInitialBot.to K)
  have he : ∀ d, IsEmpty ((∂Δ[0] : SSet.{u}).obj d) := fun d => ⟨fun x => by
    have h := x.2
    simp [boundary_zero] at h⟩
  let u : (∂Δ[0] : SSet.{u}) ⟶ sliceOver π q :=
    { app := fun d => ↾fun x => (he d).elim x
      naturality := fun d _ _ => ConcreteCategory.hom_ext _ _ fun x => (he d).elim x }
  obtain ⟨k', e, H, U, hH, -, -, -, f, -, hf⟩ := hgood 0 k₀ u (SSet.const k₀)
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => (he d).elim x) (Category.comp_id _)
  rw [Category.comp_id] at hH
  rw [hH, Edge.ι₁_snd_toMap] at hf
  obtain ⟨G, h₀, h₁, -⟩ := sliceOver.exists_hom_eq f
  refine ⟨k', lift (𝟙 N) (stdSimplex.isTerminalObj₀.from N) ▷ Δ[1] ≫ G, ?_, ?_⟩
  · rw [ι₀_comp_assoc, h₀, lift_fst_assoc, Category.id_comp]
  · rw [ι₁_comp_assoc, h₁, hf, lift_snd_assoc, const_comp, comp_const]

end InfinityCat
