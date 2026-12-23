import Canon.Lemmas.InfinityCat.Filtered.PathFibration
import Canon.Lemmas.InfinityCat.Filtered.Prism
import Canon.Lemmas.InfinityCat.Filtered.Totals
import Canon.Lemmas.CobordismProgram.WeakEquivalenceClasses

/-!
# Finite diagrams in the colimit of a filtered family of left fibrations

Let `g : L ⟶ S` be a left fibration and `z` a left fibration over `(S ⊗ K) ⊗ Δ[1]` whose end `1`
is `L ⊗ K`: a family over `K` of left fibrations over `S` with a cocone to `L`. If `K` is filtered
and over each vertex of `S` the end `0` is weakly equivalent to the whole, a finite diagram in
`L` is the end of a finite diagram of paths starting at one vertex of `K`.

## Main results

* `SSet.Eventual.fibrewiseSolvable_pathEnd`: the problems over vertices of `L` are solvable.
* `SSet.Eventual.exists_lift_pathEnd`: finite diagrams lift.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace SSet.Eventual

/-- Solvability passes along a map of the total spaces over a map of the bases. -/
theorem Solvable.map {X X' B B' K M N : SSet.{u}} {q : X ⟶ B ⊗ K} {q' : X' ⟶ B' ⊗ K}
    (β : B' ⟶ B) (Φ : X' ⟶ X) (hΦ : Φ ≫ q = q' ≫ β ▷ K) {i : M ⟶ N} {v : N ⟶ B'} {k : K _⦋0⦌}
    {u : M ⟶ X'} (h : Solvable q' i v k u) : Solvable q i (v ≫ β) k (u ≫ Φ) := by
  induction h with
  | base w hw =>
    rw [Category.assoc]
    exact .base _ (by rw [Category.assoc, hΦ, reassoc_of% hw, lift_whiskerRight])
  | step e H hH h₀ _ ih =>
    exact .step e (H ≫ Φ) (by rw [Category.assoc, hΦ, reassoc_of% hH, lift_whiskerRight,
      Category.assoc, Category.assoc]) (by rw [← Category.assoc, h₀]) (by rwa [← Category.assoc])

/-- A solvable problem has a solution over some vertex. -/
theorem Solvable.exists_lift {X B K M N : SSet.{u}} {q : X ⟶ B ⊗ K} {i : M ⟶ N} {v : N ⟶ B}
    {k : K _⦋0⦌} {u : M ⟶ X} (h : Solvable q i v k u) :
    ∃ (k' : K _⦋0⦌) (w : N ⟶ X), w ≫ q = lift v (const k') := by
  induction h with
  | base w hw => exact ⟨_, w, hw⟩
  | step _ _ _ _ _ ih => exact ih

/-- Multiplying a pullback square by an object gives a pullback square. -/
theorem isPullback_whiskerRight {P X Y W : SSet.{u}} {f : P ⟶ X} {g : P ⟶ Y} {h : X ⟶ W}
    {i : Y ⟶ W} (sq : IsPullback f g h i) (K : SSet.{u}) :
    IsPullback (f ▷ K) (g ▷ K) (h ▷ K) (i ▷ K) where
  w := by rw [← comp_whiskerRight, sq.w, comp_whiskerRight]
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ lift (sq.lift (s.fst ≫ fst _ _) (s.snd ≫ fst _ _)
      (by simpa using congrArg (· ≫ fst _ _) s.condition)) (s.snd ≫ snd _ _))
    (fun s ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa using (congrArg (· ≫ snd _ _) s.condition).symm)
    (fun s ↦ by apply CartesianMonoidalCategory.hom_ext <;> simp)
    (fun s m h₁ h₂ ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · apply sq.hom_ext <;> simp [← h₁, ← h₂]
      · simp [← h₂])⟩

/-- The map from the point to the unit is a weak equivalence. -/
theorem isWeakEquivalence_toUnit_point :
    HigherCat.IsWeakEquivalence (toUnit (Δ[0] : SSet.{u})) := by
  rw [toUnit_unique (toUnit (Δ[0] : SSet.{u}))
    (IsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀ isTerminalTensorUnit).hom]
  exact HigherCat.isWeakEquivalence_of_isIso _

variable {S L K Z : SSet.{u}} {z : Z ⟶ (S ⊗ K) ⊗ Δ[1]} {g : L ⟶ S} {e : L ⊗ K ⟶ Z}

/-- The end `1` of a left fibration over a cylinder is weakly equivalent to the whole. -/
theorem isWeakEquivalence_end {T Z E : SSet.{u}} {z : Z ⟶ T ⊗ Δ[1]} (hz : leftFibrations z)
    {e : E ⟶ Z} {g : E ⟶ T} (sq : IsPullback e g z ι₁) : HigherCat.IsWeakEquivalence e := by
  obtain ⟨r, her, H, hH₀, hH₁⟩ := exists_retraction_end hz sq
  refine HigherCat.isWeakEquivalence_of_homotopyInverse e r (by rw [her]) ?_
  refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
    (RelativeMorphism.Homotopy.mk H hH₀ hH₁ ?_)).symm
  ext n ⟨⟨x, hx⟩, _⟩
  exact hx.elim

/-- The projection away from a contractible factor is a weak equivalence. -/
theorem isWeakEquivalence_fst_of_contractible (L : SSet.{u}) {K : SSet.{u}}
    (hK : HigherCat.IsWeakEquivalence (toUnit K)) (k : K _⦋0⦌) :
    HigherCat.IsWeakEquivalence (fst L K) := by
  let c : Δ[0] ⟶ K := const k
  have : Mono c := mono_of_mono_fac (show c ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from
    stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hc : HigherCat.IsWeakEquivalence c := hK.of_comp_right (by
    rw [toUnit_unique (c ≫ toUnit K) (toUnit _)]
    exact isWeakEquivalence_toUnit_point)
  have hs : HigherCat.IsWeakEquivalence (L ◁ c) := .of_anodyneExtensions
    ((TangleGeneral.anodyneExtensions_of_isWeakEquivalence hc).whiskerLeft L)
  refine hs.of_comp_left ?_
  rw [whiskerLeft_fst]
  exact CobordismLow.isWeakEquivalence_of_rlp fun i _ ↦ ⟨fun {a b} sq' ↦ ⟨⟨
    { l := lift b (stdSimplex.isTerminalObj₀.from _)
      fac_left := CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst]; exact sq'.w.symm)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
      fac_right := lift_fst _ _ }⟩⟩⟩

/-- When the end `0` is weakly equivalent to the whole and `K` is contractible, the ends of the
paths are weakly equivalent to `L`. -/
theorem isWeakEquivalence_pathEnd_fst (hz : leftFibrations z) (sq : IsPullback e (g ▷ K) z ι₁)
    (hK : HigherCat.IsWeakEquivalence (toUnit K)) (k : K _⦋0⦌)
    (hX : HigherCat.IsWeakEquivalence (pullback.fst z (ι₀ : S ⊗ K ⟶ _))) :
    HigherCat.IsWeakEquivalence (pathEnd z sq ≫ fst L K) := by
  have h₀ : HigherCat.IsWeakEquivalence
      (ι₀ ≫ pathEval (z := z) (𝟙 (pathSpace z)) : pathSpace z ⟶ Z) := by
    have h := pathStart_fst (z := z) (𝟙 (pathSpace z))
    rw [Category.id_comp] at h
    rw [← h]
    exact (CobordismLow.isWeakEquivalence_of_rlp fun i _ ↦ rlp_pathStart hz i ‹_›).comp hX
  have h₁ : HigherCat.IsWeakEquivalence (pathEnd z sq ≫ e) := by
    have h := pathEnd_comp sq (𝟙 (pathSpace z))
    rw [Category.id_comp] at h
    rw [h]
    refine h₀.of_homotopyClass_eq (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (RelativeMorphism.Homotopy.mk (pathEval (z := z) (𝟙 _)) rfl rfl ?_))
    ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim
  exact ((isWeakEquivalence_end hz sq).of_comp_right h₁).comp
    (isWeakEquivalence_fst_of_contractible L hK k)

/-- The problems over the vertices of `L` are solvable when over each vertex of `S` the end `0` is
weakly equivalent to the whole. -/
theorem fibrewiseSolvable_pathEnd (hz : leftFibrations z) (hg : leftFibrations g)
    (sq : IsPullback e (g ▷ K) z ι₁)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hX : ∀ c : S _⦋0⦌, HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd z ((const c : Δ[0] ⟶ S) ▷ K ▷ Δ[1])) ι₀)) :
    FibrewiseSolvable (pathEnd z sq) := by
  intro b M N _ i _ k u hu
  let c := g.app _ b
  let cS : Δ[0] ⟶ S := const c
  let w := cS ▷ K ▷ Δ[1]
  let zc := pullback.snd z w
  have hzc : leftFibrations zc := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback z w) hz
  let gc := pullback.snd g cS
  have hgc : leftFibrations gc := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback g cS) hg
  have : KanComplex (Δ[0] : SSet.{u}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  have := hgc.fibration_of_kanComplex
  have : KanComplex (pullback g cS) :=
    (isFibrant_iff_of_isTerminal gc stdSimplex.isTerminalObj₀).2 inferInstance
  let ec : pullback g cS ⊗ K ⟶ pullback z w :=
    pullback.lift (pullback.fst g cS ▷ K ≫ e) (gc ▷ K ≫ ι₁) (by
      rw [Category.assoc, sq.w, ← comp_whiskerRight_assoc, pullback.condition,
        comp_whiskerRight_assoc, Category.assoc, ι₁_comp])
  have sqc : IsPullback ec (gc ▷ K) zc ι₁ := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback z w)
    rw [pullback.lift_fst, ι₁_comp]
    exact (isPullback_whiskerRight (IsPullback.of_hasPullback g cS) K).paste_horiz sq
  let Φ : pathSpace zc ⟶ pathSpace z :=
    pathMk (pathEval (z := zc) (𝟙 _) ≫ pullback.fst z w) (pathBase zc ≫ cS ▷ K) (by
      rw [Category.assoc, pullback.condition, reassoc_of% (pathEval_comp (z := zc) (𝟙 _)),
        comp_whiskerRight])
  have hΦ : Φ ≫ pathEnd z sq = pathEnd zc sqc ≫ pullback.fst g cS ▷ K := by
    apply sq.hom_ext
    · have h := pathEnd_comp sqc (𝟙 (pathSpace zc))
      rw [Category.id_comp] at h
      have he : ec ≫ pullback.fst z w = pullback.fst g cS ▷ K ≫ e := pullback.lift_fst _ _ _
      rw [Category.assoc, pathEnd_comp, pathEval_pathMk, Category.assoc, ← he,
        reassoc_of% h]
    · rw [Category.assoc, pathEnd_base, pathMk_base, Category.assoc, ← comp_whiskerRight,
        pullback.condition, comp_whiskerRight, ← pathEnd_base sqc, Category.assoc]
  -- the problem lifts to the paths over `c`
  let t : M ⟶ (Δ[0] : SSet.{u}) ⊗ K := lift (stdSimplex.isTerminalObj₀.from M) (const k)
  have ht : u ≫ pathBase z = t ≫ cS ▷ K := by
    rw [← pathEnd_base sq, ← Category.assoc, hu, lift_whiskerRight, lift_whiskerRight,
      const_comp, comp_const]
  let u' : M ⟶ pathSpace zc := pathMk (pullback.lift (pathEval u) (t ▷ Δ[1]) (by
    rw [pathEval_comp, ht, comp_whiskerRight])) t (pullback.lift_snd _ _ _)
  have hu' : u' ≫ Φ = u := by
    apply path_hom_ext
    · rw [← pathEval_naturality, pathEval_pathMk, pathEval_naturality_assoc, Category.comp_id,
        pathEval_pathMk, pullback.lift_fst]
    · rw [Category.assoc, pathMk_base, reassoc_of% (pathMk_base (z := zc)), ht]
  have hKc : HigherCat.IsWeakEquivalence (toUnit K) := by
    have h := CobordismProgram.isWeakEquivalence_of_sSet (isContractible_of_finite_nullhomotopic hK)
    rw [toUnit_unique (toUnit K) (stdSimplex.isTerminalObj₀.from K ≫ toUnit _)]
    exact h.comp isWeakEquivalence_toUnit_point
  let bc : (pullback g cS) _⦋0⦌ := yonedaEquiv (pullback.lift (const b) (𝟙 _)
    (by rw [const_comp, Category.id_comp]))
  have hbc : (const bc : N ⟶ _) ≫ pullback.fst g cS = const b := by
    rw [const_comp]
    refine congrArg const ?_
    rw [← yonedaEquiv_comp, pullback.lift_fst, yonedaEquiv_const]
  have h := (solvable_of_isWeakEquivalence (leftFibrations_pathEnd sqc hzc) hK
    (isWeakEquivalence_pathEnd_fst hzc sqc hKc k (hX c)) (i := i) (v := const bc) (k := k)
    (u := u') ?_).map _ Φ hΦ
  · rwa [hbc, hu'] at h
  · apply CartesianMonoidalCategory.hom_ext
    · apply pullback.hom_ext
      · have h := congrArg (· ≫ fst L K) (congrArg (u' ≫ ·) hΦ)
        simp only [reassoc_of% hu', hu, lift_fst, Category.assoc, whiskerRight_fst] at h
        rw [lift_fst, comp_const] at *
        refine Eq.trans ((Category.assoc _ _ _).trans (Category.assoc _ _ _)) (Eq.trans h.symm ?_)
        rw [← comp_const i bc, Category.assoc, hbc, comp_const]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · have h := congrArg (· ≫ snd L K) (congrArg (u' ≫ ·) hΦ)
      simp only [reassoc_of% hu', hu, lift_snd, Category.assoc, whiskerRight_snd] at h
      rw [lift_snd, Category.assoc]
      exact h.symm

/-- A finite diagram in `L` is the end of a finite diagram of paths over one vertex of `K`. -/
theorem exists_lift_pathEnd (hz : leftFibrations z) (hg : leftFibrations g)
    (sq : IsPullback e (g ▷ K) z ι₁)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hX : ∀ c : S _⦋0⦌, HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd z ((const c : Δ[0] ⟶ S) ▷ K ▷ Δ[1])) ι₀))
    {N : SSet.{u}} [N.Finite] (v : N ⟶ L) :
    ∃ (k : K _⦋0⦌) (w : N ⟶ pathSpace z), w ≫ pathEnd z sq = lift v (const k) := by
  obtain ⟨k, -⟩ := hK (⊥ : (Δ[0] : SSet.{u}).Subcomplex) (Subcomplex.isInitialBot.to K)
  exact ((fibrewiseSolvable_pathEnd hz hg sq hK hX).solvable (leftFibrations_pathEnd sq hz)
    (i := (⊥ : N.Subcomplex).ι) (k := k) (u := Subcomplex.isInitialBot.to _)
    (Subcomplex.isInitialBot.hom_ext _ _)).exists_lift

end SSet.Eventual
