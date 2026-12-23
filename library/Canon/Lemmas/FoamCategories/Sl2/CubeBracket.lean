/-
The homology of a cube of resolutions is the homology of the Khovanov bracket.
-/
import Canon.FoamCategories.Sl2.LinkComplex
import Canon.Lemmas.FoamCategories.Complexes.EmbeddedComplex
import Canon.Lemmas.FoamCategories.Sl2.CubeComparison
import Canon.Lemmas.FoamCategories.Sl2.CubeEdges
import Canon.Lemmas.FoamCategories.Sl2.CompositeCube
import Canon.Lemmas.FoamCategories.Sl2.DiagramCircles

/-!
# Cubes of resolutions and the Khovanov bracket

When the circles of the resolutions are those of the smoothings of a diagram, the morphisms from
the shifted empty web into a cube of resolutions are the chains of the Khovanov bracket, with a
signed sum of its edge maps as the differential.  So they have its homology, with both gradings
moved by the degree of the resolution without 1-smoothings.

## Main results

* `FoamCat.Sl2.nonempty_homology_equiv_bracket`: the homology of a cube of resolutions.
* `FoamCat.Sl2.nonempty_wordComplex_bracket`: the homology of the complex of a closed
  composite.
-/

open CategoryTheory PresentedBicategory MatrixFactorization Diagram Function KhovanovB
open KhovanovB.CubeCommutes (edgeCoeff)
open Bicategory Limits

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {ℓ : Labels m}

/-- The degree of a resolution counts its 1-smoothings. -/
theorem cubeDegree_eq (B : List (Block m)) (σ : ℕ → Bool) :
    cubeDegree B σ = cubeDegree B (fun _ => false) +
      ∑ n ∈ Finset.range (crossingCount B), if σ n then 1 else 0 := by
  induction B generalizing σ with
  | nil => simp [cubeDegree, crossingCount]
  | cons b B ih =>
    rw [cubeDegree, cubeDegree, ih]
    cases b with
    | ladder v => simp [crossingCount, Block.isCrossing, Block.degree]
    | crossing a =>
      have hc : crossingCount (Block.crossing a :: B) = crossingCount B + 1 := by
        simp [crossingCount, Block.isCrossing, List.countP_cons]
      have h1 : crossingCount [Block.crossing a] = 1 := by simp [crossingCount, Block.isCrossing]
      rw [hc, Finset.sum_range_succ', h1]
      simp only [Block.degree, Nat.add_comm 1, Bool.false_eq_true, if_false]
      ring

/-- Edge maps with other names of the circles. -/
theorem edgeCoeff_equiv {X A A' C C' : Type*} [Fintype X] [DecidableEq A] [DecidableEq A']
    (f : X → A) (g : X → C) (e : A ≃ A') (e' : C ≃ C') (p q : X)
    (μ Δ : Bool → Bool → Bool → ℤ) (L : A' → Bool) (L' : C' → Bool) :
    edgeCoeff (e ∘ f) (e' ∘ g) p q μ Δ L L' = edgeCoeff f g p q μ Δ (L ∘ e) (L' ∘ e') := by
  simp [edgeCoeff]

/-- A linear map of chains on coordinates. -/
theorem map_eq_sum_single {A C : Type*} [Fintype A] [DecidableEq A]
    (T : ((A → Bool) → ℤ) →ₗ[ℤ] ((C → Bool) → ℤ)) (F : (A → Bool) → ℤ) (L' : C → Bool) :
    T F L' = ∑ L, F L * T (Pi.single L 1) L' := by
  have hF : F = ∑ L, F L • Pi.single L (1 : ℤ) := by
    funext L
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hF]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **The homology of a cube of resolutions of a diagram is that of its bracket.** -/
theorem nonempty_homology_equiv_bracket (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {w : List (Letter m)}
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) {B : List (Block m)} (hB : Resolves ℓ w B)
    {C : CochainComplex (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ℤ}
    {mat : (Fin (crossingCount B) → Bool) → (Fin (crossingCount B) → Bool) → Cell m}
    (hC : IsWebComplex C (fun s => resolve B (bits s)) (fun s => cubeDegree B (bits s)) mat)
    (hmat : IsCubeMatrix ℓ B mat) (D : PD) (hc : crossingCount B = D.numCrossings)
    (hlines : Nonempty D.Crossing → ∃ line, HasLines w ℓ B D line ∧
      ∀ (s : D.State) (n : ℕ) (ψ : LadderColourings ℓ (resolve B (stateBit s)) ≃ (Fin n → Bool)),
        IsCheckerCube ℓ (resolve B (stateBit s)) ψ → ∃ e, IsCircleLabelling w ℓ B line s ψ e)
    (hcircles : ∀ (s : D.State) (n : ℕ)
      (ψ : LadderColourings ℓ (resolve B (stateBit s)) ≃ (Fin n → Bool)),
      IsCheckerCube ℓ (resolve B (stateBit s)) ψ → Nonempty (D.Circle s ≃ Fin n))
    (h k : ℤ) :
    Nonempty ((((preadditiveCoyoneda.obj (Opposite.op
      (FoamZero.web [] (-k) rfl : FoamZero.obj m (some ℓ) ⟶
        FoamZero.obj m (some ℓ)))).mapHomologicalComplex (ComplexShape.up ℤ)).obj C).homology h ≃+
      bracketHomology ℤ D (h - cubeDegree B fun _ => false)
        (k - cubeDegree B fun _ => false)) := by
  classical
  set δ := cubeDegree B fun _ => false
  let est : D.State ≃ (Fin (crossingCount B) → Bool) :=
    Equiv.arrowCongr (finCongr hc.symm) (Equiv.refl Bool)
  have hbits : ∀ s : D.State, bits (est s) = stateBit s := fun s => funext fun i => by
    by_cases hi : i < crossingCount B
    · rw [show i = (⟨i, hi⟩ : Fin (crossingCount B)).val from rfl, bits_val, stateBit,
        dif_pos (hc ▸ hi)]
      rfl
    · rw [bits_of_le _ (not_lt.1 hi), stateBit, dif_neg (hc ▸ hi)]
  have hres : ∀ σ, wordAct Rung.act (resolve B σ) (some ℓ) = some ℓ := fun σ =>
    (hB.wordAct_resolve σ).trans hw
  have hC' : IsWebComplex C (fun s : D.State => resolve B (stateBit s))
      (fun s => cubeDegree B (stateBit s)) fun s t => mat (est s) (est t) :=
    hC.reindex est (fun s => by rw [hbits]) (fun s => by rw [hbits]) fun _ _ => rfl
  -- coordinates and dotted cups of every resolution
  choose n ψ hψ using fun s : D.State => exists_checkerCube h02 (hres (stateBit s))
  obtain ⟨e, he⟩ : ∃ e : ∀ s, D.Circle s ≃ Fin (n s), ∀ _ : D.Crossing,
      ∃ line, HasLines w ℓ B D line ∧ ∀ s, IsCircleLabelling w ℓ B line s (ψ s) (e s) := by
    by_cases h0 : Nonempty D.Crossing
    · obtain ⟨line, hline, hlab⟩ := hlines h0
      choose e he using fun s => hlab s _ (ψ s) (hψ s)
      exact ⟨e, fun _ => ⟨line, hline, he⟩⟩
    · exact ⟨fun s => (hcircles s _ (ψ s) (hψ s)).some, fun c => absurd ⟨c⟩ h0⟩
  choose q p hcups using fun s => exists_dottedCups Colouring.genericVar_ne
    Colouring.genericVar_add (fun _ => Colouring.eq_zero_of_eval₂_genericVar) h02
    (hres (stateBit s)) (hψ s).isCube
  obtain ⟨A, hwA, hmA, φA, hdA, hA⟩ := id hC'
  choose T hT using fun s t => exists_chainMap (hcups s) (hcups t) h02 (hmA s t).1
  -- the maps of chains along the edges of the cube
  have hest : ∀ (s : D.State) c, est (update s c true) = update (est s) (finCongr hc.symm c) true :=
    fun s c => funext fun i => by
      simp only [est, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq,
        update_apply, Equiv.symm_apply_eq]
  have hflip : ∀ s t, mat (est s) (est t) ≠ 0 → ∃ c, s c = false ∧ t = update s c true :=
    fun s t h' => by
      obtain ⟨c, hs, ht⟩ := hmat.1 _ _ h'
      exact ⟨finCongr hc c, hs, est.injective (ht.trans (hest _ (finCongr hc c)).symm)⟩
  have hzero : ∀ s t, mat (est s) (est t) = 0 → T s t = 0 := fun s t h' => by
    refine LinearMap.ext fun F => (hcups t).stateCell_inj h02 ?_
    simpa [h'] using hT s t F
  have hedge : ∀ s c, s c = false → ∃ u : ℤˣ, T s (update s c true) = (u : ℤ) •
      edgeLin (e s ∘ D.circleOf s) (e (update s c true) ∘ D.circleOf (update s c true))
        (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) := by
    intro s c hs
    obtain ⟨B₁, a, B₂, hsplit, hcount, ε, hε⟩ := hmat.2 (est s) (finCongr hc.symm c) hs
    obtain ⟨line, hline, he⟩ := he c
    obtain ⟨u, hu⟩ := exists_sign_edge h02 hB hsplit hline (c := c) hcount
      (isMergeSplit_of_isPlanar D.isPlanar) hs (he s) (he _) (hcups s) (hcups _)
    refine ⟨ε * u, LinearMap.ext fun F => (hcups _).stateCell_inj h02 ?_⟩
    have h1 := hT s (update s c true) F
    have h2 := Submodule.smul_mem _ (ε : ℤ) (hu F)
    dsimp only at h1
    rw [hest, hε, hbits,
      show (fun i => stateBit s ((finCongr hc.symm c).val + 1 + i)) =
        fun i => stateBit s (crossingCount B₁ + 1 + i) from by rw [hcount],
      mul_smul_comm] at h1
    rw [smul_sub, ← map_smul, smul_smul] at h2
    have h3 := sub_mem h1 h2
    rw [sub_sub_sub_cancel_right] at h3
    simpa using h3
  choose! u hu using hedge
  -- the matrix on enhanced states
  let lab : ∀ y : EnhancedState D, Fin (n y.state) → Bool := fun y => y.label ∘ (e y.state).symm
  let idx : EnhancedState D ≃ Σ s, Fin (n s) → Bool :=
    (EnhancedState.equivSigma D).trans
      (Equiv.sigmaCongrRight fun s => Equiv.arrowCongr (e s) (Equiv.refl Bool))
  let Φ : (∀ s, (Fin (n s) → Bool) → ℤ) →ₗ[ℤ] (EnhancedState D → ℤ) :=
    { toFun := fun F y => F y.state (lab y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hidx : ∀ s L, idx.symm ⟨s, L⟩ = ⟨s, L ∘ e s⟩ := fun s L => rfl
  have hΦ : ∀ F s L, F s L = Φ F (idx.symm ⟨s, L⟩) := fun F s L => by
    simp [Φ, lab, hidx, Function.comp_def]
  let M : EnhancedState D → EnhancedState D → ℤ :=
    fun y z => T y.state z.state (Pi.single (lab y) 1) (lab z)
  have hd : ∀ F z, Φ (totalMap T F) z = ∑ y, Φ F y * M y z := fun F z => by
    rw [← idx.symm.sum_comp, Fintype.sum_sigma]
    show totalMap T F z.state (lab z) = _
    simp only [totalMap, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => (map_eq_sum_single _ _ _).trans ?_
    refine Finset.sum_congr rfl fun L _ => ?_
    simp [Φ, M, lab, hidx, Function.comp_def]
  have hM : ∀ y z, M y z = ∑ c, (if y.state c = false then (u y.state c : ℤ) else 1) *
      edgeIncidence mulCoeff comulCoeff D c y z := fun y z => by
    by_cases h' : ∃ c, y.state c = false ∧ z.state = update y.state c true
    · obtain ⟨c, hs, ht⟩ := h'
      rw [Fintype.sum_eq_single c fun c' hc' => by
        refine mul_eq_zero_of_right _ (if_neg fun hh => hc' ?_)
        by_contra hne
        have := congrFun (hh.2.1.symm.trans ht) c'
        simp [update_of_ne hne, hh.1] at this]
      rw [edgeIncidence_eq_edgeEntry D.isPlanar, if_pos hs]
      obtain ⟨t, L'⟩ := z
      change t = update y.state c true at ht
      subst ht
      show T y.state _ (Pi.single (lab y) 1) _ = _
      rw [hu _ c hs, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, edgeLin_single,
        edgeCoeff_equiv]
      simp only [CubeCommutes.edgeEntry, EnhancedState.equivSigma, Equiv.coe_fn_mk, hs, and_self,
        if_true]
      congr 2 <;> funext i <;> simp [lab]
    · show T y.state z.state _ _ = _
      rw [hzero _ _ (by_contra fun h0 => h' (hflip _ _ h0)), Finset.sum_eq_zero fun c _ =>
        mul_eq_zero_of_right _ (if_neg fun hh => h' ⟨c, hh.1, hh.2.1⟩)]
      rfl
  -- chains of every degree
  choose J hJinj hJrange hJd using fun k => hC'.exists_chains h02 hcups (T := T) hT k
  have hsq : ∀ y z, ∑ x, M y x * M x z = 0 := by
    intro y z
    have hmem : Pi.single y.state (Pi.single (lab y) 1) ∈ chainPiece
        (fun s => cubeDegree B (stateBit s)) n (cubeDegree B (stateBit y.state))
        ((n y.state : ℤ) - 2 * xCount (lab y) + cubeDegree B (stateBit y.state)) := by
      intro s L hL
      obtain rfl : s = y.state := by
        by_contra hne
        simp [hne] at hL
      obtain rfl : L = lab y := by
        by_contra hne
        simp [hne] at hL
      exact ⟨rfl, rfl⟩
    obtain ⟨η, hη⟩ := (hJrange _ _ _).1 hmem
    have h0 : totalMap T (totalMap T (Pi.single y.state (Pi.single (lab y) 1))) = 0 := by
      rw [← hη, ← hJd, ← hJd, Category.assoc, C.d_comp_d, Limits.comp_zero, map_zero]
    have h1 : ∀ x, Φ (totalMap T (Pi.single y.state (Pi.single (lab y) 1))) x = M y x := by
      intro x
      show totalMap T _ x.state (lab x) = _
      simp only [totalMap, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, Finset.sum_apply]
      rw [Fintype.sum_eq_single y.state fun s hs => by simp [hs], Pi.single_eq_same]
    have h2 := hd (totalMap T (Pi.single y.state (Pi.single (lab y) 1))) z
    simp only [h1, h0, map_zero, Pi.zero_apply] at h2
    exact h2.symm
  -- the gradings
  have hdeg : ∀ y : EnhancedState D, cubeDegree B (stateBit y.state) = y.height + δ ∧
      (n y.state : ℤ) - 2 * xCount (lab y) + y.height = y.qDegree := by
    intro y
    constructor
    · rw [cubeDegree_eq, add_comm, EnhancedState.height, Finset.natCast_card_filter, hc,
        Finset.sum_range]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [stateBit]
    · have hx : xCount (lab y) = (Finset.univ.filter fun i => y.label i = true).card := by
        refine (Finset.card_equiv (e y.state) fun i => ?_).symm
        simp [lab]
      have hn : (Finset.univ.filter fun i => y.label i = true).card +
          (Finset.univ.filter fun i => y.label i = false).card = n y.state := by
        have := Fintype.card_congr (e y.state)
        rw [Fintype.card_fin] at this
        rw [← this, ← Finset.card_univ, ← Finset.card_filter_add_card_filter_not
          (s := Finset.univ) fun i => y.label i = true]
        simp
      rw [EnhancedState.qDegree, hx, ← hn]
      push_cast
      ring
  have hpiece : ∀ i, (chainPiece (fun s => cubeDegree B (stateBit s)) n i k).map Φ =
      bracketPiece ℤ D (i - δ) (k - δ) := by
    intro i
    ext f
    constructor
    · rintro ⟨F, hF, rfl⟩ y hy
      have := hF y.state (lab y) hy
      have := hdeg y
      dsimp only at *
      omega
    · intro hf
      refine ⟨fun s L => f (idx.symm ⟨s, L⟩), fun s L hL => ?_, funext fun y => ?_⟩
      · have := hf _ hL
        have hd' := hdeg (idx.symm ⟨s, L⟩)
        have hl : lab (idx.symm ⟨s, L⟩) = L := by
          funext i
          exact congrArg L ((e s).apply_symm_apply i)
        rw [hl] at hd'
        replace hd' : cubeDegree B (stateBit s) = (idx.symm ⟨s, L⟩).height + δ ∧
            (n s : ℤ) - 2 * (xCount L : ℤ) + (idx.symm ⟨s, L⟩).height =
              (idx.symm ⟨s, L⟩).qDegree := hd'
        dsimp only at *
        omega
      · show f (idx.symm ⟨y.state, lab y⟩) = f y
        refine congrArg f (idx.symm_apply_eq.2 ?_)
        rfl
  obtain ⟨e₁⟩ := CochainComplex.nonempty_homology_addEquiv_subquotient
    (X := ((preadditiveCoyoneda.obj (Opposite.op
      (FoamZero.web [] (-k) rfl : FoamZero.obj m (some ℓ) ⟶
        FoamZero.obj m (some ℓ)))).mapHomologicalComplex (ComplexShape.up ℤ)).obj C) (totalMap T)
    (fun i => chainPiece (fun s => cubeDegree B (stateBit s)) n i k) (J k) (hJinj k) (hJrange k)
    (hJd k) h
  obtain ⟨e₂⟩ := CubeComparison.nonempty_linearEquiv_bracketHomology D (totalMap T) Φ
    (fun F G hFG => funext fun s => funext fun L => by rw [hΦ F, hΦ G, hFG]) M
    (fun s c => if s c = false then (u s c : ℤ) else 1) (fun _ => 1)
    (fun s c hs => by simp [hs, ← Units.val_mul]) (fun _ => one_mul 1)
    (fun y z => by simpa using hM y z) hsq hd (h - δ) (k - δ) _ _ (hpiece h)
    ((hpiece (h - 1)).trans (by rw [sub_right_comm]))
  exact ⟨e₁.trans e₂⟩

/-- The cube of a composite starts in the homological degree that is minus the number of its
crossings `T_i⁻¹` between two uprights labelled `1`. -/
theorem Resolves.cubeDegree_false {ℓ : Labels m} {w : List (Letter m)} {B : List (Block m)}
    (hB : Resolves ℓ w B) :
    cubeDegree B (fun _ => false) =
      -(((linkRows (some ℓ) w).flatten.count Elementary.crossNeg : ℕ) : ℤ) := by
  induction hB with
  | nil => rfl
  | @ladder L w B v μ ν h hμ hν hcr hlen hnode hv ih =>
    have h0 : (L.row μ ν).count Elementary.crossNeg = 0 :=
      List.count_eq_zero.2 fun hmem => by
        simpa [Elementary.isCross] using
          List.countP_eq_zero.1 (countP_row_of_ne hcr) _ hmem
    rw [linkRows_cons hμ hν, List.flatten_cons, List.count_append, h0, zero_add, cubeDegree, ih]
    simp [Block.degree]
  | @crossing a w B μ h hμ hl hr ih =>
    rw [linkRows_cons hμ (crossing_act_eq_self hl hr), row_crossing hl hr, List.flatten_cons,
      List.count_append, cubeDegree, ih]
    by_cases e : a.1 = 1
    · simp [Block.degree, e, List.count_replicate]
    · simp [Block.degree, e, List.count_replicate]
      ring

/-- The homology of the foams from the empty web of degree `k` into the complex of a closed
composite is, in degree `h`, that of the unshifted bracket of its diagram in `(h + n, k + n)`,
where `n` counts the crossings `T_i⁻¹`. -/
theorem nonempty_wordComplex_bracket (h1 : ∀ j, ℓ j ≠ 1) (w : List (Letter m))
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (h k : ℤ) :
    Nonempty ((((preadditiveCoyoneda.obj (Opposite.op
      (FoamZero.web [] (-k) rfl : FoamZero.obj m (some ℓ) ⟶
        FoamZero.obj m (some ℓ)))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (wordComplex w hw).1).homology h ≃+ bracketHomology ℤ (linkDiagram ℓ w)
      (h + (linkRows (some ℓ) w).flatten.count Elementary.crossNeg)
      (k + (linkRows (some ℓ) w).flatten.count Elementary.crossNeg)) := by
  have h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2 := fun j => by
    have := h1 j
    generalize ℓ j = v at this ⊢
    revert this
    fin_cases v <;> simp
  obtain ⟨B, K, mat, hB, ⟨e⟩, hK, hmat⟩ := exists_webCube (w := w) hw
  obtain ⟨e'⟩ := nonempty_homology_equiv_bracket h02 hw hB hK hmat (linkDiagram ℓ w)
    (hB.crossingCount_eq_numCrossings h02 hw)
    (fun ⟨c⟩ => hB.exists_hasLines h02 hw ⟨(linkDiagram ℓ w).edgeOf (c, 0)⟩)
    (fun s n ψ _ => hB.nonempty_circle_equiv h02 hw s ψ) h k
  rw [hB.cubeDegree_false, sub_neg_eq_add, sub_neg_eq_add] at e'
  exact ⟨(((preadditiveCoyoneda.obj (Opposite.op
      (FoamZero.web [] (-k) rfl : FoamZero.obj m (some ℓ) ⟶
        FoamZero.obj m (some ℓ)))).mapHomotopyEquiv e).toHomologyIso
    h).addCommGroupIsoToAddEquiv.trans e'⟩

end FoamCat.Sl2
