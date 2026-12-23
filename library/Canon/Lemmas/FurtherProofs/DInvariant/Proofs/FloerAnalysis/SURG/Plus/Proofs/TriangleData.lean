import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelEquivalence
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LevelBridge
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExact
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLevels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.TotalTriangle

/-!
# The triangle of `+` of a model quadruple

In a model of the surgery triangle let the two tops be cycles with product zero in every
multiplicity at the basepoint, and for generic paths and families let the weighted identities
hold at the value `X` in every truncated polynomial ring.  Then the triangles with the tops are
chain maps of `+`, the rectangles with both tops give a null homotopy of their composite (one limit
along an ultrafilter of those of the truncations, whose families over the rectangles may differ),
and in multiplicity zero all of them are triangular for the levels of the weighted points.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus.PlusFacts`: the weighted inputs at given
  paths and families.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus.PlusTops`: the tops in every multiplicity.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus.hasTriangleData_of_model`: the coefficients
  of the triangle. -/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis.FlavourLevels

open scoped Manifold ContDiff TensorProduct Topology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FurtherProofs.DInvariant

variable {M : MultiDiagram 4}

/-- The inputs of the weighted identities at each value `X` in `F₂[X]/(X ^ (N + 1))`, for some
family over the rectangles, which may depend on `N`, with rigid rectangles non-negative off all
circles. -/
def PlusFacts (M : MultiDiagram 4) (J : Fin 4 → Fin 4 → M.PathOn)
    (L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn) : Prop :=
  ∀ m : Fin M.k,
    (∀ i j l, i < j → j < l → ∀ N, Weighted.TriangleEnds (Weighted.truncValue N) (M.curve i)
      (M.curve j) (M.curve l) (fun _ => M.w m) (J i j) (J j l) (J i l) (L i j l)) ∧
    ∀ N, ∃ Jr, Weighted.RectangleEnds (Weighted.truncValue N) (M.curve 0) (M.curve 1) (M.curve 2)
        (M.curve 3) (fun _ => M.w m) (J 0 1) (J 1 2) (J 2 3) (J 0 3) (L 0 1 2) (L 0 2 3) (L 1 2 3)
        (L 0 1 3) Jr ∧
      ∀ x y z v (t : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x y z v),
        ∀ p ∉ ⋃ i, ⋃ c, range (M.curve i c), ∀ k, HasRectangleWinding p t.1.1 k → 0 ≤ k

/-- The tops are cycles in every multiplicity, and for generic paths in `O` some families in every
generic set give their product zero in every multiplicity. -/
structure PlusTops (Δ : MultiAnalyticData M)
    (O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)))
    (θ : M.Generator 1 2) (θ' : M.Generator 2 3) : Prop where
  /-- The first top is a cycle. -/
  cycle₁₂ : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
    ∀ m y (n : ℤ), DiscLevels.count (M.curve 1) (M.curve 2) (M.w m) J θ y n = 0
  /-- The second top is a cycle. -/
  cycle₂₃ : (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J =>
    ∀ m y (n : ℤ), DiscLevels.count (M.curve 2) (M.curve 3) (M.w m) J θ' y n = 0
  /-- The product of the tops vanishes. -/
  product : Δ.HoldsForGenericPaths fun J => (∀ i j, i < j → J i j ∈ O) →
    (∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j)) →
    ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve 1) (range ∘ M.curve 2) (range ∘ M.curve 3)
        Δ.marked Δ.nearDiagonal Δ.metric (J 1 2) (J 2 3) (J 1 3) P →
      ∃ L, P L ∧ ∀ m (v : M.Generator 1 3) (n : ℤ), triangleLevelCount (range ∘ M.curve 1)
        (range ∘ M.curve 2) (range ∘ M.curve 3) (M.w m) L θ.1 θ'.1 v.1 n = 0

open Filter in
/-- Functions with finitely many values have a limit along an ultrafilter, at each argument. -/
theorem exists_forall_eventually_eq {ι α β : Type*} [Finite α] (U : Ultrafilter β)
    (f : β → ι → α) : ∃ g : ι → α, ∀ i, ∀ᶠ b in U, f b i = g i := by
  choose g hg using fun i => Ultrafilter.eq_pure_of_finite (U.map fun b => f b i)
  refine ⟨g, fun i => ?_⟩
  have h : {g i} ∈ U.map fun b => f b i := by rw [hg i]; exact rfl
  exact h

/-- A count of triangles of multiplicity zero is an entry of the triangle map. -/
theorem triangleMap_apply_eq_count [Subsingleton (Fin M.k)] {i j l : Fin 4}
    [Finite (M.Generator i l)] (m : Fin M.k) (L : M.FamilyOn) (x : M.Generator i j)
    (y : M.Generator j l) (v : M.Generator i l) :
    triangleMap (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) M.w L
        (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      triangleLevelCount (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) (M.w m) L
        x.1 y.1 v.1 0 := by
  rw [← MinusTriangle.triangleLevelCount_zero M.w m L x y v, HS.slot_apply]

variable {Δ : MultiAnalyticData M} {e : ℕ} {c : Fin e → Circle → M.Surface} {Q K : Set M.Surface}
  {circ : M.Surface → Fin M.d} {lo hi : M.Surface → ℝ}
  {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
  {q : M.Surface → ZMod 4 → M.Surface} {z : Finset M.Surface}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
  {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
  {g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2}

/-- **The coefficients of the triangle of `+`.** -/
theorem hasTriangleData_of_model (H : TriangleModel Δ c Q K circ lo hi ch q z O θ θ' g)
    (T : PlusTops Δ O θ θ') (hk : M.k = 1) (hadm : M.IsAdmissible) (hsq : HasPlusSquareZero)
    (hfacts : Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun L _ => PlusFacts M J L) :
    HasTriangleData Δ := by
  classical
  intro R₁ R₂ R₃ hR₁ hR₂ hR₃
  have hss : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  obtain ⟨A, hA, hrect⟩ := M.exists_isLevelSystem_rectangles H.notMem H.vanishes
  obtain ⟨S, hS, hT⟩ := hfacts
  obtain ⟨S', hS', hT'⟩ := T.product
  -- the paths
  let C : Fin 5 → ∀ i j : Fin 4, i < j → (ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) → Prop :=
    ![fun i j _ J => S i j J,
      fun i j h J => ∀ m : Fin M.k, ∀ v,
        levelMap (plusCount (M.pair i j h.ne) m J) Flavour.plus.levels
          (levelMap (plusCount (M.pair i j h.ne) m J) Flavour.plus.levels v) = 0,
      fun i j _ J => (i = 0 → j = 1 → R₁ J) ∧ (i = 0 → j = 2 → R₂ J) ∧ (i = 0 → j = 3 → R₃ J),
      fun i j _ J => (i = 1 → j = 2 → ∀ m y (n : ℤ),
          DiscLevels.count (M.curve 1) (M.curve 2) (M.w m) J θ y n = 0) ∧
        (i = 2 → j = 3 → ∀ m y (n : ℤ),
          DiscLevels.count (M.curve 2) (M.curve 3) (M.w m) J θ' y n = 0),
      fun i j _ J => S' i j J]
  have hC : ∀ a i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (C a i j h) := by
    intro a i j h
    fin_cases a
    · exact hS i j h
    · exact (Δ.pairData i j h.ne).holdsForGenericPath_forall fun m =>
        hsq (M.pair i j h.ne) hk (hadm.pair h.ne) (Δ.pairData i j h.ne) m
    · show (Δ.pairData i j h.ne).HoldsForGenericPath fun J => _ ∧ _
      by_cases e₁ : i = 0 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := e₁
        obtain ⟨G, hG, hd, hP⟩ := hR₁
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ _ => hP J hJ, fun _ e => absurd e (by decide),
          fun _ e => absurd e (by decide)⟩⟩
      by_cases e₂ : i = 0 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e₂
        obtain ⟨G, hG, hd, hP⟩ := hR₂
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ e => absurd e (by decide), fun _ _ => hP J hJ,
          fun _ e => absurd e (by decide)⟩⟩
      by_cases e₃ : i = 0 ∧ j = 3
      · obtain ⟨rfl, rfl⟩ := e₃
        obtain ⟨G, hG, hd, hP⟩ := hR₃
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ e => absurd e (by decide),
          fun _ e => absurd e (by decide), fun _ _ => hP J hJ⟩⟩
      exact HS.holdsForGenericPath_of_forall _ fun J => ⟨fun a b => absurd ⟨a, b⟩ e₁,
        fun a b => absurd ⟨a, b⟩ e₂, fun a b => absurd ⟨a, b⟩ e₃⟩
    · show (Δ.pairData i j h.ne).HoldsForGenericPath fun J => _ ∧ _
      by_cases e₁ : i = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e₁
        obtain ⟨G, hG, hd, hP⟩ := T.cycle₁₂
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ _ => hP J hJ, fun e => absurd e (by decide)⟩⟩
      by_cases e₂ : i = 2 ∧ j = 3
      · obtain ⟨rfl, rfl⟩ := e₂
        obtain ⟨G, hG, hd, hP⟩ := T.cycle₂₃
        exact ⟨G, hG, hd, fun J hJ => ⟨fun e => absurd e (by decide), fun _ _ => hP J hJ⟩⟩
      exact HS.holdsForGenericPath_of_forall _ fun J =>
        ⟨fun a b => absurd ⟨a, b⟩ e₁, fun a b => absurd ⟨a, b⟩ e₂⟩
    · exact hS' i j h
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ H.nhds C hC
  have hJO : ∀ i j, i < j → J i j ∈ O := fun i j h => (hJ i j h).1
  have hJp : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j) := fun i j h => (hJ i j h).2.1
  obtain ⟨F, hF, hQ⟩ := hT (fun i j => J i j) fun i j h => (hJ i j h).2.2 0
  -- the families
  have hfam : ∀ i j l (hij : i < j) (hjl : j < l),
      HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l)
        fun L => F i j l L ∧ ∃ T, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
          (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T L :=
    fun i j l hij hjl T hT' => ⟨(hF i j l hij hjl T hT').1, (hF i j l hij hjl T hT').2.imp
      fun G hG => ⟨hG.1, hG.2.1, fun L hL => ⟨hG.2.2 L hL, T, L.2⟩⟩⟩
  obtain ⟨L₀, hL₀⟩ := HS.exists_families Δ hJp (ι := Unit)
    (fun _ i j l L => F i j l L ∧ ∃ T, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T L)
    fun _ => hfam
  obtain ⟨L₁, hL₁, hdiag₁⟩ := H.diag₁ _ (hJO 0 1 (by decide)) _ (hJO 1 2 (by decide)) _
    (hJO 0 2 (by decide)) (hJp 0 1 (by decide)) (hJp 1 2 (by decide)) (hJp 0 2 (by decide)) _
    (hfam 0 1 2 (by decide) (by decide))
  obtain ⟨L₂, hL₂, hdiag₂⟩ := H.diag₂ _ (hJO 0 2 (by decide)) _ (hJO 2 3 (by decide)) _
    (hJO 0 3 (by decide)) (hJp 0 2 (by decide)) (hJp 2 3 (by decide)) (hJp 0 3 (by decide)) _
    (hfam 0 2 3 (by decide) (by decide))
  obtain ⟨L₃, hL₃, hprod⟩ := hT' (fun i j => J i j) (fun i j h => (hJ i j h).2.2 4) hJO hJp _
    (hfam 1 2 3 (by decide) (by decide))
  set L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn :=
    fun i j l => if i = 0 ∧ j = 1 ∧ l = 2 then L₁ else if i = 0 ∧ j = 2 ∧ l = 3 then L₂
      else if i = 1 ∧ j = 2 ∧ l = 3 then L₃ else L₀ i j l with hLdef
  have hL : ∀ i j l, i < j → j < l → F i j l (L i j l) := by
    intro i j l hij hjl
    simp only [hLdef]
    split_ifs with e₁ e₂ e₃
    · obtain ⟨rfl, rfl, rfl⟩ := e₁; exact hL₁.1
    · obtain ⟨rfl, rfl, rfl⟩ := e₂; exact hL₂.1
    · obtain ⟨rfl, rfl, rfl⟩ := e₃; exact hL₃.1
    · exact (hL₀ () i j l hij hjl).1
  obtain ⟨T₁, hT₁⟩ := hL₁.2
  obtain ⟨T₂, hT₂⟩ := hL₂.2
  have hL012 : L 0 1 2 = L₁ := rfl
  have hL023 : L 0 2 3 = L₂ := rfl
  have hL123 : L 1 2 3 = L₃ := rfl
  refine ⟨J 0 1, J 0 2, J 0 3, ((hJ 0 1 (by decide)).2.2 2).1 rfl rfl,
    ((hJ 0 2 (by decide)).2.2 2).2.1 rfl rfl, ((hJ 0 3 (by decide)).2.2 2).2.2 rfl rfl,
    fun m => ?_⟩
  obtain ⟨htri, hrects⟩ := hQ L L hL hL m
  choose Jr hrec hnn using hrects
  have htri₁ := htri 0 1 2 (by decide) (by decide)
  have htri₂ := htri 0 2 3 (by decide) (by decide)
  rw [hL012] at htri₁ hrec
  rw [hL023] at htri₂ hrec
  rw [hL123] at hrec
  -- one homotopy from the counts at all truncations
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  obtain ⟨h, hh⟩ := exists_forall_eventually_eq U
    fun N (u : M.Generator 0 1 × M.Generator 0 3 × ℤ) => Weighted.rectangleLevelCount (M.curve 0)
      (M.curve 1) (M.curve 2) (M.curve 3) (M.w m) (Jr N) u.1 θ θ' u.2.1 u.2.2
  have hge : ∀ n : ℤ, ∀ᶠ N : ℕ in U, n ≤ N := fun n => Filter.Eventually.filter_mono
    (Ultrafilter.of_le Filter.atTop) <| (Filter.eventually_ge_atTop n.toNat).mono fun N hN =>
      (Int.self_le_toNat n).trans (by exact_mod_cast hN)
  have : Finite (M.Generator 0 1) := (M.pair 0 1 (by decide)).finite_generator
  have : Finite (M.Generator 0 2) := (M.pair 0 2 (by decide)).finite_generator
  have : Finite (M.Generator 0 3) := (M.pair 0 3 (by decide)).finite_generator
  have : Finite (M.Generator 1 2) := (M.pair 1 2 (by decide)).finite_generator
  have : Finite (M.Generator 1 3) := (M.pair 1 3 (by decide)).finite_generator
  have : Finite (M.Generator 2 3) := (M.pair 2 3 (by decide)).finite_generator
  have hfm := fun i => M.isCurveFamily_curve i
  have hcr : ∀ (i j : Fin 4), i ≠ j → Crosses (M.curve i) (M.curve j) :=
    fun i j h => (M.pair i j h).crosses
  have hcyc := ((hJ 1 2 (by decide)).2.2 3).1 rfl rfl m
  have hcyc' := ((hJ 2 3 (by decide)).2.2 3).2 rfl rfl m
  -- squares
  have hsq' : ∀ i j (h : i < j),
      convolve (plusCount (M.pair i j h.ne) m (J i j))
        (plusCount (M.pair i j h.ne) m (J i j)) = 0 := by
    intro i j h
    have := (M.pair i j h.ne).finite_generator
    refine eq_of_levelMap_plus_eq (fun x y n => convolve_of_neg _ _ x y) (fun _ _ _ _ => rfl) ?_
    rw [← (levelMap_comp_hat_plus (plusCount_of_neg (D := M.pair i j h.ne) m (J i j))
      (plusCount_of_neg (D := M.pair i j h.ne) m (J i j))).2]
    refine LinearMap.ext fun v => (((hJ i j h).2.2 1) m v).trans (Finsupp.ext fun p => ?_)
    rw [levelMap_apply (fun x y i _ => by simp)]
    simp
  -- the generators
  set E : (univ : Set (M.Generator 0 1)) ⊕ (univ : Set (M.Generator 0 3)) ≃
      (univ : Set (M.Generator 0 2)) :=
    ((Equiv.sumCongr (Equiv.Set.univ _) (Equiv.Set.univ _)).trans g).trans (Equiv.Set.univ _).symm
  -- the level, then the kind
  set κ : (univ : Set (M.Generator 0 1)) ⊕ (univ : Set (M.Generator 0 3)) → ℚ ×ₗ ℕ :=
    fun u => toLex (A 0 2 (E u).1, Sum.elim (fun _ => 1) (fun _ => 0) u)
  have hlt : IsStrictOrder _ fun u v => κ u < κ v :=
    { irrefl := fun u => lt_irrefl (κ u), trans := fun u v w => lt_trans }
  have hz : ∀ p ∈ z, ∀ i, p ∉ Manifold3.circleSet (M.curve i) := fun p hp i h =>
    H.notMem p hp (mem_iUnion.2 ⟨i, h⟩)
  refine ⟨E, fun u v => κ u < κ v, hlt,
    fun x v => triangleLevelCount (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2)
      (M.w m) L₁ x.1.1 θ.1 v.1.1,
    fun x v => triangleLevelCount (range ∘ M.curve 0) (range ∘ M.curve 2) (range ∘ M.curve 3)
      (M.w m) L₂ x.1.1 θ'.1 v.1.1,
    fun x v n => h (x.1, v.1, n),
    { cA_neg := plusCount_of_neg (D := M.pair 0 1 (by decide)) m (J 0 1)
      cB_neg := plusCount_of_neg (D := M.pair 0 2 (by decide)) m (J 0 2)
      cC_neg := plusCount_of_neg (D := M.pair 0 3 (by decide)) m (J 0 3)
      f_neg := fun x v n hn => ?_
      g_neg := fun x v n hn => ?_
      H_neg := fun x v n hn => ?_
      cA_sq := hsq' 0 1 (by decide)
      cB_sq := hsq' 0 2 (by decide)
      cC_sq := hsq' 0 3 (by decide)
      f_comm := Weighted.convolve_triangle_comm (hfm 0) (hfm 1) (hfm 2) (hcr 0 1 (by decide))
        (hcr 1 2 (by decide)) (hcr 0 2 (by decide)) htri₁ θ hcyc
      g_comm := Weighted.convolve_triangle_comm (hfm 0) (hfm 2) (hfm 3) (hcr 0 2 (by decide))
        (hcr 2 3 (by decide)) (hcr 0 3 (by decide)) htri₂ θ' hcyc'
      null := funext fun x => funext fun v => funext fun n => ?_
      f_diag := fun x => ?_
      f_lower := fun x x' hne hx => ?_
      g_diag := fun y => ?_
      g_lower := fun y y' hne hy => ?_
      cB_lower := fun y x hx => ?_
      H_lower := fun x y hx => ?_ }⟩
  · exact (Weighted.TriangleEnds.levelEnds htri₁).triangleLevelCount_eq_zero_of_neg x.1 θ v.1 n hn
  · exact (Weighted.TriangleEnds.levelEnds htri₂).triangleLevelCount_eq_zero_of_neg x.1 θ' v.1 n hn
  · obtain ⟨N, hN⟩ := (hh (x.1, v.1, n)).exists
    exact hN.symm.trans (Weighted.rectangleLevelCount_of_neg (hrec N) _ _ _ _ hn)
  · obtain ⟨N, hnN, hA, hC⟩ := ((hge n).and ((Filter.eventually_all.2 fun y : M.Generator 0 1 =>
      (Finset.Icc 0 n).eventually_all.2 fun k _ => hh (y, v.1, n - k)).and
      (Filter.eventually_all.2 fun y : M.Generator 0 3 =>
        (Finset.Icc 0 n).eventually_all.2 fun k _ => hh (x.1, y, k)))).exists
    refine Eq.trans ?_
      (Weighted.convolve_rectangle_null (hfm 0) (hfm 1) (hfm 2) (hcr 0 1 (by decide))
        (hcr 1 2 (by decide)) (hcr 0 2 (by decide)) (hfm 3) (hcr 2 3 (by decide))
        (hcr 1 3 (by decide)) (hcr 0 3 (by decide)) (hrec N) θ θ' hcyc hcyc' (hprod m) x v hnN)
    simp only [Pi.add_apply, convolve]
    refine congrArg₂ (· + ·) (finsum_congr fun y => Finset.sum_congr rfl fun k hk => ?_)
      (finsum_congr fun y => Finset.sum_congr rfl fun k hk => ?_)
    · exact congrArg _ (hA y.1 k hk).symm
    · exact congrArg (· * _) (hC y.1 k hk).symm
  · exact (triangleMap_apply_eq_count m L₁ x.1 θ (g (Sum.inl x.1))).symm.trans (hdiag₁ x.1)
  · refine Prod.Lex.left _ _ (lt_of_lt_of_eq ?_ (H.level₁ A hA x.1).symm)
    refine (level_lt_or_windows_of_triangle Δ H.isFarData H.subset H.meets hz (by decide)
      (by decide) (H.miss 1 (by decide)) (H.miss 2 (by decide)) hA hT₁
      (x := x.1) (y := θ) (v := g (Sum.inl x'.1))
      (by rw [triangleMap_apply_eq_count m]; exact hx)).resolve_right ?_
    rintro ⟨s, s', hs, hs', hw⟩
    exact hne (Subtype.ext (Sum.inl_injective
      (H.eq_of_sameWindows (x := Sum.inl x.1) (y := Sum.inl x'.1) hs hs' hw)).symm)
  · exact (triangleMap_apply_eq_count m L₂ (g (Sum.inr y.1)) θ' y.1).symm.trans (hdiag₂ y.1)
  · refine Prod.Lex.left _ _ ?_
    show A 0 2 (g (Sum.inr y'.1)) < A 0 2 (g (Sum.inr y.1))
    have := (level_lt_or_windows_of_triangle Δ H.isFarData H.subset H.meets hz (by decide)
      (by decide) (H.miss 2 (by decide)) (H.miss 3 (by decide)) hA hT₂
      (x := g (Sum.inr y.1)) (y := θ') (v := y'.1)
      (by rw [triangleMap_apply_eq_count m]; exact hy)).resolve_right (by
        rintro ⟨s, s', hs, hs', hw⟩
        exact hne (Subtype.ext (Sum.inr_injective (H.eq_of_sameWindows (x := Sum.inr y'.1)
          (y := Sum.inr y.1) hs' hs fun p hp => (hw p hp).symm))))
    rw [H.level₂ A hA] at this ⊢
    rw [H.level₂ A hA]
    linarith
  · refine Prod.Lex.left _ _ ?_
    show A 0 2 (g (Sum.inl x.1)) < A 0 2 (g (Sum.inr y.1))
    refine (level_lt_or_windows_of_disc Δ H.isFarData H.subset H.meets hz (by decide)
      (H.miss 2 (by decide)) hA (hJp 0 2 (by decide)) (x := g (Sum.inr y.1))
      (y := g (Sum.inl x.1)) ?_).resolve_right ?_
    · show hatFloerDifferential SymmetricProductSpace.mk (range ∘ M.curve 0) (range ∘ M.curve 2)
          M.w M.w (J 0 2) (Finsupp.single _ 1) _ ≠ 0
      exact (MinusTriangle.levelCount_zero M.w m (J 0 2) _ _).trans_ne hx
    rintro ⟨s, s', hs, hs', hw⟩
    obtain ⟨s₁, hs₁⟩ := exists_reading x.1
    refine Sum.inl_ne_inr (H.eq_of_sameWindows (x := Sum.inl x.1) (y := Sum.inr y.1) hs₁ hs
      fun p hp => ?_)
    rw [H.windows (Sum.inl x.1) s₁ s' hs₁ hs' p hp, hw p hp]
  · obtain ⟨N, hN⟩ := (hh (x.1, y.1, 0)).exists
    obtain ⟨t, ht⟩ : Nonempty {t : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2)
        (M.curve 3) (Jr N) x.1 θ θ' y.1 // HasRectangleWinding (M.w m) t.1.1 0} := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      exact hx (hN.symm.trans (by simp [Weighted.rectangleLevelCount]))
    have hle := hrect 0 1 2 3 (by decide) (by decide) (by decide) x.1 θ θ' y.1 t.1.1
      (fun i => Subsingleton.elim m i ▸ ht)
      fun p hp k hk' => hnn N _ _ _ _ t p (H.notMem p hp) k hk'
    have : A 0 2 (g (Sum.inr y.1)) ≤ A 0 2 (g (Sum.inl x.1)) := by
      rw [H.level₁ A hA, H.level₂ A hA]; linarith
    rcases lt_or_eq_of_le this with h | h
    · exact Prod.Lex.left _ _ h
    · show toLex (A 0 2 (g (Sum.inr y.1)), (0 : ℕ)) < toLex (A 0 2 (g (Sum.inl x.1)), (1 : ℕ))
      rw [h]
      exact Prod.Lex.right _ zero_lt_one

end FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus
