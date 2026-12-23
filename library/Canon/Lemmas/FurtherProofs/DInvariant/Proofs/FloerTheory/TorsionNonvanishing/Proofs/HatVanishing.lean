import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Algebra
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.PartClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.Realisation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RealisedPointed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BDC.Proofs.FloerInputs

/-!
# Hat vanishing on parts of a large period

Admissible diagrams of one manifold have hat complexes that are homotopy equivalent by maps that
keep the relative degrees, so they keep the self degrees of generators.  Hence the hat complex is
exact on a part whose self degrees occur at no generator of one fixed diagram of the manifold.  A
fixed diagram has finitely many generators, so this is so as soon as all non-zero self degrees of
the part are large and one of them occurs: as at the tips of the windings for many turns.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.isExact_of_selfDegree_ne`: the algebra.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_forall_isExact_hat`: the bound of
  a manifold.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_hatVanishing`: the tips
  of the windings. -/

open scoped Manifold ContDiff Matrix

open Set Function Filter HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.Degeneration

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

section Algebra

variable {G G' Γ : Type*} [Preorder Γ] {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  {deg : G → G → ℤ → Prop} {A : G → Γ} {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
  {deg' : G' → G' → ℤ → Prop} {A' : G' → Γ}

/-- **A part is exact if its self degrees occur nowhere on an equivalent complex**: the chain map
vanishes there, so the homotopy contracts it. -/
theorem isExact_of_selfDegree_ne (h : AreFilteredHomotopyEquivalent d deg A d' deg' A')
    {S : Set G} [Fintype S] (hS : ∀ x y, deg x y 1 → (x ∈ S ↔ y ∈ S))
    (hne : ∀ x ∈ S, ∀ x', ¬∀ m, deg x x m ↔ deg' x' x' m) :
    IsExact (Matrix.of fun y x : S => d (Finsupp.single x.1 1) y.1) := by
  classical
  obtain ⟨hd, -, f, g, k, k', R, hf, -, hR, hk, -, -, -, hgf, -⟩ := h
  have hf0 : ∀ x ∈ S, f (Finsupp.single x 1) = 0 := fun x hx => by
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun x' hx' => hne x hx x' fun m => hR x x' x x' m (hf x x' hx').1 (hf x x' hx').1
  have hsum : ∀ {L : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} (v : S → ZMod 2) (y : G),
      L (∑ x : S, v x • Finsupp.single x.1 1) y = ∑ x : S, v x * L (Finsupp.single x.1 1) y :=
    fun {L} v y => by simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul]
  intro v hv
  set V : G →₀ ZMod 2 := ∑ x : S, v x • Finsupp.single x.1 1 with hV
  have hdV : d V = 0 := Finsupp.ext fun y => by
    rw [hV, hsum, Finsupp.zero_apply]
    by_cases hy : y ∈ S
    · refine Eq.trans ?_ (congrFun hv ⟨y, hy⟩)
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    · refine Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _ ?_
      by_contra hne'
      exact hy ((hS x y (hd.deg_of_mem_support x y (Finsupp.mem_support_iff.2 hne'))).1 x.2)
  have hfV : f V = 0 := by
    rw [hV, map_sum]
    exact Finset.sum_eq_zero fun x _ => by rw [map_smul, hf0 x x.2, smul_zero]
  have hkV : d (k V) = -V := by
    have := LinearMap.congr_fun hgf V
    simpa [hdV, hfV] using this
  have hsupp : ∀ y ∉ S, k V y = 0 := fun y hy => by
    rw [hV, hsum]
    refine Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _ ?_
    by_contra hne'
    exact hy ((hS y x (hk x y (Finsupp.mem_support_iff.2 hne')).1).2 x.2)
  have hW : k V = ∑ x : S, k V x • Finsupp.single x.1 1 := Finsupp.ext fun y => by
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hy : y ∈ S
    · rw [Finset.sum_eq_single ⟨y, hy⟩]
      · simp
      · exact fun x _ hx => by
          rw [Finsupp.single_eq_of_ne fun e => hx (Subtype.ext e.symm), mul_zero]
      · simp
    · rw [hsupp y hy]
      exact (Finset.sum_eq_zero fun x _ => by
        rw [Finsupp.single_eq_of_ne fun e => hy (by rw [e]; exact x.2), mul_zero]).symm
  refine ⟨fun x => -k V x, funext fun y => ?_⟩
  have hy : d (k V) y.1 = -v y := by
    rw [hkV, Finsupp.neg_apply, hV]
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single y]
    · simp
    · exact fun x _ hx => by
        rw [Finsupp.single_eq_of_ne fun e => hx (Subtype.ext e.symm), mul_zero]
    · simp
  rw [hW, hsum] at hy
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_neg, Finset.sum_neg_distrib]
  rw [neg_eq_iff_eq_neg]
  exact Eq.trans (Finset.sum_congr rfl fun x _ => mul_comm _ _) hy

end Algebra

/-- **The bound of a manifold**: on every admissible diagram of it with one basepoint, at generic
paths, the hat complex is exact on each part with a non-zero self degree and none within the
bound. -/
theorem exists_forall_isExact_hat {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) :
    ∃ L : ℤ, ∀ P : PointedDiagram, P.k = 1 → P.IsDiagramOf o → P.IsAdmissible →
      ∀ A : AnalyticData P, A.HoldsForGenericPath fun J => ∀ x : P.Generator,
        (∃ m, m ≠ 0 ∧ P.HasDegreeDifference x x m) →
        (∀ m, m ≠ 0 → P.HasDegreeDifference x x m → L < |m|) →
        ∀ (S : Set P.Generator) [Fintype S], S = part P x →
          IsExact (Matrix.of fun b a : S => P.hatDifferential J (Finsupp.single a.1 1) b.1) := by
  classical
  obtain ⟨Q, hQk, hQo, hQa⟩ := (moves_connect_pointed_diagrams_proved o).2.1
  have := Q.finite_generator
  let c : Q.Generator → ℤ := fun y =>
    if h : ∃ m, m ≠ 0 ∧ Q.HasDegreeDifference y y m then |h.choose| else 0
  obtain ⟨L, hL⟩ := Finite.exists_le c
  refine ⟨L, fun P hk ho ha A => ?_⟩
  obtain ⟨A'⟩ := Diag.nonempty_analyticData Q
  obtain ⟨U, U', hU, hU', he⟩ := (BP.areEquivalentForAllData_of_joined BDC.moveInputs
    (INV.isFiltered_empty ha)
    (INV.reflTransGen_filteredStep ⟨P, ∅⟩ rfl
      (BDC.areJoinedByAdmissibleMoves Y o P Q hk hQk ho hQo ha hQa).2).2).2 A A'
  obtain ⟨J', -, -, hJ'⟩ := A'.exists_generic_near_complexStructure hU' Filter.univ_mem
  obtain ⟨U₀, hU₀, hd, hUP⟩ := hU
  refine ⟨U₀, hU₀, hd, fun J hJ x hx hlarge S _ hSx => ?_⟩
  subst hSx
  refine isExact_of_selfDegree_ne (he _ _ (hUP J hJ) hJ').1 (fun a b hab => ?_)
    fun a ha' y hy => ?_
  · exact ⟨fun ⟨m, hm⟩ => ⟨_, hm.trans hab⟩, fun ⟨m, hm⟩ => ⟨_, hm.trans hab.symm⟩⟩
  · obtain ⟨r, hr⟩ := ha'
    have hxy : ∀ m, P.HasDegreeDifference x x m → Q.HasDegreeDifference y y m := fun m hm =>
      (hy m).1 (by simpa using (hr.symm.trans hm).trans hr)
    have hyx : ∀ m, Q.HasDegreeDifference y y m → P.HasDegreeDifference x x m := fun m hm => by
      simpa using (hr.trans ((hy m).2 hm)).trans hr.symm
    obtain ⟨m, hm0, hm⟩ := hx
    have h : ∃ m, m ≠ 0 ∧ Q.HasDegreeDifference y y m := ⟨m, hm0, hxy m hm⟩
    have hlt := hlarge _ h.choose_spec.1 (hyx _ h.choose_spec.2)
    have hle : c y ≤ L := hL y
    simp only [c, dif_pos h] at hle
    omega

namespace WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ}

/-- **Hat vanishing at the tips**: for a set of indices there is a bound such that, at generic
paths of data of a winding, on the part of a generator whose self degrees at a point off the
circles are not all zero and not within the bound, the counts of multiplicity zero there are
exact, if the diagram at the point is admissible. -/
theorem exists_hatVanishing (F : WindFrame X d k) (hd : 0 < d) (A : Finset (Fin k)) :
    ∃ L : ℤ, ∀ (n : ℤ) (h : Fin d → ℝ → ℝ) (hh : F.IsSmallTranslate n h)
      (hA : IsPreconnected (Manifold3.circleSet (F.family A n h))ᶜ)
      (hz : F.z ∉ Manifold3.circleSet F.lower ∪ Manifold3.circleSet (F.family A n h))
      (p : X) (hp : p ∉ Manifold3.circleSet F.lower ∪ Manifold3.circleSet (F.family A n h)),
      (hh.diagram hd A hA p hp).IsAdmissible →
      ∀ Δ : AnalyticData (hh.diagram hd A hA F.z hz),
        Δ.HoldsForGenericPath fun (J : ℝ → ∀ y : SymmetricProductSpace X d,
            TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y) =>
          ∀ x : (hh.diagram hd A hA F.z hz).Generator,
            (∃ m, m ≠ 0 ∧ (hh.diagram hd A hA p hp).HasDegreeDifference x x m) →
            (∀ m, m ≠ 0 → (hh.diagram hd A hA p hp).HasDegreeDifference x x m → L < |m|) →
            let G : Set (Gen F.lower (F.family A n h)) := part (hh.diagram hd A hA F.z hz) x
            ∀ [Fintype G], IsExact (Matrix.of fun b a : G =>
              DiscLevels.count F.lower (F.family A n h) p J a.1 b.1 0) := by
  obtain ⟨Y, _, _, _, _, _, _, o, hY⟩ := F.exists_realisation_family (ε := 1) hd A (Or.inl rfl)
  obtain ⟨L, hL⟩ := exists_forall_isExact_hat o
  refine ⟨L, fun n h hh hA hz p hp hadm Δ => ?_⟩
  have hoff : ∀ q : X, q ∉ Manifold3.circleSet F.lower ∪ Manifold3.circleSet (F.family A n h) →
      q ∈ offCurves (range ∘ F.lower) (range ∘ F.family A n h) := fun q hq =>
    (hh.diagram hd A hA q hq).w_notMem ⟨0, Nat.one_pos⟩
  -- a marked point in the region of the point
  have hcompl : (univ : Set X) \
      (Manifold3.circleSet F.lower ∪ Manifold3.circleSet (F.family A n h)) =
        (⋃ j, range (F.lower j) ∪ range (F.family A n h j))ᶜ := by
    rw [← compl_eq_univ_sdiff, iUnion_union_distrib]
    rfl
  obtain ⟨m, hmB, hmC⟩ := Δ.meetsEveryRegion p (by
    show p ∉ ⋃ j, range (F.lower j) ∪ range (F.family A n h j)
    rw [iUnion_union_distrib]
    exact hp)
  have hm : m ∉ Manifold3.circleSet F.lower ∪ Manifold3.circleSet (F.family A n h) := by
    have := connectedComponentIn_subset _ _ hmC
    intro hm
    apply this
    show m ∈ ⋃ j, range (F.lower j) ∪ range (F.family A n h j)
    rw [iUnion_union_distrib]
    exact hm
  let P := hh.diagram hd A hA m hm
  have hmult : ∀ {a b : Gen F.lower (F.family A n h)} (φ : Cls F.lower (F.family A n h) a b)
      (j : ℤ), IsClassMultiplicity (range ∘ F.lower) (range ∘ F.family A n h) m φ j ↔
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.family A n h) p φ j := fun {a b} φ j => by
    obtain ⟨g, hg⟩ := exists_isDomain φ
    have hgm : g m = g p := hg.eq_of_mem_connectedComponentIn
      (fun i => (isCompact_range (F.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed)
      (hh.isCurveFamily A).isClosed_range (hoff p hp) (by rw [offCurves_eq]; exact hmC)
    rw [hg m (hoff m hm) j, hg p (hoff p hp) j, hgm]
  have hdeg : ∀ (a b : Gen F.lower (F.family A n h)) (j : ℤ),
      P.HasDegreeDifference a b j ↔ (hh.diagram hd A hA p hp).HasDegreeDifference a b j := by
    intro a b j
    constructor <;> rintro ⟨φ, μ, nw, hμ, hn, e⟩
    · exact ⟨φ, μ, nw, hμ, fun i => (hmult φ _).1 (hn i), e⟩
    · exact ⟨φ, μ, nw, hμ, fun i => (hmult φ _).2 (hn i), e⟩
  have hmadm : P.IsAdmissible := by
    intro φ hφ hpos
    refine hadm φ ⟨hφ.1, ?_, hφ.2.2⟩ hpos
    rintro y ⟨i, rfl⟩
    refine (hφ.1 p ⟨mem_univ p, hp⟩ m ?_).symm.trans (hφ.2.1 m ⟨⟨0, Nat.one_pos⟩, rfl⟩)
    show m ∈ connectedComponentIn (univ \
      (Manifold3.circleSet F.lower ∪ Manifold3.circleSet (F.family A n h))) p
    rwa [hcompl]
  have hPo : P.IsDiagramOf o := by
    obtain ⟨D, hD⟩ := hY n h hh.contDiff hh.periodic hh.abs_lt (hh.crosses_lower_family A) m hm
    exact hh.isDiagramOf_diagram hd hA hm hD
  let ΔP : AnalyticData P :=
    { marked := Δ.marked
      nearDiagonal := Δ.nearDiagonal
      metric := Δ.metric
      isData := Δ.isData
      meetsEveryRegion := Δ.meetsEveryRegion
      disjoint_closure := Δ.disjoint_closure
      w_mem := fun _ => hmB }
  obtain ⟨U, hU, hUd, hUP⟩ := hL P rfl hPo hmadm ΔP
  refine ⟨U, hU, hUd, fun J hJ x hx hlarge => ?_⟩
  intro G _
  have hpart : G = part P x := Set.ext fun y =>
    (mem_part_iff (D := hh.diagram hd A hA F.z hz) rfl).trans (mem_part_iff (D := P) rfl).symm
  let J' : ℝ → ∀ y : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y := J.1
  have : Finite ↥(torus.model (SymmetricProductSpace.mk (S := X)) (range ∘ F.lower) ∩
    torus.model SymmetricProductSpace.mk (range ∘ F.family A n h)) := P.finite_generator
  have hentry : ∀ a b : Gen F.lower (F.family A n h),
      P.hatDifferential J' (Finsupp.single a 1) b =
        DiscLevels.count F.lower (F.family A n h) p J' a b 0 := fun a b => by
    refine (HatDifferential.single_apply (q := SymmetricProductSpace.mk (S := X))
      (a := range ∘ F.lower) (b := range ∘ F.family A n h) (w := fun _ : Fin 1 => m)
      (J := J') a b).trans ?_
    rw [DiscLevels.count, levelCount, if_neg (lt_irrefl 0)]
    refine congrArg (diskCount _ _ _ J' _ _) (funext fun φ => propext (and_congr_right fun _ => ?_))
    exact ⟨fun h' j => (hmult φ j).symm.trans (h' 0 j), fun h' _ j => (hmult φ j).trans (h' j)⟩
  have hex := @hUP J hJ x (hx.imp fun j hj => ⟨hj.1, (hdeg x x j).2 hj.2⟩)
    (fun j hj0 hj => hlarge j hj0 ((hdeg x x j).1 hj)) G (by assumption) hpart
  have hM : (Matrix.of fun b a : G => DiscLevels.count F.lower (F.family A n h) p J' a.1 b.1 0) =
      Matrix.of fun b a : G => P.hatDifferential J' (Finsupp.single a.1 1) b.1 :=
    Matrix.ext fun b a => (hentry a.1 b.1).symm
  rw [hM]
  exact hex

end WindFrame

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
