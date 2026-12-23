import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.Proofs.RegularExponent
import Canon.Lemmas.FloerTheory.HFInvariance.PointedMatching
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusNearby
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Transport.Proofs.LocalSigns

/-!
# Signed counts near paths regular up to a multiplicity

On an admissible diagram with one basepoint let the non-constant discs of index at most one and
multiplicity at most `N` at the basepoint of a path be regular.  Nearby paths have as many discs
in each class of index one and multiplicity at most `N`, and each class keeps its signed count for
every system of orientations.  Regular paths are dense, so one of them has these signed counts
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Lemma 4.13 and §4.1).

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.weightCount_eq_finsum`: a count as a sum over classes.
* `FurtherProofs.DInvariant.HeegaardFloer.weightCount_congr`: equal sums over each class, equal
  counts.
* `FurtherProofs.DInvariant.HeegaardFloer.exists_tamedCount_eq_of_regularUpTo`: the regular path.
  -/

open scoped Manifold ContDiff Topology ENNReal

open Set Function Filter Metric FloerAnalysis FloerAnalysis.Degeneration

open FloerAnalysis.FlavourLevels HeegaardFloer.PathCoefficients

open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

variable {D : PointedDiagram}

/-- The classes of index one and multiplicity `n` at the basepoint `m`. -/
@[reducible]
private def levelClasses (D : PointedDiagram) (m : Fin D.k) (x y : D.Generator) (n : ℤ) :
    Set (Cls D.lower D.upper x y) :=
  {φ | IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n}

/-- A weighted count of discs is the sum over the classes of the sums over their orbits. -/
theorem weightCount_eq_finsum {J : PlusPath D} (m : Fin D.k) {x y : D.Generator} {n : ℤ}
    (g : ∀ a b : D.Generator, Cls D.lower D.upper a b →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) → ℤ)
    (hfin : Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n)) :
    DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
        (fun a b (t : Disc D.lower D.upper J a b) => g a b t.1.1 t.2.1) (D.w m) x y n =
      ∑ᶠ φ ∈ {φ | IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n},
        ∑ᶠ O ∈ Orbits D.lower D.upper J φ, g x y φ O := by
  classical
  set P := {p : Cls D.lower D.upper x y ×
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
    p.1 ∈ levelClasses D m x y n ∧ p.2 ∈ Orbits D.lower D.upper J p.1}
  let e : DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n ≃ P :=
    { toFun := fun t => ⟨(t.1.1.1, t.1.2.1), ⟨t.1.1.2, t.2⟩, t.1.2.2⟩
      invFun := fun p => ⟨⟨⟨p.1.1, p.2.1.1⟩, ⟨p.1.2, p.2.2⟩⟩, p.2.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : P.Finite := @toFinite _ P (Finite.of_equiv _ e)
  have h₀ : DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
      (fun a b (t : Disc D.lower D.upper J a b) => g a b t.1.1 t.2.1) (D.w m) x y n =
      ∑ᶠ p ∈ P, g x y p.1 p.2 := by
    rw [← finsum_set_coe_eq_finsum_mem]
    exact finsum_eq_of_bijective e e.bijective fun _ => rfl
  rw [h₀, finsum_mem_def, finsum_curry _ (hP.subset support_indicator_subset), finsum_mem_def]
  refine finsum_congr fun φ => ?_
  by_cases hφ : φ ∈ levelClasses D m x y n
  · rw [indicator_of_mem hφ, finsum_mem_def]
    refine finsum_congr fun O => ?_
    by_cases hO : O ∈ Orbits D.lower D.upper J φ
    · rw [indicator_of_mem hO, indicator_of_mem (show (φ, O) ∈ P from ⟨hφ, hO⟩)]
    · rw [indicator_of_notMem hO, indicator_of_notMem fun h : (φ, O) ∈ P => hO h.2]
  · rw [indicator_of_notMem hφ]
    exact finsum_eq_zero_of_forall_eq_zero fun O =>
      indicator_of_notMem (fun h : (φ, O) ∈ P => hφ h.1) _

/-- **Equal sums over each class give equal counts**, where the orbits of the first path are
finitely many over each class and as many as those of the second, whose discs are finitely many. -/
theorem weightCount_congr {J K : PlusPath D} (m : Fin D.k) {x y : D.Generator} {n : ℤ}
    (g g' : ∀ a b : D.Generator, Cls D.lower D.upper a b →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) → ℤ)
    (hfin : Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) K x y n))
    (hcard : ∀ φ : Cls D.lower D.upper x y, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n →
        (Orbits D.lower D.upper J φ).Finite ∧
          (Orbits D.lower D.upper K φ).ncard = (Orbits D.lower D.upper J φ).ncard)
    (hsum : ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n →
        ∑ᶠ O ∈ Orbits D.lower D.upper K φ, g x y φ O =
          ∑ᶠ O ∈ Orbits D.lower D.upper J φ, g' x y φ O) :
    DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
        (fun a b (t : Disc D.lower D.upper K a b) => g a b t.1.1 t.2.1) (D.w m) x y n =
      DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
        (fun a b (t : Disc D.lower D.upper J a b) => g' a b t.1.1 t.2.1) (D.w m) x y n := by
  have hfinJ : Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n) := by
    set C := {φ | φ ∈ levelClasses D m x y n ∧ (Orbits D.lower D.upper K φ).Nonempty}
    have hC : C.Finite := (finite_range fun t : DiscLevels.LevelDisc D.lower D.upper (D.w m) K
        x y n => t.1.1.1).subset fun φ ⟨⟨hμ, hn⟩, O, hO⟩ => ⟨⟨⟨⟨φ, hμ⟩, O, hO⟩, hn⟩, rfl⟩
    have hS : (⋃ φ ∈ C, ({φ} : Set _) ×ˢ Orbits D.lower D.upper J φ).Finite :=
      hC.biUnion fun φ hφ => (finite_singleton φ).prod (hcard φ hφ.1.1 hφ.1.2).1
    refine @Finite.of_injective _ _ hS.to_subtype (fun t => ⟨(t.1.1.1, t.1.2.1), ?_⟩) ?_
    · have hφ : (Orbits D.lower D.upper K t.1.1.1).Nonempty := by
        obtain ⟨hf, hc⟩ := hcard _ t.1.1.2 t.2
        exact nonempty_of_ncard_ne_zero (hc.trans_ne
          ((ncard_pos hf).2 ⟨_, t.1.2.2⟩).ne')
      exact mem_iUnion₂.2 ⟨t.1.1.1, ⟨⟨t.1.1.2, t.2⟩, hφ⟩, rfl, t.1.2.2⟩
    · rintro ⟨⟨⟨φ, _⟩, O, _⟩, _⟩ ⟨⟨⟨φ', _⟩, O', _⟩, _⟩ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val h)
      rfl
  rw [weightCount_eq_finsum m g hfin, weightCount_eq_finsum m g' hfinJ]
  exact finsum_congr fun φ => finsum_congr fun hφ => hsum φ hφ.1 hφ.2

variable {A : AnalyticData D}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {N : ℕ}

/-- **A regular path with the signed counts up to `N`**, in any generic set and for every system of
orientations on all tamed paths. -/
theorem exists_tamedCount_eq_of_regularUpTo (hk : D.k = 1) (hD : D.IsAdmissible)
    (h : IsPlusRegularUpTo A J₀ N)
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop}
    (hP : A.HoldsForGenericPath P) :
    ∃ K, P K ∧ IsPlusRegular A K ∧ ∀ (õ : TamedOrientations D) (m : Fin D.k)
      (S : Set D.Generator) (x y : S) (n : ℤ), n ≤ (N : ℤ) →
        tamedCount õ m K S x y n = tamedCount õ m J₀ S x y n := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have := D.finite_generator
  have := A.isCountablyGenerated_nhdsWithin_isPath h.1
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  obtain ⟨M, e, T⟩ := A.exists_isStripTarget
  have hne : ∀ {x y : D.Generator} {φ : Cls D.lower D.upper x y},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 → ∀ {K : PlusPath D},
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, ∃ z z', u z ≠ u z' := fun {x y φ} hμ {K} u hu =>
    GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 hμ
      one_ne_zero hu.2.choose hu.2.choose_spec.1
  have hlow : ∀ (m : Fin D.k) {x y : D.Generator} {φ : Cls D.lower D.upper x y} {n : ℤ},
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n → n ≤ (N : ℤ) →
      ∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ r → r ≤ (N : ℤ) :=
    fun m x y φ n hn hle i r hr => by
      rw [Subsingleton.elim i m] at hr
      rwa [(existsUnique_mult φ (D.w_notMem m)).unique hr hn]
  have hev : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, A.IsPath K ∧
      ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y)
        (_ : ∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ r →
          r ≤ (N : ℤ)), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (Orbits D.lower D.upper J₀ φ).Finite ∧
          (Orbits D.lower D.upper K φ).ncard = (Orbits D.lower D.upper J₀ φ).ncard := by
    filter_upwards [A.eventually_forall_ncard_eq_of_multiplicity_le h.1 hD T hp hp' N
      (fun x y φ μ hle hμ v hv hne' => h.one_le_index hle hμ hv hne')
      (h.exists_gradient_le hk hD T), eventually_mem_nhdsWithin] with K hK hKA
    exact ⟨hKA, fun x y φ hle hμ =>
      hK x y φ hle hμ fun u hu => h.2 x y φ 1 hμ le_rfl hle u hu (hne hμ u hu)⟩
  obtain ⟨U, hU, hUE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  obtain ⟨K₁, hK₁U, hK₁path, hK₁⟩ := A.toNearlySymmetricData.exists_generic_near
    (holdsForGenericPath_isPlusRegular A) h.1 hU
  obtain ⟨-, hcard₁⟩ := hUE ⟨hK₁U, hK₁path⟩
  have hfinK : ∀ {K : PlusPath D}, IsPlusRegular A K → ∀ (m : Fin D.k) (x y : D.Generator) n,
      Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) K x y n) := fun hK m x y n =>
    A.finite_levelDisc hp hp' hK.1 hK.2 hk m hw (hasDomainAntichain_of_isAdmissible hD univ)
      (mem_univ x) (mem_univ y) n
  -- finitely many classes up to `N` have discs of the path
  have hclasses : ∀ x y : D.Generator, {φ : Cls D.lower D.upper x y |
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      (∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ r → r ≤ (N : ℤ)) ∧
      (Orbits D.lower D.upper J₀ φ).Nonempty}.Finite := fun x y => by
    let i₀ : Fin D.k := ⟨0, by omega⟩
    refine (Set.finite_iUnion fun r : Fin (N + 1) => @finite_range _ _
      (fun t : DiscLevels.LevelDisc D.lower D.upper (D.w i₀) K₁ x y (r : ℤ) => t.1.1.1)
      (hfinK hK₁ i₀ x y r)).subset fun φ ⟨hμ, hle, hne'⟩ => ?_
    obtain ⟨hf, hc⟩ := hcard₁ x y φ hle hμ
    obtain ⟨O, hO⟩ := nonempty_of_ncard_ne_zero (hc.trans_ne ((ncard_pos hf).2 hne').ne')
    obtain ⟨u, hu, -⟩ := id hO
    obtain ⟨n, hn, -⟩ := existsUnique_mult φ (D.w_notMem i₀)
    have h0 : 0 ≤ n := GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hK₁path hu
      (D.w_notMem i₀) hn
    have h1 := hle i₀ n hn
    exact mem_iUnion.2 ⟨⟨n.toNat, by omega⟩,
      ⟨⟨⟨⟨φ, hμ⟩, O, hO⟩, by rwa [Int.toNat_of_nonneg h0]⟩, rfl⟩⟩
  -- each of them keeps its signed count
  have hsign : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀,
      ∀ (q : D.Generator × D.Generator) (φ : Cls D.lower D.upper q.1 q.2),
      φ ∈ {φ | IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ r →
          r ≤ (N : ℤ)) ∧
        (Orbits D.lower D.upper J₀ φ).Nonempty} →
      (Orbits D.lower D.upper K φ).Finite →
      ∀ o : CoherentOrientation
          {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
        ∑ᶠ O ∈ Orbits D.lower D.upper K φ, o.diskSign (x := q.1) (y := q.2) K φ O =
          ∑ᶠ O ∈ Orbits D.lower D.upper J₀ φ, o.diskSign (x := q.1) (y := q.2) J₀ φ O :=
    eventually_all.2 fun q => (hclasses q.1 q.2).eventually_all.2 fun φ ⟨hμ, hle, _⟩ =>
      FarFloer.Signs.eventually_forall_finsum_diskSign_eq_of_straight D.isCurveFamily_lower
        D.isCurveFamily_upper D.crosses D.contMDiff_lower D.contMDiff_upper
        (FarFloer.Signs.isStraightJoining_const A.toNearlySymmetricData h.1 0)
        (fun u hu => (TR.eventually_class_eq hu).mono fun v hv hv' _ => hv hv')
        (eventually_mem_nhdsWithin.mono fun K hK => FarFloer.Signs.isTamedPath_of_isPath hK)
        (tendsto_id.mono_left nhdsWithin_le_nhds)
        (fun u hu => TR.hasSmoothDiscs A q.1 q.2 ⟨J₀, h.1⟩ u
          (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, h.1⟩).1 hu).1)
        (eventually_mem_nhdsWithin.mono fun K hK u hu =>
          isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hK hu.2.1 hu.2.2.2)
        (fun u hu => ⟨hne hμ u hu, FarFloer.Signs.exists_smallChart_four h.1 hμ hu hp hp'
          (h.2 q.1 q.2 φ 1 hμ le_rfl hle u hu (hne hμ u hu))⟩)
        (hcard₁ q.1 q.2 φ hle hμ).1
        (hev.mono fun K hK => (hK.2 q.1 q.2 φ hle hμ).2)
  obtain ⟨V, hV, hVE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hev.and hsign)
  obtain ⟨K, hKV, hKpath, hall⟩ := A.toNearlySymmetricData.exists_generic_near
    (A.holdsForGenericPath_forall (ι := Bool) (P := fun i => cond i P (IsPlusRegular A))
      (Bool.forall_bool.2 ⟨holdsForGenericPath_isPlusRegular A, hP⟩)) h.1 hV
  obtain ⟨⟨-, hcK⟩, hsK⟩ := hVE ⟨hKV, hKpath⟩
  have hK : IsPlusRegular A K := hall false
  refine ⟨K, hall true, hK, fun õ m S x y n hnN => ?_⟩
  have hfin := hfinK hK m x.1 y.1 n
  refine weightCount_congr m (fun a b φ O => õ.diskSign (x := a) (y := b) K φ O)
    (fun a b φ O => õ.diskSign (x := a) (y := b) J₀ φ O) hfin
    (fun φ hμ hn => hcK x.1 y.1 φ (hlow m hn hnN) hμ) fun φ hμ hn => ?_
  obtain ⟨-, hc⟩ := hcK x.1 y.1 φ (hlow m hn hnN) hμ
  have hfK : (Orbits D.lower D.upper K φ).Finite :=
    Set.finite_coe_iff.1 (Finite.of_injective
      (fun O : Orbits D.lower D.upper K φ =>
        (⟨⟨⟨φ, hμ⟩, O⟩, hn⟩ : DiscLevels.LevelDisc D.lower D.upper (D.w m) K x.1 y.1 n))
      fun O O' hOO => eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val hOO)).2)
  rcases (Orbits D.lower D.upper J₀ φ).eq_empty_or_nonempty with h0 | h1
  · rw [h0, ncard_empty, ncard_eq_zero hfK] at hc
    rw [hc, h0]
    simp
  · exact hsK (x.1, y.1) φ ⟨hμ, hlow m hn hnN, h1⟩ hfK õ

end FurtherProofs.DInvariant.HeegaardFloer

end
