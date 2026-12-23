/-
Lemmas only: finger models double the groups of all bidegrees.
-/
import Canon.Lemmas.FloerApplications.Signs.Levels.Proofs.FingerDoubling
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.BidegreeGroups

/-!
# A finger model adds one copy in every bidegree

At the complex structures the signed complex of a finger model over a nice diagram is, up to signs
of the generators, two copies of that of the smaller diagram.  The copy of the point `x₀` lies one
degree and one level above that of `y₀`, so finger models with straight crossings double the groups
of all bidegrees.

## Main results

* `FurtherNotions.SignedKnotFloer.nonempty_bidegreeGroup_finger`: the groups of a finger model.
* `FurtherNotions.SignedKnotFloer.isDoubledByFingers_hasBidegreeGroups`: the doubling.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.BP FarFloer.Signs
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.SignedKnotFloer

/-- **One copy more** is the sum of a bidegree and the one below in both numbers. -/
theorem nonempty_copiedGroup_diagonal_succ (M : ℤ × ℤ → Type) [∀ b, AddCommGroup (M b)] (n : ℕ)
    (b : ℤ × ℤ) :
    Nonempty (copiedGroup (fun k => M (b + (k, k))) (n + 1) 0 ≃+
      copiedGroup (fun k => M (b + (k, k))) n 0 ×
        copiedGroup (fun k => M (b - (1, 1) + (k, k))) n 0) := by
  have hcongr : ∀ {a c : ℤ × ℤ}, a = c → Nonempty (M a ≃+ M c) := by
    rintro a _ rfl
    exact ⟨AddEquiv.refl _⟩
  obtain ⟨e⟩ := nonempty_copiedGroup_succ (fun k => M (b + (k, k))) n 0
  exact ⟨e.trans ((AddEquiv.refl _).prodCongr (AddEquiv.piCongrRight fun s =>
    (hcongr (by ext <;> simp <;> ring)).some))⟩

variable {D : PointedDiagram} {P : PairData D} {H V L : Set D.Surface} {j : Fin D.k}
  {x₀ y₀ zn q : D.Surface} {z : Finset D.Surface}

/-- **The group of a bidegree at the complex structure.**  A path regular for the hat complex of a
rigid nice diagram gives in every bidegree the group of the complex structure. -/
theorem nonempty_bidegreeGroup_addEquiv_complexStructurePath (A : AnalyticData D)
    (hR : IsRigid D z) (hn : IsNiceForW D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hr : D.IsHatRegular p J)
    (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {N : D.Generator → ℤ × ℤ} (hN : IsBigrading D z N) (b : ℤ × ℤ) :
    Nonempty (bidegreeGroup D z o J N b ≃+
      bidegreeGroup D z o (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
        N b) := by
  obtain ⟨O, hO, hOK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (eventually_signedCount_eq_complexStructurePath A hR hn)
  obtain ⟨J₁, hJ₁, hp₁, -, hr₁⟩ := A.exists_generic_near_complexStructure
    (A.holdsForGenericPath_isMinusRegular hp hp') hO
  have h : Nonempty (bidegreeGroup D z o J N b ≃+
      supportedHomology (blockedDifferential z o J₁) {x | N x = b} {x | N x = b + (1, 0)}) :=
    nonempty_bidegreeGroup_addEquiv_of_isRigid (P := ⟨D, z⟩) hR hp hp' o hJ hr hp₁
      hr₁.isHatRegular hN b
  have he : blockedDifferential z o J₁ = blockedDifferential z o
      (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) := by
    simp only [blockedDifferential, hOK ⟨hJ₁, hp₁⟩ o]
  rwa [he] at h

open Classical in
/-- The smaller pair of a degree and a level, each raised by the height of the new point, is such a
pair for a finger model. -/
theorem IsBigrading.finger (h : P.IsFingerModel H V L j x₀ y₀) (hd2 : 2 ≤ D.d)
    (hz : P.IsFingerMarking H V L z zn q) {N : D.Generator → ℤ × ℤ} (hN : IsBigrading D z N) :
    IsBigrading P.addPair (insert zn z) fun g => N (P.generatorEquiv.symm g).1 +
      (height x₀ ((P.generatorEquiv.symm g).2 : D.Surface),
        height x₀ ((P.generatorEquiv.symm g).2 : D.Surface)) := by
  refine ⟨fun x y m hm => ?_, h.level_eq hd2 (hasIndexFormula P.addPair) hz hN.level⟩
  obtain ⟨⟨t, u⟩, rfl⟩ := P.generatorEquiv.surjective x
  obtain ⟨⟨t', v⟩, rfl⟩ := P.generatorEquiv.surjective y
  have := hN.degree _ _ _ (h.degree_eq hd2 (hasIndexFormula P.addPair) hm)
  simp only [Equiv.symm_apply_apply, Prod.fst_add]
  linarith

open Classical in
/-- **The groups of a finger model at the complex structures**: in each bidegree those of the
smaller diagram in this bidegree and in the one below in both numbers. -/
theorem nonempty_bidegreeGroup_finger (h : P.IsFingerModel H V L j x₀ y₀)
    (hz : P.IsFingerMarking H V L z zn q) (hd2 : 2 ≤ D.d) (hnice : IsNiceForW D)
    (hnice' : IsNiceForW P.addPair) (hR : IsRigid D z) (hR' : IsRigid P.addPair (insert zn z))
    (hsign : ∀ u, HasAppendedSigns P u) {A : AnalyticData D} (A' : AnalyticData P.addPair)
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (o' : CoherentOrientation {J | A'.IsPath J} (torus (range ∘ P.addPair.lower))
      (torus (range ∘ P.addPair.upper)))
    {N : D.Generator → ℤ × ℤ} (hN : IsBigrading D z N) (b : ℤ × ℤ) :
    Nonempty (bidegreeGroup P.addPair (insert zn z) o' (complexStructurePath (d := P.addPair.d)
          (SymmetricProductSpace P.addPair.Surface P.addPair.d))
        (fun g => N (P.generatorEquiv.symm g).1 +
          (height x₀ ((P.generatorEquiv.symm g).2 : D.Surface),
            height x₀ ((P.generatorEquiv.symm g).2 : D.Surface))) b ≃+
      bidegreeGroup D z o (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          N b ×
        bidegreeGroup D z o (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          N (b - (1, 1))) := by
  set J' := complexStructurePath (d := P.addPair.d)
    (SymmetricProductSpace P.addPair.Surface P.addPair.d)
  set J := complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)
  obtain ⟨σ, hσ⟩ := exists_signs_signedCount_finger h hz hd2 hnice hnice' hR hR' hsign A' o o'
  have hmem : ∀ u : ↥(range P.a ∩ range P.b), u = ⟨y₀, h.mem_inter.2⟩ ∨ u = ⟨x₀, h.mem_inter.1⟩ :=
    fun u => by
    have := h.range_inter.le u.2
    rcases this with e | e
    exacts [.inr (Subtype.ext e), .inl (Subtype.ext e)]
  set δ := blockedDifferential (D := P.addPair) (insert zn z) o' J'
  -- the copy at a common point
  let copy (u : ↥(range P.a ∩ range P.b)) (c : ℤ × ℤ) : Set P.addPair.Generator :=
    (fun t => P.generatorEquiv (t, u)) '' {t | N t = c}
  have hblock : ∀ (u : ↥(range P.a ∩ range P.b)) (t : D.Generator),
      ∀ y ∉ range (fun t => P.generatorEquiv (t, u)),
      δ (single (P.generatorEquiv (t, u)) 1) y = 0 := fun u t y hy => by
    obtain ⟨⟨t', v⟩, rfl⟩ := P.generatorEquiv.surjective y
    rw [blockedDifferential_single_apply, hσ, if_neg]
    rintro rfl
    exact hy ⟨t', rfl⟩
  have hcopy : ∀ (u : ↥(range P.a ∩ range P.b)) (c c' : ℤ × ℤ),
      Nonempty (supportedHomology δ (copy u c) (copy u c') ≃+
        supportedHomology (blockedDifferential z o J) {t | N t = c} {t | N t = c'}) :=
    fun u c c' => by
    obtain ⟨e⟩ := nonempty_supportedHomology_addEquiv_signedCopy (blockedDifferential z o J) δ
      (ι := fun t => P.generatorEquiv (t, u))
      (fun t t' ht => congrArg Prod.fst (P.generatorEquiv.injective ht)) (fun t => σ t u)
      (fun t t' => by
        rw [blockedDifferential_single_apply, blockedDifferential_single_apply, hσ, if_pos rfl])
      (hblock u) {t | N t = c} {t | N t = c'}
    exact ⟨e.symm⟩
  have hstay : ∀ (u : ↥(range P.a ∩ range P.b)) (c : ℤ × ℤ), ∀ v ∈ supported ℤ ℤ (copy u c),
      δ v ∈ supported ℤ ℤ (copy u (c - (1, 0))) := fun u c => by
    have hle : supported ℤ ℤ (copy u c) ≤ (supported ℤ ℤ (copy u (c - (1, 0)))).comap δ := by
      rw [supported_eq_span_single ℤ (copy u c), Submodule.span_le]
      rintro _ ⟨_, ⟨t, rfl, rfl⟩, rfl⟩
      refine (mem_supported' ℤ _).2 fun y hy => ?_
      by_cases hyr : y ∈ range fun t => P.generatorEquiv (t, u)
      · obtain ⟨t', rfl⟩ := hyr
        have h0 := (mem_supported' ℤ _).1 (hN.blockedDifferential_single_mem o J t) t'
          fun ht' => hy ⟨t', ht', rfl⟩
        rw [blockedDifferential_single_apply] at h0
        rw [blockedDifferential_single_apply, hσ, if_pos rfl, h0, mul_zero]
      · exact hblock u t y hyr
    exact fun v hv => hle hv
  have hset : ∀ c : ℤ × ℤ, {g | N (P.generatorEquiv.symm g).1 +
      (height x₀ ((P.generatorEquiv.symm g).2 : D.Surface),
        height x₀ ((P.generatorEquiv.symm g).2 : D.Surface)) = c} =
      copy ⟨y₀, h.mem_inter.2⟩ c ∪ copy ⟨x₀, h.mem_inter.1⟩ (c - (1, 1)) := fun c => by
    ext g
    obtain ⟨⟨t, u⟩, rfl⟩ := P.generatorEquiv.surjective g
    simp only [copy, mem_ofPred_eq, mem_union, mem_image, Equiv.symm_apply_apply,
      P.generatorEquiv.injective.eq_iff, Prod.mk.injEq]
    rcases hmem u with rfl | rfl
    · simp [h.height_eq.2, h.ne, Prod.mk_zero_zero]
    · simp [h.height_eq.1, h.ne.symm, eq_sub_iff_add_eq]
  have hdisj : ∀ c c' : ℤ × ℤ,
      Disjoint (copy ⟨y₀, h.mem_inter.2⟩ c) (copy ⟨x₀, h.mem_inter.1⟩ c') := fun c c' =>
    Set.disjoint_left.2 fun g ⟨t, _, ht⟩ ⟨t', _, ht'⟩ => h.ne
      (congrArg (fun p => (p.2 : D.Surface)) (P.generatorEquiv.injective (ht'.trans ht.symm)))
  have hshift : ∀ (c : ℤ × ℤ) (k : ℤ), c + (k, 0) - (1, 0) = c + (k - 1, 0) := fun c k => by
    rw [add_sub_assoc, Prod.mk_sub_mk, sub_zero]
  have e := nonempty_supportedHomology_equiv_prod (D := δ)
    (B := fun k : ℤ => copy ⟨y₀, h.mem_inter.2⟩ (b + (k, 0)))
    (N := fun k : ℤ => copy ⟨x₀, h.mem_inter.1⟩ (b - (1, 1) + (k, 0))) (fun _ => hdisj _ _)
    (fun k v hv => hshift b k ▸ hstay _ _ v hv)
    (fun k v hv => hshift (b - (1, 1)) k ▸ hstay _ _ v hv) 0
  beta_reduce at e
  rw [Prod.mk_zero_zero, add_zero, add_zero, zero_add] at e
  unfold bidegreeGroup
  rw [hset, hset, add_sub_right_comm b (1, 0) (1, 1)]
  exact ⟨e.some.symm.toAddEquiv.trans ((hcopy _ _ _).some.prodCongr (hcopy _ _ _).some)⟩

/-- **Finger models double the groups of all bidegrees.** -/
theorem isDoubledByFingers_hasBidegreeGroups {M : ℤ × ℤ → Type} [∀ b, AddCommGroup (M b)] :
    IsDoubledByFingers (HasBidegreeGroups M) := by
  classical
  intro G P H V L j x₀ y₀ zn q h hz _ hd2 hnice hnice' hcross hR _ hR' n hG
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp := Orientation.two_lt_four
  have hp' := Orientation.four_ne_top
  obtain ⟨hspan, hG⟩ := hG
  refine ⟨fun γ => windingSpan_mono ?_ (hspan γ), fun A' => ?_⟩
  · exact union_subset_union (range_subset_range_iff_exists_comp.2 ⟨Fin.succ, rfl⟩)
      (range_subset_range_iff_exists_comp.2 ⟨Fin.succ, rfl⟩)
  obtain ⟨A⟩ := Diag.nonempty_analyticData G.1
  obtain ⟨J, ⟨o, N, hN, hgroup⟩, hJ, hJr⟩ :=
    Grid.exists_and_of_holdsForGenericPath A.toNearlySymmetricData (hG A)
      (A.holdsForGenericPath_isMinusRegular hp hp')
  obtain ⟨o'⟩ := nonempty_pointedOrientation A'
  obtain ⟨T', hT', hd', hreg'⟩ := A'.holdsForGenericPath_isMinusRegular hp hp'
  refine ⟨T', hT', hd', fun J' hJT => ⟨o', _, hN.finger h hd2 hz, fun b => ?_⟩⟩
  have hat : ∀ c, Nonempty (bidegreeGroup G.1 G.2 o
      (complexStructurePath (d := G.1.d) (SymmetricProductSpace G.1.Surface G.1.d)) N c ≃+
      copiedGroup (fun k => M (c + (k, k))) n 0) := fun c => by
    obtain ⟨e⟩ := nonempty_bidegreeGroup_addEquiv_complexStructurePath A hR hnice hJ hp hp'
      hJr.isHatRegular o hN c
    obtain ⟨f⟩ := hgroup c
    exact ⟨e.symm.trans f⟩
  obtain ⟨e⟩ := nonempty_bidegreeGroup_addEquiv_complexStructurePath (D := P.addPair) A' hR'
    hnice' (hreg' J' hJT).1 hp hp' (hreg' J' hJT).2.isHatRegular o' (hN.finger h hd2 hz) b
  obtain ⟨f⟩ := nonempty_bidegreeGroup_finger h hz hd2 hnice hnice' hR hR'
    (hasAppendedSigns_of_straight h hcross) A' o o' hN b
  obtain ⟨g⟩ := nonempty_copiedGroup_diagonal_succ M n b
  exact ⟨e.trans (f.trans (((hat b).some.prodCongr (hat (b - (1, 1))).some).trans g.symm))⟩

end FurtherNotions.SignedKnotFloer

end
