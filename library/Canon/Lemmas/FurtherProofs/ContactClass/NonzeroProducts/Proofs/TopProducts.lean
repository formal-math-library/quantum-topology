/-
A product of Floer classes that is not zero gives one with the top generator.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.ChangedData
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.LensPoints
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SubordinateTable
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SubordinateTop
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopExistence
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.LeibnizRule

/-!
# Products with the top generator

Let the last two of three families of circles be in subordinate position, with one meridian.  Every
generator of the two comes from the top one by points in lenses, each of which changes the upper
corner of one band to the lower one.  By the Leibniz rule all products are boundaries when those
with the top generator are, so some product with the top generator is not zero when any product of
Floer classes is not.

## Main definitions

* `FurtherProofs.ContactClass.IsLed`: chains with one generator on the level zero.
* `FurtherProofs.ContactClass.IsNullCorner`: cycles of the last two families all of whose products
  are boundaries.

## Main results

* `FurtherProofs.ContactClass.IsNullCorner.loop`: the Leibniz rule.
* `FurtherProofs.ContactClass.exists_isNullCorner`: all generators come from the top one.
* `FurtherProofs.ContactClass.HasNonzeroProduct.exists_apply_notMem_range`: the product with the
  top generator.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
  FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles triangles_of_neg)
open FurtherTheory.RibbonMaps (loopDiscs)
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.FlavourLevels (IsClassClosed restrictCoeff hasDomainAntichain_of_isAdmissible)
open scoped ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.ContactClass

/-- The part of level zero of the chain is one generator. -/
def IsLed {A : Type*} (θ : A × ↥(Iic (0 : ℤ)) →₀ ZMod 2) (a : A) : Prop :=
  θ (a, ⟨0, mem_Iic.2 le_rfl⟩) = 1 ∧ ∀ b, b ≠ a → θ (b, ⟨0, mem_Iic.2 le_rfl⟩) = 0

/-- Sums over such a chain of numbers that vanish in negative degrees. -/
theorem IsLed.sum_eq {A : Type*} {θ : A × ↥(Iic (0 : ℤ)) →₀ ZMod 2} {a : A} (h : IsLed θ a)
    {c : A → ℤ → ZMod 2} (hc : ∀ b n, n < 0 → c b n = 0) :
    (θ.sum fun p r => r * c p.1 p.2) = c a 0 := by
  refine (Finset.sum_eq_single (a, ⟨0, mem_Iic.2 le_rfl⟩) (fun p _ hne => ?_) fun hn => ?_).trans ?_
  · obtain ⟨b, k, hk⟩ := p
    rcases (show k ≤ 0 from hk).lt_or_eq with hlt | rfl
    · exact mul_eq_zero_of_right _ (hc _ _ hlt)
    · exact mul_eq_zero_of_left (h.2 b fun e => hne (by rw [e])) _
  · exact mul_eq_zero_of_left (Finsupp.notMem_support_iff.1 hn) _
  · exact (congrArg (· * c a 0) h.1).trans (one_mul _)

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- **The antichains of domains** of an admissible multi-diagram with torsion generators at the
second vertex, for a flavour without negative levels. -/
theorem isProductSetting_of_isAdmissible (hk : D.k = 1) (hD : D.IsAdmissible) (m : Fin D.k)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {S : Set (D.Generator i j)}
    (hS : IsClassClosed (D.pair i j hij) S) {f : Flavour} (hf : (-1 : ℤ) ∉ f.levels) :
    IsProductSetting D m f .minus f S (torsionGenerators D m j l)
      (univ : Set (D.Generator i l)) := by
  have g := hasBlockGuard_torsionGenerators (T := univ) (m := m) hk hjl (mem_univ j) (mem_univ l)
    (fun P hP hpos p hp => by
      by_contra hne
      obtain ⟨-, q, hq, hlt⟩ := hD P (isMultiPeriodicDomain_of_blockDomains hP) ⟨p, hp, hne⟩
      exact (hpos q hq).not_gt hlt) ∅
  exact
    { ne := ⟨hij, hjl, hil⟩
      one := hk
      fst := ⟨hS, hasDomainAntichain_of_isAdmissible (hD.pair hij) _, fun h => absurd h hf⟩
      snd := isDiscSetting_of_hasDomainGuard hjl (isClassClosed_torsionGenerators m hjl)
        (g.mono subset_rfl (empty_subset _) subset_rfl) fun _ => g
      top := ⟨fun _ _ _ => iff_of_true trivial trivial,
        hasDomainAntichain_of_isAdmissible (hD.pair hil) _, fun h => absurd h hf⟩
      triangles := fun x _ y _ v _ => hasTriangleAntichain_of_isAdmissible hD hij hjl hil x y v
      finite := fun h => absurd h hf }

/-- Homotopic maps take a cycle to homologous chains. -/
theorem sub_mem_range_of_areHomotopicAt {m : Fin D.k} {f : Flavour} {a b : Fin N}
    {S : Set (D.Generator i j)} {S' : Set (D.Generator a b)} {P P' : D.PathOn}
    {φ ψ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)}
    (h : AreHomotopicAt m P P' φ ψ) {x : S × f.levels →₀ ZMod 2}
    (hx : pathDifferential m f S P x = 0) :
    φ x - ψ x ∈ LinearMap.range (pathDifferential m f S' P') := by
  obtain ⟨-, -, h, -, e⟩ := h
  refine ⟨h x, ?_⟩
  have := LinearMap.congr_fun e x
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, hx, map_zero,
    add_zero] at this
  exact this.symm

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {m : Fin D.k} {S : Set (D.Generator i j)}
  {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}

variable (m S J K) in
/-- The cycle `θ` of torsion generators at the second vertex takes all cycles to boundaries. -/
def IsNullCorner (θ : torsionGenerators D m j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2) : Prop :=
  levelDifferential (restrictCoeff (discs m (J j l)) (torsionGenerators D m j l)
    (torsionGenerators D m j l)) (Iic 0) θ = 0 ∧
  ∀ x, pathDifferential m .hat S (J i j) x = 0 →
    levelMap (cornerSum (fun (x : S) (y : torsionGenerators D m j l)
      (v : (univ : Set (D.Generator i l))) => triangles m K x.1 y.1 v.1) θ) Flavour.hat.levels x ∈
        LinearMap.range (pathDifferential m .hat (univ : Set (D.Generator i l)) (J i l))

/-- **The Leibniz rule** for such cycles. -/
theorem IsNullCorner.loop {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
    (H : IsProductSetting D m .hat .minus .hat S (torsionGenerators D m j l)
      (univ : Set (D.Generator i l)))
    (hK : Δ.IsRegularFamily 3 J i j l K) (hP : Δ.IsRegularPath 3 i j hij (J i j))
    (hQ : Δ.IsRegularPath 3 j l hjl (J j l)) (hR : Δ.IsRegularPath 3 i l hil (J i l))
    {ι : Type*} [Fintype ι] {q : ι → D.Surface} (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e)
    {θ : torsionGenerators D m j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (h : IsNullCorner m S J K θ) :
    IsNullCorner m S J K (levelMap (restrictCoeff (loopDiscs (D.curve j) (D.curve l) (D.w m) q
      (J j l)) (torsionGenerators D m j l) (torsionGenerators D m j l)) (Iic 0) θ) := by
  refine ⟨levelDifferential_loopDiscs H hQ hq h.1, fun x hx => ?_⟩
  have e := sub_mem_range_of_areHomotopicAt
    (areHomotopicAt_rightProduct_loopMap H hK hP hQ hR hq h.1) hx
  refine (Submodule.sub_mem_iff_left _ ?_).1 e
  have h₁ := (H.fst.isEquivariantChainMap_loopMap (m := m) H.one hP hq).2
  have h₃ := (H.top.isEquivariantChainMap_loopMap (m := m) H.one hR hq).2
  refine add_mem (h.2 _ ?_) ?_
  · exact (LinearMap.congr_fun h₁ x).symm.trans
      ((congrArg (loopMap m .hat S q (J i j)) hx).trans (map_zero _))
  · obtain ⟨u, hu⟩ := h.2 x hx
    exact ⟨loopMap m .hat univ q (J i l) u, (LinearMap.congr_fun h₃ u).symm.trans
      (congrArg (loopMap m .hat univ q (J i l)) hu)⟩

open scoped Classical in
/-- **Every generator is the highest part of such a cycle** when the top is. -/
theorem exists_isNullCorner {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
    (H : IsProductSetting D m .hat .minus .hat S (torsionGenerators D m j l)
      (univ : Set (D.Generator i l)))
    (hK : Δ.IsRegularFamily 3 J i j l K) (hP : Δ.IsRegularPath 3 i j hij (J i j))
    (hQ : Δ.IsRegularPath 3 j l hjl (J j l)) (hR : Δ.IsRegularPath 3 i l hil (J i l))
    {ι C : Type*} [Fintype ι]
    {T : RegionTable (range ∘ D.curve j) (range ∘ D.curve l) (range D.w) (ι × Bool) C}
    {e : ι × Bool → C} (hinj : Injective e)
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none)
    (hchoice : ∀ x : D.Generator j l, IsBandChoice T e x.1)
    (hodd : ∀ (y x : D.Generator j l) i s, IsFlip T e y.1 x.1 i →
      Odd (Nat.card {t : Degeneration.Disc (D.curve j) (D.curve l) (J j l) y x //
        FloerAnalysis.IsDomain (range ∘ D.curve j) (range ∘ D.curve l) t.1.1
          (T.spread (Pi.single (i, s) 1))}))
    (hflip : ∀ (x : D.Generator j l) i, (T.crossing (e (i, false)) : D.Surface) ∈
      SymmetricProductSpace.points x.1 → ∃ y : D.Generator j l, IsFlip T e y.1 x.1 i)
    (htor : ∀ y, y ∈ torsionGenerators D m j l) {top : D.Generator j l}
    (huniq : ∀ x : D.Generator j l, lowerCount T e x.1 = 0 → x = top)
    (htop : ∃ θ, IsNullCorner m S J K θ ∧ IsLed θ ⟨top, htor top⟩) (y : D.Generator j l) :
    ∃ θ, IsNullCorner m S J K θ ∧ IsLed θ ⟨y, htor y⟩ := by
  have := (D.pair j l hjl).finite_generator
  induction hr : lowerCount T e y.1 generalizing y with
  | zero => exact huniq y hr ▸ htop
  | succ r ih =>
    obtain ⟨b, hb⟩ : ∃ b, (SymmetricProductSpace.points y.1).count
        (T.crossing (e (b, false)) : D.Surface) ≠ 0 := by
      by_contra! h0
      exact r.succ_ne_zero (hr.symm.trans (Finset.sum_eq_zero fun b _ => h0 b))
    obtain ⟨y₀, hy₀⟩ := hflip y b (Multiset.count_ne_zero.1 hb)
    obtain ⟨θ, hθ, hled⟩ := ih y₀ (by
      have := hy₀.lowerCount_eq hinj
      omega)
    -- a point of the lens off all circles
    obtain ⟨q, hqT, hq⟩ : ∃ q ∈ T.region (b, true), q ∉ ⋃ e, familySet D.curve e := by
      have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
      obtain ⟨p, hp⟩ := T.region_nonempty (b, true)
      have hU : IsOpen (offCurves (range ∘ D.curve j) (range ∘ D.curve l)) :=
        ((isClosed_familySet D.isCurveFamily_curve j).union
          (isClosed_familySet D.isCurveFamily_curve l)).isOpen_compl
      have hT := hU.connectedComponentIn (x := p)
      rw [RegionTable.eq_component (T.region_mem (b, true)) hp] at hT
      exact D.dense_compl_curves.inter_open_nonempty _ hT ⟨p, hp⟩
    have hw := fun x => loopDiscs_zero_eq_ite (B := D.pair j l hjl) hinj he hne H.one hchoice
      (Δ.pairData j l hjl) hQ.path hodd m hqT y₀ x
    have hc := H.snd.hasFlavour_loopDiscs (m := m) (q := fun _ : Unit => q) H.one hQ
    have hlead : ∀ x : torsionGenerators D m j l, levelMap (restrictCoeff (loopDiscs (D.curve j)
        (D.curve l) (D.w m) (fun _ : Unit => q) (J j l)) (torsionGenerators D m j l)
        (torsionGenerators D m j l)) (Iic 0) θ (x, ⟨0, mem_Iic.2 le_rfl⟩) =
          if IsFlip T e y₀.1 x.1.1 b then 1 else 0 := fun x => by
      refine (FlavourLevels.levelMap_apply (FlavourLevels.isSummable_of_finite
        (hc.finite (by simp [Flavour.minus])) _) θ x _).trans ?_
      refine (hled.sum_eq (c := fun a n => restrictCoeff (loopDiscs (D.curve j)
        (D.curve l) (D.w m) (fun _ : Unit => q) (J j l)) (torsionGenerators D m j l)
        (torsionGenerators D m j l) a x (n - 0)) fun a n hn => hc.neg _ _ _ (by omega)).trans ?_
      rw [sub_zero]
      exact hw x
    refine ⟨_, hθ.loop (ι := Unit) H hK hP hQ hR fun _ => hq, (hlead _).trans (if_pos hy₀),
      fun x hx => (hlead x).trans (if_neg fun hf => hx (Subtype.ext (Subtype.ext
        (eq_of_points_eq (hf.points_eq hy₀ (hchoice x.1).1 (hchoice y).1)))))⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A generator of level zero. -/
theorem hatPart_single {G : Type*} {S : Set G} (p : S × Flavour.hat.levels) (r : ZMod 2) :
    hatPart S (Finsupp.single p r) = Finsupp.single p.1.1 r :=
  (congrArg (FlavourLevels.hatLevelEquiv (ZMod 2) (Equiv.refl G)).symm
    Finsupp.mapDomain_single).trans (Finsupp.domLCongr_single ..)

/-- **Chains of level zero and the triangle map.** -/
theorem hatPart_levelMap_cornerSum (hk : D.k = 1) {y : D.Generator j l}
    (hy : y ∈ torsionGenerators D m j l) (hil : i ≠ l)
    (hK : Δ.IsRegularFamily 3 J i j l K) {θ : torsionGenerators D m j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsLed θ ⟨y, hy⟩) (v : S × Flavour.hat.levels →₀ ZMod 2) :
    hatPart univ (levelMap (cornerSum (fun (x : S) (y : torsionGenerators D m j l)
      (v : (univ : Set (D.Generator i l))) => triangles m K x.1 y.1 v.1) θ) Flavour.hat.levels v) =
    triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
      (hatPart S v ⊗ₜ Finsupp.single y 1) := by
  have := (D.pair i l hil).finite_generator
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => simp only [map_add, TensorProduct.add_tmul, hv, hv']
  | single p r =>
    have e₁ : hatPart S (Finsupp.single p r) = r • Finsupp.single p.1.1 1 :=
      (hatPart_single p r).trans (Finsupp.smul_single_one _ _).symm
    have hneg := fun (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) n hn =>
      triangles_of_neg hK m x y v (n := n) hn
    refine Finsupp.ext fun w => ?_
    refine (hatPart_apply (⟨w, trivial⟩ : (univ : Set (D.Generator i l)))).trans ?_
    refine (FlavourLevels.levelMap_single_apply (FlavourLevels.isSummable_hat_plus
      fun _ _ _ hn => FloerTheory.TriangleEdges.cornerSum_of_neg (fun x y v n hn =>
        hneg _ _ _ _ hn) θ _ _ hn).1 _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun ((congrArg (HS.slot (triangleMap (range ∘ D.curve i)
      (range ∘ D.curve j) (range ∘ D.curve l) D.w K) y) e₁).trans (map_smul _ _ _)) w).symm
    refine congrArg (r * ·) (Eq.trans ?_ (triangleMap_single_apply hk m hil K p.1.1 y w).symm)
    have h0 : (p.2 : ℤ) = 0 := p.2.2
    refine (hθ.sum_eq (c := fun y n => triangles m K p.1.1 y.1 w
      ((p.2 : ℤ) - 0 + n)) fun y n hn => hneg _ _ _ _ (by omega)).trans ?_
    rw [h0]
    rfl

/-- **Some product with the top generator is not zero.** -/
theorem HasNonzeroProduct.exists_apply_notMem_range (hk : D.k = 1) (hD : D.IsAdmissible)
    (m : Fin D.k) {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
    (hs : HasSubordinatePosition (D.curve j) (D.curve l) (D.w m) 1) {S : Set (D.Generator i j)}
    (hS : IsClassClosed (D.pair i j hij) S) (h : HasNonzeroProduct D i j l S) {P R : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (S × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(univ : Set (D.Generator i l)) × Flavour.hat.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m .hat hjl P R φ) :
    ∃ x, pathDifferential m .hat S P x = 0 ∧
      φ x ∉ LinearMap.range (pathDifferential m .hat (univ : Set (D.Generator i l)) R) := by
  by_contra! hc
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have := (D.pair i j hij).finite_generator
  have := (D.pair i l hil).finite_generator
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have H := isProductSetting_of_isAdmissible hk hD m hij hjl hil hS (f := .hat) fun h =>
    absurd (show (-1 : ℤ) = 0 from h) (by norm_num)
  obtain ⟨Q', θ', c, hQ', hθ', -⟩ := id hφ
  obtain ⟨t, ht⟩ := exists_isTorsionAt (P := D.pair j l hjl) hk m hθ'
  obtain ⟨n, σ, r, em, G, hG⟩ := exists_isOnceCrossed (B := D.pair j l hjl) hk m hs ht
  obtain ⟨T, -, hq, hq', hd, hcl, hch, hflip, top, htop, huniq⟩ := hG.exists_lensTable hk
  have hne : ∀ c ∉ range Sum.inl, ∀ j, T.quarter c j = none := by
    rintro (c | ⟨⟩) hc
    exacts [absurd ⟨c, rfl⟩ hc, hq']
  -- a generic path at the second vertex
  have hodd := holdsForGenericPath_oddLenses_of_flat Sum.inl_injective hq hne hk subset_rfl
    (fun x y φ f _ h0 p hp => by
      obtain ⟨m', rfl⟩ := hp
      exact h0 m') hch hd hcl (Δ.pairData j l hjl)
  have hcyc := holdsForGenericPath_count_eq_zero Sum.inl_injective hq hne hk hch hd hcl
    (Δ.pairData j l hjl) m
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨Q, ⟨hQ, hodd⟩, hcyc⟩ := (((Δ.holdsForGenericPath_isRegularPath hp hp'
    hjl).and_of_compactSpace hodd).and_of_compactSpace hcyc).exists_path
  obtain ⟨A, hA⟩ := exists_joining (torsionGenerators D m j l) hQ' hQ
  obtain ⟨θ, hθ⟩ := HasTop.of_joining (D := D.pair j l hjl) hk rfl H.snd hA ⟨θ', hθ'⟩
  obtain rfl := eq_single_of_isTopGenerator Sum.inl_injective hq hne hk hch m htop huniq
    (hcyc top htop) hθ
  -- all its products are boundaries
  obtain ⟨J, rfl, rfl, rfl⟩ := exists_paths_eq hij hjl P Q R
  obtain ⟨K, hK⟩ := exists_regularFamily hP hQ hR
  have htor : ∀ y, y ∈ torsionGenerators D m j l := fun y φ μ n hμ hn => by
    simpa using index_eq_lowerCount Sum.inl_injective hq hne hk hch m hμ hn
  have key := exists_isNullCorner (S := S) H hK hP hQ hR Sum.inl_injective hq hne hch hodd
    (fun x i => (hflip x i).1) htor huniq
      ⟨torsionPart m _, ⟨levelDifferential_torsionPart hjl hθ, fun x hx => ?_⟩, ?_⟩
  rotate_left
  · have hφ' : IsUpperMap Δ m .hat hjl (J i j) (J i l) _ :=
      ⟨_, _, triangles m K, hQ, hθ, isTriangleCount_triangles (S₁ := S) (S₃ := univ) hij hjl hK,
        rfl⟩
    exact (Submodule.sub_mem_iff_left _ (hc x hx)).1
      (sub_mem_range_of_areHomotopicAt (hφ'.areHomotopicAt H hP hR hφ) hx)
  · exact ⟨Finsupp.single_eq_same, fun y hy => Finsupp.single_eq_of_ne fun e =>
      hy (Subtype.ext (congrArg Prod.fst e))⟩
  obtain ⟨x, z, hxS, hx, hz, hne⟩ := h.isNonzeroProduct hk hD hS hP hQ hR hK
  refine hne ?_
  obtain ⟨v, rfl⟩ := exists_hatPart_eq (S := S) fun x hx => hxS hx
  have hd := fun {a b : Fin N} (hab : a ≠ b) (Q : D.PathOn) (x y : D.Generator a b) =>
    have := (D.pair a b hab).finite_generator
    MinusTriangle.levelCount_zero (a := range ∘ D.curve a) (b := range ∘ D.curve b) D.w m Q x y
  have hneg := fun {a b : Fin N} (Q : D.PathOn) (x y : D.Generator a b) n hn =>
    DiscLevels.count_of_neg (α := D.curve a) (β := D.curve b) (z := D.w m) (J := Q) x y (n := n) hn
  have hv : pathDifferential m .hat S (J i j) v = 0 := hatPart_injective
    (((map_hatPart (respectsBlock_discs hij hS m _) (hneg _) (hd hij _) v).symm.trans hx).trans
      (map_zero _).symm)
  clear hz hne
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' h h' => rw [TensorProduct.tmul_add, map_add]; exact add_mem h h'
  | single y r =>
    obtain ⟨θ, hθ, hled⟩ := key y
    rw [← Finsupp.smul_single_one, TensorProduct.tmul_smul, map_smul,
      ← hatPart_levelMap_cornerSum hk (htor y) hil hK hled]
    exact Submodule.smul_mem _ _ ((hatPart_mem_range_iff (respectsBlock_discs hil
      (fun _ _ _ => iff_of_true trivial trivial) m _) (hneg _) (hd hil _)).2 (hθ.2 v hv))

end FurtherProofs.ContactClass

end
