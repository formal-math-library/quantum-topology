/-
Lemmas only: a table of lenses has a system of orientations with zero differential.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Dual
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Pair
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.NiceCycles
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.EndDirections
import Canon.Lemmas.FloerApplications.Signs.Cycle.Proofs.PointTwist
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.LensCycle

/-!
# Zero differential in a table of lenses

Let the regions of a diagram without the basepoint be lenses in pairs, and let the generators be
the choices of one crossing in every band.  Near the complex structure the two lenses of a band
carry one disc each from a generator to its flip there, and there are no other discs of index one
off the basepoint.  Two flips can be made in either order, with opposite signs, so the product of
the signs of the two lenses of a band is the same at all generators.  A twist by the multiplicities
in one lens of every band makes it `-1`, and the signed differential vanishes.

## Main results

* `FurtherNotions.KnotFloer.exists_hatSigned_eq_zero`: a system with zero differential.
-/

open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open FarFloer.Signs (toBasedDiagram toBasedData exists_orientation_twist_at_points
  diskSign_eq_mul_of_hasSignRatio nonempty_pointedOrientation HatOrbit Avoids hasEndDirections)
open FarFloer.Based (Systems hatSigned hatSigned_single_apply HasPolygonCounts HasOrbitSigns
  HasHatPairSums IsHatClass add_eq_zero_of_fibres)
open LensTable (IsBandChoice IsFlip)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

variable {D : PointedDiagram} {ι C : Type*} [Fintype ι] [DecidableEq ι]
  {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w) (ι × Bool) C} {e : ι × Bool → C}

/-- A function of the choices with a value at each chosen element that does not change when another
element is given up is constant. -/
theorem eq_of_forall_update {X : Type*} (r : (ι → Bool) → ι → X)
    (h : ∀ s i j, s i = true → s j = true → i ≠ j → r (update s j false) i = r s i)
    {s : ι → Bool} {i : ι} (hs : s i = true) : r s i = r (fun _ => true) i := by
  suffices key : ∀ B : Finset ι, i ∉ B → r (fun k => decide (k ∉ B)) i = r (fun _ => true) i by
    have := key (Finset.univ.filter fun k => s k = false) (by simp [hs])
    simpa using this
  intro B
  induction B using Finset.induction_on with
  | empty => simp
  | insert j B hj ih =>
    intro hi
    obtain ⟨hij, hiB⟩ := not_or.1 (Finset.mem_insert.not.1 hi)
    rw [← ih hiB, ← h (fun k => decide (k ∉ B)) i j (by simpa) (by simpa) hij]
    congr 1
    funext k
    by_cases hk : k = j <;> simp [hk]

/-- Two pairs of numbers that anticommute past the same units have the same product. -/
theorem mul_eq_mul_of_squares {p q p' q' A B : ℤ} (hA : A * A = 1) (hB : B * B = 1)
    (h : p * A + B * p' = 0) (h' : q * A + B * q' = 0) : p' * q' = p * q := by
  linear_combination p * q * hA - p' * q' * hB - q * A * h + B * p' * h'

/-- The signed hat differential is zero if all its counts are. -/
theorem hatSigned_eq_zero {E : FarFloer.Based.BasedDiagram} {A : FarFloer.Based.AnalyticData E}
    (o : Systems A) (J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d))
    (h : ∀ x y, o.signedCount J x y (IsHatClass E x y) = 0) : hatSigned o J = 0 :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y =>
    (hatSigned_single_apply o J x y).trans (h x.1 y.1))

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **Zero differential in a table of lenses.**  When the generators are the choices of one crossing
in every band, some generic path near the complex structure has a system of orientations with zero
differential. -/
theorem exists_hatSigned_eq_zero (hinj : Injective e)
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none) (hk : D.k = 1)
    (hchoice : ∀ x : D.Generator, IsBandChoice T e x.1) (hd : Nonempty ι → 2 ≤ D.d)
    {gen : (ι → Bool) → D.Generator} (hgen : Surjective gen)
    (hflip : ∀ s i, s i = true → IsFlip T e (gen s).1 (gen (update s i false)).1 i)
    (A : AnalyticData D) {Good : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hGood : (toBasedData A).HoldsForGenericPath Good) :
    ∃ J, A.IsPath J ∧ Good J ∧ ∃ o : Systems (toBasedData A), hatSigned o J = 0 := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have := D.finite_generator
  obtain ⟨o₀⟩ := nonempty_pointedOrientation A
  have hnice : IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
    LensTable.isNiceDiagram hinj he hne
  have hadm : (toBasedDiagram D).IsAdmissible :=
    FloerTheory.TorsionNonvanishing.isAdmissible_of_lensTable he
  -- a generic path near the complex structure
  obtain ⟨V, hV, hVW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (FarFloer.Based.eventually_hasPolygonCounts (toBasedData A) hnice)
  obtain ⟨J, hJV, hJp, hJG, hJs, hJP⟩ :=
    (toBasedData A).toNearlySymmetricData.exists_generic_near_complexStructure
      (.and hGood (.and (FarFloer.Based.holdsForGenericPath_diskSign_eq_one_or (toBasedData A))
        (FarFloer.Based.holdsForGenericPath_hasHatPairSums (toBasedData A) hadm
          (hasEndDirections _)))) hV
  refine ⟨J, hJp, hJG, ?_⟩
  have hpairs : HasHatPairSums (D := toBasedDiagram D) (A := toBasedData A) o₀ J := (hJP o₀).1
  have hsign : HasOrbitSigns (toBasedData A) J := fun o => hJs _ (fun _ h => h) o
  -- the lenses
  set F : ι × Bool → D.Surface → ℤ := fun c => T.spread (Pi.single c 1)
  have hFw : ∀ c m, F c (D.w m) = 0 := fun c m =>
    T.spread_eq_zero _ (mem_range_self m) (mem_connectedComponentIn (D.w_notMem m))
  have hzero : ∀ c, ∀ q ∈ range D.w, F c q = 0 := by
    rintro c _ ⟨m, rfl⟩
    exact hFw c m
  have hFreg : ∀ c n q, q ∈ T.region n → F c q = if n = c then 1 else 0 := fun c n q hq => by
    simp only [F, T.spread_apply _ hq, Pi.single_apply]
  have hcount : HasPolygonCounts (toBasedDiagram D) J := hVW ⟨hJV, hJp⟩
  have hhat : ∀ {x y : D.Generator} {φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1}, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (∀ m, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ 0) →
        IsHatClass (toBasedDiagram D) x y φ := fun {x y φ} hμ hm => by
    obtain ⟨ν, -, huniq⟩ := TR.existsUnique_isMaslovIndex φ
    obtain ⟨f, hf⟩ := exists_isDomain φ
    exact ⟨fun μ => ⟨fun h => (huniq μ h).trans (huniq 1 hμ).symm, fun h => h ▸ hμ⟩, fun m n =>
      ⟨fun h => ((hf _ (D.w_notMem m) n).1 h).trans ((hf _ (D.w_notMem m) 0).1 (hm m)).symm,
        fun h => h ▸ hm m⟩⟩
  -- each lens at a flip has one disc
  have hone : ∀ (x y : D.Generator) (c : ι × Bool), IsFlip T e x.1 y.1 c.1 →
      ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (F c) ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        IsHatClass (toBasedDiagram D) x y φ ∧
        ∀ ψ, IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ (F c) → ∀ O',
          O' ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 ψ ↔ ψ = φ ∧ O' = O := by
    rintro x y ⟨i, b⟩ h
    obtain ⟨φ₀, hφ₀⟩ := D.exists_isDomain_of_hasCorners (hd ⟨i⟩) x y
      (fun p hp q hq => T.spread_constant _ p hp q hq)
      (LensTable.hasCorners_spread_single hinj he hne b h)
    have hindex : ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ (F (i, b)) →
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 := fun ψ hψ => by
      obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex ψ
      have h' := LensTable.maslovIndex_eq_lowerCount (n := 0) hinj he hne hk (hchoice x) (hchoice y)
        hμ hψ (hzero _)
      rw [h.lowerCount_eq hinj] at h'
      obtain rfl : μ = 1 := by
        push_cast at h'
        linarith
      exact hμ
    obtain ⟨O, hO⟩ := ncard_eq_one.1 ((hcount x y φ₀ ((hφ₀.isWFree_iff D.w_notMem).2 (hFw _))
      (hindex φ₀ hφ₀)).1 _ hφ₀ (FarFloer.Based.Cells.isEmptyPolygon_of_index_one
        (D := toBasedDiagram D) hnice hφ₀ (hFw _) (fun q _ => by
          simp only [RegionTable.spread]
          split_ifs
          · rw [Pi.single_apply]
            split_ifs <;> norm_num
          · rfl) (D.maslovIndex_eq_measures _ _ (hindex φ₀ hφ₀) hφ₀) rfl))
    obtain ⟨φ, hφ, hOφ⟩ := mem_iUnion₂.1 (hO.ge (mem_singleton O))
    refine ⟨φ, O, hφ, hindex φ hφ, hhat (hindex φ hφ) fun m => (hφ _ (D.w_notMem m) 0).2
      (hFw _ m).symm, fun ψ hψ O' => ⟨fun h' => ?_, ?_⟩⟩
    · obtain rfl : O' = O := mem_singleton_iff.1 (hO.le (mem_iUnion₂.2 ⟨ψ, hψ, h'⟩))
      exact ⟨eq_of_mem_unparametrizedModuli h' hOφ, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact hOφ
  choose cls orb hdom hμ hP hmem using hone
  have hmoduli : ∀ x y c h, unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (cls x y c h) = {orb x y c h} := fun x y c h =>
    Set.ext fun O' => (hmem x y c h _ (hdom x y c h) O').trans (and_iff_right rfl)
  have hunit : ∀ (o : Systems (toBasedData A)) x y c h,
      IsUnit (o.diskSign (x := x) (y := y) J (cls x y c h) (orb x y c h)) := fun o x y c h =>
    Int.isUnit_iff.2 (hsign o _ _ _ (hμ x y c h) _ (by rw [hmoduli]; exact mem_singleton _))
  -- there are no other counted discs
  have honly : ∀ x y (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsHatClass (toBasedDiagram D) x y ψ →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 ψ).Nonempty → ∃ c h, cls x y c h = ψ := by
    rintro x y ψ hψ ⟨O', hO'⟩
    obtain ⟨v, hv, -⟩ := id hO'
    obtain ⟨f, hf⟩ := exists_isDomain ψ
    obtain ⟨i, b, heq, hflip'⟩ := LensTable.exists_single_of_index_one hinj he hne hk hchoice
      ((hψ.1 1).2 rfl) hf (by
        rintro _ ⟨m, rfl⟩
        exact ((hf _ (D.w_notMem m) 0).1 ((hψ.2 m 0).2 rfl)).symm)
      (fun q hq => GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJp hv hq
        ((hf q hq _).2 rfl)) rfl
    exact ⟨(i, b), hflip', ((hmem x y (i, b) hflip' ψ (fun q hq n => by
      rw [show F (i, b) q = f q by convert (heq hq).symm]
      exact hf q hq n) O').1 hO').1.symm⟩
  have hsame : ∀ {x y : D.Generator} {φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1} {f f' : D.Surface → ℤ},
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f' →
      ∀ n q, q ∈ T.region n → f q = f' q := fun hf hf' n q hq =>
    have hpo := RegionTable.mem_offCurves (T.region_mem n) hq
    ((hf' q hpo _).1 ((hf q hpo _).2 rfl))
  have hinjc : ∀ x y c c' h h', cls x y c h = cls x y c' h' → c = c' := by
    intro x y c c' h h' heq
    obtain ⟨q, hq⟩ := T.region_nonempty c
    have := hsame (hdom x y c h) (heq ▸ hdom x y c' h') c q hq
    rw [hFreg _ _ _ hq, hFreg _ _ _ hq, if_pos rfl] at this
    by_contra hcc
    rw [if_neg hcc] at this
    exact one_ne_zero this
  have huniq : ∀ {x y y' : D.Generator} {i : ι}, IsFlip T e x.1 y.1 i → IsFlip T e x.1 y'.1 i →
      y = y' := fun {x y y' i} h h' =>
    Subtype.ext (LensTable.eq_of_points_eq (h.points_eq h' (hchoice y).1 (hchoice y').1))
  -- two flips in either order have opposite signs
  have hsq : ∀ (x m m' v : D.Generator) (c c' : ι × Bool) (h : IsFlip T e x.1 m.1 c.1)
      (h' : IsFlip T e m.1 v.1 c'.1) (k : IsFlip T e x.1 m'.1 c'.1)
      (k' : IsFlip T e m'.1 v.1 c.1), c.1 ≠ c'.1 →
      o₀.diskSign (x := x) (y := m) J (cls x m c h) (orb x m c h) *
          o₀.diskSign (x := m) (y := v) J (cls m v c' h') (orb m v c' h') +
        o₀.diskSign (x := x) (y := m') J (cls x m' c' k) (orb x m' c' k) *
          o₀.diskSign (x := m') (y := v) J (cls m' v c k') (orb m' v c k') = 0 := by
    intro x m m' v c c' h h' k k' hcc
    have havoid : ∀ {a b : D.Generator} {φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) a.1 b.1}, IsHatClass (toBasedDiagram D) a b φ →
        Avoids (D := toBasedDiagram D) 1 φ := fun h => ⟨h.2, (h.1 1).2 rfl⟩
    let mk : ∀ (m : D.Generator) (c c' : ι × Bool) (_ : IsFlip T e x.1 m.1 c.1)
        (_ : IsFlip T e m.1 v.1 c'.1), Σ y : (toBasedDiagram D).Generator,
          HatOrbit (D := toBasedDiagram D) J x y × HatOrbit (D := toBasedDiagram D) J y v :=
      fun m c c' h h' => ⟨m, ⟨⟨cls x m c h, havoid (hP x m c h)⟩,
          ⟨orb x m c h, by rw [hmoduli]; exact mem_singleton _⟩⟩,
        ⟨⟨cls m v c' h', havoid (hP m v c' h')⟩,
          ⟨orb m v c' h', by rw [hmoduli]; exact mem_singleton _⟩⟩⟩
    have hdj := fun {q : D.Generator} {a b : ι × Bool} (ha : IsFlip T e x.1 q.1 a.1)
        (hb : IsFlip T e q.1 v.1 b.1) =>
      isDomain_juxtapose x.2 q.2 v.2 (hdom x q a ha) (hdom q v b hb)
    refine add_eq_zero_of_fibres (κ := fun t => juxtapose t.2.1.1.1 t.2.2.1.1)
      (f := fun t => o₀.diskSign (x := x) (y := t.1) J t.2.1.1.1 t.2.1.2.1 *
        o₀.diskSign (x := t.1) (y := v) J t.2.2.1.1 t.2.2.2.1)
      (hpairs x v) (a := mk m c c' h h') (b := mk m' c' c k k') (fun heq => ?_)
      ((hunit o₀ x m c h).mul (hunit o₀ m v c' h')) ?_
    · obtain rfl : m = m' := congrArg Sigma.fst heq
      exact hcc (congrArg Prod.fst (hinjc x m c c' h k
        (congrArg (fun t => t.1.1.1) (eq_of_heq (Sigma.mk.inj heq).2))))
    · rintro ⟨y, ⟨⟨φ, hφ⟩, O₁, hO₁⟩, ⟨⟨ψ, hψ⟩, O₂, hO₂⟩⟩ ht
      obtain ⟨a, ha, rfl⟩ := honly x y φ (hhat hφ.2 fun m => (hφ.1 m 0).2 rfl) ⟨O₁, hO₁⟩
      obtain ⟨b, hb, rfl⟩ := honly y v ψ (hhat hψ.2 fun m => (hψ.1 m 0).2 rfl) ⟨O₂, hO₂⟩
      obtain rfl : O₁ = orb x y a ha := by rwa [hmoduli] at hO₁
      obtain rfl : O₂ = orb y v b hb := by rwa [hmoduli] at hO₂
      have hab : ∀ n, (if n = c then 1 else 0) + (if n = c' then 1 else 0) =
          (if n = a then 1 else 0) + (if n = b then (1 : ℤ) else 0) := fun n => by
        obtain ⟨q, hq⟩ := T.region_nonempty n
        have := hsame (hdj h h') (ht ▸ hdj ha hb) n q hq
        simpa only [Pi.add_apply, hFreg _ _ _ hq] using this
      have hne' : c ≠ c' := fun h => hcc (congrArg Prod.fst h)
      rcases eq_or_ne c a with rfl | hca
      · obtain rfl : c' = b := by
          by_contra hb'
          simpa [hne'.symm, hb'] using hab c'
        obtain rfl := huniq h ha
        exact .inl rfl
      · obtain rfl : c = b := by
          by_contra hb'
          simpa [hne', hca, hb'] using hab c
        obtain rfl : c' = a := by
          by_contra ha'
          simpa [hne'.symm, ha'] using hab c'
        obtain rfl := huniq k ha
        exact .inr rfl
  -- the product of the signs of two lenses
  set sg : ∀ s i, s i = true → Bool → ℤ := fun s i h b =>
    o₀.diskSign (x := gen s) (y := gen (update s i false)) J (cls _ _ (i, b) (hflip s i h))
      (orb _ _ (i, b) (hflip s i h))
  have hsg : ∀ s i h b, sg s i h b * sg s i h b = 1 := fun s i h b =>
    Int.isUnit_mul_self (hunit o₀ _ _ _ _)
  let r : (ι → Bool) → ι → ℤ := fun s i => if h : s i = true then sg s i h true * sg s i h false
    else 1
  have hr : ∀ s i j, s i = true → s j = true → i ≠ j → r (update s j false) i = r s i := by
    intro s i j hi hj hij
    have hi' : update s j false i = true := by rwa [update_of_ne hij]
    have hj' : update s i false j = true := by rwa [update_of_ne hij.symm]
    have h1 := fun b => hsq (gen s) (gen (update s i false)) (gen (update s j false))
      (gen (update (update s j false) i false)) (i, b) (j, true) (hflip s i hi)
      (by rw [update_comm hij.symm]; exact hflip _ j hj') (hflip s j hj) (hflip _ i hi') hij
    simp only [r, dif_pos hi, dif_pos hi', sg]
    exact mul_eq_mul_of_squares (Int.isUnit_mul_self (hunit o₀ _ _ _ _))
      (Int.isUnit_mul_self (hunit o₀ _ _ _ _)) (h1 true) (h1 false)
  have hru : ∀ s i, IsUnit (r s i) := fun s i => by
    by_cases h : s i = true
    · simp only [r, dif_pos h]
      exact (hunit o₀ _ _ _ _).mul (hunit o₀ _ _ _ _)
    · simp [r, dif_neg h]
  -- the twist
  choose p hp using fun i => T.region_nonempty (i, true)
  set z := D.w ⟨0, by omega⟩
  obtain ⟨o, ho⟩ := exists_orientation_twist_at_points D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses o₀ (fun i => RegionTable.mem_offCurves (T.region_mem _) (hp i))
    (z := z) (D.w_notMem _) fun i => -(hru (fun _ => true) i).unit
  have hlens : ∀ s i (h : s i = true) b, o.diskSign (x := gen s)
        (y := gen (update s i false)) J (cls _ _ (i, b) (hflip s i h))
        (orb _ _ (i, b) (hflip s i h)) = (if b then -r s i else 1) * sg s i h b := fun s i h b => by
    rw [diskSign_eq_mul_of_hasSignRatio (ho _ _ _ _ (hdom _ _ _ _))]
    congr 1
    have hFp : ∀ j, F (i, b) (p j) = if (j, true) = (i, b) then 1 else 0 := fun j =>
      hFreg (i, b) (j, true) _ (hp j)
    simp only [hFp, z, hFw, sub_zero]
    cases b
    · simp
    · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj])
        fun hi' => absurd (Finset.mem_univ i) hi']
      simp [eq_of_forall_update r hr h]
  suffices key : ∀ x y : D.Generator,
      o.signedCount J x y (IsHatClass (toBasedDiagram D) x y) = 0 from
    ⟨o, hatSigned_eq_zero (A := toBasedData A) o J key⟩
  intro x y
  obtain ⟨s, rfl⟩ := hgen x
  rw [CoherentOrientation.signedCount]
  by_cases hi : ∃ i, IsFlip T e (gen s).1 y.1 i
  swap
  · refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
    split_ifs with hφ
    · refine finsum_mem_eq_zero_of_forall_eq_zero fun o ho => ?_
      obtain ⟨c, h, -⟩ := honly _ _ φ hφ ⟨o, ho⟩
      exact absurd ⟨c.1, h⟩ hi
    · rfl
  obtain ⟨i, hi⟩ := hi
  have hsi : s i = true := by
    by_contra hsi
    have h1 := hflip (update s i true) i (update_self ..)
    rw [update_idem, ← Bool.eq_false_of_not_eq_true hsi, update_eq_self] at h1
    have h2 := hi (e (i, true))
    have h3 := h1 (e (i, false))
    have h4 := (hchoice (gen s)).2 i
    simp only [hinj.eq_iff, Prod.mk.injEq, Bool.false_eq_true, and_false, if_false, if_true,
      Bool.true_eq_false] at h2 h3
    omega
  obtain rfl := huniq (hflip s i hsi) hi
  rw [finsum_eq_sum_of_support_subset _
    (s := {cls _ _ (i, true) (hflip s i hsi), cls _ _ (i, false) (hflip s i hsi)}) ?_,
    Finset.sum_pair fun h => by simpa using hinjc _ _ _ _ (hflip s i hsi) (hflip s i hsi) h]
  · rw [if_pos (hP _ _ _ _), if_pos (hP _ _ _ _), hmoduli, hmoduli, finsum_mem_singleton,
      finsum_mem_singleton, hlens s i hsi, hlens s i hsi]
    simp only [if_true, Bool.false_eq_true, if_false, r, dif_pos hsi]
    linear_combination -sg s i hsi false * hsg s i hsi true
  · intro φ hφ
    simp only [Function.mem_support, ne_eq] at hφ
    obtain ⟨hP', hne'⟩ := ite_ne_right_iff.1 hφ
    obtain ⟨o, ho, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne'
    obtain ⟨⟨j, b⟩, h, rfl⟩ := honly _ _ φ hP' ⟨o, ho⟩
    obtain rfl : j = i := by
      by_contra hji
      have h1 := h (e (i, true))
      have h2 := hi (e (i, true))
      simp only [hinj.eq_iff, Prod.mk.injEq, Bool.true_eq_false, and_false, if_false,
        Ne.symm hji, false_and, if_true] at h1 h2
      omega
    cases b <;> simp

end FurtherNotions.KnotFloer

end
